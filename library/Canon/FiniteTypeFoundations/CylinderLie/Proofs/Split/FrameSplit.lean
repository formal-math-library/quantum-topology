/-
The form of a product of braids as a form on two copies of the frame.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.Glue
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.StackCongr
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.DoublePlat
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.PlaceStrands
import Canon.FiniteTypeFoundations.CylinderLie.YEquivalence

/-!
# Products of braids under one frame

Under a frame the cap of a product of a braid of depth `k` and a pure braid is, modulo degree
`k + 1`, the cap of the braids side by side under the frame of two copies of its leaves: the
doubled plat of the frame differs from the plat of that frame by clasps of one copy with the
other.

## Main results

* `FiniteTypeFoundations.CylinderLie.frameForm_split`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Braid
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

variable {g m : ℕ}

/-- The framings of the frame of two copies. -/
theorem frameTwists_besideSites {n : ℕ} (col : Fin m → LeafSite g m) (col' : Fin n → LeafSite g n)
    (a : Fin (m + n)) :
    frameTwists (besideSites col col') (Fin.natAdd g a) =
      Fin.addCases (fun b => frameTwists col (Fin.natAdd g b))
        (fun b => frameTwists col' (Fin.natAdd g b)) a := by
  induction a using Fin.addCases with
  | left a =>
    simp only [frameTwists, besideSites, Fin.addCases_left, Fin.addCases_right]
    cases col a <;> rfl
  | right a =>
    simp only [frameTwists, besideSites, Fin.addCases_right]
    cases col' a <;> rfl

/-- **The form of a product on a frame is the form of the two braids side by side on two copies
of the frame**, modulo one more than the depth of the first. -/
theorem frameForm_split
    (k : ℕ+) {col : Fin m → LeafSite g m} {c d : ↥(PureBraidGroup m)} {u w : Cylinder g}
    (hc : c ∈ pureLCS m k) (hd : d ∈ pureLCS m 1)
    (hu : IsFrameForm col ↑(c * d) u)
    (hw : IsFrameForm (besideSites col col) ↑(besideBraid c d) w) :
    YEquivalent ((k : ℕ) + 1) u w := by
  obtain ⟨R, X, hR, hX, hu⟩ := hu
  obtain ⟨R', X', hR', hX', hw⟩ := hw
  show YkEquivalent _ u.1 w.1
  rw [hu, hw]
  refine withCap_plug_congr hR.2 hR'.2 hX hX' fun hW hW' E => ?_
  rw [capBody_frame, capBody_frame]
  let ts : Fin m → ℤ := fun a => frameTwists col (Fin.natAdd g a)
  have hpair : ∀ σ B F, SlotEq (presentedUpTo g g ((k : ℕ) + 1) (v := pairSigns g)
      (u := pairSigns g)) (linkedPair (cup true) (cap' true) σ B F) (clasp σ B F) :=
    fun σ B F => slotEq_presentedUpTo_of_presentsHom _ (presentsHom_linkedPair' σ B F)
  have htwist : ∀ (t : ℤ) (Z : RibbonCat), IsEventFamily (presentedUpTo g g ((k : ℕ) + 1)
      (v := pairSigns g) (u := pairSigns g)) fun a => Z ◁ twistPowApp t a := fun t Z => by
    obtain ⟨Q', Q, U, e, he⟩ := isEventFamily_twistPowApp (g := g) (f := g) (v := pairSigns g)
      (u := pairSigns g) t Z
    exact ⟨Q', Q, U, e, fun b => slotEq_presentedUpTo_of_presentsHom _ (he b)⟩
  obtain ⟨y₂, hy, hf, hf'⟩ := exists_doubledPlat hpair htwist (frameEnds g) (frameTops g) c d
    (frameBraid col) ts
  have hN : y₂⁻¹ * frameBraid (besideSites col col) ∈ Subgroup.normalClosure
      {z : ↥(PureBraidGroup (2 * (g + (m + m) + g))) | ∃ a ∈ leafStrands g (m + m) 0 m,
        ∃ b ∈ leafStrands g (m + m) m (m + m), (z : BraidGroup _) = PureBraidGroup.A a b} := by
    refine mem_normalClosure_of_blocks _ _ (fun r hr => ?_) fun r hr => ?_
    · obtain ⟨φ, -, hφ⟩ := exists_place (fun p : Fin (2 * (g + m + g)) =>
        (⟨if p.val < 2 * g then p.val else p.val + 2 * m, by split_ifs <;> omega⟩ :
          Fin (2 * (g + (m + m) + g)))) fun x y hxy => by
        simp only [Fin.lt_def] at hxy ⊢
        split_ifs <;> omega
      rw [hf r hr _ (fun _ => rfl) φ hφ,
        forget_frameBraid_left col col _ (fun _ => rfl) r hr φ hφ]
    · obtain ⟨φ, -, hφ⟩ := exists_place (fun p : Fin (2 * (g + m + g)) =>
        (⟨if p.val < 2 * (g + m) then p.val else p.val + 2 * m, by split_ifs <;> omega⟩ :
          Fin (2 * (g + (m + m) + g)))) fun x y hxy => by
        simp only [Fin.lt_def] at hxy ⊢
        split_ifs <;> omega
      rw [hf' r hr _ (fun _ => rfl) φ hφ,
        forget_frameBraid_right col col r hr _ (fun _ => rfl) φ hφ]
  have hcap : ∀ t : Fin (m + m) → ℤ, (fun a => framedCap (t a)) =
      fun a => twistPowApp (t a) (pt true) ▷ pt false ≫ cap' true := fun t => by
    funext a
    simp [framedCap, twistPowApp_pt]
  have hcap' : frameCap (besideSites col col) = fun a =>
      twistPowApp (Fin.addCases ts ts a) (pt true) ▷ pt false ≫ cap' true := by
    rw [← hcap]
    funext a
    exact congrArg framedCap (frameTwists_besideSites col col a)
  have hs := plug_leafPlat_congr_crossed hpair (i := (k : ℕ)) (j := 1)
    le_rfl (fun _ _ hφ => slotEq_presentedUpTo_of_isDeepMap (Nat.le_add_left 1 _) hφ)
    (length_frameBands g (m + m)) (frameEnds g) (frameTops g)
    (fun a => twistPowApp (Fin.addCases ts ts a) (pt true) ▷ pt false ≫ cap' true) hc hd
    (legsLast_mem_normalClosure g m m hN)
  rw [hcap] at hy
  rw [hcap']
  have h := (hy.trans hs).comp_left E
  have key : ∀ φ : ofList (pairSigns g) ⟶ ofList (pairSigns g),
      ((λ_ _).inv ≫ (ρ_ _).inv) ≫ (𝟙_ RibbonCat ◁ φ) ▷ 𝟙_ RibbonCat ≫
        ((ρ_ _).hom ≫ (λ_ _).hom) = φ := fun φ => by monoidal
  have := h (𝟙_ RibbonCat) (𝟙_ RibbonCat)
    ((λ_ (ofList (pairSigns g))).inv ≫ (ρ_ _).inv)
    ((ρ_ _).hom ≫ (λ_ (ofList (pairSigns g))).hom)
  rwa [key, key] at this

end FiniteTypeFoundations.CylinderLie

end
