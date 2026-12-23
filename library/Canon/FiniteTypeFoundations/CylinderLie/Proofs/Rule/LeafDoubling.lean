/-
A leaf of a plat doubled.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.CommonProduct
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.FrameSlides
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.FrameUnits
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.SplitPlat
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.FormFiltration
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.LeafMaps
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DoubledLeaves
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.LeafBraids
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.LeafUnits

/-!
# A leaf doubled

A plat whose braid moves to twists and one whose braid moves to the same twists after a split of a
leaf are congruent under plugged braids, the second with the strand of the leaf doubled, when the
framings of the two pieces add up.  Congruent plugged plats of frames give congruent forms.

## Main results

* `FiniteTypeFoundations.LinkedRings.slotEq_plug_doubleAt`: a leaf doubled.
* `FiniteTypeFoundations.CylinderLie.yEquivalent_of_slotEq_plug`: forms from plats.
* `FiniteTypeFoundations.CylinderLie.slotEq_plug_frame_double`: a leaf of a frame doubled.
* `FiniteTypeFoundations.CylinderLie.hasLeafMap_of_doublings`: maps of forms from plats.
* `FiniteTypeFoundations.CylinderLie.hasLeafMap_doubleLeaf`: one doubled leaf.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations

namespace LinkedRings

open PureBraid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C) (η' : 𝟙_ C ⟶ s' ⊗ s)
variable (hsnake : (ρ_ s).inv ≫ s ◁ η' ⊗≫ ev ▷ s ≫ (λ_ s).hom = 𝟙 s)
variable {Z T : C} (L : List C) {ℓ : ℕ} (hℓ : L.length = ℓ) (ι : Z ⟶ prodList L)
variable (τ : prodList L ⟶ T) (θ : ℤ → ∀ a : C, a ⟶ a)
variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hsnake hpair in
/-- **A leaf doubled**: a plat moved to twists, and one moved to those twists after a split. -/
theorem slotEq_plug_doubleAt {pairs : Set (ℕ × ℕ)} (hθadd : ∀ a b, θ (a + b) s = θ a s ≫ θ b s)
    (hθ0 : θ 0 s = 𝟙 s) (hθfam : ∀ e X, IsEventFamily Ψ fun a => X ◁ θ e a)
    (adm : ∀ n, ↥(PureBraidGroup n) → Prop)
    (hadm : ∀ n (c : ↥(PureBraidGroup n)) (i : Fin n), adm n c → adm (n + 1) (doubleAt i c))
    (hlin : ∀ n (c : ↥(PureBraidGroup n)) (x y : ↥(PureBraidGroup (ℓ + 2 * n))) t, adm n c →
      SameLinking ℓ x y → SlotEq Ψ (plug η ev c (framedPlat ev L hℓ ι τ θ x t))
        (plug η ev c (framedPlat ev L hℓ ι τ θ y t)))
    (hslide : ∀ n (c : ↥(PureBraidGroup n)) (x : ↥(PureBraidGroup (ℓ + 2 * n))) t
      (u v w : Fin (ℓ + 2 * n)) (e : ℤ), adm n c → (u.val, v.val) ∈ pairs → w ≠ u → w ≠ v →
      (ℓ ≤ w.val ∨ (ℓ ≤ u.val ∧ ℓ ≤ v.val)) →
      SlotEq Ψ (plug η ev c (framedPlat ev L hℓ ι τ θ (x * (pureA u w * pureA v w) ^ e) t))
        (plug η ev c (framedPlat ev L hℓ ι τ θ x t)))
    {n : ℕ} {c : ↥(PureBraidGroup n)} (hc : adm n c) (i : Fin n)
    {x : ↥(PureBraidGroup (ℓ + 2 * n))} {t : Fin n → ℤ}
    {y : ↥(PureBraidGroup (ℓ + 2 * (n + 1)))} {t' : Fin (n + 1) → ℤ}
    {l : List (Fin (ℓ + 2 * n) × Fin (ℓ + 2 * n) × Bool)}
    (hx : LeafMoves ℓ pairs x t (twists l) t (MonoidHom.id _) id)
    (hy : LeafMoves ℓ pairs (twists (l.map fun z => (splitPlace ℓ i z.1, splitPlace ℓ i z.2.1,
      z.2.2))) t' y t' (MonoidHom.id _) id)
    (hi : t i = t' i.castSucc + t' i.succ)
    (hne : ∀ j, j ≠ i → t' (i.succ.succAbove j) = t j) :
    SlotEq Ψ (plug η ev c (framedPlat ev L hℓ ι τ θ x t))
      (plug η ev (doubleAt i c) (framedPlat ev L hℓ ι τ θ y t')) := by
  have h₁ := (slotEq_plug_of_leafMoves η ev η' hsnake L hℓ ι τ θ hpair hθ0 hθfam adm hadm hlin
    hslide hx c hc).2
  have h₂ := (slotEq_plug_of_leafMoves η ev η' hsnake L hℓ ι τ θ hpair hθ0 hθfam adm hadm hlin
    hslide hy _ (hadm n c i hc)).2
  refine (h₁.trans ?_).trans h₂
  rw [MonoidHom.id_apply, framedPlat_split ev η' hsnake L hℓ ι τ θ l t t' i
    (by rw [hi, hθadd]) hne]
  exact slotEq_plug_splitArc η ev η' hsnake L hℓ ι τ θ hpair hθfam i c _ _

end LinkedRings

namespace PureBraid

variable {n : ℕ}

/-- The copy goes to the last place. -/
theorem copyLast_symm_succ (i : Fin n) : (copyLast i).symm i.succ = Fin.last n := by
  rw [Equiv.symm_apply_eq]
  simp [copyLast, finSuccEquiv'_at]

/-- The others keep their places. -/
theorem copyLast_symm_succAbove (i j : Fin n) :
    (copyLast i).symm (i.succ.succAbove j) = j.castSucc := by
  rw [Equiv.symm_apply_eq, copyLast, Equiv.trans_apply,
    finSuccEquiv'_below (Fin.castSucc_lt_last j), finSuccEquiv'_symm_some]

end PureBraid

namespace CylinderLie

open TangleB TangleB.RibbonCat LinkedRings PureBraid ChordDiagram
open ChordDiagram.DrinfeldKohnoLieAlgebra

variable {g : ℕ}

/-- **Forms from plats**: congruent plugged plats of two frames give congruent forms. -/
theorem yEquivalent_of_slotEq_plug {k n n' : ℕ} {col : Fin n → LeafSite g n}
    {col' : Fin n' → LeafSite g n'} {c : ↥(PureBraidGroup n)} {c' : ↥(PureBraidGroup n')}
    {u v : Cylinder g} (hu : IsFrameForm col ↑c u) (hv : IsFrameForm col' ↑c' v)
    (hℓ : (frameBands g).length = 2 * (g + g))
    (h : SlotEq (presentedUpTo g g k (v := pairSigns g) (u := pairSigns g))
      (plug (cup true) (cap' true) c
        (framedPlat (cap' true) (frameBands g) hℓ (frameEnds g) (frameTops g) twistPowApp
          (two_mul_frame g n ▸ frameLegsBraid col) fun a => frameTwists col (Fin.natAdd g a)))
      (plug (cup true) (cap' true) c'
        (framedPlat (cap' true) (frameBands g) hℓ (frameEnds g) (frameTops g) twistPowApp
          (two_mul_frame g n' ▸ frameLegsBraid col') fun a =>
            frameTwists col' (Fin.natAdd g a)))) :
    YEquivalent k u v := by
  obtain ⟨R, X, hR, hX, hu⟩ := hu
  obtain ⟨R', X', hR', hX', hv⟩ := hv
  obtain ⟨WR, _, hP, hb⟩ := hR.exists_leafPlat
  obtain ⟨WR', _, hP', hb'⟩ := hR'.exists_leafPlat
  show YkEquivalent k u.1 v.1
  rw [hu, hv]
  refine withCap_plug_congr hP hP' hX hX' fun hW hW' E => ?_
  rw [hb, hb', leafPlat_frame_eq hℓ col, leafPlat_frame_eq hℓ col']
  exact slotEq_apply (h.comp_left E)

section Moves

variable (k : ℕ+) (hℓ : (frameBands g).length = 2 * (g + g))
  (hlin : ∀ (n : ℕ) (c : ↥(PureBraidGroup n)) (x y : ↥(PureBraidGroup (2 * (g + g) + 2 * n))) t,
    c ∈ pureLCS n k → SameLinking (2 * (g + g)) x y →
      SlotEq (presentedUpTo g g ((k : ℕ) + 1) (v := pairSigns g) (u := pairSigns g))
        (plug (cup true) (cap' true) c (framedPlat (cap' true) (frameBands g) hℓ (frameEnds g)
          (frameTops g) twistPowApp x t))
        (plug (cup true) (cap' true) c (framedPlat (cap' true) (frameBands g) hℓ (frameEnds g)
          (frameTops g) twistPowApp y t)))

include hlin in
/-- **A leaf of a frame doubled**: two braids of bands and leaves joined by slides, linking and
one split. -/
theorem slotEq_plug_frame_double {n : ℕ} {c : ↥(PureBraidGroup n)} (hc : c ∈ pureLCS n k)
    (i : Fin n) {x : ↥(PureBraidGroup (2 * (g + g) + 2 * n))} {t : Fin n → ℤ}
    {y : ↥(PureBraidGroup (2 * (g + g) + 2 * (n + 1)))} {t' : Fin (n + 1) → ℤ}
    {l : List (Fin (2 * (g + g) + 2 * n) × Fin (2 * (g + g) + 2 * n) × Bool)}
    (hx : LeafMoves (2 * (g + g)) (consecutivePairs (g + g)) x t (twists l) t (MonoidHom.id _) id)
    (hy : LeafMoves (2 * (g + g)) (consecutivePairs (g + g))
      (twists (l.map fun z => (splitPlace _ i z.1, splitPlace _ i z.2.1, z.2.2))) t' y t'
      (MonoidHom.id _) id)
    (hi : t i = t' i.castSucc + t' i.succ)
    (hne : ∀ j, j ≠ i → t' (i.succ.succAbove j) = t j) :
    SlotEq (presentedUpTo g g ((k : ℕ) + 1) (v := pairSigns g) (u := pairSigns g))
      (plug (cup true) (cap' true) c (framedPlat (cap' true) (frameBands g) hℓ (frameEnds g)
        (frameTops g) twistPowApp x t))
      (plug (cup true) (cap' true) (doubleAt i c) (framedPlat (cap' true) (frameBands g) hℓ
        (frameEnds g) (frameTops g) twistPowApp y t')) := by
  refine slotEq_plug_doubleAt (cup true) (cap' true) (cup false)
    (snake_of_zigzag _ _ cup_false_cap'_true) (frameBands g) hℓ (frameEnds g) (frameTops g)
    twistPowApp
    (fun σ B F => slotEq_presentedUpTo_of_presentsHom _ (presentsHom_linkedPair' σ B F))
    (fun a b => ?_) (twistPowApp_zero _) isEventFamily_presentedUpTo_twistPowApp
    (fun n c => c ∈ pureLCS n k) (fun _ c i hc => Subgroup.map_mem_lowerCentralSeries _ le_top hc)
    hlin (fun n c x t u v w e hc huv hu hv hw =>
      slotEq_plug_slide_frame twistPowApp hℓ (adm := fun n c => c ∈ pureLCS n k) hlin n c x t u v
        w e hc huv hu hv hw) hc i hx hy hi hne
  simp only [twistPowApp_pt]
  rw [add_comm, zpow_add]
  rfl

end Moves

/-- **Maps of forms from plats**: congruent plats with the copies of the leaves adjacent, then
renamed. -/
theorem hasLeafMap_of_doublings {T : CongruenceFiltration (Cylinder g)} (hT : IsYFiltration T)
    (k : ℕ+)
    (hrename : ∀ {n m : ℕ} (col : Fin m → LeafSite g m), IsFramePlaces col →
      ∀ (f : Fin n → Fin m),
      Function.Injective f → ∀ (h : n ≤ m) (β : BraidGroup m),
      (∀ a, BraidGroup.toPerm m β (Fin.castLE h a) = f a) →
      ∀ c ∈ pureLCS n k, ∀ u v : Cylinder g,
        IsFrameForm (fun a => (col (f a)).restrict f) ↑c u →
        IsFrameForm col ↑(renameAlong h β c) v → T.rel ((k : ℕ) + 1) u v)
    (hℓ : (frameBands g).length = 2 * (g + g))
    {n m : ℕ} {col : Fin n → LeafSite g n} {col' : Fin m → LeafSite g m}
    (hcol' : IsFramePlaces col')
    {ψ : ↥(PureBraidGroup n) →* ↥(PureBraidGroup m)} {π : Fin m → Fin n} (hψ : IsDoublings ψ π)
    (f : Equiv.Perm (Fin m))
    (hslot : ∀ c ∈ pureLCS n k,
      SlotEq (presentedUpTo g g ((k : ℕ) + 1) (v := pairSigns g) (u := pairSigns g))
        (plug (cup true) (cap' true) c
          (framedPlat (cap' true) (frameBands g) hℓ (frameEnds g) (frameTops g) twistPowApp
            (two_mul_frame g n ▸ frameLegsBraid col) fun a => frameTwists col (Fin.natAdd g a)))
        (plug (cup true) (cap' true) (ψ c)
          (framedPlat (cap' true) (frameBands g) hℓ (frameEnds g) (frameTops g) twistPowApp
            (two_mul_frame g m ▸ frameLegsBraid fun a => (col' (f a)).restrict f) fun a =>
              frameTwists (fun a => (col' (f a)).restrict f) (Fin.natAdd g a))))
    {θ : DrinfeldKohnoLieAlgebra ℚ n →ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ m}
    (hθ : ∀ p q, p ≠ q → θ (genFamily ℚ p q) =
      ∑ a ∈ ChordRoot.strandsOver (π ∘ f.symm) p, ∑ b ∈ ChordRoot.strandsOver (π ∘ f.symm) q,
        genFamily ℚ a b) :
    HasLeafMap T k θ col col' := by
  obtain ⟨β, hβ⟩ := BraidGroup.toPerm_surjective m f
  refine ⟨(renameAlong le_rfl β).comp ψ, fun s t hst => ?_, fun c hc u v hu hv => ?_⟩
  · obtain ⟨φ, hφ, -⟩ := ChordRoot.exists_rename (R := ℚ) (BraidGroup.toPerm m β).injective
    rw [infinitesimalClass_pureA hst.ne, ← genFamily_of_ne ℚ hst.ne, hθ s t hst.ne,
      renameAlong, MonoidHom.comp_apply, MonoidHom.comp_apply, PureBraidGroup.inclLE_self,
      MonoidHom.id_apply, MulEquiv.coe_toMonoidHom,
      DeepBraid.infinitesimalClass_conjNormal β φ hφ (Subgroup.mem_top _),
      hψ.infinitesimalClass_pureA hst.ne, map_sum]
    have hmem : ∀ p x, x ∈ ChordRoot.strandsOver π p ↔
        f x ∈ ChordRoot.strandsOver (π ∘ f.symm) p := fun p x => by
      simp [ChordRoot.strandsOver]
    refine Finset.sum_equiv f (hmem s) fun a _ => ?_
    rw [map_sum]
    exact Finset.sum_equiv f (hmem t) fun b _ => (hφ a b).trans (by rw [hβ])
  · have hψc : ψ c ∈ pureLCS m k := Subgroup.map_mem_lowerCentralSeries ψ le_top hc
    obtain ⟨w, hw⟩ := exists_frameForm k _ (hcol'.restrict f.injective) (ψ c) hψc
    have h₁ : T.rel ((k : ℕ) + 1) u w :=
      (hT.2 ⟨_, Nat.succ_pos _⟩ u w).2 (yEquivalent_of_slotEq_plug hu hw hℓ (hslot c hc))
    exact (T.rel _).trans h₁ (hrename col' hcol' f f.injective le_rfl β
      (fun a => by rw [hβ]; rfl) (ψ c) hψc w v hw hv)

variable {n : ℕ}

/-- The second copy, at the place after the first. -/
theorem restrict_doubleLeaf_succ (col : Fin n → LeafSite g n) (i : Fin n)
    (u v : LeafSite g (n + 1)) :
    (doubleLeaf col i u v ((copyLast i).symm i.succ)).restrict (copyLast i).symm =
      v.restrict (copyLast i).symm := by
  rw [copyLast_symm_succ, doubleLeaf, Fin.lastCases_last]

/-- The first copy. -/
theorem restrict_doubleLeaf_castSucc (col : Fin n → LeafSite g n) (i : Fin n)
    (u v : LeafSite g (n + 1)) :
    (doubleLeaf col i u v ((copyLast i).symm i.castSucc)).restrict (copyLast i).symm =
      u.restrict (copyLast i).symm := by
  rw [← Fin.succAbove_succ_self i, copyLast_symm_succAbove, doubleLeaf, Fin.lastCases_castSucc,
    Function.update_self]

/-- The other leaves. -/
theorem restrict_doubleLeaf_other (col : Fin n → LeafSite g n) {i j : Fin n} (hj : j ≠ i)
    (u v : LeafSite g (n + 1)) :
    (doubleLeaf col i u v ((copyLast i).symm (i.succ.succAbove j))).restrict (copyLast i).symm =
      (col j).move i.succ.succAbove := by
  rw [copyLast_symm_succAbove, doubleLeaf, Fin.lastCases_castSucc, Function.update_of_ne hj]
  cases col j with
  | pair b σ =>
    show (LeafSite.pair b.castSucc σ).restrict _ = LeafSite.pair (i.succ.succAbove b) σ
    have h : ∃ a, (copyLast i).symm a = b.castSucc := ⟨_, copyLast_symm_succAbove i b⟩
    rw [LeafSite.restrict, dif_pos h]
    congr 1
    exact (copyLast i).symm.injective (h.choose_spec.trans (copyLast_symm_succAbove i b).symm)
  | _ => rfl

/-- **A doubled leaf**: the forms at `col` and at its doubled places, when the braids of the two
frames have, modulo slides and with the legs forgotten, the twists of one list, the second after
the split of the leaf. -/
theorem hasLeafMap_doubleLeaf {T : CongruenceFiltration (Cylinder g)} (hT : IsYFiltration T)
    (k : ℕ+) (hℓ : (frameBands g).length = 2 * (g + g))
    (hlin : ∀ (n : ℕ) (c : ↥(PureBraidGroup n)) (x y : ↥(PureBraidGroup (2 * (g + g) + 2 * n))) t,
      c ∈ pureLCS n k → SameLinking (2 * (g + g)) x y →
        SlotEq (presentedUpTo g g ((k : ℕ) + 1) (v := pairSigns g) (u := pairSigns g))
          (plug (cup true) (cap' true) c (framedPlat (cap' true) (frameBands g) hℓ (frameEnds g)
            (frameTops g) twistPowApp x t))
          (plug (cup true) (cap' true) c (framedPlat (cap' true) (frameBands g) hℓ (frameEnds g)
            (frameTops g) twistPowApp y t)))
    (hrename : ∀ {n m : ℕ} (col : Fin m → LeafSite g m), IsFramePlaces col →
      ∀ (f : Fin n → Fin m), Function.Injective f → ∀ (h : n ≤ m) (β : BraidGroup m),
      (∀ a, BraidGroup.toPerm m β (Fin.castLE h a) = f a) →
      ∀ c ∈ pureLCS n k, ∀ u v : Cylinder g,
        IsFrameForm (fun a => (col (f a)).restrict f) ↑c u →
        IsFrameForm col ↑(renameAlong h β c) v → T.rel ((k : ℕ) + 1) u v)
    {n : ℕ} {col : Fin n → LeafSite g n} (i : Fin n) {u v : LeafSite g (n + 1)}
    (huv : IsFramePlaces (doubleLeaf col i u v))
    {t : Fin n → ℤ} (ht : t = fun a => frameTwists col (Fin.natAdd g a))
    {t' : Fin (n + 1) → ℤ}
    (ht' : t' = fun a => frameTwists (fun a => (doubleLeaf col i u v ((copyLast i).symm a)).restrict
      (copyLast i).symm) (Fin.natAdd g a))
    (hi : t i = t' i.castSucc + t' i.succ)
    {y : ↥(PureBraidGroup (2 * (g + g) + 2 * (n + 1)))}
    (hy : y = two_mul_frame g (n + 1) ▸ frameLegsBraid fun a =>
      (doubleLeaf col i u v ((copyLast i).symm a)).restrict (copyLast i).symm)
    (hl : ∃ l : List (Fin (2 * (g + g) + 2 * n) × Fin (2 * (g + g) + 2 * n) × Bool),
      LeafMoves (2 * (g + g)) (consecutivePairs (g + g))
        (two_mul_frame g n ▸ frameLegsBraid col) t (twists l) t (MonoidHom.id _) id ∧
      LeafMoves (2 * (g + g)) (consecutivePairs (g + g))
        (twists (l.map fun z => (splitPlace _ i z.1, splitPlace _ i z.2.1, z.2.2))) t' y t'
        (MonoidHom.id _) id)
    {θ : DrinfeldKohnoLieAlgebra ℚ n →ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ (n + 1)}
    (hθ : ∀ p q, p ≠ q → θ (genFamily ℚ p q) = ∑ a ∈ ChordRoot.strandsOver (ChordRoot.doubling i) p,
      ∑ b ∈ ChordRoot.strandsOver (ChordRoot.doubling i) q, genFamily ℚ a b) :
    HasLeafMap T k θ col (doubleLeaf col i u v) := by
  refine hasLeafMap_of_doublings hT k hrename hℓ huv ((IsDoublings.refl n).step i)
    (copyLast i).symm (fun c hc => ?_) ?_
  · obtain ⟨l, h₁, h₂⟩ := hl
    have hne : ∀ j, j ≠ i → t' (i.succ.succAbove j) = t j := fun j hj => by
      rw [ht, ht']
      simp only [frameTwists, Fin.addCases_right, restrict_doubleLeaf_other col hj u v]
      cases col j <;> rfl
    subst ht ht' hy
    exact slotEq_plug_frame_double k hℓ hlin hc i h₁ h₂ hi hne
  · intro p q hpq
    rw [hθ p q hpq, show (id ∘ i.predAbove) ∘ (copyLast i).symm.symm = ChordRoot.doubling i from
      funext fun x => predAbove_copyLast i x]

end CylinderLie

end FiniteTypeFoundations

end
