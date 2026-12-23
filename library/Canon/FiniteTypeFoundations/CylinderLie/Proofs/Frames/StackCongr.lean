/-
Plats of clasps which differ by crossed clasps, with caps under their leaves.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.FramePlat
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.CrossedBlocks
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.Glue
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.PresentedPairs
import Canon.Lemmas.Braid.Combing.Generation
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ForgetFrames

/-!
# Crossed clasps under caps

Two plats on the strands of a frame, with the same framings, which differ by twists of legs of
leaves of two families, are congruent modulo the sum of the depths of the two braids in the caps
under their leaves: carried to the end, the legs of the leaves are the legs of a plat of leaves, in
which crossed clasps cost that sum.

## Main results

* `FiniteTypeFoundations.CylinderLie.legsLast_mem_normalClosure`: crossed clasps carried.
* `FiniteTypeFoundations.CylinderLie.withCap_plat_congr`, `withCap_stack_congr`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Braid
open Autonomous.WordCat (Slab IsPath)
open Braid.BraidGroup (toPerm σNat)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ} {v u : List Bool}

/-- A relation of the presented classes holds for them up to `Y_k`-equivalence. -/
theorem slotEq_presentedUpTo_of_presentsHom (k : ℕ) {X Y : RibbonCat} {x y : X ⟶ Y}
    (h : SlotEq (fun φ : ofList v ⟶ ofList u => {a : CobordismClass g f | PresentsHom φ a}) x y) :
    SlotEq (presentedUpTo g f k (v := v) (u := u)) x y :=
  fun L R a b => congrArg (fun s => {c | ∃ d, d ∈ s ∧ YkEquivalent k c d}) (h L R a b)

namespace CylinderLie

variable {m n : ℕ}

/-- Crossed clasps are crossed clasps when the legs of the leaves come last. -/
theorem legsLast_mem_normalClosure (g m n : ℕ) {x y : ↥(PureBraidGroup (2 * (g + (m + n) + g)))}
    (h : x⁻¹ * y ∈ Subgroup.normalClosure {z : ↥(PureBraidGroup (2 * (g + (m + n) + g))) |
      ∃ a ∈ leafStrands g (m + n) 0 m, ∃ b ∈ leafStrands g (m + n) m (m + n),
        (z : BraidGroup _) = PureBraidGroup.A a b}) :
    (legsLastBraid x)⁻¹ * legsLastBraid y ∈
      Subgroup.normalClosure {z : ↥(PureBraidGroup (2 * (g + (m + n) + g))) |
        ∃ a b : Fin (2 * (g + (m + n) + g)), (frameBands g).length ≤ a.val ∧
          a.val < (frameBands g).length + 2 * m ∧ (frameBands g).length + 2 * m ≤ b.val ∧
            (z : BraidGroup _) = PureBraidGroup.A a b} := by
  set Γ := carryCups g (m + n) with hΓ
  let φ := MulAut.conjNormal (H := PureBraidGroup (2 * (g + (m + n) + g))) Γ⁻¹
  have hφ : ∀ z, legsLastBraid z = φ z := fun z => Subtype.ext (by
    simp only [φ, MulAut.conjNormal_apply, legsLastBraid, inv_inv, ← hΓ])
  rw [hφ, hφ, ← map_inv, ← map_mul]
  set S' := {z : ↥(PureBraidGroup (2 * (g + (m + n) + g))) |
    ∃ a b : Fin (2 * (g + (m + n) + g)), (frameBands g).length ≤ a.val ∧
      a.val < (frameBands g).length + 2 * m ∧ (frameBands g).length + 2 * m ≤ b.val ∧
        (z : BraidGroup _) = PureBraidGroup.A a b}
  refine Subgroup.normalClosure_le_normal
    (N := (Subgroup.normalClosure S').comap φ.toMonoidHom) ?_ h
  rintro z ⟨a, ha, b, hb, hz⟩
  simp only [leafStrands, Finset.mem_filter, Finset.mem_univ, true_and, Nat.add_zero] at ha hb
  have hlen : (frameBands g).length = 4 * g := by simp [frameBands, length_legsList]; omega
  -- the carried leg stands `2 g` later
  have hw := positions_braidWordOf (N := 2 * (g + (m + n) + g))
    (l := shiftBy (2 * g) (blockWord true (2 * g) (2 * (m + n)))) fun c hc => lt_of_mem_carry hc
  have hwΓ : BraidGroup.mk _ (FreeGroup.mk (braidWordOf (2 * (g + (m + n) + g))
      (shiftBy (2 * g) (blockWord true (2 * g) (2 * (m + n)))))) = Γ :=
    mk_braidWordOf _
  have hπ : ∀ p : Fin (2 * (g + (m + n) + g)), ∀ hp : 2 * g ≤ p.val,
      ∀ hp' : p.val < 2 * (g + (m + n)),
        toPerm _ Γ⁻¹ p = ⟨p.val + 2 * g, by omega⟩ := fun p hp hp' => by
    rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, Fin.ext_iff, ← hwΓ,
      toPerm_blockWord hw (by omega)]
    simp only
    split_ifs <;> omega
  obtain ⟨q, hq, e⟩ := Combing.exists_conj_A Γ⁻¹ a b
  rw [hπ a ha.1 (by omega), hπ b (by omega) hb.2, inv_inv] at e
  show φ z ∈ Subgroup.normalClosure S'
  have hmem := (Subgroup.normalClosure_normal (s := S')).conj_mem
    ⟨_, PureBraidGroup.A_mem ⟨a.val + 2 * g, by omega⟩ ⟨b.val + 2 * g, by omega⟩⟩
    (Subgroup.subset_normalClosure ⟨_, _, by rw [hlen]; simp only; omega,
      by rw [hlen]; simp only; omega, by rw [hlen]; simp only; omega, rfl⟩) ⟨q, hq⟩
  refine (?_ : φ z = _) ▸ hmem
  apply Subtype.ext
  simp only [φ, MulAut.conjNormal_apply, hz, inv_inv, Subgroup.coe_mul, InvMemClass.coe_inv]
  exact e

/-- **Crossed twists under deep caps cost the sum of the depths**, for plats of pure braids with
equal framings. -/
theorem withCap_plat_congr {g : ℕ} (i j : ℕ+) {c : ↥(PureBraidGroup m)} {d : ↥(PureBraidGroup n)}
    (hc : c ∈ pureLCS m i) (hd : d ∈ pureLCS n j) {X : LagrangianClass (m + n) 0}
    (hX : IsSlotCap ↑(besideBraid c d) X)
    {ts : Fin (g + (m + n)) → ℤ} (hts : ∀ i : Fin g, ts (Fin.castAdd (m + n) i) = 0)
    {R R' : LagrangianClass g (g + (m + n))}
    {v v' : List (Fin (2 * (g + (m + n) + g) - 1) × Bool)}
    {x y : ↥(PureBraidGroup (2 * (g + (m + n) + g)))}
    (hv : BraidGroup.mk _ (FreeGroup.mk v) = x.1) (hv' : BraidGroup.mk _ (FreeGroup.mk v') = y.1)
    (hR : IsPlatClass ts (positions v) R.1) (hR' : IsPlatClass ts (positions v') R'.1)
    (h : x⁻¹ * y ∈ Subgroup.normalClosure {z : ↥(PureBraidGroup (2 * (g + (m + n) + g))) |
      ∃ a ∈ leafStrands g (m + n) 0 m, ∃ b ∈ leafStrands g (m + n) m (m + n),
        (z : BraidGroup _) = PureBraidGroup.A a b}) :
    YkEquivalent ((i : ℕ) + j) (withCap R X).1 (withCap R' X).1 := by
  refine withCap_plug_congr hR hR' hX hX fun hW hW' E => ?_
  rw [capBody_platSlabs hts hv hW, capBody_platSlabs hts hv' hW']
  have hs := (plug_leafPlat_congr_crossed (η := cup true) (ev := cap' true)
    (Ψ := presentedUpTo g g ((i : ℕ) + j) (v := pairSigns g) (u := pairSigns g))
    (fun σ B F => slotEq_presentedUpTo_of_presentsHom _ (presentsHom_linkedPair' σ B F))
    (i := (i : ℕ)) (j := j) j.pos
    (fun _ _ hφ => slotEq_presentedUpTo_of_isDeepMap (by have := i.pos; omega) hφ)
    (length_frameBands g (m + n)) (frameEnds g) (frameTops g)
    (fun a => framedCap (ts (Fin.natAdd g a)))
    hc hd (legsLast_mem_normalClosure g m n h)).comp_left E
  have key : ∀ φ : ofList (pairSigns g) ⟶ ofList (pairSigns g),
      ((λ_ _).inv ≫ (ρ_ _).inv) ≫ (𝟙_ RibbonCat ◁ φ) ▷ 𝟙_ RibbonCat ≫
        ((ρ_ _).hom ≫ (λ_ _).hom) = φ := fun φ => by monoidal
  have := hs (𝟙_ RibbonCat) (𝟙_ RibbonCat)
    ((λ_ (ofList (pairSigns g))).inv ≫ (ρ_ _).inv)
    ((ρ_ _).hom ≫ (λ_ (ofList (pairSigns g))).hom)
  rwa [key, key] at this

/-- **Crossed clasps under deep caps cost the sum of the depths**: the case of plats of clasps. -/
theorem withCap_stack_congr {g : ℕ} (i j : ℕ+) {c : ↥(PureBraidGroup m)}
    {d : ↥(PureBraidGroup n)} (hc : c ∈ pureLCS m i) (hd : d ∈ pureLCS n j)
    {X : LagrangianClass (m + n) 0} (hX : IsSlotCap ↑(besideBraid c d) X)
    {ts : Fin (g + (m + n)) → ℤ} (hts : ∀ i : Fin g, ts (Fin.castAdd (m + n) i) = 0)
    {R R' : LagrangianClass g (g + (m + n))} {l l' : List (ℕ × ℕ)}
    (hR : IsPlatClass ts (l.flatMap fun pq => claspAt pq.1 pq.2) R.1)
    (hR' : IsPlatClass ts (l'.flatMap fun pq => claspAt pq.1 pq.2) R'.1)
    (hl : ∀ pq ∈ l ++ l', pq.1 < pq.2 ∧ pq.2 < 2 * (g + (m + n) + g))
    (h : ((l.reverse.map (claspBraid _)).prod)⁻¹ * (l'.reverse.map (claspBraid _)).prod ∈
      Subgroup.normalClosure {z : ↥(PureBraidGroup (2 * (g + (m + n) + g))) |
        ∃ a ∈ leafStrands g (m + n) 0 m, ∃ b ∈ leafStrands g (m + n) m (m + n),
          (z : BraidGroup _) = PureBraidGroup.A a b}) :
    YkEquivalent ((i : ℕ) + j) (withCap R X).1 (withCap R' X).1 := by
  obtain ⟨w, hw, hwk⟩ := exists_word_claspBraids l fun x hx => hl x (List.mem_append_left _ hx)
  obtain ⟨w', hw', hwk'⟩ :=
    exists_word_claspBraids l' fun x hx => hl x (List.mem_append_right _ hx)
  rw [IsPlatClass, ← hw] at hR
  rw [IsPlatClass, ← hw'] at hR'
  exact withCap_plat_congr i j hc hd hX hts hwk hwk' hR hR' h

end CylinderLie

end FiniteTypeFoundations

end
