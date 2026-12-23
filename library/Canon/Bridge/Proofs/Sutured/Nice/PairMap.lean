/-
The dart map of a pair of smooth families as the map of its system of curves.
-/
import Canon.Bridge.Proofs.Sutured.Nice.LineIso
import Canon.Bridge.Proofs.Sutured.Nice.DartSquares
import Canon.Bridge.Proofs.Sutured.Nice.PairQuarters
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DiagramMap
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerRegions

/-!
# The map of a pair read in its system

The corners of a pair correspond to the darts of its system, edges to edges, axes to axes and
regions to regions.  With a base point in each marked region the two square maps are isomorphic.

## Main definitions and results

* `Sutured.Nice.pairDartEquiv`: the correspondence of the darts.
* `Sutured.Nice.regionSet_pairDart`: the regions agree.
* `Sutured.Nice.exists_basePoints`: a base point in each marked region.
* `Sutured.Nice.pairIso`: the isomorphism.
-/

noncomputable section

open Set Filter Topology Function Canon.Floer.Heegaard
open scoped Manifold ContDiff Real

namespace Sutured.Nice

variable {M : Type*} {F : Frame M} {d k : ℕ} {P : FloerAnalysis.Cells.CurvePair F.Closed d}
  {w : Fin k → F.Closed} (G : (pairSystem P w).CurveFrame F.orientation)
  (hcore : ∀ a i t, G.core a i t = P.path (!a) i (2 * π * t))

/-- The turn back in a dart map of a pair. -/
theorem dartMap_rot_symm (e : P.Dart) : P.dartMap.rot.symm e = (e.1, e.2 - 1) := by
  rw [Equiv.symm_apply_eq, FloerAnalysis.Cells.CurvePair.dartMap_rot, sub_add_cancel]

include hcore

/-- The corner before a corner lies across the axis of the edge between them. -/
theorem pairDart_rot_symm (e : P.Dart) :
    pairDart P w G.isTransverse (P.dartMap.rot.symm e) =
      (pairSystem P w).flipDart (!P.family e) (pairDart P w G.isTransverse e) := by
  have h₀ := dartAt_pairDart G hcore e (P.forward e)
  have h₁ := dartAt_pairDart G hcore e (!P.forward e)
  rw [if_pos rfl] at h₀
  rw [if_neg (Bool.not_ne_self _)] at h₁
  exact h₁.eq h₀.flip_side

/-- The corner after a corner lies across the other axis. -/
theorem pairDart_rot (e : P.Dart) :
    pairDart P w G.isTransverse (P.dartMap.rot e) =
      (pairSystem P w).flipDart (P.family e) (pairDart P w G.isTransverse e) := by
  have h := pairDart_rot_symm G hcore (P.dartMap.rot e)
  rw [Equiv.symm_apply_apply, ← FloerAnalysis.Cells.CurvePair.dartMap_colour, P.dartMap.colour_rot,
    Bool.not_not, FloerAnalysis.Cells.CurvePair.dartMap_colour] at h
  rw [h]
  exact Prod.ext rfl (CurveSystem.flipSide_flipSide _ _).symm

/-- Different corners are different darts. -/
theorem pairDart_injective : Injective (pairDart P w G.isTransverse) := by
  rintro ⟨p, j⟩ ⟨p', j'⟩ h
  obtain rfl : p = p' := congrArg Prod.fst h
  set g : ZMod 4 → Fin 4 := fun i => pairQuadrant P w G.isTransverse (p, i)
  have hstep : ∀ i, g (i + 1) = CurveSystem.flipSide (FloerAnalysis.Cells.endFamily i) (g i) :=
    fun i => congrArg Prod.snd (pairDart_rot G hcore (p, i))
  have h1 := hstep 0
  have h2 := hstep 1
  have h3 := hstep 2
  rw [zero_add] at h1
  rw [show (1 : ZMod 4) + 1 = 2 from rfl, h1] at h2
  rw [show (2 : ZMod 4) + 1 = 3 from rfl, h2] at h3
  have key : ∀ q : Fin 4,
      let q₁ := CurveSystem.flipSide (FloerAnalysis.Cells.endFamily 0) q
      let q₂ := CurveSystem.flipSide (FloerAnalysis.Cells.endFamily 1) q₁
      q ≠ q₁ ∧ q ≠ q₂ ∧ q ≠ CurveSystem.flipSide (FloerAnalysis.Cells.endFamily 2) q₂ ∧
        q₁ ≠ q₂ ∧ q₁ ≠ CurveSystem.flipSide (FloerAnalysis.Cells.endFamily 2) q₂ ∧
        q₂ ≠ CurveSystem.flipSide (FloerAnalysis.Cells.endFamily 2) q₂ := by decide
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key (g 0)
  rw [← h1] at k1 k2 k3 k4 k5 k6
  rw [← h1] at h2 h3
  rw [← h2] at k2 k3 k4 k5 k6 h3
  rw [← h3] at k3 k5 k6
  have hq : g j = g j' := congrArg Prod.snd h
  refine Prod.ext rfl (show j = j' from ?_)
  rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
    rcases Manifold3.quarter_cases j' with rfl | rfl | rfl | rfl <;>
    first
      | rfl
      | exact absurd hq ‹_›
      | exact absurd hq.symm ‹_›

/-- The corners of a pair are the darts of its system. -/
def pairDartEquiv : P.Dart ≃ (pairSystem P w).Dart :=
  Equiv.ofBijective (pairDart P w G.isTransverse) <| by
    have := G.finite_crossings.to_subtype
    refine (Nat.bijective_iff_injective_and_card _).2 ⟨pairDart_injective G hcore, ?_⟩
    rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod 4),
      Nat.card_eq_fintype_card (α := Fin 4), ZMod.card, Fintype.card_fin]
    rfl

/-- An edge of a pair is an edge of its system. -/
theorem edgeStep_pairDart (e : P.Dart) :
    G.edgeStep (!P.family e) (pairDart P w G.isTransverse e) =
      pairDart P w G.isTransverse (P.dartMap.next e) := by
  refine CurveSystem.CurveFrame.edgeStep_eq ?_
  obtain ⟨hc, hv, hi, he⟩ := P.flipDart_spec e
  obtain ⟨hl, -, hno⟩ := P.len_spec e
  set f := P.flipDart e
  have h₀ := dartAt_pairDart G hcore e (P.forward e)
  have h₁ := dartAt_pairDart G hcore f (P.forward e)
  rw [if_pos rfl] at h₀
  rw [hv, hc, hi, if_neg (Bool.not_ne_self _).symm, dartMap_rot_symm] at h₁
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he
  have h₂ := h₁.add_int (-n)
  rw [← P.dartMap_next] at h₂
  have hsgn : FloerAnalysis.Cells.sgn (P.forward e) = Nice.sgn (P.forward e) := by
    cases P.forward e <;> rfl
  have ht : P.angleOf f / (2 * π) + ((-n : ℤ) : ℝ) =
      P.angleOf e / (2 * π) + Nice.sgn (P.forward e) * (P.len e / (2 * π)) := by
    rw [hn, FloerAnalysis.Cells.CurvePair.farAngle, hsgn]
    push_cast
    field_simp
    ring
  rw [ht] at h₂
  refine ⟨_, _, _, _, _, ?_, ?_, h₀, h₂⟩
  · rw [add_sub_cancel_left, ← mul_assoc, Nice.sgn_mul_self, one_mul]
    positivity
  · intro x hx1 hx2 hx
    refine hno (Nice.sgn (P.forward e) * (2 * π * x - P.angleOf e)) ⟨?_, ?_⟩ ?_
    · have := mul_pos Real.two_pi_pos hx1
      field_simp at this ⊢
      linarith
    · have := mul_pos Real.two_pi_pos hx2
      rw [mul_sub, mul_add, ← mul_assoc (Nice.sgn _) (Nice.sgn _), Nice.sgn_mul_self] at this
      field_simp at this
      linarith
    · rw [hsgn, ← mul_assoc, Nice.sgn_mul_self, one_mul, add_sub_cancel]
      have h := hx
      simp only [CurveSystem.CurveFrame.times, mem_ofPred_eq, hcore, Bool.not_not] at h
      exact h

/-- An edge seen from its other end. -/
theorem edgeStep_pairDart_symm (e : P.Dart) :
    G.edgeStep (P.family e) (pairDart P w G.isTransverse e) =
      pairDart P w G.isTransverse (P.dartMap.next.symm e) := by
  have h := edgeStep_pairDart G hcore (P.dartMap.next.symm e)
  rw [← FloerAnalysis.Cells.CurvePair.dartMap_colour, colour_next_symm, Bool.not_not,
    Equiv.apply_symm_apply, FloerAnalysis.Cells.CurvePair.dartMap_colour] at h
  rw [← h]
  exact G.involutive_edgeStep _ _

/-- The parity of a dart is the family of the edge to the right of its corner. -/
theorem parity_pairDart (e : P.Dart) :
    decide ((pairDart P w G.isTransverse e).2.val % 2 = 1) = P.family e := by
  have h := dartAt_pairDart G hcore e (P.forward e)
  rw [if_pos rfl] at h
  rw [h.parity]
  cases P.family e <;> simp

/-- The region of a dart is the region of its corner. -/
theorem regionSet_pairDart (e : P.Dart) :
    (pairSystem P w).regionSet
        (CurveSystem.dartRegion G.isTransverse (pairDart P w G.isTransverse e)) =
      P.cornerRegion e := by
  have hd := dartAt_pairDart G hcore e (P.forward e)
  rw [if_pos rfl] at hd
  have hq := eventually_band_mem_quarter G hcore e (P.forward e)
  rw [if_pos rfl] at hq
  obtain ⟨u, ⟨hu1, hu2⟩, hupos⟩ := (((CurveSystem.CurveFrame.tendsto_sgn_mul
    (P.forward e)).eventually (hd.2.and hq)).and
      (CurveSystem.CurveFrame.eventually_sgn_mul_pos (P.forward e))).exists
  obtain ⟨s, ⟨hs1, hs2⟩, hspos⟩ := (((CurveSystem.CurveFrame.tendsto_sgn_mul
    (P.forward e)).eventually (hu1.and hu2)).and
      (CurveSystem.CurveFrame.eventually_sgn_mul_pos (P.forward e))).exists
  rw [CurveSystem.regionSet_eq_connectedComponentIn (CurveSystem.mem_regionSet_dartRegion _ _
    (hs1 hupos hspos).1 (hs1 hupos hspos).2), complement_pairSystem]
  exact (connectedComponentIn_eq (P.quarter_subset_cornerRegion e (hs2 hupos hspos))).symm

omit G hcore in
/-- A base point in each marked region. -/
theorem exists_basePoints (P : FloerAnalysis.Cells.CurvePair F.Closed d) (W : Set F.Closed) :
    ∃ (k : ℕ) (w : Fin k → F.Closed), (∀ i, w i ∈ P.off) ∧
      ∀ e, (∃ i, w i ∈ P.cornerRegion e) ↔ P.IsMarked W e := by
  obtain ⟨k, ⟨g⟩⟩ := Finite.exists_equiv_fin {e : P.Dart // P.IsMarked W e}
  refine ⟨k, fun i => P.cornerPoint (g.symm i).1, fun i => P.cornerPoint_mem_off _,
    fun e => ⟨fun ⟨i, hi⟩ => ?_, fun he => ⟨g ⟨e, he⟩, ?_⟩⟩⟩
  · have h : ¬ Disjoint (P.cornerRegion (g.symm i).1) W := (g.symm i).2
    rwa [show P.cornerRegion (g.symm i).1 = P.cornerRegion e from
      (connectedComponentIn_eq hi).symm] at h
  · simp only [Equiv.symm_apply_apply]
    exact P.quarter_subset_cornerRegion e (P.cornerPoint_mem_quarter e)

/-- The dart map of a pair and the map of its system, the lines fixed at the same crossings. -/
def pairIso (W : Set F.Closed) (hw : ∀ e, (∃ i, w i ∈ P.cornerRegion e) ↔ P.IsMarked W e)
    (A B : P.Crossing → Prop) :
    LineMap.Iso
      ⟨dartSquares P.dartMap (P.IsMarked W) (P.isMarked_next_iff W), fun e => A e.1,
        fun e => B e.1⟩
      ⟨G.toSquareMap, fun x => A x.1, fun x => B x.1⟩ where
  toEquiv := pairDartEquiv G hcore
  sA := fun (x : P.Dart) => by
    show G.edgeStep true (pairDart P w G.isTransverse x) = pairDart P w G.isTransverse
      (bif P.family x then P.dartMap.next.symm x else P.dartMap.next x)
    cases h : P.family x
    · simpa [h] using edgeStep_pairDart G hcore x
    · simpa [h] using edgeStep_pairDart_symm G hcore x
  sB := fun (x : P.Dart) => by
    show G.edgeStep false (pairDart P w G.isTransverse x) = pairDart P w G.isTransverse
      (bif P.family x then P.dartMap.next x else P.dartMap.next.symm x)
    cases h : P.family x
    · simpa [h] using edgeStep_pairDart_symm G hcore x
    · simpa [h] using edgeStep_pairDart G hcore x
  fA := fun (x : P.Dart) => by
    show (pairSystem P w).flipDart true (pairDart P w G.isTransverse x) =
      pairDart P w G.isTransverse
        (bif P.family x then P.dartMap.rot x else P.dartMap.rot.symm x)
    cases h : P.family x
    · simpa [h] using (pairDart_rot_symm G hcore x).symm
    · simpa [h] using (pairDart_rot G hcore x).symm
  fB := fun (x : P.Dart) => by
    show (pairSystem P w).flipDart false (pairDart P w G.isTransverse x) =
      pairDart P w G.isTransverse
        (bif P.family x then P.dartMap.rot.symm x else P.dartMap.rot x)
    cases h : P.family x
    · simpa [h] using (pairDart_rot G hcore x).symm
    · simpa [h] using (pairDart_rot_symm G hcore x).symm
  parity x := parity_pairDart G hcore x
  marked := fun (x : P.Dart) => by
    show (∃ i, w i ∈ (pairSystem P w).regionSet
      (CurveSystem.dartRegion G.isTransverse (pairDart P w G.isTransverse x))) ↔ P.IsMarked W x
    rw [regionSet_pairDart G hcore]
    exact hw x
  fixedA _ := Iff.rfl
  fixedB _ := Iff.rfl

end Sutured.Nice
