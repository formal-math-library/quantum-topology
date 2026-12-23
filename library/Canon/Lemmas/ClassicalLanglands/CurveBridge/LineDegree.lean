import Canon.Lemmas.ClassicalLanglands.CurveBridge.LineMaps
import Canon.Lemmas.ClassicalLanglands.Picard.Degree.Order

/-!
# The degree of a rational section of a line on a curve

## Main result

* `ClassicalLanglands.CurveBridge.sectionDegree_eq_sectionDegree`: all rational sections have one
  degree.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Module AlgebraicSet

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsSmoothProjectiveCurve f] [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X]
  {L : X.Modules} (hL : HasLineFrames L) {U V : X.Opens} {s : Γ(L, U)} (hs : s ≠ 0)
include hL hs

variable {f} in
/-- The orders of a rational section are its divisor. -/
theorem IsDivisorOf.orderAt_eq [Nonempty U]
    {D : letI := functionFieldAlgebra f; Place k X.functionField →₀ ℤ}
    (hD : IsDivisorOf f L (toFibre L U s) D) (y : closedPoints X) :
    L.orderAt s (y : X) = D (toPlace f y) := by
  obtain ⟨W, hy, t, ht⟩ := hL y
  have : Nonempty W := ⟨⟨_, hy⟩⟩
  obtain ⟨a, ha, hsa⟩ := exists_eq_smul_toFibre ht fun h0 ↦
    hs (toFibre_injective hL.hasFrames U (h0.trans (map_zero _).symm))
  rw [orderAt_eq_ord hL.hasFrames ht.isTrivializingSection_single hy ha hsa, ord_toPlace f y,
    hD.ord_eq ht y hy ha hsa]

/-- All rational sections have one degree. -/
theorem sectionDegree_eq_sectionDegree {t : Γ(L, V)} (ht : t ≠ 0) :
    L.sectionDegree f s = L.sectionDegree f t := by
  let _ := functionFieldAlgebra f
  have := isCurveField f
  have := Scheme.Modules.nonempty_of_ne_zero hs
  have := Scheme.Modules.nonempty_of_ne_zero ht
  have hne {W : X.Opens} [Nonempty W] {r : Γ(L, W)} (hr : r ≠ 0) : toFibre L W r ≠ 0 := fun h0 ↦
    hr (toFibre_injective hL.hasFrames W (h0.trans (map_zero _).symm))
  obtain ⟨D, hD⟩ := exists_isDivisorOf f hL (hne hs)
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hL.finrank_eq_one (hne hs) (toFibre L V t)
  have hc0 : c ≠ 0 := fun h0 ↦ hne ht (by rw [← hc, h0, zero_smul])
  have hD' := hD.smul hL (hne hs) hc0
  rw [hc] at hD'
  have key {W : X.Opens} [Nonempty W] {r : Γ(L, W)} (hr : r ≠ 0) {E}
      (hE : IsDivisorOf f L (toFibre L W r) E) : L.sectionDegree f r = CurveField.degree E := by
    rw [sectionDegree_eq_finsum_place]
    refine (finsum_congr fun P ↦ ?_).trans (finsum_eq_sum_of_support_subset _ (by simp))
    rw [hE.orderAt_eq hL hr]
    exact congrArg _ ((placeEquiv f).apply_symm_apply P)
  rw [key hs hD, key ht hD', ← zero_add (CurveField.degree D),
    ← CurveField.degree_principal (k := k) c]
  exact (Finsupp.sum_add_index' (fun _ ↦ rfl) fun _ _ _ ↦ rfl).symm

end ClassicalLanglands.CurveBridge
