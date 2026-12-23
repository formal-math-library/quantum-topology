import Canon.Lemmas.ClassicalLanglands.CurveBridge.LineDegree
import Canon.Lemmas.ClassicalLanglands.CurveBridge.MapOrder
import Canon.Lemmas.ClassicalLanglands.CurveBridge.ThetaCount

/-!
# Degrees of lines on a curve

A map of lines on a curve that is not zero goes to a line of at least the same degree, and the
canonical bundle has degree `2 g - 2`.

## Main results

* `ClassicalLanglands.CurveBridge.sectionDegree_le`: degrees of lines with a map.
* `ClassicalLanglands.CurveBridge.sectionDegree_eq_of_iso`: degrees of isomorphic lines.
* `ClassicalLanglands.CurveBridge.sectionDegree_canonicalBundle`: the canonical degree.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet
open AlgebraicGeometry.Scheme.Modules (nonempty_of_ne_zero)

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
  [IsSmoothProjectiveCurve p] [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X]
  {L N : X.Modules} (hL : HasLineFrames L) (hN : HasLineFrames N) {U V : X.Opens} {s : Γ(L, U)}
  (hs : s ≠ 0)

omit [IsLocallyNoetherian X] in
include hL hN hs in
/-- Maps of lines that are not zero are injective on sections. -/
theorem app_ne_zero {f : L ⟶ N} (hf : f ≠ 0) : f.app U s ≠ 0 := fun h ↦ hf (by
  have := nonempty_of_ne_zero hs
  refine hom_ext_fibreMap hN.hasFrames (LinearMap.ext fun v ↦ ?_)
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hL.finrank_eq_one
    ((map_ne_zero_iff _ (toFibre_injective hL.hasFrames U)).2 hs) v
  rw [map_smul, map_smul, fibreMap_toFibre, fibreMap_toFibre, h]
  exact congrArg _ (congrArg _ rfl))

variable {p} in
include hL hs in
/-- A rational section of a line has the degree of its divisor. -/
theorem IsDivisorOf.sectionDegree_eq [Nonempty U]
    {D : letI := functionFieldAlgebra p; Place k X.functionField →₀ ℤ}
    (hD : IsDivisorOf p L (toFibre L U s) D) :
    letI := functionFieldAlgebra p
    L.sectionDegree p s = CurveField.degree D := by
  let _ := functionFieldAlgebra p
  rw [sectionDegree_eq_finsum_place, finsum_congr fun P ↦
    (hD.orderAt_eq hL hs _).trans (congrArg D ((placeEquiv p).apply_symm_apply P))]
  exact finsum_eq_sum_of_support_subset _ (by simp)

include hL hN hs in
/-- **A map of lines** that is not zero goes to a line of at least the same degree. -/
theorem sectionDegree_le {f : L ⟶ N} (hf : f ≠ 0) {u : Γ(N, V)} (hu : u ≠ 0) :
    L.sectionDegree p s ≤ N.sectionDegree p u := by
  let _ := functionFieldAlgebra p
  have := nonempty_of_ne_zero hs
  have h0 := app_ne_zero hL hN hs hf
  obtain ⟨D, hD⟩ := exists_isDivisorOf p hL
    ((map_ne_zero_iff _ (toFibre_injective hL.hasFrames U)).2 hs)
  obtain ⟨E, hE⟩ := exists_isDivisorOf p hN
    ((map_ne_zero_iff _ (toFibre_injective hN.hasFrames U)).2 h0)
  rw [sectionDegree_eq_sectionDegree p hN hu h0, hD.sectionDegree_eq hL hs,
    hE.sectionDegree_eq hN h0]
  refine sub_nonneg.1 ((Finsupp.sum_nonneg fun P _ ↦ sub_nonneg.2 ?_).trans_eq
    (Finsupp.sum_sub_index (f := E) (g := D) (h := fun _ n ↦ n) fun _ _ _ ↦ rfl))
  obtain ⟨y, rfl⟩ := (placeEquiv p).surjective P
  change D (toPlace p y) ≤ E (toPlace p y)
  rw [← hD.orderAt_eq hL hs, ← hE.orderAt_eq hN h0, orderAt_app hL hN hf hs]
  omega

include hL hN hs in
/-- Isomorphic lines have the same degree. -/
theorem sectionDegree_eq_of_iso (e : L ≅ N) {u : Γ(N, V)} (hu : u ≠ 0) :
    L.sectionDegree p s = N.sectionDegree p u := by
  have h {M M' : X.Modules} (e : M ≅ M') {W : X.Opens} {s : Γ(M, W)} (hs : s ≠ 0) : e.hom ≠ 0 :=
    fun h0 ↦ hs (congrArg (fun φ : M ⟶ M ↦ φ.app W s)
      (e.hom_inv_id.symm.trans (by rw [h0, Limits.zero_comp]) : 𝟙 M = 0))
  exact le_antisymm (sectionDegree_le p hL hN hs (h e hs) hu)
    (sectionDegree_le p hN hL hu (h e.symm hu) hs)

/-- **The canonical bundle has degree `2 g - 2`.** -/
theorem sectionDegree_canonicalBundle [CharZero k] {s : Γ(Scheme.canonicalBundle p, U)}
    (hs : s ≠ 0) : letI := functionFieldAlgebra p
    (Scheme.canonicalBundle p).sectionDegree p s = 2 * CurveField.genus k X.functionField - 2 := by
  let _ := functionFieldAlgebra p
  have := isCurveField p
  have hω := hasLineFrames_canonicalBundle p
  obtain ⟨η, hη, v, hv, hD⟩ := exists_isDivisorOf_canonicalBundle p
  obtain ⟨W, hW, t, rfl⟩ := exists_toFibre_eq_of_fibre v
  have : Nonempty W := ⟨⟨_, hW⟩⟩
  have ht : t ≠ 0 := fun h ↦ hv (h ▸ map_zero _)
  rw [sectionDegree_eq_sectionDegree p hω hs ht, hD.sectionDegree_eq hω ht,
    CurveField.degree_formDivisor hη]

end ClassicalLanglands.CurveBridge
