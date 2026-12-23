import Canon.Bridge.Proofs.Surgery.TubeRadii
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeBoundaryChain

/-!
# Longitudes bound in the complement, over links of period `2π`

For a tube of a link in space whose parallels have given linking numbers with their cores, the
longitude together with signed multiples of the meridians prescribed by the linking numbers is
the boundary of a chain of the complement, as a subspace.

## Main results

* `Export.LongitudeChain.exists_chain`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Real

namespace Export.LongitudeChain

variable {n : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The circle of radius `r` of a fibre misses the link. -/
theorem notMem_carrier (T : Knot.Tube K) (j : Fin n) (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    T j (t, w) ∉ K.carrier := by
  intro h
  obtain ⟨k, s, hs⟩ := mem_iUnion.1 h
  exact hw (T.injective (hs.symm.trans (T.core k s).symm)).2.1

/-- The longitude of radius `r`, in period one, in the complement of the link. -/
def longitude (T : Knot.Tube K) (i : Fin n) {r : ℝ} (hr : 0 < r) :
    C(unitInterval, (K.carrierᶜ : Set (EuclideanSpace ℝ (Fin 3)))) where
  toFun t := ⟨T i (2 * π * t, (r : ℂ)),
    notMem_carrier T i _ (Complex.ofReal_ne_zero.2 hr.ne')⟩
  continuous_toFun := ((T.contMDiff i).continuous.comp
    (by fun_prop : Continuous fun t : unitInterval => (2 * π * (t : ℝ), (r : ℂ)))).subtype_mk _

/-- The meridian of radius `r` over the parameter zero, in period one, in the complement. -/
def meridian (T : Knot.Tube K) (j : Fin n) {r : ℝ} (hr : 0 < r) :
    C(unitInterval, (K.carrierᶜ : Set (EuclideanSpace ℝ (Fin 3)))) where
  toFun t := ⟨T j (0, (r : ℂ) * (Circle.exp (2 * π * t) : ℂ)),
    notMem_carrier T j _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _))⟩
  continuous_toFun := ((T.contMDiff j).continuous.comp
    (by fun_prop : Continuous fun t : unitInterval =>
      ((0 : ℝ), (r : ℂ) * (Circle.exp (2 * π * t) : ℂ)))).subtype_mk _

/-- The linking numbers off the diagonal and given numbers on it. -/
def matrix (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (f : Fin n → ℤ) (i j : Fin n) : ℤ :=
  if i = j then f i else K.linkingNumber i j

/-- Each longitude with signed multiples of the meridians given by the linking matrix bounds in
the complement of the link. -/
theorem exists_chain (T : Knot.Tube K) {f : Fin n → ℤ}
    (hf : ∀ i, (T.corePair i).linkingNumber 0 1 = f i) :
    ∃ ε : Fin n → ℤ, (∀ j, ε j * ε j = 1) ∧ ∀ (i : Fin n) (r : ℝ) (hr : 0 < r),
      ∃ S : Canon.singularChains (K.carrierᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2,
        Canon.singularBoundary (K.carrierᶜ : Set (EuclideanSpace ℝ (Fin 3))) 1 S =
          Canon.SingularSimplex.toChain (Canon.pathSimplex (longitude T i hr)) +
            ∑ j, (ε j * matrix K f i j) •
              Canon.SingularSimplex.toChain (Canon.pathSimplex (meridian T j hr)) := by
  have hF : ∀ i, T.toSpatial.framingNumber i = f i := fun i =>
    (T.framingNumber_toSpatial i).trans (hf i)
  have hτ : T.toSpatial.toLink.HasTubeFramings T.toPeriodOne T.toSpatial.framingNumber :=
    (T.hasTubeFramings_toPeriodOne_iff _).2 fun i => (T.framingNumber_toSpatial i).symm
  obtain ⟨ε, hε, h⟩ := Canon.SpatialFramedLink.exists_chain_boundary_eq_tubeBoundary hτ
  refine ⟨ε, hε, fun i r hr => ?_⟩
  obtain ⟨S, hS, hSb⟩ := h i hr
  have himage : T.toSpatial.toLink.complement = K.carrierᶜ := by
    show T.toSpatial.toLink.imageᶜ = K.carrierᶜ
    exact congrArg _ (Knot.Link.image_toPeriodOne K)
  rw [himage] at hS
  obtain ⟨S', rfl⟩ := Canon.exists_pushChain_eq hS
  refine ⟨S', (Canon.singularBoundary_pushChain_eq_iff S' _).1 ?_⟩
  rw [hSb]
  have hm : ∀ j, T.toSpatial.linkingMatrix i j = matrix K f i j := fun j => by
    rcases eq_or_ne i j with rfl | hij
    · exact ((dif_pos rfl).trans (hF i)).trans (if_pos rfl).symm
    · exact ((dif_neg hij).trans (K.linkingNumber_toPeriodOne hij)).trans (if_neg hij).symm
  simp only [map_add, map_sum, map_zsmul, Canon.pushChain_toChain,
    Canon.FieldDegree.tubeBoundary, hm]
  have hmer : ∀ j : Fin n, Canon.FieldDegree.tubeMeridianChain hτ.1 j r =
      Canon.SingularSimplex.toChain
        ((Canon.subtypeInclusion K.carrierᶜ).comp (Canon.pathSimplex (meridian T j hr))) :=
    fun j => congrArg Canon.SingularSimplex.toChain (ContinuousMap.ext fun t =>
      congrArg (fun a : ℝ => T j (a, _)) (mul_zero _))
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => congrArg _ (hmer j))

end Export.LongitudeChain

end
