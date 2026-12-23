/-
Restrictions of series to frames.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.Translation

/-!
# Restrictions of series to frames

A restricted series depends on the restriction only through the derivatives of the series along the
images of vectors.  So the restriction along a frame, shifted along its lines, is the restriction
along the shifted frame.

## Main results

* `FieldTheoryResults.BVBFV.comap_comap_eq_map`: composites of restrictions.
* `FieldTheoryResults.BVBFV.comap_lineShift_fibreMap`: shifted frames.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

section General

variable {V V₁ V₂ V₃ : GradedSpace.{0}}

/-- The sum of the derivatives along the images of a vector. -/
def imageDerivative (L : GradedMap V₁ V 0) (x : V₁.Point) (F : List V.Point → StateRing) :
    List V.Point → StateRing :=
  ((L.apply x).map fun y => insertion y F).sum

theorem imageDerivative_mem (L : GradedMap V₁ V 0) (x : V₁.Point) {F : List V.Point → StateRing}
    (hF : F ∈ formalFunctions V StateRing) :
    imageDerivative L x F ∈ formalFunctions V StateRing :=
  list_sum_mem fun a ha => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
    exact insertion_mem hF y

theorem comap_sum_map {X : Type*} (L : GradedMap V₁ V 0) (xs : List X)
    (f : X → List V.Point → StateRing) :
    comap L (xs.map f).sum = (xs.map fun x => comap L (f x)).sum :=
  (map_list_sum (AddMonoidHom.mk' (comap L) (comap_add L)) _).trans
    (congrArg List.sum (List.map_map ..))

/-- A derivative of a restricted series. -/
theorem insertion_comap (L : GradedMap V₁ V 0) (x : V₁.Point) (F : List V.Point → StateRing) :
    insertion x (comap L F) = comap L (imageDerivative L x F) := by
  rw [imageDerivative, comap_sum_map]
  funext l
  exact (comap_cons L F x l).trans (list_sum_map_apply ..).symm

/-- **Composites of restrictions** are compared by the derivatives along the images of vectors. -/
theorem comap_comap_eq_map {K : GradedMap V₁ V₂ 0} {L : GradedMap V₂ V 0} {L' : GradedMap V₃ V 0}
    {φ : V₁.Point → V₃.Point} (h : ∀ x, ∀ F ∈ formalFunctions V StateRing,
      ((K.apply x).map fun z => imageDerivative L z F).sum = imageDerivative L' (φ x) F)
    {F : List V.Point → StateRing} (hF : F ∈ formalFunctions V StateRing) (l : List V₁.Point) :
    comap K (comap L F) l = comap L' F (l.map φ) := by
  induction l generalizing F with
  | nil => simp
  | cons x l ih =>
    have e : imageDerivative K x (comap L F) = comap L (imageDerivative L' (φ x) F) := by
      rw [← h x F hF, comap_sum_map, imageDerivative]
      simp only [insertion_comap]
    refine (congrFun (insertion_comap K x (comap L F)) l).trans ?_
    rw [e, ih (imageDerivative_mem L' _ hF), ← insertion_comap]
    rfl

end General

section Frames

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] {deg : ρ → ℕ}
  {deg' : ρ' → ℕ} {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ} {m : ℕ} {de : Fin m → ℤ}
  {e : Fin m → Bool × ι × ρ → ℝ} {F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}

/-- The derivatives of a series along vectors of residual coordinates. -/
def residualDerivative (F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing) :
    (Bool × ι × ρ → ℝ) →ₗ[ℝ] List (compositeSpace n N ι ρ aPart deg).Point → StateRing :=
  ∑ y, (LinearMap.proj y).smulRight (insertion ⟨Sum.inl y, (1 : ℝ)⟩ F)

/-- The derivatives along the multiples of the coordinates of one degree. -/
theorem sum_insertion_coordinates (hF : F ∈ formalFunctions _ StateRing) {v : Bool × ι × ρ → ℝ}
    {k : ℤ} (hv : ∀ y, coordinateDegree deg y ≠ k → v y = 0) (t : ℝ) :
    (((Finset.univ.filter fun y => coordinateDegree deg y = k).toList).map fun y =>
      insertion (⟨Sum.inl y, v y * t⟩ : (compositeSpace n N ι ρ aPart deg).Point) F).sum =
        residualDerivative F (t • v) := by
  rw [residualDerivative, LinearMap.sum_apply, Finset.sum_map_toList]
  refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_)
    (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_)
  · refine funext fun l => (congrArg (fun u : ℝ => F (⟨Sum.inl y, u⟩ :: l))
      ((mul_comm _ _).trans (mul_one (t * v y)).symm)).trans ?_
    exact hF.2.1 [] l (Sum.inl y) (t * v y) (1 : ℝ)
  · rw [LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.smul_apply,
      hv y fun h => hy (by simp [h]), smul_zero, zero_smul]

/-- The derivatives along the image of a line. -/
theorem imageDerivative_line (hF : F ∈ formalFunctions _ StateRing) {r : Fin m}
    (he : ∀ y, coordinateDegree deg y ≠ de r → e r y = 0) (t : ℝ) :
    imageDerivative (fibreMap n aPart deg deg' de e M) ⟨Sum.inr r, t⟩ F =
      residualDerivative F (t • e r) :=
  (congrArg List.sum ((congrArg (List.map _) (List.map_map ..)).trans (List.map_map ..))).trans
    (sum_insertion_coordinates hF he t)

/-- The derivatives along the image of a coordinate of the smaller space. -/
theorem imageDerivative_coordinate (hF : F ∈ formalFunctions _ StateRing) {x : Bool × ι × ρ'}
    (hM : ∀ y, coordinateDegree deg y ≠ coordinateDegree deg' x → M x y = 0) (t : ℝ) :
    imageDerivative (fibreMap n aPart deg deg' de e M) ⟨Sum.inl (Sum.inl x), t⟩ F =
      residualDerivative F (t • M x) :=
  (congrArg List.sum ((congrArg (List.map _) (List.map_map ..)).trans (List.map_map ..))).trans
    (sum_insertion_coordinates hF hM t)

/-- The shift of the lines by the multiples `T` of the coordinates of the smaller space. -/
def frameShift (T : Bool × ι × ρ' → Fin m → ℝ) :
    ∀ i, Fin m → (compositeSpace n N ι ρ' aPart deg').space i →ₗ[ℝ] ℝ
  | Sum.inl x, r => T x r • LinearMap.id (R := ℝ) (M := ℝ)
  | Sum.inr _, _ => 0

omit [Fintype ι] [Fintype ρ] in
/-- Shifted rows are homogeneous. -/
theorem add_sum_smul_eq_zero
    (hM : ∀ x y, coordinateDegree deg y ≠ coordinateDegree deg' x → M x y = 0)
    (he : ∀ r y, coordinateDegree deg y ≠ de r → e r y = 0) {T : Bool × ι × ρ' → Fin m → ℝ}
    (hT : ∀ x r, de r ≠ coordinateDegree deg' x → T x r = 0) (x : Bool × ι × ρ')
    (y : Bool × ι × ρ) (hy : coordinateDegree deg y ≠ coordinateDegree deg' x) :
    (M x + ∑ r, T x r • e r) y = 0 := by
  rw [Pi.add_apply, hM x y hy, zero_add, Finset.sum_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hr : de r = coordinateDegree deg' x
  · rw [Pi.smul_apply, he r y (hr ▸ hy), smul_zero]
  · rw [hT x r hr, zero_smul, Pi.zero_apply]

/-- **A restriction shifted along the lines** is the restriction along the shifted frame. -/
theorem comap_lineShift_fibreMap (hF : F ∈ formalFunctions _ StateRing)
    (hM : ∀ x y, coordinateDegree deg y ≠ coordinateDegree deg' x → M x y = 0)
    (he : ∀ r y, coordinateDegree deg y ≠ de r → e r y = 0) {T : Bool × ι × ρ' → Fin m → ℝ}
    (hT : ∀ x r, de r ≠ coordinateDegree deg' x → T x r = 0) :
    comap (lineShift de (frameShift T)) (comap (fibreMap n aPart deg deg' de e M) F) =
      comap (fibreMap n aPart deg deg' de e fun x => M x + ∑ r, T x r • e r) F := by
  have hM' := add_sum_smul_eq_zero hM he hT
  funext l
  refine (comap_comap_eq_map (L' := fibreMap n aPart deg deg' de e fun x => M x + ∑ r, T x r • e r)
    (φ := id) ?_ hF l).trans (congrArg _ (List.map_id l))
  have hsum : ∀ (x : (compositeSpace n N ι ρ' aPart deg').Point)
      (F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing),
      (((lineShift de (frameShift T)).apply (parameter de _ x)).map fun z =>
        imageDerivative (fibreMap n aPart deg deg' de e M) z F).sum =
      imageDerivative (fibreMap n aPart deg deg' de e M) (parameter de _ x) F +
        ∑ r ∈ linesOfDegree de ((compositeSpace n N ι ρ' aPart deg').degree x.1), imageDerivative
          (fibreMap n aPart deg deg' de e M) ⟨Sum.inr r, frameShift T x.1 r x.2⟩ F := fun x F => by
    rw [apply_lineShift_parameter, List.map_cons, List.sum_cons]
    exact congrArg _ ((congrArg List.sum List.map_map).trans (Finset.sum_map_toList _ _))
  have hcoord : ∀ (x : Bool × ι × ρ') (t : ℝ), ∀ F ∈ formalFunctions _ StateRing,
      (((lineShift de (frameShift T)).apply (parameter de (compositeSpace n N ι ρ' aPart deg')
        ⟨Sum.inl x, t⟩)).map fun z => imageDerivative (fibreMap n aPart deg deg' de e M) z F).sum =
          residualDerivative F (t • (M x + ∑ r, T x r • e r)) := fun x t F hF => by
    rw [smul_add, map_add, Finset.smul_sum, map_sum]
    refine (hsum _ F).trans (congrArg₂ (· + ·) (imageDerivative_coordinate hF (hM x) t) ?_)
    refine (Finset.sum_congr rfl fun r _ => imageDerivative_line hF (he r) (T x r * t)).trans
      ((Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).trans
        (Finset.sum_congr rfl fun r _ => by rw [smul_smul, mul_comm]))
    rw [hT x r fun h => hr (mem_linesOfDegree.2 h), zero_mul, zero_smul, map_zero]
  rintro ⟨(x | a) | r, t⟩ F hF
  · exact (hcoord x t F hF).trans (imageDerivative_coordinate
      (M := fun x => M x + ∑ r, T x r • e r) hF (hM' x) t).symm
  · refine (hsum ⟨Sum.inr a, t⟩ F).trans ((congrArg _ (Finset.sum_eq_zero fun r _ => ?_)).trans
      (add_zero _))
    exact (imageDerivative_line hF (he r) 0).trans (by rw [zero_smul, map_zero])
  · exact List.sum_singleton

end Frames

end FieldTheoryResults.BVBFV
