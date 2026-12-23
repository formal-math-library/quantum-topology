/-
Tests for the objects of the bordism category with tangential structure.
-/
import Canon.Geometry.Manifold.Bordism.Corners.Duality

/-!
# Tests for `Bordism.BordObject`

The points of an object are finitely many and form a discrete space; the structure maps them
to the space `Y`, so that over an empty `Y` an object has no points.  Neither the natural
numbers, with the discrete topology, nor the unit interval are the space of points of an object.

Framed objects: for every `n ≥ 0` and every `k ≥ 0` there is an object of `Bord_n` with `k`
points, each with the standard framing, and a topological space is the space of points of a
framed object of `Bord_n` exactly when it is finite and discrete.  In `Bord_0` a framing is no
datum: two objects with the same `0`-manifold of points are equal.  In `Bord_1` it is one: the
two framings `v ↦ v` and `v ↦ -v` of one point give different objects.

# Tests for `Bordism.DepthMorphism.stabilizeFraming`

In coordinates: the first coordinate of the induced framing is the coordinate of the new trivial
line, the first of the trivial lines, and the others are those of the old framing in their
order.  From `Bord_0` to `Bord_1` the point goes to the `+` point, and from `Bord_1` to `Bord_2`
the `-` point goes to the `-` point, not to the `+` point.
-/

namespace Bordism

namespace DualitySanity

open Manifold Bundle Module Matrix
open scoped ContDiff

universe u

section General

variable {Y : Type*} [TopologicalSpace Y] {n : ℕ} {ζ : Y → Type*} [∀ y, AddCommGroup (ζ y)]
  [∀ y, Module ℝ (ζ y)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) ζ)]
  [Bundle.IsRankVectorBundle n ζ]

/-- Property. The points of an object form a discrete space. -/
theorem discreteTopology_carrier (P : BordObject.{u} n ζ) : DiscreteTopology P.carrier := by
  have : Subsingleton (EuclideanQuadrant 0) :=
    ⟨fun a b => Subtype.ext (PiLp.ext fun i => i.elim0)⟩
  exact ChartedSpace.discreteTopology (EuclideanQuadrant 0) P.carrier

/-- Property. An object has finitely many points. -/
theorem finite_carrier (P : BordObject.{u} n ζ) : Finite P.carrier := by
  have := discreteTopology_carrier P
  exact finite_of_compact_of_discrete

/-- Property. The tangential structure maps the points to `Y`: over an empty `Y` an object has
no points. -/
theorem isEmpty_carrier_of_isEmpty [IsEmpty Y] (P : BordObject.{u} n ζ) : IsEmpty P.carrier :=
  ⟨fun p => isEmptyElim (P.tangential.toFun p)⟩

/-- Non-example. The unit interval is not the space of points of an object. -/
theorem isEmpty_carrier_homeomorph_unitInterval (P : BordObject.{u} n ζ) :
    IsEmpty (P.carrier ≃ₜ unitInterval) :=
  ⟨fun e => by
    have := finite_carrier P
    have : Infinite unitInterval := Set.infinite_coe_iff.2 (Set.Icc_infinite zero_lt_one)
    have : Infinite P.carrier := Infinite.of_injective e.symm e.symm.injective
    exact not_finite P.carrier⟩

end General

section Framed

/-- Example. For every `n ≥ 0` and every `k ≥ 0` there is an object of `Bord_n`, for the
structure of framings, with exactly `k` points: `k` points with the standard framing.  The case
`k = 0` is the empty object, and `n = 0` is allowed. -/
theorem exists_card_carrier_eq (n k : ℕ) :
    ∃ P : BordObject.{0} n (Trivial Unit (EuclideanSpace ℝ (Fin n))), Nat.card P.carrier = k :=
  ⟨⟨OrthoFramedPoints.PointSpace (⟨Fin k, fun _ => 1⟩ : OrthoFramedPoints (Fin n)),
    OrthoFramedPoints.framing _⟩, Nat.card_fin k⟩

/-- Non-example. No object of `Bord_0` has the natural numbers, with the discrete topology,
for its space of points. -/
theorem not_exists_carrier_homeomorph_nat :
    ¬ ∃ P : BordObject.{0} 0 (Trivial Unit (EuclideanSpace ℝ (Fin 0))),
      Nonempty (P.carrier ≃ₜ ℕ) := by
  rintro ⟨P, ⟨e⟩⟩
  have := finite_carrier P
  have : Infinite P.carrier := Infinite.of_injective e.symm e.symm.injective
  exact not_finite P.carrier

/-- Property. A topological space is the space of points of a framed object of `Bord_n`
exactly when it is finite and discrete, for every `n ≥ 0`. -/
theorem exists_carrier_homeomorph_iff (n : ℕ) (X : Type) [TopologicalSpace X] :
    (∃ P : BordObject.{0} n (Trivial Unit (EuclideanSpace ℝ (Fin n))),
        Nonempty (P.carrier ≃ₜ X)) ↔ Finite X ∧ DiscreteTopology X := by
  constructor
  · rintro ⟨P, ⟨e⟩⟩
    have := finite_carrier P
    have := discreteTopology_carrier P
    exact ⟨Finite.of_equiv _ e.toEquiv, e.symm.isEmbedding.discreteTopology⟩
  · rintro ⟨_, _⟩
    refine ⟨⟨OrthoFramedPoints.PointSpace
      (⟨Fin (Nat.card X), fun _ => 1⟩ : OrthoFramedPoints (Fin n)),
      OrthoFramedPoints.framing _⟩, ⟨?_⟩⟩
    exact Equiv.toHomeomorphOfDiscrete (Finite.equivFin X).symm

/-- Property. In `Bord_0` a framing is no datum: the points, as a `0`-manifold, carry exactly
one, so that two objects with the same manifold of points are equal. -/
theorem eq_of_carrier_eq_zero (P Q : BordObject.{u} 0 (Trivial Unit (EuclideanSpace ℝ (Fin 0))))
    (h : P.carrier = Q.carrier) (ht : HEq P.topologicalSpace Q.topologicalSpace)
    (hc : HEq P.chartedSpace Q.chartedSpace) : P = Q := by
  obtain ⟨X, f, e, h₁, h₂⟩ := P
  obtain ⟨X', f', e', h₁', h₂'⟩ := Q
  subst h
  cases ht
  cases hc
  obtain rfl : f = f' := ContinuousMap.ext fun x => rfl
  obtain rfl : e = e' := funext fun m => LinearEquiv.ext fun v =>
    Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
  rfl

/-- Property. In `Bord_1` a framing is a datum: one point framed by `v ↦ v` and one point
framed by `v ↦ -v` are different objects with the same manifold of points. -/
theorem exists_ne_of_carrier_eq_one :
    ∃ P Q : BordObject.{0} 1 (Trivial Unit (EuclideanSpace ℝ (Fin 1))),
      P.carrier = Q.carrier ∧ HEq P.topologicalSpace Q.topologicalSpace ∧
        HEq P.chartedSpace Q.chartedSpace ∧ P ≠ Q := by
  refine ⟨⟨OrthoFramedPoints.PointSpace (⟨Unit, fun _ => 1⟩ : OrthoFramedPoints (Fin 1)),
      OrthoFramedPoints.framing _⟩,
    ⟨OrthoFramedPoints.PointSpace
      (⟨Unit, fun _ => OrthoFramedPoints.reflectLastFrame 0⟩ : OrthoFramedPoints (Fin 1)),
      OrthoFramedPoints.framing _⟩, rfl, HEq.rfl, HEq.rfl, fun h => ?_⟩
  have key : ∀ R : BordObject.{0} 1 (Trivial Unit (EuclideanSpace ℝ (Fin 1))),
      R = ⟨OrthoFramedPoints.PointSpace
        (⟨Unit, fun _ => OrthoFramedPoints.reflectLastFrame 0⟩ : OrthoFramedPoints (Fin 1)),
        OrthoFramedPoints.framing _⟩ →
      ∀ p : R.carrier, (R.tangential.fiberEquiv p (0, (OrthoFramedPoints.pointTrivialEquiv 1).symm
        (EuclideanSpace.single 0 1)) : EuclideanSpace ℝ (Fin 1)) 0 = -1 := by
    rintro R rfl p
    show ((↑(OrthoFramedPoints.reflectLastFrame 0) : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
      (EuclideanSpace.equiv (Fin 1) ℝ (OrthoFramedPoints.pointTrivialEquiv 1
        ((OrthoFramedPoints.pointTrivialEquiv 1).symm (EuclideanSpace.single 0 1))))) 0 = -1
    rw [LinearIsometryEquiv.apply_symm_apply]
    simp [OrthoFramedPoints.reflectLastFrame, Matrix.mulVec_diagonal]
  have h1 := key _ h ()
  have h2 : ((↑(1 : orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
      (EuclideanSpace.equiv (Fin 1) ℝ (OrthoFramedPoints.pointTrivialEquiv 1
        ((OrthoFramedPoints.pointTrivialEquiv 1).symm (EuclideanSpace.single 0 1))))) 0 = -1 := h1
  rw [LinearIsometryEquiv.apply_symm_apply, OneMemClass.coe_one, Matrix.one_mulVec] at h2
  norm_num at h2

end Framed

section Stabilize

variable {n k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant k) X]
  [IsManifold (modelWithCornersEuclideanQuadrant k) ∞ X]

/-- Property. The induced framing reads its first coordinate off the new trivial line, the
first of the trivial lines. -/
theorem stabilizeFraming_apply_zero (hk : k ≤ n)
    (S : XStructure n (Trivial Unit (EuclideanSpace ℝ (Fin n)))
      (modelWithCornersEuclideanQuadrant k) X) (x : X)
    (v : TangentSpace (modelWithCornersEuclideanQuadrant k) x)
    (w : EuclideanSpace ℝ (Fin (n + 1 - finrank ℝ (EuclideanSpace ℝ (Fin k))))) :
    ((DepthMorphism.stabilizeFraming hk S).fiberEquiv x (v, w) :
      EuclideanSpace ℝ (Fin (n + 1))) 0 =
      w ⟨0, by rw [finrank_euclideanSpace_fin]; omega⟩ := by
  rfl

/-- Property. The other coordinates of the induced framing are those of the old framing, in
their order, on the tangent vector and the old trivial lines. -/
theorem stabilizeFraming_apply_succ (hk : k ≤ n)
    (S : XStructure n (Trivial Unit (EuclideanSpace ℝ (Fin n)))
      (modelWithCornersEuclideanQuadrant k) X) (x : X)
    (v : TangentSpace (modelWithCornersEuclideanQuadrant k) x)
    (w : EuclideanSpace ℝ (Fin (n + 1 - finrank ℝ (EuclideanSpace ℝ (Fin k))))) (i : Fin n) :
    ((DepthMorphism.stabilizeFraming hk S).fiberEquiv x (v, w) :
      EuclideanSpace ℝ (Fin (n + 1))) i.succ =
      (S.fiberEquiv x (v, (EuclideanSpace.equiv _ ℝ).symm fun j =>
        w ⟨j.1 + 1, by have := j.2; omega⟩) :
        EuclideanSpace ℝ (Fin n)) i := by
  rfl

/-- Example. `Bord_0 → Bord_1`: the induced `1`-framing of a point is the standard framing, the
`+` point. -/
theorem stabilizeFraming_point :
    DepthMorphism.stabilizeFraming (Nat.zero_le 0)
        (OrthoFramedPoints.framing (⟨Unit, fun _ => 1⟩ : OrthoFramedPoints (Fin 0))) =
      (OrthoFramedPoints.standardPos 0).framing := by
  show XStructure.mk _ _ _ _ = XStructure.mk _ _ _ _
  congr 1
  funext p
  refine LinearEquiv.ext fun vw => ?_
  ext i
  fin_cases i
  show vw.2 ⟨0, _⟩ = ((↑(1 : orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
    (EuclideanSpace.equiv (Fin 1) ℝ (OrthoFramedPoints.pointTrivialEquiv 1 vw.2))) 0
  rw [OneMemClass.coe_one, Matrix.one_mulVec]
  rfl

/-- Example. `Bord_1 → Bord_2`: the induced `2`-framing of the `-` point is the `-` point, the
new frame vector coming first and the reflected one staying last. -/
theorem stabilizeFraming_negPoint :
    DepthMorphism.stabilizeFraming (Nat.zero_le 1)
        (⟨Unit, fun _ => OrthoFramedPoints.reflectLastFrame 0⟩ :
          OrthoFramedPoints (Fin 1)).framing =
      (⟨Unit, fun _ => OrthoFramedPoints.reflectLastFrame 1⟩ :
        OrthoFramedPoints (Fin 2)).framing := by
  show XStructure.mk _ _ _ _ = XStructure.mk _ _ _ _
  congr 1
  funext p
  refine LinearEquiv.ext fun vw => ?_
  ext i
  fin_cases i
  · show vw.2 ⟨0, _⟩ = ((↑(OrthoFramedPoints.reflectLastFrame 1) :
      Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
      (EuclideanSpace.equiv (Fin 2) ℝ (OrthoFramedPoints.pointTrivialEquiv 2 vw.2))) 0
    simp [OrthoFramedPoints.reflectLastFrame, Matrix.mulVec_diagonal]
    rfl
  · show ((↑(OrthoFramedPoints.reflectLastFrame 0) :
      Matrix (Fin 1) (Fin 1) ℝ) *ᵥ _) 0 =
      ((↑(OrthoFramedPoints.reflectLastFrame 1) :
      Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
      (EuclideanSpace.equiv (Fin 2) ℝ (OrthoFramedPoints.pointTrivialEquiv 2 vw.2))) 1
    simp [OrthoFramedPoints.reflectLastFrame, Matrix.mulVec_diagonal]
    rfl

/-- Non-example. The induced framing of the `-` point is not the standard framing, the `+`
point of `Bord_2`. -/
theorem stabilizeFraming_negPoint_ne :
    DepthMorphism.stabilizeFraming (Nat.zero_le 1)
        (⟨Unit, fun _ => OrthoFramedPoints.reflectLastFrame 0⟩ :
          OrthoFramedPoints (Fin 1)).framing ≠
      (OrthoFramedPoints.standardPos 1).framing := by
  rw [stabilizeFraming_negPoint]
  intro h
  have key := congrArg (fun T : XStructure 2 (Trivial Unit (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersEuclideanQuadrant 0)
      (⟨Unit, fun _ => OrthoFramedPoints.reflectLastFrame 1⟩ :
        OrthoFramedPoints (Fin 2)).PointSpace =>
    (T.fiberEquiv () ((0 : EuclideanSpace ℝ (Fin 0)),
      (OrthoFramedPoints.pointTrivialEquiv 2).symm (EuclideanSpace.single 1 1)) :
        EuclideanSpace ℝ (Fin 2)) 1) h
  have h2 : ((↑(OrthoFramedPoints.reflectLastFrame 1) :
      Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
      (EuclideanSpace.equiv (Fin 2) ℝ (OrthoFramedPoints.pointTrivialEquiv 2
        ((OrthoFramedPoints.pointTrivialEquiv 2).symm (EuclideanSpace.single 1 1))))) 1 =
      ((↑(1 : orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
      (EuclideanSpace.equiv (Fin 2) ℝ (OrthoFramedPoints.pointTrivialEquiv 2
        ((OrthoFramedPoints.pointTrivialEquiv 2).symm (EuclideanSpace.single 1 1))))) 1 := key
  rw [LinearIsometryEquiv.apply_symm_apply, OneMemClass.coe_one, Matrix.one_mulVec] at h2
  simp [OrthoFramedPoints.reflectLastFrame, Matrix.mulVec_diagonal] at h2
  norm_num at h2

end Stabilize

end DualitySanity

end Bordism
