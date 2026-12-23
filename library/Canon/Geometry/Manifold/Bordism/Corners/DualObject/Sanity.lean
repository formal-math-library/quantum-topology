import Canon.Geometry.Manifold.Bordism.Corners.DualObject

/-!
# Tests for the dual object in `Bord_n`

The dual object has the points of the object and the same map to the space `Y`.  In coordinates
its tangential structure is that of the object after the change of sign of the last coordinate
of `ℝⁿ`, the other coordinates being kept.  The dual of the dual is the object, and an object
with a point is never its own dual.

Framed points: the dual of the `+` point of `Bord_{ℓ+1}` is framed by the reflection of the last
coordinate, in `Bord_3` by `(ξ¹, ξ², ξ³) ↦ (ξ¹, ξ², -ξ³)`; it is the `-` point and not the `+`
point, and the dual of the `-` point is the `+` point.  For orthonormally framed points the
frames are multiplied on the right by the reflection of the last coordinate.
-/

namespace Bordism

namespace DualObjectSanity

open Manifold Bundle Module Matrix
open scoped ContDiff

universe u

section General

variable {Y : Type*} [TopologicalSpace Y] {n : ℕ} {ζ : Y → Type*} [∀ y, AddCommGroup (ζ y)]
  [∀ y, Module ℝ (ζ y)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) ζ)]
  [Bundle.IsRankVectorBundle n ζ]

/-- Property. The dual object has the same points. -/
theorem dualObject_carrier (P : BordObject.{u} n ζ) (hn : 0 < n) :
    (P.dualObject hn).carrier = P.carrier :=
  rfl

/-- Property. The dual object has the same map to `Y`. -/
theorem dualObject_tangential_toFun (P : BordObject.{u} n ζ) (hn : 0 < n) :
    (P.dualObject hn).tangential.toFun = P.tangential.toFun :=
  rfl

/-- Property. In coordinates: the tangential structure of the dual object is that of the object
after the change of sign of the last coordinate of `ℝⁿ`, the one of index `n - 1`; the other
coordinates are kept. -/
theorem dualObject_tangential_apply (P : BordObject.{u} n ζ) (hn : 0 < n) (p : P.carrier)
    (v : TangentSpace (modelWithCornersEuclideanQuadrant 0) p)
    (w : EuclideanSpace ℝ (Fin (n - finrank ℝ (EuclideanSpace ℝ (Fin 0))))) :
    (P.dualObject hn).tangential.fiberEquiv p (v, w) =
      P.tangential.fiberEquiv p (v, (EuclideanSpace.equiv _ ℝ).symm fun i =>
        if (i : ℕ) + 1 = n then -w i else w i) := by
  show P.tangential.fiberEquiv p (v, LinearIsometryEquiv.piLpCongrRight 2 _ w) = _
  congr 2
  ext i
  simp only [LinearIsometryEquiv.piLpCongrRight_apply]
  show _ = if (i : ℕ) + 1 = n then -w i else w i
  have hlt : n - 1 < n - finrank ℝ (EuclideanSpace ℝ (Fin 0)) := by
    rw [finrank_euclideanSpace_fin]; omega
  by_cases h : (i : ℕ) + 1 = n
  · obtain rfl : i = ⟨n - 1, hlt⟩ := Fin.ext (by simp; omega)
    rw [Function.update_self, if_pos h]
    rfl
  · rw [Function.update_of_ne (fun h' => h (by rw [h']; simp; omega)), if_neg h]
    rfl

/-- Property. The dual of the dual object is the object. -/
theorem dualObject_dualObject (P : BordObject.{u} n ζ) (hn : 0 < n) :
    (P.dualObject hn).dualObject hn = P := by
  obtain ⟨X, f, e, h₁, h₂⟩ := P
  show BordObject.mk X (tangential := XStructure.mk f _ _ _) =
    BordObject.mk X (tangential := XStructure.mk f e h₁ h₂)
  congr 2
  funext x
  refine LinearEquiv.ext fun vw => ?_
  refine ((dualObject_tangential_apply
    ((⟨X, ⟨f, e, h₁, h₂⟩⟩ : BordObject.{u} n ζ).dualObject hn) hn x vw.1 vw.2).trans
      (dualObject_tangential_apply ⟨X, ⟨f, e, h₁, h₂⟩⟩ hn x _ _)).trans
        (congrArg (e x) (Prod.ext rfl ?_))
  ext i
  show (if (i : ℕ) + 1 = n then -(if (i : ℕ) + 1 = n then -vw.2 i else vw.2 i)
    else if (i : ℕ) + 1 = n then -vw.2 i else vw.2 i) = vw.2 i
  split_ifs <;> simp

/-- Property. An object with a point is never its own dual: the dual object is the object
exactly when the object has no points. -/
theorem dualObject_eq_self_iff (P : BordObject.{u} n ζ) (hn : 0 < n) :
    P.dualObject hn = P ↔ IsEmpty P.carrier := by
  obtain ⟨X, f, e, h₁, h₂⟩ := P
  constructor
  · intro h
    refine ⟨fun p => ?_⟩
    simp only [BordObject.dualObject, BordObject.mk.injEq, heq_eq_eq, true_and] at h
    have hlt : n - 1 < n - finrank ℝ (EuclideanSpace ℝ (Fin 0)) := by
      rw [finrank_euclideanSpace_fin]; omega
    have h' := congrArg (fun T : XStructure n ζ (modelWithCornersEuclideanQuadrant 0) X =>
      (⟨T.toFun p, T.fiberEquiv p (0, EuclideanSpace.single ⟨n - 1, hlt⟩ (1 : ℝ))⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) ζ)) h
    have h'' : e p (0, LinearIsometryEquiv.piLpCongrRight 2 (Function.update
          (fun _ : Fin (n - finrank ℝ (EuclideanSpace ℝ (Fin 0))) => LinearIsometryEquiv.refl ℝ ℝ)
          ⟨n - 1, hlt⟩ (LinearIsometryEquiv.neg ℝ)) (EuclideanSpace.single ⟨n - 1, hlt⟩ (1 : ℝ))) =
        e p (0, EuclideanSpace.single ⟨n - 1, hlt⟩ (1 : ℝ)) := TotalSpace.mk_inj.1 h'
    have h3 : (-1 : ℝ) = 1 := by
      simpa using congrArg (fun x => x.2 ⟨n - 1, hlt⟩) ((e p).injective h'')
    norm_num at h3
  · intro h
    show BordObject.mk X (tangential := XStructure.mk f _ _ _) =
      BordObject.mk X (tangential := XStructure.mk f e h₁ h₂)
    congr 2
    funext x
    exact isEmptyElim (x : X)

end General

section Framed

open OrthoFramedPoints (PointSpace framing standardPos reflectLastFrame pointTrivialEquiv)

/-- Example. The dual of the `+` point of `Bord_{ℓ+1}`, the point with the standard framing: its
framing is the reflection `(ξ¹, …, ξ^ℓ, ξ^{ℓ+1}) ↦ (ξ¹, …, ξ^ℓ, -ξ^{ℓ+1})`. -/
theorem dualObject_standardPos_apply (ℓ : ℕ) (p : (standardPos ℓ).PointSpace)
    (v : TangentSpace (modelWithCornersEuclideanQuadrant 0) p)
    (w : EuclideanSpace ℝ (Fin (ℓ + 1))) (i : Fin (ℓ + 1)) :
    (((⟨(standardPos ℓ).PointSpace, (standardPos ℓ).framing⟩ :
          BordObject.{0} (ℓ + 1) (Trivial Unit (EuclideanSpace ℝ (Fin (ℓ + 1))))).dualObject
        ℓ.succ_pos).tangential.fiberEquiv p (v, (pointTrivialEquiv (ℓ + 1)).symm w) :
      EuclideanSpace ℝ (Fin (ℓ + 1))) i = if i = Fin.last ℓ then -w i else w i := by
  rw [dualObject_tangential_apply]
  show ((↑(1 : orthogonalGroup (Fin (ℓ + 1)) ℝ) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ) *ᵥ
    (EuclideanSpace.equiv (Fin (ℓ + 1)) ℝ (pointTrivialEquiv (ℓ + 1) _))) i = _
  rw [OneMemClass.coe_one, Matrix.one_mulVec]
  simp [pointTrivialEquiv, Fin.ext_iff]
  rfl

/-- Example. In `Bord_3` the dual of the `+` point is framed by
`(ξ¹, ξ², ξ³) ↦ (ξ¹, ξ², -ξ³)`. -/
theorem dualObject_standardPos_three (a b c : ℝ) (p : (standardPos 2).PointSpace)
    (v : TangentSpace (modelWithCornersEuclideanQuadrant 0) p) :
    (((⟨(standardPos 2).PointSpace, (standardPos 2).framing⟩ :
          BordObject.{0} 3 (Trivial Unit (EuclideanSpace ℝ (Fin 3)))).dualObject
        (Nat.succ_pos 2)).tangential.fiberEquiv p (v, (pointTrivialEquiv 3).symm !₂[a, b, c]) :
      EuclideanSpace ℝ (Fin 3)) = !₂[a, b, -c] := by
  ext i
  rw [dualObject_standardPos_apply]
  fin_cases i <;> simp [Fin.ext_iff]

/-- Property. For orthonormally framed points the dual object is the object of the frames
multiplied on the right by the reflection of the last coordinate. -/
theorem dualObject_framing {ℓ : ℕ} (P : OrthoFramedPoints (Fin (ℓ + 1))) :
    (⟨P.PointSpace, P.framing⟩ :
        BordObject.{0} (ℓ + 1) (Trivial Unit (EuclideanSpace ℝ (Fin (ℓ + 1))))).dualObject
        ℓ.succ_pos =
      ⟨PointSpace (⟨P.carrier, fun p => P.frame p * reflectLastFrame ℓ⟩ :
          OrthoFramedPoints (Fin (ℓ + 1))), framing _⟩ := by
  show BordObject.mk P.PointSpace (tangential := XStructure.mk _ _ _ _) =
    BordObject.mk P.PointSpace (tangential := XStructure.mk _ _ _ _)
  congr 2
  funext p
  refine LinearEquiv.ext fun vw => ?_
  refine (dualObject_tangential_apply (⟨P.PointSpace, P.framing⟩ :
    BordObject.{0} (ℓ + 1) (Trivial Unit (EuclideanSpace ℝ (Fin (ℓ + 1))))) ℓ.succ_pos p
      vw.1 vw.2).trans ?_
  ext i
  show ((P.frame p : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ) *ᵥ
      (EuclideanSpace.equiv (Fin (ℓ + 1)) ℝ (pointTrivialEquiv (ℓ + 1) _))) i =
    ((↑(P.frame p * reflectLastFrame ℓ) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ) *ᵥ
      (EuclideanSpace.equiv (Fin (ℓ + 1)) ℝ (pointTrivialEquiv (ℓ + 1) vw.2))) i
  rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
  congr 2
  funext j
  simp [pointTrivialEquiv, reflectLastFrame, Matrix.mulVec_diagonal, Fin.ext_iff]
  rfl

/-- Example. The dual of the `+` point of `Bord_{ℓ+1}` is the `-` point: one point, framed by the
reflection of the last coordinate. -/
theorem dualObject_standardPos (ℓ : ℕ) :
    (⟨(standardPos ℓ).PointSpace, (standardPos ℓ).framing⟩ :
        BordObject.{0} (ℓ + 1) (Trivial Unit (EuclideanSpace ℝ (Fin (ℓ + 1))))).dualObject
        ℓ.succ_pos =
      ⟨PointSpace (⟨Unit, fun _ => reflectLastFrame ℓ⟩ : OrthoFramedPoints (Fin (ℓ + 1))),
        framing _⟩ := by
  refine (dualObject_framing (standardPos ℓ)).trans
    (congrArg (fun Q : OrthoFramedPoints (Fin (ℓ + 1)) =>
      (⟨Q.PointSpace, Q.framing⟩ :
        BordObject.{0} (ℓ + 1) (Trivial Unit (EuclideanSpace ℝ (Fin (ℓ + 1)))))) ?_)
  exact congrArg (fun f => (⟨Unit, f⟩ : OrthoFramedPoints (Fin (ℓ + 1))))
    (funext fun _ => one_mul (reflectLastFrame ℓ))

/-- Example. The dual of the `-` point of `Bord_{ℓ+1}` is the `+` point. -/
theorem dualObject_negPoint (ℓ : ℕ) :
    (⟨PointSpace (⟨Unit, fun _ => reflectLastFrame ℓ⟩ : OrthoFramedPoints (Fin (ℓ + 1))),
        framing _⟩ :
        BordObject.{0} (ℓ + 1) (Trivial Unit (EuclideanSpace ℝ (Fin (ℓ + 1))))).dualObject
        ℓ.succ_pos =
      ⟨(standardPos ℓ).PointSpace, (standardPos ℓ).framing⟩ := by
  rw [← dualObject_standardPos, dualObject_dualObject]

/-- Non-example. The dual of the `+` point of `Bord_{ℓ+1}` is not the `+` point. -/
theorem dualObject_standardPos_ne (ℓ : ℕ) :
    (⟨(standardPos ℓ).PointSpace, (standardPos ℓ).framing⟩ :
        BordObject.{0} (ℓ + 1) (Trivial Unit (EuclideanSpace ℝ (Fin (ℓ + 1))))).dualObject
        ℓ.succ_pos ≠
      ⟨(standardPos ℓ).PointSpace, (standardPos ℓ).framing⟩ := fun h =>
  ((dualObject_eq_self_iff _ _).1 h).false ()

end Framed

end DualObjectSanity

end Bordism
