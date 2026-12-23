import Canon.AlgebraicTopology.KTheory.Equivariant.RealIdempotent
import Canon.Lemmas.KTheory.PushForward.LocalTriviality
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Tests of the equivariant real K-theory

The character of a bundle at a fixed point is a ring homomorphism on the virtual bundles.
-/

namespace ComplementaryLemmas

open Matrix
open scoped Kronecker

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]

/-- The trace of a group element on the fibre over a point that it fixes. -/
noncomputable def RealIdempotent.character (g : G) (x : X) (P : RealIdempotent G X) : ℝ :=
  (P.rep g * P.matrix x).trace

/-- The character at a group element and a point that it fixes is a ring homomorphism on
the virtual bundles. -/
noncomputable def EquivariantKO.character (g : G) (x : X) (hx : g • x = x) :
    EquivariantKO G X →+* ℝ :=
  RingQuot.lift ⟨FreeCommRing.lift (RealIdempotent.character g x), by
    rintro _ _ (⟨u, v, hvu, huv, hu, hv⟩ | ⟨P, Q⟩ | ⟨P, Q⟩ | _)
    · rename_i P Q
      simp only [FreeCommRing.lift_of, RealIdempotent.character]
      rw [← hvu, ← huv, ← Matrix.mul_assoc, hv, hx, Matrix.mul_assoc, Matrix.trace_mul_comm,
        Matrix.mul_assoc]
    · simp only [FreeCommRing.lift_of, map_add, RealIdempotent.character]
      change (fromBlocks (P.rep g) 0 0 (Q.rep g) *
        fromBlocks (P.matrix x) 0 0 (Q.matrix x)).trace = _
      simp [fromBlocks_multiply, Matrix.trace]
    · simp only [FreeCommRing.lift_of, map_mul, RealIdempotent.character]
      change (P.rep g ⊗ₖ Q.rep g * P.matrix x ⊗ₖ Q.matrix x).trace = _
      rw [← mul_kronecker_mul, trace_kronecker]
    · simp only [FreeCommRing.lift_of, map_one, RealIdempotent.character]
      change ((1 : Matrix Unit Unit ℝ) * 1).trace = 1
      simp⟩

theorem EquivariantKO.character_of (g : G) (x : X) (hx : g • x = x) (P : RealIdempotent G X) :
    EquivariantKO.character g x hx (.of P) = P.character g x :=
  (RingQuot.lift_mkRingHom_apply _ _ _).trans (FreeCommRing.lift_of _ _)

/-- The character of a pullback is the character at the image of the point. -/
theorem EquivariantKO.character_pullback {Y : Type*} [TopologicalSpace Y] [MulAction G Y] (g : G)
    (y : Y) (hy : g • y = y) (f : Y →[G] X) (hf : Continuous f) (z : EquivariantKO G X) :
    EquivariantKO.character g y hy (EquivariantKO.pullback f hf z) =
      EquivariantKO.character g (f y) ((map_smul f g y).symm.trans (congrArg f hy)) z := by
  refine RingHom.congr_fun
    (f := (EquivariantKO.character g y hy).comp (EquivariantKO.pullback f hf))
    (RingQuot.ringQuot_ext _ _ (FreeCommRing.hom_ext fun P => ?_)) z
  exact (congrArg _ (pullback_of f hf P)).trans ((character_of g y hy _).trans
    (character_of g (f y) _ P).symm)

/-- The continuous linear map of a square matrix, as a homomorphism of monoids. -/
noncomputable def continuousLinearOfMatrix (ι : Type) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ →* ((ι → ℝ) →L[ℝ] ι → ℝ) where
  toFun M := (toLin' M).toContinuousLinearMap
  map_one' := ContinuousLinearMap.ext fun v => by simp
  map_mul' M N := ContinuousLinearMap.ext fun v => by simp

theorem continuous_continuousLinearOfMatrix (ι : Type) [Fintype ι] [DecidableEq ι] :
    Continuous (continuousLinearOfMatrix ι) :=
  LinearMap.continuous_of_finiteDimensional
    ((toLin' : Matrix ι ι ℝ ≃ₗ[ℝ] _).trans LinearMap.toContinuousLinearMap).toLinearMap

/-- The images of the idempotents form a direct summand of a product bundle. -/
noncomputable def RealIdempotent.summand (P : RealIdempotent G X) : KTheory.TrivialSummand G X where
  Ambient := P.index → ℝ
  rep := (continuousLinearOfMatrix P.index).comp P.rep
  continuous_rep := (continuous_continuousLinearOfMatrix P.index).comp P.continuous_rep
  proj x := continuousLinearOfMatrix P.index (P.matrix x)
  continuous_proj := (continuous_continuousLinearOfMatrix P.index).comp (map_continuous P.matrix)
  proj_mul_self x := (map_mul _ _ _).symm.trans (congrArg _ (P.isIdempotentElem x))
  proj_mul_rep g x := (map_mul _ _ _).symm.trans
    ((congrArg _ (P.equivariant g x).symm).trans (map_mul _ _ _))

/-- The images of the idempotents are the fibres of an equivariant real vector bundle. -/
theorem RealIdempotent.exists_vectorBundle [IsTopologicalGroup G] [ContinuousSMul G X]
    (P : RealIdempotent G X) : ∃ E : KTheory.EquivariantVectorBundle G X,
      ∀ x, Nonempty (E.Fibre x ≃ₗ[ℝ] LinearMap.range (toLin' (P.matrix x))) := by
  refine ⟨P.summand.bundle, fun x => ⟨LinearEquiv.ofEq _ _ (Submodule.ext fun v => ?_)⟩⟩
  constructor
  · intro h
    exact ⟨v, h⟩
  · rintro ⟨w, rfl⟩
    exact (Matrix.toLin'_mul_apply _ _ w).symm.trans
      (LinearMap.congr_fun (congrArg toLin' (P.isIdempotentElem x)) w)

end ComplementaryLemmas
