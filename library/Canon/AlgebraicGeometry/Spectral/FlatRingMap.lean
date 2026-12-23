import Canon.FurtherTheory.StolzTeichner.HomotopyRing.Graded
import Canon.FurtherNotions.CommutativeRingSpectrum
import Mathlib.RingTheory.RingHom.Flat

/-!
# Flat maps of ring spectra

A map `A → B` of commutative ring spectra is flat if `π₀B` is flat over `π₀A` and the homotopy
groups of `B` come from those of `A` by extension of scalars along `π₀A → π₀B`.

## Main definitions

* `ComplementaryLemmas.SpectralScheme.homotopyPieceMap`: the maps `π_kA → π_kB`.
* `ComplementaryLemmas.SpectralScheme.IsFlatMap`: flat maps of ring spectra.
-/

open CategoryTheory DirectSum FurtherNotions FurtherTheory TensorProduct

noncomputable section

namespace ComplementaryLemmas.SpectralScheme

open HomotopyPiece StableConjugation

/-- The ring `π₀A` is commutative. -/
instance (A : CommutativeRingSpectrum) : CommRing (HomotopyPiece A.obj 0) where
  __ := (inferInstance : Ring (HomotopyPiece A.obj 0))
  mul_comm x y := of_injective (β := HomotopyPiece A.obj) 0 (by
    rw [of_zero_mul, of_zero_mul]
    refine (of_mul_of (A := HomotopyPiece A.obj) _ _).trans (Eq.trans ?_
      (of_mul_of (A := HomotopyPiece A.obj) _ _).symm)
    refine (of_eq_of_gradedMonoid_eq (mul_comm' A.property _ _)).trans ?_
    rw [zero_mul, Int.negOnePow_zero, one_smul]
    rfl)

variable {A B : CommutativeRingSpectrum} (φ : A ⟶ B)

/-- The homomorphism `π_kA → π_kB` induced by a map of ring spectra. -/
def homotopyPieceMap (k : ℤ) : HomotopyPiece A.obj k →+ HomotopyPiece B.obj k :=
  classLift A.obj.toMatrixGroupSpectrum k (fun _ _ hd hn p => ofLoop hd hn (mapLoop φ.hom.toHom p))
    (fun _ _ _ _ _ _ h => ofLoop_congr _ _
      (h.comp_continuousMap ⟨φ.hom.f _, φ.hom.continuous_f _⟩))
    (fun _ _ _ _ i p q => (congrArg (ofLoop _ _) (GenLoop.ext _ _ fun _ =>
      apply_ite (φ.hom.f _) _ _ _)).trans (ofLoop_transAt _ _ i _ _))
    fun _ _ _ _ p => by
      rw [mapLoop_stabilize]
      exact ofLoop_stabilize _ _ _

/-- The map `φ : A → B` of `E_∞`-rings is flat: the ring homomorphism `π₀A → π₀B` is flat, and the
maps `π_kA ⊗ π₀B → π_kB` over `π₀A`, given by `x ⊗ b ↦ b φ(x)`, are isomorphisms for all `k ∈ ℤ`.

See more: lurie-elliptic-survey p.14
Convention: flatness is defined for maps of `E_∞`-rings, not for modules; `E_∞`-rings are commutative orthogonal ring spectra. -/
def IsFlatMap : Prop :=
  ∃ f : HomotopyPiece A.obj 0 →+* HomotopyPiece B.obj 0, (∀ x, f x = homotopyPieceMap φ 0 x) ∧
    f.Flat ∧
    letI : Algebra (HomotopyPiece A.obj 0) (HomotopyPiece B.obj 0) := f.toAlgebra
    ∀ k : ℤ, ∃ e : HomotopyPiece A.obj k ⊗[HomotopyPiece A.obj 0] HomotopyPiece B.obj 0 ≃+
      HomotopyPiece B.obj k, ∀ x b, e (x ⊗ₜ b) = b • homotopyPieceMap φ k x

end ComplementaryLemmas.SpectralScheme
