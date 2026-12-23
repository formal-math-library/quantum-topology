import Canon.Lemmas.ComplementaryLemmas.LinearSphereRing.Functor
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.CompletedMonoidAlgebra
import Mathlib.RingTheory.AdicCompletion.Topology

/-!
# Completed monoid algebras over Eilenberg–MacLane spectra

Let `q` be an element of a commutative monoid `M`. The Eilenberg–MacLane spectrum of the completion
of `A[M]` along `q` is the completion of the monoid algebra of `M` over the ring spectrum `HA`.

## Main definitions and results

* `ComplementaryLemmas.LinearSphereRing.pointRingEquiv`: the ring `π₀HA` is `A`, by classes of points.
-/

open CategoryTheory FurtherNotions FurtherTheory

noncomputable section

namespace ComplementaryLemmas.LinearSphereRing

open SpectralScheme StableConjugation

variable {A B : Type} [CommRing A] [CommRing B]

/-- The ring `π₀HA` consists of the classes of the elements of `A`. -/
def pointRingEquiv (A : Type) [CommRing A] : A ≃+* HomotopyPiece (linearSphereRing A).obj 0 where
  __ := Equiv.ofBijective _ (bijective_pointClass A)
  map_mul' a b := (congrArg pointClass (map_mul (pointsEquiv A).symm a b)).trans
    (pointClass_mul _ _)
  map_add' a b := by
    have h (a : A) : pointClass ((pointsEquiv A).symm a) = pieceMap 0 (.mulLeft a) 1 :=
      (mul_one _).symm.trans (pointClass_smul a 1)
    refine (h _).trans (Eq.trans ?_ (congrArg₂ (· + ·) (h a) (h b)).symm)
    rw [← AddMonoidHom.add_apply, ← pieceMap_add]
    exact congrArg (pieceMap 0 · 1) (AddMonoidHom.ext (add_mul a b))

theorem map_pointsEquiv_symm (φ : A →+* B) (a : A) :
    (strictPoints.map (ringMap φ)).hom ((pointsEquiv A).symm a) = (pointsEquiv B).symm (φ a) :=
  (pointsEquiv B).injective ((congrArg φ ((pointsEquiv A).apply_symm_apply a)).trans
    ((pointsEquiv B).apply_symm_apply (φ a)).symm)

theorem homotopyPieceMap_ringMap (φ : A →+* B) (a : A) :
    homotopyPieceMap (ringMap φ) 0 (pointRingEquiv A a) = pointRingEquiv B (φ a) :=
  (homotopyPieceMap_pointClass _ _).trans (congrArg pointClass (map_pointsEquiv_symm φ a))

variable {M : Type} [CommMonoid M]

/-- A homomorphism from a monoid to `B` sends its elements to points of `(HB)₀`. -/
abbrev pointsHom (χ : M →* B) : M →* strictPoints.obj (linearSphereRing B) :=
  (pointsEquiv B).symm.toMonoidHom.comp χ

variable (φ : A →+* B) (χ : M →* B)

theorem monoidSum_ringMap (a : M →₀ A) :
    monoidSum (ringMap φ) (pointsHom χ) 0 (a.mapRange (pointRingEquiv A) (map_zero _)) =
      pointRingEquiv B (a.sum fun m x => χ m * φ x) := by
  rw [map_finsuppSum]
  refine (Finsupp.sum_mapRange_index fun m => ?_).trans (Finsupp.sum_congr fun m _ => ?_)
  · rw [map_zero, smul_zero]
  · rw [homotopyPieceMap_ringMap, map_mul]
    rfl

theorem isCompletedMonoidAlgebra {q : M} (h₁ : IsAdicComplete (Ideal.span {χ q}) B)
    (h₂ : ∀ (n : ℕ) y, ∃ a : M →₀ A, χ q ^ n ∣ y - a.sum fun m x => χ m * φ x)
    (h₃ : ∀ (n : ℕ) (a : M →₀ A), χ q ^ n ∣ a.sum (fun m x => χ m * φ x) →
      ∀ m ∈ a.support, q ^ n ∣ m) :
    IsCompletedMonoidAlgebra (ringMap φ) (pointsHom χ) q := fun k => by
  obtain rfl | hk := eq_or_ne k 0
  · have hq (n : ℕ) (z : B) : pointRingEquiv B (χ q ^ n * z) =
        pointClass (pointsHom χ q) ^ n • pointRingEquiv B z := by
      rw [map_mul, map_pow]
      rfl
    refine ⟨?_, fun n => ⟨fun y => ?_, fun a z h => ?_⟩⟩
    · have h := (IsAdicComplete.congr_ringEquiv (Ideal.span {χ q}) (pointRingEquiv B)).2 h₁
      rwa [Ideal.map_span, Set.image_singleton] at h
    · obtain ⟨y, rfl⟩ := (pointRingEquiv B).surjective y
      obtain ⟨a, z, hz⟩ := h₂ n y
      refine ⟨_, pointRingEquiv B z, Eq.trans ?_
        (congrArg (· + _) (monoidSum_ringMap φ χ a).symm)⟩
      rw [← hq, ← map_add, ← hz, add_sub_cancel]
    · obtain ⟨a, rfl⟩ : ∃ b : M →₀ A, b.mapRange (pointRingEquiv A) (map_zero _) = a :=
        ⟨a.mapRange (pointRingEquiv A).symm (map_zero _), Finsupp.ext fun m =>
          (pointRingEquiv A).apply_symm_apply (a m)⟩
      obtain ⟨z, rfl⟩ := (pointRingEquiv B).surjective z
      rw [monoidSum_ringMap, ← hq] at h
      exact fun m hm => h₃ n a ⟨z, (pointRingEquiv B).injective h⟩ m
        (Finsupp.support_mapRange hm)
  · have := subsingleton_homotopyPiece A hk
    have := subsingleton_homotopyPiece B hk
    refine ⟨inferInstance, fun n => ⟨fun y => ⟨0, 0, Subsingleton.elim _ _⟩, fun a z _ m hm => ?_⟩⟩
    exact absurd (Subsingleton.elim _ _) (Finsupp.mem_support_iff.1 hm)

end ComplementaryLemmas.LinearSphereRing
