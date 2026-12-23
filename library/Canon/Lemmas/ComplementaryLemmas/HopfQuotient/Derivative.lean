/-
The derivative of a homomorphism of affine groups that is smooth on a cover.
-/
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.ComplementaryLemmas.HopfQuotient.Points
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Smooth.Basic

/-!
# Surjectivity of the derivative of a homomorphism of affine groups

Let `q : A → H` be a map of commutative Hopf algebras over a field, so a homomorphism from the group
`Spec H` to the group `Spec A`.  If some algebra `B` over `H`, not zero, is formally smooth over
`A`, then every tangent vector of `Spec A` at the unit is the image of one of `Spec H`: it gives a
family of tangent vectors over `Spec B`, which lifts to `Spec H` and can be moved back to the unit.

## Main results

* `ComplementaryLemmas.surjective_map_of_formallySmooth`: the derivative is surjective.
-/

noncomputable section

namespace ComplementaryLemmas

open HopfAlgebra WithConv

variable {k A H B : Type*} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing H] [HopfAlgebra k H]
  [CommRing B] [Algebra k B]

variable (B) in
/-- The point with values in the dual numbers over `B` of a tangent vector at the unit. -/
def tangentPoint (ξ : PointDerivation k A) : A →ₐ[k] DualNumber B :=
  AlgHom.ofLinearMap
    (Algebra.linearMap k _ ∘ₗ Coalgebra.counit +
      (PointDerivation.toForm k A ξ).smulRight DualNumber.eps)
    (by simp [PointDerivation.toForm_one]) fun a b => by
      have h := DualNumber.eps_mul_eps (R := B)
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
        Algebra.linearMap_apply, Bialgebra.counit_mul, map_mul, PointDerivation.toForm_mul,
        Algebra.smul_def, map_add]
      linear_combination (-algebraMap k (DualNumber B) (PointDerivation.toForm k A ξ a) *
        algebraMap k (DualNumber B) (PointDerivation.toForm k A ξ b)) * h

/-- The point of a tangent vector lies over the unit. -/
theorem fst_tangentPoint (ξ : PointDerivation k A) (a : A) :
    (tangentPoint B ξ a).fst = algebraMap k B (Coalgebra.counit a) := by
  simp [tangentPoint, TrivSqZeroExt.algebraMap_eq_inl']

/-- The infinitesimal part of the point of a tangent vector. -/
theorem snd_tangentPoint (ξ : PointDerivation k A) (a : A) :
    (tangentPoint B ξ a).snd = algebraMap k B (PointDerivation.toForm k A ξ a) := by
  simp [tangentPoint, Algebra.algebraMap_eq_smul_one]

variable [Algebra A B] [IsScalarTower k A B]

/-- An infinitesimal deformation of the map from `A` to a formally smooth algebra `B` extends to
`B`. -/
theorem exists_lift_of_formallySmooth [Algebra.FormallySmooth A B] (θ : A →ₐ[k] DualNumber B)
    (hθ : ∀ a, (θ a).fst = algebraMap A B a) :
    ∃ l : B →ₐ[k] DualNumber B, (∀ a, l (algebraMap A B a) = θ a) ∧ ∀ x, (l x).fst = x := by
  let : Algebra A (DualNumber B) := θ.toRingHom.toAlgebra
  let g : DualNumber B →ₐ[A] B := { TrivSqZeroExt.fstHom k B B with commutes' := hθ }
  have hg : IsNilpotent (RingHom.ker (g : DualNumber B →+* B)) :=
    ⟨2, TrivSqZeroExt.kerIdeal_sq B B⟩
  let l := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A B) g
    (fun x => ⟨TrivSqZeroExt.inl x, rfl⟩) hg
  refine ⟨{ l.toRingHom with commutes' := fun c => ?_ }, fun a => l.commutes a, fun x => ?_⟩
  · change l (algebraMap k B c) = _
    rw [IsScalarTower.algebraMap_apply k A B, l.commutes]
    exact θ.commutes c
  · exact Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A B) g _ hg x

/-- If an algebra over `H` that is not zero is formally smooth over `A`, then the derivative of the
homomorphism from `Spec H` to `Spec A` is surjective. -/
theorem surjective_map_of_formallySmooth [Algebra.FormallySmooth A B] [Nontrivial B]
    (q : A →ₐc[k] H) (b : H →ₐ[k] B) (hb : ∀ a, b (q a) = algebraMap A B a) :
    Function.Surjective (PointDerivation.map q) := by
  intro ξ
  let b' : H →ₐ[k] DualNumber B := (TrivSqZeroExt.inlAlgHom k B B).comp b
  let θ := (toConv (b'.comp (q : A →ₐ[k] H)) * toConv (tangentPoint B ξ)).ofConv
  have h1 : (TrivSqZeroExt.fstHom k B B).comp (tangentPoint B ξ) =
      ofConv (1 : WithConv (A →ₐ[k] B)) := AlgHom.ext (fst_tangentPoint ξ)
  have hθ (a : A) : (θ a).fst = algebraMap A B a := by
    have h2 := AlgHom.comp_convMul_distrib (TrivSqZeroExt.fstHom k B B)
      (toConv (b'.comp (q : A →ₐ[k] H))) (toConv (tangentPoint B ξ))
    rw [ofConv_toConv, ofConv_toConv, h1, toConv_ofConv, mul_one, ofConv_toConv] at h2
    exact (congr($h2 a)).trans (hb a)
  obtain ⟨l, hl, hl'⟩ := exists_lift_of_formallySmooth θ hθ
  let γ : H →ₐ[k] DualNumber B :=
    (toConv (b'.comp (antipodeAlgHom k H)) * toConv (l.comp b)).ofConv
  have hγ (a : A) : γ (q a) = tangentPoint B ξ a := by
    have h2 : (l.comp b).comp (q : A →ₐ[k] H) = θ := AlgHom.ext fun a =>
      (congrArg l (hb a)).trans (hl a)
    exact congr($(antipode_convMul_comp q h2) a)
  have hγ' (x : H) : (γ x).fst = algebraMap k B (Coalgebra.counit x) := by
    have h2 := AlgHom.comp_convMul_distrib (TrivSqZeroExt.fstHom k B B)
      (toConv (b'.comp (antipodeAlgHom k H))) (toConv (l.comp b))
    have h3 : (TrivSqZeroExt.fstHom k B B).comp (l.comp b) = b := AlgHom.ext fun x => hl' _
    have h4 : (TrivSqZeroExt.fstHom k B B).comp (b'.comp (antipodeAlgHom k H)) =
      b.comp (antipodeAlgHom k H) := rfl
    rw [ofConv_toConv, ofConv_toConv, h3, h4, antipode_convMul] at h2
    exact congr($h2 x)
  obtain ⟨r, hr⟩ := (Algebra.linearMap k B).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k B).injective)
  refine ⟨PointDerivation.mk
    (r ∘ₗ ((TrivSqZeroExt.sndHom B B).restrictScalars k ∘ₗ γ.toLinearMap)) ?_, ?_⟩
  · intro x y
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      LinearMap.restrictScalars_apply, TrivSqZeroExt.sndHom_apply, TrivSqZeroExt.snd_mul, hγ',
      op_smul_eq_smul, smul_eq_mul, map_add, ← Algebra.smul_def, map_smul]
    ring
  · ext a
    have h2 (c : k) : r (algebraMap k B c) = c := LinearMap.congr_fun hr c
    simp [hγ, snd_tangentPoint, h2]

end ComplementaryLemmas
