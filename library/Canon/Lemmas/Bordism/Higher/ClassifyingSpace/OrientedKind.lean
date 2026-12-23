/-
Families of oriented bordisms.
-/
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.Nerve
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Determinant

/-!
# Families of oriented bordisms

An orientation of a vector space of dimension `n` is given by the signs of the tuples of `n`
vectors.  So a continuous family of orientations of the vertical tangent spaces of a family of
bordisms is a function on the frames of these spaces with values in the signs, and the families of
oriented bordisms are a kind of families with a groupoid of isomorphisms and a classifying space.

## Main definitions

* `HigherBord.IsOrientationSign`: the signs of the tuples for an orientation.
* `HigherBord.orientedKind n k`: the families of oriented bordisms.
-/

open Module

namespace HigherBord

section Sign

variable {n : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The signs of the tuples of `n` vectors for an orientation: the signs of the values of an
alternating form that is not zero. -/
def IsOrientationSign (s : (Fin n → V) → SignType) : Prop :=
  ∃ α : V [⋀^Fin n]→ₗ[ℝ] ℝ, α ≠ 0 ∧ ∀ v, s v = SignType.sign (α v)

namespace IsOrientationSign

variable {s s' : (Fin n → V) → SignType}

/-- An isomorphism carries an orientation back. -/
theorem comp (hs : IsOrientationSign s) (e : W ≃ₗ[ℝ] V) :
    IsOrientationSign fun w => s fun i => e (w i) := by
  obtain ⟨α, hα, h⟩ := hs
  refine ⟨α.compLinearMap e, fun h₀ => hα ?_, fun w => h _⟩
  ext v
  have := DFunLike.congr_fun h₀ fun i => e.symm (v i)
  simpa using this

/-- A basis has a sign. -/
theorem apply_basis_ne_zero (hs : IsOrientationSign s) (b : Basis (Fin n) ℝ V) : s b ≠ 0 := by
  obtain ⟨α, hα, h⟩ := hs
  rw [h, sign_ne_zero]
  intro h₀
  exact hα ((α.eq_smul_basis_det b).trans (by rw [h₀, zero_smul]))

/-- Tuples with a sign are linearly independent. -/
theorem linearIndependent (hs : IsOrientationSign s) {v : Fin n → V} (hv : s v ≠ 0) :
    LinearIndependent ℝ v := by
  obtain ⟨α, hα, h⟩ := hs
  rw [h, sign_ne_zero] at hv
  by_contra h₀
  exact hv (α.map_linearDependent v h₀)

/-- Orientations with the same sign at a basis agree. -/
theorem eq_of_basis (hs : IsOrientationSign s) (hs' : IsOrientationSign s')
    (b : Basis (Fin n) ℝ V) (h : s b = s' b) : s = s' := by
  obtain ⟨α, hα, hα'⟩ := hs
  obtain ⟨β, hβ, hβ'⟩ := hs'
  rw [hα', hβ'] at h
  funext v
  rw [hα', hβ', α.eq_smul_basis_det b, β.eq_smul_basis_det b, AlternatingMap.smul_apply,
    AlternatingMap.smul_apply, smul_eq_mul, smul_eq_mul, sign_mul, sign_mul, h]

end IsOrientationSign

end Sign

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The signs of the frames of the vertical tangent space at a point. -/
def PBordSimplex.signAt (σ : PBordSimplex r n d k l) (f : verticalTuples (Fin n) σ.M → SignType)
    (x : σ.M) (v : Fin n → verticalSpace σ.M x) : SignType :=
  f ⟨(x, fun i => v i), x.2, fun i => (v i).2⟩

variable (n k) in
/-- The families of oriented bordisms: a continuous family of orientations of the vertical tangent
spaces is given by the signs of the frames. -/
def orientedKind : FamilyKind n d k (Fin n) SignType where
  Mem σ f := (∀ x, IsOrientationSign (σ.signAt f x)) ∧ ∀ s ≠ 0, IsOpen (f ⁻¹' {s})
  spatial {r l m σ f} hf e := by
    refine ⟨fun x => ?_, fun s hs => (hf.2 s hs).preimage (Continuous.subtype_mk ?_ _)⟩
    · exact (hf.1 ⟨Total.map e x, x.2⟩).comp
        (LinearEquiv.ofEq _ _ (σ.verticalSpace_spatial e x x.2))
    · exact ((Total.continuous_map e).comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)

end HigherBord
