import Canon.Lemmas.ChainFactorization.CharacterVariety.LocalSystems

/-!
# The functions on the character variety of a closed surface

The coordinate ring of the character variety of a closed surface for an affine group `G` consists of
the functions on the homomorphisms from the fundamental group of the surface to `G`, over all
commutative algebras, that do not change when the homomorphism is conjugated.

## Main result

* `ChainFactorization.ClassicalCharacterVariety.exists_universal_mem_coordinateRing_iff`: the
  functions on the character variety.
-/

open AffineGroup CategoryTheory TensorProduct

noncomputable section

universe u

namespace ChainFactorization.ClassicalCharacterVariety

variable (H : Type u) [CommRing H] [HopfAlgebra ℂ H] {g : ℕ}

/-- **The functions on the character variety of a closed surface.**  Over `RepRing H g` there is a
universal homomorphism `U` from the fundamental group of a closed surface of genus `g` to the points
of `G`, so that the homomorphisms over a commutative algebra `A` are the algebra maps from
`RepRing H g` to `A`.  An element `f` of `RepRing H g` is in `CoordinateRing H g` exactly when it
has the same value at any two homomorphisms that are conjugate by a point of `G`. -/
theorem exists_universal_mem_coordinateRing_iff {S : Type*} [TopologicalSpace S]
    (hS : Surface.IsOfType S g 0 0) (x : S) :
    ∃ U : FundamentalGroup S x →* Points ℂ H (RepRing H g),
      (∀ (A : Type u) [CommRing A] [Algebra ℂ A] (ρ : FundamentalGroup S x →* Points ℂ H A),
        ∃! φ : RepRing H g →ₐ[ℂ] A, (Points.map φ).comp U = ρ) ∧
      ∀ f : RepRing H g, f ∈ CoordinateRing H g ↔
        ∀ (A : Type u) [CommRing A] [Algebra ℂ A] (φ ψ : RepRing H g →ₐ[ℂ] A) (h : Points ℂ H A),
          (Points.map ψ).comp U = (MulAut.conj h).toMonoidHom.comp ((Points.map φ).comp U) →
            ψ f = φ f := by
  obtain ⟨U, hU, hc⟩ := exists_universal_conjAction H hS x
  have h1 := (hc (conjAction H g)).1 rfl
  refine ⟨U, hU, fun f => ⟨fun hf A _ _ φ ψ h hψ => ?_, fun hf => ?_⟩⟩
  · have h2 := (hU A _).unique hψ (h1 A φ h)
    have h3 : conjAction H g f = f ⊗ₜ 1 := hf
    rw [h2, AlgHom.comp_apply, h3, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  · refine hf _ Algebra.TensorProduct.includeLeft (conjAction H g) (conjugator H g) ?_
    have h2 : (Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft (conjugator H g).hom
        fun _ _ => .all _ _) = AlgHom.id ℂ (RepRing H g ⊗[ℂ] H) :=
      Algebra.TensorProduct.lift_includeLeft_includeRight
    rw [← h1, h2, AlgHom.id_comp]

end ChainFactorization.ClassicalCharacterVariety
