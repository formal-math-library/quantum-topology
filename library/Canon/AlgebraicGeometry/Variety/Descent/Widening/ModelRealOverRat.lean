import Canon.AlgebraicGeometry.Variety.Descent
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.Analysis.Complex.Polynomial.Basic

open CategoryTheory Limits Polynomial TensorProduct

namespace ModelWidening

open AlgebraicGeometry

/-- If `B ≅ k ⊗_{k₀} A` as `k`-algebras, then `Spec A`
(over `k₀`) is a model of `Spec B` (over `k`) over `k₀`, via
`Spec A ×_{k₀} k ≅ Spec (A ⊗_{k₀} k) ≅ Spec B`. No hypothesis on the extension `k / k₀`.

Original citation: Milne, Modular Functions and Modular Forms, p. 92.
See more: Borovoi, Equivariant models of spherical varieties, arXiv:1710.02471, §5.1.
Catalogue: nt-def-model-of-a-variety. -/
noncomputable def ofAlgEquiv {k₀ k A B : Type} [Field k₀] [Field k] [Algebra k₀ k]
    [CommRing A] [Algebra k₀ A] [CommRing B] [Algebra k B] (e : B ≃ₐ[k] k ⊗[k₀] A) :
    Scheme.Model k₀ (Spec.map (CommRingCat.ofHom (algebraMap k B))) where
  X₀ := Spec (.of A)
  f₀ := Spec.map (CommRingCat.ofHom (algebraMap k₀ A))
  iso := Over.isoMk (pullbackSpecIso k₀ A k ≪≫ Scheme.Spec.mapIso
      (e.toRingEquiv.trans (Algebra.TensorProduct.comm k₀ k A).toRingEquiv).toCommRingCatIso.op)
    (by
      dsimp
      rw [Category.assoc, ← Spec.map_comp, ← pullbackSpecIso_hom_snd]
      congr 2
      ext c
      simp [Algebra.TensorProduct.comm_tmul])

/-- The widened instance, fact (1): the affine line `𝔸¹_ℚ = Spec ℚ[X]` is a model over `ℚ` of
the affine line `𝔸¹_ℝ = Spec ℝ[X]`, via `ℝ[X] ≅ ℝ ⊗_ℚ ℚ[X]`. A standard treatment assumes `k` an algebraic
closure of `k₀`; here `k = ℝ` is not one
over `k₀ = ℚ` (`not_isAlgClosure_rat_real`).

Original citation: Milne, Modular Functions and Modular Forms, p. 92.
See more: Borovoi, Equivariant models of spherical varieties, arXiv:1710.02471, §5.1.
Catalogue: nt-def-model-of-a-variety. -/
noncomputable def realLineOverRat :
    Scheme.Model ℚ (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℝ[X]))) :=
  ofAlgEquiv (polyEquivTensor' ℚ ℝ)

/-- Identification of the widened instance: its underlying scheme is `Spec ℚ[X]`.

Original citation: Milne, Modular Functions and Modular Forms, p. 92.
See more: Borovoi, Equivariant models of spherical varieties, arXiv:1710.02471, §5.1.
Catalogue: nt-def-model-of-a-variety. -/
theorem realLineOverRat_X₀ : realLineOverRat.X₀ = Spec (.of ℚ[X]) := rfl

/-- The dropped assumption fails at the widened instance, fact (2): `ℝ` is not an algebraic
closure of `ℚ`, since `ℝ` is not algebraically closed (`X² + 1` has no root in `ℝ`).

Original citation: Milne, Modular Functions and Modular Forms, p. 92.
See more: Borovoi, Equivariant models of spherical varieties, arXiv:1710.02471, §5.1.
Catalogue: nt-def-model-of-a-variety. -/
theorem not_isAlgClosure_rat_real : ¬ IsAlgClosure ℚ ℝ := fun h => by
  obtain ⟨x, hx⟩ := @IsAlgClosed.exists_pow_nat_eq ℝ _ h.isAlgClosed (-1) 2 two_pos
  nlinarith [sq_nonneg x]

/-- The standard case given back: the affine line `𝔸¹_ℝ` is a model over `ℝ` of `𝔸¹_ℂ`, via
`ℂ[X] ≅ ℂ ⊗_ℝ ℝ[X]`; here `ℂ` is an algebraic closure of `ℝ` (`isAlgClosure_real_complex`).

Original citation: Milne, Modular Functions and Modular Forms, p. 92.
See more: Borovoi, Equivariant models of spherical varieties, arXiv:1710.02471, §5.1.
Catalogue: nt-def-model-of-a-variety. -/
noncomputable def complexLineOverReal :
    Scheme.Model ℝ (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X]))) :=
  ofAlgEquiv (polyEquivTensor' ℝ ℂ)

/-- The usual assumption holds in the standard case: `ℂ` is an algebraic closure of `ℝ`.

Original citation: Milne, Modular Functions and Modular Forms, p. 92.
See more: Borovoi, Equivariant models of spherical varieties, arXiv:1710.02471, §5.1.
Catalogue: nt-def-model-of-a-variety. -/
theorem isAlgClosure_real_complex : IsAlgClosure ℝ ℂ :=
  ⟨Complex.isAlgClosed, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩

end ModelWidening
