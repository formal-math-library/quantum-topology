import Canon.Algebra.Homology.MatrixFactorization.Arc
import Canon.Algebra.Homology.MatrixFactorization.IsFactorization
import Canon.Algebra.Homology.MatrixFactorization.KoszulFactorization
import Canon.Lemmas.MatrixFactorization.ZeroDifferential
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.MvPowerSeries.Basic

namespace Duplex

universe v u

open CategoryTheory TensorProduct

section General

variable {R : Type u} [CommRing R] {w : R}

/-- The factorizations are exactly the duplexes underlying the objects of the category
`MatrixFactorization R w`. -/
theorem isFactorization_iff_exists_obj_eq (D : Duplex.{v} R w) :
    D.IsFactorization ↔ ∃ M : MatrixFactorization.{v} R w, M.obj = D :=
  ⟨fun h => ⟨⟨D, h⟩, rfl⟩, by rintro ⟨M, rfl⟩; exact M.property⟩

/-- Being a factorization is invariant under isomorphism of duplexes. -/
theorem isFactorization_iff_of_iso {D D' : Duplex.{v} R w} (e : D ≅ D') :
    D.IsFactorization ↔ D'.IsFactorization := by
  have e₀ : D.X₀ ≃ₗ[R] D'.X₀ := LinearEquiv.ofLinearMap e.hom.f₀ e.inv.f₀
    (congrArg Hom.f₀ e.inv_hom_id) (congrArg Hom.f₀ e.hom_inv_id)
  have e₁ : D.X₁ ≃ₗ[R] D'.X₁ := LinearEquiv.ofLinearMap e.hom.f₁ e.inv.f₁
    (congrArg Hom.f₁ e.inv_hom_id) (congrArg Hom.f₁ e.hom_inv_id)
  exact ⟨fun h => ⟨haveI := h.1; Module.Free.of_equiv e₀, haveI := h.2; Module.Free.of_equiv e₁⟩,
    fun h => ⟨haveI := h.1; Module.Free.of_equiv e₀.symm,
      haveI := h.2; Module.Free.of_equiv e₁.symm⟩⟩

/-- The shift, which exchanges the two modules, preserves and detects factorizations. -/
theorem isFactorization_shift_iff (D : Duplex.{v} R w) :
    (shift.obj D).IsFactorization ↔ D.IsFactorization :=
  and_comm

/-- The source's rank-one example: `{a, b} = (R --a--> R --b--> R)` is a factorization of `ab`. -/
theorem isFactorization_rankOne (a b : R) (hw : a * b = w) : (rankOne a b hw).IsFactorization :=
  ⟨Module.Free.self R, Module.Free.self R⟩

/-- The tensor product of two factorizations is a factorization. -/
theorem isFactorization_tensorProduct {w₁ w₂ : R} (M : Duplex.{v} R w₁) (N : Duplex.{v} R w₂)
    (hw : w₁ + w₂ = w) (hM : M.IsFactorization) (hN : N.IsFactorization) :
    (M.tensorProduct N hw).IsFactorization := by
  obtain ⟨_, _⟩ := hM
  obtain ⟨_, _⟩ := hN
  exact ⟨(inferInstance : Module.Free R ((M.X₀ ⊗[R] N.X₀) × (M.X₁ ⊗[R] N.X₁))),
    (inferInstance : Module.Free R ((M.X₀ ⊗[R] N.X₁) × (M.X₁ ⊗[R] N.X₀)))⟩

/-- The source's Koszul example: the Koszul factorization `{a, b}` of two sequences of length
`m` is a factorization of `∑ᵢ aᵢ bᵢ`, for every `m`; for `m = 0` it is `R → 0 → R`. -/
theorem isFactorization_koszulFactorization :
    ∀ (m : ℕ) (a b : Fin m → R), (koszulFactorization m a b).IsFactorization
  | 0, _, _ => ⟨Module.Free.self R, Module.Free.of_subsingleton R PUnit⟩
  | 1, a, b => isFactorization_rankOne (a 0) (b 0) _
  | m + 2, _, _ => isFactorization_tensorProduct _ _ _
      (isFactorization_koszulFactorization (m + 1) _ _) (isFactorization_rankOne _ _ rfl)

/-- A module `P`, as the duplex `P → 0 → P` of potential `0`, is a factorization exactly when `P`
is free. -/
theorem isFactorization_ofModule_iff (P : ModuleCat.{v} R) :
    (withZeroDifferential P (ModuleCat.of _ PUnit)).IsFactorization ↔ Module.Free R P :=
  ⟨fun h => h.1, fun h => ⟨h, Module.Free.of_subsingleton R PUnit⟩⟩

/-- The ranks of the two modules of a factorization need not agree when `w = 0`: in `R → 0 → R`
they are `1` and `0`. -/
theorem isFactorization_ofModule_self [Nontrivial R] :
    (withZeroDifferential (ModuleCat.of R R) (ModuleCat.of _ PUnit)).IsFactorization ∧
      Module.finrank R (withZeroDifferential (ModuleCat.of R R) (ModuleCat.of _ PUnit)).X₀ = 1 ∧
      Module.finrank R (withZeroDifferential (ModuleCat.of R R) (ModuleCat.of _ PUnit)).X₁ = 0 :=
  ⟨(isFactorization_ofModule_iff _).2 (Module.Free.self R), Module.finrank_self R,
    haveI : Subsingleton (withZeroDifferential (ModuleCat.of R R) (ModuleCat.of _ PUnit)).X₁ :=
      (inferInstance : Subsingleton PUnit)
    Module.finrank_zero_of_subsingleton⟩

end General

section Examples

/-- The source's example of an empty set of variables: over a field every duplex is a
factorization, so the factorizations of `0` over `ℚ` are all 2-periodic complexes of `ℚ`-vector
spaces. -/
theorem isFactorization_of_field {K : Type u} [Field K] {w : K} (D : Duplex.{v} K w) :
    D.IsFactorization :=
  ⟨Module.Free.of_divisionRing K _, Module.Free.of_divisionRing K _⟩

/-- No finiteness is required: `ℤ^(ℕ) → 0 → ℤ^(ℕ)` is a factorization of `0` whose module in
degree `0` is not finitely generated. -/
theorem isFactorization_infinite_rank :
    (withZeroDifferential (ModuleCat.of ℤ (ℕ →₀ ℤ)) (ModuleCat.of _ PUnit)).IsFactorization ∧
      ¬ Module.Finite ℤ (withZeroDifferential (ModuleCat.of ℤ (ℕ →₀ ℤ)) (ModuleCat.of _ PUnit)).X₀ :=
  ⟨(isFactorization_ofModule_iff _).2 (inferInstance : Module.Free ℤ (ℕ →₀ ℤ)), fun h => by
    have : Module.Finite ℤ (ℕ →₀ ℤ) := h
    have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℤ) (ι := ℕ))
    exact not_finite ℕ⟩

/-- The duplex `ℤ/2 → 0 → ℤ/2` over `ℤ` is not a factorization: its module in degree `0` is not
free. -/
theorem not_isFactorization_zmod_zero :
    ¬ (⟨ModuleCat.of ℤ (ZMod 2), ModuleCat.of ℤ PUnit, 0, 0, by simp, by simp⟩ :
      Duplex.{0} ℤ 0).IsFactorization := fun h => by
  have h₀ : Module.Free ℤ (ZMod 2) := h.1
  have e : (1 : ZMod 2) = 0 :=
    Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero (two_ne_zero (α := ℤ))) (by decide)
  revert e
  decide

/-- The duplex `0 → ℤ/2 → 0` over `ℤ` is not a factorization: its module in degree `1` is not
free. -/
theorem not_isFactorization_zero_zmod :
    ¬ (⟨ModuleCat.of ℤ PUnit, ModuleCat.of ℤ (ZMod 2), 0, 0, by simp, by simp⟩ :
      Duplex.{0} ℤ 0).IsFactorization := fun h => by
  have h₁ : Module.Free ℤ (ZMod 2) := h.2
  have e : (1 : ZMod 2) = 0 :=
    Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero (two_ne_zero (α := ℤ))) (by decide)
  revert e
  decide

/-- Free is more than projective: over `ℤ × ℤ` the ideal generated by `(1, 0)`, a direct summand
of the ring, gives a duplex `P → 0 → P` that is not a factorization. -/
theorem not_isFactorization_ofModule_span :
    ¬ (withZeroDifferential (ModuleCat.of (ℤ × ℤ)
      (Ideal.span {((1 : ℤ), (0 : ℤ))} : Ideal (ℤ × ℤ))) (ModuleCat.of _ PUnit)).IsFactorization := fun h => by
  have hf : Module.Free (ℤ × ℤ) (Ideal.span {((1 : ℤ), (0 : ℤ))} : Ideal (ℤ × ℤ)) := h.1
  obtain ⟨⟨ι, b⟩⟩ := hf
  have hmem : ((1 : ℤ), (0 : ℤ)) ∈ (Ideal.span {((1 : ℤ), (0 : ℤ))} : Ideal (ℤ × ℤ)) :=
    Ideal.subset_span rfl
  have hne : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    have h0 := b.repr.injective (Subsingleton.elim (b.repr ⟨_, hmem⟩) (b.repr 0))
    exact one_ne_zero (α := ℤ) (congrArg (fun x => x.1.1) h0)
  obtain ⟨i⟩ := hne
  have hz : ((0 : ℤ), (1 : ℤ)) • b i = 0 := by
    obtain ⟨x, hx⟩ := b i
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    exact Subtype.ext (Prod.ext (by simp) (by simp))
  have hr := congrArg (fun f => f i) (congrArg b.repr hz)
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hr
  exact one_ne_zero (α := ℤ) (congrArg Prod.snd hr)

end Examples

end Duplex
