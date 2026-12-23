/-
Kernels of surjections of a normed space onto the same finite-dimensional space are isomorphic.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Kernels of surjections onto a finite-dimensional space

Two closed subspaces of the same finite codimension of a normed space are isomorphic: with
`R ⊆ W × W` the range of the pair `(f, f')` and a section of the pair over it, an isomorphism of
`R ∩ (0 × W)` with `R ∩ (W × 0)`, which have the same dimension, corrects the identity.

## Main statements

* `ContinuousLinearMap.nonempty_ker_equiv_ker`: the isomorphism of the kernels.
-/

open Module Submodule

namespace ContinuousLinearMap

/-- **Kernels of surjections onto the same finite-dimensional space are isomorphic.** -/
theorem nonempty_ker_equiv_ker {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {f f' : E →L[ℝ] W}
    (hf : Function.Surjective f) (hf' : Function.Surjective f') :
    Nonempty (LinearMap.ker f.toLinearMap ≃L[ℝ] LinearMap.ker f'.toLinearMap) := by
  let P : E →L[ℝ] W × W := f.prod f'
  let R : Submodule ℝ (W × W) := LinearMap.range P.toLinearMap
  obtain ⟨S', hS'⟩ := P.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 P.toLinearMap.surjective_rangeRestrict)
  obtain ⟨S, hS⟩ := S'.exists_extend
  have hPS : ∀ r ∈ R, P (S r) = r := fun r hr => by
    rw [show S r = S' ⟨r, hr⟩ from LinearMap.congr_fun hS ⟨r, hr⟩]
    exact congrArg Subtype.val (LinearMap.congr_fun hS' ⟨r, hr⟩)
  let R₀ : Submodule ℝ (W × W) := R ⊓ LinearMap.ker (LinearMap.fst ℝ W W)
  let R₁ : Submodule ℝ (W × W) := R ⊓ LinearMap.ker (LinearMap.snd ℝ W W)
  have hdim : ∀ π : W × W →ₗ[ℝ] W, (∀ w, ∃ r ∈ R, π r = w) →
      finrank ℝ W + finrank ℝ (R ⊓ LinearMap.ker π : Submodule ℝ (W × W)) = finrank ℝ R := by
    intro π hπ
    rw [← (π.comp R.subtype).finrank_range_add_finrank_ker,
      LinearMap.range_eq_top.2 fun w => ?_, finrank_top, LinearMap.ker_comp,
      ← finrank_map_subtype_eq R, map_comap_subtype]
    obtain ⟨r, hr, hrw⟩ := hπ w
    exact ⟨⟨r, hr⟩, hrw⟩
  have h₀ := hdim (LinearMap.fst ℝ W W) fun w => (hf w).imp' P fun x hx => ⟨⟨x, rfl⟩, hx⟩
  have h₁ := hdim (LinearMap.snd ℝ W W) fun w => (hf' w).imp' P fun x hx => ⟨⟨x, rfl⟩, hx⟩
  let θ : R₀ ≃ₗ[ℝ] R₁ := LinearEquiv.ofFinrankEq _ _ (by
    show finrank ℝ (R ⊓ _ : Submodule ℝ (W × W)) = finrank ℝ (R ⊓ _ : Submodule ℝ (W × W))
    omega)
  obtain ⟨T, hT⟩ := (R₁.subtype ∘ₗ θ.toLinearMap).exists_extend
  obtain ⟨T', hT'⟩ := (R₀.subtype ∘ₗ θ.symm.toLinearMap).exists_extend
  let Sc : W × W →L[ℝ] E := LinearMap.toContinuousLinearMap S
  have hmem₀ : ∀ x : LinearMap.ker f.toLinearMap, P x ∈ R₀ := fun x => ⟨⟨x, rfl⟩, x.2⟩
  have hmem₁ : ∀ y : LinearMap.ker f'.toLinearMap, P y ∈ R₁ := fun y => ⟨⟨y, rfl⟩, y.2⟩
  have hTP : ∀ x : LinearMap.ker f.toLinearMap, T (P x) = (θ ⟨P x, hmem₀ x⟩).1 := fun x =>
    LinearMap.congr_fun hT ⟨P x, hmem₀ x⟩
  have hTP' : ∀ y : LinearMap.ker f'.toLinearMap, T' (P y) = (θ.symm ⟨P y, hmem₁ y⟩).1 := fun y =>
    LinearMap.congr_fun hT' ⟨P y, hmem₁ y⟩
  let φ₀ : LinearMap.ker f.toLinearMap →L[ℝ] E := (ContinuousLinearMap.id ℝ E +
    (Sc.comp (LinearMap.toContinuousLinearMap T) - Sc).comp P).comp (Submodule.subtypeL _)
  let ψ₀ : LinearMap.ker f'.toLinearMap →L[ℝ] E := (ContinuousLinearMap.id ℝ E +
    (Sc.comp (LinearMap.toContinuousLinearMap T') - Sc).comp P).comp (Submodule.subtypeL _)
  have hφ : ∀ x, P (φ₀ x) = T (P x) := fun x => by
    show P ((x : E) + (S (T (P x)) - S (P x))) = _
    rw [map_add, map_sub, hPS _ ((hTP x).symm ▸ (θ _).2.1), hPS (P x) ⟨x, rfl⟩,
      add_sub_cancel]
  have hψ : ∀ y, P (ψ₀ y) = T' (P y) := fun y => by
    show P ((y : E) + (S (T' (P y)) - S (P y))) = _
    rw [map_add, map_sub, hPS _ ((hTP' y).symm ▸ (θ.symm _).2.1), hPS (P y) ⟨y, rfl⟩,
      add_sub_cancel]
  let φ : LinearMap.ker f.toLinearMap →L[ℝ] LinearMap.ker f'.toLinearMap :=
    φ₀.codRestrict _ fun x => show (P (φ₀ x)).2 = 0 by
      rw [hφ, hTP]
      exact (θ ⟨P x, hmem₀ x⟩).2.2
  let ψ : LinearMap.ker f'.toLinearMap →L[ℝ] LinearMap.ker f.toLinearMap :=
    ψ₀.codRestrict _ fun y => show (P (ψ₀ y)).1 = 0 by
      rw [hψ, hTP']
      exact (θ.symm ⟨P y, hmem₁ y⟩).2.2
  refine ⟨ContinuousLinearEquiv.equivOfInverse φ ψ (fun x => Subtype.ext ?_)
    fun y => Subtype.ext ?_⟩
  · have h : T' (P (φ₀ x)) = P x := by
      have he : (⟨P (φ₀ x), hmem₁ (φ x)⟩ : R₁) = θ ⟨P x, hmem₀ x⟩ :=
        Subtype.ext ((hφ x).trans (hTP x))
      exact (hTP' (φ x)).trans (congrArg Subtype.val
        ((congrArg θ.symm he).trans (θ.symm_apply_apply _)))
    show (x : E) + (S (T (P x)) - S (P x)) + (S (T' (P (φ₀ x))) - S (P (φ₀ x))) = x
    rw [h, hφ]
    abel
  · have h : T (P (ψ₀ y)) = P y := by
      have he : (⟨P (ψ₀ y), hmem₀ (ψ y)⟩ : R₀) = θ.symm ⟨P y, hmem₁ y⟩ :=
        Subtype.ext ((hψ y).trans (hTP' y))
      exact (hTP (ψ y)).trans (congrArg Subtype.val
        ((congrArg θ he).trans (θ.apply_symm_apply _)))
    show (y : E) + (S (T' (P y)) - S (P y)) + (S (T (P (ψ₀ y))) - S (P (ψ₀ y))) = y
    rw [h, hψ]
    abel

end ContinuousLinearMap
