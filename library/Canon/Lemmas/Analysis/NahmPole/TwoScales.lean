/-
Fredholm operators on two pairs of spaces, one inside the other.
-/
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# Fredholm operators on two pairs of spaces

Let `T : X → Y` be the restriction of a Fredholm operator `T₁ : X₁ → Y₁`.  If the cokernel of `T` is
finite-dimensional too, then among infinitely many independent functionals on `Y` whose compositions
with `T` are continuous for `X₁` some combination is continuous for `Y₁`.

## Main results

* `KapustinWitten.exists_abs_le_of_isFredholm`: this statement.
-/

open Module

namespace KapustinWitten

variable {X Y X₁ Y₁ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup Y₁]
  [NormedSpace ℝ Y₁] {B : Type*} [AddCommGroup B] [Module ℝ B]

/-- **Functionals on two scales.** -/
theorem exists_abs_le_of_isFredholm (hB : ¬ Module.Finite ℝ B) {T : X →L[ℝ] Y}
    (hT : T.IsFredholm) {T₁ : X₁ →L[ℝ] Y₁} (hT₁ : T₁.IsFredholm) {ι : X →L[ℝ] X₁} {κ : Y →L[ℝ] Y₁}
    (h : ∀ u, T₁ (ι u) = κ (T u)) (η : B →ₗ[ℝ] Y →L[ℝ] ℝ)
    (hζ : ∀ b, ∃ ζ : X₁ →L[ℝ] ℝ, ∀ u, η b (T u) = ζ (ι u)) :
    ∃ b ≠ 0, ∃ C, ∀ f, |η b f| ≤ C * ‖κ f‖ := by
  choose ζ₀ hζ₀ using hζ
  let β := Basis.ofVectorSpace ℝ B
  let ζ : B →ₗ[ℝ] X₁ →L[ℝ] ℝ := β.constr ℝ fun i => ζ₀ (β i)
  have hη : ∀ b u, η b (T u) = ζ b (ι u) := fun b u => by
    refine DFunLike.congr_fun (β.ext (f₁ := (ContinuousLinearMap.apply ℝ ℝ (T u)).toLinearMap ∘ₗ η)
      (f₂ := (ContinuousLinearMap.apply ℝ ℝ (ι u)).toLinearMap ∘ₗ ζ) fun i => ?_) b
    simpa [ζ] using hζ₀ (β i) u
  obtain ⟨v, hv⟩ := ContinuousLinearMap.isFredholm_iff_exists_isQuasiInverse.1 hT₁
  obtain ⟨Z, hZ⟩ := T.range.exists_isCompl
  set R : X₁ →ₗ[ℝ] X₁ := (v : Y₁ →ₗ[ℝ] X₁) ∘ₗ (T₁ : X₁ →ₗ[ℝ] Y₁) - LinearMap.id
  have hR : FiniteDimensional ℝ R.range :=
    Module.Finite.iff_fg.2 (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.1 hv.1)
  have hZf : FiniteDimensional ℝ Z := by
    have := hT.finite_coker
    exact Module.Finite.equiv (Submodule.quotientEquivOfIsCompl _ _ hZ)
  let Ψ : B →ₗ[ℝ] Dual ℝ R.range × Dual ℝ Z :=
    { toFun b := ((ζ b : X₁ →ₗ[ℝ] ℝ) ∘ₗ R.range.subtype,
        ((η b : Y →ₗ[ℝ] ℝ) - (ζ b ∘L v ∘L κ : Y →ₗ[ℝ] ℝ)) ∘ₗ Z.subtype)
      map_add' b b' := by ext <;> simp; ring
      map_smul' r b := by ext <;> simp; ring }
  obtain ⟨b, hb, hb0⟩ : ∃ b, Ψ b = 0 ∧ b ≠ 0 := by
    by_contra! hc
    exact hB (Module.Finite.of_injective Ψ ((injective_iff_map_eq_zero Ψ).2 hc))
  have h1 : ∀ u, ζ b (R u) = 0 := fun u =>
    LinearMap.congr_fun (congrArg Prod.fst hb) ⟨R u, LinearMap.mem_range_self R u⟩
  have h2 : ∀ z ∈ Z, η b z = ζ b (v (κ z)) := fun z hz =>
    sub_eq_zero.1 (LinearMap.congr_fun (congrArg Prod.snd hb) ⟨z, hz⟩)
  have h3 : ∀ f, η b f = ζ b (v (κ f)) := fun f => by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hZ.sup_eq_top ▸ Submodule.mem_top (x := f))
    obtain ⟨u, rfl⟩ := hy
    have e := h1 (ι u)
    rw [show R (ι u) = v (T₁ (ι u)) - ι u from rfl, map_sub, sub_eq_zero, h] at e
    rw [map_add, map_add, map_add, map_add, h2 z hz]
    exact congrArg (· + _) ((hη b u).trans e.symm)
  exact ⟨b, hb0, ‖ζ b ∘L v‖, fun f => h3 f ▸ (ζ b ∘L v).le_opNorm (κ f)⟩

end KapustinWitten
