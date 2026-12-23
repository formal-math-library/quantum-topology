/-
Pointed fusion categories and their Drinfeld centres admit a unitary structure.
-/
import Canon.Lemmas.DrinfeldCenter.Transport
import Canon.Lemmas.TensorCat.UnitaryCentre
import Canon.Lemmas.TensorCat.VecG.CStarPositive
import Canon.Lemmas.TensorCat.VecG.Cohomologous
import Canon.Lemmas.TensorCat.VecG.NonUnitary
import Canon.TensorCat.Unitarizable

/-!
# Unitary structures of pointed fusion categories and of their centres

Lan, Kong and Wen give two examples of unitary categories (their Example 3.20).  Because the
cohomology of a finite group with coefficients in the circle is that with coefficients in the
non-zero complex numbers, every pointed fusion category `Vec_G^ω` is unitary; and its Drinfeld
centre is a unitary modular category.  Both are proved here for the properties
`TensorCat.IsUnitarizable` and `TensorCat.IsUnitarizableModular`, the second for the centre of every
unitarizable fusion category.

* `exists_isUnitaryCocycle`: every 3-cocycle of a finite group differs by a coboundary from one
  with values of absolute value one.
* `isUnitarizable_vecG`: every `Vec_G^ω` is unitarizable.
* `isUnitarizableModular_drinfeldCenter`: the Drinfeld centre of a unitarizable category is a
  unitary modular category up to equivalence.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG groupCohomology

namespace Checks.PointedUnitary

section Cocycle

variable {G : Type v} [Group G]

/-- Averaging over the first argument: the absolute values of a 3-cocycle of a finite group are
the coboundary of a positive function. -/
theorem exists_pos_coboundary [Finite G] (ω : mulCocycles₃ G ℂˣ) :
    ∃ r : G → G → ℝ, (∀ a b, 0 < r a b) ∧ ∀ a b c,
      r b c * r a (b * c) = r a b * r (a * b) c * ‖(ω.1 a b c : ℂ)‖ := by
  have := Fintype.ofFinite G
  have hp : ∀ a b, 0 < ∏ g, ‖(ω.1 g a b : ℂ)‖ := fun a b =>
    Finset.prod_pos fun g _ => norm_pos_iff.2 (ω.1 g a b).ne_zero
  have hN : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun a b => (∏ g, ‖(ω.1 g a b : ℂ)‖) ^ (Fintype.card G : ℝ)⁻¹,
    fun a b => Real.rpow_pos_of_pos (hp a b) _, fun a b c => ?_⟩
  have h1 : ∏ g, ‖(ω.1 (g * a) b c : ℂ)‖ = ∏ g, ‖(ω.1 g b c : ℂ)‖ :=
    Fintype.prod_equiv (Equiv.mulRight a) _ _ fun _ => rfl
  have h : (∏ g, ‖(ω.1 g b c : ℂ)‖) * ∏ g, ‖(ω.1 g a (b * c) : ℂ)‖ =
      (∏ g, ‖(ω.1 g a b : ℂ)‖) * (∏ g, ‖(ω.1 g (a * b) c : ℂ)‖) *
        ‖(ω.1 a b c : ℂ)‖ ^ Fintype.card G := by
    rw [← h1, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.card_univ,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun g _ => ?_
    have := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) (mem_mulCocycles₃.1 ω.2 g a b c)
    simpa only [Units.val_mul, norm_mul] using this
  show _ ^ _ * _ ^ _ = _ ^ _ * _ ^ _ * _
  rw [← Real.mul_rpow (hp _ _).le (hp _ _).le, ← Real.mul_rpow (hp _ _).le (hp _ _).le, h,
    Real.mul_rpow (mul_nonneg (hp _ _).le (hp _ _).le) (by positivity),
    Real.pow_rpow_inv_natCast (norm_nonneg _) Fintype.card_ne_zero]

/-- Every 3-cocycle of a finite group with values in the non-zero complex numbers differs by the
coboundary of a 2-cochain from one with values of absolute value one. -/
theorem exists_isUnitaryCocycle [Finite G] (ω : mulCocycles₃ G ℂˣ) :
    ∃ (ω' : mulCocycles₃ G ℂˣ) (ψ : G → G → ℂˣ), IsUnitaryCocycle ω' ∧ ∀ a b c,
      ω'.1 a b c * ψ b c * ψ a (b * c) = ω.1 a b c * ψ a b * ψ (a * b) c := by
  obtain ⟨r, hr, h⟩ := exists_pos_coboundary ω
  let ψ : G → G → ℂˣ := fun a b => Units.mk0 (r a b : ℂ) (by exact_mod_cast (hr a b).ne')
  have hψ : ∀ a b, ‖(ψ a b : ℂ)‖ = r a b := fun a b => by
    rw [Units.val_mk0, Complex.norm_real, Real.norm_of_nonneg (hr a b).le]
  have hω : ∀ a b c, (ω * (coboundaryCocycle ψ)⁻¹).1 a b c * ψ b c * ψ a (b * c) =
      ω.1 a b c * ψ a b * ψ (a * b) c := fun a b c => by
    show ω.1 a b c * (ψ b c * ψ a (b * c) * (ψ (a * b) c)⁻¹ * (ψ a b)⁻¹)⁻¹ * ψ b c *
      ψ a (b * c) = _
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  refine ⟨ω * (coboundaryCocycle ψ)⁻¹, ψ, ⟨fun a b c => ?_⟩, hω⟩
  have h' := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) (hω a b c)
  simp only [Units.val_mul, norm_mul, hψ] at h'
  have hp := mul_pos (hr b c) (hr a (b * c))
  rw [mul_assoc, mul_assoc ‖(ω.1 a b c : ℂ)‖, mul_comm ‖(ω.1 a b c : ℂ)‖, ← h a b c] at h'
  exact (mul_eq_right₀ hp.ne').1 h'

end Cocycle

/-- Every pointed fusion category is unitary: for every 3-cocycle of a finite group the graded
vector spaces with this associator are a unitarizable fusion category. -/
theorem isUnitarizable_vecG {G : Type v} [Group G] [Finite G] (ω : mulCocycles₃ G ℂˣ) :
    IsUnitarizable (VecG ℂ ω) := by
  obtain ⟨ω', ψ, hω', h⟩ := exists_isUnitaryCocycle ω
  exact ⟨VecG ℂ ω', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, { VecG.isUnitaryFusion with cstarPositive := isCStarPositive ω' },
    (isTensorEquivalent_of_cohomologous ψ h).symm⟩

/-- The Drinfeld centre of a unitarizable fusion category is a unitary modular category up to
equivalence. -/
theorem isUnitarizableModular_drinfeldCenter {X : Type u} [Category.{v} X] [Preadditive X]
    [Linear ℂ X] [MonoidalCategory X] [MonoidalPreadditive X] [MonoidalLinear ℂ X]
    (hX : IsUnitarizable X) : IsUnitarizableModular (DrinfeldCenter X) := by
  obtain ⟨U, _, _, _, _, _, _, hU, he⟩ := hX
  have : MonoidalPreadditive U := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ U := IsMultitensor.monoidalLinear
  obtain ⟨hF, hM, hS, hE⟩ := DrinfeldCenter.exists_isUnitaryModular_unitaryHalfBraiding U
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hF, _, hM,
    hS, hE.trans (DrinfeldCenter.isBraidedEquivalent_of_isTensorEquivalent
      (DrinfeldCenter.isInherited ℂ U) (DrinfeldCenter.isInherited ℂ X) he)⟩

/-- The Drinfeld centre of a pointed fusion category is a unitary modular category up to
equivalence. -/
theorem isUnitarizableModular_drinfeldCenter_vecG {G : Type v} [Group G] [Finite G]
    (ω : mulCocycles₃ G ℂˣ) : IsUnitarizableModular (DrinfeldCenter (VecG ℂ ω)) :=
  isUnitarizableModular_drinfeldCenter (isUnitarizable_vecG ω)

end Checks.PointedUnitary
