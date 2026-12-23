import Canon.Lemmas.TensorCat.GlobalDimPositive
import Canon.TensorCat.Condensation.Proofs.LocalDim
import Canon.TensorCat.GaussSum

/-!
# The central charge of the category of local modules

Let `C` be a modular tensor category over an algebraically closed field of characteristic zero
and `A` a condensable algebra on which the twist `θ` is trivial.

* `FurtherTheorems.Condensation.exists_pos_map_ribbonScalarDim`: under every embedding of the field
  into the complex numbers the dimension of `A` is a positive real number.  It is the quotient of
  the global dimension of `C` by that of the category of `A`-modules, and both are totally
  positive.
* `FurtherTheorems.Condensation.centralCharge_twistIso`: the central charge of the category of local
  modules is that of `C`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace FurtherTheorems.Condensation

open TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]

/-- Under an embedding of the field into the complex numbers the global dimension of a fusion
category is a positive real number. -/
theorem exists_pos_map_globalDim (φ : k →+* ℂ) (D : Type u) [Category.{v} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [RightRigidCategory D] [IsFusion k D] :
    ∃ r : ℝ, 0 < r ∧ φ (globalDim k D) = r := by
  refine isTotallyPositive_globalDim k D _ ?_
  have h := Polynomial.hom_eval₂ (minpoly ℚ (globalDim k D)) (algebraMap ℚ k) φ (globalDim k D)
  rw [← Polynomial.aeval_def, minpoly.aeval, map_zero, RingHom.ext_rat (φ.comp (algebraMap ℚ k))
    (algebraMap ℚ ℂ), ← Polynomial.aeval_def] at h
  exact h.symm

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  [RightRigidCategory C] {A : C} [MonObj A] [IsCommMonObj A] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The dimension of a condensable algebra with trivial twist is totally positive**: under
every embedding of the field into the complex numbers it is a positive real number. -/
theorem exists_pos_map_ribbonScalarDim (φ : k →+* ℂ) (hA : IsCondensable k A) (hθ : IsRibbon θ)
    (hθA : θ.hom.app A = 𝟙 A) : ∃ r : ℝ, 0 < r ∧ φ (ribbonScalarDim k θ A) = r := by
  have hP : IsFusion k (ProjMod A) := ProjMod.isFusion k hA
  obtain ⟨r, hr, hr'⟩ := exists_pos_map_globalDim k φ C
  obtain ⟨s, hs, hs'⟩ := exists_pos_map_globalDim k φ (ProjMod A)
  have h := congrArg φ (ProjMod.globalDim_mul_ribbonScalarDim (k := k) hθ hA hθA)
  rw [map_mul, hr', hs'] at h
  refine ⟨r / s, div_pos hr hs, ?_⟩
  rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.2 hs.ne'), mul_comm, h]

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [RightRigidCategory (LocalMod A)]

/-- **The central charge of the category of local modules** over a condensable algebra with
trivial twist is that of the modular category, for every embedding of the field into the complex
numbers. -/
theorem centralCharge_twistIso (φ : k →+* ℂ) (hC : IsModularTensorCategory k θ)
    (hA : IsCondensable k A) (hθA : θ.hom.app A = 𝟙 A) :
    centralCharge φ (LocalMod.twistIso (A := A) hC.1.2.1 hθA) = centralCharge φ θ := by
  have hM : HasTrivialMugerCenter C := hC.hasTrivialMugerCenter k
  have hL := LocalMod.isModularTensorCategory_twistIso k hM hA hC.1.2 hθA
  obtain ⟨r, hr, hr'⟩ := exists_pos_map_ribbonScalarDim k φ hA hC.1.2 hθA
  obtain ⟨s, hs, hs'⟩ := exists_pos_map_globalDim k φ C
  rw [hC.1.2.globalDim_eq_premodularDim k] at hs'
  rw [centralCharge, centralCharge, if_pos hL.1, if_pos hC.1,
    LocalMod.gaussSum_twistIso k hM hA hC.1.2 (hC.isModular k) hθA,
    LocalMod.premodularDim_twistIso k hM hA hC.1.2 hθA, map_div₀, map_div₀, map_pow, hr', hs',
    ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_re,
    Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq hr.le, Complex.ofReal_div]
  have h1 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have h2 : ((√s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hs).ne'
  field_simp

end FurtherTheorems.Condensation
