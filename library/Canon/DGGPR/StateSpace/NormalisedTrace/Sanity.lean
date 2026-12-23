import Canon.DGGPR.StateSpace.NormalisedTrace
import Canon.Lemmas.CategoryTheory.BraidedLoop
import Canon.Lemmas.TensorCat.BraidedHopfIntegral
import Canon.Lemmas.TensorCat.VecG.CoendCointegral
import Canon.ModifiedTrace.Sanity
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Tests for the normalised trace

* The integral has only one cointegral, one projective cover of the unit suffices, and the trace
  scales with the integral. If the unit is not projective, it is one on a nilpotent endomorphism.
* For graded vector spaces the integral is `c ∑ e_g` with `c ≠ 0`, and the trace that it
  normalises is `c` times the trace of matrices.  For the toric code no other multiple of the trace
  is normalised by `∑ e_g`, and `e_1` normalises none, since it is no integral.
* The sum of the diagonal entries in degree one has the right value on the covers of the unit and
  is no modified trace.
-/

namespace DGGPR.NormalisedTraceTest

open CategoryTheory MonoidalCategory TensorCat
open scoped MonObj ComonObj HopfObj

universe w v u

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C} [HopfObj F]
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : IsHopfCoend F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}

omit [Preadditive C] [RigidCategory C] in
/-- Cointegrals with the value one on the integral are exchanged by the antipode. -/
theorem antipode_comp_cointegral (hΛ : IsTwoSidedIntegral μ[F] ε[F] Λ) {l l' : F ⟶ 𝟙_ C}
    (hl : IsTwoSidedCointegral Δ[F] η[F] l) (hl' : IsTwoSidedCointegral Δ[F] η[F] l')
    (h : Λ ≫ l = 𝟙 _) (h' : Λ ≫ l' = 𝟙 _) : 𝒮[F] ≫ l' = l := by
  have hS : (ρ_ F).inv ≫ F ◁ (Λ ≫ Δ[F]) ≫ (α_ F F F).inv ≫ (β_ F F).hom ▷ F ≫ (α_ F F F).hom ≫
      F ◁ μ[F] = (ρ_ F).inv ≫ (𝒮[F] ⊗ₘ (Λ ≫ Δ[F])) ≫ (α_ F F F).inv ≫ μ[F] ▷ F :=
    comul_integral_translate (MonObj.mul_assoc F) (MonObj.one_mul F) (by simp)
      (by simp) (by simp) (HopfObj.antipode_left F) (BimonObj.mul_comul F) hΛ.2
  have e₁ : Λ ≫ Δ[F] ≫ F ◁ l ≫ (ρ_ F).hom = η[F] := by rw [hl.2, reassoc_of% h]
  have e₂ : Λ ≫ Δ[F] ≫ l' ▷ F ≫ (λ_ F).hom = η[F] := by rw [hl'.1, reassoc_of% h']
  have hS' : ((ρ_ F).inv ≫ F ◁ (Λ ≫ Δ[F]) ≫ (α_ F F F).inv ≫ (β_ F F).hom ▷ F ≫ (α_ F F F).hom ≫
      F ◁ μ[F]) ≫ F ◁ l ≫ (ρ_ F).hom = 𝒮[F] := by
    rw [hS]
    calc _ = 𝟙 _ ⊗≫ 𝒮[F] ▷ 𝟙_ C ⊗≫ F ◁ (Λ ≫ Δ[F]) ⊗≫ (μ[F] ▷ F ≫ F ◁ l) ⊗≫ 𝟙 _ := by
          rw [MonoidalCategory.tensorHom_def]; monoidal
      _ = 𝒮[F] ⊗≫ F ◁ (Λ ≫ Δ[F] ≫ F ◁ l ≫ (ρ_ F).hom) ⊗≫ μ[F] := by
          rw [← whisker_exchange]; monoidal
      _ = 𝒮[F] ≫ (ρ_ F).inv ≫ F ◁ η[F] ≫ μ[F] := by rw [e₁]; monoidal
      _ = 𝒮[F] := by rw [MonObj.mul_one, Iso.inv_hom_id, Category.comp_id]
  rw [← hS']
  calc _ = 𝟙 _ ⊗≫ F ◁ (Λ ≫ Δ[F]) ⊗≫ (β_ F F).hom ▷ F ⊗≫ (F ◁ (μ[F] ≫ l) ≫ l' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ F ◁ (Λ ≫ Δ[F]) ⊗≫ ((β_ F F).hom ≫ l' ▷ F) ▷ F ⊗≫ μ[F] ≫ l := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ F ◁ (Λ ≫ Δ[F] ≫ l' ▷ F ≫ (λ_ F).hom) ⊗≫ μ[F] ≫ l := by
        rw [← BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]; monoidal
    _ = (ρ_ F).inv ≫ (F ◁ η[F] ≫ μ[F]) ≫ l := by rw [e₂]; monoidal
    _ = l := by rw [MonObj.mul_one, Iso.inv_hom_id_assoc]

omit [Preadditive C] [RigidCategory C] in
/-- The cointegral in the definition is the only one with the value one on the integral. -/
theorem cointegral_unique (hΛ : IsTwoSidedIntegral μ[F] ε[F] Λ) {l l' : F ⟶ 𝟙_ C}
    (hl : IsTwoSidedCointegral Δ[F] η[F] l) (hl' : IsTwoSidedCointegral Δ[F] η[F] l')
    (h : Λ ≫ l = 𝟙 _) (h' : Λ ≫ l' = 𝟙 _) : l = l' :=
  (antipode_comp_cointegral hΛ hl hl h h).symm.trans (antipode_comp_cointegral hΛ hl' hl h' h)

/-- One projective cover of the unit suffices, as in the source, where it is fixed. -/
theorem isNormalisedTrace_iff_of_cover {P₀ : C} [FiniteDimensional k (P₀ ⟶ P₀)] {p₀ : P₀ ⟶ 𝟙_ C}
    (hp₀ : IsUniversalProjectiveCover p₀) :
    IsNormalisedTrace θ hF Λ t ↔ IsTwoSidedIntegral μ[F] ε[F] Λ ∧
      ModifiedTrace.IsRightTrace θ (isProjective C) t ∧ ∃ l : F ⟶ 𝟙_ C,
        IsTwoSidedCointegral Δ[F] η[F] l ∧ Λ ≫ l = 𝟙 _ ∧ ∃ e : 𝟙_ C ⟶ P₀,
          i P₀ ≫ l = (p₀ ≫ e) ▷ (ᘁP₀ : C) ≫ ε_ (ᘁP₀ : C) P₀ ∧
            t ⟨P₀, hp₀.projective⟩ (p₀ ≫ e) = 1 := by
  constructor
  · rintro ⟨h₁, h₂, l, hl, hl1, h⟩
    exact ⟨h₁, h₂, l, hl, hl1, h _ _ hp₀⟩
  · rintro ⟨h₁, h₂, l, hl, hl1, e, he, ht⟩
    refine ⟨h₁, h₂, l, hl, hl1, fun P p hp => ?_⟩
    obtain ⟨f, hf⟩ := hp₀.nonempty_iso k hp
    refine ⟨e ≫ f.hom, ?_, ?_⟩
    · have hd : f.hom ▷ (ᘁP : C) ≫ i P = P₀ ◁ (ᘁf.hom) ≫ i P₀ := hF.isCoendComul.1.1 f.hom
      rw [← cancel_epi (f.hom ▷ (ᘁP : C)), reassoc_of% hd, he, whisker_exchange_assoc,
        leftAdjointMate_comp_evaluation, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
        reassoc_of% hf, Category.assoc]
    · rw [← ht, ← Category.assoc, h₂.2.2.1 ⟨P, hp.projective⟩ ⟨P₀, hp₀.projective⟩ (p ≫ e) f.hom,
        reassoc_of% hf]

/-- If the unit is not its own projective cover, the normalised trace has the value one on an
endomorphism of the cover with square zero, so it is no usual trace. -/
theorem exists_comp_self_eq_zero [Limits.HasKernels C] [Simple (𝟙_ C)]
    (h : IsNormalisedTrace θ hF Λ t) {P : C} {p : P ⟶ 𝟙_ C} (hp : IsUniversalProjectiveCover p)
    (hp' : ¬IsIso p) : ∃ f : P ⟶ P, f ≫ f = 0 ∧ t ⟨P, hp.projective⟩ f = 1 := by
  obtain ⟨-, -, l, -, -, h⟩ := h
  obtain ⟨e, -, ht⟩ := h P p hp
  refine ⟨p ≫ e, ?_, ht⟩
  suffices e ≫ p = 0 by rw [Category.assoc, reassoc_of% this, Limits.zero_comp, Limits.comp_zero]
  by_contra h0
  have := isIso_of_hom_simple h0
  have := hp.projective
  have hr : Retract (𝟙_ C) P := ⟨inv (e ≫ p) ≫ e, p, by simp⟩
  obtain ⟨f, _, hf⟩ := hp.exists_epi_fac (𝟙 (𝟙_ C)) hr.projective inferInstance
  have : IsSplitMono f := .mk' ⟨p, hf⟩
  have := isIso_of_epi_of_isSplitMono f
  exact hp' (IsIso.inv_eq_of_hom_inv_id hf ▸ inferInstance)

/-- The trace depends on the scale of the integral: the multiple of the integral normalises the same
multiple of the trace. -/
theorem isNormalisedTrace_smul [MonoidalPreadditive C] [MonoidalLinear k C]
    (h : IsNormalisedTrace θ hF Λ t) {c : k} (hc : c ≠ 0) :
    IsNormalisedTrace θ hF (c • Λ) (c • t) := by
  obtain ⟨h₁, h₂, l, hl, hl1, h⟩ := h
  refine ⟨?_, ModifiedTrace.isRightTrace_smul h₂ c, c⁻¹ • l, ?_, ?_, fun P p hp => ?_⟩
  · constructor
    · simpa [MonoidalLinear.smul_whiskerRight] using congrArg (c • ·) h₁.1
    · simpa [MonoidalLinear.whiskerLeft_smul] using congrArg (c • ·) h₁.2
  · constructor
    · simpa [MonoidalLinear.smul_whiskerRight] using congrArg (c⁻¹ • ·) hl.1
    · simpa [MonoidalLinear.whiskerLeft_smul] using congrArg (c⁻¹ • ·) hl.2
  · rw [Linear.smul_comp, Linear.comp_smul, hl1, smul_inv_smul₀ hc]
  · obtain ⟨e, he, ht⟩ := h P p hp
    refine ⟨c⁻¹ • e, ?_, ?_⟩
    · rw [Linear.comp_smul, he, Linear.comp_smul, MonoidalLinear.smul_whiskerRight,
        Linear.smul_comp]
    · rw [Linear.comp_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply, ht, smul_eq_mul,
        smul_eq_mul, mul_one, inv_mul_cancel₀ hc]

end General

/-! ### Graded vector spaces -/

section GroupAlgebra

open VecG groupCohomology
open mulAbelianCocycles₃ (toCocycle)

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  {ζ : mulAbelianCocycles₃ G kˣ}

/-- Example. For the group algebra, the coend of graded vector spaces, the integrals that normalise
a trace are `c ∑ e_g` with `c ≠ 0`, and the trace is `c` times the trace of matrices. -/
theorem isNormalisedTrace_iff_mat (h1 : ∀ a b c, ζ.1.1 a b c = 1)
    (Λ : 𝟙_ _ ⟶ coendObj k (toCocycle ζ))
    (t : ∀ P : (isProjective (VecG k (toCocycle ζ))).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) :
    letI := coendHopfObj ζ h1 1
    IsNormalisedTrace (twist ζ) (isHopfCoend_coendHopfObj h1) Λ t ↔
      ∃ c : k, c ≠ 0 ∧ (∀ g : G, mat Λ PUnit.unit g = c) ∧
        ∀ P (f : P.obj ⟶ P.obj), t P f = c * (mat f).trace := by
  let _ := coendHopfObj ζ h1 1
  have hp := projective_of_isSemisimple_of_isLocallyFinite k (𝟙_ (VecG k (toCocycle ζ)))
  constructor
  · rintro ⟨hΛ, ht, l, hl, hl1, h⟩
    obtain ⟨x, rfl⟩ : ∃ x, l = coeffForm ζ x := ⟨mat l (1 : G) PUnit.unit, by
      apply hom_ext
      intro g u
      refine Eq.trans ?_ (mat_coeffForm _ g).symm
      by_cases hg : g = 1
      · rw [if_pos hg, hg]
        rfl
      · rw [if_neg hg]
        exact (isTwoSidedCointegral_iff_mat h1 l).1 hl g hg⟩
    have hc : mat Λ PUnit.unit (1 : G) * x = 1 := by
      have e := congrArg (fun φ => mat φ PUnit.unit PUnit.unit)
        ((comp_coeffForm Λ x).symm.trans hl1)
      rw [mat_smul, Matrix.smul_apply, mat_id_apply, if_pos rfl] at e
      exact (mul_one _).symm.trans e
    refine ⟨mat Λ PUnit.unit (1 : G), left_ne_zero_of_mul_eq_one hc,
      (isTwoSidedIntegral_iff_mat h1 Λ).1 hΛ, fun P f => ?_⟩
    have hcov : IsUniversalProjectiveCover (𝟙 (𝟙_ (VecG k (toCocycle ζ)))) :=
      ⟨hp, inferInstance, fun g _ hg => ⟨g, hg, Category.comp_id g⟩⟩
    obtain ⟨e, he, ht1⟩ := h _ _ hcov
    obtain ⟨e', he', htr⟩ := exists_section_of_cover h1 (coeffForm ζ x) hcov
    have key : ∀ P (f : P.obj ⟶ P.obj), t P f = (mat f).trace * t ⟨𝟙_ _, hp⟩ (𝟙 _) := fun P f => by
      rw [ModifiedTrace.isRightTrace_eq_ribbonTrace ht hp, ribbonTrace_twist, map_smul, smul_eq_mul]
    rw [RibbonCategory.whiskerRight_evaluation_injective (he.symm.trans he'), key, htr,
      mat_coeffForm, if_pos rfl] at ht1
    have hT := congrArg (mat Λ PUnit.unit (1 : G) * ·) ht1
    rw [← mul_assoc, hc, one_mul, mul_one] at hT
    rw [key, hT, mul_comm]
  · rintro ⟨c, hc, hΛ, ht⟩
    refine ⟨(isTwoSidedIntegral_iff_mat h1 Λ).2 fun g => (hΛ g).trans (hΛ 1).symm,
      isRightTrace_of_eq_trace c ht, coeffForm ζ c⁻¹, isTwoSidedCointegral_coeffForm h1 _, ?_,
      fun P p hp => ?_⟩
    · rw [comp_coeffForm, hΛ, mul_inv_cancel₀ hc, one_smul]
    · obtain ⟨e, he, htr⟩ := exists_section_of_cover h1 (coeffForm ζ c⁻¹) hp
      exact ⟨e, he, by rw [ht, htr, mat_coeffForm, if_pos rfl, mul_inv_cancel₀ hc]⟩

/-- Value (toric code). For the integral `∑ e_g` only the trace itself is normalised, and no other
multiple of it. -/
theorem isNormalisedTrace_toric_iff (Λ : 𝟙_ _ ⟶ coendObj ℚ (toCocycle (toricCocycle ℚ)))
    (hΛ : ∀ g : Multiplicative (ZMod 2 × ZMod 2), mat Λ PUnit.unit g = 1) (c : ℚ)
    (t : ∀ P : (isProjective (VecG ℚ (toCocycle (toricCocycle ℚ)))).FullSubcategory,
      (P.obj ⟶ P.obj) →ₗ[ℚ] ℚ) (ht : ∀ P (f : P.obj ⟶ P.obj), t P f = c * (mat f).trace) :
    letI := coendHopfObj (toricCocycle ℚ) (fun _ _ _ => rfl) 1
    IsNormalisedTrace (twist (toricCocycle ℚ))
      (isHopfCoend_coendHopfObj (ζ := toricCocycle ℚ) fun _ _ _ => rfl) Λ t ↔ c = 1 := by
  refine (isNormalisedTrace_iff_mat _ Λ t).trans ⟨?_, ?_⟩
  · rintro ⟨c', -, h, h'⟩
    have hp := projective_of_isSemisimple_of_isLocallyFinite ℚ
      (𝟙_ (VecG ℚ (toCocycle (toricCocycle ℚ))))
    have hc' : c' = 1 := (h 1).symm.trans (hΛ 1)
    have e := (ht ⟨𝟙_ _, hp⟩ (𝟙 _)).symm.trans (h' ⟨𝟙_ _, hp⟩ (𝟙 _))
    have h1 : (mat (𝟙 (𝟙_ (VecG ℚ (toCocycle (toricCocycle ℚ)))))).trace = 1 := by
      rw [mat_id, Matrix.trace_one]
      exact Nat.cast_one
    rwa [hc', h1, mul_one, mul_one] at e
  · rintro rfl
    exact ⟨1, one_ne_zero, hΛ, ht⟩

/-- Non-example (toric code). The unit `e_1` of the group algebra is no integral, and it normalises
no trace. -/
theorem not_isNormalisedTrace_toric_unit
    (t : ∀ P : (isProjective (VecG ℚ (toCocycle (toricCocycle ℚ)))).FullSubcategory,
      (P.obj ⟶ P.obj) →ₗ[ℚ] ℚ) :
    letI := coendHopfObj (toricCocycle ℚ) (fun _ _ _ => rfl) 1
    ¬ IsNormalisedTrace (twist (toricCocycle ℚ))
      (isHopfCoend_coendHopfObj (ζ := toricCocycle ℚ) fun _ _ _ => rfl)
      (shiftOne (toricCocycle ℚ) 1) t := fun h => by
  obtain ⟨c, hc, h, -⟩ := (isNormalisedTrace_iff_mat _ _ t).1 h
  have e := h (Multiplicative.ofAdd (1, 0))
  rw [shiftOne, mat_smap, if_neg (by decide)] at e
  exact hc e.symm

/-- Non-example (toric code). The sum of the diagonal entries in degree one has the value one on the
covers of the unit, and it is no modified trace. -/
theorem not_isNormalisedTrace_toric_degree (Λ : 𝟙_ _ ⟶ coendObj ℚ (toCocycle (toricCocycle ℚ)))
    (t : ∀ P : (isProjective (VecG ℚ (toCocycle (toricCocycle ℚ)))).FullSubcategory,
      (P.obj ⟶ P.obj) →ₗ[ℚ] ℚ)
    (ht : ∀ P (f : P.obj ⟶ P.obj), t P f = ∑ a, if P.obj.deg a = 1 then mat f a a else 0) :
    letI := coendHopfObj (toricCocycle ℚ) (fun _ _ _ => rfl) 1
    ¬ IsNormalisedTrace (twist (toricCocycle ℚ))
      (isHopfCoend_coendHopfObj (ζ := toricCocycle ℚ) fun _ _ _ => rfl) Λ t := fun h => by
  obtain ⟨c, hc, -, h'⟩ := (isNormalisedTrace_iff_mat _ _ t).1 h
  have hp := projective_of_isSemisimple_of_isLocallyFinite ℚ
    (single ℚ (toCocycle (toricCocycle ℚ)) (Multiplicative.ofAdd (1, 0)) :
      VecG ℚ (toCocycle (toricCocycle ℚ)))
  have e := (ht ⟨_, hp⟩ (𝟙 _)).symm.trans (h' ⟨_, hp⟩ (𝟙 _))
  rw [mat_id, Matrix.trace_one, Finset.sum_eq_zero fun _ _ => if_neg ?_] at e
  · exact hc (mul_one c ▸ (congrArg (c * ·) Nat.cast_one).symm.trans e.symm)
  · exact show ¬ Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) = 1 by decide

end GroupAlgebra

end DGGPR.NormalisedTraceTest
