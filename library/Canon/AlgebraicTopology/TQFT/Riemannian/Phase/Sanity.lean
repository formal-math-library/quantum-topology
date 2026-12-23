import Canon.AlgebraicTopology.TQFT.Riemannian.Phase
import Mathlib.Topology.Order.IntermediateValue

open scoped TensorProduct

noncomputable section

namespace PhaseSanity

/-- Degenerate case: if every system is a phase transition (`S = X`), there are no phases. -/
theorem isEmpty_quantumPhase_univ (X : Type) [TopologicalSpace X] :
    IsEmpty (QuantumPhase X Set.univ) := by
  refine ⟨fun q => ?_⟩
  obtain ⟨x, -⟩ := ZerothHomotopy.mk_surjective (X := ↥(Set.univ : Set X)ᶜ) q
  exact x.2 (Set.mem_univ _)

/-- The line with no phase transitions has exactly one phase. -/
theorem quantumPhase_real_empty :
    Nonempty (QuantumPhase ℝ (∅ : Set ℝ)) ∧ Subsingleton (QuantumPhase ℝ (∅ : Set ℝ)) := by
  have : PathConnectedSpace ↥((∅ : Set ℝ)ᶜ) := by
    rw [← isPathConnected_iff_pathConnectedSpace, Set.compl_empty]
    exact isPathConnected_univ
  exact pathConnectedSpace_iff_zerothHomotopy.mp this

/-- A phase transition at `0` separates the line: `ℝ ∖ {0}` has more than one phase
(the systems `-1` and `1` lie in different phases). -/
theorem not_subsingleton_quantumPhase_real_punctured :
    ¬ Subsingleton (QuantumPhase ℝ ({0} : Set ℝ)) := by
  intro h
  have h1 : (1 : ℝ) ∈ ({0} : Set ℝ)ᶜ := by simp
  have h2 : (-1 : ℝ) ∈ ({0} : Set ℝ)ᶜ := by simp
  have he := h.elim (ZerothHomotopy.mk (X := ↥({0} : Set ℝ)ᶜ) ⟨-1, h2⟩)
    (ZerothHomotopy.mk (X := ↥({0} : Set ℝ)ᶜ) ⟨1, h1⟩)
  have hj : Joined (⟨-1, h2⟩ : ↥({0} : Set ℝ)ᶜ) ⟨1, h1⟩ := Quotient.exact he
  obtain ⟨γ⟩ := hj
  have hc : IsPreconnected (Set.range fun t => (γ t : ℝ)) :=
    isPreconnected_range (continuous_subtype_val.comp γ.continuous)
  obtain ⟨t, ht⟩ := hc.Icc_subset ⟨0, by simp⟩ ⟨1, by simp⟩
    (show (0 : ℝ) ∈ Set.Icc (-1) 1 by norm_num)
  exact (γ t).2 ht

end PhaseSanity

namespace WickRotationSanity

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The real part `ℂ ⊗[ℝ] V → V`, `a ⊗ v ↦ (Re a) v`. -/
def reTensor : ℂ ⊗[ℝ] V →ₗ[ℝ] V :=
  TensorProduct.lid ℝ V ∘ₗ LinearMap.rTensor V Complex.reLm

@[simp] private lemma reTensor_tmul (a : ℂ) (v : V) : reTensor (a ⊗ₜ[ℝ] v) = a.re • v := by
  simp [reTensor, Complex.reLm_coe]

/-- The point `p + Re z` of `M` attached to `(p, z)`, well defined on `M_ℂ`. -/
def realPoint {M : Type*} [AddTorsor V M] : ComplexifiedSpacetime V M → M :=
  Quot.lift (fun a => reTensor a.2 +ᵥ a.1) fun a b h => by
    rw [h, map_add, reTensor_tmul, Complex.one_re, one_smul, add_vadd, vsub_vadd]

/-- Every Euclidean translation is `1 ⊗ x + i ⊗ u` with `x ∈ U^⊥` and `u ∈ U` (real spacelike
part, imaginary timelike part). -/
theorem mem_euclideanTranslations (W : WickRotationData V) {z : ℂ ⊗[ℝ] V}
    (hz : z ∈ W.euclideanTranslations) : ∃ x ∈ W.form.orthogonal W.timeLine, ∃ y ∈ W.timeLine,
      z = (1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y := by
  obtain ⟨⟨x, y⟩, rfl⟩ := LinearMap.mem_range.mp hz
  exact ⟨x, x.2, y, y.2, by simp⟩

/-- `V_E` is Euclidean: `⟨-, -⟩_E` is positive definite. -/
theorem euclideanForm_pos (W : WickRotationData V) (z : W.euclideanTranslations) (hz : z ≠ 0) :
    0 < W.euclideanForm z z := by
  obtain ⟨x, hx, y, hy, hxy⟩ := mem_euclideanTranslations W z.2
  have h1 : W.form y x = 0 := hx y hy
  have h2 : W.form x y = 0 := by rw [W.isSymm.eq]; exact h1
  have hval : W.euclideanForm z z = W.form y y - W.form x x := by
    simp [WickRotationData.euclideanForm, hxy, h1, h2, Complex.reLm_coe]
    ring
  rw [hval]
  have hyy : 0 ≤ W.form y y := by
    by_cases hy0 : y = 0
    · simp [hy0]
    · exact (W.form_pos y hy hy0).le
  by_cases hx0 : x = 0
  · have hy0 : y ≠ 0 := by
      rintro rfl
      exact hz (Subtype.ext (by simp [hxy, hx0]))
    have := W.form_pos y hy hy0
    simp [hx0]
    linarith
  · linarith [W.form_neg x hx hx0]

/-- Non-instance: a nonzero real timelike translation `1 ⊗ u`, `u ∈ U`, is not Euclidean. -/
theorem one_tmul_not_mem_euclideanTranslations (W : WickRotationData V) {u : V}
    (hu : u ∈ W.timeLine) (hu0 : u ≠ 0) : (1 : ℂ) ⊗ₜ[ℝ] u ∉ W.euclideanTranslations := by
  intro h
  obtain ⟨x, hx, y, hy, hxy⟩ := mem_euclideanTranslations W h
  have hre := congrArg reTensor hxy
  simp only [map_add, reTensor_tmul, Complex.one_re, one_smul, Complex.I_re, zero_smul,
    add_zero] at hre
  subst hre
  have := hx u hu
  linarith [W.form_pos u hu hu0]

variable {M : Type*} [AddTorsor V M]

/-- In `M_ℂ`, a real translation `v` moves into the `V_ℂ` coordinate as `+ 1 ⊗ v`:
`(v + p, z) = (p, z + 1 ⊗ v)`. -/
theorem complexifiedSpacetime_mk_vadd (v : V) (p : M) (z : ℂ ⊗[ℝ] V) :
    (Quot.mk _ (v +ᵥ p, z) : ComplexifiedSpacetime V M) = Quot.mk _ (p, z + (1 : ℂ) ⊗ₜ[ℝ] v) :=
  Quot.sound (by simp)

/-- Torsor characterisation of `M_ℂ`: translating the real point `p` by `z ∈ V_ℂ` gives the
class `[p, z]` (the point `p + z`). -/
theorem vadd_ofReal (z : ℂ ⊗[ℝ] V) (p : M) :
    z +ᵥ (ComplexifiedSpacetime.ofReal p : ComplexifiedSpacetime V M) = Quot.mk _ (p, z) :=
  congrArg (fun w => (Quot.mk _ (p, w) : ComplexifiedSpacetime V M)) (add_zero z)

/-- The inclusion of `M` is equivariant for the real translations: `v + p ↦ (1 ⊗ v) + p`. -/
theorem ofReal_vadd (v : V) (p : M) :
    (ComplexifiedSpacetime.ofReal (v +ᵥ p) : ComplexifiedSpacetime V M) =
      (1 : ℂ) ⊗ₜ[ℝ] v +ᵥ ComplexifiedSpacetime.ofReal p := by
  rw [vadd_ofReal]
  exact (complexifiedSpacetime_mk_vadd v p 0).trans (by rw [zero_add])

/-- Real spacetime embeds in complexified spacetime: `ofReal : p ↦ [p, 0]` is injective. -/
theorem complexifiedSpacetime_mk_injective :
    Function.Injective (ComplexifiedSpacetime.ofReal : M → ComplexifiedSpacetime V M) := by
  intro p p' h
  have h' : reTensor (0 : ℂ ⊗[ℝ] V) +ᵥ p = reTensor (0 : ℂ ⊗[ℝ] V) +ᵥ p' :=
    congrArg realPoint h
  simpa using h'

/-- The Euclidean space about `p₀` meets real spacetime exactly in the time-zero slice:
`ofReal (p₀ + v) ∈ E ↔ v ∈ U^⊥`. -/
theorem mk_mem_euclideanSpace_iff (W : WickRotationData V) (p₀ : M) (v : V) :
    (ComplexifiedSpacetime.ofReal (v +ᵥ p₀) : ComplexifiedSpacetime V M) ∈
        W.euclideanSpace p₀ ↔ v ∈ W.form.orthogonal W.timeLine := by
  rw [WickRotationData.euclideanSpace, AffineSubspace.mem_mk', ofReal_vadd, vadd_vsub]
  constructor
  · intro hz
    obtain ⟨x, hx, y, hy, hxy⟩ := mem_euclideanTranslations W hz
    have hv := congrArg reTensor hxy
    simp only [map_add, reTensor_tmul, Complex.one_re, one_smul, Complex.I_re, zero_smul,
      add_zero] at hv
    exact hv ▸ hx
  · intro hv
    exact LinearMap.mem_range.mpr ⟨(⟨v, hv⟩, 0), by simp⟩

/-- The two-dimensional Minkowski form `⟨x, y⟩ = x₀ y₀ - x₁ y₁` on `ℝ² = Fin 2 → ℝ`. -/
def minkowskiTwoForm : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => x 0 * y 0 - x 1 * y 1)
    (fun x x' y => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

@[simp] theorem minkowskiTwoForm_apply (x y : Fin 2 → ℝ) :
    minkowskiTwoForm x y = x 0 * y 0 - x 1 * y 1 := rfl

/-- The four-dimensional Minkowski form `⟨x, y⟩ = x₀ y₀ - x₁ y₁ - x₂ y₂ - x₃ y₃` on `ℝ⁴`. -/
def minkowskiFourForm : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3)
    (fun x x' y => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

@[simp] theorem minkowskiFourForm_apply (x y : Fin 4 → ℝ) :
    minkowskiFourForm x y = x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3 := rfl

/-- The time direction `e₀ = Pi.single 0 1` is a nonzero vector. -/
theorem single_zero_one_ne_zero {n : ℕ} : (Pi.single 0 1 : Fin (n + 1) → ℝ) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp at this

/-- Two-dimensional Minkowski spacetime `ℝ^{1,1}` as Wick rotation data: the form `diag(1, -1)`
on `ℝ²` with the timelike line `U = ℝ·e₀`; `U^⊥ = ℝ·e₁` carries `-x₁²`, negative definite.
See more: freed-hopkins-reflection-positivity-invertible-phases, §A.3, p. 113, prose (the
`n = 2` case of `V = ℝ^{1,n-1} = U ⊕ U^⊥`, `U` a 1-dimensional timelike subspace). -/
def minkowskiTwo : WickRotationData (Fin 2 → ℝ) where
  form := minkowskiTwoForm
  isSymm := ⟨fun x y => by simp only [minkowskiTwoForm_apply]; ring⟩
  timeLine := ℝ ∙ (Pi.single 0 1 : Fin 2 → ℝ)
  finrank_timeLine := finrank_span_singleton single_zero_one_ne_zero
  form_pos := by
    intro u hu hu0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hc : c ≠ 0 := by
      rintro rfl
      exact hu0 (zero_smul ℝ _)
    have h : minkowskiTwoForm (c • Pi.single 0 1) (c • Pi.single 0 1) = c * c := by simp
    rw [h]
    exact mul_self_pos.mpr hc
  form_neg := by
    intro x hx hx0
    have h0 : x 0 = 0 := by
      have := LinearMap.BilinForm.mem_orthogonal_iff.mp hx (Pi.single 0 1)
        (Submodule.mem_span_singleton_self _)
      simpa using this
    have h1 : x 1 ≠ 0 := by
      intro h1
      apply hx0
      funext i
      fin_cases i <;> simp [h0, h1]
    have h : minkowskiTwoForm x x = -(x 1 * x 1) := by
      rw [minkowskiTwoForm_apply, h0]
      ring
    rw [h]
    linarith [mul_self_pos.mpr h1]

/-- Four-dimensional Minkowski spacetime `ℝ^{1,3}` as Wick rotation data: the form
`diag(1, -1, -1, -1)` on `ℝ⁴` with the timelike line `U = ℝ·e₀`; `U^⊥ = {x | x₀ = 0}` carries
`-(x₁² + x₂² + x₃²)`, negative definite. This is the source's own setting `n ≥ 3`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §A.3, p. 113, prose (the
`n = 4` case of `V = ℝ^{1,n-1} = U ⊕ U^⊥`, `U` a 1-dimensional timelike subspace). -/
def minkowskiFour : WickRotationData (Fin 4 → ℝ) where
  form := minkowskiFourForm
  isSymm := ⟨fun x y => by simp only [minkowskiFourForm_apply]; ring⟩
  timeLine := ℝ ∙ (Pi.single 0 1 : Fin 4 → ℝ)
  finrank_timeLine := finrank_span_singleton single_zero_one_ne_zero
  form_pos := by
    intro u hu hu0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hc : c ≠ 0 := by
      rintro rfl
      exact hu0 (zero_smul ℝ _)
    have h : minkowskiFourForm (c • Pi.single 0 1) (c • Pi.single 0 1) = c * c := by simp
    rw [h]
    exact mul_self_pos.mpr hc
  form_neg := by
    intro x hx hx0
    have h0 : x 0 = 0 := by
      have := LinearMap.BilinForm.mem_orthogonal_iff.mp hx (Pi.single 0 1)
        (Submodule.mem_span_singleton_self _)
      simpa using this
    have hs : 0 < x 1 * x 1 + x 2 * x 2 + x 3 * x 3 := by
      by_contra hle
      have h1 : x 1 = 0 := mul_self_eq_zero.mp
        (by linarith [mul_self_nonneg (x 1), mul_self_nonneg (x 2), mul_self_nonneg (x 3)])
      have h2 : x 2 = 0 := mul_self_eq_zero.mp
        (by linarith [mul_self_nonneg (x 1), mul_self_nonneg (x 2), mul_self_nonneg (x 3)])
      have h3 : x 3 = 0 := mul_self_eq_zero.mp
        (by linarith [mul_self_nonneg (x 1), mul_self_nonneg (x 2), mul_self_nonneg (x 3)])
      apply hx0
      funext i
      fin_cases i <;> simp [h0, h1, h2, h3]
    have h : minkowskiFourForm x x = -(x 1 * x 1 + x 2 * x 2 + x 3 * x 3) := by
      rw [minkowskiFourForm_apply, h0]
      ring
    rw [h]
    linarith

/-- `e₁` is spacelike, `⟨e₁, e₁⟩ = -1` — the Minkowski form is not positive definite. -/
theorem minkowskiTwo_form_single_one :
    minkowskiTwo.form (Pi.single 1 1) (Pi.single 1 1) = -1 := by
  simp [minkowskiTwo]

/-- `e₀` is timelike, `⟨e₀, e₀⟩ = 1`. -/
theorem minkowskiTwo_form_single_zero :
    minkowskiTwo.form (Pi.single 0 1) (Pi.single 0 1) = 1 := by
  simp [minkowskiTwo]

/-- The spacelike direction `e₁` lies in `U^⊥`, so `U^⊥ ≠ 0` (the model is not the
degenerate one-dimensional case, where `U^⊥` would vanish). -/
theorem single_one_mem_orthogonal_timeLine :
    (Pi.single 1 1 : Fin 2 → ℝ) ∈ minkowskiTwo.form.orthogonal minkowskiTwo.timeLine := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro n hn
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hn
  simp [minkowskiTwo]

/-- The carrier of `minkowskiTwo` is two-dimensional. -/
theorem finrank_minkowskiTwo_carrier : Module.finrank ℝ (Fin 2 → ℝ) = 2 :=
  Module.finrank_fin_fun (R := ℝ)

/-- `⟨e₃, e₃⟩ = -1` in `ℝ^{1,3}`. -/
theorem minkowskiFour_form_single_three :
    minkowskiFour.form (Pi.single 3 1) (Pi.single 3 1) = -1 := by
  simp [minkowskiFour]

end WickRotationSanity
