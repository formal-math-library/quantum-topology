/-
The Hodge filtration of the families of complex valued forms on a closed Kähler manifold.
-/
import Canon.Lemmas.DeligneWeight.Dolbeault.HodgePart
import Canon.Lemmas.DeligneWeight.Forms.Complex
import Canon.Lemmas.DeligneWeight.KaehlerForms.Strict

/-!
# The Hodge filtration of families of forms

The statements on the Hodge filtration of the complex valued forms on a closed Kähler manifold, for
families of forms of all degrees.

## Main definitions

* `FurtherNotions.DeligneWeight.openForms.component q` and
  `FurtherNotions.DeligneWeight.openForms.single q`: the form of degree `q` of a family, and the family
  with one form.
* `FurtherNotions.DeligneWeight.openForms.hodge J M a`: the Hodge filtration.

## Main results

* `FurtherNotions.DeligneWeight.openForms.exists_deriv_eq`: the exterior derivative is strict.
* `FurtherNotions.DeligneWeight.openForms.exists_deriv_eq_sub_conj` and
  `FurtherNotions.DeligneWeight.openForms.exists_deriv_eq_of_conj`: the Hodge filtration and its
  conjugate are opposed.
-/

open Manifold TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

open FurtherNotions.WeightFiltration
open FilteredCohomology (coboundaries)

universe u

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {q : ℕ}

/-- A form is smooth if and only if it is so at every point. -/
theorem isSmoothForm_iff {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℂ} :
    IsSmoothForm I η ↔ ∀ x, IsSmoothFormAt I η x := by
  refine ⟨fun h x => ?_, fun h x₀ z hz => ?_⟩
  · exact (h x _ (mem_extChartAt_target x)).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin x)
  · exact (contDiffWithinAt_formInChart x₀ hz (h _)).mono (extChartAt_target_subset_range x₀)

namespace openForms

/-- The form of degree `q` of a family of forms. -/
def component (q : ℕ) : openForms I (⊤ : Opens M) →ₗ[ℂ] complexForms I M q where
  toFun α := ⟨α.1 q, isSmoothForm_iff.2 fun x => (α.2 q x).1 trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Families of forms are equal if they are so in all degrees. -/
theorem ext_component {α β : openForms I (⊤ : Opens M)} (h : ∀ q, component q α = component q β) :
    α = β :=
  Subtype.ext <| funext fun q => congrArg Subtype.val (h q)

/-- The family with one form of degree `q`. -/
def single (q : ℕ) : complexForms I M q →ₗ[ℂ] openForms I (⊤ : Opens M) where
  toFun η := ⟨Pi.single q η.1, fun k x => ⟨fun _ => by
    rcases eq_or_ne k q with rfl | h
    · rw [Pi.single_eq_same]
      exact isSmoothForm_iff.1 η.2 x
    · rw [Pi.single_eq_of_ne h]
      exact .zero, fun h => absurd trivial h⟩⟩
  map_add' η θ := Subtype.ext (Pi.single_add
    (f := fun k => (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) q η.1 θ.1)
  map_smul' c η := Subtype.ext (Pi.single_smul
    (f := fun k => (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) q c η.1)

theorem component_single (η : complexForms I M q) : component q (single q η) = η := by
  refine Subtype.ext ?_
  exact Pi.single_eq_same (M := fun k => (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) q η.1

theorem component_single_of_ne {k : ℕ} (h : k ≠ q) (η : complexForms I M q) :
    component k (single q η) = 0 := by
  refine Subtype.ext ?_
  exact Pi.single_eq_of_ne (M := fun k => (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) h η.1

theorem component_deriv (α : openForms I (⊤ : Opens M)) :
    component (q + 1) (deriv ⊤ α) = complexFormDeriv I M q (component q α) :=
  Subtype.ext <| funext fun _ => deriv_apply α trivial

theorem component_zero_deriv (α : openForms I (⊤ : Opens M)) : component 0 (deriv ⊤ α) = 0 := rfl

/-- The derivative of a family with one form. -/
theorem deriv_single (η : complexForms I M q) :
    deriv ⊤ (single q η) = single (q + 1) (complexFormDeriv I M q η) := ext_component fun k => by
  cases k with
  | zero => rw [component_zero_deriv, component_single_of_ne (Nat.succ_ne_zero q).symm]
  | succ k =>
    rw [component_deriv]
    rcases eq_or_ne k q with rfl | h
    · rw [component_single, component_single]
    · rw [component_single_of_ne h, component_single_of_ne (by omega), map_zero]

theorem single_mem_ofDegree (η : complexForms I M q) : single q η ∈ ofDegree I ⊤ q := fun k hk =>
  congrArg Subtype.val (component_single_of_ne (fun h => hk (by rw [h])) η)

/-- A family of degree `q` is given by one form. -/
theorem single_component {α : openForms I (⊤ : Opens M)} (h : α ∈ ofDegree I ⊤ q) :
    single q (component q α) = α := ext_component fun k => by
  rcases eq_or_ne k q with rfl | hk
  · rw [component_single]
  · rw [component_single_of_ne hk]
    exact Subtype.ext (h k (by exact_mod_cast hk)).symm

end openForms

end

section Complex

variable {n : ℕ} {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {q : ℕ} {a b p : ℤ}

namespace openForms

variable (J M) in
/-- The families of forms with values in the step `a` of the Hodge filtration. -/
def hodge (a : ℤ) : Submodule ℂ (openForms (𝓡 n) (⊤ : Opens M)) where
  carrier := {α | ∀ k x,
    (show EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℂ from α.1 k x) ∈ holFiltration J a k}
  zero_mem' _ _ := zero_mem (holFiltration J a _)
  add_mem' h h' k x := add_mem (h k x) (h' k x)
  smul_mem' c _ h k x := Submodule.smul_mem _ c (h k x)

/-- The family with one form belongs to a step of the Hodge filtration if this form does so. -/
theorem single_mem_hodge_iff (hM : CommutesWithCharts J M) (hJ : ∀ v, J (J v) = -v)
    {η : complexForms (𝓡 n) M q} : single q η ∈ hodge J M a ↔
      hodgeProjection hM a.toNat q η = η := by
  have h1 : hodgeProjection hM a.toNat q η = η ↔ ∀ x, formAt x η ∈ holFiltration J a q := by
    refine ⟨fun h x => ?_, fun h => ext_formAt fun x => ?_⟩
    · rw [mem_holFiltration_iff hJ, ← formAt_hodgeProjection hM, h]
    · rw [formAt_hodgeProjection, (mem_holFiltration_iff hJ a).1 (h x)]
  rw [h1]
  have h2 : (single q η).1 q = η.1 := congrArg Subtype.val (component_single η)
  refine ⟨fun h x => (congrFun h2 x).subst (motive := fun w =>
    (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℂ from w) ∈ holFiltration J a q) (h q x),
      fun h k x => ?_⟩
  rcases eq_or_ne k q with rfl | hk
  · rw [h2]
    exact h x
  · have h3 : (single q η).1 k = 0 := congrArg Subtype.val (component_single_of_ne hk η)
    rw [h3]
    exact zero_mem (holFiltration J a k)

theorem eq_zero_of_mem_ofDegree (hp : p < 0) {α : openForms (𝓡 n) (⊤ : Opens M)}
    (h : α ∈ ofDegree (𝓡 n) ⊤ p) : α = 0 :=
  Subtype.ext <| funext fun k => h k (by omega)

/-- The exact families of forms with one form. -/
theorem mem_coboundaries_iff {η : complexForms (𝓡 n) M q} :
    η ∈ coboundaries (complexFormDeriv (𝓡 n) M) q ↔
      ∃ δ ∈ ofDegree (𝓡 n) (⊤ : Opens M) (q - 1), deriv ⊤ δ = single q η := by
  rcases q with _ | q
  · rw [mem_coboundaries_zero]
    refine ⟨fun h => ⟨0, zero_mem _, by rw [h, map_zero, map_zero]⟩, fun ⟨δ, hδ, h⟩ => ?_⟩
    rw [← component_single η, ← h]
    rfl
  · refine ⟨fun ⟨θ, hθ⟩ => ⟨single q θ, ?_, by rw [deriv_single, hθ]⟩, fun ⟨δ, _, h⟩ =>
      ⟨component q δ, ?_⟩⟩
    · simpa using single_mem_ofDegree θ
    · rw [← component_deriv, h, component_single]

theorem conj_single (η : complexForms (𝓡 n) M q) :
    conj ⊤ (single q η) = single q (conjForms M q η) := by
  rw [← single_component (conj_mem_ofDegree (single_mem_ofDegree η))]
  refine congrArg (single q) (ext_formAt fun x => ?_)
  change conjForm (formAt x (component q (single q η))) = conjForm (formAt x η)
  rw [component_single]

variable (J) in
/-- The step `0` of the Hodge filtration is everything. -/
theorem mem_hodge_of_nonpos (ha : a ≤ 0) (α : openForms (𝓡 n) (⊤ : Opens M)) : α ∈ hodge J M a :=
  fun _ _ => (holFiltration_eq_top (J := J) ha).ge trivial

/-- There are no forms of degree `p` in the steps above `p`. -/
theorem eq_zero_of_mem_hodge (ha : p < a) {α : openForms (𝓡 n) (⊤ : Opens M)}
    (hα : α ∈ ofDegree (𝓡 n) ⊤ p) (hαa : α ∈ hodge J M a) : α = 0 := by
  refine Subtype.ext (funext fun k => ?_)
  by_cases hk : (k : ℤ) = p
  · exact funext fun x => (Submodule.mem_bot ℂ).1 ((holFiltration_eq_bot (by omega)).le (hαa k x))
  · exact hα k hk

section Kaehler

variable [T2Space M] [CompactSpace M] {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞
  (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)} (h : IsKahler J g)

include h

/-- **The exterior derivative is strict** for the Hodge filtration of the forms on a closed Kähler
manifold. -/
theorem exists_deriv_eq {α : openForms (𝓡 n) (⊤ : Opens M)} (hα : α ∈ ofDegree (𝓡 n) ⊤ p)
    (hα' : deriv ⊤ α ∈ hodge J M a) :
    ∃ β ∈ ofDegree (𝓡 n) ⊤ p, β ∈ hodge J M a ∧ deriv ⊤ β = deriv ⊤ α := by
  rcases lt_or_ge p 0 with hp | hp
  · rw [eq_zero_of_mem_ofDegree hp hα]
    exact ⟨0, zero_mem _, zero_mem _, rfl⟩
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hp
  rw [← single_component hα, deriv_single, single_mem_hodge_iff h.commutes h.apply_apply] at hα'
  obtain ⟨η, hη, hηα⟩ := exists_complexFormDeriv_eq h hα'
  refine ⟨single q η, single_mem_ofDegree η,
    (single_mem_hodge_iff h.commutes h.apply_apply).2 hη, ?_⟩
  rw [deriv_single, hηα, ← deriv_single, single_component hα]

omit [T2Space M] [CompactSpace M] h in
/-- A combination of families with one form and of conjugates. -/
theorem single_sub_conj (η θ ζ : complexForms (𝓡 n) M q) :
    single q ζ - conj ⊤ (single q η - single q θ) =
      -conj ⊤ (single q (η - θ - conjForms M q ζ)) := by
  rw [← (single q).map_sub, conj_single, conj_single, ← (single q).map_sub, ← (single q).map_neg,
    (conjForms M q).map_sub (η - θ), conjForms_conjForms, neg_sub]

/-- The case of positive steps. -/
theorem exists_deriv_eq_sub_conj_of_pos {a b : ℕ} (hab : a + b = q + 1)
    {η : complexForms (𝓡 n) M q} (hη : complexFormDeriv (𝓡 n) M q η = 0) :
    ∃ θ ζ, hodgeProjection h.commutes a q θ = θ ∧ hodgeProjection h.commutes b q ζ = ζ ∧
      complexFormDeriv (𝓡 n) M q θ = 0 ∧ complexFormDeriv (𝓡 n) M q ζ = 0 ∧
        ∃ δ ∈ ofDegree (𝓡 n) ⊤ (q - 1),
          deriv ⊤ δ = single q ζ - conj ⊤ (single q η - single q θ) := by
  obtain ⟨θ, ζ, hθ, hζ, hθa, hζb, h1⟩ := exists_sub_conjForms_mem h hab hη
  obtain ⟨δ, hδ, h2⟩ := mem_coboundaries_iff.1 h1
  refine ⟨θ, ζ, hθa, hζb, hθ, hζ, -conj ⊤ δ, neg_mem (conj_mem_ofDegree hδ), ?_⟩
  rw [single_sub_conj, ← h2, map_neg, deriv_conj]

/-- Each class of degree `p` is the sum of a class of `F a` and of one whose conjugate belongs to
`F b`, for `a + b = p + 1`. -/
theorem exists_deriv_eq_sub_conj (hab : a + b = p + 1) {α : openForms (𝓡 n) (⊤ : Opens M)}
    (hα : α ∈ ofDegree (𝓡 n) ⊤ p) (hα' : deriv ⊤ α = 0) :
    ∃ β ∈ ofDegree (𝓡 n) ⊤ p, ∃ γ ∈ ofDegree (𝓡 n) ⊤ p, β ∈ hodge J M a ∧ γ ∈ hodge J M b ∧
      deriv ⊤ β = 0 ∧ deriv ⊤ γ = 0 ∧
        ∃ δ ∈ ofDegree (𝓡 n) ⊤ (p - 1), deriv ⊤ δ = γ - conj ⊤ (α - β) := by
  rcases le_or_gt a 0 with ha | ha
  · exact ⟨α, hα, 0, zero_mem _, mem_hodge_of_nonpos J ha α, zero_mem _, hα',
      map_zero _, 0, zero_mem _, by rw [sub_self, map_zero, map_zero, sub_zero]⟩
  rcases le_or_gt b 0 with hb | hb
  · exact ⟨0, zero_mem _, conj ⊤ α, conj_mem_ofDegree hα, zero_mem _,
      mem_hodge_of_nonpos J hb _, map_zero _, by rw [deriv_conj, hα', map_zero],
      0, zero_mem _, by rw [map_zero, sub_zero, sub_self]⟩
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ p by omega)
  obtain ⟨θ, ζ, hθ, hζ, hθ', hζ', δ, hδ, h1⟩ := exists_deriv_eq_sub_conj_of_pos h (a := a.toNat)
    (b := b.toNat) (by omega) (η := component q α) (by rw [← component_deriv, hα', map_zero])
  rw [single_component hα] at h1
  exact ⟨single q θ, single_mem_ofDegree θ, single q ζ, single_mem_ofDegree ζ,
    (single_mem_hodge_iff h.commutes h.apply_apply).2 hθ,
    (single_mem_hodge_iff h.commutes h.apply_apply).2 hζ, by rw [deriv_single, hθ', map_zero],
    by rw [deriv_single, hζ', map_zero], δ, hδ, h1⟩

/-- A class of degree `p` that belongs to `F a` and whose conjugate belongs to `F b` is zero, for
`a + b = p + 1`. -/
theorem exists_deriv_eq_of_conj (hab : a + b = p + 1) {α γ : openForms (𝓡 n) (⊤ : Opens M)}
    (hα : α ∈ ofDegree (𝓡 n) ⊤ p) (hα' : deriv ⊤ α = 0) (hγ : γ ∈ ofDegree (𝓡 n) ⊤ p)
    (hαa : α ∈ hodge J M a) (hγb : γ ∈ hodge J M b)
    (hαγ : ∃ δ ∈ ofDegree (𝓡 n) ⊤ (p - 1), deriv ⊤ δ = γ - conj ⊤ α) :
    ∃ δ ∈ ofDegree (𝓡 n) ⊤ (p - 1), deriv ⊤ δ = α := by
  obtain ⟨δ, hδ, h1⟩ := hαγ
  have h2 : deriv ⊤ (-conj ⊤ δ) = α - conj ⊤ γ := by
    rw [map_neg, deriv_conj, h1, (conj ⊤).map_sub, conj_conj, neg_sub]
  have h3 := neg_mem (conj_mem_ofDegree hδ)
  rcases le_or_gt a 0 with ha | ha
  · refine ⟨_, h3, ?_⟩
    rw [h2, eq_zero_of_mem_hodge (by omega) hγ hγb, map_zero, sub_zero]
  rcases le_or_gt b 0 with hb | hb
  · exact ⟨0, zero_mem _, by rw [map_zero, eq_zero_of_mem_hodge (by omega) hα hαa]⟩
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ p by omega)
  have h4 : complexFormDeriv (𝓡 n) M q (component q α) = 0 := by
    rw [← component_deriv, hα', map_zero]
  have h5 : deriv ⊤ (-conj ⊤ δ) = single q (component q α - conjForms M q (component q γ)) := by
    rw [h2, (single q).map_sub, ← conj_single, single_component hα, single_component hγ]
  rw [← single_component hα, single_mem_hodge_iff h.commutes h.apply_apply] at hαa
  rw [← single_component hγ, single_mem_hodge_iff h.commutes h.apply_apply] at hγb
  rw [← single_component hα]
  exact mem_coboundaries_iff.1 (mem_coboundaries_of_sub_conjForms_mem h (a := a.toNat)
    (b := b.toNat) (by omega) h4 hαa hγb (mem_coboundaries_iff.2 ⟨_, h3, h5⟩))

end Kaehler

end openForms

end Complex

end FurtherNotions.DeligneWeight
