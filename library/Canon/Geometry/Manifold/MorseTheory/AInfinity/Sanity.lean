import Canon.Geometry.Manifold.MorseTheory.AInfinity
import Canon.Lemmas.ComplementaryLemmas.MorseChoices.OneSubPow
import Canon.Lemmas.ComplementaryLemmas.MorseChoices.Orientation
import Canon.Lemmas.ComplementaryLemmas.MorseChoices.Point
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Module

universe u v

open Set Filter CategoryTheory Manifold
open scoped Manifold Topology ContDiff

noncomputable section

namespace Manifold.AInfinitySanity

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The forms vanishing off `V`. -/
def vanishOff (V : Set M) (k : ℕ) : Submodule ℝ (M → E [⋀^Fin k]→L[ℝ] ℝ) where
  carrier := {σ | ∀ x ∉ V, σ x = 0}
  add_mem' := fun ha hb x hx => by simp [ha x hx, hb x hx]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ ha x hx => by simp [ha x hx]

/-- Relative forms vanish off the interior. -/
theorem relativeDeRhamForms_le (V Z : Set M) (k : ℕ) :
    relativeDeRhamForms I V Z k ≤ vanishOff V k :=
  Submodule.span_le.2 fun _ hσ => hσ.1

/-- The constant `0`-form `1` is not `0`. -/
theorem constOne_ne_zero : ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℝ) ≠ 0 := by
  intro h
  have := congrArg (fun φ : E [⋀^Fin 0]→L[ℝ] ℝ => φ Fin.elim0) h
  simp at this

/-- Degenerate: `hom_{Open(X)}(∅, U) = 0` in every degree. Catches a hom space not supported in
`Ū₀ ∩ U₁` (e.g. forms on `U₁` alone).
Catalogue: rt-def-dg-category-open. -/
theorem openHomForms_empty_left (U : Set M) (k : ℕ) : openHomForms I ∅ U k = ⊥ := by
  refine eq_bot_iff.2 fun σ hσ => (Submodule.mem_bot ℝ).2 ?_
  funext x
  exact relativeDeRhamForms_le I _ _ k hσ x (by simp)

/-- Degenerate: twisted relative forms over an empty interior are `0`. Catches twisted forms
whose local pieces are not supported in `V`.
Catalogue: rt-def-morphisms-dg-category-sub. -/
theorem twistedRelativeForms_eq_bot {ι : Type*} {V : Set M} (L : SignCocycle ι V) (Z : Set M)
    (k : ℕ) (hV : V = ∅) : twistedRelativeForms I L Z k = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro σ ⟨hσ, -⟩
  refine (Submodule.mem_bot ℝ).2 (funext fun i => funext fun x => ?_)
  exact relativeDeRhamForms_le I _ _ k (hσ i) x (by simp [hV])

/-- Families compatible with the signs of `L`. -/
def compatible {ι : Type*} {V : Set M} (L : SignCocycle ι V) (k : ℕ) :
    Submodule ℝ (ι → M → E [⋀^Fin k]→L[ℝ] ℝ) where
  carrier := {σ | ∀ i j, ∀ x ∈ V ∩ L.O i ∩ L.O j, σ i x = L.s i j x • σ j x}
  add_mem' := fun ha hb i j x hx => by simp [ha i j x hx, hb i j x hx, smul_add]
  zero_mem' := fun _ _ _ _ => by simp
  smul_mem' := fun c a ha i j x hx => by
    show c • a i x = L.s i j x • c • a j x
    rw [ha i j x hx, smul_comm]

/-- A matrix `μ` with `Σ_q μ p q μ q r = 0` defines a differential `d = Σ μ p q q` on the
free `ℤ`-module with `d ∘ d = 0`. -/
theorem linearCombination_comp_self {G : Type*} (μ : G → G →₀ ℤ)
    (h : ∀ p r, ((μ p).sum fun q c => c * μ q r) = 0) :
    Finsupp.linearCombination ℤ μ ∘ₗ Finsupp.linearCombination ℤ μ = 0 := by
  refine Finsupp.lhom_ext fun p c => Finsupp.ext fun r => ?_
  rw [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul, Finsupp.smul_apply,
    Finsupp.linearCombination_apply, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul, LinearMap.zero_apply, Finsupp.coe_zero,
    Pi.zero_apply]
  rw [h p r, mul_zero]

variable [IsManifold I 1 M]

/-- Degenerate: in an empty region the only signed count of flow lines is `0`. Catches a count
that does not require the lines to run in `W` (or that allows a nonzero count with no line).
Catalogue: rt-con-morse-a∞-category-mor. -/
theorem isSignedFlowCount_empty
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M => TangentSpace I x) (F : M → ℝ)
    (p q : M) (op : MorseOrientation I g ∅ F p) (oq : MorseOrientation I g ∅ F q) (c : ℤ) :
    IsSignedFlowCount I g ∅ F p q op oq c ↔ c = 0 := by
  dsimp only [IsSignedFlowCount]
  constructor
  · rintro ⟨T, sign, hT, -, rfl⟩
    exact Finset.sum_eq_zero fun γ hγ => False.elim ((hT γ hγ).1.2.1 (mem_univ 0))
  · rintro rfl
    exact ⟨∅, fun _ => 0, by simp, fun γ hγ => False.elim (hγ.2.1 (mem_univ 0)), by simp⟩

/-- Characterisation (grading): `m₁` raises the Morse index, so `⟨m₁ p, q⟩ = 0` if `i(q) ≤ i(p)`.
Catches a differential left free off the index-`+1` entries, or graded the other way.
Catalogue: rt-con-morse-a∞-category-mor. -/
theorem IsMorseDifferential.eq_zero_of_index_le
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M => TangentSpace I x} {W : Set M}
    {F : M → ℝ} {o : ∀ p : criticalPoints I W F, MorseOrientation I g W F p}
    {μ : criticalPoints I W F → criticalPoints I W F →₀ ℤ}
    (h : IsMorseDifferential I g W F o μ) {p q : criticalPoints I W F}
    (hpq : morseIndex I F q ≤ morseIndex I F p) : μ p q = 0 := by
  have := h p q
  rw [if_neg (by omega)] at this
  exact this

/-- Characterisation (dimension jump): a nonzero signed count of lines `p → q` forces
`dim T_q W_q⁻ = dim T_p W_p⁻ + 1`, since each line carries a frame of `T W_q⁻` led by `γ'` whose
tail tends to a basis of `T_p W_p⁻`. Catches free `±1` signs (no frame), or a frame without `γ'`.
Catalogue: rt-con-morse-a∞-category-mor. -/
theorem IsSignedFlowCount.finrank_eq_succ
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M => TangentSpace I x} {W : Set M}
    {F : M → ℝ} {p q : M} {op : MorseOrientation I g W F p} {oq : MorseOrientation I g W F q}
    {n : ℤ} (h : IsSignedFlowCount I g W F p q op oq n) (hn : n ≠ 0) :
    Module.finrank ℝ (stableTangentSpace I g W F q q) =
      Module.finrank ℝ (stableTangentSpace I g W F p p) + 1 := by
  dsimp only [IsSignedFlowCount] at h
  obtain ⟨T, sign, hT, -, rfl⟩ := h
  obtain ⟨γ, hγ⟩ := Finset.nonempty_of_sum_ne_zero hn
  obtain ⟨k, -, -, -, -, -, -, -, -, -, -, -, ⟨hp, -⟩, ⟨hq, -⟩, -⟩ := (hT γ hγ).2
  omega

/-- Two top forms on the same ray have values of the same sign. -/
theorem sign_iff_of_ray_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {φ ψ : V [⋀^Fin n]→ₗ[ℝ] ℝ} (hφ : φ ≠ 0) (hψ : ψ ≠ 0)
    (h : rayOfNeZero ℝ φ hφ = rayOfNeZero ℝ ψ hψ) (v : Fin n → V) :
    (0 < φ v ↔ 0 < ψ v) ∧ (φ v < 0 ↔ ψ v < 0) := by
  obtain ⟨r₁, r₂, h₁, h₂, he⟩ := ((ray_eq_iff hφ hψ).1 h).exists_pos hφ hψ
  have hv := congrArg (fun f : V [⋀^Fin n]→ₗ[ℝ] ℝ => f v) he
  simp only [AlternatingMap.smul_apply, smul_eq_mul] at hv
  refine ⟨⟨fun hx => ?_, fun hx => ?_⟩, ⟨fun hx => ?_, fun hx => ?_⟩⟩ <;> nlinarith

/-- A family with a sign is a sign `±1`. -/
theorem IsOrientedBasis.eq_one_or_neg_one {V : Submodule ℝ E}
    {o : Orientation ℝ V (Fin (Module.finrank ℝ V))} {n : ℕ} {b : Fin n → E} {s : ℤ}
    (h : IsOrientedBasis o b s) : s = 1 ∨ s = -1 := by
  obtain ⟨-, -, -, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := h
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A family with a sign has no zero member. -/
theorem IsOrientedBasis.ne_zero {V : Submodule ℝ E}
    {o : Orientation ℝ V (Fin (Module.finrank ℝ V))} {n : ℕ} {b : Fin n → E} {s : ℤ}
    (h : IsOrientedBasis o b s) (i : Fin n) : b i ≠ 0 := by
  obtain ⟨hn, hb, φ, -, -, hs⟩ := h
  intro hi
  have h0 : (φ fun j => ⟨b (Fin.cast hn.symm j), hb _⟩) = 0 :=
    φ.map_coord_zero (Fin.cast hn i) (Subtype.ext (by simpa using hi))
  rcases hs with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h0] at h1 <;> exact lt_irrefl _ h1

/-- Characterisation (sign rule): a positive multiple of a family has the same sign for a given
orientation. Catches a sign that depends on the representative form rather than on its ray.
Catalogue: rt-con-morse-a∞-category-mor. -/
theorem IsOrientedBasis.sign_eq {V : Submodule ℝ E}
    {o : Orientation ℝ V (Fin (Module.finrank ℝ V))} {n : ℕ} {b b' : Fin n → E} {s s' : ℤ}
    (h : IsOrientedBasis o b s) (h' : IsOrientedBasis o b' s') {r : ℝ} (hr : 0 < r)
    (hb : ∀ i, b' i = r • b i) : s' = s := by
  obtain ⟨hn, hb0, φ, hφ, rfl, hs⟩ := h
  obtain ⟨hn', hb0', ψ, hψ, he, hs'⟩ := h'
  have hv : (fun i => (⟨b' (Fin.cast hn'.symm i), hb0' _⟩ : V)) =
      fun i => r • (⟨b (Fin.cast hn.symm i), hb0 _⟩ : V) := by
    funext i
    exact Subtype.ext (hb _)
  have hψv : (ψ fun i => (⟨b' (Fin.cast hn'.symm i), hb0' _⟩ : V)) =
      r ^ Module.finrank ℝ V * ψ fun i => (⟨b (Fin.cast hn.symm i), hb0 _⟩ : V) := by
    rw [hv, AlternatingMap.map_smul_univ (c := fun _ => r), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hrk := pow_pos hr (Module.finrank ℝ V)
  have hsg := sign_iff_of_ray_eq hψ hφ he fun i => (⟨b (Fin.cast hn.symm i), hb0 _⟩ : V)
  rw [hψv] at hs'
  rcases hs with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases hs' with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
  · rfl
  · have := hsg.1.2 h1; nlinarith
  · have := hsg.2.2 h1; nlinarith
  · rfl

/-- Characterisation (sign rule): reversing the orientation negates the sign of a family.
Catches a sign that ignores the orientation.
Catalogue: rt-con-morse-a∞-category-mor. -/
theorem IsOrientedBasis.neg {V : Submodule ℝ E}
    {o : Orientation ℝ V (Fin (Module.finrank ℝ V))} {n : ℕ} {b : Fin n → E} {s : ℤ}
    (h : IsOrientedBasis o b s) : IsOrientedBasis (-o) b (-s) := by
  obtain ⟨hn, hb, φ, hφ, rfl, hs⟩ := h
  refine ⟨hn, hb, -φ, neg_ne_zero.2 hφ, (neg_rayOfNeZero ℝ φ hφ).symm, ?_⟩
  simp only [AlternatingMap.neg_apply]
  rcases hs with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · exact Or.inr ⟨by linarith, rfl⟩
  · exact Or.inl ⟨by linarith, by norm_num⟩

/-- Test (sign rule): a basis on which a top form `φ` is positive has sign `+1` for the
orientation of `φ`. Catches the sign convention flipped (`φ(b) > 0 ↦ -1`).
Catalogue: rt-con-morse-a∞-category-mor. -/
theorem IsOrientedBasis.eq_one_of_pos {V : Submodule ℝ E}
    {φ : V [⋀^Fin (Module.finrank ℝ V)]→ₗ[ℝ] ℝ} (hφ : φ ≠ 0) {b : Fin (Module.finrank ℝ V) → V}
    {s : ℤ} (h : IsOrientedBasis (rayOfNeZero ℝ φ hφ) (fun i => (b i : E)) s) (hb : 0 < φ b) :
    s = 1 := by
  obtain ⟨hn, hb0, ψ, hψ, he, hs⟩ := h
  rcases hs with ⟨-, rfl⟩ | ⟨h1, -⟩
  · rfl
  · have h1' : ψ b < 0 := h1
    exact absurd ((sign_iff_of_ray_eq hψ hφ he b).2.1 h1') (not_lt.2 hb.le)

variable {I} in
omit [IsManifold I 1 M] in
/-- A differentiable point with `df = 0` is a `Λ_S`-critical point of `f` for a
two-stratum family `![A, B]` covering it (the zero covector is conormal to every stratum). -/
theorem isStratifiedCriticalPoint_pair_of_mfderiv_eq_zero {A B : Set M} {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (h : mfderiv I 𝓘(ℝ, ℝ) f x = 0)
    (hx : x ∈ A ∨ x ∈ B) : IsStratifiedCriticalPoint I (conicalLagrangian I ![A, B]) f x := by
  refine ⟨hf, ?_⟩
  rcases hx with hx | hx
  · exact ⟨0, hx, fun v _ => by simp [h]; rfl⟩
  · exact ⟨1, hx, fun v _ => by simp [h]; rfl⟩

variable {I} in
omit [IsManifold I 1 M] in
/-- A `Λ_S`-critical point of `f` for `![A, B]` lies in `A` or `B` with `df` vanishing on
the tangent cone of that stratum. -/
theorem IsStratifiedCriticalPoint.pair {A B : Set M} {f : M → ℝ} {x : M}
    (h : IsStratifiedCriticalPoint I (conicalLagrangian I ![A, B]) f x) :
    (x ∈ A ∧ ∀ v ∈ chartTangentCone I A x, (mfderiv I 𝓘(ℝ, ℝ) f x v : ℝ) = 0) ∨
    (x ∈ B ∧ ∀ v ∈ chartTangentCone I B x, (mfderiv I 𝓘(ℝ, ℝ) f x v : ℝ) = 0) := by
  obtain ⟨-, α, hα, hv⟩ := h
  fin_cases α
  · exact Or.inl ⟨hα, hv⟩
  · exact Or.inr ⟨hα, hv⟩

end General

section Line

/-- The constant `0`-form `1` on `ℝ`. -/
def one0 : ℝ [⋀^Fin 0]→L[ℝ] ℝ := ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) 1

/-- The coordinate `x` of `ℝ` as a `0`-form. -/
def coord0 : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ :=
  fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (id x)

/-- On the model space a form read in a chart is itself. -/
theorem formInChart_real {k : ℕ} (τ : ℝ → ℝ [⋀^Fin k]→L[ℝ] ℝ) (x : ℝ) :
    formInChart 𝓘(ℝ, ℝ) τ x = τ := by
  funext e
  ext
  simp [formInChart, chartAt_self_eq]

/-- On `ℝ`, `d` of the coordinate `x` on `V` is `dx` at a point of `V` (value `1` on the
unit vector). Catches a derivative that is `0`, of the wrong sign, or not read in the chart.
Catalogue: rt-def-dg-category-open. -/
theorem relativeExtDeriv_coord_of_mem {V : Set ℝ} {x : ℝ} (hx : x ∈ V) :
    relativeExtDeriv 𝓘(ℝ, ℝ) V coord0 x (fun _ => 1) = 1 := by
  simp only [relativeExtDeriv, Set.indicator_of_mem hx, formInChart_real,
    modelWithCornersSelf_coe, range_id, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    id_eq]
  unfold coord0
  rw [extDerivWithin_constOfIsEmpty _ uniqueDiffWithinAt_univ]
  simp

/-- `d` on `Ω(V ∪ Z, Z)` is `0` off `V` (here `dx` at `-1 ∉ (0, ∞)`). Catches a `d`
computed everywhere, not restricted to the support `V`.
Catalogue: rt-def-dg-category-open. -/
theorem relativeExtDeriv_coord_of_not_mem :
    relativeExtDeriv 𝓘(ℝ, ℝ) (Ioi 0) coord0 (-1) = 0 := by
  simp [relativeExtDeriv]

/-- Agreement: `hom_{Open}(ℝ, ℝ)` contains the constant function `1` (`Ω⁰(ℝ)`, no boundary).
Catches a hom space that is too small (e.g. relative to all of `U₁`).
Catalogue: rt-def-dg-category-open. -/
theorem const_mem_openHomForms_univ :
    (fun _ : ℝ => one0) ∈ openHomForms 𝓘(ℝ, ℝ) (univ : Set ℝ) univ 0 := by
  refine Submodule.subset_span ⟨fun x hx => (hx (by simp)).elim, fun x _ => ?_,
    fun z hz => by simp at hz⟩
  rw [formInChart_real]
  exact contDiffWithinAt_const

/-- The forms on `ℝ` zero off `V`, smooth at the points of `V`, zero near the points of
`Z`. -/
def relForms (V Z : Set ℝ) (k : ℕ) : Submodule ℝ (ℝ → ℝ [⋀^Fin k]→L[ℝ] ℝ) where
  carrier := {σ | (∀ x ∉ V, σ x = 0) ∧ (∀ x ∈ V, ContDiffAt ℝ ∞ σ x) ∧
    ∀ z ∈ Z, ∀ᶠ y in 𝓝 z, σ y = 0}
  add_mem' := fun ha hb => ⟨fun x hx => by simp [ha.1 x hx, hb.1 x hx],
    fun x hx => (ha.2.1 x hx).add (hb.2.1 x hx),
    fun z hz => by filter_upwards [ha.2.2 z hz, hb.2.2 z hz] with y h1 h2; simp [h1, h2]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => contDiffAt_const,
    fun _ _ => Eventually.of_forall fun _ => rfl⟩
  smul_mem' := fun c _ ha => ⟨fun x hx => by simp [ha.1 x hx],
    fun x hx => (ha.2.1 x hx).const_smul c,
    fun z hz => by filter_upwards [ha.2.2 z hz] with y h; simp [h]⟩

/-- On `ℝ` the relative forms are `relForms`. -/
theorem relativeDeRhamForms_real (V Z : Set ℝ) (k : ℕ) :
    relativeDeRhamForms 𝓘(ℝ, ℝ) V Z k = relForms V Z k := by
  have h : ∀ (σ : ℝ → ℝ [⋀^Fin k]→L[ℝ] ℝ) (x : ℝ), ContDiffWithinAt ℝ ∞
      (formInChart 𝓘(ℝ, ℝ) σ x) (range 𝓘(ℝ, ℝ)) (extChartAt 𝓘(ℝ, ℝ) x x) ↔
        ContDiffAt ℝ ∞ σ x := by
    intro σ x
    rw [formInChart_real]
    simp only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ,
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
  refine le_antisymm (Submodule.span_le.2 ?_) fun σ hσ => Submodule.subset_span ?_
  · rintro σ ⟨h0, hs, hZ⟩
    exact ⟨h0, fun x hx => (h σ x).1 (hs x hx), hZ⟩
  · exact ⟨hσ.1, fun x hx => (h σ x).2 (hσ.2.1 x hx), hσ.2.2⟩

/-- Characterisation (NZ §4.4, p. 16): composition is well defined, the wedge carrying
`hom(U₀, U₁) ⊗ hom(U₁, U₂)` into `hom(U₀, U₂)`. On `ℝ`, for every continuous bilinear pairing `B`
of forms, `x ↦ B (σ x) (τ x)` lies in `Ω(Ū₀ ∩ U₂, ∂U₀ ∩ U₂)` for `σ ∈ Ω(Ū₀ ∩ U₁, ∂U₀ ∩ U₁)` and
`τ ∈ Ω(Ū₁ ∩ U₂, ∂U₁ ∩ U₂)`. Catches a support convention under which `Open(X)` has no
composition (the dropped ⸢pullback vanishes⸣ clause, or relative to `∂U₁`).
Catalogue: rt-def-dg-category-open. -/
theorem bilin_mem_openHomForms {U₀ U₁ U₂ : Set ℝ} {k l m : ℕ}
    (B : (ℝ [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (ℝ [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ [⋀^Fin m]→L[ℝ] ℝ)
    {σ : ℝ → ℝ [⋀^Fin k]→L[ℝ] ℝ} {τ : ℝ → ℝ [⋀^Fin l]→L[ℝ] ℝ}
    (hσ : σ ∈ openHomForms 𝓘(ℝ, ℝ) U₀ U₁ k) (hτ : τ ∈ openHomForms 𝓘(ℝ, ℝ) U₁ U₂ l) :
    (fun x => B (σ x) (τ x)) ∈ openHomForms 𝓘(ℝ, ℝ) U₀ U₂ m := by
  rw [openHomForms, relativeDeRhamForms_real] at hσ hτ ⊢
  obtain ⟨hσ0, hσs, hσZ⟩ := hσ
  obtain ⟨hτ0, hτs, hτZ⟩ := hτ
  have key : ∀ x ∈ U₂, x ∉ U₁ → ∀ᶠ y in 𝓝 x, B (σ y) (τ y) = 0 := by
    intro x hx2 hx1
    by_cases hc : x ∈ closure U₁
    · have hf : x ∈ frontier U₁ ∩ U₂ := ⟨⟨hc, fun hi => hx1 (interior_subset hi)⟩, hx2⟩
      filter_upwards [hτZ x hf] with y hy
      simp [hy]
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
      have : σ y = 0 := hσ0 y fun h => hy (subset_closure h.2)
      simp [this]
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun z hz => ?_⟩
  · by_cases h0 : x ∈ U₀
    · simp [hτ0 x fun h => hx ⟨h0, h.2⟩]
    · simp [hσ0 x fun h => h0 h.1]
  · by_cases h1 : x ∈ U₁
    · exact ((B.contDiff.contDiffAt).comp x (hσs x ⟨hx.1, h1⟩)).clm_apply (hτs x ⟨h1, hx.2⟩)
    · exact contDiffAt_const.congr_of_eventuallyEq (key x hx.2 h1)
  · by_cases h1 : z ∈ U₁
    · filter_upwards [hσZ z ⟨hz.1, h1⟩] with y hy
      simp [hy]
    · exact key z hz.2 h1

/-- Forms tending to `0` from the right at `0`. -/
def tendstoZeroRight (k : ℕ) : Submodule ℝ (ℝ → ℝ [⋀^Fin k]→L[ℝ] ℝ) where
  carrier := {σ | Tendsto σ (𝓝[>] 0) (𝓝 0)}
  add_mem' := fun ha hb => by
    have := ha.add hb
    rw [add_zero] at this
    exact this
  zero_mem' := tendsto_const_nhds
  smul_mem' := fun c _ ha => by
    have := ha.const_smul c
    rw [smul_zero] at this
    exact this

/-- Non-instance: `1` on `(0, ∞)` is not in `hom_{Open}((0, ∞), ℝ) = Ω⁰([0, ∞), {0})`: it does not
vanish near the boundary point `0` of `U₀` (it would in `Ω⁰((0, ∞), ∅) = hom_{Open}(ℝ, (0, ∞))`).
Catches a hom space relative to `∂U₁` instead of `∂U₀`, or without the support condition.
Catalogue: rt-def-dg-category-open. -/
theorem indicator_not_mem_openHomForms :
    (Ioi (0 : ℝ)).indicator (fun _ => one0) ∉ openHomForms 𝓘(ℝ, ℝ) (Ioi 0) univ 0 := by
  intro h
  have hle : openHomForms 𝓘(ℝ, ℝ) (Ioi (0 : ℝ)) univ 0 ≤ tendstoZeroRight 0 := by
    refine Submodule.span_le.2 ?_
    rintro σ ⟨-, -, hZ⟩
    have h0Z : (0 : ℝ) ∈ frontier (Ioi (0 : ℝ)) ∩ univ := by simp
    show Tendsto σ (𝓝[>] 0) (𝓝 0)
    have hev : σ =ᶠ[𝓝[>] 0] fun _ => 0 := nhdsWithin_le_nhds (hZ 0 h0Z)
    exact tendsto_const_nhds.congr' hev.symm
  have ht' : Tendsto ((Ioi (0 : ℝ)).indicator (fun _ => one0)) (𝓝[>] 0) (𝓝 one0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [Set.indicator_of_mem hx])
  exact constOne_ne_zero (tendsto_nhds_unique ht' (hle h))

/-- Inhabitant: the `±1` local system on `ℝ` with two charts `ℝ` and `s₀₁ = s₁₀ = -1` (a
non-identity cocycle; `σ₀ = -σ₁` for its sections).
Catalogue: rt-def-morphisms-dg-category-sub. -/
def flipCocycle : SignCocycle (Fin 2) (univ : Set ℝ) where
  O _ := univ
  isOpen_O _ := isOpen_univ
  subset_iUnion _ _ := mem_iUnion.2 ⟨0, trivial⟩
  s i j _ := if i = j then 1 else -1
  s_eq i j _ := by split_ifs <;> simp
  eventually_s _ _ _ _ := Eventually.of_forall fun _ => rfl
  cocycle i j l _ _ := by fin_cases i <;> fin_cases j <;> fin_cases l <;> simp

/-- The twist `L₀^{-1} ⊗ L₁` of the flip system with itself is trivial on the diagonal
charts: `s_{(0,0),(1,1)} = (-1)(-1) = 1`. Catches a twist recording one factor only.
Catalogue: rt-def-morphisms-dg-category-sub. -/
theorem homTwist_flipCocycle_s :
    (flipCocycle.homTwist flipCocycle).s (0, 0) (1, 1) 0 = 1 := by
  norm_num [SignCocycle.homTwist, flipCocycle]

/-- Non-instance: for the cocycle with `s₀₁ = -1`, the family `(1, 1)` is not a twisted form
(its local forms must satisfy `σ₀ = -σ₁`). Catches a twist that is ignored (untwisted forms).
Catalogue: rt-def-morphisms-dg-category-sub. -/
theorem const_not_mem_twistedRelativeForms :
    (fun _ : Fin 2 => fun _ : ℝ => one0) ∉ twistedRelativeForms 𝓘(ℝ, ℝ) flipCocycle ∅ 0 := by
  intro h
  have hle : twistedRelativeForms 𝓘(ℝ, ℝ) flipCocycle ∅ 0 ≤ compatible flipCocycle 0 :=
    Submodule.span_le.2 fun _ hσ => hσ.2.1
  have := congrArg (fun φ : ℝ [⋀^Fin 0]→L[ℝ] ℝ => φ Fin.elim0)
    (hle h 0 1 0 ⟨⟨trivial, trivial⟩, trivial⟩)
  norm_num [flipCocycle, one0] at this

/-- The `±1` local system on `(0, ∞)` with the one chart `(0, ∞)` and sign `1`. -/
def ioiCocycle : SignCocycle Unit (Ioi (0 : ℝ)) where
  O _ := Ioi 0
  isOpen_O _ := isOpen_Ioi
  subset_iUnion _ hx := mem_iUnion.2 ⟨(), hx⟩
  s _ _ _ := 1
  s_eq _ _ _ := Or.inl rfl
  eventually_s _ _ _ _ := Eventually.of_forall fun _ => rfl
  cocycle _ _ _ _ _ := mul_one 1

/-- The families vanishing, in every chart, on one neighbourhood of each point of `Z`. -/
def vanishNear {ι : Type*} {V : Set ℝ} (L : SignCocycle ι V) (Z : Set ℝ) (k : ℕ) :
    Submodule ℝ (ι → ℝ → ℝ [⋀^Fin k]→L[ℝ] ℝ) where
  carrier := {σ | ∀ z ∈ Z, ∀ᶠ y in 𝓝 z, ∀ i, y ∈ L.O i → σ i y = 0}
  add_mem' := fun ha hb z hz => by
    filter_upwards [ha z hz, hb z hz] with y h1 h2 i hi
    simp [h1 i hi, h2 i hi]
  zero_mem' := fun _ _ => Eventually.of_forall fun _ _ _ => rfl
  smul_mem' := fun c _ ha z hz => by
    filter_upwards [ha z hz] with y h i hi
    simp [h i hi]

/-- Non-instance (the support condition is independent of the cover): for the one-chart cover
`(0, ∞)` of `(0, ∞)`, the function `1` is not a twisted form relative to `{0}`; its support meets
`0`, which lies in no chart. Catches a support condition imposed only chartwise.
Catalogue: rt-def-morphisms-dg-category-sub. -/
theorem indicator_not_mem_twistedRelativeForms :
    (fun _ : Unit => (Ioi (0 : ℝ)).indicator fun _ => one0) ∉
      twistedRelativeForms 𝓘(ℝ, ℝ) ioiCocycle {0} 0 := by
  intro h
  have hle : twistedRelativeForms 𝓘(ℝ, ℝ) ioiCocycle {0} 0 ≤ vanishNear ioiCocycle {0} 0 :=
    Submodule.span_le.2 fun _ hσ => hσ.2.2
  have h0 : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ i, y ∈ ioiCocycle.O i →
      (Ioi (0 : ℝ)).indicator (fun _ => one0) y = 0 := nhdsWithin_le_nhds (hle h 0 rfl)
  obtain ⟨y, hy, hy0⟩ := (h0.and self_mem_nhdsWithin).exists
  have := hy () hy0
  rw [Set.indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy0)] at this
  exact constOne_ne_zero this

/-- The set system of all subsets. -/
def allSets : AnalyticManifoldSetSystem.{0} :=
  @fun _ _ _ _ _ _ _ _ M _ _ _ _ => (univ : Set (Set M))

/-- Inhabitant: `(ℝ, 1)` is an object of `Open(ℝ)` (a defining function of `∅` is positive).
Catalogue: rt-def-dg-category-open. -/
def openUniv : OpenWithDefiningFunction allSets 𝓘(ℝ, ℝ) ℝ where
  carrier := univ
  mem_sets := trivial
  definingFunction := fun _ => 1
  isDefiningFunction := ⟨fun _ => zero_le_one, by ext x; simp⟩
  continuous_definingFunction := continuous_const
  contMDiffOn_definingFunction := contMDiffOn_const
  graph_mem_sets := trivial

/-- A covector on `ℝ` vanishing on the tangent cone of a neighbourhood of `x` is `0`. -/
theorem mfderiv_eq_zero_of_chartTangentCone {A : Set ℝ} {f : ℝ → ℝ} {x : ℝ} (hA : A ∈ 𝓝 x)
    (h : ∀ v ∈ chartTangentCone 𝓘(ℝ, ℝ) A x, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x v : ℝ) = 0) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x = 0 := by
  have hc : chartTangentCone 𝓘(ℝ, ℝ) A x = univ := by
    simp only [chartTangentCone, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, PartialEquiv.refl_target, preimage_id, inter_univ, id]
    exact tangentConeAt_of_mem_nhds hA
  ext
  exact h 1 (hc ▸ trivial)

/-- At an isolated point `x` of `A ⊆ ℝ` the tangent cone of `A` is `{0}`. -/
theorem chartTangentCone_eq_zero {A : Set ℝ} {x : ℝ} (h : ¬AccPt x (𝓟 A)) :
    ∀ v ∈ chartTangentCone 𝓘(ℝ, ℝ) A x, v = 0 := by
  simp only [chartTangentCone, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, PartialEquiv.refl_target, preimage_id, inter_univ, id]
  exact fun v hv => tangentConeAt_subset_zero h hv

end Line

section Objects

variable {S : AnalyticManifoldSetSystem.{u}} {E : Type u} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type u} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I ω M]

/-- `U = {m > 0}`. -/
theorem openCarrier_eq (U : OpenWithDefiningFunction S I M) :
    U.carrier = {x | 0 < U.definingFunction x} := by
  obtain ⟨h0, hz⟩ := U.isDefiningFunction
  ext x
  have hx : U.definingFunction x = 0 ↔ x ∉ U.carrier := by
    rw [← mem_compl_iff, ← hz]
    rfl
  constructor
  · intro hxU
    exact lt_of_le_of_ne (h0 x) fun h => hx.1 h.symm hxU
  · intro hpos
    by_contra hc
    exact hpos.ne' (hx.2 hc)

/-- Link: the function `m` of an object `(U, m)` is a defining function for `X ∖ U`.
Catalogue: rt-def-dg-category-open. -/
theorem isDefiningFunction_compl_openCarrier (U : OpenWithDefiningFunction S I M) :
    IsDefiningFunction U.carrierᶜ U.definingFunction :=
  ⟨U.isDefiningFunction.1, U.isDefiningFunction.2, U.continuous_definingFunction⟩

/-- Characterisation: the set `U` of an object `(U, m)` is open. Catches an object whose `m` need
not be continuous (then `U = {m > 0}` need not be open).
Catalogue: rt-def-dg-category-open. -/
theorem isOpen_openCarrier (U : OpenWithDefiningFunction S I M) : IsOpen U.carrier := by
  rw [openCarrier_eq U]
  exact isOpen_lt continuous_const U.continuous_definingFunction

/-- Degenerate: for `U = X` the defining function of `X ∖ U = ∅` is everywhere positive. Catches
`m` defining `U` rather than its complement.
Catalogue: rt-def-dg-category-open. -/
theorem definingFunction_pos_of_univ (U : OpenWithDefiningFunction S I M) (h : U.carrier = univ)
    (x : M) : 0 < U.definingFunction x := by
  have hx : x ∈ U.carrier := h ▸ mem_univ x
  rw [openCarrier_eq U] at hx
  exact hx

/-- Characterisation: the Morse generators of `hom_{Mor(X)}(U₀, U₁)` lie in `U₀ ∩ U₁`. Catches a
region `X_{m₀>η₀} ∩ X_{m₁>η₁}` missing a factor or with nonpositive levels.
Catalogue: rt-con-morse-a∞-category-mor. -/
theorem generators_subset {U₀ U₁ : OpenWithDefiningFunction S I M}
    (P : OpenWithDefiningFunction.MorsePair U₀ U₁) : P.generators ⊆ U₀.carrier ∩ U₁.carrier := by
  rintro x ⟨⟨h0, h1⟩, -⟩
  rw [openCarrier_eq U₀, openCarrier_eq U₁]
  exact ⟨P.η₀_pos.trans h0, P.η₁_pos.trans h1⟩

/-- `m` is differentiable where it is positive. -/
theorem mdifferentiableAt_definingFunction (U : OpenWithDefiningFunction S I M) {x : M}
    (hx : 0 < U.definingFunction x) : MDifferentiableAt I 𝓘(ℝ, ℝ) U.definingFunction x :=
  ((U.contMDiffOn_definingFunction x hx).contMDiffAt
    ((isOpen_lt continuous_const U.continuous_definingFunction).mem_nhds hx)).mdifferentiableAt
      (by simp)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- Link: a directed pair satisfies the boundary conditions of `HasDirectedGradient`. -/
theorem hasDirectedGradient_of_isDirectedPair {h₀ h₁ f : M → ℝ}
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M => TangentSpace I x}
    (h : IsDirectedPair I h₀ h₁ f g) : ComplementaryLemmas.HasDirectedGradient I h₀ h₁ f g :=
  ⟨h.2.choose, h.2.choose_spec.1, h.2.choose_spec.2.2⟩

/-- The stratified bound on `η₀` excludes in particular the ordinary critical points of
`m₀` in `{0 < m₀ ≤ η₀}` (the open strata of `S_{η₁}`, and `dm₀ = 0` on `{m₁ = η₁}`). -/
theorem MorsePair.mfderiv_ne_zero_of_le_η₀ {U₀ U₁ : OpenWithDefiningFunction S I M}
    (P : OpenWithDefiningFunction.MorsePair U₀ U₁) {x : M} (h0 : 0 < U₀.definingFunction x)
    (h1 : U₀.definingFunction x ≤ P.η₀) : mfderiv I 𝓘(ℝ, ℝ) U₀.definingFunction x ≠ 0 :=
  fun h => P.not_isStratifiedCriticalValue₀ _ ⟨h0, h1⟩ ⟨x,
    isStratifiedCriticalPoint_pair_of_mfderiv_eq_zero (mdifferentiableAt_definingFunction U₀ h0) h
      (by by_cases hx : U₁.definingFunction x = P.η₁ <;> [exact Or.inl hx; exact Or.inr hx]), rfl⟩

/-- The stratified bound on `η₁` excludes in particular the ordinary critical points of
`m₁` in `{0 < m₁ ≤ η₁}`. -/
theorem MorsePair.mfderiv_ne_zero_of_le_η₁ {U₀ U₁ : OpenWithDefiningFunction S I M}
    (P : OpenWithDefiningFunction.MorsePair U₀ U₁) {x : M} (h0 : 0 < U₁.definingFunction x)
    (h1 : U₁.definingFunction x ≤ P.η₁) : mfderiv I 𝓘(ℝ, ℝ) U₁.definingFunction x ≠ 0 := by
  obtain ⟨Λ, hΛ, hcrit⟩ := P.not_isStratifiedCriticalValue₁
  exact fun h => hcrit _ ⟨h0, h1⟩ ⟨x, hΛ.isStratifiedCriticalPoint
    (mdifferentiableAt_definingFunction U₁ h0) h, rfl⟩

/-- Characterisation: `Y ∩ {m > η}` lies in the tube `T = {m > η, n < κ}` (`n = 0` on `Ȳ`).
Catches a tube with the roles of `m` and `n` swapped, or `n > κ`.
Catalogue: rt-def-dg-category-sub-submanifolds-defining-data. -/
theorem mem_tube_of_mem (Y : SubmanifoldWithDefiningFunctions S I M) {η κ : ℝ} (hκ : 0 < κ)
    {x : M} (hx : x ∈ Y.carrier) (hη : η < Y.boundaryDefiningFunction x) : x ∈ Y.tube η κ := by
  refine ⟨hη, ?_⟩
  have h0 : Y.closureDefiningFunction x = 0 := by
    have : x ∈ Y.closureDefiningFunction ⁻¹' {0} := by
      rw [Y.isDefiningFunction_closure.2]
      exact subset_closure hx
    simpa using this
  rw [h0]
  exact hκ

/-- Characterisation: for `η ≥ 0` the tube avoids the boundary `∂Y = Ȳ ∖ Y` (`m = 0` there).
Catches a tube `m ≥ η` (closed at the end).
Catalogue: rt-def-dg-category-sub-submanifolds-defining-data. -/
theorem tube_disjoint_boundary (Y : SubmanifoldWithDefiningFunctions S I M) {η κ : ℝ}
    (hη : 0 ≤ η) : Disjoint (Y.tube η κ) (closure Y.carrier \ Y.carrier) := by
  rw [Set.disjoint_left]
  rintro x ⟨hm, -⟩ hb
  have h0 : Y.boundaryDefiningFunction x = 0 := by
    have : x ∈ Y.boundaryDefiningFunction ⁻¹' {0} := by
      rw [Y.isDefiningFunction_boundary.2]
      exact hb
    simpa using this
  linarith

/-- Characterisation: the tube is open. Catches a tube closed along its side (`n ≤ κ`).
Catalogue: rt-def-dg-category-sub-submanifolds-defining-data. -/
theorem isOpen_tube (Y : SubmanifoldWithDefiningFunctions S I M) (η κ : ℝ) :
    IsOpen (Y.tube η κ) :=
  (isOpen_lt continuous_const Y.continuous_boundaryDefiningFunction).inter
    (isOpen_lt Y.continuous_closureDefiningFunction continuous_const)

/-- Degenerate: if the tubes of `Y₀`, `Y₁` are disjoint, `hom_{Sub(X)}(Y₀, Y₁) = 0` in every
degree, for every twist. Catches forms on the union of the tubes.
Catalogue: rt-def-dg-category-sub-submanifolds-defining-data. -/
theorem subHomForms_eq_bot_of_tubes_disjoint (Y₀ Y₁ : SubmanifoldWithDefiningFunctions S I M)
    {η₀ κ₀ η₁ κ₁ : ℝ} (h : Y₀.tube η₀ κ₀ ∩ Y₁.tube η₁ κ₁ = ∅) {ι : Type*}
    (L : SignCocycle ι (Y₀.tube η₀ κ₀ ∩ Y₁.tube η₁ κ₁)) (k : ℕ) :
    Y₀.subHomForms Y₁ η₀ κ₀ η₁ κ₁ L k = ⊥ :=
  twistedRelativeForms_eq_bot I L _ k h

/-- Characterisation: `f = log m - log(κ - n)` increases toward the side `n = κ` (so `∇f` points
outward along it). Catches the sign flip `+ log(κ - n)`.
Catalogue: rt-def-morse-complex-morphisms-extended-m. -/
theorem tubeMorseFunction_lt_of_closure_lt (Y : SubmanifoldWithDefiningFunctions S I M)
    {κ : ℝ} {x y : M} (hm : Y.boundaryDefiningFunction x = Y.boundaryDefiningFunction y)
    (hn : Y.closureDefiningFunction x < Y.closureDefiningFunction y)
    (hκ : Y.closureDefiningFunction y < κ) :
    Y.tubeMorseFunction κ x < Y.tubeMorseFunction κ y := by
  unfold SubmanifoldWithDefiningFunctions.tubeMorseFunction
  rw [hm]
  have := Real.log_lt_log (sub_pos.2 hκ)
    (by linarith : κ - Y.closureDefiningFunction y < κ - Y.closureDefiningFunction x)
  linarith

/-- Characterisation: `f` increases with `m` (so `∇f` points inward along the end `m = η`).
Catches the sign flip `-log m`.
Catalogue: rt-def-morse-complex-morphisms-extended-m. -/
theorem tubeMorseFunction_lt_of_boundary_lt (Y : SubmanifoldWithDefiningFunctions S I M)
    {κ : ℝ} {x y : M} (hn : Y.closureDefiningFunction x = Y.closureDefiningFunction y)
    (h0 : 0 < Y.boundaryDefiningFunction x)
    (hm : Y.boundaryDefiningFunction x < Y.boundaryDefiningFunction y) :
    Y.tubeMorseFunction κ x < Y.tubeMorseFunction κ y := by
  unfold SubmanifoldWithDefiningFunctions.tubeMorseFunction
  rw [hn]
  have := Real.log_lt_log h0 hm
  linarith

/-- Characterisation: the generators of `hom_M(Y₀, Y₁)` avoid `∂Y₀` (they lie in the tube `T₀`).
Catches generators taken on the closed tube, or nonpositive levels.
Catalogue: rt-def-morse-complex-morphisms-extended-m. -/
theorem ExtendedMorseComplex.generator_not_mem_boundary
    {Y₀ Y₁ : SubmanifoldWithDefiningFunctions S I M} {ι : Type*}
    (D : Y₀.ExtendedMorseComplex Y₁ ι)
    (p : criticalPoints I (Y₀.tube D.η₀ D.κ₀ ∩ Y₁.tube D.η₁ D.κ₁)
      (D.perturbation - Y₁.tubeMorseFunction D.pole₁)) :
    p.1 ∉ closure Y₀.carrier \ Y₀.carrier :=
  Set.disjoint_left.1 (tube_disjoint_boundary Y₀ D.pos.1.le) p.2.1.1

/-- Characterisation (Lemma 4.6.3): the Morse differential `d p = Σ_q ⟨m₁ p, q⟩ q` of
`hom_{Mor(X)}(U₀, U₁)` satisfies `d ∘ d = 0`. Catches a complex without `m₁ ∘ m₁ = 0`.
Catalogue: rt-con-morse-a∞-category-mor. -/
theorem MorseComplex.differential_comp_self {U₀ U₁ : OpenWithDefiningFunction S I M}
    {P : OpenWithDefiningFunction.MorsePair U₀ U₁} (C : OpenWithDefiningFunction.MorseComplex P) :
    Finsupp.linearCombination ℤ C.μ₁ ∘ₗ Finsupp.linearCombination ℤ C.μ₁ = 0 :=
  linearCombination_comp_self C.μ₁ C.μ₁_comp_μ₁

/-- Characterisation (as Lemma 4.6.3, §7.2): the Morse differential of `hom_M(Y₀, Y₁)` satisfies
`d ∘ d = 0`. Catches a complex without `m₁ ∘ m₁ = 0`.
Catalogue: rt-def-morse-complex-morphisms-extended-m. -/
theorem ExtendedMorseComplex.differential_comp_self
    {Y₀ Y₁ : SubmanifoldWithDefiningFunctions S I M} {ι : Type*}
    (D : Y₀.ExtendedMorseComplex Y₁ ι) :
    Finsupp.linearCombination ℤ D.μ₁ ∘ₗ Finsupp.linearCombination ℤ D.μ₁ = 0 :=
  linearCombination_comp_self D.μ₁ D.μ₁_comp_μ₁

/-- Characterisation: every critical point of `F = f̃₀ - f₁` on the closure of `T₀ ∩ T₁` is a
generator, since `∇F` does not vanish along the ends and the sides. Catches a gradient that may
vanish on the boundary, and a function `F` that need not be smooth there.
Catalogue: rt-def-morse-complex-morphisms-extended-m. -/
theorem ExtendedMorseComplex.mem_criticalPoints_of_mfderiv_eq_zero
    {Y₀ Y₁ : SubmanifoldWithDefiningFunctions S I M} {ι : Type*}
    (D : Y₀.ExtendedMorseComplex Y₁ ι) {x : M}
    (hx : x ∈ closure (Y₀.tube D.η₀ D.κ₀ ∩ Y₁.tube D.η₁ D.κ₁))
    (h : mfderiv I 𝓘(ℝ, ℝ) (D.perturbation - Y₁.tubeMorseFunction D.pole₁) x = 0) :
    x ∈ criticalPoints I (Y₀.tube D.η₀ D.κ₀ ∩ Y₁.tube D.η₁ D.κ₁)
      (D.perturbation - Y₁.tubeMorseFunction D.pole₁) := by
  obtain ⟨w, hw, -, hb⟩ := D.gradient
  have h0 : w x = 0 := by
    by_contra hne
    have h1 := hw x hx (w x)
    rw [h] at h1
    exact (D.metric.pos x (w x) hne).ne' (h1.trans rfl)
  obtain ⟨b1, b2, b3, b4⟩ := hb x hx
  simp only [h0, map_zero] at b1 b2 b3 b4
  have hC : IsClosed {y | D.η₀ ≤ Y₀.boundaryDefiningFunction y ∧
      Y₀.closureDefiningFunction y ≤ D.κ₀ ∧ D.η₁ ≤ Y₁.boundaryDefiningFunction y ∧
        Y₁.closureDefiningFunction y ≤ D.κ₁} :=
    (isClosed_le continuous_const Y₀.continuous_boundaryDefiningFunction).inter
      ((isClosed_le Y₀.continuous_closureDefiningFunction continuous_const).inter
        ((isClosed_le continuous_const Y₁.continuous_boundaryDefiningFunction).inter
          (isClosed_le Y₁.continuous_closureDefiningFunction continuous_const)))
  obtain ⟨c1, c2, c3, c4⟩ := (hC.closure_subset_iff
    (s := Y₀.tube D.η₀ D.κ₀ ∩ Y₁.tube D.η₁ D.κ₁)).2 (fun y hy =>
      ⟨hy.1.1.le, hy.1.2.le, hy.2.1.le, hy.2.2.le⟩) hx
  refine ⟨⟨⟨c1.lt_of_ne fun e => ?_, c2.lt_of_ne fun e => ?_⟩, ⟨c3.lt_of_ne fun e => ?_,
    c4.lt_of_ne fun e => ?_⟩⟩, (D.contMDiffAt_perturbation x hx).mdifferentiableAt (by simp), h⟩
  exacts [lt_irrefl (0 : ℝ) (b1 e.symm), lt_irrefl (0 : ℝ) (b2 e), lt_irrefl (0 : ℝ) (b3 e.symm),
    lt_irrefl (0 : ℝ) (b4 e)]

/-- Characterisation: between open subsets the local system `ω_{T₀/Y₀}⁻¹ ⊗ ω_{T₁/Y₁}` is trivial, as
the fibres of both tubes are points. Catches arbitrary coefficients.
Catalogue: rt-def-morse-complex-morphisms-extended-m. -/
theorem ExtendedMorseComplex.twist_eq_one
    {Y₀ Y₁ : SubmanifoldWithDefiningFunctions S I M} (h₀ : IsOpen Y₀.carrier)
    (h₁ : IsOpen Y₁.carrier) {ι : Type*} (D : Y₀.ExtendedMorseComplex Y₁ ι) {i j : ι} {x : M}
    (hx : x ∈ Y₀.tube D.η₀ D.κ₀ ∩ Y₁.tube D.η₁ D.κ₁ ∩ D.twist.O i ∩ D.twist.O j) :
    D.twist.s i j x = 1 := by
  obtain ⟨s₀, s₁, hs₀, hs₁, h⟩ := D.isRelativeOrientation
  rw [h i j x hx, hs₀.eq_one_of_isOpen h₀ inter_subset_left hx,
    hs₁.eq_one_of_isOpen h₁ inter_subset_right hx, mul_one]

end Objects

section OpenDG

variable {S : AnalyticManifoldSetSystem.{u}} {E : Type u} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type u} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I ω M]
  [Category.{v} (OpenWithDefiningFunction S I M)]
  [Preadditive (OpenWithDefiningFunction S I M)] [Linear ℝ (OpenWithDefiningFunction S I M)]
  [DGCategory ℝ (OpenWithDefiningFunction S I M)]

/-- Degenerate: if `U₀ ∩ U₁ = ∅` every homogeneous morphism `U₀ ⟶ U₁` of `Open(X)` is `0`.
Catches a `DGStructure` whose hom spaces are not the relative forms on `Ū₀ ∩ U₁`.
Catalogue: rt-def-dg-category-open. -/
theorem openHom_eq_zero_of_inter_eq_empty
    (D : OpenWithDefiningFunction.DGStructure (S := S) (I := I) (M := M))
    {U₀ U₁ : OpenWithDefiningFunction S I M}
    (h : U₀.carrier ∩ U₁.carrier = ∅) {k : ℕ} {f : U₀ ⟶ U₁}
    (hf : f ∈ DGCategory.homDeg U₀ U₁ k) : f = 0 := by
  have h0 : D.ι U₀ U₁ k ⟨f, hf⟩ = 0 := by
    apply Subtype.ext
    funext x
    exact relativeDeRhamForms_le I _ _ k (D.ι U₀ U₁ k ⟨f, hf⟩).2 x (by simp [h])
  simpa using congrArg Subtype.val ((D.ι U₀ U₁ k).map_eq_zero_iff.1 h0)

/-- Non-degeneracy: the identity of a nonempty `U` in `Open(X)` is not `0` (it is the form `1`).
Catches the identity normalised to the zero form.
Catalogue: rt-def-dg-category-open. -/
theorem openId_ne_zero (D : OpenWithDefiningFunction.DGStructure (S := S) (I := I) (M := M))
    {U : OpenWithDefiningFunction S I M} (hU : U.carrier.Nonempty) :
    (𝟙 U : U ⟶ U) ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := hU
  have h1 := congrFun (D.ι_id U) x
  have h2 : (⟨𝟙 U, DGCategory.id_mem U⟩ : DGCategory.homDeg U U 0) = 0 := Subtype.ext h
  rw [h2, map_zero] at h1
  have h3 := congrArg (fun φ : E [⋀^Fin 0]→L[ℝ] ℝ => φ Fin.elim0) h1
  simp [Set.indicator_of_mem hx] at h3

end OpenDG

section ExtModel

open TopologicalSpace (Opens)

namespace ExtModel

/-- The standard metric on `ℝ` (Mathlib's, smoothness lowered from `ω` to `∞`). -/
def stdMetric :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ (fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x) :=
  { riemannianMetricVectorSpace ℝ with
    contMDiff := (riemannianMetricVectorSpace ℝ).contMDiff.of_le le_top }

/-- The standard metric on `ℝ` is multiplication. -/
theorem stdMetric_inner (x a b : ℝ) : stdMetric.inner x a b = a * b := by
  show inner ℝ a b = a * b
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- `(ℝ, m, 0)` for `m > 0` smooth is an object of `Sub(ℝ)` (`∂ℝ = ∅`, `closure ℝ = ℝ`). -/
def subUniv (m : ℝ → ℝ) (hpos : ∀ x, 0 < m x) (hm : ContDiff ℝ ∞ m) :
    SubmanifoldWithDefiningFunctions allSets 𝓘(ℝ, ℝ) ℝ where
  carrier := univ
  isSubmanifold := ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, 𝓘(ℝ, ℝ),
    inferInstance, inferInstanceAs (ChartedSpace ℝ (⟨univ, isOpen_univ⟩ : Opens ℝ)),
    inferInstanceAs (IsManifold 𝓘(ℝ, ℝ) ∞ (⟨univ, isOpen_univ⟩ : Opens ℝ)),
    IsSmoothEmbedding.of_opens ⟨univ, isOpen_univ⟩⟩
  mem_sets := trivial
  boundaryDefiningFunction := m
  closureDefiningFunction _ := 0
  isDefiningFunction_boundary := ⟨fun x => (hpos x).le, by ext x; simp [(hpos x).ne']⟩
  isDefiningFunction_closure := ⟨fun _ => le_rfl, by ext x; simp⟩
  continuous_boundaryDefiningFunction := hm.continuous
  continuous_closureDefiningFunction := continuous_const
  contMDiffOn_boundaryDefiningFunction := hm.contMDiff.contMDiffOn
  contMDiffOn_closureDefiningFunction := contMDiffOn_const
  graph_boundaryDefiningFunction_mem_sets := trivial
  graph_closureDefiningFunction_mem_sets := trivial

/-- The object `(ℝ, 1, 0)` of `Sub(ℝ)`. -/
def subUnivOne : SubmanifoldWithDefiningFunctions allSets 𝓘(ℝ, ℝ) ℝ :=
  subUniv (fun _ => 1) (fun _ => one_pos) contDiff_const

/-- The Morse function `x²/2 - x³/3` on `ℝ`. -/
def cub (x : ℝ) : ℝ := x ^ 2 / 2 - x ^ 3 / 3

/-- Its gradient `x - x²` for the standard metric. -/
def cubGrad (x : ℝ) : ℝ := x - x ^ 2

/-- Helper for the `cub` models. -/
theorem hasDerivAt_cub (x : ℝ) : HasDerivAt cub (cubGrad x) x := by
  have h := ((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 3 x).div_const 3)
  exact h.congr_deriv (by simp only [cubGrad]; push_cast; ring)

/-- Helper for the `cub` models. -/
theorem contDiff_cub : ContDiff ℝ ∞ cub :=
  ((contDiff_id.pow 2).div_const 2).sub ((contDiff_id.pow 3).div_const 3)

/-- Helper for the `cub` models. -/
theorem continuous_cub : Continuous cub := contDiff_cub.continuous

/-- Helper for the `cub` models. -/
theorem mfderiv_cub (x w : ℝ) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) cub x w = cubGrad x * w := by
  rw [mfderiv_eq_fderiv]
  change (fderiv ℝ cub x : ℝ →L[ℝ] ℝ) w = _
  rw [(hasDerivAt_cub x).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, mul_comm]

/-- Helper for the `cub` models. -/
theorem eq_zero_or_one_of_mfderiv_cub {x : ℝ} (h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) cub x = 0) :
    x = 0 ∨ x = 1 := by
  have h1 : cubGrad x * 1 = 0 := by rw [← mfderiv_cub, h]; rfl
  have : x * (1 - x) = 0 := by simp only [cubGrad] at h1; linarith
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- Helper for the `cub` models. -/
theorem mfderiv_cub_eq_zero {x : ℝ} (h : x = 0 ∨ x = 1) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) cub x = 0 := by
  refine ContinuousLinearMap.ext fun w => (mfderiv_cub x w).trans ?_
  rcases h with rfl | rfl <;> norm_num [cubGrad] <;> exact zero_mul (M₀ := ℝ) w

/-- The chart Hessian of `cub` at `p` is `(1 - 2p) v w`. -/
theorem hessian_cub_apply (p v w : ℝ) :
    fderiv ℝ (fderiv ℝ (cub ∘ (extChartAt 𝓘(ℝ, ℝ) p).symm)) (extChartAt 𝓘(ℝ, ℝ) p p) v w =
      (1 - 2 * p) * v * w := by
  have hD : fderiv ℝ (cub ∘ (extChartAt 𝓘(ℝ, ℝ) p).symm) =
      fun x => cubGrad x • (1 : ℝ →L[ℝ] ℝ) := by
    funext x
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      Function.comp_id, (hasDerivAt_cub x).hasFDerivAt.fderiv]
    ext
    simp
  have hg : HasDerivAt cubGrad (1 - 2 * p) p := by
    have := (hasDerivAt_id p).sub (hasDerivAt_pow 2 p)
    exact this.congr_deriv (by norm_num)
  have h2 := (hg.smul_const (1 : ℝ →L[ℝ] ℝ)).hasFDerivAt
  rw [hD, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id, h2.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]
  ring

/-- Helper for the `cub` models. -/
theorem morseIndex_cub_zero : morseIndex 𝓘(ℝ, ℝ) cub 0 = 0 := by
  have hS : {n | ∃ V : Submodule ℝ ℝ, Module.finrank ℝ V = n ∧
      ∀ v ∈ V, v ≠ 0 → secondDerivInChart 𝓘(ℝ, ℝ) cub 0 v v < 0} = {0} := by
    ext n
    constructor
    · rintro ⟨V, rfl, hV⟩
      have : V = ⊥ := (Submodule.eq_bot_iff V).2 fun v hv => by
        by_contra h
        have := hV v hv h
        rw [secondDerivInChart, hessian_cub_apply] at this
        nlinarith [sq_nonneg v]
      subst this
      simp
    · rintro rfl
      exact ⟨⊥, finrank_bot ℝ ℝ, fun v hv h => (h ((Submodule.mem_bot ℝ).1 hv)).elim⟩
  rw [morseIndex, hS, csSup_singleton]

/-- Helper for the `cub` models. -/
theorem morseIndex_cub_one : morseIndex 𝓘(ℝ, ℝ) cub 1 = 1 := by
  have h : IsGreatest {n | ∃ V : Submodule ℝ ℝ, Module.finrank ℝ V = n ∧
      ∀ v ∈ V, v ≠ 0 → secondDerivInChart 𝓘(ℝ, ℝ) cub 1 v v < 0} 1 := by
    refine ⟨⟨⊤, by rw [finrank_top, Module.finrank_self], fun v _ hv => ?_⟩, ?_⟩
    · rw [secondDerivInChart, hessian_cub_apply]
      have := sq_pos_of_ne_zero hv
      nlinarith
    · rintro n ⟨V, rfl, -⟩
      exact (Submodule.finrank_le V).trans (Module.finrank_self ℝ).le
  exact h.csSup_eq

/-- Helper for the `cub` models. -/
theorem lipschitzOnWith_cubGrad :
    LipschitzOnWith (Real.toNNReal 4) cubGrad (Icc (-1 / 2) (3 / 2)) := by
  refine LipschitzOnWith.of_dist_le' fun x hx y hy => ?_
  rw [Real.dist_eq, Real.dist_eq]
  have : cubGrad x - cubGrad y = (x - y) * (1 - x - y) := by simp only [cubGrad]; ring
  rw [this, abs_mul]
  have h4 : |1 - x - y| ≤ 4 :=
    abs_le.2 ⟨by linarith [hx.1, hx.2, hy.1, hy.2], by linarith [hx.1, hx.2, hy.1, hy.2]⟩
  nlinarith [abs_nonneg (x - y)]

/-- The logistic curve `(1 + e^{-t})⁻¹`, the flow line of `x - x²` from `0` to `1`. -/
def logistic (t : ℝ) : ℝ := (1 + Real.exp (-t))⁻¹

/-- Helper for the `cub` models. -/
theorem logistic_mem (t : ℝ) : logistic t ∈ Ioo (0 : ℝ) 1 := by
  have he := Real.exp_pos (-t)
  refine ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- Helper for the `cub` models. -/
theorem hasDerivAt_logistic (t : ℝ) : HasDerivAt logistic (cubGrad (logistic t)) t := by
  have hpos : 0 < 1 + Real.exp (-t) := by linarith [Real.exp_pos (-t)]
  have h := (((hasDerivAt_neg t).exp).const_add 1).inv hpos.ne'
  refine h.congr_deriv ?_
  simp only [cubGrad, logistic]
  field_simp
  try ring

/-- Helper for the `cub` models. -/
theorem logistic_zero : logistic 0 = 1 / 2 := by
  simp only [logistic, neg_zero, Real.exp_zero]
  norm_num

/-- Helper for the `cub` models. -/
theorem tendsto_logistic_atBot : Tendsto logistic atBot (𝓝 0) := by
  have : Tendsto (fun t : ℝ => 1 + Real.exp (-t)) atBot atTop :=
    tendsto_atTop_add_const_left _ 1 (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
  exact this.inv_tendsto_atTop

/-- Helper for the `cub` models. -/
theorem tendsto_logistic_atTop : Tendsto logistic atTop (𝓝 1) := by
  have := (Real.tendsto_exp_neg_atTop_nhds_zero.const_add 1).inv₀ (by norm_num)
  rw [add_zero, inv_one] at this
  exact this

/-- The flow line `y eᵗ / (1 - y + y eᵗ)` of `x - x²` through `y` at time `0`. -/
def flowCurve (y t : ℝ) : ℝ := y * Real.exp t / (1 - y + y * Real.exp t)

/-- Helper for the `cub` models. -/
theorem hasDerivAt_flowCurve {y t : ℝ} (hD : 1 - y + y * Real.exp t ≠ 0) :
    HasDerivAt (flowCurve y) (cubGrad (flowCurve y t)) t := by
  have h := ((Real.hasDerivAt_exp t).const_mul y).div
    (((Real.hasDerivAt_exp t).const_mul y).const_add (1 - y)) hD
  refine h.congr_deriv ?_
  simp only [cubGrad, flowCurve]
  field_simp

/-- Helper for the `cub` models. -/
theorem isMIntegralCurveOn_of_hasDerivAt {γ : ℝ → ℝ} {s : Set ℝ}
    (h : ∀ t ∈ s, HasDerivAt γ (cubGrad (γ t)) t) :
    IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ)) γ (fun x : ℝ => (cubGrad x : ℝ)) s := by
  refine fun t ht => (hasMFDerivAt_iff_hasFDerivAt.2 ?_).hasMFDerivWithinAt
  have he : (1 : ℝ →L[ℝ] ℝ).smulRight (cubGrad (γ t)) =
      ContinuousLinearMap.toSpanSingleton ℝ (cubGrad (γ t)) := by
    ext
    simp
  exact he ▸ (h t ht).hasFDerivAt

/-- Helper for the `cub` models. -/
theorem hasDerivWithinAt_of_isMIntegralCurveOn {γ : ℝ → ℝ} {s : Set ℝ}
    (h : IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ)) γ (fun x : ℝ => (cubGrad x : ℝ)) s) {t : ℝ}
    (ht : t ∈ s) : HasDerivWithinAt γ (cubGrad (γ t)) s t := by
  have h1 := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (h t ht)
  have he : (1 : ℝ →L[ℝ] ℝ).smulRight (cubGrad (γ t)) =
      ContinuousLinearMap.toSpanSingleton ℝ (cubGrad (γ t)) := by
    ext
    simp
  change HasFDerivWithinAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight (cubGrad (γ t))) s t at h1
  rw [he] at h1
  exact h1

/-- Every `y < 1` flows out of `0`: the unstable manifold of `0` contains `(-∞, 1)`. -/
theorem Iio_one_subset_unstable :
    Iio 1 ⊆ flowLimitSet 𝓘(ℝ, ℝ) (fun x : ℝ => (cubGrad x : ℝ)) 0 atBot (Iic 0) := by
  intro y hy
  have hD : ∀ t ∈ Iic (0 : ℝ), 0 < 1 - y + y * Real.exp t := by
    intro t ht
    have he := Real.exp_pos t
    have he1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 ht
    have hy : y < 1 := hy
    rcases le_or_gt 0 y with h | h <;> nlinarith
  refine ⟨flowCurve y, isMIntegralCurveOn_of_hasDerivAt fun t ht =>
    hasDerivAt_flowCurve (hD t ht).ne', by simp [flowCurve], ?_⟩
  have hy : (1 : ℝ) - y ≠ 0 := by linarith [show y < 1 from hy]
  have h := ((Real.tendsto_exp_atBot.const_mul y).div
    ((Real.tendsto_exp_atBot.const_mul y).const_add (1 - y)) (by simpa using hy))
  have h0 : y * 0 / (1 - y + y * 0) = 0 := by simp
  rw [h0] at h
  exact h

/-- Every `y > 0` flows into `1`: the stable manifold of `1` contains `(0, ∞)`. -/
theorem Ioi_zero_subset_stable :
    Ioi 0 ⊆ flowLimitSet 𝓘(ℝ, ℝ) (fun x : ℝ => (cubGrad x : ℝ)) 1 atTop (Ici 0) := by
  intro y hy
  have hy : 0 < y := hy
  have hD : ∀ t ∈ Ici (0 : ℝ), 0 < 1 - y + y * Real.exp t := by
    intro t ht
    have he1 : 1 ≤ Real.exp t := Real.one_le_exp ht
    nlinarith
  refine ⟨flowCurve y, isMIntegralCurveOn_of_hasDerivAt fun t ht =>
    hasDerivAt_flowCurve (hD t ht).ne', by simp [flowCurve], ?_⟩
  have h1 : Tendsto (fun t : ℝ => (1 - y) * Real.exp (-t) + y) atTop (𝓝 ((1 - y) * 0 + y)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (1 - y)).add_const y
  have h := (tendsto_const_nhds (x := y)).div h1 (by simpa using hy.ne')
  rw [mul_zero, zero_add, div_self hy.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have := hD t ht
  show y / ((1 - y) * Real.exp (-t) + y) = y * Real.exp t / (1 - y + y * Real.exp t)
  rw [Real.exp_neg, show (1 - y) * (Real.exp t)⁻¹ + y = (1 - y + y * Real.exp t) / Real.exp t by
    field_simp; try ring, div_div_eq_mul_div]

/-- Helper for the `cub` models. -/
theorem monotoneOn_cub_comp {γ : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (h : IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ)) γ (fun x : ℝ => (cubGrad x : ℝ)) s) :
    MonotoneOn (cub ∘ γ) s := by
  have hd := fun t (ht : t ∈ s) => hasDerivWithinAt_of_isMIntegralCurveOn h ht
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => cubGrad (γ t) * cubGrad (γ t)) hs
    (continuous_cub.comp_continuousOn fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hasDerivAt_cub (γ t)).comp_hasDerivWithinAt t
      ((hd t (interior_subset ht)).mono interior_subset)) fun t _ => mul_self_nonneg _

/-- The stable manifold of the minimum `0` is `{0}`. -/
theorem eq_zero_of_mem_stable {y : ℝ}
    (hy : y ∈ flowLimitSet 𝓘(ℝ, ℝ) (fun x : ℝ => (cubGrad x : ℝ)) 0 atTop (Ici 0)) : y = 0 := by
  obtain ⟨γ, hγ, rfl, hlim⟩ := hy
  have hcont : ContinuousOn γ (Ici 0) := fun t ht =>
    (hasDerivWithinAt_of_isMIntegralCurveOn hγ ht).continuousWithinAt
  have hmono := monotoneOn_cub_comp (convex_Ici 0) hγ
  have hle : ∀ t ∈ Ici (0 : ℝ), cub (γ t) ≤ 0 := by
    intro t ht
    have hl : Tendsto (cub ∘ γ) atTop (𝓝 (cub 0)) := (continuous_cub.tendsto 0).comp hlim
    have h0 : cub 0 = 0 := by simp [cub]
    rw [← h0]
    refine ge_of_tendsto hl ?_
    filter_upwards [eventually_ge_atTop t] with u hu
    exact hmono ht (mem_Ici.2 (le_trans ht hu)) hu
  have himg : γ '' Ici 0 ⊆ Iio (1 / 2) ∪ Ioi 1 := by
    rintro _ ⟨t, ht, rfl⟩
    have h := hle t ht
    simp only [cub] at h
    by_contra hc
    simp only [mem_union, mem_Iio, mem_Ioi, not_or, not_lt] at hc
    nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < γ t) (by linarith : (0 : ℝ) < γ t))
      (by linarith : (0 : ℝ) < 3 - 2 * γ t)]
  have hdisj : Disjoint (Iio (1 / 2 : ℝ)) (Ioi 1) :=
    Set.disjoint_left.2 fun x h1 h2 => by simp only [mem_Iio, mem_Ioi] at h1 h2; linarith
  rcases (isPreconnected_Ici.image γ hcont).subset_or_subset isOpen_Iio isOpen_Ioi hdisj himg
    with h | h
  · have h1 : γ 0 < 1 / 2 := h ⟨0, (mem_Ici.2 le_rfl), rfl⟩
    have h2 := hle 0 (mem_Ici.2 le_rfl)
    simp only [cub] at h2
    by_contra hne
    nlinarith [mul_pos (sq_pos_of_ne_zero hne) (by linarith : (0 : ℝ) < 3 - 2 * γ 0)]
  · exfalso
    have : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim (eventually_atTop.2 ⟨0, fun t ht =>
      (h ⟨t, mem_Ici.2 ht, rfl⟩ : (1 : ℝ) < γ t).le⟩)
    linarith

/-- The unstable manifold of the maximum `1` is `{1}`. -/
theorem eq_one_of_mem_unstable {y : ℝ}
    (hy : y ∈ flowLimitSet 𝓘(ℝ, ℝ) (fun x : ℝ => (cubGrad x : ℝ)) 1 atBot (Iic 0)) : y = 1 := by
  obtain ⟨γ, hγ, rfl, hlim⟩ := hy
  have hcont : ContinuousOn γ (Iic 0) := fun t ht =>
    (hasDerivWithinAt_of_isMIntegralCurveOn hγ ht).continuousWithinAt
  have hmono := monotoneOn_cub_comp (convex_Iic 0) hγ
  have hge : ∀ t ∈ Iic (0 : ℝ), 1 / 6 ≤ cub (γ t) := by
    intro t ht
    have hl : Tendsto (cub ∘ γ) atBot (𝓝 (cub 1)) := (continuous_cub.tendsto 1).comp hlim
    have h1 : cub 1 = 1 / 6 := by norm_num [cub]
    rw [← h1]
    refine le_of_tendsto hl ?_
    filter_upwards [eventually_le_atBot t] with u hu
    exact hmono (mem_Iic.2 (le_trans hu ht)) ht hu
  have himg : γ '' Iic 0 ⊆ Iio 0 ∪ Ioi (1 / 2) := by
    rintro _ ⟨t, ht, rfl⟩
    have h := hge t ht
    simp only [cub] at h
    by_contra hc
    simp only [mem_union, mem_Iio, mem_Ioi, not_or, not_lt] at hc
    nlinarith [mul_nonneg (mul_nonneg hc.1 hc.1) (by linarith : (0 : ℝ) ≤ 1 - γ t)]
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi (1 / 2)) :=
    Set.disjoint_left.2 fun x h1 h2 => by simp only [mem_Iio, mem_Ioi] at h1 h2; linarith
  rcases (isPreconnected_Iic.image γ hcont).subset_or_subset isOpen_Iio isOpen_Ioi hdisj himg
    with h | h
  · exfalso
    have : (1 : ℝ) ≤ 0 := le_of_tendsto hlim (eventually_atBot.2 ⟨0, fun t ht =>
      (h ⟨t, mem_Iic.2 ht, rfl⟩ : γ t < 0).le⟩)
    linarith
  · have h1 : 1 / 2 < γ 0 := h ⟨0, mem_Iic.2 le_rfl, rfl⟩
    have h2 := hge 0 (mem_Iic.2 le_rfl)
    simp only [cub] at h2
    have h3 : (γ 0 - 1) ^ 2 * (2 * γ 0 + 1) ≤ 0 := by nlinarith
    have h4 : (γ 0 - 1) ^ 2 ≤ 0 := by
      by_contra hc
      have hc := not_le.1 hc
      nlinarith [mul_pos hc (by linarith : (0 : ℝ) < 2 * γ 0 + 1)]
    nlinarith [sq_nonneg (γ 0 - 1)]

/-- Helper for the `cub` models. -/
theorem span_chartTangentCone_eq_top {A : Set ℝ} {y : ℝ} (h : A ∈ 𝓝 y) :
    Submodule.span ℝ (chartTangentCone 𝓘(ℝ, ℝ) A y) = ⊤ := by
  have : chartTangentCone 𝓘(ℝ, ℝ) A y = univ := by
    simp only [chartTangentCone, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, PartialEquiv.refl_target, preimage_id, inter_univ, id]
    exact tangentConeAt_of_mem_nhds h
  rw [this, Submodule.span_univ]

/-- `(cub, ∇cub = x - x²)` is Morse–Smale on any `K`: both critical points are
nondegenerate,
`W⁺(0) ⊇ (-∞, 1)`, `W⁺(1) = {1}`, `W⁻(0) = {0}`, `W⁻(1) ⊇ (0, ∞)`, so at every common point one
of the two is open. -/
theorem isMorseSmaleOn_cub (K : Set ℝ) :
    IsMorseSmaleOn 𝓘(ℝ, ℝ) K cub (fun x : ℝ => (cubGrad x : ℝ)) := by
  refine ⟨fun p _ hp a b hab => ?_, ?_⟩
  · have h := DFunLike.congr_fun hab 1
    rw [hessian_cub_apply, hessian_cub_apply] at h
    rcases eq_zero_or_one_of_mfderiv_cub hp with rfl | rfl <;> linarith
  · intro p _ q _ hp hq y _ hyu hys
    rcases eq_zero_or_one_of_mfderiv_cub hp with rfl | rfl <;>
      rcases eq_zero_or_one_of_mfderiv_cub hq with rfl | rfl
    · rw [eq_zero_of_mem_stable hys] at hyu ⊢
      rw [span_chartTangentCone_eq_top (mem_of_superset (Iio_mem_nhds zero_lt_one)
        Iio_one_subset_unstable), top_sup_eq]
    · rcases lt_or_ge y 1 with h | h
      · rw [span_chartTangentCone_eq_top (mem_of_superset (Iio_mem_nhds h)
          Iio_one_subset_unstable), top_sup_eq]
      · rw [span_chartTangentCone_eq_top (mem_of_superset (Ioi_mem_nhds (by linarith : (0 : ℝ) < y))
          Ioi_zero_subset_stable), sup_top_eq]
    · have := eq_zero_of_mem_stable hys
      have := eq_one_of_mem_unstable hyu
      linarith
    · rw [eq_one_of_mem_unstable hyu] at hys ⊢
      rw [span_chartTangentCone_eq_top (mem_of_superset (Ioi_mem_nhds zero_lt_one)
        Ioi_zero_subset_stable), sup_top_eq]

/-- Helper for the `cub` models. -/
theorem isGradientTrajectoryOn_of_hasDerivAt {γ : ℝ → ℝ} (h : ∀ t, HasDerivAt γ (cubGrad (γ t)) t) :
    IsGradientTrajectoryOn 𝓘(ℝ, ℝ) stdMetric cub γ univ := by
  intro t _
  refine ⟨(mdifferentiableAt_iff_differentiableAt.2 (h t).differentiableAt).mdifferentiableWithinAt,
    mdifferentiableAt_iff_differentiableAt.2 (hasDerivAt_cub _).differentiableAt, fun w => ?_⟩
  have hf : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ univ t = fderiv ℝ γ t := by
    rw [mfderivWithin_univ, mfderiv_eq_fderiv]
  have hv : (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ univ t (1 : ℝ) : ℝ) = cubGrad (γ t) := by
    rw [hf]
    change (fderiv ℝ γ t : ℝ →L[ℝ] ℝ) (1 : ℝ) = cubGrad (γ t)
    rw [(h t).hasFDerivAt.fderiv]
    simp
  exact (congrArg (fun v : ℝ => stdMetric.inner (γ t) v w) hv).trans
    ((stdMetric_inner _ _ _).trans (mfderiv_cub _ _).symm)

/-- Helper for the `cub` models. -/
theorem hasDerivAt_of_isGradientTrajectoryOn {γ : ℝ → ℝ}
    (h : IsGradientTrajectoryOn 𝓘(ℝ, ℝ) stdMetric cub γ univ) (t : ℝ) :
    HasDerivAt γ (cubGrad (γ t)) t := by
  obtain ⟨hd, -, hi⟩ := h t trivial
  have hd' : DifferentiableAt ℝ γ t :=
    mdifferentiableAt_iff_differentiableAt.1 (mdifferentiableWithinAt_univ.1 hd)
  have h1 := (stdMetric_inner (γ t) _ (1 : ℝ)).symm.trans ((hi (1 : ℝ)).trans
    (mfderiv_cub (γ t) (1 : ℝ)))
  rw [mul_one] at h1
  have h5 := (mul_one (M := ℝ) _).symm.trans h1
  have hf : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ univ t = fderiv ℝ γ t := by
    rw [mfderivWithin_univ, mfderiv_eq_fderiv]
  have h2 : deriv γ t = cubGrad (γ t) := by
    show (fderiv ℝ γ t : ℝ →L[ℝ] ℝ) 1 = _
    rw [← hf]
    exact h5
  exact h2 ▸ hd'.hasDerivAt

/-- A flow line of `x - x²` from `0` to `1` is a time shift of the logistic curve. -/
theorem exists_shift_logistic {γ : ℝ → ℝ} (h : ∀ t, HasDerivAt γ (cubGrad (γ t)) t)
    (h0 : Tendsto γ atBot (𝓝 0)) (h1 : Tendsto γ atTop (𝓝 1)) :
    ∃ s : ℝ, ∀ t, γ t = logistic (t + s) := by
  have hmono : Monotone (cub ∘ γ) := monotone_of_hasDerivAt_nonneg
    (f' := fun t => cubGrad (γ t) * cubGrad (γ t))
    (fun t => (hasDerivAt_cub (γ t)).comp t (h t)) fun t => mul_self_nonneg _
  have hmem : ∀ t, γ t ∈ Icc (-1 / 2 : ℝ) (3 / 2) := by
    intro t
    have hlo : cub 0 ≤ cub (γ t) :=
      hmono.le_of_tendsto ((continuous_cub.tendsto 0).comp h0) t
    have hhi : cub (γ t) ≤ cub 1 :=
      hmono.ge_of_tendsto ((continuous_cub.tendsto 1).comp h1) t
    simp only [cub] at hlo hhi
    constructor
    · by_contra hc
      have hc := not_le.1 hc
      nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < 1 - γ t)
        (by linarith : (0 : ℝ) < 1 - γ t))
        (by linarith : (0 : ℝ) < -(2 * γ t + 1))]
    · by_contra hc
      have hc := not_le.1 hc
      nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < γ t) (by linarith : (0 : ℝ) < γ t))
        (by linarith : (0 : ℝ) < 2 * γ t - 3)]
  have hcont : Continuous γ := continuous_iff_continuousAt.2 fun t => (h t).continuousAt
  obtain ⟨a, ha⟩ := (h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨b, hb⟩ := (h1.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  obtain ⟨t₀, ht₀⟩ := intermediate_value_univ a b hcont ⟨ha.le, hb.le⟩
  refine ⟨-t₀, fun t => congrFun (ODE_solution_unique_univ (v := fun _ => cubGrad)
    (s := fun _ => Icc (-1 / 2) (3 / 2)) (t₀ := t₀) (fun _ => lipschitzOnWith_cubGrad)
    (fun t => ⟨h t, hmem t⟩) (fun t => ⟨(hasDerivAt_logistic (t + -t₀)).comp_add_const t (-t₀),
      Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num)) (logistic_mem _)⟩)
    ?_) t⟩
  rw [ht₀, add_neg_cancel, logistic_zero]

/-- The basis `1` of a subspace `V = ⊤` of `ℝ`. -/
def topBasis (V : Submodule ℝ ℝ) (h : V = ⊤) : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V :=
  ((Module.Basis.singleton (Fin 1) ℝ).map (LinearEquiv.ofTop V h).symm).reindex
    (finCongr (by rw [h, finrank_top, Module.finrank_self]))

/-- Helper for `topBasis`. -/
theorem topBasis_apply (V : Submodule ℝ ℝ) (h : V = ⊤) (i : Fin (Module.finrank ℝ V)) :
    ((topBasis V h i : V) : ℝ) = 1 := by
  simp [topBasis]

/-- The orientation of a subspace of `ℝ` used by the models (that of `1` on `⊤`). -/
def realOrientation (V : Submodule ℝ ℝ) : Orientation ℝ V (Fin (Module.finrank ℝ V)) := by
  classical
  exact if h : V = ⊤ then (topBasis V h).orientation else (Module.finBasis ℝ V).orientation

/-- On `V = ⊤`, the family `(x)` has the sign of `x` for `realOrientation`. -/
theorem isOrientedBasis_realOrientation_top {V : Submodule ℝ ℝ} (h : V = ⊤) {x : ℝ} (hx : x ≠ 0) :
    IsOrientedBasis (realOrientation V) (fun _ : Fin 1 => x) (if 0 < x then 1 else -1) := by
  have hn : 1 = Module.finrank ℝ V := by rw [h, finrank_top, Module.finrank_self]
  have hfam : (fun _ : Fin (Module.finrank ℝ V) => (⟨x, h ▸ trivial⟩ : V)) =
      fun i => x • topBasis V h i := by
    funext i
    exact Subtype.ext (by simp [topBasis_apply])
  have hdet : (topBasis V h).det (fun _ => (⟨x, h ▸ trivial⟩ : V)) = x := by
    rw [hfam, AlternatingMap.map_smul_univ (c := fun _ => x), Module.Basis.det_self,
      Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← hn]
    simp
  unfold realOrientation
  rw [dif_pos h]
  refine ⟨hn, fun _ => h ▸ trivial, (topBasis V h).det, (topBasis V h).det_ne_zero, rfl, ?_⟩
  rw [hdet]
  rcases lt_or_gt_of_ne hx with hx | hx
  · exact Or.inr ⟨hx, if_neg (not_lt.2 hx.le)⟩
  · exact Or.inl ⟨hx, if_pos hx⟩

/-- On `V = ⊥`, the empty family has sign `1` for `realOrientation`. -/
theorem isOrientedBasis_realOrientation_bot {V : Submodule ℝ ℝ} (h : V = ⊥) (b : Fin 0 → ℝ) :
    IsOrientedBasis (realOrientation V) b 1 := by
  have hn : 0 = Module.finrank ℝ V := by rw [h, finrank_bot]
  have : IsEmpty (Fin (Module.finrank ℝ V)) := by rw [← hn]; infer_instance
  unfold realOrientation
  rw [dif_neg (by rw [h]; exact bot_ne_top)]
  refine ⟨hn, fun i => i.elim0, _, (Module.finBasis ℝ V).det_ne_zero, rfl, Or.inl ⟨?_, rfl⟩⟩
  rw [Module.Basis.det_isEmpty]
  simp

/-- A curve in `Tℝ = ℝ × ℝ` with continuous coordinates is continuous. -/
theorem continuous_tangentBundle_mk {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => (⟨f t, g t⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
  (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp (hf.prodMk hg)

/-- Limits in `Tℝ = ℝ × ℝ` are taken coordinatewise. -/
theorem tendsto_tangentBundle_mk {l : Filter ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun t => (⟨f t, g t⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) l (𝓝 ⟨a, b⟩) :=
  ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.tendsto (a, b)).comp
    (hf.prodMk_nhds hg)

/-- The fibre coordinate of a limit in `Tℝ`. -/
theorem tendsto_fiber_of_tendsto {l : Filter ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (h : Tendsto (fun t => (⟨f t, g t⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) l (𝓝 ⟨a, b⟩)) :
    Tendsto g l (𝓝 b) :=
  ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous).tendsto _).comp h

/-- The velocity of a curve in `ℝ`. -/
theorem mfderiv_apply_one_of_hasDerivAt {γ : ℝ → ℝ} {t v : ℝ} (h : HasDerivAt γ v t) :
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ t (1 : ℝ) : ℝ) = v := by
  rw [mfderiv_eq_fderiv]
  change (fderiv ℝ γ t : ℝ →L[ℝ] ℝ) 1 = v
  rw [h.hasFDerivAt.fderiv]
  simp

/-- The derivative of `F : ℝ → ℝ` at `x` as a manifold map. -/
theorem mfderiv_apply_of_hasDerivAt {F : ℝ → ℝ} {x F' : ℝ} (h : HasDerivAt F F' x) (w : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) F x w = F' * w := by
  rw [mfderiv_eq_fderiv]
  change (fderiv ℝ F x : ℝ →L[ℝ] ℝ) w = _
  rw [h.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]

/-- A curve with `γ' = F'(γ)` is a `∇F`-trajectory on `[0, ∞)`. -/
theorem isGradientTrajectoryOn_Ici {F F' : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (F' x) x)
    {γ : ℝ → ℝ} (h : ∀ t, HasDerivAt γ (F' (γ t)) t) :
    IsGradientTrajectoryOn 𝓘(ℝ, ℝ) stdMetric F γ (Ici 0) := by
  intro t ht
  refine ⟨(mdifferentiableAt_iff_differentiableAt.2 (h t).differentiableAt).mdifferentiableWithinAt,
    mdifferentiableAt_iff_differentiableAt.2 (hF _).differentiableAt, fun w => ?_⟩
  have hv : (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ (Ici 0) t (1 : ℝ) : ℝ) = F' (γ t) := by
    rw [mfderivWithin_eq_fderivWithin]
    change (fderivWithin ℝ γ (Ici 0) t : ℝ →L[ℝ] ℝ) 1 = _
    rw [(h t).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 t ht)]
    simp
  exact (congrArg (fun v : ℝ => stdMetric.inner (γ t) v w) hv).trans
    ((stdMetric_inner _ _ _).trans (mfderiv_apply_of_hasDerivAt (hF _) _).symm)

/-- A `∇F`-trajectory on `[0, ∞)` has `γ' = F'(γ)` there. -/
theorem hasDerivWithinAt_of_isGradientTrajectoryOn_Ici {F F' : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (F' x) x) {γ : ℝ → ℝ}
    (h : IsGradientTrajectoryOn 𝓘(ℝ, ℝ) stdMetric F γ (Ici 0)) {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt γ (F' (γ t)) (Ici 0) t := by
  obtain ⟨hd, -, hi⟩ := h t ht
  have hd' : DifferentiableWithinAt ℝ γ (Ici 0) t :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.1 hd
  have h1 := (stdMetric_inner (γ t) _ (1 : ℝ)).symm.trans ((hi (1 : ℝ)).trans
    (mfderiv_apply_of_hasDerivAt (hF (γ t)) (1 : ℝ)))
  have h2 : derivWithin γ (Ici 0) t = F' (γ t) := by
    have h3 : (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ (Ici 0) t (1 : ℝ) : ℝ) = F' (γ t) := by
      have h4 := mul_right_cancel₀ (M₀ := ℝ) one_ne_zero h1
      exact h4
    rw [mfderivWithin_eq_fderivWithin] at h3
    exact h3
  exact h2 ▸ hd'.hasDerivWithinAt

/-- An integral curve of `x - x²` from within-derivatives. -/
theorem isMIntegralCurveOn_of_hasDerivWithinAt {γ : ℝ → ℝ} {s : Set ℝ}
    (h : ∀ t ∈ s, HasDerivWithinAt γ (cubGrad (γ t)) s t) :
    IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ)) γ (fun x : ℝ => (cubGrad x : ℝ)) s := by
  refine fun t ht => hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 ?_
  have he : (1 : ℝ →L[ℝ] ℝ).smulRight (cubGrad (γ t)) =
      ContinuousLinearMap.toSpanSingleton ℝ (cubGrad (γ t)) := by
    ext
    simp
  exact he ▸ (h t ht).hasFDerivWithinAt

/-- `T_x W⁻ = 0` when the stable manifold lies in `{x}`. -/
theorem stableTangentSpace_eq_bot {W : Set ℝ} {F : ℝ → ℝ} {x : ℝ}
    (h : stableManifold 𝓘(ℝ, ℝ) stdMetric W F x ⊆ {x}) :
    stableTangentSpace 𝓘(ℝ, ℝ) stdMetric W F x x = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 fun v hv => ?_)
  simp only [chartTangentCone, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, PartialEquiv.refl_target, preimage_id, inter_univ, id] at hv
  have hacc : ¬ AccPt x (𝓟 (stableManifold 𝓘(ℝ, ℝ) stdMetric W F x)) := fun hA => by
    obtain ⟨y, ⟨-, hy⟩, hne⟩ := accPt_iff_nhds.1 hA univ univ_mem
    exact hne (h hy)
  have := tangentConeAt_subset_zero hacc hv
  simp only [Set.mem_zero] at this
  simp [this]

/-- `T_y W⁻_x = ℝ` when the stable manifold contains a segment from `y`. -/
theorem stableTangentSpace_eq_top {W : Set ℝ} {F : ℝ → ℝ} {x y z : ℝ} (hyz : y ≠ z)
    (h : segment ℝ y z ⊆ stableManifold 𝓘(ℝ, ℝ) stdMetric W F x) :
    stableTangentSpace 𝓘(ℝ, ℝ) stdMetric W F x y = ⊤ := by
  have hv : z - y ∈ chartTangentCone 𝓘(ℝ, ℝ) (stableManifold 𝓘(ℝ, ℝ) stdMetric W F x) y := by
    simp only [chartTangentCone, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, PartialEquiv.refl_target, preimage_id, inter_univ, id]
    exact mem_tangentConeAt_of_segment_subset h
  have hne : z - y ≠ 0 := sub_ne_zero.2 hyz.symm
  refine eq_top_iff.2 fun w _ => ?_
  have := Submodule.smul_mem _ (w / (z - y)) (Submodule.subset_span hv)
  rwa [smul_eq_mul, div_mul_cancel₀ _ hne] at this

/-- `T_y W⁻_x = ℝ` when the stable manifold is a neighbourhood of `y`. -/
theorem stableTangentSpace_eq_top_of_mem_nhds {W : Set ℝ} {F : ℝ → ℝ} {x y : ℝ}
    (h : stableManifold 𝓘(ℝ, ℝ) stdMetric W F x ∈ 𝓝 y) :
    stableTangentSpace 𝓘(ℝ, ℝ) stdMetric W F x y = ⊤ :=
  span_chartTangentCone_eq_top h

/-- The logistic curve is continuous. -/
theorem continuous_logistic : Continuous logistic :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_logistic t).continuousAt

/-- `logistic (log (y / (1 - y))) = y` on `(0, 1)`. -/
theorem logistic_log {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    logistic (Real.log (y / (1 - y))) = y := by
  have h1 : 0 < 1 - y := by linarith [hy.2]
  have hy0 : y ≠ 0 := hy.1.ne'
  simp only [logistic, Real.exp_neg, Real.exp_log (div_pos hy.1 h1), inv_div]
  rw [show 1 + (1 - y) / y = y⁻¹ by field_simp; ring, inv_inv]

/-- `cubGrad > 0` on `(0, 1)`. -/
theorem cubGrad_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < cubGrad x := by
  simp only [cubGrad]
  nlinarith [hx.1, hx.2]

/-- `(0, 1]` lies in the stable manifold of the maximum `1` of `cub`. -/
theorem Ioc_subset_stableManifold_cub {W : Set ℝ} (hW : Icc 0 1 ⊆ W) :
    Ioc 0 1 ⊆ stableManifold 𝓘(ℝ, ℝ) stdMetric W cub 1 := by
  intro y hy
  refine ⟨hW (Ioc_subset_Icc_self hy), ?_⟩
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · refine ⟨fun _ => 1, rfl, fun _ _ => hW (right_mem_Icc.2 zero_le_one),
      isGradientTrajectoryOn_Ici hasDerivAt_cub fun t => ?_, tendsto_const_nhds⟩
    exact (hasDerivAt_const t (1 : ℝ)).congr_deriv (by norm_num [cubGrad])
  · set s := Real.log (y / (1 - y))
    refine ⟨fun t => logistic (t + s), by simp [s, logistic_log ⟨hy.1, hy1⟩],
      fun t _ => hW (Ioo_subset_Icc_self (logistic_mem _)),
      isGradientTrajectoryOn_Ici hasDerivAt_cub fun t =>
        (hasDerivAt_logistic (t + s)).comp_add_const t s,
      tendsto_logistic_atTop.comp (tendsto_atTop_add_const_right _ s tendsto_id)⟩

/-- The stable manifold of the minimum `0` of `cub` is `{0}`. -/
theorem stableManifold_cub_zero_subset {W : Set ℝ} :
    stableManifold 𝓘(ℝ, ℝ) stdMetric W cub 0 ⊆ {0} := by
  rintro y ⟨-, γ, rfl, -, hg, hlim⟩
  exact eq_zero_of_mem_stable ⟨γ, isMIntegralCurveOn_of_hasDerivWithinAt fun t ht =>
    hasDerivWithinAt_of_isGradientTrajectoryOn_Ici hasDerivAt_cub hg ht, rfl, hlim⟩

/-- The negative spaces of `cub` at its critical points: `0` at `0`, `ℝ` at `1`. -/
theorem stableTangentSpace_cub {W : Set ℝ} (hW : Icc 0 1 ⊆ W) :
    stableTangentSpace 𝓘(ℝ, ℝ) stdMetric W cub 0 0 = ⊥ ∧
      stableTangentSpace 𝓘(ℝ, ℝ) stdMetric W cub 1 1 = ⊤ := by
  refine ⟨stableTangentSpace_eq_bot stableManifold_cub_zero_subset,
    stableTangentSpace_eq_top (z := 1 / 2) (by norm_num) ?_⟩
  rw [segment_symm, segment_eq_Icc (by norm_num)]
  exact (Icc_subset_Ioc_iff (by norm_num)).2 ⟨by norm_num, le_rfl⟩ |>.trans
    (Ioc_subset_stableManifold_cub hW)

/-- The sign of the logistic line of `cub` from `0` to `1` induced by `realOrientation`
is `1`. -/
theorem isInducedSign_cub {W : Set ℝ} (hW : Icc 0 1 ⊆ W) (s : ℝ) :
    IsInducedSign 𝓘(ℝ, ℝ) stdMetric W cub (p := 0) (q := 1) (realOrientation _)
      (realOrientation _) (fun t => logistic (t + s)) 1 := by
  obtain ⟨h0, h1⟩ := stableTangentSpace_cub hW
  have hd : ∀ t, HasDerivAt (fun t => logistic (t + s)) (cubGrad (logistic (t + s))) t :=
    fun t => (hasDerivAt_logistic (t + s)).comp_add_const t s
  refine ⟨0, fun _ _ => 1, fun i => i.elim0, fun _ => 1, 1, 1, fun t => ?_, fun t _ => ?_,
    fun _ => LinearIndependent.of_subsingleton (ι := Fin 1) (i := 0) one_ne_zero,
    fun _ => continuous_tangentBundle_mk
      (continuous_logistic.comp (continuous_id.add continuous_const)) continuous_const,
    fun i => i.elim0, fun _ => tendsto_tangentBundle_mk
      (tendsto_logistic_atTop.comp (tendsto_atTop_add_const_right _ s tendsto_id))
      tendsto_const_nhds, isOrientedBasis_realOrientation_bot h0 _, ?_, by norm_num⟩
  · have hpos := cubGrad_pos (logistic_mem (t + s))
    refine ⟨1 / cubGrad (logistic (t + s)), by positivity, ?_⟩
    rw [mfderiv_apply_one_of_hasDerivAt (hd t)]
    change (1 : ℝ) = 1 / cubGrad (logistic (t + s)) * cubGrad (logistic (t + s))
    rw [one_div, inv_mul_cancel₀ hpos.ne']
  · rw [stableTangentSpace_eq_top_of_mem_nhds (mem_of_superset (Ioo_mem_nhds
      (logistic_mem (t + s)).1 (logistic_mem (t + s)).2)
      (Ioo_subset_Ioc_self.trans (Ioc_subset_stableManifold_cub hW)))]
    trivial
  · simpa using isOrientedBasis_realOrientation_top h1 one_ne_zero

/-- The rigid flow lines of `cub` from `0` to `1` in any `W ⊇ (0, 1)`: one, the logistic
curve;
its signed count is `1`. -/
theorem isSignedFlowCount_cub {W : Set ℝ} (hW : Icc 0 1 ⊆ W) :
    IsSignedFlowCount 𝓘(ℝ, ℝ) stdMetric W cub 0 1 (realOrientation _) (realOrientation _) 1 := by
  refine ⟨{logistic}, fun _ => 1, fun γ hγ => ?_, fun γ hγ => ?_, by simp⟩
  · rw [Finset.mem_singleton] at hγ
    subst hγ
    exact ⟨⟨isGradientTrajectoryOn_of_hasDerivAt hasDerivAt_logistic,
      fun t _ => hW (Ioo_subset_Icc_self (logistic_mem t)), tendsto_logistic_atBot,
      tendsto_logistic_atTop⟩, by simpa using isInducedSign_cub hW 0⟩
  · obtain ⟨hg, -, h0, h1⟩ := hγ
    exact ⟨logistic, ⟨Finset.mem_singleton_self _, exists_shift_logistic
      (hasDerivAt_of_isGradientTrajectoryOn hg) h0 h1⟩, fun γ' h => Finset.mem_singleton.1 h.1⟩

/-- The `±1` local system on `V ⊆ ℝ` with the charts `(-∞, 1) ∋ 0` and `(0, ∞) ∋ 1` and the
constant transition `-1` between them (`L` trivialised with opposite signs at `0` and at `1`). -/
def twistFlip (V : Set ℝ) : SignCocycle (Fin 2) V where
  O i := if i = 0 then Iio 1 else Ioi 0
  isOpen_O i := by
    split_ifs
    exacts [isOpen_Iio, isOpen_Ioi]
  subset_iUnion x _ := by
    rcases lt_or_ge x 1 with h | h
    · exact mem_iUnion.2 ⟨0, by simp [h]⟩
    · exact mem_iUnion.2 ⟨1, by simp only [one_ne_zero, if_false, mem_Ioi]; linarith⟩
  s i j _ := if i = j then 1 else -1
  s_eq i j _ := by split_ifs <;> simp
  eventually_s _ _ _ _ := Eventually.of_forall fun _ => rfl
  cocycle i j l _ _ := by fin_cases i <;> fin_cases j <;> fin_cases l <;> simp

/-- A product of the transitions of `twistFlip` along a chain of charts telescopes. -/
theorem prod_twistFlip_s (V : Set ℝ) :
    ∀ (n : ℕ) (c : Fin (n + 1) → Fin 2) (x : Fin n → ℝ),
      ∏ l : Fin n, (twistFlip V).s (c l.castSucc) (c l.succ) (x l) =
        if c 0 = c (Fin.last n) then 1 else -1
  | 0, c, x => by simp
  | n + 1, c, x => by
    rw [Fin.prod_univ_castSucc]
    have h := prod_twistFlip_s V n (fun k => c k.castSucc) fun l => x l.castSucc
    try dsimp only at h
    simp only [Fin.succ_castSucc, Fin.castSucc_zero] at h ⊢
    rw [h]
    simp only [twistFlip, Fin.succ_last]
    have key : ∀ a b d : Fin 2,
        ((if a = b then (1 : ℝ) else -1) * if b = d then 1 else -1) = if a = d then 1 else -1 := by
      intro a b d
      fin_cases a <;> fin_cases b <;> fin_cases d <;> simp
    exact key _ _ _

/-- Every transport of `twistFlip` from the chart `i` to the chart `j` is `±1` as `i = j`
or not. -/
theorem IsTransport.twistFlip_eq {V : Set ℝ} {γ : ℝ → ℝ} {i j : Fin 2} {r : ℝ}
    (h : (twistFlip V).IsTransport γ i j r) : r = if i = j then 1 else -1 := by
  obtain ⟨n, c, τ, rfl, rfl, -, -, rfl⟩ := h
  exact prod_twistFlip_s V n c _

/-- The trivial `±1` local system on `V`: one chart, the whole space, sign `1`. -/
def trivialCocycle {M : Type*} [TopologicalSpace M] (V : Set M) : SignCocycle Unit V where
  O _ := univ
  isOpen_O _ := isOpen_univ
  subset_iUnion _ _ := mem_iUnion.2 ⟨(), trivial⟩
  s _ _ _ := 1
  s_eq _ _ _ := Or.inl rfl
  eventually_s _ _ _ _ := Eventually.of_forall fun _ => rfl
  cocycle _ _ _ _ _ := mul_one 1

/-- The transport of the trivial local system along any path is `1`. -/
theorem isTransport_trivialCocycle {M : Type*} [TopologicalSpace M] (V : Set M) (γ : ℝ → M) :
    (trivialCocycle V).IsTransport γ () () 1 :=
  ⟨0, fun _ => (), Fin.elim0, rfl, rfl, fun a => a.elim0, fun _ _ _ _ => trivial, by simp⟩

/-- The induced sign of a `cub`-line from `0` to `1` for `realOrientation` is `1`, whatever
frame is used. -/
theorem isInducedSign_cub_eq_one {W : Set ℝ} (hW : Icc 0 1 ⊆ W) {γ : ℝ → ℝ}
    (hγ : ∀ t, HasDerivAt γ (cubGrad (γ t)) t ∧ γ t ∈ Ioo 0 1) {s : ℤ}
    (h : IsInducedSign 𝓘(ℝ, ℝ) stdMetric W cub (p := 0) (q := 1) (realOrientation _)
      (realOrientation _) γ s) : s = 1 := by
  obtain ⟨k, e, b, cf, sp, sq, he, -, -, -, -, hlim, hsp, hsq, hs⟩ := h
  have hk : k = 0 := hsp.fst.trans (by rw [(stableTangentSpace_cub hW).1, finrank_bot])
  subst hk
  have hpos : ∀ t, 0 < e t 0 := by
    intro t
    obtain ⟨a, ha, hea⟩ := he t
    rw [hea, mfderiv_apply_one_of_hasDerivAt (hγ t).1]
    change 0 < a * cubGrad (γ t)
    exact mul_pos ha (cubGrad_pos (hγ t).2)
  have hle : 0 ≤ cf 0 :=
    ge_of_tendsto' (tendsto_fiber_of_tendsto (hlim 0)) fun t => (hpos t).le
  have hcf : cf = fun _ => cf 0 := funext fun i => congrArg cf (Fin.fin_one_eq_zero i)
  rw [hcf] at hsq
  have hc0 : 0 < cf 0 := lt_of_le_of_ne hle (IsOrientedBasis.ne_zero hsq 0).symm
  have h1 : sq = 1 := by
    have h := isOrientedBasis_realOrientation_top (stableTangentSpace_cub hW).2 hc0.ne'
    rw [if_pos hc0] at h
    exact IsOrientedBasis.sign_eq h hsq (r := 1) one_pos fun _ => (one_smul ℝ _).symm
  have h2 : sp = 1 :=
    IsOrientedBasis.sign_eq (isOrientedBasis_realOrientation_bot (stableTangentSpace_cub hW).1 b)
      hsp (r := 1) one_pos fun i => i.elim0
  rw [hs, h1, h2]
  rfl

/-- The logistic curve is a `cub`-flow line from `0` to `1` in `W ⊇ [0, 1]`. -/
theorem flow_logistic {W : Set ℝ} (hW : Icc 0 1 ⊆ W) :
    IsGradientTrajectoryOn 𝓘(ℝ, ℝ) stdMetric cub logistic univ ∧ MapsTo logistic univ W ∧
      Tendsto logistic atBot (𝓝 0) ∧ Tendsto logistic atTop (𝓝 1) :=
  ⟨isGradientTrajectoryOn_of_hasDerivAt hasDerivAt_logistic,
    fun t _ => hW (Ioo_subset_Icc_self (logistic_mem t)), tendsto_logistic_atBot,
    tendsto_logistic_atTop⟩

/-- With coefficients in the trivial local system the `cub`-line from `0` to `1` counts
`1`. -/
theorem isTwistedFlowCount_cub_trivial {W : Set ℝ} (hW : Icc 0 1 ⊆ W) {V : Set ℝ} :
    IsTwistedFlowCount 𝓘(ℝ, ℝ) stdMetric W cub 0 1 (realOrientation _) (realOrientation _)
      (trivialCocycle V) () () 1 := by
  refine ⟨{logistic}, fun _ => 1, fun γ hγ => ?_, fun γ hγ => ?_, by simp⟩
  · rw [Finset.mem_singleton] at hγ
    subst hγ
    exact ⟨flow_logistic hW, 1, 1, by simpa using isInducedSign_cub hW 0,
      isTransport_trivialCocycle V _, by norm_num⟩
  · obtain ⟨hg, -, h0, h1⟩ := hγ
    exact ⟨logistic, ⟨Finset.mem_singleton_self _, exists_shift_logistic
      (hasDerivAt_of_isGradientTrajectoryOn hg) h0 h1⟩, fun γ' h => Finset.mem_singleton.1 h.1⟩

/-- Characterisation (coefficient local system): with coefficients in `twistFlip` (charts
`(-∞, 1) ∋ 0` and `(0, ∞) ∋ 1`, transition `-1`), the one `cub`-line from `0` to `1` counts `-1`,
whereas with the trivial local system it counts `1` (`isTwistedFlowCount_cub_trivial`): each line's
induced sign is multiplied by the transport of `L` along it. Catches a count that ignores `L`.
Catalogue: rt-def-morse-complex-morphisms-extended-m. -/
theorem isTwistedFlowCount_cub_twistFlip_iff {W : Set ℝ} (hW : Icc 0 1 ⊆ W) {c : ℤ} :
    IsTwistedFlowCount 𝓘(ℝ, ℝ) stdMetric W cub 0 1 (realOrientation _) (realOrientation _)
      (twistFlip W) 0 1 c ↔ c = -1 := by
  constructor
  · rintro ⟨T, sign, hT, huniq, rfl⟩
    obtain ⟨γ₀, ⟨hγ₀, -⟩, hγ₀u⟩ := huniq logistic (flow_logistic hW)
    have hT1 : T = {γ₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨hγ₀, fun γ hγ => by
      obtain ⟨⟨hg, -, h0, h1⟩, -⟩ := hT γ hγ
      obtain ⟨s, hs⟩ := exists_shift_logistic (hasDerivAt_of_isGradientTrajectoryOn hg) h0 h1
      exact hγ₀u γ ⟨hγ, -s, fun t => by rw [hs, neg_add_cancel_right]⟩⟩
    rw [hT1, Finset.sum_singleton]
    obtain ⟨⟨hg, -, h0, h1⟩, s, r, hs, hr, hsign⟩ := hT γ₀ hγ₀
    have hd := hasDerivAt_of_isGradientTrajectoryOn hg
    obtain ⟨σ, hσ⟩ := exists_shift_logistic hd h0 h1
    have hs1 := isInducedSign_cub_eq_one hW (fun t => ⟨hd t, by rw [hσ t]; exact logistic_mem _⟩)
      hs
    have hr1 : r = -1 := by simpa using IsTransport.twistFlip_eq hr
    rw [hs1, hr1] at hsign
    have h' : ((sign γ₀ : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by rw [hsign]; norm_num
    exact_mod_cast h'
  · rintro rfl
    refine ⟨{logistic}, fun _ => -1, fun γ hγ => ?_, fun γ hγ => ?_, by simp⟩
    · rw [Finset.mem_singleton] at hγ
      subst hγ
      refine ⟨flow_logistic hW, 1, -1, by simpa using isInducedSign_cub hW 0,
        ⟨1, ![0, 1], fun _ => 0, rfl, rfl, monotone_const, fun k t _ _ => ?_, by simp [twistFlip]⟩,
        by norm_num⟩
      fin_cases k
      · show logistic t ∈ (twistFlip W).O 0
        simpa [twistFlip] using (logistic_mem t).2
      · show logistic t ∈ (twistFlip W).O 1
        simpa [twistFlip] using (logistic_mem t).1
    · obtain ⟨hg, -, h0, h1⟩ := hγ
      exact ⟨logistic, ⟨Finset.mem_singleton_self _, exists_shift_logistic
        (hasDerivAt_of_isGradientTrajectoryOn hg) h0 h1⟩, fun γ' h => Finset.mem_singleton.1 h.1⟩

/-- The critical points of `cub` in `W`: `0` and `1`. -/
theorem mem_criticalPoints_cub {W : Set ℝ} {F : ℝ → ℝ} (hF : F = cub) {x : ℝ} (hx : x ∈ W)
    (h : x = 0 ∨ x = 1) : x ∈ criticalPoints 𝓘(ℝ, ℝ) W F := by
  subst hF
  exact ⟨hx, mdifferentiableAt_iff_differentiableAt.2 (hasDerivAt_cub x).differentiableAt,
    mfderiv_cub_eq_zero h⟩

/-- The Morse differential of `cub`: `m₁ 0 = 1`, `m₁ 1 = 0`. -/
def cubMu (W : Set ℝ) (F : ℝ → ℝ) (h1 : (1 : ℝ) ∈ criticalPoints 𝓘(ℝ, ℝ) W F) :
    criticalPoints 𝓘(ℝ, ℝ) W F → criticalPoints 𝓘(ℝ, ℝ) W F →₀ ℤ :=
  fun p => if p.1 = 0 then Finsupp.single ⟨1, h1⟩ 1 else 0

/-- Helper for the `cub` models. -/
theorem cubMu_comp_cubMu {W : Set ℝ} {F : ℝ → ℝ} (h1 : (1 : ℝ) ∈ criticalPoints 𝓘(ℝ, ℝ) W F)
    (p r : criticalPoints 𝓘(ℝ, ℝ) W F) :
    ((cubMu W F h1 p).sum fun q c => c * cubMu W F h1 q r) = 0 := by
  unfold cubMu
  split_ifs with hp
  · rw [Finsupp.sum_single_index (by simp)]
    simp
  · simp

/-- Helper for the `cub` models. -/
theorem isTwistedMorseDifferential_cubMu {W : Set ℝ} {F : ℝ → ℝ} (hF : F = cub)
    (hW : Icc 0 1 ⊆ W) (h1 : (1 : ℝ) ∈ criticalPoints 𝓘(ℝ, ℝ) W F) {V : Set ℝ} :
    IsTwistedMorseDifferential 𝓘(ℝ, ℝ) stdMetric W F (fun _ => realOrientation _)
      (trivialCocycle V) (fun _ => ()) (cubMu W F h1) := by
  subst hF
  rintro ⟨p, hp⟩ ⟨q, hq⟩
  rcases eq_zero_or_one_of_mfderiv_cub hp.2.2 with rfl | rfl <;>
    rcases eq_zero_or_one_of_mfderiv_cub hq.2.2 with rfl | rfl
  · rw [morseIndex_cub_zero, if_neg (by norm_num)]
    simp [cubMu]
  · rw [morseIndex_cub_zero, morseIndex_cub_one, if_pos rfl]
    have : cubMu W cub h1 ⟨0, hp⟩ ⟨1, hq⟩ = 1 := by
      simp [cubMu]
    rw [this]
    exact isTwistedFlowCount_cub_trivial hW
  · rw [morseIndex_cub_zero, morseIndex_cub_one, if_neg (by norm_num)]
    simp [cubMu]
  · rw [morseIndex_cub_one, if_neg (by norm_num)]
    simp [cubMu]

/-- Helper for the `cub` models. -/
theorem cub_nonneg {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ cub x := by
  simp only [cub]
  nlinarith [mul_nonneg (mul_nonneg hx.1 hx.1) (by linarith [hx.2] : (0 : ℝ) ≤ 3 - 2 * x)]

/-- Helper for the `cub` models. -/
theorem mfderiv_exp_cub_sub (c x w : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun y => Real.exp (cub y) - c) x w =
      Real.exp (cub x) * cubGrad x * w := by
  rw [mfderiv_eq_fderiv]
  change (fderiv ℝ (fun y => Real.exp (cub y) - c) x : ℝ →L[ℝ] ℝ) w = _
  rw [(((hasDerivAt_cub x).exp).sub_const c).hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

/-- `exp ∘ cub = 1/2` only off the critical points (there `exp ∘ cub ≥ 1`), so
`cubGrad ≠ 0`. -/
theorem cubGrad_ne_zero_of_exp {x : ℝ} (h : Real.exp (cub x) = 1 / 2) : cubGrad x ≠ 0 := by
  intro hx
  have h01 : x = 0 ∨ x = 1 := by
    have : x * (1 - x) = 0 := by simp only [cubGrad] at hx; linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have : 1 ≤ Real.exp (cub x) := Real.one_le_exp (cub_nonneg (by
    rcases h01 with rfl | rfl <;> norm_num))
  linarith

/-- The object `(ℝ, e^{x²/2 - x³/3}, 0)` of `Sub(ℝ)`; `{e^{cub} > c}` is unbounded below. -/
def subUnivCub : SubmanifoldWithDefiningFunctions allSets 𝓘(ℝ, ℝ) ℝ :=
  subUniv (fun x => Real.exp (cub x)) (fun _ => Real.exp_pos _)
    (Real.contDiff_exp.comp contDiff_cub)

/-- `c < e^{cub x}` for some `x ≤ N`. -/
theorem exists_le_lt_exp_cub (N c : ℝ) : ∃ x ≤ N, c < Real.exp (cub x) := by
  refine ⟨min N 0 - |c| - 2, by linarith [min_le_left N 0, abs_nonneg c], ?_⟩
  set x := min N 0 - |c| - 2 with hx
  have hx1 : x ≤ -|c| - 2 := by linarith [min_le_right N 0]
  have h1 : (|c| + 2) ^ 2 ≤ x ^ 2 := by nlinarith [abs_nonneg c]
  have h2 : (5 / 6 : ℝ) ≤ 1 / 2 - x / 3 := by linarith [abs_nonneg c]
  have h3 : cub x = x ^ 2 * (1 / 2 - x / 3) := by simp only [cub]; ring
  have h4 : (|c| + 2) ^ 2 * (5 / 6) ≤ cub x :=
    h3 ▸ mul_le_mul h1 h2 (by norm_num) (sq_nonneg x)
  have h5 : |c| + 1 ≤ (|c| + 2) ^ 2 * (5 / 6) := by nlinarith [abs_nonneg c]
  linarith [Real.add_one_le_exp (cub x), le_abs_self c]

/-- Characterisation (compactness): no complex for `(ℝ, 1)` and `(ℝ, e^{x²/2 - x³/3})`, since
`T₀ ∩ T₁` is unbounded. At `ηᵢ = 1/2`, `κᵢ = 1`, `f̃₀ = f₀` the generators would give an acyclic
complex, against `H⁰(Ω((-∞, a), ∅)) = ℝ`.
Catalogue: rt-def-morse-complex-morphisms-extended-m. -/
theorem isEmpty_extendedMorseComplex_swap {ι : Type*} :
    IsEmpty (subUnivOne.ExtendedMorseComplex subUnivCub ι) := by
  refine ⟨fun C => ?_⟩
  obtain ⟨N, hN⟩ := C.isCompact_closure.bddBelow
  obtain ⟨x, hx, hc⟩ := exists_le_lt_exp_cub (N - 1) C.η₁
  have hT : x ∈ subUnivCub.tube C.η₁ C.κ₁ := ⟨hc, C.pos.2.2.2⟩
  have h1 : C.η₀ < 1 := C.areSmallLevels₀.lt_one
    ⟨x, ComplementaryLemmas.isStratifiedCriticalPoint (α := 0) hT mdifferentiableAt_const mfderiv_const⟩
  have := hN (subset_closure (show x ∈ subUnivOne.tube C.η₀ C.κ₀ ∩ subUnivCub.tube C.η₁ C.κ₁ from
    ⟨⟨h1, C.pos.2.1⟩, hT⟩))
  linarith

/-- The origin of `ℝ`, with the functions `1` and `x²`, is an object of `Sub(ℝ)`. -/
def subOrigin : SubmanifoldWithDefiningFunctions allSets 𝓘(ℝ, ℝ) ℝ :=
  ComplementaryLemmas.Line.origin allSets (fun _ => trivial) fun _ => trivial

/-- A tube around the origin is an interval. -/
theorem tube_subOrigin {η r : ℝ} (hη : η < 1) (hr : 0 < r) :
    subOrigin.tube η (r ^ 2) = Ioo (-r) r := by
  ext x
  exact ⟨fun h => abs_lt.1 (abs_lt_of_sq_lt_sq h.2 hr.le), fun h => ⟨hη, sq_lt_sq' h.1 h.2⟩⟩

/-- A Morse complex with one generator, the point `0`. The tubes meet in `(-1/2, 1/2)`, and
`F = f̃₀ - f₁` has the derivative `σ x k(x)` on `(-1, 1)`, where `σ = ±1` and `k` is positive. -/
def oneGenerator {Y₀ : SubmanifoldWithDefiningFunctions allSets 𝓘(ℝ, ℝ) ℝ} {κ₀ κ₁ κ' σ : ℝ}
    {f k : ℝ → ℝ} (hκ₀ : 0 < κ₀) (hκ₁ : 0 < κ₁) (hκ' : κ₁ < κ')
    (hY₀ : ∃ T, Y₀.carrier = ComplementaryLemmas.Line.side 0 ⁻¹' T)
    (hm₀ : Y₀.boundaryDefiningFunction = fun _ => 1)
    (h₀ : ComplementaryLemmas.AreSmallLevels 𝓘(ℝ, ℝ)
      (conicalLagrangian 𝓘(ℝ, ℝ) (ComplementaryLemmas.Line.tubePieces (1 / 2) κ₁))
      Y₀.boundaryDefiningFunction Y₀.closureDefiningFunction (1 / 2) κ₀)
    (hT : Y₀.tube (1 / 2) κ₀ ∩ subOrigin.tube (1 / 2) κ₁ = Ioo (-(1 / 2)) (1 / 2))
    (ho : ComplementaryLemmas.IsRelativeOrientation 𝓘(ℝ, ℝ) Y₀.carrier (Y₀.tube (1 / 2) κ₀)
      (Y₀.tube (1 / 2) κ₀ ∩ subOrigin.tube (1 / 2) κ₁) (fun _ : Unit => univ) fun _ _ _ => 1)
    (hσ : σ = 1 ∨ σ = -1) (hk : ContDiffOn ℝ ∞ k (Ioo (-1) 1))
    (hk0 : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < k x)
    (hF : ∀ x ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (f - subOrigin.tubeMorseFunction κ') (σ * (x * k x)) x)
    (hb : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∀ w : ℝ, (x ≠ 0 → 0 < σ * (w * x)) →
      (Y₀.closureDefiningFunction x = κ₀ →
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Y₀.closureDefiningFunction x w ∈ Ioi (0 : ℝ)) ∧
      (x ^ 2 = κ₁ → w * x < 0)) : Y₀.ExtendedMorseComplex subOrigin Unit where
  η₀ := 1 / 2
  κ₀ := κ₀
  η₁ := 1 / 2
  κ₁ := κ₁
  pole₁ := κ'
  pos := ⟨by norm_num, hκ₀, by norm_num, hκ₁⟩
  lt_pole₁ := hκ'
  areSmallLevels₁ := ⟨_,
    ComplementaryLemmas.Line.isConormalOfStratification allSets (fun _ => trivial) 0 hY₀,
    ComplementaryLemmas.Line.areSmallLevels_origin ⟨by norm_num, by norm_num⟩ (hκ₁.trans hκ')⟩
  areSmallLevels₀ := h₀
  isCompact_closure := by
    rw [hT, closure_Ioo (by norm_num)]
    exact isCompact_Icc
  perturbation := f
  contMDiffAt_perturbation x hx := by
    rw [hT, closure_Ioo (by norm_num)] at hx
    exact contMDiffAt_iff_contDiffAt.2
      ((ComplementaryLemmas.Line.contDiffOn_of_hasDerivAt hk hF).contDiffAt
        (Ioo_mem_nhds (by linarith [hx.1]) (by linarith [hx.2])))
  metric := (ComplementaryLemmas.Line.exists_gradient hσ hk hk0 hF).choose
  gradient := by
    obtain ⟨w, hw, hMS, hσw⟩ := (ComplementaryLemmas.Line.exists_gradient hσ hk hk0 hF).choose_spec
    have hK : closure (Y₀.tube (1 / 2) κ₀ ∩ subOrigin.tube (1 / 2) κ₁) ⊆ Ioo (-1 : ℝ) 1 := by
      rw [hT, closure_Ioo (by norm_num)]
      exact Icc_subset_Ioo (by norm_num) (by norm_num)
    refine ⟨fun x => (w x : ℝ), fun x hx a => hw x (hK hx) a, hMS _ hK, fun x hx => ?_⟩
    have h1 := hσw x (hK hx)
    rw [hT, closure_Ioo (by norm_num)] at hx
    obtain ⟨b0, b1⟩ := hb x hx (w x) h1
    refine ⟨fun h => ?_, b0, fun h => ?_, fun h => ?_⟩
    · rw [hm₀] at h
      norm_num at h
    · exact absurd h (by norm_num [subOrigin, ComplementaryLemmas.Line.origin])
    · refine lt_of_eq_of_lt (α := ℝ) (mfderiv_apply_of_hasDerivAt (hasDerivAt_pow 2 x) _) ?_
      have := b1 h
      norm_num
      linarith
  orientation _ := realOrientation _
  twist := trivialCocycle _
  isRelativeOrientation := ⟨fun _ _ _ => 1, fun _ _ _ => 1, ho,
    ComplementaryLemmas.Line.isRelativeOrientation_origin
      (mem_tube_of_mem subOrigin hκ₁ (mem_singleton 0) one_half_lt_one),
    fun _ _ _ _ => (mul_one 1).symm⟩
  chart _ := ()
  mem_chart _ := trivial
  μ₁ _ := 0
  isMorseDifferential p q := by
    have h : ∀ p ∈ criticalPoints 𝓘(ℝ, ℝ) (Y₀.tube (1 / 2) κ₀ ∩ subOrigin.tube (1 / 2) κ₁)
        (f - subOrigin.tubeMorseFunction κ'), p = 0 := fun p hp => by
      have hp1 := hp.1
      rw [hT] at hp1
      exact ComplementaryLemmas.Line.eq_zero_of_mfderiv_eq_zero hσ hk0 hF
        ⟨by linarith [hp1.1], by linarith [hp1.2]⟩ hp.2.2
    rw [show q = p from Subtype.ext ((h q q.2).trans (h p p.2).symm), if_neg (by simp)]
    rfl
  μ₁_comp_μ₁ p r := by simp

/-- The derivative of the function `f = -log(κ' - x²)` of the origin. -/
theorem hasDerivAt_tubeMorseFunction {κ' x : ℝ} (hx : x ^ 2 < κ') :
    HasDerivAt (subOrigin.tubeMorseFunction κ') (2 * x / (κ' - x ^ 2)) x :=
  ((((hasDerivAt_pow 2 x).const_sub κ').log (sub_pos.2 hx).ne').const_sub
    (Real.log 1)).congr_deriv (by norm_num; ring)

/-- The tubes of `extendedMorseComplexSide` meet in `(-1/2, 1/2)`. -/
theorem sideTube_eq : subUnivOne.tube (1 / 2) (1 / 2) ∩ subOrigin.tube (1 / 2) ((1 / 2) ^ 2) =
    Ioo (-(1 / 2)) (1 / 2) := by
  rw [tube_subOrigin (by norm_num) (by norm_num)]
  exact inter_eq_right.2 fun _ _ => ⟨one_half_lt_one, one_half_pos⟩

/-- The derivative of the function `f₀ - f₁ = log(1 - x²)` of `extendedMorseComplexSide`. -/
theorem hasDerivAt_sideF {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (subUnivOne.tubeMorseFunction 1 - subOrigin.tubeMorseFunction 1)
      (-1 * (x * (2 / (1 - x ^ 2)))) x :=
  ((show HasDerivAt (subUnivOne.tubeMorseFunction 1) 0 x from
    hasDerivAt_const x (Real.log 1 - Real.log (1 - 0))).sub (hasDerivAt_tubeMorseFunction
      (by nlinarith [hx.1, hx.2]))).congr_deriv (by ring)

/-- Inhabitant (a complex with a side): `hom_M(ℝ, {0})` for the defining functions `1` and `0` of
`ℝ` and `1` and `x²` of the origin. The side level `κ₁ = 1/4` cuts out the tube `T₁ = (-1/2, 1/2)`,
and `T₀ = ℝ`. Here `f₀ = 0` and `f₁ = -log(1 - x²)`, and one can take `f̃₀ = f₀`. The only generator
is `0`.
Catalogue: rt-def-morse-complex-morphisms-extended-m. -/
def extendedMorseComplexSide : subUnivOne.ExtendedMorseComplex subOrigin Unit :=
  oneGenerator (κ₀ := 1 / 2) (κ₁ := (1 / 2) ^ 2) (κ' := 1) (σ := -1)
    (f := subUnivOne.tubeMorseFunction 1) (k := fun x => 2 / (1 - x ^ 2)) (by norm_num)
    (by norm_num) (by norm_num) ⟨univ, rfl⟩ rfl
    (ComplementaryLemmas.Line.areSmallLevels_one ⟨by norm_num, by norm_num⟩
      (b := 1) ⟨by norm_num, by norm_num⟩ fun _ _ h => lt_irrefl (0 : ℝ) h.1)
    sideTube_eq
    (ComplementaryLemmas.isRelativeOrientation_of_isOpen isOpen_univ (subset_univ _) inter_subset_left)
    (Or.inr rfl) (contDiffOn_const.div (contDiffOn_const.sub (contDiffOn_id.pow 2))
      fun x hx => by nlinarith [hx.1, hx.2])
    (fun x hx => div_pos two_pos (by nlinarith [hx.1, hx.2])) (fun _ => hasDerivAt_sideF)
    fun x hx w hw => ⟨fun h => absurd h (by norm_num [subUnivOne, subUniv]), fun h => by
      have := hw (by rintro rfl; norm_num at h)
      linarith⟩

/-- Non-degeneracy: in `extendedMorseComplexSide` the closure of `T₀ ∩ T₁` meets the side `S₁` at
`1/2`, and the generator has index `1`. So its degree `1 + codim ℝ - codim {0}` is `0`.
Catalogue: rt-def-morse-complex-morphisms-extended-m. -/
theorem extendedMorseComplexSide_side :
    (1 / 2 : ℝ) ∈ closure (subUnivOne.tube extendedMorseComplexSide.η₀ extendedMorseComplexSide.κ₀ ∩
      subOrigin.tube extendedMorseComplexSide.η₁ extendedMorseComplexSide.κ₁) ∧
    subOrigin.closureDefiningFunction (1 / 2) = extendedMorseComplexSide.κ₁ ∧
    morseIndex 𝓘(ℝ, ℝ) (extendedMorseComplexSide.perturbation -
      subOrigin.tubeMorseFunction extendedMorseComplexSide.pole₁) 0 = 1 := by
  refine ⟨?_, rfl, ?_⟩
  · show (1 / 2 : ℝ) ∈ closure (subUnivOne.tube (1 / 2) (1 / 2) ∩
      subOrigin.tube (1 / 2) ((1 / 2) ^ 2))
    rw [sideTube_eq, closure_Ioo (by norm_num)]
    norm_num
  · have h := ComplementaryLemmas.Line.deriv_deriv_eq one_pos (k := fun x => 2 / (1 - x ^ 2))
      ((differentiableAt_const 2).div ((differentiableAt_const 1).sub (differentiableAt_pow 2))
        (by norm_num)) fun x => hasDerivAt_sideF
    refine (ComplementaryLemmas.Line.morseIndex_eq h.1).trans (if_pos (h.2.trans_lt ?_))
    norm_num

/-- Inhabitant: `hom_M({0}, {0})` for the defining functions `1` and `x²` of the origin of `ℝ`. The
side levels `κ₀ = 1/4` and `κ₁ = 4` cut out the tubes `T₀ = (-1/2, 1/2)` and `T₁ = (-2, 2)`. Here
`f₀ = -log(1 - x²)` and `f₁ = -log(9 - x²)`, and one can take `f̃₀ = f₀`. The only generator is `0`.
Catalogue: rt-def-morse-complex-morphisms-extended-m. -/
def extendedMorseComplexPoint : subOrigin.ExtendedMorseComplex subOrigin Unit :=
  oneGenerator (κ₀ := (1 / 2) ^ 2) (κ₁ := 2 ^ 2) (κ' := 9) (σ := 1)
    (f := subOrigin.tubeMorseFunction 1) (k := fun x => 16 / ((1 - x ^ 2) * (9 - x ^ 2)))
    (by norm_num) (by norm_num) (by norm_num)
    ⟨{0}, (ComplementaryLemmas.Line.preimage_side_zero 0).symm⟩ rfl
    ((ComplementaryLemmas.Line.areSmallLevels_origin_iff (by norm_num) (by norm_num)).2
      ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩)
    (by
      rw [tube_subOrigin (by norm_num) (by norm_num), tube_subOrigin (by norm_num) (by norm_num)]
      exact inter_eq_left.2 (Ioo_subset_Ioo (by norm_num) (by norm_num)))
    (ComplementaryLemmas.Line.isRelativeOrientation_origin
      (mem_tube_of_mem subOrigin (by norm_num) (mem_singleton 0) one_half_lt_one))
    (Or.inl rfl) (contDiffOn_const.div ((contDiffOn_const.sub (contDiffOn_id.pow 2)).mul
      (contDiffOn_const.sub (contDiffOn_id.pow 2))) fun x hx => (mul_pos
        (by nlinarith [hx.1, hx.2]) (by nlinarith [hx.1, hx.2])).ne')
    (fun x hx => div_pos (by norm_num) (mul_pos (by nlinarith [hx.1, hx.2])
      (by nlinarith [hx.1, hx.2])))
    (fun x hx => by
      have h1 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
      refine ((hasDerivAt_tubeMorseFunction h1).sub
        (hasDerivAt_tubeMorseFunction (h1.trans (by norm_num)))).congr_deriv ?_
      have h2 : 1 - x ^ 2 ≠ 0 := by linarith
      have h3 : 9 - x ^ 2 ≠ 0 := by linarith
      field_simp
      ring)
    fun x hx w hw => ⟨fun h => by
      have h0 : x ^ 2 = (1 / 2) ^ 2 := h
      refine lt_of_lt_of_eq (α := ℝ) ?_ (mfderiv_apply_of_hasDerivAt (hasDerivAt_pow 2 x) w).symm
      have := hw (by rintro rfl; norm_num at h0)
      norm_num
      linarith, fun h => by nlinarith [hx.1, hx.2]⟩

section Origin

variable {S : AnalyticManifoldSetSystem.{0}} {Y : SubmanifoldWithDefiningFunctions S 𝓘(ℝ, ℝ) ℝ}
  {ι : Type*}

/-- Characterisation: in a complex of the origin `Y`, with the functions `1` and `x²`, with itself
the tube `T₀` is thinner than `T₁`. Catches side levels in the wrong order. -/
theorem κ₀_lt_κ₁_of_origin (hm : Y.boundaryDefiningFunction = fun _ => 1)
    (hn : Y.closureDefiningFunction = fun x => x ^ 2) (C : Y.ExtendedMorseComplex Y ι) :
    C.η₀ < 1 ∧ C.η₁ < 1 ∧ C.κ₀ < C.κ₁ := by
  obtain ⟨Λ, hΛ, h⟩ := C.areSmallLevels₁
  rw [hm] at h
  have h1 : C.η₁ < 1 :=
    h.lt_one ⟨0, hΛ.isStratifiedCriticalPoint mdifferentiableAt_const mfderiv_const⟩
  have h0 := C.areSmallLevels₀
  simp only [SubmanifoldWithDefiningFunctions.tube, SubmanifoldWithDefiningFunctions.tubeEnd,
    SubmanifoldWithDefiningFunctions.tubeSide, hm, hn] at h0
  have h2 := (ComplementaryLemmas.Line.areSmallLevels_origin_iff h1 C.pos.2.2.2).1 h0
  exact ⟨h2.1.2, h1, h2.2.2⟩

/-- Characterisation: each complex of the origin with itself has a generator of index `0`, as its
cohomology is that of a point, in degree `0`. Catches side levels in the wrong order. -/
theorem exists_morseIndex_eq_zero_of_origin (hm : Y.boundaryDefiningFunction = fun _ => 1)
    (hn : Y.closureDefiningFunction = fun x => x ^ 2) (C : Y.ExtendedMorseComplex Y ι) :
    ∃ p ∈ criticalPoints 𝓘(ℝ, ℝ) (Y.tube C.η₀ C.κ₀ ∩ Y.tube C.η₁ C.κ₁)
      (C.perturbation - Y.tubeMorseFunction C.pole₁),
      morseIndex 𝓘(ℝ, ℝ) (C.perturbation - Y.tubeMorseFunction C.pole₁) p = 0 := by
  obtain ⟨h0, h1, hκ⟩ := κ₀_lt_κ₁_of_origin hm hn C
  have hr : 0 < √C.κ₀ := Real.sqrt_pos.2 C.pos.2.1
  have hcl : closure (Y.tube C.η₀ C.κ₀ ∩ Y.tube C.η₁ C.κ₁) = Icc (-√C.κ₀) √C.κ₀ := by
    rw [← closure_Ioo (by linarith)]
    congr 1
    ext x
    simp only [SubmanifoldWithDefiningFunctions.tube, hm, hn, mem_inter_iff, mem_ofPred_eq, h0, h1,
      true_and, mem_Ioo, ← Real.sq_lt]
    exact and_iff_left_of_imp fun h => h.trans hκ
  obtain ⟨(w : ℝ → ℝ), hw, -, hb⟩ := C.gradient
  have hF := C.contMDiffAt_perturbation
  have hcr := fun x => ExtendedMorseComplex.mem_criticalPoints_of_mfderiv_eq_zero C (x := x)
  set F := C.perturbation - Y.tubeMorseFunction C.pole₁
  rw [hcl] at hw hb hF hcr
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith))
    fun x hx => (hF x hx).continuousAt.continuousWithinAt
  have hd : HasDerivAt F (deriv F x) x :=
    ((contMDiffAt_iff_contDiffAt.1 (hF x hx)).differentiableAt (by simp)).hasDerivAt
  have hI : x ∈ Ioo (-√C.κ₀) √C.κ₀ := by
    by_contra hx'
    have hx2 : x ^ 2 = C.κ₀ := by
      rw [← Real.sq_sqrt C.pos.2.1.le]
      refine le_antisymm (sq_le_sq' hx.1 hx.2) (not_lt.1 fun h => hx' (abs_lt.1 ?_))
      exact abs_lt_of_sq_lt_sq h hr.le
    have b := (hb x hx).2.1 (by rw [hn]; exact hx2)
    rw [hn] at b
    have hd2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have b1 : 0 < 2 * x * w x :=
      lt_of_lt_of_eq (α := ℝ) b (mfderiv_apply_of_hasDerivAt hd2 (w x))
    have b2 : 0 < deriv F x * w x := by
      refine lt_of_lt_of_eq (C.metric.pos x (w x) fun h => ?_)
        ((hw x hx (w x)).trans (mfderiv_apply_of_hasDerivAt hd _))
      rw [h] at b1
      exact b1.ne' (mul_zero _)
    have b3 : 0 ≤ deriv F x * (-x - x) := by
      have := hmin.localize.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt
        (sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc _ _).segment_subset hx
          (⟨by linarith [hx.2], by linarith [hx.1]⟩ : -x ∈ Icc (-√C.κ₀) √C.κ₀)))
      simpa [mul_comm] using this
    nlinarith [mul_pos b1 b2, mul_self_nonneg (w x)]
  have hloc : IsLocalMin F x := hmin.isLocalMin (Icc_mem_nhds hI.1 hI.2)
  refine ⟨x, hcr x hx ?_, ComplementaryLemmas.Line.morseIndex_eq_zero_of_isLocalMin
    (contMDiffAt_iff_contDiffAt.1 (hF x hx)) hloc⟩
  exact mfderiv_eq_fderiv.trans hloc.fderiv_eq_zero

end Origin

/-- The object `(U, (x - c)², n)` of `Sub(ℝ)` for an open `U` with `∂U = {c}`. -/
def subHalfAt (U : Set ℝ) (hU : IsOpen U) (c : ℝ) (n : ℝ → ℝ)
    (hm : (fun x : ℝ => (x - c) ^ 2) ⁻¹' {0} = closure U \ U) (hn0 : ∀ x, 0 ≤ n x)
    (hn : n ⁻¹' {0} = closure U) (hnc : Continuous n)
    (hns : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ n {x | 0 < n x}) :
    SubmanifoldWithDefiningFunctions allSets 𝓘(ℝ, ℝ) ℝ where
  carrier := U
  isSubmanifold := ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, 𝓘(ℝ, ℝ),
    inferInstance, inferInstanceAs (ChartedSpace ℝ (⟨U, hU⟩ : Opens ℝ)),
    inferInstanceAs (IsManifold 𝓘(ℝ, ℝ) ∞ (⟨U, hU⟩ : Opens ℝ)),
    IsSmoothEmbedding.of_opens ⟨U, hU⟩⟩
  mem_sets := trivial
  boundaryDefiningFunction x := (x - c) ^ 2
  closureDefiningFunction := n
  isDefiningFunction_boundary := ⟨fun _ => sq_nonneg _, hm⟩
  isDefiningFunction_closure := ⟨hn0, hn⟩
  continuous_boundaryDefiningFunction := (continuous_id.sub continuous_const).pow 2
  continuous_closureDefiningFunction := hnc
  contMDiffOn_boundaryDefiningFunction :=
    ((contDiff_id.sub contDiff_const).pow 2).contMDiff.contMDiffOn
  contMDiffOn_closureDefiningFunction := hns
  graph_boundaryDefiningFunction_mem_sets := trivial
  graph_closureDefiningFunction_mem_sets := trivial

/-- The object `((-∞, 2), (x - 2)², max(x - 2, 0))` of `Sub(ℝ)`, `∂Y = {2}`. -/
def subIioTwo : SubmanifoldWithDefiningFunctions allSets 𝓘(ℝ, ℝ) ℝ :=
  subHalfAt (Iio 2) isOpen_Iio 2 (fun x => max (x - 2) 0)
    (by
      ext x
      simp only [mem_preimage, mem_singleton_iff, closure_Iio, Set.mem_sdiff, mem_Iic, mem_Iio,
        not_lt, pow_eq_zero_iff two_ne_zero, sub_eq_zero]
      exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩)
    (fun _ => le_max_right _ _)
    (by ext x; simp [closure_Iio])
    ((continuous_id.sub continuous_const).max continuous_const)
    (contMDiffOn_iff_contDiffOn.2 (((contDiff_id.sub contDiff_const).contDiffOn).congr
      fun x hx => by
        have hx : 0 < max (x - 2) 0 := hx
        rcases lt_max_iff.1 hx with h | h
        · exact max_eq_left h.le
        · exact absurd h (lt_irrefl 0)))

/-- The object `((-1, ∞), (x + 1)², max(-1 - x, 0))` of `Sub(ℝ)`, `∂Y = {-1}`. -/
def subIoiNegOne : SubmanifoldWithDefiningFunctions allSets 𝓘(ℝ, ℝ) ℝ :=
  subHalfAt (Ioi (-1)) isOpen_Ioi (-1) (fun x => max (-1 - x) 0)
    (by
      ext x
      simp only [mem_preimage, mem_singleton_iff, closure_Ioi, Set.mem_sdiff, mem_Ici, mem_Ioi,
        not_lt, pow_eq_zero_iff two_ne_zero, sub_eq_zero]
      exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩)
    (fun _ => le_max_right _ _)
    (by ext x; simp [closure_Ioi])
    ((continuous_const.sub continuous_id).max continuous_const)
    (contMDiffOn_iff_contDiffOn.2 (((contDiff_const.sub contDiff_id).contDiffOn).congr
      fun x hx => by
        have hx : 0 < max (-1 - x) 0 := hx
        rcases lt_max_iff.1 hx with h | h
        · exact max_eq_left h.le
        · exact absurd h (lt_irrefl 0)))

/-- At all levels `1/4`, `T₀ ∩ T₁ = (-1/2, 3/2)`. -/
theorem halfTube_eq : subIioTwo.tube (1 / 4) (1 / 4) ∩ subIoiNegOne.tube (1 / 4) (1 / 4) =
    Ioo (-1 / 2) (3 / 2) := by
  ext x
  change (1 / 4 < (x - 2) ^ 2 ∧ max (x - 2) 0 < 1 / 4) ∧
    (1 / 4 < (x - -1) ^ 2 ∧ max (-1 - x) 0 < 1 / 4) ↔ -1 / 2 < x ∧ x < 3 / 2
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have h2' := (le_max_left _ _).trans_lt h2
    have h4' := (le_max_left _ _).trans_lt h4
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨⟨by nlinarith, ?_⟩, by nlinarith, ?_⟩
    · rw [max_eq_right (by linarith)]; norm_num
    · rw [max_eq_right (by linarith)]; norm_num

/-- `cl(T₀ ∩ T₁) = [-1/2, 3/2]`, compact. -/
theorem closure_halfTube : closure (subIioTwo.tube (1 / 4) (1 / 4) ∩
    subIoiNegOne.tube (1 / 4) (1 / 4)) = Icc (-1 / 2) (3 / 2) := by
  rw [halfTube_eq, closure_Ioo (by norm_num)]

/-- The only critical point of `(x - c)²` is `c`. -/
theorem eq_of_mfderiv_sq_sub {c x : ℝ}
    (h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun y : ℝ => (y - c) ^ 2) x = 0) : x = c := by
  have hd : HasDerivAt (fun y : ℝ => (y - c) ^ 2) (2 * (x - c)) x :=
    (((hasDerivAt_id' x).sub_const c).pow 2).congr_deriv (by simp)
  have h1 := mfderiv_apply_of_hasDerivAt hd 1
  rw [h] at h1
  have h2 : (0 : ℝ) = 2 * (x - c) * 1 := h1
  linarith

/-- A critical point of `max(g, 0)` where `g' ≠ 0` lies in the zero set. -/
theorem max_le_zero_of_mfderiv {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) (hg' : g' ≠ 0)
    (h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun y : ℝ => max (g y) 0) x = 0) : max (g x) 0 ≤ 0 := by
  by_contra! hx
  have hd : HasDerivAt (fun y : ℝ => max (g y) 0) g' x :=
    hg.congr_of_eventuallyEq <| (hg.continuousAt.eventually (lt_mem_nhds
      ((lt_max_iff.1 hx).resolve_right (lt_irrefl 0)))).mono fun y hy => max_eq_left (le_of_lt hy)
  have h1 := mfderiv_apply_of_hasDerivAt hd 1
  rw [h] at h1
  have h2 : (0 : ℝ) = g' * 1 := h1
  exact hg' (by linarith)

/-- At the levels `1/4` the tube of `Y₁` is `(-1/2, ∞)`. -/
theorem tube_subIoiNegOne {x : ℝ} (h : 1 / 4 ≤ (x - -1) ^ 2) (h' : max (-1 - x) 0 ≤ 1 / 4) :
    -1 / 2 ≤ x := by
  have := (le_max_left _ _).trans h'
  nlinarith

/-- A critical point for the stratification given by the tube of `Y₁` is its end `-1/2` or
an ordinary critical point. -/
theorem eq_or_mfderiv_eq_zero_half {f : ℝ → ℝ} {x : ℝ}
    (h : IsStratifiedCriticalPoint 𝓘(ℝ, ℝ) (conicalLagrangian 𝓘(ℝ, ℝ)
      ![subIoiNegOne.tube (1 / 4) (1 / 4), subIoiNegOne.tubeEnd (1 / 4) (1 / 4),
        subIoiNegOne.tubeSide (1 / 4) (1 / 4),
        {x | subIoiNegOne.boundaryDefiningFunction x = 1 / 4 ∧
          subIoiNegOne.closureDefiningFunction x = 1 / 4},
        (closure (subIoiNegOne.tube (1 / 4) (1 / 4)))ᶜ]) f x) :
    x = -1 / 2 ∨ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x = 0 := by
  obtain ⟨α, hα, h0⟩ := ComplementaryLemmas.Line.exists_mem_of_isStratifiedCriticalPoint h
  have hs : ¬ (1 / 4 ≤ (x - -1) ^ 2 ∧ max (-1 - x) 0 = 1 / 4) := fun ⟨h1, h2⟩ => by
    have h3 := tube_subIoiNegOne h1 h2.le
    rw [max_eq_right (by linarith)] at h2
    norm_num at h2
  fin_cases α
  · exact Or.inr (h0 ((isOpen_tube _ _ _).mem_nhds hα))
  · have h1 : (x - -1) ^ 2 = 1 / 4 := hα.1
    have h2 := tube_subIoiNegOne h1.ge (le_of_lt hα.2)
    exact Or.inl (by nlinarith)
  · exact absurd ⟨le_of_lt hα.1, hα.2⟩ hs
  · exact absurd ⟨hα.1.ge, hα.2⟩ hs
  · exact Or.inr (h0 (isClosed_closure.isOpen_compl.mem_nhds hα))

/-- With `f̃₀ = cub + f₁`, `f̃₀ - f₁ = cub`. -/
theorem halfF : (cub + subIoiNegOne.tubeMorseFunction (1 / 3)) -
    subIoiNegOne.tubeMorseFunction (1 / 3) = cub :=
  add_sub_cancel_right _ _

/-- Helper for the model `extendedMorseComplexHalf`. -/
theorem Icc_subset_halfTube :
    Icc 0 1 ⊆ subIioTwo.tube (1 / 4) (1 / 4) ∩ subIoiNegOne.tube (1 / 4) (1 / 4) := by
  rw [halfTube_eq]
  exact Icc_subset_Ioo (by norm_num) (by norm_num)

/-- A model of `ExtendedMorseComplex`: `hom_M(Y₀, Y₁)` for
`Y₀ = ((-∞, 2), (x - 2)², max(x - 2, 0))`, `Y₁ = ((-1, ∞), (x + 1)², max(-1 - x, 0))` (`∂Y₀ = {2}`,
`∂Y₁ = {-1}`) at all levels `1/4`: `T₀ ∩ T₁ = (-1/2, 3/2)`, `cl(T₀ ∩ T₁) = [-1/2, 3/2]` compact,
ends `E₀ = {3/2}` (at distance `1/2` from `∂Y₀`) and `E₁ = {-1/2}`, no side on the closure. The
perturbation `f̃₀ = cub + f₁` (not near `f₀`, recorded wideness) gives `f̃₀ - f₁ = cub`, the
standard metric, `w = ∇cub = x - x²` inward along `E₀` (`dm₀(w) = 3/4`), outward along `E₁`
(`dm₁(w) = -3/4`), the trivial `L`; generators `0` (index `0`) and `1` (index `1`), one flow line of
induced sign `1`, `m₁ 0 = 1` (`μ₁ ≠ 0`): the complex is acyclic, as
`H*([-1/2, 3/2], {3/2}) = 0 = H(Ω(T₀ ∩ T₁, E₀ ∪ S₁))`.
Catalogue: rt-def-morse-complex-morphisms-extended-m. -/
def extendedMorseComplexHalf : subIioTwo.ExtendedMorseComplex subIoiNegOne Unit where
  η₀ := 1 / 4
  κ₀ := 1 / 4
  η₁ := 1 / 4
  κ₁ := 1 / 4
  pole₁ := 1 / 3
  pos := by norm_num
  lt_pole₁ := by norm_num
  areSmallLevels₁ := by
    refine ⟨_, ComplementaryLemmas.Line.isConormalOfStratification allSets (fun _ => trivial) 2
      ⟨{-1}, (ComplementaryLemmas.Line.preimage_side_neg_one 2).symm⟩,
      ComplementaryLemmas.Line.areSmallLevels_sq ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, Real.lt_sqrt_of_sq_lt (by norm_num)⟩ (fun x hx => ?_) (fun x hx => ?_)
        fun x hx => ?_⟩
    · rcases ComplementaryLemmas.Line.eq_or_mfderiv_eq_zero hx with rfl | h
      · exact fun h => by
          have h1 : ((2 : ℝ) - -1) ^ 2 < 1 := h.2
          norm_num at h1
      · rw [eq_of_mfderiv_sq_sub h]
        exact fun h => by
          have h1 : (0 : ℝ) < (-1 - -1) ^ 2 := h.1
          norm_num at h1
    · rcases ComplementaryLemmas.Line.eq_or_mfderiv_eq_zero hx with rfl | h
      · exact (max_eq_right (by norm_num : (-1 : ℝ) - 2 ≤ 0)).le
      · exact max_le_zero_of_mfderiv (g := fun y => -1 - y) ((hasDerivAt_id' x).const_sub (-1))
          (by norm_num) h
    · have h1 : max (-1 - x) 0 = -1 - x :=
        max_eq_left ((lt_max_iff.1 hx).resolve_right (lt_irrefl 0)).le
      show (x - -1) ^ 2 = max (-1 - x) 0 ^ 2
      rw [h1]
      ring
  areSmallLevels₀ := by
    refine ComplementaryLemmas.Line.areSmallLevels_sq ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, Real.lt_sqrt_of_sq_lt (by norm_num)⟩ (fun x hx => ?_) (fun x hx => ?_)
      fun x hx => ?_
    · rcases eq_or_mfderiv_eq_zero_half hx with rfl | h
      · exact fun h => by
          have h1 : ((-1 / 2 : ℝ) - 2) ^ 2 < 1 := h.2
          norm_num at h1
      · rw [eq_of_mfderiv_sq_sub h]
        exact fun h => by
          have h1 : (0 : ℝ) < (2 - 2) ^ 2 := h.1
          norm_num at h1
    · rcases eq_or_mfderiv_eq_zero_half hx with rfl | h
      · exact (max_eq_right (by norm_num : (-1 / 2 : ℝ) - 2 ≤ 0)).le
      · exact max_le_zero_of_mfderiv (g := fun y => y - 2) ((hasDerivAt_id' x).sub_const 2)
          one_ne_zero h
    · have h1 : max (x - 2) 0 = x - 2 :=
        max_eq_left ((lt_max_iff.1 hx).resolve_right (lt_irrefl 0)).le
      show (x - 2) ^ 2 = max (x - 2) 0 ^ 2
      rw [h1]
  isCompact_closure := by rw [closure_halfTube]; exact isCompact_Icc
  perturbation := cub + subIoiNegOne.tubeMorseFunction (1 / 3)
  contMDiffAt_perturbation x _ := by
    rw [halfF]
    exact contDiff_cub.contMDiff.contMDiffAt
  metric := stdMetric
  gradient := by
    rw [halfF]
    refine ⟨fun x => (cubGrad x : ℝ), fun x _ w => (stdMetric_inner x (cubGrad x) w).trans
      (mfderiv_cub x w).symm, isMorseSmaleOn_cub _, fun x hx => ⟨fun h => ?_, fun h => ?_,
      fun h => ?_, fun h => ?_⟩⟩ <;> rw [closure_halfTube] at hx
    · change (x - 2) ^ 2 = 1 / 4 at h
      have hx' : x = 3 / 2 := by nlinarith [hx.1, hx.2]
      subst hx'
      have hd : HasDerivAt subIioTwo.boundaryDefiningFunction (-1) (3 / 2) :=
        (((hasDerivAt_id' (3 / 2 : ℝ)).sub_const 2).pow 2).congr_deriv (by norm_num)
      show (0 : ℝ) < mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) subIioTwo.boundaryDefiningFunction (3 / 2)
        (cubGrad (3 / 2))
      rw [mfderiv_apply_of_hasDerivAt hd]
      norm_num [cubGrad]
    · change max (x - 2) 0 = 1 / 4 at h
      rw [max_eq_right (by linarith [hx.2])] at h
      norm_num at h
    · change (x - -1) ^ 2 = 1 / 4 at h
      have hx' : x = -1 / 2 := by nlinarith [hx.1, hx.2]
      subst hx'
      have hd : HasDerivAt subIoiNegOne.boundaryDefiningFunction 1 (-1 / 2) :=
        (((hasDerivAt_id' (-1 / 2 : ℝ)).sub_const (-1)).pow 2).congr_deriv (by norm_num)
      exact lt_of_eq_of_lt (α := ℝ) (mfderiv_apply_of_hasDerivAt hd _) (by norm_num [cubGrad])
    · change max (-1 - x) 0 = 1 / 4 at h
      rw [max_eq_right (by linarith [hx.1])] at h
      norm_num at h
  orientation _ := realOrientation _
  twist := trivialCocycle _
  isRelativeOrientation := ⟨fun _ _ _ => 1, fun _ _ _ => 1,
    ComplementaryLemmas.isRelativeOrientation_of_isOpen isOpen_Iio (fun x hx => by
      have h1 : 1 / 4 < (x - 2) ^ 2 := hx.1
      have h2 := (le_max_left _ _).trans_lt (show max (x - 2) 0 < 1 / 4 from hx.2)
      exact mem_Iio.2 (by nlinarith)) inter_subset_left,
    ComplementaryLemmas.isRelativeOrientation_of_isOpen isOpen_Ioi (fun x hx =>
      mem_Ioi.2 (by linarith [tube_subIoiNegOne (le_of_lt hx.1) (le_of_lt hx.2)]))
      inter_subset_right, fun _ _ _ _ => (mul_one 1).symm⟩
  chart _ := ()
  mem_chart _ := trivial
  μ₁ := cubMu _ _ (mem_criticalPoints_cub halfF
    (Icc_subset_halfTube (right_mem_Icc.2 zero_le_one)) (Or.inr rfl))
  isMorseDifferential := isTwistedMorseDifferential_cubMu halfF Icc_subset_halfTube _
  μ₁_comp_μ₁ := cubMu_comp_cubMu _

/-- Non-degeneracy (MODEL `extendedMorseComplexHalf`): its differential is not `0`, on a compact
`cl(T₀ ∩ T₁)` with genuine ends. Catches a model whose structure map is forced to vanish.
Catalogue: rt-def-morse-complex-morphisms-extended-m. -/
theorem extendedMorseComplexHalf_μ₁_ne_zero : extendedMorseComplexHalf.μ₁ ≠ 0 := by
  intro h
  have h1 : (1 : ℝ) ∈ criticalPoints 𝓘(ℝ, ℝ)
      (subIioTwo.tube (1 / 4) (1 / 4) ∩ subIoiNegOne.tube (1 / 4) (1 / 4))
      ((cub + subIoiNegOne.tubeMorseFunction (1 / 3)) -
        subIoiNegOne.tubeMorseFunction (1 / 3)) :=
    mem_criticalPoints_cub halfF (Icc_subset_halfTube (right_mem_Icc.2 zero_le_one)) (Or.inr rfl)
  have h0 : (0 : ℝ) ∈ criticalPoints 𝓘(ℝ, ℝ)
      (subIioTwo.tube (1 / 4) (1 / 4) ∩ subIoiNegOne.tube (1 / 4) (1 / 4))
      ((cub + subIoiNegOne.tubeMorseFunction (1 / 3)) -
        subIoiNegOne.tubeMorseFunction (1 / 3)) :=
    mem_criticalPoints_cub halfF (Icc_subset_halfTube (left_mem_Icc.2 zero_le_one)) (Or.inl rfl)
  have := congrArg (fun μ => μ ⟨0, h0⟩ ⟨1, h1⟩) h
  simp only [extendedMorseComplexHalf, cubMu, if_pos] at this
  have h2 := Finsupp.single_eq_same (a := Subtype.mk 1 h1) (b := (1 : ℤ))
  exact one_ne_zero (h2.symm.trans this)

end ExtModel

end ExtModel

section MorModel

namespace MorModel

open ExtModel

/-- `(ℝ, m)` for `m > 0` smooth is an object of `Open(ℝ)`. -/
def openUniv (m : ℝ → ℝ) (hpos : ∀ x, 0 < m x) (hm : ContDiff ℝ ∞ m) :
    OpenWithDefiningFunction allSets 𝓘(ℝ, ℝ) ℝ where
  carrier := univ
  mem_sets := trivial
  definingFunction := m
  isDefiningFunction := ⟨fun x => (hpos x).le, by ext x; simp [(hpos x).ne']⟩
  continuous_definingFunction := hm.continuous
  contMDiffOn_definingFunction := hm.contMDiff.contMDiffOn
  graph_mem_sets := trivial

/-- The object `(ℝ, 1)` of `Open(ℝ)`. -/
def openUnivOne : OpenWithDefiningFunction allSets 𝓘(ℝ, ℝ) ℝ :=
  openUniv (fun _ => 1) (fun _ => one_pos) contDiff_const

/-- The object `(ℝ, e^{x²/2 - x³/3})` of `Open(ℝ)`. -/
def openUnivCub : OpenWithDefiningFunction allSets 𝓘(ℝ, ℝ) ℝ :=
  openUniv (fun x => Real.exp (cub x)) (fun _ => Real.exp_pos _)
    (Real.contDiff_exp.comp contDiff_cub)

/-- `m = 1` has a critical point (every point is one) in `{0 < m ≤ η}` once `η ≥ 1`, so the
level bound forces `η₀ < 1` on `U₀ = (ℝ, 1)`. -/
theorem η₀_lt_one_of_univOne {U₁ : OpenWithDefiningFunction allSets 𝓘(ℝ, ℝ) ℝ}
    (P : OpenWithDefiningFunction.MorsePair openUnivOne U₁) : P.η₀ < 1 :=
  not_le.1 fun h => MorsePair.mfderiv_ne_zero_of_le_η₀ P (x := 0) (show (0 : ℝ) < 1 from one_pos) h
    mfderiv_const

/-- Compactness of `{m₀ ≥ η₀, m₁ ≥ η₁}` forces `η₀ > 1` (for
`η₀ ≤ 1` the region `{e^{cub} ≥ η₁}` is unbounded below), and the level bound of Lemma 3.2.4
forces `η₀ < 1` (`m₀ = 1` is critical everywhere). Without the level bound the pair is admitted at
`η₀ > 1` with the zero complex; without compactness, at `η₀ = η₁ = 1/2`, `ε₀ = 1` with an acyclic
complex; both against `H⁰(hom_{Open}) = H⁰(Ω(ℝ)) = ℝ`. Since `MorsePair` has the field
`isCompact_closure`, the pair is also excluded by `cl(U₀ ∩ U₁) = ℝ` alone, so this does not isolate either field; the level bound is tested on a compact `cl(U₀ ∩ U₁)` by
`η₀_lt_mLeft_critical`.
Catalogue: rt-con-morse-a∞-category-mor. -/
theorem isEmpty_morsePair_univOne_univCub :
    IsEmpty (OpenWithDefiningFunction.MorsePair openUnivOne openUnivCub) := by
  refine ⟨fun P => ?_⟩
  obtain ⟨N, hN⟩ := P.isCompact_region.bddBelow
  obtain ⟨x, hx, hc⟩ := exists_le_lt_exp_cub (N - 1) P.η₁
  have := hN (show x ∈ {x | P.η₀ ≤ openUnivOne.definingFunction x ∧
    P.η₁ ≤ openUnivCub.definingFunction x} from ⟨(η₀_lt_one_of_univOne P).le, hc.le⟩)
  linarith

/-- The level bound forces `η₀, η₁ < 1` (`m = 1` is critical
everywhere), so the region `{1 ≥ η₀, 1 ≥ η₁}` is all of `ℝ`, which is not compact. Without the
level bound, `η₀ = η₁ = 2` gives an empty compact region, no generators and `hom_{Mor} = 0`,
against `H⁰(hom_{Open}) = H⁰(Ω(ℝ)) = ℝ`. Since `MorsePair` has the field `isCompact_closure`, the
pair is also excluded by `cl(U₀ ∩ U₁) = ℝ` alone, so it does not isolate the level bound;
the level bound is tested on a compact `cl(U₀ ∩ U₁)` by `η₀_lt_mLeft_critical`.
Catalogue: rt-con-morse-a∞-category-mor. -/
theorem isEmpty_morsePair_univOne_univOne :
    IsEmpty (OpenWithDefiningFunction.MorsePair openUnivOne openUnivOne) := by
  refine ⟨fun P => ?_⟩
  have h₀ := η₀_lt_one_of_univOne P
  have h₁ : P.η₁ < 1 :=
    not_le.1 fun h => MorsePair.mfderiv_ne_zero_of_le_η₁ P (x := 0)
      (show (0 : ℝ) < 1 from one_pos) h
      mfderiv_const
  have hr : {x | P.η₀ ≤ openUnivOne.definingFunction x ∧
      P.η₁ ≤ openUnivOne.definingFunction x} = univ :=
    eq_univ_of_forall fun _ => ⟨h₀.le, h₁.le⟩
  exact noncompact_univ ℝ (hr ▸ P.isCompact_region)

/-- The object `(ℝ, eˣ)` of `Open(ℝ)`. -/
def openUnivExp : OpenWithDefiningFunction allSets 𝓘(ℝ, ℝ) ℝ :=
  openUniv Real.exp Real.exp_pos Real.contDiff_exp

/-- The object `(ℝ, e⁻ˣ)` of `Open(ℝ)`. -/
def openUnivExpNeg : OpenWithDefiningFunction allSets 𝓘(ℝ, ℝ) ℝ :=
  openUniv (fun x => Real.exp (-x)) (fun _ => Real.exp_pos _)
    (Real.contDiff_exp.comp contDiff_neg)

/-- Characterisation (compactness of `cl(U₀ ∩ U₁)`, the source's compact `X`): there is no
`MorsePair` on `(U₀, U₁) = ((ℝ, eˣ), (ℝ, e⁻ˣ))`, since `cl(U₀ ∩ U₁) = ℝ` is not compact. Without
the field the pair is admitted at `η₀ = η₁ = 1/2`, `ε₀ = 1`, standard metric: the region
`[-log 2, log 2]` is compact, neither `mᵢ` has a critical point (the level bound holds), and
`ε₀f₀ - f₁ = (ε₀ + 1)x` has no critical point for any choice, so `hom_{Mor} = 0`, against
`H⁰(hom_{Open}) = H⁰(Ω(ℝ)) = ℝ` (the closed `0`-form `1`).
Catalogue: rt-con-morse-a∞-category-mor. -/
theorem isEmpty_morsePair_univExp_univExpNeg :
    IsEmpty (OpenWithDefiningFunction.MorsePair openUnivExp openUnivExpNeg) := by
  refine ⟨fun P => ?_⟩
  have h := P.isCompact_closure
  change IsCompact (closure ((univ : Set ℝ) ∩ univ)) at h
  rw [inter_self, closure_univ] at h
  exact noncompact_univ ℝ h

/-- The grading function `-cub`. -/
def negCub (x : ℝ) : ℝ := -cub x

/-- Helper for the model `morseComplexLR`. -/
theorem hasDerivAt_negCub (x : ℝ) : HasDerivAt negCub (-cubGrad x) x :=
  (hasDerivAt_cub x).neg

/-- The derivative of `F : ℝ → ℝ` as a manifold map. -/
theorem mfderiv_of_hasDerivAt {F F' : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (F' x) x) (x w : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) F x w = F' x * w := by
  rw [mfderiv_eq_fderiv]
  change (fderiv ℝ F x : ℝ →L[ℝ] ℝ) w = _
  rw [(hF x).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    mul_comm]

/-- Helper for the model `morseComplexLR`. -/
theorem eq_zero_or_one_of_mfderiv_negCub {x : ℝ}
    (h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) negCub x = 0) : x = 0 ∨ x = 1 := by
  have h1 : -cubGrad x * 1 = 0 := by rw [← mfderiv_of_hasDerivAt hasDerivAt_negCub, h]; rfl
  have : x * (1 - x) = 0 := by simp only [cubGrad] at h1; linarith
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- Helper for the model `morseComplexLR`. -/
theorem mfderiv_negCub_eq_zero {x : ℝ} (h : x = 0 ∨ x = 1) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) negCub x = 0 := by
  refine ContinuousLinearMap.ext fun w => (mfderiv_of_hasDerivAt hasDerivAt_negCub x w).trans ?_
  rcases h with rfl | rfl <;> norm_num [cubGrad] <;> exact zero_mul (M₀ := ℝ) w

/-- The chart Hessian of `-cub` at `p` is `(2p - 1) v w`. -/
theorem hessian_negCub_apply (p v w : ℝ) :
    fderiv ℝ (fderiv ℝ (negCub ∘ (extChartAt 𝓘(ℝ, ℝ) p).symm)) (extChartAt 𝓘(ℝ, ℝ) p p) v w =
      (2 * p - 1) * v * w := by
  have hD : fderiv ℝ (negCub ∘ (extChartAt 𝓘(ℝ, ℝ) p).symm) =
      fun x => (-cubGrad x) • (1 : ℝ →L[ℝ] ℝ) := by
    funext x
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      Function.comp_id, (hasDerivAt_negCub x).hasFDerivAt.fderiv]
    ext
    simp
  have hg : HasDerivAt (fun x => -cubGrad x) (2 * p - 1) p := by
    have := ((hasDerivAt_id p).sub (hasDerivAt_pow 2 p)).neg
    exact this.congr_deriv (by norm_num)
  have h2 := (hg.smul_const (1 : ℝ →L[ℝ] ℝ)).hasFDerivAt
  rw [hD, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id, h2.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]
  ring

/-- `0`, the minimum of `cub`, is a maximum of `-cub`: index `1`. -/
theorem morseIndex_negCub_zero : morseIndex 𝓘(ℝ, ℝ) negCub 0 = 1 := by
  have h : IsGreatest {n | ∃ V : Submodule ℝ ℝ, Module.finrank ℝ V = n ∧
      ∀ v ∈ V, v ≠ 0 → secondDerivInChart 𝓘(ℝ, ℝ) negCub 0 v v < 0} 1 := by
    refine ⟨⟨⊤, by rw [finrank_top, Module.finrank_self], fun v _ hv => ?_⟩, ?_⟩
    · rw [secondDerivInChart, hessian_negCub_apply]
      have := sq_pos_of_ne_zero hv
      nlinarith
    · rintro n ⟨V, rfl, -⟩
      exact (Submodule.finrank_le V).trans (Module.finrank_self ℝ).le
  exact h.csSup_eq

/-- `1`, the maximum of `cub`, is a minimum of `-cub`: index `0`. -/
theorem morseIndex_negCub_one : morseIndex 𝓘(ℝ, ℝ) negCub 1 = 0 := by
  have hS : {n | ∃ V : Submodule ℝ ℝ, Module.finrank ℝ V = n ∧
      ∀ v ∈ V, v ≠ 0 → secondDerivInChart 𝓘(ℝ, ℝ) negCub 1 v v < 0} = {0} := by
    ext n
    constructor
    · rintro ⟨V, rfl, hV⟩
      have : V = ⊥ := (Submodule.eq_bot_iff V).2 fun v hv => by
        by_contra h
        have := hV v hv h
        rw [secondDerivInChart, hessian_negCub_apply] at this
        nlinarith [sq_nonneg v]
      subst this
      simp
    · rintro rfl
      exact ⟨⊥, finrank_bot ℝ ℝ, fun v hv h => (h ((Submodule.mem_bot ℝ).1 hv)).elim⟩
  rw [morseIndex, hS, csSup_singleton]

/-- `F` agrees with `-cub` near every point of `W`. -/
def IsLocNegCub (W : Set ℝ) (F : ℝ → ℝ) : Prop := ∀ x ∈ W, F =ᶠ[𝓝 x] negCub

/-- Helper for the model `morseComplexLR`. -/
theorem IsLocNegCub.hasDerivAt {W : Set ℝ} {F : ℝ → ℝ} (hF : IsLocNegCub W F) {x : ℝ}
    (hx : x ∈ W) : HasDerivAt F (-cubGrad x) x :=
  (hasDerivAt_negCub x).congr_of_eventuallyEq (hF x hx)

/-- The critical points of `F` in `W` are those of `-cub`. -/
theorem IsLocNegCub.eq_zero_or_one {W : Set ℝ} {F : ℝ → ℝ} (hF : IsLocNegCub W F) {x : ℝ}
    (hx : x ∈ W) (h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) F x = 0) : x = 0 ∨ x = 1 :=
  eq_zero_or_one_of_mfderiv_negCub (((hF x hx).mfderiv_eq).symm.trans h)

/-- The Morse index of `F` at a point of `W` is that of `-cub`. -/
theorem IsLocNegCub.morseIndex_eq {W : Set ℝ} {F : ℝ → ℝ} (hF : IsLocNegCub W F) {x : ℝ}
    (hx : x ∈ W) : morseIndex 𝓘(ℝ, ℝ) F x = morseIndex 𝓘(ℝ, ℝ) negCub x := by
  have h : secondDerivInChart 𝓘(ℝ, ℝ) F x = secondDerivInChart 𝓘(ℝ, ℝ) negCub x := by
    simp only [secondDerivInChart, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, id_eq]
    exact (hF x hx).fderiv.fderiv_eq
  simp only [morseIndex, h]

/-- A curve with `γ' = F'(γ)` is a `∇F`-trajectory for the standard metric. -/
theorem isGradientTrajectoryOn_of_hasDerivAt' {F F' : ℝ → ℝ} {γ : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (F' (γ t)) (γ t)) (h : ∀ t, HasDerivAt γ (F' (γ t)) t) :
    IsGradientTrajectoryOn 𝓘(ℝ, ℝ) stdMetric F γ univ := by
  intro t _
  refine ⟨(mdifferentiableAt_iff_differentiableAt.2 (h t).differentiableAt).mdifferentiableWithinAt,
    mdifferentiableAt_iff_differentiableAt.2 (hF t).differentiableAt, fun w => ?_⟩
  have hf : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ univ t = fderiv ℝ γ t := by
    rw [mfderivWithin_univ, mfderiv_eq_fderiv]
  have hv : (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ univ t (1 : ℝ) : ℝ) = F' (γ t) := by
    rw [hf]
    change (fderiv ℝ γ t : ℝ →L[ℝ] ℝ) (1 : ℝ) = F' (γ t)
    rw [(h t).hasFDerivAt.fderiv]
    simp
  exact (congrArg (fun v : ℝ => stdMetric.inner (γ t) v w) hv).trans
    ((stdMetric_inner _ _ _).trans (mfderiv_apply_of_hasDerivAt (hF t) _).symm)

/-- A `∇F`-trajectory for the standard metric has `γ' = F'(γ)`. -/
theorem hasDerivAt_of_isGradientTrajectoryOn' {F F' : ℝ → ℝ} {γ : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (F' (γ t)) (γ t))
    (h : IsGradientTrajectoryOn 𝓘(ℝ, ℝ) stdMetric F γ univ) (t : ℝ) :
    HasDerivAt γ (F' (γ t)) t := by
  obtain ⟨hd, -, hi⟩ := h t trivial
  have hd' : DifferentiableAt ℝ γ t :=
    mdifferentiableAt_iff_differentiableAt.1 (mdifferentiableWithinAt_univ.1 hd)
  have h1 := (stdMetric_inner (γ t) _ (1 : ℝ)).symm.trans ((hi (1 : ℝ)).trans
    (mfderiv_apply_of_hasDerivAt (hF t) (1 : ℝ)))
  rw [mul_one] at h1
  have h5 := (mul_one (M := ℝ) _).symm.trans h1
  have hf : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ univ t = fderiv ℝ γ t := by
    rw [mfderivWithin_univ, mfderiv_eq_fderiv]
  have h2 : deriv γ t = F' (γ t) := by
    show (fderiv ℝ γ t : ℝ →L[ℝ] ℝ) 1 = _
    rw [← hf]
    exact h5
  exact h2 ▸ hd'.hasDerivAt

/-- A curve with `γ' = F'(γ)` is a `∇F`-trajectory on `[0, ∞)`. -/
theorem isGradientTrajectoryOn_Ici' {F F' : ℝ → ℝ} {γ : ℝ → ℝ}
    (hF : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (F' (γ t)) (γ t)) (h : ∀ t, HasDerivAt γ (F' (γ t)) t) :
    IsGradientTrajectoryOn 𝓘(ℝ, ℝ) stdMetric F γ (Ici 0) := by
  intro t ht
  refine ⟨(mdifferentiableAt_iff_differentiableAt.2 (h t).differentiableAt).mdifferentiableWithinAt,
    mdifferentiableAt_iff_differentiableAt.2 (hF t ht).differentiableAt, fun w => ?_⟩
  have hv : (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ (Ici 0) t (1 : ℝ) : ℝ) = F' (γ t) := by
    rw [mfderivWithin_eq_fderivWithin]
    change (fderivWithin ℝ γ (Ici 0) t : ℝ →L[ℝ] ℝ) 1 = _
    rw [(h t).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 t ht)]
    simp
  exact (congrArg (fun v : ℝ => stdMetric.inner (γ t) v w) hv).trans
    ((stdMetric_inner _ _ _).trans (mfderiv_apply_of_hasDerivAt (hF t ht) _).symm)

/-- A `∇F`-trajectory on `[0, ∞)` has `γ' = F'(γ)` there. -/
theorem hasDerivWithinAt_of_isGradientTrajectoryOn_Ici' {F F' : ℝ → ℝ} {γ : ℝ → ℝ} {t : ℝ}
    (hF : HasDerivAt F (F' (γ t)) (γ t))
    (h : IsGradientTrajectoryOn 𝓘(ℝ, ℝ) stdMetric F γ (Ici 0)) (ht : t ∈ Ici 0) :
    HasDerivWithinAt γ (F' (γ t)) (Ici 0) t := by
  obtain ⟨hd, -, hi⟩ := h t ht
  have hd' : DifferentiableWithinAt ℝ γ (Ici 0) t :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.1 hd
  have h1 := (stdMetric_inner (γ t) _ (1 : ℝ)).symm.trans ((hi (1 : ℝ)).trans
    (mfderiv_apply_of_hasDerivAt hF (1 : ℝ)))
  have h2 : derivWithin γ (Ici 0) t = F' (γ t) := by
    have h3 : (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ (Ici 0) t (1 : ℝ) : ℝ) = F' (γ t) :=
      mul_right_cancel₀ (M₀ := ℝ) one_ne_zero h1
    rw [mfderivWithin_eq_fderivWithin] at h3
    exact h3
  exact h2 ▸ hd'.hasDerivWithinAt

/-- The reversed logistic curve `(1 + eᵗ)⁻¹`, the flow line of `x² - x` from `1` to `0`. -/
def negLogistic (t : ℝ) : ℝ := logistic (-t)

/-- Helper for the model `morseComplexLR`. -/
theorem hasDerivAt_negLogistic (t : ℝ) :
    HasDerivAt negLogistic (-cubGrad (negLogistic t)) t := by
  have h := (hasDerivAt_logistic (-t)).comp t (hasDerivAt_neg t)
  exact h.congr_deriv (by simp only [negLogistic]; ring)

/-- A flow line of `x² - x` from `1` to `0` is a time shift of `negLogistic`. -/
theorem exists_shift_negLogistic {γ : ℝ → ℝ} (h : ∀ t, HasDerivAt γ (-cubGrad (γ t)) t)
    (h1 : Tendsto γ atBot (𝓝 1)) (h0 : Tendsto γ atTop (𝓝 0)) :
    ∃ s : ℝ, ∀ t, γ t = negLogistic (t + s) := by
  have hδ : ∀ t, HasDerivAt (fun t => γ (-t)) (cubGrad ((fun t => γ (-t)) t)) t := fun t =>
    ((h (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
  obtain ⟨s, hs⟩ := exists_shift_logistic hδ (h0.comp tendsto_neg_atBot_atTop)
    (h1.comp tendsto_neg_atTop_atBot)
  refine ⟨-s, fun t => ?_⟩
  have := hs (-t)
  simp only [neg_neg] at this
  rw [this, negLogistic]
  congr 1
  ring

/-- `[0, 1)` lies in the stable manifold of the maximum `0` of `F = -cub` near `W`. -/
theorem Ico_subset_stableManifold_negCub {W : Set ℝ} {F : ℝ → ℝ} (hW : Icc 0 1 ⊆ W)
    (hF : IsLocNegCub W F) : Ico 0 1 ⊆ stableManifold 𝓘(ℝ, ℝ) stdMetric W F 0 := by
  intro y hy
  refine ⟨hW (Ico_subset_Icc_self hy), ?_⟩
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · refine ⟨fun _ => 0, rfl, fun _ _ => hW (left_mem_Icc.2 zero_le_one),
      isGradientTrajectoryOn_Ici' (F' := fun x => -cubGrad x)
        (fun _ _ => hF.hasDerivAt (hW (left_mem_Icc.2 zero_le_one))) fun t => ?_,
      tendsto_const_nhds⟩
    exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by norm_num [cubGrad])
  · set s := -Real.log (y / (1 - y))
    refine ⟨fun t => negLogistic (t + s), by simp [s, negLogistic, logistic_log ⟨hy0, hy.2⟩],
      fun t _ => hW (Ioo_subset_Icc_self (logistic_mem _)),
      isGradientTrajectoryOn_Ici' (F' := fun x => -cubGrad x)
        (fun _ _ => hF.hasDerivAt (hW (Ioo_subset_Icc_self (logistic_mem _)))) fun t =>
        (hasDerivAt_negLogistic (t + s)).comp_add_const t s,
      (tendsto_logistic_atBot.comp tendsto_neg_atTop_atBot).comp
        (tendsto_atTop_add_const_right _ s tendsto_id)⟩

/-- The stable manifold of the minimum `1` of `F = -cub` near `W` is `{1}`. -/
theorem stableManifold_negCub_one_subset {W : Set ℝ} {F : ℝ → ℝ} (hF : IsLocNegCub W F) :
    stableManifold 𝓘(ℝ, ℝ) stdMetric W F 1 ⊆ {1} := by
  rintro y ⟨-, γ, rfl, hmaps, hg, hlim⟩
  have hd : ∀ t ∈ Iic (0 : ℝ),
      HasDerivWithinAt (fun t => γ (-t)) (cubGrad (γ (-t))) (Iic 0) t := by
    intro t ht
    have ht' : -t ∈ Ici (0 : ℝ) := mem_Ici.2 (neg_nonneg.2 (mem_Iic.1 ht))
    have h1 := hasDerivWithinAt_of_isGradientTrajectoryOn_Ici' (F' := fun x => -cubGrad x)
      (hF.hasDerivAt (hmaps ht')) hg ht'
    have h2 := h1.comp t (hasDerivAt_neg t).hasDerivWithinAt
      (fun u (hu : u ∈ Iic (0 : ℝ)) => mem_Ici.2 (neg_nonneg.2 (mem_Iic.1 hu)))
    exact h2.congr_deriv (by ring)
  exact eq_one_of_mem_unstable (y := γ 0) ⟨fun t => γ (-t),
    isMIntegralCurveOn_of_hasDerivWithinAt hd, by simp, hlim.comp tendsto_neg_atBot_atTop⟩

/-- The negative spaces of `F = -cub` near `W` at its critical points. -/
theorem stableTangentSpace_negCub {W : Set ℝ} {F : ℝ → ℝ} (hW : Icc 0 1 ⊆ W)
    (hF : IsLocNegCub W F) :
    stableTangentSpace 𝓘(ℝ, ℝ) stdMetric W F 1 1 = ⊥ ∧
      stableTangentSpace 𝓘(ℝ, ℝ) stdMetric W F 0 0 = ⊤ := by
  refine ⟨stableTangentSpace_eq_bot (stableManifold_negCub_one_subset hF),
    stableTangentSpace_eq_top (z := 1 / 2) (by norm_num) ?_⟩
  rw [segment_eq_Icc (by norm_num)]
  exact (Icc_subset_Ico_right (by norm_num)).trans (Ico_subset_stableManifold_negCub hW hF)

/-- The sign of the reversed logistic line from `1` to `0` induced by `realOrientation`
is `-1`. -/
theorem isInducedSign_negCub {W : Set ℝ} {F : ℝ → ℝ} (hW : Icc 0 1 ⊆ W) (hF : IsLocNegCub W F)
    (s : ℝ) : IsInducedSign 𝓘(ℝ, ℝ) stdMetric W F (p := 1) (q := 0) (realOrientation _)
      (realOrientation _) (fun t => negLogistic (t + s)) (-1) := by
  obtain ⟨h1, h0⟩ := stableTangentSpace_negCub hW hF
  have hd : ∀ t, HasDerivAt (fun t => negLogistic (t + s)) (-cubGrad (negLogistic (t + s))) t :=
    fun t => (hasDerivAt_negLogistic (t + s)).comp_add_const t s
  have hc : Continuous fun t => negLogistic (t + s) :=
    continuous_logistic.comp (continuous_id.add continuous_const).neg
  refine ⟨0, fun _ _ => -1, fun i => i.elim0, fun _ => -1, 1, -1, fun t => ?_, fun t _ => ?_,
    fun _ => LinearIndependent.of_subsingleton (ι := Fin 1) (i := 0) (by norm_num),
    fun _ => continuous_tangentBundle_mk hc
      continuous_const, fun i => i.elim0, fun _ => tendsto_tangentBundle_mk
      ((tendsto_logistic_atBot.comp tendsto_neg_atTop_atBot).comp
        (tendsto_atTop_add_const_right _ s tendsto_id)) tendsto_const_nhds,
    isOrientedBasis_realOrientation_bot h1 _, ?_, by norm_num⟩
  · have hpos : 0 < cubGrad (negLogistic (t + s)) := cubGrad_pos (logistic_mem _)
    refine ⟨1 / cubGrad (negLogistic (t + s)), by positivity, ?_⟩
    rw [mfderiv_apply_one_of_hasDerivAt (hd t)]
    change (-1 : ℝ) = 1 / cubGrad (negLogistic (t + s)) * -cubGrad (negLogistic (t + s))
    rw [one_div, mul_neg, inv_mul_cancel₀ hpos.ne']
  · have htop : stableTangentSpace 𝓘(ℝ, ℝ) stdMetric W F 0 (negLogistic (t + s)) = ⊤ :=
      stableTangentSpace_eq_top_of_mem_nhds (mem_of_superset (Ioo_mem_nhds
        (logistic_mem (-(t + s))).1 (logistic_mem (-(t + s))).2)
        (Ioo_subset_Ico_self.trans (Ico_subset_stableManifold_negCub hW hF)))
    show (-1 : ℝ) ∈ stableTangentSpace 𝓘(ℝ, ℝ) stdMetric W F 0 (negLogistic (t + s))
    rw [htop]
    trivial
  · have := isOrientedBasis_realOrientation_top h0 (by norm_num : (-1 : ℝ) ≠ 0)
    rwa [if_neg (by norm_num)] at this

/-- An induced sign is `±1`. -/
theorem isInducedSign_eq_one_or_neg_one {W : Set ℝ} {F : ℝ → ℝ} {p q : ℝ}
    {op : MorseOrientation 𝓘(ℝ, ℝ) stdMetric W F p} {oq : MorseOrientation 𝓘(ℝ, ℝ) stdMetric W F q}
    {γ : ℝ → ℝ} {s : ℤ} (h : IsInducedSign 𝓘(ℝ, ℝ) stdMetric W F op oq γ s) : s = 1 ∨ s = -1 := by
  obtain ⟨k, e, b, c, sp, sq, h1, h2, h3, h4, h5, h6, hp, hq, hs⟩ := h
  subst hs
  rcases IsOrientedBasis.eq_one_or_neg_one hp with rfl | rfl <;>
    rcases IsOrientedBasis.eq_one_or_neg_one hq with rfl | rfl <;>
    norm_num

/-- A flow line of `F = -cub` near `W` in `W` satisfies `γ' = x² - x`. -/
theorem hasDerivAt_of_flow {W : Set ℝ} {F : ℝ → ℝ} (hF : IsLocNegCub W F) {γ : ℝ → ℝ}
    (hg : IsGradientTrajectoryOn 𝓘(ℝ, ℝ) stdMetric F γ univ) (hm : MapsTo γ univ W) (t : ℝ) :
    HasDerivAt γ (-cubGrad (γ t)) t :=
  hasDerivAt_of_isGradientTrajectoryOn' (F' := fun x => -cubGrad x)
    (fun t => hF.hasDerivAt (hm (mem_univ t))) hg t

/-- `negLogistic` is a flow line of `F = -cub` near `W ⊇ [0, 1]` from `1` to `0`. -/
theorem flow_negLogistic {W : Set ℝ} {F : ℝ → ℝ} (hW : Icc 0 1 ⊆ W) (hF : IsLocNegCub W F) :
    IsGradientTrajectoryOn 𝓘(ℝ, ℝ) stdMetric F negLogistic univ ∧ MapsTo negLogistic univ W ∧
      Tendsto negLogistic atBot (𝓝 1) ∧ Tendsto negLogistic atTop (𝓝 0) :=
  ⟨isGradientTrajectoryOn_of_hasDerivAt' (F' := fun x => -cubGrad x)
      (fun _ => hF.hasDerivAt (hW (Ioo_subset_Icc_self (logistic_mem _)))) hasDerivAt_negLogistic,
    fun _ _ => hW (Ioo_subset_Icc_self (logistic_mem _)),
    tendsto_logistic_atTop.comp tendsto_neg_atBot_atTop,
    tendsto_logistic_atBot.comp tendsto_neg_atTop_atBot⟩

/-- The rigid flow lines of `F = -cub` near `W ⊇ [0, 1]` from `1` to `0`: one, the
reversed logistic curve; its count for `realOrientation` is `-1`. -/
theorem isSignedFlowCount_negCub {W : Set ℝ} {F : ℝ → ℝ} (hW : Icc 0 1 ⊆ W)
    (hF : IsLocNegCub W F) :
    IsSignedFlowCount 𝓘(ℝ, ℝ) stdMetric W F 1 0 (realOrientation _) (realOrientation _)
      (-1) := by
  refine ⟨{negLogistic}, fun _ => -1, fun γ hγ => ?_, fun γ hγ => ?_, by simp⟩
  · rw [Finset.mem_singleton] at hγ
    subst hγ
    refine ⟨flow_negLogistic hW hF, ?_⟩
    have := isInducedSign_negCub hW hF 0
    simp only [add_zero] at this
    exact this
  · obtain ⟨hg, hm, h1, h0⟩ := hγ
    exact ⟨negLogistic, ⟨Finset.mem_singleton_self _, exists_shift_negLogistic
      (hasDerivAt_of_flow hF hg hm) h1 h0⟩, fun γ' h => Finset.mem_singleton.1 h.1⟩

/-- A signed count of the `F = -cub` flow lines from `1` to `0` is its one line's induced
sign. -/
theorem exists_isInducedSign_negCub {W : Set ℝ} {F : ℝ → ℝ} (hW : Icc 0 1 ⊆ W)
    (hF : IsLocNegCub W F)
    {op : MorseOrientation 𝓘(ℝ, ℝ) stdMetric W F 1}
    {oq : MorseOrientation 𝓘(ℝ, ℝ) stdMetric W F 0} {c : ℤ}
    (h : IsSignedFlowCount 𝓘(ℝ, ℝ) stdMetric W F 1 0 op oq c) :
    ∃ γ : ℝ → ℝ, (∀ t, HasDerivAt γ (-cubGrad (γ t)) t ∧ γ t ∈ Ioo 0 1) ∧
      IsInducedSign 𝓘(ℝ, ℝ) stdMetric W F op oq γ c := by
  obtain ⟨T, sign, hT, huniq, rfl⟩ := h
  obtain ⟨γ₀, ⟨hγ₀, -⟩, hγ₀u⟩ := huniq negLogistic (flow_negLogistic hW hF)
  have hT1 : T = {γ₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨hγ₀, fun γ hγ => by
    obtain ⟨⟨hg, hm, h1, h0⟩, -⟩ := hT γ hγ
    obtain ⟨s, hs⟩ := exists_shift_negLogistic (hasDerivAt_of_flow hF hg hm) h1 h0
    exact hγ₀u γ ⟨hγ, -s, fun t => by rw [hs, neg_add_cancel_right]⟩⟩
  rw [hT1, Finset.sum_singleton]
  obtain ⟨⟨hg, hm, h1, h0⟩, hs⟩ := hT γ₀ hγ₀
  have hd := hasDerivAt_of_flow hF hg hm
  obtain ⟨σ, hσ⟩ := exists_shift_negLogistic hd h1 h0
  exact ⟨γ₀, fun t => ⟨hd t, by rw [hσ t]; exact logistic_mem _⟩, hs⟩

/-- Every signed count of the `F = -cub` flow lines from `1` to `0` is `±1`. -/
theorem eq_one_or_neg_one_of_isSignedFlowCount_negCub {W : Set ℝ} {F : ℝ → ℝ}
    (hW : Icc 0 1 ⊆ W) (hF : IsLocNegCub W F)
    {op : MorseOrientation 𝓘(ℝ, ℝ) stdMetric W F 1}
    {oq : MorseOrientation 𝓘(ℝ, ℝ) stdMetric W F 0} {c : ℤ}
    (h : IsSignedFlowCount 𝓘(ℝ, ℝ) stdMetric W F 1 0 op oq c) : c = 1 ∨ c = -1 := by
  obtain ⟨γ, -, hs⟩ := exists_isInducedSign_negCub hW hF h
  exact isInducedSign_eq_one_or_neg_one hs

/-- The count of the `F = -cub` lines from `1` to `0` is `ε(oₚ, ∅) ε(o_q, (x))`, `x < 0`. -/
theorem exists_of_isSignedFlowCount_negCub {W : Set ℝ} {F : ℝ → ℝ} (hW : Icc 0 1 ⊆ W)
    (hF : IsLocNegCub W F)
    {op : MorseOrientation 𝓘(ℝ, ℝ) stdMetric W F 1}
    {oq : MorseOrientation 𝓘(ℝ, ℝ) stdMetric W F 0} {c : ℤ}
    (h : IsSignedFlowCount 𝓘(ℝ, ℝ) stdMetric W F 1 0 op oq c) :
    ∃ (b : Fin 0 → ℝ) (x : ℝ) (sp sq : ℤ), x < 0 ∧ IsOrientedBasis op b sp ∧
      IsOrientedBasis oq (fun _ : Fin 1 => x) sq ∧ c = sp * sq := by
  obtain ⟨γ, hγ, k, e, b, cf, sp, sq, he, -, -, -, -, hlim, hsp, hsq, hs⟩ :=
    exists_isInducedSign_negCub hW hF h
  have hk : k = 0 := hsp.fst.trans (by rw [(stableTangentSpace_negCub hW hF).1, finrank_bot])
  subst hk
  have hneg : ∀ t, e t 0 < 0 := by
    intro t
    obtain ⟨a, ha, hea⟩ := he t
    rw [hea, mfderiv_apply_one_of_hasDerivAt (hγ t).1]
    change a * -cubGrad (γ t) < 0
    have := cubGrad_pos (hγ t).2
    nlinarith
  have hle : cf 0 ≤ 0 :=
    le_of_tendsto' (tendsto_fiber_of_tendsto (hlim 0)) fun t => (hneg t).le
  have hcf : cf = fun _ => cf 0 := funext fun i => congrArg cf (Fin.fin_one_eq_zero i)
  rw [hcf] at hsq
  exact ⟨b, cf 0, sp, sq, lt_of_le_of_ne hle (IsOrientedBasis.ne_zero hsq 0), hsp, hsq, hs⟩

/-- Reversing the orientation at `1` negates the count of the lines to `0`. -/
theorem isSignedFlowCount_negCub_neg {W : Set ℝ} {F : ℝ → ℝ} (hW : Icc 0 1 ⊆ W)
    (hF : IsLocNegCub W F)
    {op : MorseOrientation 𝓘(ℝ, ℝ) stdMetric W F 1}
    {oq : MorseOrientation 𝓘(ℝ, ℝ) stdMetric W F 0} {c c' : ℤ}
    (h : IsSignedFlowCount 𝓘(ℝ, ℝ) stdMetric W F 1 0 op oq c)
    (h' : IsSignedFlowCount 𝓘(ℝ, ℝ) stdMetric W F 1 0 (-op) oq c') : c' = -c := by
  obtain ⟨b, x, sp, sq, hx, hp, hq, rfl⟩ := exists_of_isSignedFlowCount_negCub hW hF h
  obtain ⟨b', x', sp', sq', hx', hp', hq', rfl⟩ := exists_of_isSignedFlowCount_negCub hW hF h'
  have h1 : sp' = -sp :=
    IsOrientedBasis.sign_eq (IsOrientedBasis.neg hp) hp' (r := 1) one_pos fun i => i.elim0
  have h2 : sq' = sq :=
    IsOrientedBasis.sign_eq hq hq' (r := x' / x) (div_pos_of_neg_of_neg hx' hx) fun _ => by
    rw [smul_eq_mul, div_mul_cancel₀ _ hx.ne]
  rw [h1, h2]
  ring

/-- The critical points `0`, `1` of `F = -cub` near `W`. -/
theorem mem_criticalPoints_negCub {W : Set ℝ} {F : ℝ → ℝ} (hF : IsLocNegCub W F) {x : ℝ}
    (hx : x ∈ W) (h : x = 0 ∨ x = 1) : x ∈ criticalPoints 𝓘(ℝ, ℝ) W F :=
  ⟨hx, mdifferentiableAt_iff_differentiableAt.2 (hF.hasDerivAt hx).differentiableAt,
    ((hF x hx).mfderiv_eq).trans (mfderiv_negCub_eq_zero h)⟩

/-- The Morse differential of `-cub`: `⟨m₁ 1, 0⟩ = -1`, `m₁ 0 = 0`. -/
def negCubMu (W : Set ℝ) (F : ℝ → ℝ) (h0 : (0 : ℝ) ∈ criticalPoints 𝓘(ℝ, ℝ) W F) :
    criticalPoints 𝓘(ℝ, ℝ) W F → criticalPoints 𝓘(ℝ, ℝ) W F →₀ ℤ :=
  fun p => if p.1 = 1 then Finsupp.single ⟨0, h0⟩ (-1) else 0

/-- Helper for the model `morseComplexLR`. -/
theorem negCubMu_comp_negCubMu {W : Set ℝ} {F : ℝ → ℝ}
    (h0 : (0 : ℝ) ∈ criticalPoints 𝓘(ℝ, ℝ) W F) (p r : criticalPoints 𝓘(ℝ, ℝ) W F) :
    ((negCubMu W F h0 p).sum fun q c => c * negCubMu W F h0 q r) = 0 := by
  unfold negCubMu
  split_ifs with hp
  · rw [Finsupp.sum_single_index (by simp)]
    simp
  · simp

/-- Helper for the model `morseComplexLR`. -/
theorem isMorseDifferential_negCubMu {W : Set ℝ} {F : ℝ → ℝ} (hF : IsLocNegCub W F)
    (hW : Icc 0 1 ⊆ W) (h0 : (0 : ℝ) ∈ criticalPoints 𝓘(ℝ, ℝ) W F) :
    IsMorseDifferential 𝓘(ℝ, ℝ) stdMetric W F (fun _ => realOrientation _)
      (negCubMu W F h0) := by
  rintro ⟨p, hp⟩ ⟨q, hq⟩
  have hip := hF.morseIndex_eq hp.1
  have hiq := hF.morseIndex_eq hq.1
  rcases hF.eq_zero_or_one hp.1 hp.2.2 with rfl | rfl <;>
    rcases hF.eq_zero_or_one hq.1 hq.2.2 with rfl | rfl <;> dsimp only
  · rw [hip, morseIndex_negCub_zero, if_neg (by norm_num)]
    simp [negCubMu]
  · rw [hip, hiq, morseIndex_negCub_zero, morseIndex_negCub_one, if_neg (by norm_num)]
    simp [negCubMu]
  · rw [hip, hiq, morseIndex_negCub_zero, morseIndex_negCub_one, if_pos rfl]
    have : negCubMu W F h0 ⟨1, hp⟩ ⟨0, hq⟩ = -1 := by
      simp [negCubMu]
    rw [this]
    exact isSignedFlowCount_negCub hW hF
  · rw [hip, morseIndex_negCub_one, if_neg (by norm_num)]
    simp [negCubMu]

/-- `p(x) = x³/3 - x²/2 - x/4`, `log m₀` on `[-2, ∞)`. -/
def pLeft (x : ℝ) : ℝ := x ^ 3 / 3 - x ^ 2 / 2 - x / 4

/-- `m₀ = e^{p}·τ(x + 3)`, zero exactly on `(-∞, -3]`. -/
def mLeft (x : ℝ) : ℝ := Real.exp (pLeft x) * Real.smoothTransition (x + 3)

/-- `m₁ = e^{-x/4}·τ(4 - x)`, zero exactly on `[4, ∞)`. -/
def mRight (x : ℝ) : ℝ := Real.exp (-x / 4) * Real.smoothTransition (4 - x)

/-- Helper for the model `morseComplexLR`. -/
theorem contDiff_mLeft : ContDiff ℝ ∞ mLeft :=
  (Real.contDiff_exp.comp (by unfold pLeft; fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))

/-- Helper for the model `morseComplexLR`. -/
theorem contDiff_mRight : ContDiff ℝ ∞ mRight :=
  (Real.contDiff_exp.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

/-- Helper for the model `morseComplexLR`. -/
theorem mLeft_eq {x : ℝ} (hx : -2 ≤ x) : mLeft x = Real.exp (pLeft x) := by
  rw [mLeft, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- Helper for the model `morseComplexLR`. -/
theorem mRight_eq {x : ℝ} (hx : x ≤ 3) : mRight x = Real.exp (-x / 4) := by
  rw [mRight, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- `p(x) - p(-1) = (x + 1)((x - 5/4)²/3 + 1/16)`. -/
theorem pLeft_sub (x : ℝ) : pLeft x - pLeft (-1) = (x + 1) * ((x - 5 / 4) ^ 2 / 3 + 1 / 16) := by
  simp only [pLeft]; ring

/-- Helper for the model `morseComplexLR`. -/
theorem mLeft_lt {x : ℝ} (hx : x < -1) : mLeft x < Real.exp (pLeft (-1)) := by
  have h := pLeft_sub x
  have hq : 0 < (x - 5 / 4) ^ 2 / 3 + 1 / 16 := by positivity
  have : pLeft x < pLeft (-1) := by nlinarith
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.smoothTransition.le_one _)).trans_lt
    (Real.exp_lt_exp.2 this)

/-- Helper for the model `morseComplexLR`. -/
theorem le_mLeft {x : ℝ} (hx : -1 ≤ x) : Real.exp (pLeft (-1)) ≤ mLeft x := by
  rw [mLeft_eq (by linarith)]
  have h := pLeft_sub x
  have hq : 0 < (x - 5 / 4) ^ 2 / 3 + 1 / 16 := by positivity
  exact Real.exp_le_exp.2 (by nlinarith)

/-- Helper for the model `morseComplexLR`. -/
theorem lt_mLeft {x : ℝ} (hx : -1 < x) : Real.exp (pLeft (-1)) < mLeft x := by
  rw [mLeft_eq (by linarith)]
  have h := pLeft_sub x
  have hq : 0 < (x - 5 / 4) ^ 2 / 3 + 1 / 16 := by positivity
  exact Real.exp_lt_exp.2 (by nlinarith)

/-- Helper for the model `morseComplexLR`. -/
theorem mRight_lt {x : ℝ} (hx : 2 < x) : mRight x < Real.exp (-2 / 4) :=
  (mul_le_of_le_one_right (Real.exp_pos _).le (Real.smoothTransition.le_one _)).trans_lt
    (Real.exp_lt_exp.2 (by linarith))

/-- Helper for the model `morseComplexLR`. -/
theorem le_mRight {x : ℝ} (hx : x ≤ 2) : Real.exp (-2 / 4) ≤ mRight x := by
  rw [mRight_eq (by linarith)]
  exact Real.exp_le_exp.2 (by linarith)

/-- Helper for the model `morseComplexLR`. -/
theorem lt_mRight {x : ℝ} (hx : x < 2) : Real.exp (-2 / 4) < mRight x := by
  rw [mRight_eq (by linarith)]
  exact Real.exp_lt_exp.2 (by linarith)

/-- The object `((-3, ∞), e^{p}·τ(x + 3))` of `Open(ℝ)`, `∂U₀ = {-3}`. -/
def openLeft : OpenWithDefiningFunction allSets 𝓘(ℝ, ℝ) ℝ where
  carrier := Ioi (-3)
  mem_sets := trivial
  definingFunction := mLeft
  isDefiningFunction := ⟨fun x => mul_nonneg (Real.exp_pos _).le (Real.smoothTransition.nonneg _),
    by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mLeft, mul_eq_zero, Real.exp_ne_zero, false_or,
        Real.smoothTransition.zero_iff_nonpos, mem_compl_iff, mem_Ioi, not_lt]
      constructor <;> intro h <;> linarith⟩
  continuous_definingFunction := contDiff_mLeft.continuous
  contMDiffOn_definingFunction := contDiff_mLeft.contMDiff.contMDiffOn
  graph_mem_sets := trivial

/-- The object `((-∞, 4), e^{-x/4}·τ(4 - x))` of `Open(ℝ)`, `∂U₁ = {4}`. -/
def openRight : OpenWithDefiningFunction allSets 𝓘(ℝ, ℝ) ℝ where
  carrier := Iio 4
  mem_sets := trivial
  definingFunction := mRight
  isDefiningFunction := ⟨fun x => mul_nonneg (Real.exp_pos _).le (Real.smoothTransition.nonneg _),
    by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mRight, mul_eq_zero, Real.exp_ne_zero, false_or,
        Real.smoothTransition.zero_iff_nonpos, mem_compl_iff, mem_Iio, not_lt]
      constructor <;> intro h <;> linarith⟩
  continuous_definingFunction := contDiff_mRight.continuous
  contMDiffOn_definingFunction := contDiff_mRight.contMDiff.contMDiffOn
  graph_mem_sets := trivial

/-- The directed function `f₁ - ε₀f₀` (`ε₀ = 1`). -/
def fLR (x : ℝ) : ℝ := Real.log (mRight x) - 1 * Real.log (mLeft x)

/-- `f₁ - ε₀f₀ = cub` on `(-2, 3)`. -/
theorem fLR_eventuallyEq {x : ℝ} (hx : x ∈ Ioo (-2 : ℝ) 3) : fLR =ᶠ[𝓝 x] cub := by
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [fLR, mRight_eq hy.2.le, mLeft_eq hy.1.le, Real.log_exp, Real.log_exp]
  simp only [pLeft, cub]
  ring

/-- The gradient `∇(f₁ - ε₀f₀)` for the standard metric. -/
def vLR (x : ℝ) : ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) fLR x 1

/-- Helper for the model `morseComplexLR`. -/
theorem vLR_eq {x : ℝ} (hx : x ∈ Ioo (-2 : ℝ) 3) : vLR x = cubGrad x := by
  rw [vLR, (fLR_eventuallyEq hx).mfderiv_eq]
  exact (mfderiv_cub x 1).trans (mul_one (cubGrad x : ℝ))

/-- Helper for the model `morseComplexLR`. -/
theorem mem_Icc_of_K {x : ℝ}
    (h : 0 ≤ mRight x - Real.exp (-2 / 4) ∧ 0 ≤ mLeft x - Real.exp (pLeft (-1))) :
    x ∈ Icc (-1 : ℝ) 2 :=
  ⟨not_lt.1 fun hx => absurd (sub_nonneg.1 h.2) (not_le.2 (mLeft_lt hx)),
    not_lt.1 fun hx => absurd (sub_nonneg.1 h.1) (not_le.2 (mRight_lt hx))⟩

/-- An integral curve of `v` on `ℝ` has within-derivative `v ∘ γ`. -/
theorem hasDerivWithinAt_of_isMIntegralCurveOn' {γ : ℝ → ℝ} {s : Set ℝ} {v : ℝ → ℝ}
    (h : IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ)) γ (fun x : ℝ => (v x : ℝ)) s) {t : ℝ}
    (ht : t ∈ s) : HasDerivWithinAt γ (v (γ t)) s t := by
  have h1 := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (h t ht)
  have he : (1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t)) =
      ContinuousLinearMap.toSpanSingleton ℝ (v (γ t)) := by
    ext
    simp
  change HasFDerivWithinAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t))) s t at h1
  rw [he] at h1
  exact h1

/-- Transport of an integral curve along `v = w` on the curve. -/
theorem isMIntegralCurveOn_congr {γ : ℝ → ℝ} {s : Set ℝ} {v w : ℝ → ℝ}
    (h : IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ)) γ (fun x : ℝ => (v x : ℝ)) s)
    (hvw : ∀ t ∈ s, v (γ t) = w (γ t)) :
    IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ)) γ (fun x : ℝ => (w x : ℝ)) s := by
  intro t ht
  have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ s t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t))) := h t ht
  rw [hvw t ht] at h1
  exact h1

/-- Every `y ∈ (-2, 1)` flows out of `0` (backward curve in `(-2, 2)`). -/
theorem unstable_zero_LR : Ioo (-2) 1 ⊆ flowLimitSet 𝓘(ℝ, ℝ) vLR 0 atBot (Iic 0) := by
  intro y hy
  have hD : ∀ t ∈ Iic (0 : ℝ), 0 < 1 - y + y * Real.exp t := by
    intro t ht
    have he := Real.exp_pos t
    have he1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 ht
    rcases le_or_gt 0 y with h | h <;> nlinarith [hy.2]
  have hb : ∀ t ∈ Iic (0 : ℝ), flowCurve y t ∈ Ioo (-2 : ℝ) 3 := by
    intro t ht
    have he := Real.exp_pos t
    have he1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 ht
    have hDt := hD t ht
    rw [flowCurve, mem_Ioo, lt_div_iff₀ hDt, div_lt_iff₀ hDt]
    rcases le_or_gt 0 y with h | h <;> constructor <;> nlinarith [hy.1, hy.2]
  refine ⟨flowCurve y, isMIntegralCurveOn_congr (isMIntegralCurveOn_of_hasDerivAt fun t ht =>
    hasDerivAt_flowCurve (hD t ht).ne') fun t ht => (vLR_eq (hb t ht)).symm,
    by simp [flowCurve], ?_⟩
  have hy1 : (1 : ℝ) - y ≠ 0 := by linarith [hy.2]
  have h := ((Real.tendsto_exp_atBot.const_mul y).div
    ((Real.tendsto_exp_atBot.const_mul y).const_add (1 - y)) (by simpa using hy1))
  have h0 : y * 0 / (1 - y + y * 0) = 0 := by simp
  rw [h0] at h
  exact h

/-- Every `y ∈ (0, 3)` flows into `1` (forward curve in `(0, 3)`). -/
theorem stable_one_LR : Ioo 0 3 ⊆ flowLimitSet 𝓘(ℝ, ℝ) vLR 1 atTop (Ici 0) := by
  intro y hy
  have hy0 : 0 < y := hy.1
  have hD : ∀ t ∈ Ici (0 : ℝ), 0 < 1 - y + y * Real.exp t := by
    intro t ht
    have he1 : 1 ≤ Real.exp t := Real.one_le_exp ht
    nlinarith
  have hb : ∀ t ∈ Ici (0 : ℝ), flowCurve y t ∈ Ioo (-2 : ℝ) 3 := by
    intro t ht
    have he1 : 1 ≤ Real.exp t := Real.one_le_exp ht
    have hDt := hD t ht
    rw [flowCurve, mem_Ioo, lt_div_iff₀ hDt, div_lt_iff₀ hDt]
    constructor <;> nlinarith [hy.2]
  refine ⟨flowCurve y, isMIntegralCurveOn_congr (isMIntegralCurveOn_of_hasDerivAt fun t ht =>
    hasDerivAt_flowCurve (hD t ht).ne') fun t ht => (vLR_eq (hb t ht)).symm,
    by simp [flowCurve], ?_⟩
  obtain ⟨γ, -, -, h⟩ := Ioi_zero_subset_stable hy0
  have h1 : Tendsto (fun t : ℝ => (1 - y) * Real.exp (-t) + y) atTop (𝓝 ((1 - y) * 0 + y)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (1 - y)).add_const y
  have h := (tendsto_const_nhds (x := y)).div h1 (by simpa using hy0.ne')
  rw [mul_zero, zero_add, div_self hy0.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have := hD t ht
  show y / ((1 - y) * Real.exp (-t) + y) = y * Real.exp t / (1 - y + y * Real.exp t)
  rw [Real.exp_neg, show (1 - y) * (Real.exp t)⁻¹ + y = (1 - y + y * Real.exp t) / Real.exp t by
    field_simp; try ring, div_div_eq_mul_div]

/-- A point of `[-1, 2]` whose forward `vLR`-curve tends to `0` is `0` (the curve cannot
leave `(-2, 3)`, where `vLR = x - x²`, and `W⁻(0) = {0}` there). -/
theorem stable_zero_LR {y : ℝ} (h : y ∈ flowLimitSet 𝓘(ℝ, ℝ) vLR 0 atTop (Ici 0)) : y = 0 := by
  obtain ⟨γ, hγ, rfl, hlim⟩ := h
  have hcont : ContinuousOn γ (Ici 0) := fun t ht => (hγ t ht).continuousWithinAt
  have key : ∀ T ∈ Ici (0 : ℝ), (∀ s ∈ Ici T, γ s ∈ Ioo (-2 : ℝ) 3) → γ T = 0 := by
    intro T hT hO
    have hd : ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun t => γ (t + T)) (cubGrad (γ (t + T))) (Ici 0) t := by
      intro t ht
      have hm : t + T ∈ Ici (0 : ℝ) := mem_Ici.2 (add_nonneg ht hT)
      have h1 := (hasDerivWithinAt_of_isMIntegralCurveOn' hγ hm).comp t
        ((hasDerivAt_id' t).add_const T).hasDerivWithinAt
        (fun u (hu : u ∈ Ici (0 : ℝ)) => mem_Ici.2 (add_nonneg hu hT))
      exact h1.congr_deriv (by
        simp only [mul_one]; exact vLR_eq (hO _ (mem_Ici.2 (le_add_of_nonneg_left ht))))
    exact eq_zero_of_mem_stable (y := γ T) ⟨fun t => γ (t + T),
      isMIntegralCurveOn_of_hasDerivWithinAt hd, by simp,
      hlim.comp (tendsto_atTop_add_const_right _ T tendsto_id)⟩
  refine key 0 (mem_Ici.2 le_rfl) ?_
  by_contra hne
  push Not at hne
  obtain ⟨t₁, ht₁, ht₁O⟩ := hne
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1
    (hlim.eventually (Ioo_mem_nhds (by norm_num : (-2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 3)))
  set B := Ici (0 : ℝ) ∩ γ ⁻¹' (Ioo (-2 : ℝ) 3)ᶜ with hB
  have hBc : IsClosed B :=
    hcont.preimage_isClosed_of_isClosed isClosed_Ici isOpen_Ioo.isClosed_compl
  have hBb : BddAbove B := ⟨T₀, fun t ht => le_of_lt (not_le.1 fun h => ht.2 (hT₀ t h))⟩
  have hτ : sSup B ∈ B := hBc.csSup_mem ⟨t₁, ht₁, ht₁O⟩ hBb
  have hZ : IsClosed (Ici (0 : ℝ) ∩ γ ⁻¹' {0}) :=
    hcont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have hsub : Ioi (sSup B) ⊆ Ici (0 : ℝ) ∩ γ ⁻¹' {0} := by
    intro T hT
    have hT0 : T ∈ Ici (0 : ℝ) := mem_Ici.2 (le_trans (mem_Ici.1 hτ.1) (le_of_lt (mem_Ioi.1 hT)))
    refine ⟨hT0, key T hT0 fun s hs => ?_⟩
    by_contra hsO
    have := le_csSup hBb ⟨mem_Ici.2 (le_trans (mem_Ici.1 hT0) (mem_Ici.1 hs)), hsO⟩
    linarith [mem_Ici.1 hs, mem_Ioi.1 hT]
  have hmem := hZ.closure_subset_iff.2 hsub (by rw [closure_Ioi]; exact mem_Ici.2 le_rfl)
  have h0 : γ (sSup B) = 0 := hmem.2
  exact hτ.2 (show γ (sSup B) ∈ Ioo (-2 : ℝ) 3 by rw [h0]; norm_num)

/-- A point whose backward `vLR`-curve tends to `1` is `1` (the curve cannot leave
`(-2, 3)`, where `vLR = x - x²`, and `W⁺(1) = {1}` there). -/
theorem unstable_one_LR {y : ℝ} (h : y ∈ flowLimitSet 𝓘(ℝ, ℝ) vLR 1 atBot (Iic 0)) : y = 1 := by
  obtain ⟨γ, hγ, rfl, hlim⟩ := h
  have hcont : ContinuousOn γ (Iic 0) := fun t ht => (hγ t ht).continuousWithinAt
  have key : ∀ T ∈ Iic (0 : ℝ), (∀ s ∈ Iic T, γ s ∈ Ioo (-2 : ℝ) 3) → γ T = 1 := by
    intro T hT hO
    have hd : ∀ t ∈ Iic (0 : ℝ),
        HasDerivWithinAt (fun t => γ (t + T)) (cubGrad (γ (t + T))) (Iic 0) t := by
      intro t ht
      have hm : t + T ∈ Iic (0 : ℝ) := mem_Iic.2 (by linarith [mem_Iic.1 ht, mem_Iic.1 hT])
      have h1 := (hasDerivWithinAt_of_isMIntegralCurveOn' hγ hm).comp t
        ((hasDerivAt_id' t).add_const T).hasDerivWithinAt
        (fun u (hu : u ∈ Iic (0 : ℝ)) => mem_Iic.2 (by linarith [mem_Iic.1 hu, mem_Iic.1 hT]))
      exact h1.congr_deriv (by
        simp only [mul_one]; exact vLR_eq (hO _ (mem_Iic.2 (by linarith [mem_Iic.1 ht]))))
    exact eq_one_of_mem_unstable (y := γ T) ⟨fun t => γ (t + T),
      isMIntegralCurveOn_of_hasDerivWithinAt hd, by simp,
      hlim.comp (tendsto_atBot_add_const_right _ T tendsto_id)⟩
  refine key 0 (mem_Iic.2 le_rfl) ?_
  by_contra hne
  push Not at hne
  obtain ⟨t₁, ht₁, ht₁O⟩ := hne
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.1
    (hlim.eventually (Ioo_mem_nhds (by norm_num : (-2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3)))
  set B := Iic (0 : ℝ) ∩ γ ⁻¹' (Ioo (-2 : ℝ) 3)ᶜ with hB
  have hBc : IsClosed B :=
    hcont.preimage_isClosed_of_isClosed isClosed_Iic isOpen_Ioo.isClosed_compl
  have hBb : BddBelow B := ⟨T₀, fun t ht => le_of_lt (not_le.1 fun h => ht.2 (hT₀ t h))⟩
  have hτ : sInf B ∈ B := hBc.csInf_mem ⟨t₁, ht₁, ht₁O⟩ hBb
  have hZ : IsClosed (Iic (0 : ℝ) ∩ γ ⁻¹' {1}) :=
    hcont.preimage_isClosed_of_isClosed isClosed_Iic isClosed_singleton
  have hsub : Iio (sInf B) ⊆ Iic (0 : ℝ) ∩ γ ⁻¹' {1} := by
    intro T hT
    have hT0 : T ∈ Iic (0 : ℝ) := mem_Iic.2 (le_trans (le_of_lt (mem_Iio.1 hT)) (mem_Iic.1 hτ.1))
    refine ⟨hT0, key T hT0 fun s hs => ?_⟩
    by_contra hsO
    have := csInf_le hBb ⟨mem_Iic.2 (le_trans (mem_Iic.1 hs) (mem_Iic.1 hT0)), hsO⟩
    linarith [mem_Iic.1 hs, mem_Iio.1 hT]
  have hmem := hZ.closure_subset_iff.2 hsub (by rw [closure_Iio]; exact mem_Iic.2 le_rfl)
  have h1 : γ (sInf B) = 1 := hmem.2
  exact hτ.2 (show γ (sInf B) ∈ Ioo (-2 : ℝ) 3 by rw [h1]; norm_num)

/-- `(f₁ - ε₀f₀, vLR)` is Morse–Smale on the region `[-1, 2]`. -/
theorem isMorseSmaleOn_LR : IsMorseSmaleOn 𝓘(ℝ, ℝ)
    {x | 0 ≤ mRight x - Real.exp (-2 / 4) ∧ 0 ≤ mLeft x - Real.exp (pLeft (-1))} fLR vLR := by
  have hO : ∀ {x : ℝ}, x ∈ Icc (-1 : ℝ) 2 → x ∈ Ioo (-2 : ℝ) 3 :=
    fun hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcrit : ∀ p, 0 ≤ mRight p - Real.exp (-2 / 4) ∧ 0 ≤ mLeft p - Real.exp (pLeft (-1)) →
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) fLR p = 0 → mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) cub p = 0 :=
    fun p hp h0 => (fLR_eventuallyEq (hO (mem_Icc_of_K hp))).mfderiv_eq.symm.trans h0
  refine ⟨fun p hp h0 => ?_, fun p hp q hq hp0 hq0 y hy hyu hys => ?_⟩
  · have e : fderiv ℝ (fderiv ℝ (fLR ∘ (extChartAt 𝓘(ℝ, ℝ) p).symm)) (extChartAt 𝓘(ℝ, ℝ) p p) =
        fderiv ℝ (fderiv ℝ (cub ∘ (extChartAt 𝓘(ℝ, ℝ) p).symm)) (extChartAt 𝓘(ℝ, ℝ) p p) := by
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
        Function.comp_id, id_eq]
      exact (fLR_eventuallyEq (hO (mem_Icc_of_K hp))).fderiv.fderiv_eq
    rw [e]
    exact (isMorseSmaleOn_cub univ).1 p trivial (hcrit p hp h0)
  · have hyI := mem_Icc_of_K hy
    rcases eq_zero_or_one_of_mfderiv_cub (hcrit p hp hp0) with rfl | rfl <;>
      rcases eq_zero_or_one_of_mfderiv_cub (hcrit q hq hq0) with rfl | rfl
    · rw [stable_zero_LR hys]
      rw [span_chartTangentCone_eq_top (mem_of_superset (Ioo_mem_nhds (by norm_num : (-2 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1)) unstable_zero_LR), top_sup_eq]
    · rcases lt_or_ge y 1 with h | h
      · rw [span_chartTangentCone_eq_top (mem_of_superset (Ioo_mem_nhds
          (by linarith [hyI.1] : (-2 : ℝ) < y) h) unstable_zero_LR), top_sup_eq]
      · rw [span_chartTangentCone_eq_top (mem_of_superset (Ioo_mem_nhds
          (by linarith : (0 : ℝ) < y) (by linarith [hyI.2] : y < 3)) stable_one_LR), sup_top_eq]
    · have := stable_zero_LR hys
      have := unstable_one_LR hyu
      linarith
    · rw [unstable_one_LR hyu]
      rw [span_chartTangentCone_eq_top (mem_of_superset (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 3)) stable_one_LR), sup_top_eq]

/-- `L w = L 1 * w` for `L : ℝ →L[ℝ] ℝ`. -/
theorem clm_apply_real (L : ℝ →L[ℝ] ℝ) (w : ℝ) : L w = L 1 * w := by
  rw [mul_comm, ← smul_eq_mul, ← L.map_smul, smul_eq_mul, mul_one]

/-- `(f₁ - ε₀f₀, g)` is a directed pair on `[-1, 2]`: `∇` enters across `m₁ = η₁` at `2`
and leaves across `m₀ = η₀` at `-1`. -/
theorem isDirectedPair_LR : IsDirectedPair 𝓘(ℝ, ℝ) (fun x => mRight x - Real.exp (-2 / 4))
    (fun x => mLeft x - Real.exp (pLeft (-1))) fLR stdMetric := by
  refine ⟨fun x h0 h1 => ?_, vLR, fun x w => ?_, isMorseSmaleOn_LR, fun x h1 h0 => ?_,
    fun x h0 h1 => ?_⟩
  · have hx := mem_Icc_of_K ⟨h0, h1⟩
    exact contDiff_cub.contMDiff.contMDiffAt.congr_of_eventuallyEq
      (fLR_eventuallyEq ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  · exact (stdMetric_inner x (vLR x) w).trans
      (clm_apply_real (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) fLR x) w).symm
  · have h0' : mRight x = Real.exp (-2 / 4) := by
      linarith [show mRight x - Real.exp (-2 / 4) = 0 from h0]
    have hx := mem_Icc_of_K ⟨le_of_eq (show (0 : ℝ) = mRight x - Real.exp (-2 / 4) by linarith),
      h1⟩
    have hx2 : x = 2 := by
      by_contra hne
      exact (lt_mRight (lt_of_le_of_ne hx.2 hne)).ne' h0'
    subst hx2
    have hd : HasDerivAt (fun x => mRight x - Real.exp (-2 / 4)) (Real.exp (-2 / 4) * (-1 / 4))
        2 := by
      have h := (((hasDerivAt_id' (2 : ℝ)).neg.div_const 4).exp).sub_const (Real.exp (-2 / 4))
      refine h.congr_of_eventuallyEq (Filter.eventually_of_mem
        (Iio_mem_nhds (by norm_num : (2 : ℝ) < 3)) fun y hy => ?_)
      show mRight y - _ = _
      rw [mRight_eq (le_of_lt hy)]
      rfl
    refine lt_of_lt_of_eq (α := ℝ) ?_ (mfderiv_apply_of_hasDerivAt hd _).symm
    rw [vLR_eq ⟨by norm_num, by norm_num⟩]
    simp only [cubGrad]
    nlinarith [Real.exp_pos (-2 / 4 : ℝ)]
  · have h1' : mLeft x = Real.exp (pLeft (-1)) := by
      linarith [show mLeft x - Real.exp (pLeft (-1)) = 0 from h1]
    have hx := mem_Icc_of_K ⟨h0,
      le_of_eq (show (0 : ℝ) = mLeft x - Real.exp (pLeft (-1)) by linarith)⟩
    have hx1 : x = -1 := by
      by_contra hne
      exact (lt_mLeft (lt_of_le_of_ne hx.1 (Ne.symm hne))).ne' h1'
    subst hx1
    have hd : HasDerivAt (fun x => mLeft x - Real.exp (pLeft (-1)))
        (Real.exp (pLeft (-1)) * ((-1) ^ 2 - (-1) - 1 / 4)) (-1) := by
      have hp : HasDerivAt pLeft ((-1) ^ 2 - (-1) - 1 / 4) (-1 : ℝ) := by
        have := ((((hasDerivAt_pow 3 (-1 : ℝ)).div_const 3).sub
          ((hasDerivAt_pow 2 (-1 : ℝ)).div_const 2)).sub ((hasDerivAt_id' (-1 : ℝ)).div_const 4))
        exact this.congr_deriv (by norm_num)
      refine (hp.exp.sub_const (Real.exp (pLeft (-1)))).congr_of_eventuallyEq
        (Filter.eventually_of_mem
        (Ioi_mem_nhds (by norm_num : (-2 : ℝ) < -1)) fun y hy => ?_)
      show mLeft y - _ = _
      rw [mLeft_eq (le_of_lt hy)]
    refine lt_of_eq_of_lt (α := ℝ) (mfderiv_apply_of_hasDerivAt hd _) ?_
    rw [vLR_eq ⟨by norm_num, by norm_num⟩]
    simp only [cubGrad]
    nlinarith [Real.exp_pos (pLeft (-1))]

/-- `m₀ = e^{p}·τ(x + 3)` is strictly increasing at each point of `(-3, -1]`, where
`p' = x² - x - 1/4 > 0`, `τ(x + 3) > 0` and `τ' ≥ 0`. -/
theorem mfderiv_mLeft_ne_zero {x : ℝ} (hx : -3 < x) (hx1 : x ≤ -1) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) mLeft x ≠ 0 := by
  have hp : HasDerivAt pLeft (x ^ 2 - x - 1 / 4) x := by
    have := ((((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 2 x).div_const 2)).sub
      ((hasDerivAt_id' x).div_const 4))
    exact this.congr_deriv (by push_cast; ring)
  have hτ : HasDerivAt (fun y => Real.smoothTransition (y + 3))
      (deriv Real.smoothTransition (x + 3)) x :=
    HasDerivAt.comp_add_const x 3 (Real.smoothTransition.contDiff (n := 1).differentiable
      one_ne_zero (x + 3)).hasDerivAt
  have hd : HasDerivAt mLeft (Real.exp (pLeft x) * (x ^ 2 - x - 1 / 4) *
      Real.smoothTransition (x + 3) + Real.exp (pLeft x) * deriv Real.smoothTransition (x + 3)) x :=
    hp.exp.mul hτ
  have hτ0 := Real.smoothTransition.pos_of_pos (show 0 < x + 3 by linarith)
  have hτ1 : 0 ≤ deriv Real.smoothTransition (x + 3) := Real.smoothTransition.monotone.deriv_nonneg
  have he := Real.exp_pos (pLeft x)
  have hq : 0 < x ^ 2 - x - 1 / 4 := by nlinarith
  intro h0
  have h1 := mfderiv_apply_of_hasDerivAt hd 1
  rw [h0, mul_one] at h1
  change (0 : ℝ) = _ at h1
  have : 0 < Real.exp (pLeft x) * (x ^ 2 - x - 1 / 4) * Real.smoothTransition (x + 3) +
      Real.exp (pLeft x) * deriv Real.smoothTransition (x + 3) :=
    add_pos_of_pos_of_nonneg (mul_pos (mul_pos he hq) hτ0) (mul_nonneg he.le hτ1)
  linarith

/-- `m₁ = e^{-x/4}·τ(4 - x)` is strictly decreasing at each point of `[2, 4)`, where
`τ(4 - x) > 0` and `τ' ≥ 0`. -/
theorem mfderiv_mRight_ne_zero {x : ℝ} (hx : x < 4) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) mRight x ≠ 0 := by
  have hτ : HasDerivAt (fun y => Real.smoothTransition (4 - y))
      (-deriv Real.smoothTransition (4 - x)) x :=
    HasDerivAt.comp_const_sub 4 x (Real.smoothTransition.contDiff (n := 1).differentiable
      one_ne_zero (4 - x)).hasDerivAt
  have hd : HasDerivAt mRight (Real.exp (-x / 4) * (-1 / 4) * Real.smoothTransition (4 - x) +
      Real.exp (-x / 4) * -deriv Real.smoothTransition (4 - x)) x :=
    ((hasDerivAt_id' x).neg.div_const 4).exp.mul hτ
  have hτ0 := Real.smoothTransition.pos_of_pos (show 0 < 4 - x by linarith)
  have hτ1 : 0 ≤ deriv Real.smoothTransition (4 - x) := Real.smoothTransition.monotone.deriv_nonneg
  have he := Real.exp_pos (-x / 4)
  intro h0
  have h1 := mfderiv_apply_of_hasDerivAt hd 1
  rw [h0, mul_one] at h1
  change (0 : ℝ) = _ at h1
  have : 0 < Real.exp (-x / 4) * (1 / 4) * Real.smoothTransition (4 - x) +
      Real.exp (-x / 4) * deriv Real.smoothTransition (4 - x) :=
    add_pos_of_pos_of_nonneg (mul_pos (mul_pos he (by norm_num)) hτ0) (mul_nonneg he.le hτ1)
  linarith

/-- The conical set of the stratification of `ℝ` by a point `c` and its two sides is one of
those compatible with `c`. -/
theorem isConormal_point (c : ℝ) {A : Set ℝ} (hA : A = {c}) :
    ComplementaryLemmas.IsConormalOfStratification allSets 𝓘(ℝ, ℝ) A (ComplementaryLemmas.Line.conormal c) :=
  ComplementaryLemmas.Line.isConormalOfStratification allSets (fun _ => trivial) c
    ⟨{0}, hA.trans (ComplementaryLemmas.Line.preimage_side_zero c).symm⟩

/-- `η₁ = e^{-1/2}` lies below the first `Λ_{S₀}`-critical value of `m₁` for the
stratification `S₀` by the point `-3` (`∂U₀ = {-3}`): `m₁(-3) = e^{3/4} > η₁`, and `m₁` has no
ordinary critical point in `(-∞, 4)`. -/
theorem not_isStratifiedCriticalValue₁_LR : ∃ Λ,
    ComplementaryLemmas.IsConormalOfStratification allSets 𝓘(ℝ, ℝ) (frontier openLeft.carrier) Λ ∧
      ∀ r ∈ Ioc 0 (Real.exp (-2 / 4)), ¬ IsStratifiedCriticalValue 𝓘(ℝ, ℝ) Λ mRight r := by
  refine ⟨_, isConormal_point (-3) frontier_Ioi, ?_⟩
  rintro r ⟨hr0, hr1⟩ ⟨x, hx, rfl⟩
  have hx4 : x < 4 := by
    by_contra h
    have := Real.smoothTransition.zero_of_nonpos (show 4 - x ≤ 0 by linarith)
    simp only [mRight, this, mul_zero, lt_irrefl] at hr0
  rcases ComplementaryLemmas.Line.eq_or_mfderiv_eq_zero hx with rfl | h
  · exact absurd hr1 (not_le.2 (lt_mRight (by norm_num)))
  · exact mfderiv_mRight_ne_zero hx4 h

/-- `η₀ = e^{p(-1)}` lies below the first `Λ_{S_{η₁}}`-critical value of `m₀` for
`S_{η₁} = {{m₁ = η₁}, {m₁ ≠ η₁}}`: `{m₁ = η₁} = {2}` with `m₀(2) = e^{1/6} > η₀`, and
`{0 < m₀ ≤ η₀} = (-3, -1]` holds no ordinary critical point of `m₀` (its critical values
`e^{p((1 ± √2)/2)}` lie above `η₀`). -/
theorem not_isStratifiedCriticalValue₀_LR : ∀ r ∈ Ioc 0 (Real.exp (pLeft (-1))),
    ¬ IsStratifiedCriticalValue 𝓘(ℝ, ℝ) (conicalLagrangian 𝓘(ℝ, ℝ)
      ![{x | mRight x = Real.exp (-2 / 4)}, {x | mRight x ≠ Real.exp (-2 / 4)}]) mLeft r := by
  rintro r ⟨hr0, hr1⟩ ⟨x, hx, rfl⟩
  rcases IsStratifiedCriticalPoint.pair hx with ⟨hxA, -⟩ | ⟨hxB, hv⟩
  · have hx2 : x = 2 := by
      rcases lt_trichotomy x 2 with h | h | h
      · exact absurd hxA (lt_mRight h).ne'
      · exact h
      · exact absurd hxA (mRight_lt h).ne
    subst hx2
    exact absurd hr1 (not_le.2 (lt_mLeft (by norm_num)))
  · refine mfderiv_mLeft_ne_zero ?_ ?_ (mfderiv_eq_zero_of_chartTangentCone
      ((isOpen_ne_fun contDiff_mRight.continuous continuous_const).mem_nhds hxB) hv)
    · by_contra h
      have := Real.smoothTransition.zero_of_nonpos (show x + 3 ≤ 0 by linarith)
      simp only [mLeft, this, mul_zero, lt_irrefl] at hr0
    · exact not_lt.1 fun h => (lt_mLeft h).not_ge hr1

/-- Inhabitant (MODEL of `MorsePair`): `hom_{Mor(ℝ)}(U₀, U₁)` for `U₀ = ((-3, ∞), e^{p}·τ(x + 3))`,
`U₁ = ((-∞, 4), e^{-x/4}·τ(4 - x))` (`p = x³/3 - x²/2 - x/4`, `τ = Real.smoothTransition`;
`∂U₀ = {-3}`, `∂U₁ = {4}`) at `η₀ = e^{p(-1)}`, `η₁ = e^{-1/2}`, `ε₀ = 1`, the standard metric:
the region `{m₀ ≥ η₀, m₁ ≥ η₁} = [-1, 2]` is compact, with the faces `m₀ = η₀` at `-1` (where
`∇(ε₀f₀ - f₁)` enters) and `m₁ = η₁` at `2` (where it leaves); `f₁ - ε₀f₀ = cub` on `(-2, 3)`;
`cl(U₀ ∩ U₁) = cl((-3, 4)) = [-3, 4]` is compact; both stratified level bounds hold
(`{m₁ = η₁} = {2}` with `m₀(2) = e^{1/6} > η₀`, and `m₁(-3) = e^{3/4} > η₁` at `∂U₀ = {-3}`).
No perturbation is needed. -/
def morsePairLR : OpenWithDefiningFunction.MorsePair openLeft openRight where
  η₀ := Real.exp (pLeft (-1))
  η₁ := Real.exp (-2 / 4)
  ε := 1
  η₀_pos := Real.exp_pos _
  η₁_pos := Real.exp_pos _
  ε_pos := one_pos
  metric := stdMetric
  hasDirectedGradient := hasDirectedGradient_of_isDirectedPair isDirectedPair_LR
  perturbation _ := 0
  isDirectedPair := by simp only [add_zero]; exact isDirectedPair_LR
  isCompact_region := by
    have : {x | Real.exp (pLeft (-1)) ≤ mLeft x ∧ Real.exp (-2 / 4) ≤ mRight x} = Icc (-1) 2 := by
      ext x
      exact ⟨fun h => mem_Icc_of_K ⟨sub_nonneg.2 h.2, sub_nonneg.2 h.1⟩,
        fun h => ⟨le_mLeft h.1, le_mRight h.2⟩⟩
    show IsCompact {x | Real.exp (pLeft (-1)) ≤ mLeft x ∧ Real.exp (-2 / 4) ≤ mRight x}
    rw [this]
    exact isCompact_Icc
  isCompact_closure := by
    show IsCompact (closure (Ioi (-3 : ℝ) ∩ Iio 4))
    rw [Ioi_inter_Iio, closure_Ioo (by norm_num)]
    exact isCompact_Icc
  not_isStratifiedCriticalValue₁ := not_isStratifiedCriticalValue₁_LR
  not_isStratifiedCriticalValue₀ := not_isStratifiedCriticalValue₀_LR

/-- `ε₀f₀ - f₁ = -cub` near every point of `{m₀ > η₀, m₁ > η₁} = (-1, 2)`. -/
theorem isLocNegCub_LR : IsLocNegCub
    {x | morsePairLR.η₀ < openLeft.definingFunction x ∧
      morsePairLR.η₁ < openRight.definingFunction x}
    (fun x => morsePairLR.ε * Real.log (openLeft.definingFunction x) -
      Real.log (openRight.definingFunction x) - morsePairLR.perturbation x) := by
  intro x hx
  have h1 : -1 ≤ x := not_lt.1 fun h => lt_asymm (mLeft_lt h) hx.1
  have h2 : x ≤ 2 := not_lt.1 fun h => lt_asymm (mRight_lt h) hx.2
  filter_upwards [Ioo_mem_nhds (by linarith : (-2 : ℝ) < x) (by linarith : x < 3)] with y hy
  show 1 * Real.log (mLeft y) - Real.log (mRight y) - 0 = negCub y
  rw [mLeft_eq hy.1.le, mRight_eq hy.2.le, Real.log_exp, Real.log_exp]
  simp only [negCub, cub, pLeft]
  ring

/-- Helper for the model `morseComplexLR`. -/
theorem Icc_subset_LR : Icc 0 1 ⊆ {x | morsePairLR.η₀ < openLeft.definingFunction x ∧
    morsePairLR.η₁ < openRight.definingFunction x} :=
  fun x hx => ⟨lt_mLeft (by linarith [hx.1]), lt_mRight (by linarith [hx.2])⟩

/-- The generator `0` of `hom_{Mor(ℝ)}(U₀, U₁)` (index `1`). -/
def genZero : morsePairLR.generators :=
  ⟨0, mem_criticalPoints_negCub isLocNegCub_LR (Icc_subset_LR (left_mem_Icc.2 zero_le_one))
    (Or.inl rfl)⟩

/-- The generator `1` of `hom_{Mor(ℝ)}(U₀, U₁)` (index `0`). -/
def genOne : morsePairLR.generators :=
  ⟨1, mem_criticalPoints_negCub isLocNegCub_LR (Icc_subset_LR (right_mem_Icc.2 zero_le_one))
    (Or.inr rfl)⟩

/-- Example of `MorseComplex`: `hom_{Mor(ℝ)}(U₀, U₁)` on `morsePairLR` (compact region
`[-1, 2]`, faces `m₀ = η₀` at `-1` and `m₁ = η₁` at `2`, `∂U₀ = {-3}`, `∂U₁ = {4}`). Generators
`0` and `1`, graded by `ε₀f₀ - f₁ = -cub` on the region: `1` has degree `0`, `0` degree `1`; one
rigid flow line of `∇(-cub) = x² - x`, the reversed logistic curve, from `1` to `0`, so
`⟨m₁ 1, 0⟩ = -1` for `realOrientation` (`μ₁ ≠ 0`). The complex is acyclic, as
`H*([-1, 2], {-1}) = 0 = H*(Ω(Ū₀ ∩ U₁, ∂U₀ ∩ U₁)) = H*([-3, 4), {-3})`.
Catalogue: rt-con-morse-a∞-category-mor. -/
def morseComplexLR : OpenWithDefiningFunction.MorseComplex morsePairLR where
  orientation _ := realOrientation _
  μ₁ := negCubMu _ _ genZero.2
  isMorseDifferential := isMorseDifferential_negCubMu isLocNegCub_LR Icc_subset_LR _
  μ₁_comp_μ₁ := negCubMu_comp_negCubMu _

/-- Characterisation (grading direction, compact model): on `morsePairLR` every Morse differential
has `⟨m₁ 1, 0⟩ = ±1`: generators are graded by the index of `ε₀f₀ - f₁` (so `1` has degree `0`
and `0` degree `1`) and `m₁` counts `∇(ε₀f₀ - f₁)`-lines; graded and counted by `f₁ - ε₀f₀`
instead, `⟨m₁ 1, 0⟩ = 0`.
Catalogue: rt-con-morse-a∞-category-mor. -/
theorem morseComplex_μ₁_one_zero_LR (C : OpenWithDefiningFunction.MorseComplex morsePairLR) :
    C.μ₁ genOne genZero = 1 ∨ C.μ₁ genOne genZero = -1 := by
  have key : ∀ {W : Set ℝ} {F : ℝ → ℝ} (hF : IsLocNegCub W F) (hW : Icc 0 1 ⊆ W)
      {o : ∀ p : criticalPoints 𝓘(ℝ, ℝ) W F, MorseOrientation 𝓘(ℝ, ℝ) stdMetric W F p}
      {μ : criticalPoints 𝓘(ℝ, ℝ) W F → criticalPoints 𝓘(ℝ, ℝ) W F →₀ ℤ}
      (hμ : IsMorseDifferential 𝓘(ℝ, ℝ) stdMetric W F o μ) (p q : criticalPoints 𝓘(ℝ, ℝ) W F),
      p.1 = 1 → q.1 = 0 → μ p q = 1 ∨ μ p q = -1 := by
    rintro W F hF hW o μ hμ ⟨p, hpm⟩ ⟨q, hqm⟩ (hp : p = 1) (hq : q = 0)
    subst hp hq
    have h := hμ ⟨1, hpm⟩ ⟨0, hqm⟩
    dsimp only at h
    rw [hF.morseIndex_eq hqm.1, hF.morseIndex_eq hpm.1, morseIndex_negCub_zero,
      morseIndex_negCub_one, if_pos rfl] at h
    exact eq_one_or_neg_one_of_isSignedFlowCount_negCub hW hF h
  exact key isLocNegCub_LR Icc_subset_LR C.isMorseDifferential _ _ rfl rfl

/-- Characterisation (sign rule, compact model): reversing the orientation of `T_1 W_1⁻` at the
generator `1` negates the row `m₁ 1`: two Morse complexes on `morsePairLR` whose orientations
agree at `0` and are opposite at `1` have `m₁' 1 = -m₁ 1` (the signs are induced, not free).
Catalogue: rt-con-morse-a∞-category-mor. -/
theorem morseComplex_μ₁_neg_of_orientation_neg
    (C C' : OpenWithDefiningFunction.MorseComplex morsePairLR)
    (h0 : C'.orientation genZero = C.orientation genZero)
    (h1 : C'.orientation genOne = -C.orientation genOne) : C'.μ₁ genOne = -C.μ₁ genOne := by
  have key : ∀ {W : Set ℝ} {F : ℝ → ℝ} (hF : IsLocNegCub W F) (hW : Icc 0 1 ⊆ W)
      {o o' : ∀ p : criticalPoints 𝓘(ℝ, ℝ) W F, MorseOrientation 𝓘(ℝ, ℝ) stdMetric W F p}
      {μ μ' : criticalPoints 𝓘(ℝ, ℝ) W F → criticalPoints 𝓘(ℝ, ℝ) W F →₀ ℤ}
      (hμ : IsMorseDifferential 𝓘(ℝ, ℝ) stdMetric W F o μ)
      (hμ' : IsMorseDifferential 𝓘(ℝ, ℝ) stdMetric W F o' μ') (p : criticalPoints 𝓘(ℝ, ℝ) W F),
      p.1 = 1 → o' p = -o p → (∀ q : criticalPoints 𝓘(ℝ, ℝ) W F, q.1 = 0 → o' q = o q) →
        μ' p = -μ p := by
    rintro W F hF hW o o' μ μ' hμ hμ' ⟨p, hpm⟩ (hp : p = 1) hop hoq
    subst hp
    ext ⟨q, hqm⟩
    rw [Finsupp.neg_apply]
    rcases hF.eq_zero_or_one hqm.1 hqm.2.2 with rfl | rfl
    · have h := hμ ⟨1, hpm⟩ ⟨0, hqm⟩
      have h' := hμ' ⟨1, hpm⟩ ⟨0, hqm⟩
      dsimp only at h h'
      rw [hF.morseIndex_eq hqm.1, hF.morseIndex_eq hpm.1, morseIndex_negCub_zero,
        morseIndex_negCub_one, if_pos rfl] at h h'
      rw [hop, hoq ⟨0, hqm⟩ rfl] at h'
      exact isSignedFlowCount_negCub_neg hW hF h h'
    · rw [IsMorseDifferential.eq_zero_of_index_le _ hμ (p := ⟨1, hpm⟩) (q := ⟨1, hqm⟩) le_rfl,
        IsMorseDifferential.eq_zero_of_index_le _ hμ' (p := ⟨1, hpm⟩) (q := ⟨1, hqm⟩) le_rfl,
        neg_zero]
  have hg : ∀ q : morsePairLR.generators, q.1 = 0 → C'.orientation q = C.orientation q :=
    fun q hq => by rw [show q = genZero from Subtype.ext hq]; exact h0
  exact key isLocNegCub_LR Icc_subset_LR C.isMorseDifferential
    C'.isMorseDifferential genOne rfl h1 hg

/-- `c₊ = (1 + √2)/2` is a critical point of `m₀ = e^{p}·τ(x + 3)`
(`p'(c₊) = c₊² - c₊ - 1/4 = 0`, and `m₀ = e^{p}` near `c₊`). -/
theorem mfderiv_mLeft_critical :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) mLeft ((1 + Real.sqrt 2) / 2) = 0 := by
  set c := (1 + Real.sqrt 2) / 2 with hc
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hp : HasDerivAt pLeft (c ^ 2 - c - 1 / 4) c := by
    have := ((((hasDerivAt_pow 3 c).div_const 3).sub ((hasDerivAt_pow 2 c).div_const 2)).sub
      ((hasDerivAt_id' c).div_const 4))
    exact this.congr_deriv (by push_cast; ring)
  have hp0 : c ^ 2 - c - 1 / 4 = 0 := by rw [hc]; nlinarith
  have heq : (fun x => Real.exp (pLeft x)) =ᶠ[𝓝 c] mLeft := by
    filter_upwards [Ioi_mem_nhds (show (-2 : ℝ) < c by rw [hc]; linarith)] with x hx
    exact (mLeft_eq (le_of_lt hx)).symm
  have hd : HasDerivAt mLeft 0 c := by
    have := hp.exp.congr_of_eventuallyEq heq.symm
    rwa [hp0, mul_zero] at this
  rw [mfderiv_eq_fderiv]
  change (fderiv ℝ mLeft c : ℝ →L[ℝ] ℝ) = 0
  rw [hd.hasFDerivAt.fderiv]
  simp

/-- Characterisation (the level bound, on a pair with compact `cl(U₀ ∩ U₁)`): every `MorsePair` on
the model's `(U₀, U₁) = (((-3, ∞), e^{p}·τ(x + 3)), ((-∞, 4), e^{-x/4}·τ(4 - x)))` keeps the
critical point `c₊ = (1 + √2)/2` of `m₀` in `{m₀ > η₀}`: `η₀` lies below the critical value
`m₀(c₊) = e^{p(c₊)}` (the stratified bound excludes in particular the ordinary critical points of
`m₀`). `morsePairLR` inhabits the type, so the statement is not
vacuous, and since `cl(U₀ ∩ U₁) = [-3, 4]` the closure field does not decide it.
Catalogue: rt-con-morse-a∞-category-mor. -/
theorem η₀_lt_mLeft_critical (P : OpenWithDefiningFunction.MorsePair openLeft openRight) :
    P.η₀ < mLeft ((1 + Real.sqrt 2) / 2) := by
  have hpos : 0 < mLeft ((1 + Real.sqrt 2) / 2) :=
    mul_pos (Real.exp_pos _) (Real.smoothTransition.pos_of_pos (by positivity))
  exact not_le.1 fun h => MorsePair.mfderiv_ne_zero_of_le_η₀ P hpos h mfderiv_mLeft_critical

/-- `max(x, 0)`. -/
def mIoi (x : ℝ) : ℝ := max x 0

/-- `max((x + 1)(3 - x), 0)`. -/
def mQuad (x : ℝ) : ℝ := max ((x + 1) * (3 - x)) 0

/-- Helper for `openQuad`. -/
theorem mem_Ioo_of_mQuad_pos {x : ℝ} (h : 0 < mQuad x) : x ∈ Ioo (-1 : ℝ) 3 := by
  have h' : 0 < (x + 1) * (3 - x) := by
    rcases lt_max_iff.1 h with h | h
    · exact h
    · exact absurd h (lt_irrefl 0)
  constructor <;> nlinarith

/-- Helper for `openQuad`. -/
theorem mQuad_eq {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 3) : mQuad x = (x + 1) * (3 - x) :=
  max_eq_left (by nlinarith [hx.1, hx.2])

/-- `mQuad` has derivative `2 - 2x` on `(-1, 3)`. -/
theorem hasDerivAt_mQuad {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 3) : HasDerivAt mQuad (2 - 2 * x) x := by
  have h : HasDerivAt (fun y : ℝ => (y + 1) * (3 - y)) (2 - 2 * x) x := by
    have := ((hasDerivAt_id x).add_const 1).mul ((hasDerivAt_id x).const_sub 3)
    exact this.congr_deriv (by simp; ring)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact mQuad_eq hy

/-- The object `((0, ∞), max(x, 0))` of `Open(ℝ)`, `∂U₀ = {0}`. -/
def openIoiMax : OpenWithDefiningFunction allSets 𝓘(ℝ, ℝ) ℝ where
  carrier := Ioi 0
  mem_sets := trivial
  definingFunction := mIoi
  isDefiningFunction := ⟨fun x => le_max_right _ _, by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_Ioi, not_lt, mIoi,
      max_eq_right_iff]⟩
  continuous_definingFunction := continuous_id.max continuous_const
  contMDiffOn_definingFunction := by
    rw [contMDiffOn_iff_contDiffOn]
    refine contDiffOn_id.congr fun x hx => max_eq_left ?_
    rcases lt_max_iff.1 (show 0 < max x 0 from hx) with h | h
    · exact h.le
    · exact absurd h (lt_irrefl 0)
  graph_mem_sets := trivial

/-- The object `((-1, 3), max((x + 1)(3 - x), 0))` of `Open(ℝ)`. -/
def openQuad : OpenWithDefiningFunction allSets 𝓘(ℝ, ℝ) ℝ where
  carrier := Ioo (-1) 3
  mem_sets := trivial
  definingFunction := mQuad
  isDefiningFunction := ⟨fun x => le_max_right _ _, by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_compl_iff]
    constructor
    · intro h hx
      rw [mQuad_eq hx] at h
      nlinarith [hx.1, hx.2]
    · intro hx
      by_contra hne
      exact hx (mem_Ioo_of_mQuad_pos (lt_of_le_of_ne (le_max_right _ _) (Ne.symm hne)))⟩
  continuous_definingFunction :=
    (((continuous_id.add continuous_const).mul (continuous_const.sub continuous_id))).max
      continuous_const
  contMDiffOn_definingFunction := by
    rw [contMDiffOn_iff_contDiffOn]
    have h : ContDiff ℝ ∞ fun y : ℝ => (y + 1) * (3 - y) := by fun_prop
    exact h.contDiffOn.congr fun x hx => mQuad_eq (mem_Ioo_of_mQuad_pos hx)
  graph_mem_sets := trivial

/-- Characterisation: a point of `ℝ` that is a union of strata by itself is critical for every
differentiable function: it is a stratum, with zero tangent space. Catches a stratification that
need not be compatible with the given set. -/
theorem isStratifiedCriticalPoint_of_eq_singleton {A : Set ℝ} {c : ℝ}
    {Λ : Set (CotangentBundle 𝓘(ℝ, ℝ) ℝ)}
    (hΛ : ComplementaryLemmas.IsConormalOfStratification allSets 𝓘(ℝ, ℝ) A Λ) (hA : A = {c}) {f : ℝ → ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f c) : IsStratifiedCriticalPoint 𝓘(ℝ, ℝ) Λ f c := by
  obtain ⟨ι, W, -, ⟨T, hT⟩, rfl⟩ := hΛ
  refine ⟨hf, W.strat c, rfl, fun v hv => ?_⟩
  have hc : W.strat c ∈ T := (hT ▸ hA.symm ▸ mem_singleton c : c ∈ W.strat ⁻¹' T)
  have hs : W.strat ⁻¹' {W.strat c} ⊆ {c} := fun y hy =>
    hA ▸ hT ▸ (show W.strat y ∈ T from (show W.strat y = W.strat c from hy) ▸ hc)
  have hna : ¬AccPt c (𝓟 (W.strat ⁻¹' {W.strat c})) := by
    rw [accPt_iff_nhds]
    push Not
    exact ⟨univ, univ_mem, fun y hy => hs hy.2⟩
  rw [chartTangentCone_eq_zero hna v hv]
  exact ContinuousLinearMap.map_zero _

/-- Characterisation (the stratified bound on `η₁`, the source's `S₀` compatible with `∂U₀`): every
`MorsePair` on `(((0, ∞), max(x, 0)), ((-1, 3), (x + 1)(3 - x)))` has `η₁ < 3 = m₁(0)`: the point
stratum `{0} = ∂U₀` makes `m₁(0)` a `Λ_{S₀}`-critical value. With only the ordinary critical
points of `m₁` excluded, `η₁ = 3.5` is admitted (region `[1 - √0.5, 1 + √0.5]`, one generator,
`H⁰ = ℤ`) against the acyclic `hom_{Open} = Ω([0, 3), {0})`. `morsePairIoi` inhabits the type.
Catalogue: rt-con-morse-a∞-category-mor. -/
theorem η₁_lt_three_of_ioi (P : OpenWithDefiningFunction.MorsePair openIoiMax openQuad) :
    P.η₁ < 3 := by
  by_contra h
  have hq : mQuad 0 = 3 := by rw [mQuad_eq ⟨by norm_num, by norm_num⟩]; norm_num
  obtain ⟨Λ, hΛ, hcrit⟩ := P.not_isStratifiedCriticalValue₁
  exact hcrit 3 ⟨by norm_num, not_lt.1 h⟩ ⟨0, isStratifiedCriticalPoint_of_eq_singleton hΛ
    frontier_Ioi (mdifferentiableAt_definingFunction openQuad
      (show 0 < mQuad 0 by rw [hq]; norm_num)), hq⟩

/-- The directed function `f₁ - ε₀f₀` of `morsePairIoi` (`ε₀ = 1`). -/
def fIoi (x : ℝ) : ℝ := Real.log (mQuad x) - 1 * Real.log (mIoi x)

/-- Its derivative on `(0, 3)`. -/
def dIoi (x : ℝ) : ℝ := (2 - 2 * x) / ((x + 1) * (3 - x)) - 1 / x

/-- Helper for `morsePairIoi`. -/
theorem hasDerivAt_mIoi {x : ℝ} (hx : 0 < x) : HasDerivAt mIoi 1 x := by
  refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact max_eq_left (le_of_lt hy)

/-- Helper for `morsePairIoi`. -/
theorem hasDerivAt_fIoi {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 3) : HasDerivAt fIoi (dIoi x) x := by
  have hq : (x + 1) * (3 - x) ≠ 0 := by nlinarith [hx.1, hx.2]
  have h1 : HasDerivAt (fun y : ℝ => (y + 1) * (3 - y)) (2 - 2 * x) x := by
    have := ((hasDerivAt_id x).add_const 1).mul ((hasDerivAt_id x).const_sub 3)
    exact this.congr_deriv (by simp; ring)
  have h := (h1.log hq).sub (((hasDerivAt_id x).log hx.1.ne').const_mul 1)
  refine (h.congr_deriv (by simp only [dIoi, id]; ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  simp only [fIoi, mQuad_eq ⟨by linarith [hy.1], hy.2⟩, mIoi, max_eq_left hy.1.le, id]
  rfl

/-- `f₁ - ε₀f₀` is strictly decreasing on `(0, 3)`: `(2 - 2x)x - (x + 1)(3 - x) =
-x² - 3 < 0`, so `hom_{Mor}` of `morsePairIoi` has no generator. -/
theorem dIoi_neg {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 3) : dIoi x < 0 := by
  have hq : 0 < (x + 1) * (3 - x) := by nlinarith [hx.1, hx.2]
  rw [dIoi, div_sub_div _ _ hq.ne' hx.1.ne', div_neg_iff]
  exact Or.inr ⟨by nlinarith [sq_nonneg x], mul_pos hq hx.1⟩

/-- Helper for `morsePairIoi`. -/
theorem mem_region_ioi {x : ℝ} (h0 : 0 ≤ mQuad x - 7 / 4) (h1 : 0 ≤ mIoi x - 1) :
    1 ≤ x ∧ x ≤ 5 / 2 := by
  have hx1 : 1 ≤ x := by
    by_contra h
    have : mIoi x < 1 := max_lt (not_le.1 h) one_pos
    linarith
  have hI : x ∈ Ioo (-1 : ℝ) 3 := mem_Ioo_of_mQuad_pos (by linarith)
  rw [mQuad_eq hI] at h0
  exact ⟨hx1, by nlinarith⟩

/-- Helper for `morsePairIoi`. -/
theorem mfderiv_fIoi_ne {x : ℝ} (h0 : 1 ≤ x) (h1 : x ≤ 5 / 2) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) fIoi x ≠ 0 := by
  intro h
  have hI : x ∈ Ioo (0 : ℝ) 3 := ⟨by linarith, by linarith⟩
  have e := mfderiv_apply_of_hasDerivAt (hasDerivAt_fIoi hI) 1
  rw [h] at e
  have : dIoi x * 1 = 0 := e.symm.trans rfl
  linarith [dIoi_neg hI]

/-- `(f₁ - ε₀f₀, g)` is a directed pair on `[1, 5/2]` with no critical point: `∇` enters
across `m₁ = 7/4` at `5/2` and leaves across `m₀ = 1` at `1`. -/
theorem isDirectedPair_ioi : IsDirectedPair 𝓘(ℝ, ℝ) (fun x => mQuad x - 7 / 4)
    (fun x => mIoi x - 1) fIoi stdMetric := by
  refine ⟨fun x h0 h1 => ?_, fun x => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) fIoi x 1, fun x w => ?_,
    ⟨fun p hp h => (mfderiv_fIoi_ne (mem_region_ioi hp.1 hp.2).1
        (mem_region_ioi hp.1 hp.2).2 h).elim,
      fun p hp _ _ h => (mfderiv_fIoi_ne (mem_region_ioi hp.1 hp.2).1
        (mem_region_ioi hp.1 hp.2).2 h).elim⟩, fun x h1 h0 => ?_, fun x h0 h1 => ?_⟩
  · have hx := mem_region_ioi h0 h1
    have hI : x ∈ Ioo (0 : ℝ) 3 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hc : ContDiffAt ℝ ∞ (fun y : ℝ => Real.log ((y + 1) * (3 - y)) - 1 * Real.log y) x :=
      ((by fun_prop : ContDiffAt ℝ ∞ (fun y : ℝ => (y + 1) * (3 - y)) x).log
        (by nlinarith [hI.1, hI.2])).sub ((contDiffAt_id.log hI.1.ne').const_smul (1 : ℝ))
    refine hc.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hI.1 hI.2] with y hy
    simp only [fIoi, mQuad_eq ⟨by linarith [hy.1], hy.2⟩, mIoi, max_eq_left hy.1.le]
  · exact (stdMetric_inner x _ w).trans (clm_apply_real (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) fIoi x) w).symm
  · have hx := mem_region_ioi (le_of_eq h0.symm) h1
    have hI : x ∈ Ioo (-1 : ℝ) 3 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hm : mQuad x = 7 / 4 := by linarith [show mQuad x - 7 / 4 = 0 from h0]
    rw [mQuad_eq hI] at hm
    have hx2 : x = 5 / 2 := by nlinarith [hx.1]
    subst hx2
    have hd : HasDerivAt (fun x => mQuad x - 7 / 4) (2 - 2 * (5 / 2)) (5 / 2 : ℝ) :=
      (hasDerivAt_mQuad hI).sub_const _
    refine lt_of_lt_of_eq (α := ℝ) ?_ (mfderiv_apply_of_hasDerivAt hd _).symm
    have hv : (fun x => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) fIoi x 1) (5 / 2) = dIoi (5 / 2) :=
      mfderiv_apply_one_of_hasDerivAt (hasDerivAt_fIoi ⟨by norm_num, by norm_num⟩)
    rw [hv]
    norm_num [dIoi]
  · have hm : mIoi x = 1 := by linarith [show mIoi x - 1 = 0 from h1]
    have hx1 : x = 1 := by
      rcases le_or_gt x 0 with h | h
      · rw [mIoi, max_eq_right h] at hm; norm_num at hm
      · rwa [mIoi, max_eq_left h.le] at hm
    subst hx1
    have hd : HasDerivAt (fun x => mIoi x - 1) 1 (1 : ℝ) := (hasDerivAt_mIoi one_pos).sub_const _
    refine lt_of_eq_of_lt (α := ℝ) (mfderiv_apply_of_hasDerivAt hd _) ?_
    have hv : (fun x => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) fIoi x 1) 1 = dIoi 1 :=
      mfderiv_apply_one_of_hasDerivAt (hasDerivAt_fIoi ⟨by norm_num, by norm_num⟩)
    rw [hv]
    norm_num [dIoi]

/-- `η₁ = 7/4` lies below the first `Λ_{S₀}`-critical value of `m₁`, for the stratification
`S₀` by the point `0`: `m₁(0) = 3`, and the only ordinary critical point `1` of `m₁` has
`m₁(1) = 4`. -/
theorem not_isStratifiedCriticalValue₁_ioi : ∃ Λ,
    ComplementaryLemmas.IsConormalOfStratification allSets 𝓘(ℝ, ℝ) (frontier openIoiMax.carrier) Λ ∧
      ∀ r ∈ Ioc 0 (7 / 4 : ℝ), ¬ IsStratifiedCriticalValue 𝓘(ℝ, ℝ) Λ mQuad r := by
  refine ⟨_, isConormal_point 0 frontier_Ioi, ?_⟩
  rintro r ⟨hr0, hr1⟩ ⟨x, hx, rfl⟩
  have hI := mem_Ioo_of_mQuad_pos hr0
  rcases ComplementaryLemmas.Line.eq_or_mfderiv_eq_zero hx with rfl | h
  · rw [mQuad_eq hI] at hr1
    norm_num at hr1
  · have e := mfderiv_apply_of_hasDerivAt (hasDerivAt_mQuad hI) 1
    rw [h] at e
    have hz : (2 - 2 * x) * 1 = 0 := e.symm.trans rfl
    have hx1 : x = 1 := by linarith
    subst hx1
    rw [mQuad_eq hI] at hr1
    norm_num at hr1

/-- `η₀ = 1` lies below the first `Λ_{S_{η₁}}`-critical value of `m₀ = max(x, 0)`,
`S_{η₁} = {{m₁ = 7/4}, {m₁ ≠ 7/4}} = {{-1/2, 5/2}, …}`: `{0 < m₀ ≤ 1} = (0, 1]` misses
`{m₁ = 7/4}`, and `m₀` has no ordinary critical point there. -/
theorem not_isStratifiedCriticalValue₀_ioi : ∀ r ∈ Ioc 0 (1 : ℝ),
    ¬ IsStratifiedCriticalValue 𝓘(ℝ, ℝ) (conicalLagrangian 𝓘(ℝ, ℝ)
      ![{x | mQuad x = 7 / 4}, {x | mQuad x ≠ 7 / 4}]) mIoi r := by
  rintro r ⟨hr0, hr1⟩ ⟨x, hx, rfl⟩
  have hx0 : 0 < x := by
    by_contra h
    rw [mIoi, max_eq_right (not_lt.1 h)] at hr0
    exact lt_irrefl 0 hr0
  have hx1 : x ≤ 1 := by rwa [mIoi, max_eq_left hx0.le] at hr1
  rcases IsStratifiedCriticalPoint.pair hx with ⟨hxA, -⟩ | ⟨hxB, hv⟩
  · have hA : mQuad x = 7 / 4 := hxA
    rw [mQuad_eq ⟨by linarith, by linarith⟩] at hA
    nlinarith
  · have h := mfderiv_eq_zero_of_chartTangentCone
      ((isOpen_ne_fun openQuad.continuous_definingFunction continuous_const).mem_nhds hxB) hv
    have e := mfderiv_apply_of_hasDerivAt (hasDerivAt_mIoi hx0) 1
    rw [h] at e
    have : (1 : ℝ) * 1 = 0 := e.symm.trans rfl
    norm_num at this

/-- Inhabitant: a `MorsePair` on `(((0, ∞), max(x, 0)), ((-1, 3), (x + 1)(3 - x)))` at `η₀ = 1`,
`η₁ = 7/4 < 3`, `ε₀ = 1`, standard metric: region `[1, 5/2]` with the faces `m₀ = η₀` at `1` and
`m₁ = η₁` at `5/2`, `cl(U₀ ∩ U₁) = [0, 3]`, both stratified level bounds hold, and
`f₁ - ε₀f₀` has no critical point (`hom_{Mor} = 0`, as `hom_{Open} = Ω([0, 3), {0})` is
acyclic). It makes `η₁_lt_three_of_ioi` non-vacuous. -/
def morsePairIoi : OpenWithDefiningFunction.MorsePair openIoiMax openQuad where
  η₀ := 1
  η₁ := 7 / 4
  ε := 1
  η₀_pos := one_pos
  η₁_pos := by norm_num
  ε_pos := one_pos
  metric := stdMetric
  hasDirectedGradient := hasDirectedGradient_of_isDirectedPair isDirectedPair_ioi
  perturbation _ := 0
  isDirectedPair := by simp only [add_zero]; exact isDirectedPair_ioi
  isCompact_region := by
    refine isCompact_Icc.of_isClosed_subset
      ((isClosed_le continuous_const openIoiMax.continuous_definingFunction).inter
        (isClosed_le continuous_const openQuad.continuous_definingFunction))
      (fun x hx => ?_ : _ ⊆ Icc (1 : ℝ) (5 / 2))
    exact mem_region_ioi (sub_nonneg.2 hx.2) (sub_nonneg.2 hx.1)
  isCompact_closure := by
    show IsCompact (closure (Ioi (0 : ℝ) ∩ Ioo (-1) 3))
    rw [show Ioi (0 : ℝ) ∩ Ioo (-1) 3 = Ioo 0 3 by
      ext x
      simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by linarith [h.1], h.2⟩⟩,
      closure_Ioo (by norm_num)]
    exact isCompact_Icc
  not_isStratifiedCriticalValue₁ := not_isStratifiedCriticalValue₁_ioi
  not_isStratifiedCriticalValue₀ := not_isStratifiedCriticalValue₀_ioi

/-- `q = 1 - x² + 2x²·τ(64x² - 49)`, equal to `1 - x²` on `[-7/8, 7/8]`, positive. -/
def qBump (x : ℝ) : ℝ := 1 - x ^ 2 + 2 * x ^ 2 * Real.smoothTransition (64 * x ^ 2 - 49)

/-- Helper for `bumpMetric`. -/
theorem contDiff_qBump : ContDiff ℝ ∞ qBump := by
  unfold qBump
  have := Real.smoothTransition.contDiff.comp
    (by fun_prop : ContDiff ℝ ∞ fun x : ℝ => 64 * x ^ 2 - 49)
  exact (by fun_prop : ContDiff ℝ ∞ fun x : ℝ => 1 - x ^ 2).add
    ((by fun_prop : ContDiff ℝ ∞ fun x : ℝ => 2 * x ^ 2).mul this)

/-- Helper for `bumpMetric`. -/
theorem qBump_pos (x : ℝ) : 0 < qBump x := by
  unfold qBump
  by_cases h : x ^ 2 < 1
  · have := Real.smoothTransition.nonneg (64 * x ^ 2 - 49)
    nlinarith [sq_nonneg x]
  · rw [Real.smoothTransition.one_of_one_le (by nlinarith)]
    nlinarith [sq_nonneg x]

/-- Helper for `bumpMetric`. -/
theorem qBump_eq {x : ℝ} (hx : x ∈ Ioo (-7 / 8 : ℝ) (7 / 8)) : qBump x = 1 - x ^ 2 := by
  rw [qBump, Real.smoothTransition.zero_of_nonpos (by nlinarith [hx.1, hx.2]), mul_zero, add_zero]

/-- The conformal factor `ρ = 10/(3q)` of `bumpMetric`. -/
def ρBump (x : ℝ) : ℝ := 10 / (3 * qBump x)

/-- Helper for `bumpMetric`. -/
theorem ρBump_pos (x : ℝ) : 0 < ρBump x := div_pos (by norm_num) (by linarith [qBump_pos x])

/-- The metric `ρ(x) dx²` on `ℝ`, `ρ = 10/(3q)`: on `(-7/8, 7/8)` the gradient of
`log(1 - x²) - 4x/3` is `(2/5)(x + 1/2)(x - 2)`, whose flow is explicit. -/
def bumpMetric :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ (fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x) where
  inner x := ρBump x • stdMetric.inner x
  symm x v w := by
    change ρBump x * stdMetric.inner x v w = ρBump x * stdMetric.inner x w v
    rw [stdMetric.symm]
  pos x v hv := by
    change 0 < ρBump x * stdMetric.inner x v v
    exact mul_pos (ρBump_pos x) (stdMetric.pos x v hv)
  isVonNBounded x := by
    have hρ := ρBump_pos x
    change Bornology.IsVonNBounded ℝ {v : ℝ | ρBump x * stdMetric.inner x v v < 1}
    refine (NormedSpace.isVonNBounded_iff ℝ).2 ((Metric.isBounded_Icc (-(1 + (ρBump x)⁻¹))
      (1 + (ρBump x)⁻¹)).subset fun v hv => ?_)
    have hv : ρBump x * (v * v) < 1 := by
      have h : ρBump x * stdMetric.inner x v v < 1 := hv
      rwa [stdMetric_inner] at h
    have hvv : v * v < (ρBump x)⁻¹ := by
      field_simp
      linarith
    have hi : 0 < (ρBump x)⁻¹ := inv_pos.2 hρ
    constructor <;> nlinarith [abs_nonneg v, sq_abs v]
  contMDiff := ContMDiff.smul_section
    (contDiff_const.div (contDiff_const.mul contDiff_qBump) fun y =>
      (by linarith [qBump_pos y] : 3 * qBump y ≠ 0)).contMDiff stdMetric.contMDiff

/-- `bumpMetric` is `ρ(x) a b`. -/
theorem bumpMetric_inner (x a b : ℝ) : bumpMetric.inner x a b = ρBump x * (a * b) := by
  change ρBump x * stdMetric.inner x a b = _
  rw [stdMetric_inner]

/-- `max(1 - x², 0)`. -/
def mBump (x : ℝ) : ℝ := max (1 - x ^ 2) 0

/-- Helper for `openBump`. -/
theorem mBump_eq {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : mBump x = 1 - x ^ 2 :=
  max_eq_left (by nlinarith [hx.1, hx.2])

/-- Helper for `openBump`. -/
theorem mem_Ioo_of_mBump_pos {x : ℝ} (h : 0 < mBump x) : x ∈ Ioo (-1 : ℝ) 1 := by
  have h' : 0 < 1 - x ^ 2 := by
    rcases lt_max_iff.1 h with h | h
    · exact h
    · exact absurd h (lt_irrefl 0)
  constructor <;> nlinarith

/-- `mBump` has derivative `-2x` on `(-1, 1)`. -/
theorem hasDerivAt_mBump {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : HasDerivAt mBump (-(2 * x)) x := by
  have h : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
    simpa using ((hasDerivAt_pow 2 x).const_sub 1)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact mBump_eq hy

/-- The object `((-1, 1), max(1 - x², 0))` of `Open(ℝ)`. -/
def openBump : OpenWithDefiningFunction allSets 𝓘(ℝ, ℝ) ℝ where
  carrier := Ioo (-1) 1
  mem_sets := trivial
  definingFunction := mBump
  isDefiningFunction := ⟨fun x => le_max_right _ _, by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_compl_iff]
    constructor
    · intro h hx
      rw [mBump_eq hx] at h
      nlinarith [hx.1, hx.2]
    · intro hx
      by_contra hne
      exact hx (mem_Ioo_of_mBump_pos (lt_of_le_of_ne (le_max_right _ _) (Ne.symm hne)))⟩
  continuous_definingFunction := (continuous_const.sub (continuous_pow 2)).max continuous_const
  contMDiffOn_definingFunction := by
    rw [contMDiffOn_iff_contDiffOn]
    have h : ContDiff ℝ ∞ fun y : ℝ => 1 - y ^ 2 := by fun_prop
    exact h.contDiffOn.congr fun x hx => mBump_eq (mem_Ioo_of_mBump_pos hx)
  graph_mem_sets := trivial

/-- The `η₁` bound gives `η₁ < 1 = m₁(0)` (the
ordinary critical point `0` of `m₁`); then `-a = -√(1 - η₁)` is an isolated point of
`{m₁ = η₁}`, so a point stratum of `S_{η₁}`, and `m₀(-a) = e^{-a} < 1` is a `Λ_{S_{η₁}}`-critical
value of `m₀`, hence `η₀ < e^{-a}`.
`morsePairBump` inhabits the type.
Catalogue: rt-con-morse-a∞-category-mor. -/
theorem η₀_lt_one_of_bump (P : OpenWithDefiningFunction.MorsePair openUnivExp openBump) :
    P.η₀ < 1 := by
  have hη₁ : P.η₁ < 1 := by
    by_contra h
    have hm : mBump 0 = 1 := by rw [mBump_eq ⟨by norm_num, by norm_num⟩]; norm_num
    have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) mBump 0 = 0 := by
      ext
      exact (mfderiv_apply_of_hasDerivAt (x := 0) (hasDerivAt_mBump ⟨by norm_num, by norm_num⟩)
        1).trans (by simp; rfl)
    exact MorsePair.mfderiv_ne_zero_of_le_η₁ P (x := 0) (show 0 < mBump 0 by rw [hm]; norm_num)
      (show mBump 0 ≤ P.η₁ from hm.le.trans (not_lt.1 h)) hd
  set a := Real.sqrt (1 - P.η₁) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (by linarith)
  have ha2 : a ^ 2 = 1 - P.η₁ := Real.sq_sqrt (by linarith)
  have ha1 : a < 1 := by nlinarith [P.η₁_pos]
  have hm : mBump (-a) = P.η₁ := by
    rw [mBump_eq ⟨by linarith, by linarith⟩]; nlinarith
  by_contra h
  have hna : ¬AccPt (-a) (𝓟 {x | mBump x = P.η₁}) := by
    rw [accPt_iff_nhds]
    push Not
    refine ⟨Iio 0, Iio_mem_nhds (by linarith), fun y hy => ?_⟩
    have hy2 : mBump y = P.η₁ := hy.2
    have hI := mem_Ioo_of_mBump_pos (hy2 ▸ P.η₁_pos)
    rw [mBump_eq hI] at hy2
    have hy0 : y < 0 := hy.1
    nlinarith
  refine P.not_isStratifiedCriticalValue₀ (Real.exp (-a))
    ⟨Real.exp_pos _, (Real.exp_lt_one_iff.2 (by linarith)).le.trans (not_lt.1 h)⟩
    ⟨-a, ⟨mdifferentiableAt_definingFunction openUnivExp (Real.exp_pos _), 0, hm, ?_⟩, rfl⟩
  intro v hv
  have hv' : v ∈ chartTangentCone 𝓘(ℝ, ℝ) {x | mBump x = P.η₁} (-a) := hv
  rw [chartTangentCone_eq_zero hna v hv']
  exact ContinuousLinearMap.map_zero _

/-- The directed function `f₁ - ε₀f₀` of `morsePairBump` (`ε₀ = 4/3`). -/
def fBump (x : ℝ) : ℝ := Real.log (mBump x) - 4 / 3 * Real.log (Real.exp x)

/-- Its derivative `-2x/(1 - x²) - 4/3 = (4/3)(x + 1/2)(x - 2)/(1 - x²)` on `(-1, 1)`. -/
def dBump (x : ℝ) : ℝ := -(2 * x) / (1 - x ^ 2) - 4 / 3

/-- Helper for `morsePairBump`. -/
theorem hasDerivAt_fBump {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : HasDerivAt fBump (dBump x) x := by
  have hne : (1 : ℝ) - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
    simpa using ((hasDerivAt_pow 2 x).const_sub 1)
  have h := (h1.log hne).sub ((hasDerivAt_id x).const_mul (4 / 3))
  refine (h.congr_deriv (by simp [dBump])).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  simp [fBump, mBump_eq hy, Real.log_exp]

/-- The `bumpMetric`-gradient of `fBump`. -/
def vBump (x : ℝ) : ℝ := fderiv ℝ fBump x 1 / ρBump x

/-- On `(-7/8, 7/8)` the gradient is `(2/5)(x + 1/2)(x - 2)`. -/
theorem vBump_eq {x : ℝ} (hx : x ∈ Ioo (-7 / 8 : ℝ) (7 / 8)) :
    vBump x = 2 / 5 * (x + 1 / 2) * (x - 2) := by
  have hI : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hne : (1 : ℝ) - x ^ 2 ≠ 0 := by nlinarith [hI.1, hI.2]
  rw [vBump, (hasDerivAt_fBump hI).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
    ρBump, qBump_eq hx, dBump, one_smul]
  field_simp
  ring

/-- A curve with `γ' = v(γ)` is an integral curve of `v`. -/
theorem isMIntegralCurveOn_of_hasDerivAt_real {γ v : ℝ → ℝ} {s : Set ℝ}
    (h : ∀ t ∈ s, HasDerivAt γ (v (γ t)) t) :
    IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ)) γ (fun x : ℝ => (v x : ℝ)) s := by
  refine fun t ht => (hasMFDerivAt_iff_hasFDerivAt.2 ?_).hasMFDerivWithinAt
  have he : (1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t)) =
      ContinuousLinearMap.toSpanSingleton ℝ (v (γ t)) := by
    ext
    simp
  exact he ▸ (h t ht).hasFDerivAt

/-- Every `y ∈ (-7/8, 7/8)` flows into `-1/2` along
`γ(t) = -1/2 + (y + 1/2)/(1 - z + z eᵗ)`, `z = (2/5)(2 - y)`, which stays between `y` and `-1/2`. -/
theorem Ioo_subset_stable_bump : Ioo (-7 / 8 : ℝ) (7 / 8) ⊆
    flowLimitSet 𝓘(ℝ, ℝ) (fun x : ℝ => (vBump x : ℝ)) (-1 / 2) atTop (Ici 0) := by
  intro y hy
  have hz0 : 0 < 2 / 5 * (2 - y) := by linarith [hy.2]
  have hD : ∀ t ∈ Ici (0 : ℝ), 1 ≤ 1 - 2 / 5 * (2 - y) + 2 / 5 * (2 - y) * Real.exp t :=
    fun t ht => by nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ t from ht)]
  have hN : ∀ t ∈ Ici (0 : ℝ), -1 / 2 + (y + 1 / 2) /
      (1 - 2 / 5 * (2 - y) + 2 / 5 * (2 - y) * Real.exp t) ∈ Ioo (-7 / 8 : ℝ) (7 / 8) := by
    intro t ht
    have h1 := hD t ht
    set D := 1 - 2 / 5 * (2 - y) + 2 / 5 * (2 - y) * Real.exp t
    have hs0 : 0 < 1 / D := by positivity
    have hs1 : 1 / D ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
    have key : (y + 1 / 2) / D = (y + 1 / 2) * (1 / D) := div_eq_mul_one_div _ _
    rcases le_total 0 (y + 1 / 2) with h | h
    · have h2 := mul_le_mul_of_nonneg_left hs1 h
      have h3 := mul_nonneg h hs0.le
      constructor <;> linarith [hy.1, hy.2, key]
    · have h2 := mul_le_mul_of_nonpos_left hs1 h
      have h3 : (y + 1 / 2) * (1 / D) ≤ 0 := by nlinarith
      constructor <;> linarith [hy.1, hy.2, key]
  refine ⟨fun t => -1 / 2 + (y + 1 / 2) / (1 - 2 / 5 * (2 - y) + 2 / 5 * (2 - y) * Real.exp t),
    isMIntegralCurveOn_of_hasDerivAt_real fun t ht => ?_, by simp; ring, ?_⟩
  · have hne : 1 - 2 / 5 * (2 - y) + 2 / 5 * (2 - y) * Real.exp t ≠ 0 := by
      linarith [hD t ht]
    have h := ((hasDerivAt_const t (y + 1 / 2)).div
      (((Real.hasDerivAt_exp t).const_mul (2 / 5 * (2 - y))).const_add (1 - 2 / 5 * (2 - y)))
      hne).const_add (-1 / 2)
    refine h.congr_deriv ?_
    rw [vBump_eq (hN t ht)]
    generalize hDd : 1 - 2 / 5 * (2 - y) + 2 / 5 * (2 - y) * Real.exp t = D at hne ⊢
    rw [show 2 / 5 * (2 - y) * Real.exp t = D - (1 - 2 / 5 * (2 - y)) by linarith]
    field_simp
    ring
  · have hD' : Tendsto (fun t => 1 - 2 / 5 * (2 - y) + 2 / 5 * (2 - y) * Real.exp t) atTop
        atTop :=
      tendsto_atTop_add_const_left _ _ (Real.tendsto_exp_atTop.const_mul_atTop hz0)
    have := (tendsto_const_nhds (x := y + 1 / 2)).div_atTop hD'
    simpa using this.const_add (-1 / 2 : ℝ)

/-- The chart Hessian of `fBump` at its critical point `-1/2` is `-40/9 ≠ 0`. -/
theorem injective_hessian_fBump :
    Function.Injective (fderiv ℝ (fderiv ℝ (fBump ∘ (extChartAt 𝓘(ℝ, ℝ) (-1 / 2 : ℝ)).symm))
      (extChartAt 𝓘(ℝ, ℝ) (-1 / 2 : ℝ) (-1 / 2))) := by
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, id]
  have hev : fderiv ℝ fBump =ᶠ[𝓝 (-1 / 2 : ℝ)] fun y => dBump y • (1 : ℝ →L[ℝ] ℝ) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < -1 / 2)
      (by norm_num : (-1 / 2 : ℝ) < 1)] with y hy
    rw [(hasDerivAt_fBump hy).hasFDerivAt.fderiv]
    ext
    simp
  have hd : HasDerivAt dBump (-40 / 9) (-1 / 2) := by
    have hne : (1 : ℝ) - (-1 / 2) ^ 2 ≠ 0 := by norm_num
    have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * (-1 / 2))) (-1 / 2 : ℝ) := by
      simpa using ((hasDerivAt_pow 2 (-1 / 2 : ℝ)).const_sub 1)
    have := ((((hasDerivAt_id (-1 / 2 : ℝ)).const_mul 2).neg).div h1 hne).sub_const (4 / 3)
    exact this.congr_deriv (by norm_num)
  rw [hev.fderiv_eq, (hd.smul_const (1 : ℝ →L[ℝ] ℝ)).hasFDerivAt.fderiv]
  intro a b hab
  have h := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hab
  simp at h
  linarith

/-- Helper for `morsePairBump`. -/
theorem mem_region_bump {x : ℝ} (h0 : 0 ≤ mBump x - 7 / 16) : -3 / 4 ≤ x ∧ x ≤ 3 / 4 := by
  have hI : x ∈ Ioo (-1 : ℝ) 1 := mem_Ioo_of_mBump_pos (by linarith)
  rw [mBump_eq hI] at h0
  constructor <;> nlinarith

/-- The only critical point of `fBump` in `[-3/4, 3/4]` is `-1/2`. -/
theorem eq_of_mfderiv_fBump {x : ℝ} (hx : -3 / 4 ≤ x ∧ x ≤ 3 / 4)
    (h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) fBump x = 0) : x = -1 / 2 := by
  have hI : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hne : (1 : ℝ) - x ^ 2 ≠ 0 := by nlinarith [hI.1, hI.2]
  have e := mfderiv_apply_of_hasDerivAt (hasDerivAt_fBump hI) 1
  rw [h] at e
  have h0 : dBump x * 1 = 0 := e.symm.trans rfl
  rw [mul_one, dBump, sub_eq_zero, div_eq_iff hne] at h0
  have : (2 * x + 1) * (x - 2) = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith [hx.2]

/-- `(f₁ - ε₀f₀, bumpMetric)` is a directed pair on `[-3/4, 3/4]`: one nondegenerate
critical point `-1/2` (a sink of the gradient flow, whose basin contains `(-7/8, 7/8)`), and the
gradient enters across `m₁ = 7/16` at `±3/4`; the face `m₀ = e^{-1}` misses the region. -/
theorem isDirectedPair_bump : IsDirectedPair 𝓘(ℝ, ℝ) (fun x => mBump x - 7 / 16)
    (fun x => Real.exp x - Real.exp (-1)) fBump bumpMetric := by
  refine ⟨fun x h0 _ => ?_, vBump, fun x w => ?_, ⟨fun p hp h => ?_,
    fun p _ q hq _ hqc y hy _ _ => ?_⟩, fun x _ h0 => ?_, fun x h0 h1 => ?_⟩
  · have hx := mem_region_bump h0
    have hI : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hne : (1 : ℝ) - x ^ 2 ≠ 0 := by nlinarith [hI.1, hI.2]
    have hc : ContDiffAt ℝ ∞ (fun y : ℝ => Real.log (1 - y ^ 2) - 4 / 3 * y) x :=
      ((contDiffAt_const.sub (contDiffAt_id.pow 2)).log hne).sub
        (contDiffAt_id.const_smul (4 / 3 : ℝ))
    refine hc.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hI.1 hI.2] with y hy
    show fBump y = _
    simp [fBump, mBump_eq hy, Real.log_exp]
  · refine (bumpMetric_inner x (vBump x) w).trans (Eq.trans ?_
      (clm_apply_real (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) fBump x) w).symm)
    have key : ∀ a b : ℝ, ρBump x * (a / ρBump x * b) = a * b := fun a b => by
      have := (ρBump_pos x).ne'
      field_simp
    have hm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) fBump x = fderiv ℝ fBump x := mfderiv_eq_fderiv
    rw [hm, vBump]
    exact key _ _
  · have hp' := eq_of_mfderiv_fBump (mem_region_bump hp.1) h
    subst hp'
    exact injective_hessian_fBump
  · have hq' := eq_of_mfderiv_fBump (mem_region_bump hq.1) hqc
    subst hq'
    have hy' := mem_region_bump hy.1
    rw [span_chartTangentCone_eq_top (mem_of_superset (Ioo_mem_nhds
      (by linarith [hy'.1] : (-7 / 8 : ℝ) < y) (by linarith [hy'.2] : y < 7 / 8))
      Ioo_subset_stable_bump), sup_top_eq]
  · have hm : mBump x = 7 / 16 := by linarith [show mBump x - 7 / 16 = 0 from h0]
    have hx := mem_region_bump (by linarith : 0 ≤ mBump x - 7 / 16)
    have hI : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [mBump_eq hI] at hm
    have hd : HasDerivAt (fun x => mBump x - 7 / 16) (-(2 * x)) x :=
      (hasDerivAt_mBump hI).sub_const _
    refine lt_of_lt_of_eq (α := ℝ) ?_ (mfderiv_apply_of_hasDerivAt hd _).symm
    have hv := vBump_eq (x := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hv]
    have : (x - 3 / 4) * (x + 3 / 4) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · rw [show x = 3 / 4 by linarith]; norm_num
    · rw [show x = -3 / 4 by linarith]; norm_num
  · exfalso
    have he : Real.exp x = Real.exp (-1) := by
      linarith [show Real.exp x - Real.exp (-1) = 0 from h1]
    rw [Real.exp_eq_exp] at he
    subst he
    have : mBump (-1) = 0 := by simp [mBump]
    have h0' : (0 : ℝ) ≤ mBump (-1) - 7 / 16 := h0
    linarith

/-- The stratification of `ℝ` by a point is compatible with `∂U₀ = ∅` for `U₀ = ℝ`. -/
theorem isConormal_frontier_univ (c : ℝ) : ComplementaryLemmas.IsConormalOfStratification allSets 𝓘(ℝ, ℝ)
    (frontier (univ : Set ℝ)) (ComplementaryLemmas.Line.conormal c) :=
  ComplementaryLemmas.Line.isConormalOfStratification allSets (fun _ => trivial) c ⟨∅, frontier_univ⟩

/-- `η₁ = 7/16` lies below the first `Λ_{S₀}`-critical value of `m₁`, for the stratification
`S₀` by the point `1`: `m₁(1) = 0`, and the ordinary critical value is `m₁(0) = 1`. -/
theorem not_isStratifiedCriticalValue₁_bump : ∃ Λ,
    ComplementaryLemmas.IsConormalOfStratification allSets 𝓘(ℝ, ℝ) (frontier openUnivExp.carrier) Λ ∧
      ∀ r ∈ Ioc 0 (7 / 16 : ℝ), ¬ IsStratifiedCriticalValue 𝓘(ℝ, ℝ) Λ mBump r := by
  refine ⟨_, isConormal_frontier_univ 1, ?_⟩
  rintro r ⟨hr0, hr1⟩ ⟨x, hx, rfl⟩
  have hI := mem_Ioo_of_mBump_pos hr0
  rcases ComplementaryLemmas.Line.eq_or_mfderiv_eq_zero hx with rfl | h
  · exact absurd hI.2 (lt_irrefl 1)
  · have e := mfderiv_apply_of_hasDerivAt (hasDerivAt_mBump hI) 1
    rw [h] at e
    have hz : -(2 * x) * 1 = 0 := e.symm.trans rfl
    have hx0 : x = 0 := by linarith
    subst hx0
    rw [mBump_eq hI] at hr1
    norm_num at hr1

/-- `η₀ = e^{-1}` lies below the first `Λ_{S_{η₁}}`-critical value `e^{-3/4}` of `m₀`
(`{m₁ = 7/16} = {±3/4}`; `eˣ` has no ordinary critical point). -/
theorem not_isStratifiedCriticalValue₀_bump : ∀ r ∈ Ioc 0 (Real.exp (-1)),
    ¬ IsStratifiedCriticalValue 𝓘(ℝ, ℝ) (conicalLagrangian 𝓘(ℝ, ℝ)
      ![{x | mBump x = 7 / 16}, {x | mBump x ≠ 7 / 16}]) Real.exp r := by
  rintro r ⟨-, hr1⟩ ⟨x, hx, rfl⟩
  rcases IsStratifiedCriticalPoint.pair hx with ⟨hxA, -⟩ | ⟨hxB, hv⟩
  · have hA : mBump x = 7 / 16 := hxA
    have hx' := mem_region_bump (by rw [hA]; norm_num : 0 ≤ mBump x - 7 / 16)
    exact absurd hr1 (not_le.2 (Real.exp_lt_exp.2 (by linarith [hx'.1])))
  · have h := mfderiv_eq_zero_of_chartTangentCone
      ((isOpen_ne_fun openBump.continuous_definingFunction continuous_const).mem_nhds hxB) hv
    have e := mfderiv_apply_of_hasDerivAt (Real.hasDerivAt_exp x) 1
    rw [h] at e
    have : Real.exp x * 1 = 0 := e.symm.trans rfl
    linarith [Real.exp_pos x]

/-- Inhabitant: a `MorsePair` on `((ℝ, eˣ), ((-1, 1), max(1 - x², 0)))` at `η₀ = e^{-1}`,
`η₁ = 7/16`, `ε₀ = 4/3`, and the metric `ρ dx²` of `bumpMetric`: region
`{m₁ ≥ η₁} = [-3/4, 3/4]` (not cut by `{m₀ ≥ η₀}`), `cl(U₀ ∩ U₁) = [-1, 1]`, both stratified
level bounds hold, and `f₁ - ε₀f₀ = log(1 - x²) - 4x/3` has the one generator `-1/2` (index `0`),
as `H⁰(hom_{Open}) = H⁰(Ω((-1, 1))) = ℝ` requires. It makes `η₀_lt_one_of_bump` non-vacuous. -/
def morsePairBump : OpenWithDefiningFunction.MorsePair openUnivExp openBump where
  η₀ := Real.exp (-1)
  η₁ := 7 / 16
  ε := 4 / 3
  η₀_pos := Real.exp_pos _
  η₁_pos := by norm_num
  ε_pos := by norm_num
  metric := bumpMetric
  hasDirectedGradient := hasDirectedGradient_of_isDirectedPair isDirectedPair_bump
  perturbation _ := 0
  isDirectedPair := by simp only [add_zero]; exact isDirectedPair_bump
  isCompact_region := by
    refine isCompact_Icc.of_isClosed_subset
      ((isClosed_le continuous_const Real.continuous_exp).inter
        (isClosed_le continuous_const openBump.continuous_definingFunction))
      (fun x hx => ?_ : _ ⊆ Icc (-3 / 4 : ℝ) (3 / 4))
    exact mem_region_bump (sub_nonneg.2 hx.2)
  isCompact_closure := by
    show IsCompact (closure ((univ : Set ℝ) ∩ Ioo (-1) 1))
    rw [univ_inter, closure_Ioo (by norm_num)]
    exact isCompact_Icc
  not_isStratifiedCriticalValue₁ := not_isStratifiedCriticalValue₁_bump
  not_isStratifiedCriticalValue₀ := not_isStratifiedCriticalValue₀_bump

section Perturbation

variable {S : AnalyticManifoldSetSystem.{0}} {U₀ U₁ : OpenWithDefiningFunction S 𝓘(ℝ, ℝ) ℝ}

/-- Characterisation: a perturbation is needed for `U₀ = (ℝ, 1)` and `U₁ = ((-1, 1), 1 - x⁴)`. For
all levels and dilations the function `f₁ - ε₀f₀ = log(1 - x⁴)` has a degenerate critical point at
`0`. Catches a perturbation that does not enter the conditions. -/
theorem perturbation_ne_zero_of_quartic (h₀ : U₀.definingFunction = fun _ => 1)
    (h₁ : U₁.definingFunction = ComplementaryLemmas.Line.oneSubPow 4)
    (P : OpenWithDefiningFunction.MorsePair U₀ U₁) : P.perturbation ≠ 0 := by
  intro h
  have hd := P.isDirectedPair
  simp only [h, h₀, h₁, Real.log_one, mul_zero, sub_zero, Pi.zero_apply, add_zero] at hd
  have hη₀ : P.η₀ < 1 := by
    by_contra! hη
    refine MorsePair.mfderiv_ne_zero_of_le_η₀ P (x := 0) (by rw [h₀]; exact one_pos)
      (by rw [h₀]; exact hη) ?_
    rw [h₀]
    exact mfderiv_const
  have h0 : ComplementaryLemmas.Line.oneSubPow 4 0 = 1 := by norm_num [ComplementaryLemmas.Line.oneSubPow]
  have hη₁ : P.η₁ < 1 := by
    by_contra! hη
    refine MorsePair.mfderiv_ne_zero_of_le_η₁ P (x := 0) (by rw [h₁, h0]; exact one_pos)
      (by rw [h₁, h0]; exact hη) ?_
    rw [h₁, ComplementaryLemmas.Line.mfderiv_eq_zero_iff,
      (ComplementaryLemmas.Line.hasDerivAt_oneSubPow (by decide) (by norm_num) (by norm_num)).deriv]
    norm_num
  exact ComplementaryLemmas.Line.deriv_deriv_ne_zero hd (x := 0) (by rw [h0]; linarith) (by linarith)
    ComplementaryLemmas.Line.deriv_deriv_log_oneSubPow_four.1
    ComplementaryLemmas.Line.deriv_deriv_log_oneSubPow_four.2

/-- Characterisation: with a perturbation, `(ℝ, 1)` and `((-1, 1), 1 - x⁴)` have a Morse pair.
Catches a definition without perturbations. -/
theorem nonempty_morsePair_of_quartic (hS : ∀ A, A ∈ S 𝓘(ℝ, ℝ) ℝ)
    (h₀ : U₀.definingFunction = fun _ => 1)
    (h₁ : U₁.definingFunction = ComplementaryLemmas.Line.oneSubPow 4) :
    Nonempty (OpenWithDefiningFunction.MorsePair U₀ U₁) := by
  have h4 : Even 4 := by decide
  have hU₀ : U₀.carrier = univ := by
    rw [openCarrier_eq, h₀]
    exact eq_univ_of_forall fun _ => one_pos (α := ℝ)
  have hU₁ : U₁.carrier ⊆ Ioo (-1) 1 := by
    rw [openCarrier_eq, h₁]
    intro x hx
    by_contra h
    exact lt_irrefl (0 : ℝ) ((ComplementaryLemmas.Line.oneSubPow_eq_zero h4 h) ▸ hx)
  have hI : ∀ x, 15 / 16 ≤ ComplementaryLemmas.Line.oneSubPow 4 x → x ∈ Ioo (-1 : ℝ) 1 := fun x hx => by
    by_contra h
    rw [ComplementaryLemmas.Line.oneSubPow_eq_zero h4 h] at hx
    norm_num at hx
  have hx0 : ∀ x, ComplementaryLemmas.Line.oneSubPow 4 x = 15 / 16 → x ≠ 0 := by
    rintro x hx rfl
    norm_num [ComplementaryLemmas.Line.oneSubPow] at hx
  have hd : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < 1 - x ^ 4 := fun x hx =>
    ComplementaryLemmas.Line.one_sub_pow_pos h4 (by norm_num) hx
  have hF₀ : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun y => Real.log (ComplementaryLemmas.Line.oneSubPow 4 y) -
      1 * Real.log 1) (-(4 * x ^ 3) / (1 - x ^ 4)) x := fun x hx =>
    (ComplementaryLemmas.Line.hasDerivAt_log_oneSubPow h4 (by norm_num) hx).sub_const _
  have hF : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun y => Real.log (ComplementaryLemmas.Line.oneSubPow 4 y) -
      1 * Real.log 1 + -y ^ 2) (-1 * (x * (2 + 4 * x ^ 2 / (1 - x ^ 4)))) x := fun x hx =>
    ((hF₀ x hx).add (hasDerivAt_pow 2 x).neg).congr_deriv (by norm_num; ring)
  have hh : ∀ x ∈ Ioo (-1 : ℝ) 1,
      deriv (fun y => ComplementaryLemmas.Line.oneSubPow 4 y - 15 / 16) x = -(4 * x ^ 3) := fun x hx =>
    ((ComplementaryLemmas.Line.hasDerivAt_oneSubPow h4 (by norm_num) hx).sub_const _).deriv
  obtain ⟨g, hg⟩ := ComplementaryLemmas.Line.exists_isDirectedPair (Or.inr rfl)
    (h₀ := fun y => ComplementaryLemmas.Line.oneSubPow 4 y - 15 / 16) (h₁ := fun _ => 1 - 1 / 2)
    (contDiffOn_const.add ((contDiffOn_const.mul (contDiffOn_id.pow 2)).div
      (contDiffOn_const.sub (contDiffOn_id.pow 4)) fun x hx => (hd x hx).ne'))
    (fun x hx => add_pos_of_pos_of_nonneg two_pos (div_nonneg (by positivity) (hd x hx).le)) hF
    (fun x hx => by
      rcases ComplementaryLemmas.Line.deriv_eq_or_eq_zero (F := fun y =>
        Real.log (ComplementaryLemmas.Line.oneSubPow 4 y) - 1 * Real.log 1 + -y ^ 2)
        (fun y => (hasDerivAt_pow 2 y).neg) (fun y hy => by
          simp [ComplementaryLemmas.Line.oneSubPow_eq_zero h4 hy]) hx with h | h <;> rw [h] <;>
        norm_num
      nlinarith [mul_self_nonneg x])
    (fun x hx _ => hI x (sub_nonneg.1 hx)) (fun x _ hx => by
      have hxI := hI x (sub_eq_zero.1 hx).ge
      have h1 : 0 < x ^ 4 := by
        have := hx0 x (sub_eq_zero.1 hx)
        positivity
      have h2 : 0 < 2 + 4 * x ^ 2 / (1 - x ^ 4) :=
        add_pos_of_pos_of_nonneg two_pos (div_nonneg (by positivity) (hd x hxI).le)
      rw [hh x hxI, (hF x hxI).deriv]
      exact (mul_pos (mul_pos four_pos h1) h2).trans_eq (by ring)) fun x _ h => by norm_num at h
  exact ⟨{
    η₀ := 1 / 2
    η₁ := 15 / 16
    ε := 1
    η₀_pos := by norm_num
    η₁_pos := by norm_num
    ε_pos := one_pos
    metric := g
    hasDirectedGradient := by
      rw [h₀, h₁]
      refine ComplementaryLemmas.Line.hasDirectedGradient_iff.2 ⟨fun x _ hx => ?_, fun x _ h => ?_⟩
      · have hxI := hI x (sub_eq_zero.1 hx).ge
        have h1 : 0 < x ^ 6 := by
          have := hx0 x (sub_eq_zero.1 hx)
          positivity
        rw [hh x hxI, (hF₀ x hxI).deriv]
        exact (div_pos (mul_pos (by norm_num : (0 : ℝ) < 16) h1) (hd x hxI)).trans_eq (by ring)
      · norm_num at h
    perturbation := fun x => -x ^ 2
    isDirectedPair := by
      rw [h₀, h₁]
      exact hg
    isCompact_region := isCompact_Icc.of_isClosed_subset
      ((isClosed_le continuous_const U₀.continuous_definingFunction).inter
        (isClosed_le continuous_const U₁.continuous_definingFunction))
      fun x hx => Ioo_subset_Icc_self (hI x (h₁ ▸ hx.2))
    isCompact_closure := by
      rw [hU₀, univ_inter]
      exact isCompact_Icc.of_isClosed_subset isClosed_closure
        ((closure_mono hU₁).trans (closure_Ioo (by norm_num)).le)
    not_isStratifiedCriticalValue₁ := by
      refine ⟨_, ComplementaryLemmas.Line.isConormalOfStratification S hS 1 ⟨∅, ?_⟩, ?_⟩
      · rw [hU₀, frontier_univ, preimage_empty]
      · rw [h₁]
        rintro r hr ⟨x, hx, rfl⟩
        have hxI : x ∈ Ioo (-1) 1 := by
          by_contra h
          exact lt_irrefl (0 : ℝ) (ComplementaryLemmas.Line.oneSubPow_eq_zero h4 h ▸ hr.1)
        rcases ComplementaryLemmas.Line.eq_or_mfderiv_eq_zero hx with rfl | h
        · exact lt_irrefl _ hxI.2
        · rw [ComplementaryLemmas.Line.mfderiv_eq_zero_iff,
            (ComplementaryLemmas.Line.hasDerivAt_oneSubPow h4 (by norm_num) hxI).deriv] at h
          obtain rfl : x = 0 := by simpa using h
          exact absurd hr.2 (by norm_num [ComplementaryLemmas.Line.oneSubPow])
    not_isStratifiedCriticalValue₀ := by
      rw [h₀]
      rintro r hr ⟨x, -, hx⟩
      have : (1 : ℝ) = r := hx
      linarith [hr.2] }⟩

/-- Characterisation: the dilation `ε₀` is small in terms of `η₁`. For `U₀ = (ℝ, eˣ)` and
`U₁ = ((-1, 1), 1 - x²)` the gradient of `f₁ - ε₀f₀ = log(1 - x²) - ε₀x` points inward at `-3/4`
only for `ε₀ < 24/7`, whatever the perturbation. Catches a dilation without a bound. -/
theorem ε_lt_of_exp (h₀ : U₀.definingFunction = Real.exp)
    (h₁ : U₁.definingFunction = ComplementaryLemmas.Line.oneSubPow 2)
    (P : OpenWithDefiningFunction.MorsePair U₀ U₁) (hη₀ : P.η₀ ≤ Real.exp (-1))
    (hη₁ : P.η₁ = 7 / 16) : P.ε < 24 / 7 := by
  have hI : -(3 / 4) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have h := (ComplementaryLemmas.Line.hasDirectedGradient_iff.1 P.hasDirectedGradient).1 (-(3 / 4))
    (by rw [h₀, sub_nonneg]; exact hη₀.trans (Real.exp_le_exp.2 (by norm_num)))
    (by rw [h₁, hη₁, ComplementaryLemmas.Line.oneSubPow_eq (by decide) (by norm_num) hI]; norm_num)
  have hd : HasDerivAt (fun y => Real.log (ComplementaryLemmas.Line.oneSubPow 2 y) - P.ε * y)
      (24 / 7 - P.ε) (-(3 / 4)) :=
    ((ComplementaryLemmas.Line.hasDerivAt_log_oneSubPow (n := 2) (by decide) (by norm_num) hI).sub
      ((hasDerivAt_id' _).const_mul P.ε)).congr_deriv (by norm_num)
  simp only [h₀, h₁, Real.log_exp] at h
  rw [hd.deriv, ((ComplementaryLemmas.Line.hasDerivAt_oneSubPow (n := 2) (by decide) (by norm_num)
    hI).sub_const _).deriv] at h
  norm_num at h
  linarith

end Perturbation

end MorModel

end MorModel

end Manifold.AInfinitySanity
