/-
Special differential forms near a cusp of a modular curve.
-/
import Canon.Lemmas.ComplementaryLemmas.CuspForms.Basic
import Canon.Lemmas.ComplementaryLemmas.CuspForms.HalfPlane
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Special forms near a cusp

The unit disc with the coordinate `q` is a neighbourhood of the cusp `q = 0` in the completed
modular curve.  A form is special if near the cusp it is a constant in degree `0`, a constant
multiple of `dx` in degree `1`, and zero in degree `2`.  The constants have weight `0`, and the
multiples of `dx` have weight `1`.

## Main results

* `ComplementaryLemmas.CuspForms.exists_special_of_d_eq_zero`: near each point a closed form is the sum of
  a special form and an exact one.
* `ComplementaryLemmas.CuspForms.exists_special_of_eq_dFrom`: near each point an exact special form is the
  derivative of a special form.
-/

noncomputable section

open CategoryTheory Complex Set TopologicalSpace Opposite
open scoped ContDiff

namespace ComplementaryLemmas.CuspForms

/-- The unit disc, which is the quotient of the upper half-plane together with the cusp. -/
abbrev disc : TopCat.{0} := TopCat.of {q : ℂ // ‖q‖ < 1}

/-- The inclusion of the quotient in the disc. -/
def inclusion : puncturedDisc ⟶ disc :=
  TopCat.ofHom ⟨fun q => ⟨q.1, q.2.2⟩, by fun_prop⟩

/-- The cusp `q = 0`. -/
def cusp : disc := ⟨0, by simp⟩

/-- The neighbourhood `y > c` of the cusp. -/
def nbhd (c : ℝ) : Opens disc :=
  ⟨{q | ‖q.1‖ < Real.exp (-(2 * Real.pi * c))},
    isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const⟩

theorem cusp_mem_nbhd (c : ℝ) : cusp ∈ nbhd c := by
  show ‖(0 : ℂ)‖ < _
  rw [norm_zero]
  exact Real.exp_pos _

/-- The part of an open set of the disc off the cusp. -/
abbrev off (U : Opens disc) : Opens puncturedDisc := (Opens.map inclusion).obj U

theorem norm_exp_eq (z : ℂ) : ‖exp (2 * Real.pi * I * z)‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  rw [norm_exp]
  congr 1
  simp [mul_re, mul_im]

theorem cover_nbhd {c : ℝ} (hc : 0 ≤ c) : cover (off (nbhd c)) = above c := by
  ext z
  constructor
  · rintro ⟨q, hq, he⟩
    have h1 : ‖(q : ℂ)‖ < Real.exp (-(2 * Real.pi * c)) := hq
    rw [he, norm_exp_eq, Real.exp_lt_exp] at h1
    have := Real.pi_pos
    show c < z.im
    nlinarith
  · intro hz
    have hz' : c < z.im := hz
    have hpi := Real.pi_pos
    have h1 : ‖exp (2 * Real.pi * I * z)‖ < Real.exp (-(2 * Real.pi * c)) := by
      rw [norm_exp_eq, Real.exp_lt_exp]
      nlinarith
    refine ⟨⟨exp (2 * Real.pi * I * z), exp_ne_zero _, ?_⟩, h1, rfl⟩
    refine h1.trans_le ?_
    rw [Real.exp_le_one_iff]
    nlinarith

/-- The neighbourhoods `y > c` are a basis. -/
theorem exists_nbhd_le {U : Opens disc} (hU : cusp ∈ U) (b : ℝ) :
    ∃ c, 0 ≤ c ∧ b ≤ c ∧ nbhd c ≤ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 U.isOpen cusp hU
  refine ⟨max (max 0 b) (-Real.log ε / (2 * Real.pi)), (le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _), fun q hq => hball ?_⟩
  have h1 : ‖(q : ℂ)‖ < Real.exp (-(2 * Real.pi *
    max (max 0 b) (-Real.log ε / (2 * Real.pi)))) := hq
  have h2 : Real.exp (-(2 * Real.pi * max (max 0 b) (-Real.log ε / (2 * Real.pi)))) ≤ ε := by
    rw [← Real.le_log_iff_exp_le hε]
    have h3 := le_max_right (max 0 b) (-Real.log ε / (2 * Real.pi))
    rw [div_le_iff₀ (by positivity)] at h3
    linarith
  rw [Metric.mem_ball, Subtype.dist_eq]
  show dist (q : ℂ) 0 < ε
  rw [dist_zero_right]
  exact h1.trans_le h2

/-- The forms `1`, `dx` and `0` of degree `0`, `1` and at least `2`. -/
def parallel : (i : ℕ) → ℂ [⋀^Fin i]→L[ℝ] ℂ
  | 0 => ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) 1
  | 1 => dx
  | _ + 2 => 0

/-- The form with the constant value `a • parallel i`. -/
def constant (W : Opens puncturedDisc) (i : ℕ) (a : ℂ) : invariantForms W i :=
  ⟨(cover W).indicator fun _ => a • parallel i, indicator_mem (fun _ => rfl) contDiffOn_const⟩

variable {U V : Opens disc} {W : Opens puncturedDisc} {i : ℕ}

theorem constant_apply (a : ℂ) {z : ℂ} (hz : z ∈ cover W) :
    (constant W i a).1 z = a • parallel i :=
  indicator_of_mem hz fun _ => a • parallel i

theorem extDeriv_eq_zero_of_eq {α : invariantForms W i} {z : ℂ} {β : ℂ [⋀^Fin i]→L[ℝ] ℂ} {c : ℝ}
    (h : ∀ w ∈ above c, α.1 w = β) (hz : z ∈ above c) : extDeriv α.1 z = 0 := by
  have he : α.1 =ᶠ[nhds z] fun _ => β := by
    filter_upwards [(isOpen_above c).mem_nhds hz] with w hw using h w hw
  rw [he.extDeriv_eq, extDeriv, fderiv_fun_const]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ ℂ ℂ)

/-- The special forms on an open set of the disc. -/
def special (U : Opens disc) (i : ℕ) : Submodule ℂ (invariantForms (off U) i) where
  carrier := {α | cusp ∈ U → ∃ c, 0 ≤ c ∧ nbhd c ≤ U ∧
    ∃ a : ℂ, ∀ z ∈ above c, α.1 z = a • parallel i}
  zero_mem' h := by
    obtain ⟨c, hc, -, hU⟩ := exists_nbhd_le h 0
    exact ⟨c, hc, hU, 0, fun z _ => (zero_smul ℂ (parallel i)).symm⟩
  add_mem' {α β} hα hβ h := by
    obtain ⟨c, hc, hU, a, ha⟩ := hα h
    obtain ⟨c', hc', hU', b, hb⟩ := hβ h
    obtain ⟨e, he, hce, hUe⟩ := exists_nbhd_le h (max c c')
    refine ⟨e, he, hUe, a + b, fun z hz => ?_⟩
    have hz' : e < z.im := hz
    show α.1 z + β.1 z = _
    rw [ha z (((le_max_left _ _).trans hce).trans_lt hz'),
      hb z (((le_max_right _ _).trans hce).trans_lt hz')]
    exact (add_smul a b (parallel i)).symm
  smul_mem' b α hα h := by
    obtain ⟨c, hc, hU, a, ha⟩ := hα h
    refine ⟨c, hc, hU, b * a, fun z hz => ?_⟩
    show b • α.1 z = _
    rw [ha z hz]
    exact smul_smul b a (parallel i)

theorem off_mono (h : V ≤ U) : off V ≤ off U := (Opens.map inclusion).monotone h

theorem above_subset {c : ℝ} (hc : 0 ≤ c) (h : nbhd c ≤ U) : above c ⊆ cover (off U) := by
  rw [← cover_nbhd hc]
  exact cover_mono (off_mono h)

theorem d_mem_special {α : invariantForms (off U) i} (hα : α ∈ special U i) :
    d (off U) i α ∈ special U (i + 1) := fun h => by
  obtain ⟨c, hc, hU, a, ha⟩ := hα h
  refine ⟨c, hc, hU, 0, fun z hz => ?_⟩
  rw [d_apply _ (above_subset hc hU hz), extDeriv_eq_zero_of_eq ha hz]
  exact (zero_smul ℂ (parallel (i + 1))).symm

theorem restrict_mem_special (hV : V ≤ U) {α : invariantForms (off U) i} (hα : α ∈ special U i) :
    restrict (off_mono hV) i α ∈ special V i := fun h => by
  obtain ⟨c, hc, hU, a, ha⟩ := hα (hV h)
  obtain ⟨e, he, hce, hVe⟩ := exists_nbhd_le h c
  refine ⟨e, he, hVe, a, fun z hz => ?_⟩
  rw [restrict_apply _ _ (above_subset he hVe hz)]
  exact ha z (hce.trans_lt hz)

/-- A form that is special near every point is special. -/
theorem mem_special_of_forall {α : invariantForms (off U) i} (hα : ∀ y ∈ U, ∃ (V : Opens disc)
    (h : V ≤ U), y ∈ V ∧ restrict (off_mono h) i α ∈ special V i) : α ∈ special U i := fun h => by
  obtain ⟨V, hV, hy, hs⟩ := hα cusp h
  obtain ⟨c, hc, hVc, a, ha⟩ := hs hy
  refine ⟨c, hc, hVc.trans hV, a, fun z hz => ?_⟩
  rw [← ha z hz, restrict_apply _ _ (above_subset hc hVc hz)]

/-- The special forms of weight `χ` on a neighbourhood of the cusp: the constants have weight `0`,
and the multiples of `dx` have weight `1`. -/
def weightSpace (V : Opens disc) (i χ : ℕ) : Submodule ℂ (invariantForms (off V) i) :=
  if χ = i then Submodule.span ℂ {constant (off V) i 1} else ⊥

theorem smul_constant (a : ℂ) : a • constant W i 1 = constant W i a :=
  ext_cover fun z hz => by
    show a • (constant W i 1).1 z = _
    rw [constant_apply 1 hz, constant_apply a hz]
    exact (smul_smul a 1 (parallel i)).trans (by rw [mul_one])

theorem mem_weightSpace {χ : ℕ} {α : invariantForms (off V) i} :
    α ∈ weightSpace V i χ ↔ ∃ a, α = constant (off V) i a ∧ (χ ≠ i → a = 0) := by
  have h0 : constant (off V) i 0 = 0 := by rw [← smul_constant, zero_smul]
  by_cases h : χ = i
  · rw [weightSpace, if_pos h, Submodule.mem_span_singleton]
    simp only [smul_constant, h, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true, eq_comm]
  · rw [weightSpace, if_neg h, Submodule.mem_bot]
    constructor
    · rintro rfl
      exact ⟨0, h0.symm, fun _ => rfl⟩
    · rintro ⟨a, rfl, ha⟩
      rw [ha h, h0]

theorem iSupIndep_weightSpace (V : Opens disc) (i : ℕ) : iSupIndep (weightSpace V i) := fun χ => by
  by_cases h : χ = i
  · have h1 : ⨆ (j) (_ : j ≠ χ), weightSpace V i j = ⊥ :=
      iSup₂_eq_bot.2 fun j hj => if_neg fun e => hj (e.trans h.symm)
    rw [h1]
    exact disjoint_bot_right
  · rw [weightSpace, if_neg h]
    exact disjoint_bot_left

theorem weightSpace_le_special {c : ℝ} (hc : 0 ≤ c) (i χ : ℕ) :
    weightSpace (nbhd c) i χ ≤ special (nbhd c) i := fun α hα _ => by
  obtain ⟨a, rfl, -⟩ := mem_weightSpace.1 hα
  exact ⟨c, hc, le_rfl, a, fun z hz => constant_apply a (by rwa [cover_nbhd hc])⟩

theorem d_constant (a : ℂ) : d W i (constant W i a) = 0 := ext_cover fun z hz => by
  have he : (constant W i a).1 =ᶠ[nhds z] fun _ => a • parallel i := by
    filter_upwards [(isOpen_cover W).mem_nhds hz] with w hw using constant_apply a hw
  rw [d_apply _ hz, he.extDeriv_eq, extDeriv, fderiv_fun_const]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ ℂ ℂ)

theorem d_mem_weightSpace {χ : ℕ} {α : invariantForms (off V) i} (hα : α ∈ weightSpace V i χ) :
    d (off V) i α ∈ weightSpace V (i + 1) χ := by
  obtain ⟨a, rfl, -⟩ := mem_weightSpace.1 hα
  rw [d_constant]
  exact zero_mem _

theorem restrict_constant (h : V ≤ U) (a : ℂ) :
    restrict (off_mono h) i (constant (off U) i a) = constant (off V) i a :=
  ext_cover fun z hz => by
    rw [restrict_apply _ _ hz, constant_apply a hz, constant_apply a (cover_mono (off_mono h) hz)]

theorem restrict_mem_weightSpace {χ : ℕ} (h : V ≤ U) {α : invariantForms (off U) i}
    (hα : α ∈ weightSpace U i χ) : restrict (off_mono h) i α ∈ weightSpace V i χ := by
  obtain ⟨a, rfl, ha⟩ := mem_weightSpace.1 hα
  exact mem_weightSpace.2 ⟨a, restrict_constant h a, ha⟩

/-- On a neighbourhood of the cusp a special form is a constant multiple of `1`, `dx` or `0`. -/
theorem exists_restrict_eq_constant (h : cusp ∈ U) {α : invariantForms (off U) i}
    (hα : α ∈ special U i) : ∃ c, 0 ≤ c ∧ ∃ (hU : nbhd c ≤ U) (a : ℂ),
      restrict (off_mono hU) i α = constant (off (nbhd c)) i a := by
  obtain ⟨c, hc, hU, a, ha⟩ := hα h
  refine ⟨c, hc, hU, a, ext_cover fun z hz => ?_⟩
  rw [restrict_apply _ _ hz, constant_apply a hz]
  exact ha z (by rwa [cover_nbhd hc] at hz)

/-- Away from the cusp every form is special. -/
theorem mem_special_of_cusp_notMem (h : cusp ∉ U) (α : invariantForms (off U) i) :
    α ∈ special U i := fun h' => absurd h' h

/-- The open set without the cusp. -/
def awayFrom (U : Opens disc) : Opens disc := ⟨(U : Set disc) \ {cusp}, U.isOpen.sdiff
  (isClosed_singleton)⟩

theorem awayFrom_le : awayFrom U ≤ U := fun _ h => h.1

theorem cusp_notMem_awayFrom : cusp ∉ awayFrom U := fun h => h.2 rfl

/-- An invariant form on the half-plane `y > c`, as a form on the neighbourhood of the cusp. -/
theorem indicator_above_mem {c : ℝ} (hc : 0 ≤ c) {β : ℂ → ℂ [⋀^Fin i]→L[ℝ] ℂ}
    (h1 : ∀ z ∈ above c, β (z + 1) = β z) (h2 : ContDiffOn ℝ ∞ β (above c)) :
    (above c).indicator β ∈ invariantForms (off (nbhd c)) i := by
  refine ⟨fun z => ?_, ?_, fun z hz => ?_⟩
  · by_cases hz : z ∈ above c
    · rw [indicator_of_mem hz, indicator_of_mem (add_one_mem_above.2 hz), h1 z hz]
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt add_one_mem_above.1 hz)]
  · rw [cover_nbhd hc]
    exact h2.congr fun z hz => indicator_of_mem hz β
  · rw [cover_nbhd hc] at hz
    exact indicator_of_notMem hz β

/-- A closed form near the cusp is the sum of a constant one and an exact one. -/
theorem exists_constant_add_d {c : ℝ} (hc : 0 ≤ c) (α : invariantForms (off (nbhd c)) (i + 1))
    (hα : d _ _ α = 0) : ∃ (a : ℂ) (β : invariantForms (off (nbhd c)) i),
      α - constant _ (i + 1) a = d _ i β := by
  have hs : ContDiffOn ℝ ∞ α.1 (above c) := by
    rw [← cover_nbhd hc]
    exact α.2.2.1
  have key : ∀ (a : ℂ) (β : ℂ → ℂ [⋀^Fin i]→L[ℝ] ℂ) (h1 : ∀ z ∈ above c, β (z + 1) = β z)
      (h2 : ContDiffOn ℝ ∞ β (above c)),
      (∀ z ∈ above c, α.1 z - a • parallel (i + 1) = extDeriv β z) →
      α - constant _ (i + 1) a = d _ i ⟨_, indicator_above_mem hc h1 h2⟩ := by
    intro a β h1 h2 h3
    refine ext_cover fun z hz => ?_
    have hz' : z ∈ above c := by rwa [cover_nbhd hc] at hz
    have he : (above c).indicator β =ᶠ[nhds z] β := by
      filter_upwards [(isOpen_above c).mem_nhds hz'] with w hw using indicator_of_mem hw β
    rw [d_apply _ hz, he.extDeriv_eq, ← h3 z hz']
    show α.1 z - (constant _ (i + 1) a).1 z = _
    rw [constant_apply a hz]
  match i with
  | 0 =>
    obtain ⟨a, β, h1, h2, h3⟩ := exists_invariant_primitive_one α.2.1 hs fun z hz => by
      have hz' : z ∈ cover (off (nbhd c)) := by rwa [cover_nbhd hc]
      rw [← d_apply α hz', hα]
      rfl
    exact ⟨a, _, key a β h1 h2 h3⟩
  | 1 =>
    obtain ⟨β, h1, h2, h3⟩ := exists_invariant_primitive_two α.2.1 hs
    refine ⟨0, _, key 0 β (fun z _ => h1 z) h2 fun z hz => ?_⟩
    rw [← h3 z hz]
    exact (congrArg _ (zero_smul ℂ (parallel 2))).trans (sub_zero _)
  | k + 2 =>
    exact ⟨0, 0, ext_cover fun z _ => (eq_zero_of_three_le (Nat.le_add_left 3 k) _).trans
      (eq_zero_of_three_le (Nat.le_add_left 3 k) _).symm⟩

/-- A constant form near the cusp that is exact is zero. -/
theorem constant_eq_zero_of_eq_d {c : ℝ} (hc : 0 ≤ c) {a : ℂ} {β : invariantForms (off (nbhd c)) i}
    (h : constant _ (i + 1) a = d _ i β) : constant (off (nbhd c)) (i + 1) a = 0 := by
  match i with
  | 0 =>
    have hs : ContDiffOn ℝ ∞ β.1 (above c) := by
      rw [← cover_nbhd hc]
      exact β.2.2.1
    have ha : a = 0 := eq_zero_of_smul_dx_eq β.2.1 hs fun z hz => by
      have hz' : z ∈ cover (off (nbhd c)) := by rwa [cover_nbhd hc]
      rw [← d_apply β hz', ← h, constant_apply a hz']
      rfl
    rw [ha, ← smul_constant, zero_smul]
  | k + 1 =>
    exact ext_cover fun z hz => (constant_apply a hz).trans
      (smul_zero (A := ℂ [⋀^Fin (k + 2)]→L[ℝ] ℂ) a)

/-- A closed function near the cusp is constant. -/
theorem exists_eq_constant {c : ℝ} (hc : 0 ≤ c) (α : invariantForms (off (nbhd c)) 0)
    (hα : d _ _ α = 0) : ∃ a, α = constant _ 0 a := by
  have hs : ContDiffOn ℝ ∞ α.1 (above c) := by
    rw [← cover_nbhd hc]
    exact α.2.2.1
  obtain ⟨A, hA⟩ := exists_eq_of_extDeriv_eq_zero hs fun z hz => by
    have hz' : z ∈ cover (off (nbhd c)) := by rwa [cover_nbhd hc]
    rw [← d_apply α hz', hα]
    rfl
  refine ⟨A ![], ext_cover fun z hz => ?_⟩
  rw [constant_apply _ hz, hA z (by rwa [cover_nbhd hc] at hz)]
  ext v
  rw [Subsingleton.elim v ![]]
  exact (mul_one (A ![])).symm

theorem dFrom_restrict (h : V ≤ U) (β : invariantForms (off U) (i - 1)) :
    dFrom (off V) i (restrict (off_mono h) (i - 1) β) =
      restrict (off_mono h) i (dFrom (off U) i β) := by
  match i with
  | 0 => exact (map_zero _).symm
  | i + 1 => exact d_restrict _ β

/-- Near each point a closed form is the sum of a special form and an exact one. -/
theorem exists_special_of_d_eq_zero {y : disc} (hy : y ∈ U) (α : invariantForms (off U) i)
    (hα : d _ i α = 0) : ∃ (V : Opens disc) (h : V ≤ U), y ∈ V ∧ ∃ σ ∈ special V i, ∃ β,
      restrict (off_mono h) i α - σ = dFrom (off V) i β := by
  by_cases hyc : y = cusp
  · subst hyc
    obtain ⟨c, hc, -, hU⟩ := exists_nbhd_le hy 0
    have hd : d _ i (restrict (off_mono hU) i α) = 0 := by rw [d_restrict, hα, map_zero]
    have hs (a : ℂ) : constant (off (nbhd c)) i a ∈ special (nbhd c) i := fun _ =>
      ⟨c, hc, le_rfl, a, fun z hz => constant_apply a (by rwa [cover_nbhd hc])⟩
    refine ⟨nbhd c, hU, cusp_mem_nbhd c, ?_⟩
    match i with
    | 0 =>
      obtain ⟨a, h⟩ := exists_eq_constant hc _ hd
      exact ⟨_, hs a, 0, (sub_eq_zero.2 h).trans (map_zero _).symm⟩
    | k + 1 =>
      obtain ⟨a, β, h⟩ := exists_constant_add_d hc _ hd
      exact ⟨_, hs a, β, h⟩
  · refine ⟨awayFrom U, awayFrom_le, ⟨hy, hyc⟩, restrict (off_mono awayFrom_le) i α,
      mem_special_of_cusp_notMem cusp_notMem_awayFrom _, 0, ?_⟩
    rw [map_zero]
    exact sub_self (restrict (off_mono awayFrom_le) i α)

/-- Near each point an exact special form is the derivative of a special form. -/
theorem exists_special_of_eq_dFrom {y : disc} (hy : y ∈ U) {σ : invariantForms (off U) i}
    (hσ : σ ∈ special U i) {β : invariantForms (off U) (i - 1)} (h : σ = dFrom (off U) i β) :
    ∃ (V : Opens disc) (h : V ≤ U), y ∈ V ∧ ∃ τ ∈ special V (i - 1),
      restrict (off_mono h) i σ = dFrom (off V) i τ := by
  by_cases hyc : y = cusp
  · subst hyc
    obtain ⟨c, hc, hU, a, ha⟩ := exists_restrict_eq_constant hy hσ
    refine ⟨nbhd c, hU, cusp_mem_nbhd c, 0, zero_mem _, ?_⟩
    rw [map_zero]
    match i with
    | 0 => rw [h]; exact map_zero _
    | k + 1 =>
      rw [ha]
      refine constant_eq_zero_of_eq_d (β := restrict (off_mono hU) k β) hc ?_
      rw [← ha, h, d_restrict]
      rfl
  · exact ⟨awayFrom U, awayFrom_le, ⟨hy, hyc⟩, restrict (off_mono awayFrom_le) (i - 1) β,
      mem_special_of_cusp_notMem cusp_notMem_awayFrom _, by rw [h, dFrom_restrict awayFrom_le]⟩

end ComplementaryLemmas.CuspForms
