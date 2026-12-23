/-
The monoid of string links in a thickened surface, after Habiro, Claspers and finite type
invariants of links, §5.1.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The monoid of string links

Let `S` be a surface and `x 0, …, x (n - 1)` distinct points of its interior.  An `n`-string link
in the thickened surface `S × [0, 1]` consists of `n` disjoint arcs, the `i`-th of which runs from
`(x i, 0)` to `(x i, 1)`.  Two string links are composed by stacking: the first is squeezed into
the lower half `S × [0, 1/2]` and the second into the upper half `S × [1/2, 1]`.  On the classes
of string links up to isotopy this is the product of a monoid, whose unit is the class of the
trivial string link, made of the vertical arcs `{x i} × [0, 1]`.

For the stack of two string links to be a smooth string link again, the string links are taken
in vertical position: near the two faces `S × {0}` and `S × {1}` every strand is the vertical arc
over its point `x i`, run at unit speed.

## Main definitions

* `Clasper.VerticalStringLink I x`: the string links over the points `x` in vertical position.
* `Clasper.VerticalStringLink.Isotopic`: isotopy of such string links.
* `Clasper.StringLinkClass I x`: the set of isotopy classes.
* `Clasper.StringLinkClass.monoid`: the monoid of string links.
* `Clasper.StringLinkClass.pureBraids`: the classes of the pure braids, a submonoid.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-- The curves `t ↦ (σ i t, h i t)` in `S × ℝ`, for `i < n`, form an `n`-string link over the
points `x 0, …, x (n - 1)` in vertical position: the `i`-th curve is smooth with nowhere
vanishing velocity, it is the vertical line `t ↦ (x i, t)` for `t ≤ ε` and for `t ≥ 1 - ε`, its
height `h i t` lies strictly between `0` and `1` for `0 < t < 1`, it stays over the interior of
`S`, and the `n` curves are injective and pairwise disjoint.  The part `0 ≤ t ≤ 1` of the `i`-th
curve is the `i`-th strand, an arc in `S × [0, 1]` from `(x i, 0)` to `(x i, 1)`. -/
def IsVerticalStringLink (x : Fin n ↪ I.interior S) (σ : Fin n → ℝ → S) (h : Fin n → ℝ → ℝ) :
    Prop :=
  (∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (σ i)) ∧ (∀ i, ContDiff ℝ ∞ (h i)) ∧
  (∃ ε : ℝ, 0 < ε ∧ ∀ i t, t ≤ ε ∨ 1 - ε ≤ t → σ i t = x i ∧ h i t = t) ∧
  (∀ i t, σ i t ∈ I.interior S) ∧
  (∀ i t, 0 < t → t < 1 → 0 < h i t ∧ h i t < 1) ∧
  (∀ i t, mfderiv 𝓘(ℝ, ℝ) I (σ i) t ≠ 0 ∨ deriv (h i) t ≠ 0) ∧
  ∀ i j t t', σ i t = σ j t' → h i t = h j t' → i = j ∧ t = t'

/-- The `n`-string links over the points `x` of `S` in vertical position, each given by the
horizontal parts `σ i : ℝ → S` and the heights `h i : ℝ → ℝ` of its `n` strands. -/
def VerticalStringLink (x : Fin n ↪ I.interior S) : Type _ :=
  {γ : (Fin n → ℝ → S) × (Fin n → ℝ → ℝ) // IsVerticalStringLink I x γ.1 γ.2}

variable {I} {x : Fin n ↪ I.interior S}

namespace VerticalStringLink

/-- The horizontal part of the `i`-th strand of a string link. -/
def strand (γ : VerticalStringLink I x) (i : Fin n) (t : ℝ) : S := γ.1.1 i t

/-- The height of the `i`-th strand of a string link. -/
def height (γ : VerticalStringLink I x) (i : Fin n) (t : ℝ) : ℝ := γ.1.2 i t

@[ext]
theorem ext {γ γ' : VerticalStringLink I x} (hs : ∀ i t, γ.strand i t = γ'.strand i t)
    (hh : ∀ i t, γ.height i t = γ'.height i t) : γ = γ' :=
  Subtype.ext (Prod.ext (funext fun i => funext (hs i)) (funext fun i => funext (hh i)))

theorem contMDiff_strand (γ : VerticalStringLink I x) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ.strand i) := γ.2.1 i

theorem contDiff_height (γ : VerticalStringLink I x) (i : Fin n) : ContDiff ℝ ∞ (γ.height i) :=
  γ.2.2.1 i

theorem exists_collar (γ : VerticalStringLink I x) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
      ∀ i t, t ≤ ε ∨ 1 - ε ≤ t → γ.strand i t = x i ∧ γ.height i t = t := by
  obtain ⟨ε, hε, h⟩ := γ.2.2.2.1
  refine ⟨min ε (1 / 4), lt_min hε (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun i t ht => h i t ?_⟩
  rcases ht with ht | ht
  · exact Or.inl (ht.trans (min_le_left _ _))
  · exact Or.inr ((sub_le_sub_left (min_le_left _ _) 1).trans ht)

theorem strand_mem_interior (γ : VerticalStringLink I x) (i : Fin n) (t : ℝ) :
    γ.strand i t ∈ I.interior S := γ.2.2.2.2.1 i t

theorem height_mem_Ioo (γ : VerticalStringLink I x) (i : Fin n) {t : ℝ} (h0 : 0 < t)
    (h1 : t < 1) : 0 < γ.height i t ∧ γ.height i t < 1 := γ.2.2.2.2.2.1 i t h0 h1

theorem velocity_ne_zero (γ : VerticalStringLink I x) (i : Fin n) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (γ.strand i) t ≠ 0 ∨ deriv (γ.height i) t ≠ 0 := γ.2.2.2.2.2.2.1 i t

theorem eq_of_eq (γ : VerticalStringLink I x) {i j : Fin n} {t t' : ℝ}
    (hs : γ.strand i t = γ.strand j t') (hh : γ.height i t = γ.height j t') : i = j ∧ t = t' :=
  γ.2.2.2.2.2.2.2 i j t t' hs hh

theorem strand_of_nonpos (γ : VerticalStringLink I x) (i : Fin n) {t : ℝ} (ht : t ≤ 0) :
    γ.strand i t = x i := by
  obtain ⟨ε, hε, -, h⟩ := γ.exists_collar
  exact (h i t (Or.inl (ht.trans hε.le))).1

theorem height_of_nonpos (γ : VerticalStringLink I x) (i : Fin n) {t : ℝ} (ht : t ≤ 0) :
    γ.height i t = t := by
  obtain ⟨ε, hε, -, h⟩ := γ.exists_collar
  exact (h i t (Or.inl (ht.trans hε.le))).2

theorem strand_of_one_le (γ : VerticalStringLink I x) (i : Fin n) {t : ℝ} (ht : 1 ≤ t) :
    γ.strand i t = x i := by
  obtain ⟨ε, hε, -, h⟩ := γ.exists_collar
  exact (h i t (Or.inr (by linarith))).1

theorem height_of_one_le (γ : VerticalStringLink I x) (i : Fin n) {t : ℝ} (ht : 1 ≤ t) :
    γ.height i t = t := by
  obtain ⟨ε, hε, -, h⟩ := γ.exists_collar
  exact (h i t (Or.inr (by linarith))).2

theorem height_le_one (γ : VerticalStringLink I x) (i : Fin n) {t : ℝ} (ht : t ≤ 1) :
    γ.height i t ≤ 1 := by
  rcases le_or_gt t 0 with h0 | h0
  · rw [γ.height_of_nonpos i h0]; exact ht
  · rcases ht.lt_or_eq with h1 | rfl
    · exact (γ.height_mem_Ioo i h0 h1).2.le
    · rw [γ.height_of_one_le i le_rfl]

theorem height_pos (γ : VerticalStringLink I x) (i : Fin n) {t : ℝ} (ht : 0 < t) :
    0 < γ.height i t := by
  rcases lt_or_ge t 1 with h1 | h1
  · exact (γ.height_mem_Ioo i ht h1).1
  · rw [γ.height_of_one_le i h1]; exact ht

/-- The trivial string link over the points `x`: the `i`-th strand is the vertical line
`t ↦ (x i, t)`. -/
theorem isVerticalStringLink_trivial (x : Fin n ↪ I.interior S) :
    IsVerticalStringLink I x (fun i _ => (x i : S)) fun _ t => t := by
  refine ⟨fun i => contMDiff_const, fun i => contDiff_id, ⟨1 / 4, by norm_num, fun i t _ =>
    ⟨rfl, rfl⟩⟩, fun i t => (x i).2, fun i t h0 h1 => ⟨h0, h1⟩, fun i t => Or.inr ?_,
    fun i j t t' hs hh => ⟨x.injective (Subtype.ext hs), hh⟩⟩
  rw [deriv_id'']
  exact one_ne_zero

/-- The trivial string link `1_n` over the points `x`: its `i`-th strand is the vertical arc
over `x i`. -/
def trivial (x : Fin n ↪ I.interior S) : VerticalStringLink I x :=
  ⟨(fun i _ => (x i : S), fun _ t => t), isVerticalStringLink_trivial x⟩

/-- A map that is given by one smooth map where a continuous function `k` is nonpositive and by
another smooth map where `k` is positive is smooth, if the two maps agree near every zero of
`k`. -/
theorem contMDiff_ite {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : P → ℝ}
    (hk : Continuous k) {f₁ f₂ : P → S} (h₁ : ContMDiff 𝓘(ℝ, P) I ∞ f₁)
    (h₂ : ContMDiff 𝓘(ℝ, P) I ∞ f₂) (h : ∀ p, k p = 0 → f₁ =ᶠ[𝓝 p] f₂) :
    ContMDiff 𝓘(ℝ, P) I ∞ fun p => if k p ≤ 0 then f₁ p else f₂ p := by
  intro p
  rcases lt_trichotomy (k p) 0 with hp | hp | hp
  · refine (h₁ p).congr_of_eventuallyEq ?_
    filter_upwards [hk.continuousAt.eventually (gt_mem_nhds hp)] with q hq
    exact if_pos hq.le
  · refine (h₂ p).congr_of_eventuallyEq ?_
    filter_upwards [h p hp] with q hq
    split_ifs
    · exact hq
    · rfl
  · refine (h₂ p).congr_of_eventuallyEq ?_
    filter_upwards [hk.continuousAt.eventually (lt_mem_nhds hp)] with q hq
    exact if_neg (not_le.2 hq)

/-- A curve with nonzero velocity keeps a nonzero velocity after an affine change of
parameter. -/
theorem mfderiv_comp_affine_ne_zero {f : ℝ → S} (hf : ContMDiff 𝓘(ℝ, ℝ) I ∞ f) {a l : ℝ}
    (hl : l ≠ 0) {t : ℝ} (h : mfderiv 𝓘(ℝ, ℝ) I f ((t - a) / l) ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t => f ((t - a) / l)) t ≠ 0 := by
  intro h0
  apply h
  have hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t => f ((t - a) / l) :=
    hf.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => (t - a) / l).contMDiff
  have hk : ContDiff ℝ ∞ fun u : ℝ => a + l * u := by fun_prop
  have hfun : f = (fun t => f ((t - a) / l)) ∘ fun u : ℝ => a + l * u := by
    funext u
    simp only [Function.comp_apply, add_sub_cancel_left, mul_div_cancel_left₀ _ hl]
  have ht : a + l * ((t - a) / l) = t := by field_simp; ring
  have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I) ((t - a) / l)
    (g := fun t => f ((t - a) / l)) (f := fun u : ℝ => a + l * u)
    (by rw [ht]; exact hg.mdifferentiableAt (by simp))
    (hk.contMDiff.mdifferentiableAt (by simp))
  rw [← hfun, ht, h0] at hc
  rw [hc]
  exact ContinuousLinearMap.zero_comp _

/-- The derivative of a height function after an affine change of the parameter and of the
height. -/
theorem deriv_affine {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (a : ℝ) {l : ℝ} (hl : l ≠ 0) (t : ℝ) :
    deriv (fun t => a + l * h ((t - a) / l)) t = deriv h ((t - a) / l) := by
  have h1 : HasDerivAt h (deriv h ((t - a) / l)) ((t - a) / l) :=
    (hh.differentiable (by simp)).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => (t - a) / l) (1 / l) t :=
    ((hasDerivAt_id t).sub_const a).div_const l
  have h3 := ((h1.comp t h2).const_mul l).const_add a
  rw [show l * (deriv h ((t - a) / l) * (1 / l)) = deriv h ((t - a) / l) by field_simp] at h3
  exact h3.deriv

/-- A string link in vertical position squeezed between the heights `a` and `a + l`: both the
parameter and the height are carried by the affine map `u ↦ a + l u`. -/
theorem isVerticalStringLink_rescale (γ : VerticalStringLink I x) {a l : ℝ} (ha : 0 ≤ a)
    (hl : 0 < l) (hal : a + l ≤ 1) :
    IsVerticalStringLink I x (fun i t => γ.strand i ((t - a) / l))
      fun i t => a + l * γ.height i ((t - a) / l) := by
  refine ⟨fun i => (γ.contMDiff_strand i).comp
    (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => (t - a) / l).contMDiff, fun i => ?_, ?_,
    fun i t => γ.strand_mem_interior i _, fun i t h0 h1 => ?_, fun i t => ?_,
    fun i j t t' hs hh => ?_⟩
  · have := γ.contDiff_height i
    fun_prop
  · obtain ⟨ε, hε, -, hcol⟩ := γ.exists_collar
    refine ⟨l * ε, mul_pos hl hε, fun i t ht => ?_⟩
    have key : (t - a) / l ≤ ε ∨ 1 - ε ≤ (t - a) / l := by
      rcases ht with ht | ht
      · left
        rw [div_le_iff₀ hl]
        nlinarith
      · right
        rw [le_div_iff₀ hl]
        nlinarith
    obtain ⟨h1, h2⟩ := hcol i _ key
    refine ⟨h1, ?_⟩
    dsimp only
    rw [h2]
    field_simp
    ring
  · dsimp only
    rcases le_or_gt ((t - a) / l) 0 with hu | hu
    · rw [γ.height_of_nonpos i hu, mul_div_cancel₀ _ hl.ne', add_sub_cancel]
      exact ⟨h0, h1⟩
    rcases le_or_gt 1 ((t - a) / l) with hu1 | hu1
    · rw [γ.height_of_one_le i hu1, mul_div_cancel₀ _ hl.ne', add_sub_cancel]
      exact ⟨h0, h1⟩
    obtain ⟨k0, k1⟩ := γ.height_mem_Ioo i hu hu1
    constructor
    · nlinarith [mul_pos hl k0]
    · nlinarith [mul_lt_mul_of_pos_left k1 hl]
  · rcases γ.velocity_ne_zero i ((t - a) / l) with hv | hv
    · exact Or.inl (mfderiv_comp_affine_ne_zero (γ.contMDiff_strand i) hl.ne' hv)
    · exact Or.inr ((deriv_affine (γ.contDiff_height i) a hl.ne' t).trans_ne hv)
  · have hh' : γ.height i ((t - a) / l) = γ.height j ((t' - a) / l) :=
      mul_left_cancel₀ hl.ne' (add_left_cancel hh)
    obtain ⟨hij, htt⟩ := γ.eq_of_eq hs hh'
    refine ⟨hij, ?_⟩
    have := (div_left_inj' hl.ne').1 htt
    linarith

/-- The string link `γ` squeezed between the heights `a` and `a + l`, where `0 ≤ a`, `0 < l` and
`a + l ≤ 1`: the `i`-th strand is `t ↦ (σ i ((t - a) / l), a + l * h i ((t - a) / l))`.  Below
the height `a` and above the height `a + l` its strands are vertical. -/
def rescale (γ : VerticalStringLink I x) (a l : ℝ) (ha : 0 ≤ a) (hl : 0 < l) (hal : a + l ≤ 1) :
    VerticalStringLink I x :=
  ⟨(fun i t => γ.strand i ((t - a) / l), fun i t => a + l * γ.height i ((t - a) / l)),
    isVerticalStringLink_rescale γ ha hl hal⟩

theorem rescale_strand (γ : VerticalStringLink I x) {a l : ℝ} (ha : 0 ≤ a) (hl : 0 < l)
    (hal : a + l ≤ 1) (i : Fin n) (t : ℝ) :
    (γ.rescale a l ha hl hal).strand i t = γ.strand i ((t - a) / l) := rfl

theorem rescale_height (γ : VerticalStringLink I x) {a l : ℝ} (ha : 0 ≤ a) (hl : 0 < l)
    (hal : a + l ≤ 1) (i : Fin n) (t : ℝ) :
    (γ.rescale a l ha hl hal).height i t = a + l * γ.height i ((t - a) / l) := rfl

/-- Where the string link `γ` is vertical, so is the squeezed string link. -/
theorem rescale_eq_of_eq (γ : VerticalStringLink I x) {a l : ℝ} (ha : 0 ≤ a) (hl : 0 < l)
    (hal : a + l ≤ 1) {i : Fin n} {t : ℝ}
    (h : γ.strand i ((t - a) / l) = x i ∧ γ.height i ((t - a) / l) = (t - a) / l) :
    (γ.rescale a l ha hl hal).strand i t = x i ∧ (γ.rescale a l ha hl hal).height i t = t := by
  refine ⟨h.1, ?_⟩
  rw [rescale_height, h.2]
  field_simp
  ring

/-- Near the height `a` the string links `γ`, squeezed below `a`, and `γ'`, squeezed above `a`,
are vertical. -/
theorem eventually_rescale_eq (γ γ' : VerticalStringLink I x) {a : ℝ} (h0 : 0 < a)
    (h1 : a < 1) : ∀ᶠ t in 𝓝 a, ∀ i,
      ((γ.rescale 0 a le_rfl h0 (by linarith)).strand i t = x i ∧
        (γ.rescale 0 a le_rfl h0 (by linarith)).height i t = t) ∧
      (γ'.rescale a (1 - a) h0.le (by linarith) (by linarith)).strand i t = x i ∧
        (γ'.rescale a (1 - a) h0.le (by linarith) (by linarith)).height i t = t := by
  obtain ⟨ε, hε, -, hcol⟩ := γ.exists_collar
  obtain ⟨ε', hε', -, hcol'⟩ := γ'.exists_collar
  have c1 : ContinuousAt (fun t : ℝ => (t - 0) / a) a := by fun_prop
  have c2 : ContinuousAt (fun t : ℝ => (t - a) / (1 - a)) a := by fun_prop
  have e1 : ∀ᶠ t in 𝓝 a, 1 - ε < (t - 0) / a :=
    c1.eventually (lt_mem_nhds (by dsimp only; rw [sub_zero, div_self h0.ne']; linarith))
  have e2 : ∀ᶠ t in 𝓝 a, (t - a) / (1 - a) < ε' :=
    c2.eventually (gt_mem_nhds (by dsimp only; rw [sub_self, zero_div]; exact hε'))
  filter_upwards [e1, e2] with t ht1 ht2 i
  exact ⟨rescale_eq_of_eq γ _ _ _ (hcol i _ (Or.inr ht1.le)),
    rescale_eq_of_eq γ' _ _ _ (hcol' i _ (Or.inl ht2.le))⟩

/-- Near every parameter the stack of two string links coincides with a string link. -/
theorem exists_eventuallyEq_stack (γ γ' : VerticalStringLink I x) {a : ℝ} (h0 : 0 < a)
    (h1 : a < 1) (t : ℝ) : ∃ δ : VerticalStringLink I x, ∀ i,
      (fun t => if t ≤ a then (γ.rescale 0 a le_rfl h0 (by linarith)).strand i t
        else (γ'.rescale a (1 - a) h0.le (by linarith) (by linarith)).strand i t) =ᶠ[𝓝 t]
        δ.strand i ∧
      (fun t => if t ≤ a then (γ.rescale 0 a le_rfl h0 (by linarith)).height i t
        else (γ'.rescale a (1 - a) h0.le (by linarith) (by linarith)).height i t) =ᶠ[𝓝 t]
        δ.height i := by
  rcases lt_or_ge t a with ht | ht
  · refine ⟨γ.rescale 0 a le_rfl h0 (by linarith), fun i => ⟨?_, ?_⟩⟩ <;>
    · filter_upwards [gt_mem_nhds ht] with u hu
      exact if_pos hu.le
  · refine ⟨γ'.rescale a (1 - a) h0.le (by linarith) (by linarith), fun i => ⟨?_, ?_⟩⟩
    · rcases ht.eq_or_lt with rfl | ht
      · filter_upwards [eventually_rescale_eq γ γ' h0 h1] with u hu
        split_ifs
        · rw [(hu i).1.1, (hu i).2.1]
        · rfl
      · filter_upwards [lt_mem_nhds ht] with u hu
        exact if_neg (not_le.2 hu)
    · rcases ht.eq_or_lt with rfl | ht
      · filter_upwards [eventually_rescale_eq γ γ' h0 h1] with u hu
        split_ifs
        · rw [(hu i).1.2, (hu i).2.2]
        · rfl
      · filter_upwards [lt_mem_nhds ht] with u hu
        exact if_neg (not_le.2 hu)

/-- The stack of two string links in vertical position is a string link in vertical position:
the first is squeezed below the height `a` and the second above it. -/
theorem isVerticalStringLink_stack (γ γ' : VerticalStringLink I x) {a : ℝ} (h0 : 0 < a)
    (h1 : a < 1) :
    IsVerticalStringLink I x
      (fun i t => if t ≤ a then (γ.rescale 0 a le_rfl h0 (by linarith)).strand i t
        else (γ'.rescale a (1 - a) h0.le (by linarith) (by linarith)).strand i t)
      fun i t => if t ≤ a then (γ.rescale 0 a le_rfl h0 (by linarith)).height i t
        else (γ'.rescale a (1 - a) h0.le (by linarith) (by linarith)).height i t := by
  set δ₁ := γ.rescale 0 a le_rfl h0 (by linarith) with hδ₁
  set δ₂ := γ'.rescale a (1 - a) h0.le (by linarith) (by linarith) with hδ₂
  refine ⟨fun i t => ?_, fun i => contDiff_iff_contDiffAt.2 fun t => ?_, ?_, fun i t => ?_,
    fun i t k0 k1 => ?_, fun i t => ?_, fun i j t t' hs hh => ?_⟩
  · obtain ⟨δ, hδ⟩ := exists_eventuallyEq_stack γ γ' h0 h1 t
    exact (δ.contMDiff_strand i t).congr_of_eventuallyEq (hδ i).1
  · obtain ⟨δ, hδ⟩ := exists_eventuallyEq_stack γ γ' h0 h1 t
    exact (δ.contDiff_height i).contDiffAt.congr_of_eventuallyEq (hδ i).2
  · obtain ⟨ε₁, hε₁, -, hcol₁⟩ := δ₁.exists_collar
    obtain ⟨ε₂, hε₂, -, hcol₂⟩ := δ₂.exists_collar
    refine ⟨min (min ε₁ ε₂) (min a (1 - a) / 2), lt_min (lt_min hε₁ hε₂)
      (half_pos (lt_min h0 (by linarith))), fun i t ht => ?_⟩
    have m1 : min (min ε₁ ε₂) (min a (1 - a) / 2) ≤ ε₁ :=
      (min_le_left _ _).trans (min_le_left _ _)
    have m2 : min (min ε₁ ε₂) (min a (1 - a) / 2) ≤ ε₂ :=
      (min_le_left _ _).trans (min_le_right _ _)
    have m3 : min (min ε₁ ε₂) (min a (1 - a) / 2) ≤ a / 2 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
    have m4 : min (min ε₁ ε₂) (min a (1 - a) / 2) ≤ (1 - a) / 2 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
    rcases ht with ht | ht
    · have hta : t ≤ a := by linarith
      simp only [if_pos hta]
      exact hcol₁ i t (Or.inl (ht.trans m1))
    · have hta : ¬ t ≤ a := by
        rw [not_le]
        linarith
      simp only [if_neg hta]
      exact hcol₂ i t (Or.inr (by linarith))
  · dsimp only
    split_ifs
    · exact δ₁.strand_mem_interior i t
    · exact δ₂.strand_mem_interior i t
  · dsimp only
    split_ifs
    · exact δ₁.height_mem_Ioo i k0 k1
    · exact δ₂.height_mem_Ioo i k0 k1
  · obtain ⟨δ, hδ⟩ := exists_eventuallyEq_stack γ γ' h0 h1 t
    rw [(hδ i).1.mfderiv_eq, (hδ i).2.deriv_eq]
    exact δ.velocity_ne_zero i t
  · dsimp only at hs hh
    have low : ∀ (k : Fin n) (u : ℝ), u ≤ a → δ₁.height k u ≤ a := by
      intro k u hu
      rw [hδ₁, rescale_height, zero_add]
      have := γ.height_le_one k (t := (u - 0) / a) (by rw [sub_zero, div_le_one h0]; exact hu)
      nlinarith
    have high : ∀ (k : Fin n) (u : ℝ), a < u → a < δ₂.height k u := by
      intro k u hu
      rw [hδ₂, rescale_height]
      have := γ'.height_pos k (t := (u - a) / (1 - a)) (div_pos (by linarith) (by linarith))
      nlinarith
    by_cases ht : t ≤ a <;> by_cases ht' : t' ≤ a
    · rw [if_pos ht, if_pos ht'] at hs hh
      exact δ₁.eq_of_eq hs hh
    · rw [if_pos ht, if_neg ht'] at hh
      have := low i t ht
      have := high j t' (not_le.1 ht')
      linarith
    · rw [if_neg ht, if_pos ht'] at hh
      have := low j t' ht'
      have := high i t (not_le.1 ht)
      linarith
    · rw [if_neg ht, if_neg ht'] at hs hh
      exact δ₂.eq_of_eq hs hh

/-- The stack of the string links `γ` and `γ'` at the height `a`, where `0 < a < 1`: `γ` is
squeezed between the heights `0` and `a` and `γ'` between the heights `a` and `1`, so that each
strand runs first along the strand of `γ` and then along that of `γ'`.  The composition `γ γ'`
is the stack at the height `1 / 2`. -/
def stack (a : ℝ) (h0 : 0 < a) (h1 : a < 1) (γ γ' : VerticalStringLink I x) :
    VerticalStringLink I x :=
  ⟨(fun i t => if t ≤ a then (γ.rescale 0 a le_rfl h0 (by linarith)).strand i t
      else (γ'.rescale a (1 - a) h0.le (by linarith) (by linarith)).strand i t,
    fun i t => if t ≤ a then (γ.rescale 0 a le_rfl h0 (by linarith)).height i t
      else (γ'.rescale a (1 - a) h0.le (by linarith) (by linarith)).height i t),
    isVerticalStringLink_stack γ γ' h0 h1⟩

theorem stack_strand (a : ℝ) (h0 : 0 < a) (h1 : a < 1) (γ γ' : VerticalStringLink I x)
    (i : Fin n) (t : ℝ) :
    (stack a h0 h1 γ γ').strand i t =
      if t ≤ a then (γ.rescale 0 a le_rfl h0 (by linarith)).strand i t
      else (γ'.rescale a (1 - a) h0.le (by linarith) (by linarith)).strand i t := rfl

theorem stack_height (a : ℝ) (h0 : 0 < a) (h1 : a < 1) (γ γ' : VerticalStringLink I x)
    (i : Fin n) (t : ℝ) :
    (stack a h0 h1 γ γ').height i t =
      if t ≤ a then (γ.rescale 0 a le_rfl h0 (by linarith)).height i t
      else (γ'.rescale a (1 - a) h0.le (by linarith) (by linarith)).height i t := rfl

/-- A smooth family of string links in vertical position with a common collar: for some
`ε > 0` every string link `Γ s` of the family is vertical at the parameters `t ≤ ε` and
`t ≥ 1 - ε`, and the strands `(s, t) ↦ (σ_s i t, h_s i t)` are smooth in the two variables
jointly. -/
def IsIsotopy (Γ : ℝ → VerticalStringLink I x) : Prop :=
  (∃ ε : ℝ, 0 < ε ∧
    ∀ s i t, t ≤ ε ∨ 1 - ε ≤ t → (Γ s).strand i t = x i ∧ (Γ s).height i t = t) ∧
  (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun p : ℝ × ℝ => (Γ p.1).strand i p.2) ∧
  ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (Γ p.1).height i p.2

/-- Two string links in vertical position are isotopic if a smooth family of such string links
with a common collar joins the first, at the time `0`, to the second, at the time `1`.  The end
points of the strands stay fixed, as do the vertical parts of the strands in the collar. -/
def Isotopic (γ γ' : VerticalStringLink I x) : Prop :=
  ∃ Γ : ℝ → VerticalStringLink I x, IsIsotopy Γ ∧ Γ 0 = γ ∧ Γ 1 = γ'

theorem isIsotopy_const (γ : VerticalStringLink I x) : IsIsotopy fun _ : ℝ => γ := by
  obtain ⟨ε, hε, -, hcol⟩ := γ.exists_collar
  exact ⟨⟨ε, hε, fun _ => hcol⟩, fun i => (γ.contMDiff_strand i).comp contDiff_snd.contMDiff,
    fun i => (γ.contDiff_height i).comp contDiff_snd⟩

/-- Squeezing the string links of a smooth family between heights that depend smoothly on the
time gives a smooth family. -/
theorem IsIsotopy.rescale {Γ : ℝ → VerticalStringLink I x} (hΓ : IsIsotopy Γ) {a l : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hl : ContDiff ℝ ∞ l) (a0 : ∀ s, 0 ≤ a s) (l0 : ∀ s, 0 < l s)
    (al : ∀ s, a s + l s ≤ 1) {m : ℝ} (hm : 0 < m) (lm : ∀ s, m ≤ l s) :
    IsIsotopy fun s => (Γ s).rescale (a s) (l s) (a0 s) (l0 s) (al s) := by
  obtain ⟨⟨ε, hε, hcol⟩, hs, hh⟩ := hΓ
  have inner : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, (p.2 - a p.1) / l p.1) :=
    contDiff_fst.prodMk ((contDiff_snd.sub (ha.comp contDiff_fst)).div (hl.comp contDiff_fst)
      fun p => (l0 p.1).ne')
  refine ⟨⟨m * ε, mul_pos hm hε, fun s i t ht => ?_⟩, fun i => (hs i).comp inner.contMDiff,
    fun i => (ha.comp contDiff_fst).add ((hl.comp contDiff_fst).mul ((hh i).comp inner))⟩
  refine rescale_eq_of_eq (Γ s) (a0 s) (l0 s) (al s) (hcol s i _ ?_)
  have h1 := a0 s
  have h2 := l0 s
  have h3 := al s
  have h4 := lm s
  rcases ht with ht | ht
  · left
    rw [div_le_iff₀ h2]
    nlinarith
  · right
    rw [le_div_iff₀ h2]
    nlinarith

/-- Stacking the string links of two smooth families at a height that depends smoothly on the
time gives a smooth family. -/
theorem IsIsotopy.stack {Γ Γ' : ℝ → VerticalStringLink I x} (hΓ : IsIsotopy Γ)
    (hΓ' : IsIsotopy Γ') {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) {m M : ℝ} (hm : 0 < m) (hM : M < 1)
    (mc : ∀ s, m ≤ c s) (cM : ∀ s, c s ≤ M) :
    IsIsotopy fun s => VerticalStringLink.stack (c s) (hm.trans_le (mc s))
      ((cM s).trans_lt hM) (Γ s) (Γ' s) := by
  have c0 : ∀ s, 0 < c s := fun s => hm.trans_le (mc s)
  have c1 : ∀ s, c s < 1 := fun s => (cM s).trans_lt hM
  have r₁ := hΓ.rescale (a := fun _ => 0) (l := c) contDiff_const hc (fun _ => le_rfl) c0
    (fun s => by linarith [c1 s]) hm mc
  have r₂ := hΓ'.rescale (a := c) (l := fun s => 1 - c s) hc (contDiff_const.sub hc)
    (fun s => (c0 s).le) (fun s => by linarith [c1 s]) (fun s => by linarith)
    (m := 1 - M) (by linarith) (fun s => by linarith [cM s])
  obtain ⟨ε₁, hε₁, hcol₁⟩ := hΓ.1
  obtain ⟨ε₂, hε₂, hcol₂⟩ := hΓ'.1
  have hk : Continuous fun p : ℝ × ℝ => p.2 - c p.1 :=
    continuous_snd.sub (hc.continuous.comp continuous_fst)
  have key : ∀ p : ℝ × ℝ, p.2 - c p.1 = 0 → ∀ᶠ q : ℝ × ℝ in 𝓝 p, ∀ i,
      (((Γ q.1).rescale 0 (c q.1) le_rfl (c0 q.1) (by linarith [c1 q.1])).strand i q.2 = x i ∧
        ((Γ q.1).rescale 0 (c q.1) le_rfl (c0 q.1) (by linarith [c1 q.1])).height i q.2 =
          q.2) ∧
      ((Γ' q.1).rescale (c q.1) (1 - c q.1) (c0 q.1).le (by linarith [c1 q.1])
          (by linarith)).strand i q.2 = x i ∧
        ((Γ' q.1).rescale (c q.1) (1 - c q.1) (c0 q.1).le (by linarith [c1 q.1])
          (by linarith)).height i q.2 = q.2 := by
    intro p hp
    have cc : Continuous fun q : ℝ × ℝ => c q.1 := hc.continuous.comp continuous_fst
    have d1 : ContinuousAt (fun q : ℝ × ℝ => (q.2 - 0) / c q.1) p :=
      (continuous_snd.sub continuous_const).continuousAt.div cc.continuousAt (c0 p.1).ne'
    have d2 : ContinuousAt (fun q : ℝ × ℝ => (q.2 - c q.1) / (1 - c q.1)) p :=
      hk.continuousAt.div (continuous_const.sub cc).continuousAt (by linarith [c1 p.1])
    have hp' : p.2 = c p.1 := by linarith
    have e1 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 1 - ε₁ < (q.2 - 0) / c q.1 :=
      d1.eventually (lt_mem_nhds (by
        dsimp only
        rw [hp', sub_zero, div_self (c0 p.1).ne']
        linarith))
    have e2 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, (q.2 - c q.1) / (1 - c q.1) < ε₂ :=
      d2.eventually (gt_mem_nhds (by
        dsimp only
        rw [hp, zero_div]
        exact hε₂))
    filter_upwards [e1, e2] with q hq1 hq2 i
    exact ⟨rescale_eq_of_eq (Γ q.1) _ _ _ (hcol₁ q.1 i _ (Or.inr hq1.le)),
      rescale_eq_of_eq (Γ' q.1) _ _ _ (hcol₂ q.1 i _ (Or.inl hq2.le))⟩
  refine ⟨⟨min (min m (m * ε₁)) (min ((1 - M) / 2) ((1 - M) * ε₂)), ?_, fun s i t ht => ?_⟩,
    fun i => ?_, fun i => ?_⟩
  · exact lt_min (lt_min hm (mul_pos hm hε₁))
      (lt_min (half_pos (by linarith)) (mul_pos (by linarith) hε₂))
  · have m1 : min (min m (m * ε₁)) (min ((1 - M) / 2) ((1 - M) * ε₂)) ≤ m :=
      (min_le_left _ _).trans (min_le_left _ _)
    have m2 : min (min m (m * ε₁)) (min ((1 - M) / 2) ((1 - M) * ε₂)) ≤ m * ε₁ :=
      (min_le_left _ _).trans (min_le_right _ _)
    have m3 : min (min m (m * ε₁)) (min ((1 - M) / 2) ((1 - M) * ε₂)) ≤ (1 - M) / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have m4 : min (min m (m * ε₁)) (min ((1 - M) / 2) ((1 - M) * ε₂)) ≤ (1 - M) * ε₂ :=
      (min_le_right _ _).trans (min_le_right _ _)
    have k1 := mc s
    have k2 := cM s
    rw [stack_strand, stack_height]
    rcases ht with ht | ht
    · have hta : t ≤ c s := by linarith
      simp only [if_pos hta]
      refine rescale_eq_of_eq (Γ s) _ _ _ (hcol₁ s i _ (Or.inl ?_))
      rw [div_le_iff₀ (c0 s)]
      nlinarith
    · have hta : ¬ t ≤ c s := by
        rw [not_le]
        linarith
      simp only [if_neg hta]
      refine rescale_eq_of_eq (Γ' s) _ _ _ (hcol₂ s i _ (Or.inr ?_))
      rw [le_div_iff₀ (by linarith)]
      nlinarith
  · have := contMDiff_ite hk (r₁.2.1 i) (r₂.2.1 i) fun p hp => by
      filter_upwards [key p hp] with q hq
      rw [(hq i).1.1, (hq i).2.1]
    simp only [sub_nonpos] at this
    exact this
  · have := contMDiff_ite (I := 𝓘(ℝ, ℝ)) hk (r₁.2.2 i).contMDiff (r₂.2.2 i).contMDiff
      fun p hp => by
        filter_upwards [key p hp] with q hq
        rw [(hq i).1.2, (hq i).2.2]
    simp only [sub_nonpos] at this
    exact this.contDiff

theorem rescale_congr (γ : VerticalStringLink I x) {a a' l l' : ℝ} (ha : 0 ≤ a) (hl : 0 < l)
    (hal : a + l ≤ 1) (ha' : 0 ≤ a') (hl' : 0 < l') (hal' : a' + l' ≤ 1) (h1 : a = a')
    (h2 : l = l') : γ.rescale a l ha hl hal = γ.rescale a' l' ha' hl' hal' := by
  subst h1 h2
  rfl

theorem stack_congr {a a' : ℝ} (h0 : 0 < a) (h1 : a < 1) (h0' : 0 < a') (h1' : a' < 1)
    (h : a = a') (γ γ' : VerticalStringLink I x) :
    stack a h0 h1 γ γ' = stack a' h0' h1' γ γ' := by
  subst h
  rfl

theorem rescale_zero_one (γ : VerticalStringLink I x) :
    γ.rescale 0 1 le_rfl one_pos (by norm_num) = γ := by
  ext i t
  · rw [rescale_strand, sub_zero, div_one]
  · rw [rescale_height, sub_zero, div_one, zero_add, one_mul]

/-- A string link is isotopic to the same string link squeezed between two heights. -/
theorem isotopic_rescale (γ : VerticalStringLink I x) {a l : ℝ} (ha : 0 ≤ a) (hl : 0 < l)
    (hal : a + l ≤ 1) : Isotopic (γ.rescale a l ha hl hal) γ := by
  have ρ0 : ∀ s, 0 ≤ Real.smoothTransition s := Real.smoothTransition.nonneg
  have ρ1 : ∀ s, Real.smoothTransition s ≤ 1 := Real.smoothTransition.le_one
  have a0 : ∀ s, 0 ≤ a * (1 - Real.smoothTransition s) := fun s =>
    mul_nonneg ha (by linarith [ρ1 s])
  have l0 : ∀ s, 0 < l + (1 - l) * Real.smoothTransition s := fun s =>
    add_pos_of_pos_of_nonneg hl (mul_nonneg (by linarith) (ρ0 s))
  have al : ∀ s, a * (1 - Real.smoothTransition s) + (l + (1 - l) * Real.smoothTransition s) ≤
      1 := fun s => by
    nlinarith [mul_le_mul_of_nonneg_left (ρ1 s) (by linarith : 0 ≤ 1 - l - a)]
  refine ⟨fun s => γ.rescale _ _ (a0 s) (l0 s) (al s),
    (isIsotopy_const γ).rescale (contDiff_const.mul (contDiff_const.sub
      Real.smoothTransition.contDiff)) (contDiff_const.add (contDiff_const.mul
      Real.smoothTransition.contDiff)) a0 l0 al hl
      (fun s => le_add_of_nonneg_right (mul_nonneg (by linarith) (ρ0 s))), ?_, ?_⟩
  · refine rescale_congr γ (a0 0) (l0 0) (al 0) ha hl hal ?_ ?_
    · rw [Real.smoothTransition.zero, sub_zero, mul_one]
    · rw [Real.smoothTransition.zero, mul_zero, add_zero]
  · refine (rescale_congr γ (a0 1) (l0 1) (al 1) le_rfl one_pos (by norm_num) ?_ ?_).trans
      (rescale_zero_one γ)
    · rw [Real.smoothTransition.one, sub_self, mul_zero]
    · rw [Real.smoothTransition.one, mul_one, add_sub_cancel]

/-- The stacks of two string links at two heights are isotopic. -/
theorem isotopic_stack_stack {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (γ γ' : VerticalStringLink I x) : Isotopic (stack a ha0 ha1 γ γ') (stack b hb0 hb1 γ γ') := by
  have ρ0 : ∀ s, 0 ≤ Real.smoothTransition s := Real.smoothTransition.nonneg
  have ρ1 : ∀ s, Real.smoothTransition s ≤ 1 := Real.smoothTransition.le_one
  have mc : ∀ s, min a b ≤ a + (b - a) * Real.smoothTransition s := fun s => by
    rcases le_total a b with h | h
    · rw [min_eq_left h]
      nlinarith [ρ0 s]
    · rw [min_eq_right h]
      nlinarith [ρ1 s, ρ0 s]
  have cM : ∀ s, a + (b - a) * Real.smoothTransition s ≤ max a b := fun s => by
    rcases le_total a b with h | h
    · rw [max_eq_right h]
      nlinarith [ρ1 s, ρ0 s]
    · rw [max_eq_left h]
      nlinarith [ρ0 s]
  refine ⟨_, (isIsotopy_const γ).stack (isIsotopy_const γ')
    (contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff))
    (lt_min ha0 hb0) (max_lt ha1 hb1) mc cM, ?_, ?_⟩
  · refine stack_congr _ _ ha0 ha1 ?_ γ γ'
    rw [Real.smoothTransition.zero, mul_zero, add_zero]
  · refine stack_congr _ _ hb0 hb1 ?_ γ γ'
    rw [Real.smoothTransition.one, mul_one, add_sub_cancel]

/-- A smooth family of string links stays smooth under a smooth change of the time. -/
theorem IsIsotopy.comp {Γ : ℝ → VerticalStringLink I x} (hΓ : IsIsotopy Γ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) : IsIsotopy fun s => Γ (f s) := by
  obtain ⟨⟨ε, hε, hcol⟩, hs, hh⟩ := hΓ
  have inner : ContDiff ℝ ∞ fun p : ℝ × ℝ => (f p.1, p.2) :=
    (hf.comp contDiff_fst).prodMk contDiff_snd
  exact ⟨⟨ε, hε, fun s => hcol (f s)⟩, fun i => (hs i).comp inner.contMDiff,
    fun i => (hh i).comp inner⟩

/-- Two smooth families of string links that agree for the times near `c` glue to a smooth
family: the first up to the time `c`, the second from then on. -/
theorem IsIsotopy.ite {A B : ℝ → VerticalStringLink I x} (hA : IsIsotopy A) (hB : IsIsotopy B)
    {c : ℝ} (h : ∀ᶠ s in 𝓝 c, A s = B s) : IsIsotopy fun s => if s ≤ c then A s else B s := by
  obtain ⟨⟨ε, hε, hcol⟩, hs, hh⟩ := hA
  obtain ⟨⟨ε', hε', hcol'⟩, hs', hh'⟩ := hB
  have hk : Continuous fun p : ℝ × ℝ => p.1 - c := continuous_fst.sub continuous_const
  have key : ∀ p : ℝ × ℝ, p.1 - c = 0 → ∀ᶠ q : ℝ × ℝ in 𝓝 p, A q.1 = B q.1 := fun p hp => by
    have hp' : p.1 = c := sub_eq_zero.1 hp
    exact continuous_fst.continuousAt.eventually (hp' ▸ h)
  refine ⟨⟨min ε ε', lt_min hε hε', fun s i t ht => ?_⟩, fun i => ?_, fun i => ?_⟩
  · have h1 := min_le_left ε ε'
    have h2 := min_le_right ε ε'
    show (if s ≤ c then A s else B s).strand i t = x i ∧
      (if s ≤ c then A s else B s).height i t = t
    split_ifs
    · exact hcol s i t (ht.imp (fun h => by linarith) fun h => by linarith)
    · exact hcol' s i t (ht.imp (fun h => by linarith) fun h => by linarith)
  · have := contMDiff_ite hk (hs i) (hs' i) fun p hp => by
      filter_upwards [key p hp] with q hq
      rw [hq]
    simp only [sub_nonpos] at this
    have e : (fun p : ℝ × ℝ => (if p.1 ≤ c then A p.1 else B p.1).strand i p.2) =
        fun p : ℝ × ℝ => if p.1 ≤ c then (A p.1).strand i p.2 else (B p.1).strand i p.2 :=
      funext fun p => by split_ifs <;> rfl
    show ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞
      fun p : ℝ × ℝ => (if p.1 ≤ c then A p.1 else B p.1).strand i p.2
    rw [e]
    exact this
  · have := contMDiff_ite (I := 𝓘(ℝ, ℝ)) hk (hh i).contMDiff (hh' i).contMDiff fun p hp => by
      filter_upwards [key p hp] with q hq
      rw [hq]
    simp only [sub_nonpos] at this
    have e : (fun p : ℝ × ℝ => (if p.1 ≤ c then A p.1 else B p.1).height i p.2) =
        fun p : ℝ × ℝ => if p.1 ≤ c then (A p.1).height i p.2 else (B p.1).height i p.2 :=
      funext fun p => by split_ifs <;> rfl
    show ContDiff ℝ ∞ fun p : ℝ × ℝ => (if p.1 ≤ c then A p.1 else B p.1).height i p.2
    rw [e]
    exact this.contDiff

theorem Isotopic.refl (γ : VerticalStringLink I x) : Isotopic γ γ :=
  ⟨fun _ => γ, isIsotopy_const γ, rfl, rfl⟩

theorem Isotopic.symm {γ γ' : VerticalStringLink I x} (h : Isotopic γ γ') : Isotopic γ' γ := by
  obtain ⟨Γ, hΓ, rfl, rfl⟩ := h
  exact ⟨fun s => Γ (1 - s), hΓ.comp (contDiff_const.sub contDiff_id),
    congrArg Γ (sub_zero 1), congrArg Γ (sub_self 1)⟩

/-- Isotopies compose: the first is run in the first third of the time and the second in the
last third. -/
theorem Isotopic.trans {γ γ' γ'' : VerticalStringLink I x} (h : Isotopic γ γ')
    (h' : Isotopic γ' γ'') : Isotopic γ γ'' := by
  obtain ⟨Γ, hΓ, rfl, rfl⟩ := h
  obtain ⟨Γ', hΓ', h0, rfl⟩ := h'
  have hA := hΓ.comp (f := fun s => Real.smoothTransition (3 * s))
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
  have hB := hΓ'.comp (f := fun s => Real.smoothTransition (3 * s - 2))
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  refine ⟨_, hA.ite hB (c := 1 / 2) ?_, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 3 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 2 / 3)] with s hs
    rw [Real.smoothTransition.one_of_one_le (by linarith [hs.1]),
      Real.smoothTransition.zero_of_nonpos (by linarith [hs.2]), h0]
  · show (if (0 : ℝ) ≤ 1 / 2 then Γ (Real.smoothTransition (3 * 0)) else _) = Γ 0
    rw [if_pos (by norm_num), mul_zero, Real.smoothTransition.zero]
  · show (if (1 : ℝ) ≤ 1 / 2 then _ else Γ' (Real.smoothTransition (3 * 1 - 2))) = Γ' 1
    rw [if_neg (by norm_num), show (3 : ℝ) * 1 - 2 = 1 by norm_num, Real.smoothTransition.one]

/-- Isotopy of string links in vertical position is an equivalence relation. -/
theorem isotopic_equivalence : Equivalence (Isotopic (I := I) (x := x)) :=
  ⟨Isotopic.refl, Isotopic.symm, Isotopic.trans⟩

/-- Stacking on a fixed string link above respects isotopy. -/
theorem Isotopic.stack_left {γ₁ γ₂ : VerticalStringLink I x} (h : Isotopic γ₁ γ₂) {a : ℝ}
    (h0 : 0 < a) (h1 : a < 1) (γ' : VerticalStringLink I x) :
    Isotopic (stack a h0 h1 γ₁ γ') (stack a h0 h1 γ₂ γ') := by
  obtain ⟨Γ, hΓ, rfl, rfl⟩ := h
  exact ⟨fun s => stack a h0 h1 (Γ s) γ', hΓ.stack (isIsotopy_const γ') (c := fun _ => a)
    contDiff_const h0 h1 (fun _ => le_rfl) (fun _ => le_rfl), rfl, rfl⟩

/-- Stacking on a fixed string link below respects isotopy. -/
theorem Isotopic.stack_right {γ₁ γ₂ : VerticalStringLink I x} (h : Isotopic γ₁ γ₂) {a : ℝ}
    (h0 : 0 < a) (h1 : a < 1) (γ : VerticalStringLink I x) :
    Isotopic (stack a h0 h1 γ γ₁) (stack a h0 h1 γ γ₂) := by
  obtain ⟨Γ, hΓ, rfl, rfl⟩ := h
  exact ⟨fun s => stack a h0 h1 γ (Γ s), (isIsotopy_const γ).stack hΓ (c := fun _ => a)
    contDiff_const h0 h1 (fun _ => le_rfl) (fun _ => le_rfl), rfl, rfl⟩

/-- Stacking the trivial string link on top of `γ` squeezes `γ` into the lower part. -/
theorem stack_trivial_right {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (γ : VerticalStringLink I x) :
    stack a h0 h1 γ (trivial x) = γ.rescale 0 a le_rfl h0 (by linarith) := by
  ext i t
  · rw [stack_strand]
    split_ifs with h
    · rfl
    · rw [rescale_strand, rescale_strand,
        γ.strand_of_one_le i (by rw [sub_zero, le_div_iff₀ h0]; linarith)]
      rfl
  · rw [stack_height]
    split_ifs with h
    · rfl
    · rw [rescale_height, rescale_height,
        γ.height_of_one_le i (by rw [sub_zero, le_div_iff₀ h0]; linarith)]
      show a + (1 - a) * ((t - a) / (1 - a)) = 0 + a * ((t - 0) / a)
      have : (1 : ℝ) - a ≠ 0 := by linarith
      field_simp
      ring

/-- Stacking `γ` on top of the trivial string link squeezes `γ` into the upper part. -/
theorem stack_trivial_left {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (γ : VerticalStringLink I x) :
    stack a h0 h1 (trivial x) γ = γ.rescale a (1 - a) h0.le (by linarith) (by linarith) := by
  have hu : ∀ t, t ≤ a → (t - a) / (1 - a) ≤ 0 := fun t ht =>
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  ext i t
  · rw [stack_strand]
    split_ifs with h
    · rw [rescale_strand (γ := γ), γ.strand_of_nonpos i (hu t h)]
      rfl
    · rfl
  · rw [stack_height]
    split_ifs with h
    · rw [rescale_height (γ := γ), γ.height_of_nonpos i (hu t h), rescale_height]
      show 0 + a * ((t - 0) / a) = a + (1 - a) * ((t - a) / (1 - a))
      have : (1 : ℝ) - a ≠ 0 := by linarith
      field_simp
      ring
    · rfl

/-- Stacking is associative up to the heights of the stacks: the stack of `γ`, `γ'` and `γ''`
at the heights `1 / 4` and `1 / 2`. -/
theorem stack_stack (γ γ' γ'' : VerticalStringLink I x) :
    stack (1 / 2) one_half_pos one_half_lt_one (stack (1 / 2) one_half_pos one_half_lt_one γ γ')
        γ'' =
      stack (1 / 4) (by norm_num) (by norm_num) γ
        (stack (1 / 3) (by norm_num) (by norm_num) γ' γ'') := by
  ext i t <;> have hv : (t - 1 / 4) / (1 - 1 / 4) = (4 * t - 1) / 3 := by ring
  · simp only [stack_strand, rescale_strand]
    by_cases h4 : t ≤ 1 / 4
    · rw [if_pos (by linarith : t ≤ 1 / 2), if_pos (by linarith : (t - 0) / (1 / 2) ≤ 1 / 2),
        if_pos h4]
      congr 1
      ring
    · rw [if_neg h4]
      by_cases h2 : t ≤ 1 / 2
      · rw [if_pos h2, if_neg (by linarith : ¬ (t - 0) / (1 / 2) ≤ 1 / 2),
          if_pos (by rw [hv]; linarith : (t - 1 / 4) / (1 - 1 / 4) ≤ 1 / 3)]
        congr 1
        ring
      · rw [if_neg h2, if_neg (by rw [hv]; linarith : ¬ (t - 1 / 4) / (1 - 1 / 4) ≤ 1 / 3)]
        congr 1
        ring
  · simp only [stack_height, rescale_height]
    by_cases h4 : t ≤ 1 / 4
    · rw [if_pos (by linarith : t ≤ 1 / 2), if_pos (by linarith : (t - 0) / (1 / 2) ≤ 1 / 2),
        if_pos h4, show ((t - 0) / (1 / 2) - 0) / (1 / 2) = (t - 0) / (1 / 4) by ring]
      ring
    · rw [if_neg h4]
      by_cases h2 : t ≤ 1 / 2
      · rw [if_pos h2, if_neg (by linarith : ¬ (t - 0) / (1 / 2) ≤ 1 / 2),
          if_pos (by rw [hv]; linarith : (t - 1 / 4) / (1 - 1 / 4) ≤ 1 / 3),
          show ((t - 0) / (1 / 2) - 1 / 2) / (1 - 1 / 2) =
            ((t - 1 / 4) / (1 - 1 / 4) - 0) / (1 / 3) by ring]
        ring
      · rw [if_neg h2, if_neg (by rw [hv]; linarith : ¬ (t - 1 / 4) / (1 - 1 / 4) ≤ 1 / 3),
          show ((t - 1 / 4) / (1 - 1 / 4) - 1 / 3) / (1 - 1 / 3) = (t - 1 / 2) / (1 - 1 / 2) by
            ring]
        ring

/-- A string link in vertical position is a **pure braid** if every level surface `S × {s}`
meets it transversally: along each strand the height rises with positive speed, so that each
strand meets each level in just one point. -/
def IsPureBraid (γ : VerticalStringLink I x) : Prop :=
  ∀ i t, 0 < deriv (γ.height i) t

theorem isPureBraid_trivial (x : Fin n ↪ I.interior S) : (trivial x).IsPureBraid := fun i t => by
  show 0 < deriv (fun t : ℝ => t) t
  rw [deriv_id'']
  exact one_pos

theorem IsPureBraid.rescale {γ : VerticalStringLink I x} (hγ : γ.IsPureBraid) {a l : ℝ}
    (ha : 0 ≤ a) (hl : 0 < l) (hal : a + l ≤ 1) : (γ.rescale a l ha hl hal).IsPureBraid :=
  fun i t => by
    show 0 < deriv (fun t => a + l * γ.height i ((t - a) / l)) t
    rw [deriv_affine (γ.contDiff_height i) a hl.ne' t]
    exact hγ i _

/-- The stack of two pure braids is a pure braid. -/
theorem IsPureBraid.stack {γ γ' : VerticalStringLink I x} (hγ : γ.IsPureBraid)
    (hγ' : γ'.IsPureBraid) {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    (VerticalStringLink.stack a h0 h1 γ γ').IsPureBraid := fun i t => by
  rcases lt_trichotomy t a with ht | rfl | ht
  · have h : (VerticalStringLink.stack a h0 h1 γ γ').height i =ᶠ[𝓝 t]
        (γ.rescale 0 a le_rfl h0 (by linarith)).height i := by
      filter_upwards [gt_mem_nhds ht] with u hu
      exact if_pos hu.le
    rw [h.deriv_eq]
    exact hγ.rescale _ _ _ i t
  · have h : (VerticalStringLink.stack t h0 h1 γ γ').height i =ᶠ[𝓝 t] fun u => u := by
      filter_upwards [eventually_rescale_eq γ γ' h0 h1] with u hu
      rw [stack_height]
      split_ifs
      · exact (hu i).1.2
      · exact (hu i).2.2
    rw [h.deriv_eq, deriv_id'']
    exact one_pos
  · have h : (VerticalStringLink.stack a h0 h1 γ γ').height i =ᶠ[𝓝 t]
        (γ'.rescale a (1 - a) h0.le (by linarith) (by linarith)).height i := by
      filter_upwards [lt_mem_nhds ht] with u hu
      exact if_neg (not_le.2 hu)
    rw [h.deriv_eq]
    exact hγ'.rescale _ _ _ i t

end VerticalStringLink

/-- The set of the isotopy classes of the `n`-string links over the points `x` of `S`. -/
def StringLinkClass (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] {n : ℕ} (x : Fin n ↪ I.interior S) : Type _ :=
  Quot (VerticalStringLink.Isotopic (I := I) (x := x))

namespace StringLinkClass

open VerticalStringLink

/-- The isotopy class of a string link. -/
def mk (γ : VerticalStringLink I x) : StringLinkClass I x := Quot.mk _ γ

theorem mk_eq_mk {γ γ' : VerticalStringLink I x} (h : γ.Isotopic γ') : mk γ = mk γ' :=
  Quot.sound h

/-- Two string links have the same class if and only if they are isotopic. -/
theorem mk_eq_mk_iff {γ γ' : VerticalStringLink I x} : mk γ = mk γ' ↔ γ.Isotopic γ' :=
  Quot.eq.trans isotopic_equivalence.eqvGen_iff

theorem exists_mk_eq (a : StringLinkClass I x) : ∃ γ, mk γ = a := Quot.exists_rep a

/-- The **monoid of string links** `L(S, n)`: the set of the isotopy classes of the `n`-string
links over the points `x 0, …, x (n - 1)` of the interior of `S`, with the product induced by
stacking and with the class of the trivial string link as the unit.

* The product of the classes of `γ` and of `γ'` is the class of the stack of `γ` and `γ'` at the
  height `1 / 2`, in which each strand runs first along the strand of `γ`, squeezed into
  `S × [0, 1/2]`, and then along that of `γ'`, squeezed into `S × [1/2, 1]`.
* The unit is the class of the trivial string link, with the vertical strands `{x i} × [0, 1]`.

For a surface `S` this is the monoid of all string links up to ambient isotopy relative to the end
points: `ComparisonTheorems.StringLinkMonoid.exists_mulEquiv_quot_equivalent`.

See more: habiro-claspers p.38
See more: habiro-claspers p.38
Convention: as for tangles, the ambient isotopy fixing the end points is presented by a smooth family of string links with fixed end points; string links are vertical near the two faces, with a collar common to a family, so that stacks are smooth; S is any manifold, the points lie in its interior. -/
@[instance_reducible]
def monoid : Monoid (StringLinkClass I x) where
  mul := Quot.map₂ (stack (1 / 2) one_half_pos one_half_lt_one)
    (fun γ _ _ h => h.stack_right one_half_pos one_half_lt_one γ)
    (fun _ _ γ' h => h.stack_left one_half_pos one_half_lt_one γ')
  one := mk (trivial x)
  mul_assoc a b c := by
    induction a using Quot.ind with | _ γ => ?_
    induction b using Quot.ind with | _ γ' => ?_
    induction c using Quot.ind with | _ γ'' => ?_
    refine (congrArg (Quot.mk _) (stack_stack γ γ' γ'')).trans ((Quot.sound
      (isotopic_stack_stack _ _ one_half_pos one_half_lt_one γ _)).trans (Quot.sound
      ((isotopic_stack_stack _ _ one_half_pos one_half_lt_one γ' γ'').stack_right
        one_half_pos one_half_lt_one γ)))
  one_mul a := by
    induction a using Quot.ind with | _ γ => ?_
    exact (congrArg (Quot.mk _) (stack_trivial_left one_half_pos one_half_lt_one γ)).trans
      (Quot.sound (isotopic_rescale γ _ _ _))
  mul_one a := by
    induction a using Quot.ind with | _ γ => ?_
    exact (congrArg (Quot.mk _) (stack_trivial_right one_half_pos one_half_lt_one γ)).trans
      (Quot.sound (isotopic_rescale γ _ _ _))

instance instMonoid : Monoid (StringLinkClass I x) := monoid

theorem mk_mul_mk (γ γ' : VerticalStringLink I x) :
    mk γ * mk γ' = mk (stack (1 / 2) one_half_pos one_half_lt_one γ γ') := rfl

theorem one_def : (1 : StringLinkClass I x) = mk (trivial x) := rfl

/-- The **pure braid group** `P(S, n)`, as a part of the monoid of string links `L(S, n)`: the
classes of string links that contain a pure braid, a string link which every level surface
`S × {s}` meets transversally.  The product of two such classes is such a class, and so is the
unit, so that they form a submonoid, with the product inherited from `L(S, n)`.

See more: habiro-claspers p.38
See more: habiro-claspers p.38
Convention: the pure braids are the submonoid of the monoid of string links formed by the classes that contain a pure braid; transversality to the levels is stated as positive derivative of the height along each strand; that these classes are the invertible ones is a theorem, no part of the definition. -/
def pureBraids : Submonoid (StringLinkClass I x) where
  carrier := {a | ∃ γ : VerticalStringLink I x, γ.IsPureBraid ∧ mk γ = a}
  mul_mem' := by
    rintro _ _ ⟨γ, hγ, rfl⟩ ⟨γ', hγ', rfl⟩
    exact ⟨_, hγ.stack hγ' one_half_pos one_half_lt_one, rfl⟩
  one_mem' := ⟨trivial x, isPureBraid_trivial x, rfl⟩

theorem mem_pureBraids {a : StringLinkClass I x} :
    a ∈ pureBraids ↔ ∃ γ : VerticalStringLink I x, γ.IsPureBraid ∧ mk γ = a := Iff.rfl

end StringLinkClass

end Clasper
