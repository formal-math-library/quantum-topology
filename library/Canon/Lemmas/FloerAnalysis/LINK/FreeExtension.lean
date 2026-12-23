/-
The extension to the plane of a function on the quadrant with edges on the two circles of a free
stabilisation.
-/
import Canon.Lemmas.FloerAnalysis.LINK.AxesReflection
import Canon.Lemmas.FloerAnalysis.LINK.FreePolynomial
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Reflecting in the two circles

For `τ ≠ 0` the circles `2 im e + τ (‖e‖² - 1) = 0` and `‖e‖² - 2 τ im e = 1` meet in `1` and
`-1` at right angles, and the reflection `σ e = (ē + i τ) / (1 + i τ ē)` in the first carries the
second to itself.  A function on the first quadrant, holomorphic off finitely many poles, with
the positive real half line on the first circle and the imaginary one on the second, extends to
the plane: to the fourth quadrant by `σ`, to the third by `e ↦ 1 / e`.  The poles of the extension
are the poles and the images of the preimages of `0`, `-i / τ` and `i τ`.

## Main definitions

* `FloerAnalysis.Link.freeReflect`: the reflection.
* `FloerAnalysis.Link.IsFreeFunction`: the functions considered.

## Main results

* `FloerAnalysis.Link.IsFreeFunction.exists_extension`: the extension.
-/

open Complex Filter Topology Set Bornology
open scoped ComplexConjugate

noncomputable section

namespace FloerAnalysis.Link

variable {τ : ℝ}

/-- The reflection in the circle `2 im e + τ (‖e‖² - 1) = 0`. -/
def freeReflect (τ : ℝ) (e : ℂ) : ℂ := (conj e + τ * I) / (1 + τ * I * conj e)

/-- A function on the closed quadrant, holomorphic inside off the finitely many poles `F`, with
the two edges on the two circles and limit one at infinity. -/
structure IsFreeFunction (τ : ℝ) (F : Finset ℂ) (e : ℂ → ℂ) : Prop where
  subset : ↑F ⊆ quadrant
  continuousOn : ContinuousOn e (closedQuadrant \ ↑F)
  differentiableOn : DifferentiableOn ℂ e (quadrant \ ↑F)
  pole : ∀ a ∈ F, Tendsto e (𝓝[≠] a) (cobounded ℂ)
  edge_real : ∀ x : ℝ, 0 ≤ x → 2 * (e x).im + τ * (normSq (e x) - 1) = 0
  edge_imag : ∀ y : ℝ, 0 ≤ y → normSq (e (y * I)) - 2 * τ * (e (y * I)).im = 1
  tendsto_one : Tendsto e (cocompact ℂ ⊓ 𝓟 closedQuadrant) (𝓝 1)

/-- The quadrant is open. -/
theorem isOpen_quadrant : IsOpen quadrant :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im)

/-- A point of the first circle is not the centre of it, is not zero and is fixed. -/
theorem freeReflect_of_edge_real (hτ : τ ≠ 0) {e : ℂ}
    (h : 2 * e.im + τ * (normSq e - 1) = 0) :
    e ≠ 0 ∧ e ≠ -I / τ ∧ e ≠ τ * I ∧ 1 + τ * I * conj e ≠ 0 ∧ freeReflect τ e = e := by
  have hden : 1 + τ * I * conj e ≠ 0 := fun h0 => by
    have hr : 1 + τ * e.im = 0 := by simpa using congrArg re h0
    have hi : τ * e.re = 0 := by simpa using congrArg im h0
    have he : e.re = 0 := (mul_eq_zero.1 hi).resolve_left hτ
    rw [normSq_apply, he] at h
    have : (1 : ℝ) + τ ^ 2 = 0 := by linear_combination (e.im * τ + 1) * hr - τ * h
    nlinarith [sq_nonneg τ]
  refine ⟨fun h0 => ?_, fun h0 => hden ?_, fun h0 => ?_, hden, ?_⟩
  · simp [h0] at h
    exact hτ h
  · have : (τ : ℂ) ≠ 0 := ofReal_ne_zero.2 hτ
    rw [h0, map_div₀, map_neg, conj_I, conj_ofReal]
    field_simp
    linear_combination I_sq
  · rw [h0, normSq_apply] at h
    simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im] at h
    have : τ * (1 + τ ^ 2) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · exact hτ h'
    · nlinarith [sq_nonneg τ]
  · rw [freeReflect, div_eq_iff hden]
    apply Complex.ext <;> simp [normSq_apply] at h ⊢ <;> nlinarith

/-- A point of the second circle is not zero, is not either centre and goes to its inverse. -/
theorem freeReflect_of_edge_imag (hτ : τ ≠ 0) {e : ℂ}
    (h : normSq e - 2 * τ * e.im = 1) :
    e ≠ 0 ∧ e ≠ -I / τ ∧ e ≠ τ * I ∧ freeReflect τ e = e⁻¹ ∧ (freeReflect τ e)⁻¹ = e := by
  have he0 : e ≠ 0 := fun h0 => by simp [h0] at h
  have hc : e ≠ -I / τ := fun h0 => by
    have h1 : normSq e = 1 / τ ^ 2 := by rw [h0]; simp [map_div₀, sq]
    have h2 : e.im = -1 / τ := by rw [h0]; simp [div_im, normSq_apply]; field_simp
    rw [h1, h2] at h
    field_simp at h
    nlinarith [mul_self_pos.2 hτ]
  have hm : e ≠ τ * I := fun h0 => by
    rw [h0, normSq_apply] at h
    simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im] at h
    nlinarith [sq_nonneg τ]
  have hden : 1 + τ * I * conj e ≠ 0 := fun h0 => hc (by
    have := congrArg conj h0
    simp only [map_add, map_one, map_mul, conj_ofReal, conj_I, conj_conj, map_zero] at this
    have hτ' : (τ : ℂ) ≠ 0 := ofReal_ne_zero.2 hτ
    rw [eq_div_iff hτ']
    linear_combination I * this + (τ : ℂ) * e * I_sq)
  have key : freeReflect τ e = e⁻¹ := by
    rw [freeReflect, div_eq_iff hden, eq_inv_mul_iff_mul_eq₀ he0]
    apply Complex.ext <;> simp [normSq_apply] at h ⊢ <;> linarith
  exact ⟨he0, hc, hm, key, by rw [key, inv_inv]⟩

/-- The reflection is continuous away from the centre. -/
theorem continuousAt_freeReflect (hτ : τ ≠ 0) {e : ℂ} (he : e ≠ -I / τ) :
    ContinuousAt (freeReflect τ) e := by
  refine ContinuousAt.div (by fun_prop) (by fun_prop) fun h0 => he ?_
  have := congrArg conj h0
  simp only [map_add, map_one, map_mul, conj_ofReal, conj_I, conj_conj, map_zero] at this
  rw [eq_div_iff (ofReal_ne_zero.2 hτ)]
  linear_combination I * this + (τ : ℂ) * e * I_sq

/-- The reflection at infinity. -/
theorem tendsto_freeReflect_cobounded (hτ : τ ≠ 0) :
    Tendsto (freeReflect τ) (cobounded ℂ) (𝓝 ((τ * I)⁻¹)) := by
  have hne : (τ * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hτ) I_ne_zero
  have h0 : Tendsto (fun e : ℂ => conj e⁻¹) (cobounded ℂ) (𝓝 0) :=
    (continuous_conj.tendsto' 0 0 (map_zero _)).comp tendsto_inv₀_cobounded
  have h1 := ((tendsto_const_nhds (x := (1 : ℂ))).add (h0.const_mul (τ * I : ℂ))).div
    (h0.add (tendsto_const_nhds (x := (τ * I : ℂ)))) (by simpa using hne)
  rw [mul_zero, add_zero, zero_add, one_div] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ne_cobounded (0 : ℂ)] with e he
  have hc : conj e ≠ 0 := by simpa using he
  simp only [Pi.div_apply]
  rw [freeReflect, map_inv₀]
  field_simp

/-- One is fixed. -/
theorem freeReflect_one (τ : ℝ) : freeReflect τ 1 = 1 := by
  have : (1 : ℂ) + τ * I ≠ 0 := fun h => by simpa using congrArg re h
  rw [freeReflect, map_one, mul_one, div_self this]

/-- The extension reads a function through an involution of the plane and a map of the values,
with a fixed value at the images of the poles. -/
theorem continuousWithinAt_piece {e M : ℂ → ℂ} {s : ℂ → ℂ} {F : Finset ℂ} {v : ℂ} {K : Set ℂ}
    (he : ContinuousOn e (closedQuadrant \ ↑F))
    (hpole : ∀ a ∈ F, Tendsto e (𝓝[≠] a) (cobounded ℂ))
    (hs : Continuous s) (hinj : Function.Injective s) (hK : MapsTo s K closedQuadrant) {z : ℂ}
    (hz : z ∈ K) (hM : s z ∉ F → ContinuousAt M (e (s z)))
    (hv : s z ∈ F → Tendsto M (cobounded ℂ) (𝓝 v)) :
    ContinuousWithinAt (fun y => if s y ∈ F then v else M (e (s y))) K z := by
  classical
  by_cases h : s z ∈ F
  · rw [← continuousWithinAt_sdiff_singleton]
    have hz' : Tendsto s (𝓝[K \ {z}] z) (𝓝[≠] s z) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hs.tendsto z).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun y hy => hinj.ne hy.2)
    rw [ContinuousWithinAt, if_pos h]
    refine (((hv h).comp (hpole _ h)).comp hz').congr' ?_
    have hev : ∀ᶠ y in 𝓝[≠] s z, y ∉ F := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (((F.erase (s z)).finite_toSet.isClosed.isOpen_compl).mem_nhds (x := s z) (by simp)),
        self_mem_nhdsWithin] with y hy hne hyF
      exact hy (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hyF⟩))
    filter_upwards [hz'.eventually hev] with y hy
    simp [Function.comp, hy]
  · have hev : ∀ᶠ y in 𝓝[K] z, s y ∉ F := eventually_nhdsWithin_of_eventually_nhds
      (hs.continuousAt.eventually (F.finite_toSet.isClosed.isOpen_compl.mem_nhds h))
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_
      (hev.mono fun y hy => if_neg hy) (if_neg h)
    exact (hM h).tendsto.comp ((he (s z) ⟨hK hz, h⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hs.tendsto z).mono_left nhdsWithin_le_nhds)
        (hev.and self_mem_nhdsWithin |>.mono fun y hy => ⟨hK hy.2, hy.1⟩)))

/-- A piece at infinity tends to one. -/
theorem tendsto_piece {e M : ℂ → ℂ} {s : ℂ → ℂ} {F : Finset ℂ} {v : ℂ} {K : Set ℂ}
    (he : Tendsto e (cocompact ℂ ⊓ 𝓟 closedQuadrant) (𝓝 1)) (hs : ∀ y, ‖s y‖ = ‖y‖)
    (hK : MapsTo s K closedQuadrant) (hM : ContinuousAt M 1) (hM1 : M 1 = 1) :
    Tendsto (fun y => if s y ∈ F then v else M (e (s y))) (cocompact ℂ ⊓ 𝓟 K) (𝓝 1) := by
  classical
  have hsc : Tendsto s (cocompact ℂ) (cocompact ℂ) :=
    tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℂ) (by
      simpa [dist_zero_right, hs] using tendsto_norm_cocompact_atTop (E := ℂ))
  have hsK : Tendsto s (cocompact ℂ ⊓ 𝓟 K) (cocompact ℂ ⊓ 𝓟 closedQuadrant) :=
    tendsto_inf.2 ⟨hsc.mono_left inf_le_left, (tendsto_principal_principal.2 hK).mono_left
      inf_le_right⟩
  have h := (hM.tendsto.comp he).comp hsK
  rw [hM1] at h
  refine h.congr' ?_
  filter_upwards [(hsc.mono_left (inf_le_left (b := 𝓟 K))).eventually
    F.finite_toSet.isCompact.compl_mem_cocompact] with y hy
  simp only [Function.comp]
  rw [if_neg fun h' => hy (Finset.mem_coe.2 h')]

namespace IsFreeFunction

variable {F : Finset ℂ} {e : ℂ → ℂ}

/-- The value at the corner is one or minus one. -/
theorem apply_zero (h : IsFreeFunction τ F e) : e 0 = 1 ∨ e 0 = -1 := by
  have h1 : 2 * (e 0).im + τ * (normSq (e 0) - 1) = 0 := by simpa using h.edge_real 0 le_rfl
  have h2 : normSq (e 0) - 2 * τ * (e 0).im = 1 := by simpa using h.edge_imag 0 le_rfl
  have him : (e 0).im = 0 := by
    have : (e 0).im * (1 + τ ^ 2) = 0 := by linear_combination (h1 - τ * h2) / 2
    exact (mul_eq_zero.1 this).resolve_right (by positivity)
  rw [normSq_apply, him] at h2
  rcases mul_self_eq_one_iff.1 (by linarith : (e 0).re * (e 0).re = 1) with h' | h'
  · exact Or.inl (Complex.ext h' (by simpa using him))
  · exact Or.inr (Complex.ext (by simpa using h') (by simpa using him))

/-- Points of the closed quadrant off the open one are on an edge. -/
theorem edge_facts (h : IsFreeFunction τ F e) (hτ : τ ≠ 0) {z : ℂ} (hz : z ∈ closedQuadrant)
    (hzq : z ∉ quadrant) :
    z ∉ F ∧ e z ≠ 0 ∧ e z ≠ -I / τ ∧ e z ≠ τ * I := by
  refine ⟨fun hF => hzq (h.subset hF), ?_⟩
  obtain ⟨hre, him⟩ := hz
  simp only [quadrant, Set.mem_ofPred_eq, not_and, not_lt] at hzq
  rcases hre.lt_or_eq with hr | hr
  · have hz : z = (z.re : ℂ) := Complex.ext rfl (by simpa using le_antisymm (hzq hr) him)
    obtain ⟨a, b, c, -⟩ := freeReflect_of_edge_real hτ (h.edge_real z.re hre)
    rw [hz]
    exact ⟨a, b, c⟩
  · have hz : z = (z.im : ℂ) * I := Complex.ext (by simp [← hr]) (by simp)
    obtain ⟨a, b, c, -⟩ := freeReflect_of_edge_imag hτ (h.edge_imag z.im him)
    rw [hz]
    exact ⟨a, b, c⟩

/-- The preimages of a special value are in the open quadrant. -/
theorem mem_quadrant_of_special (h : IsFreeFunction τ F e) (hτ : τ ≠ 0) {z : ℂ}
    (hz : z ∈ closedQuadrant) {w : ℂ} (hw : w = 0 ∨ w = -I / τ ∨ w = τ * I) (he : e z = w) :
    z ∈ quadrant := by
  by_contra hzq
  obtain ⟨-, a, b, c⟩ := h.edge_facts hτ hz hzq
  rcases hw with rfl | rfl | rfl <;> contradiction

/-- **The extension to the plane.**  With finitely many preimages of the special values there is
an extension, holomorphic off the finite set of its poles, tending to one at infinity; it is
given on the quadrants by `e`, its reflection, and its inverse at the opposite point. -/
theorem exists_extension (h : IsFreeFunction τ F e) (hτ : τ ≠ 0)
    (hfin : ∀ w : ℂ, w = 0 ∨ w = -I / τ ∨ w = τ * I →
      {z ∈ quadrant \ ↑F | e z = w}.Finite) :
    ∃ (P : Finset ℂ) (E : ℂ → ℂ), (∀ z ∉ P, DifferentiableAt ℂ E z) ∧
      (∀ a ∈ P, Tendsto E (𝓝[≠] a) (cobounded ℂ)) ∧ Tendsto E (cocompact ℂ) (𝓝 1) ∧
      (∀ z ∈ closedQuadrant, z ∈ P ↔ z ∈ F) ∧
      (∀ z ∈ closedQuadrant \ ↑F, E z = e z) ∧
      (∀ z ∈ closedQuadrant \ ↑F, conj z ∉ P → E (conj z) = freeReflect τ (e z)) ∧
      (∀ z ∈ closedQuadrant \ ↑F, -conj z ∉ P → E (-conj z) = (freeReflect τ (e z))⁻¹) ∧
      (∀ z ∈ closedQuadrant \ ↑F, -z ∉ P → E (-z) = (e z)⁻¹) ∧
      (∀ a ∈ F, E (conj a) = (τ * I : ℂ)⁻¹ ∧ E (-conj a) = τ * I ∧ E (-a) = 0) := by
  classical
  set g4 : ℂ → ℂ := fun z =>
    if conj z ∈ F then (τ * I : ℂ)⁻¹ else freeReflect τ (e (conj z)) with hg4
  set g2 : ℂ → ℂ := fun z =>
    if -conj z ∈ F then τ * I else (freeReflect τ (e (-conj z)))⁻¹ with hg2
  set g3 : ℂ → ℂ := fun z => if -z ∈ F then 0 else (e (-z))⁻¹ with hg3
  set E : ℂ → ℂ := fun z =>
    if 0 ≤ z.re then (if 0 ≤ z.im then e z else g4 z) else (if 0 ≤ z.im then g2 z else g3 z)
    with hE
  set K2 : Set ℂ := {z | z.re ≤ 0 ∧ 0 ≤ z.im}
  set K3 : Set ℂ := {z | z.re ≤ 0 ∧ z.im ≤ 0}
  set K4 : Set ℂ := {z | 0 ≤ z.re ∧ z.im ≤ 0}
  have hm4 : MapsTo (fun z => conj z) K4 closedQuadrant := fun z hz =>
    ⟨by simpa using hz.1, by simpa using hz.2⟩
  have hm2 : MapsTo (fun z => -conj z) K2 closedQuadrant := fun z hz =>
    ⟨by simpa using hz.1, by simpa using hz.2⟩
  have hm3 : MapsTo (fun z : ℂ => -z) K3 closedQuadrant := fun z hz =>
    ⟨by simpa using hz.1, by simpa using hz.2⟩
  have hreal : ∀ z ∈ closedQuadrant, z.im = 0 →
      z ∉ F ∧ freeReflect τ (e z) = e z := fun z hz hi => by
    refine ⟨fun hF => (h.subset hF).2.ne' hi, ?_⟩
    rw [show z = (z.re : ℂ) from Complex.ext rfl (by simpa using hi)]
    exact (freeReflect_of_edge_real hτ (h.edge_real z.re hz.1)).2.2.2.2
  have himag : ∀ z ∈ closedQuadrant, z.re = 0 →
      z ∉ F ∧ freeReflect τ (e z) = (e z)⁻¹ ∧ (freeReflect τ (e z))⁻¹ = e z := fun z hz hr => by
    refine ⟨fun hF => (h.subset hF).1.ne' hr, ?_⟩
    rw [show z = (z.im : ℂ) * I from Complex.ext (by simp [hr]) (by simp)]
    exact (freeReflect_of_edge_imag hτ (h.edge_imag z.im hz.2)).2.2.2
  have hE1 : EqOn E e closedQuadrant := fun z hz => by simp [hE, hz.1, hz.2]
  have hE4 : EqOn E g4 K4 := fun z hz => by
    simp only [hE, hz.1, if_true]
    by_cases hi : 0 ≤ z.im
    · have hi0 : z.im = 0 := le_antisymm hz.2 hi
      have hc : conj z = z := conj_eq_iff_im.2 hi0
      obtain ⟨hF, hr⟩ := hreal z ⟨hz.1, hi⟩ hi0
      simp [hi, hg4, hc, hF, hr]
    · simp [hi]
  have hE2 : EqOn E g2 K2 := fun z hz => by
    simp only [hE, hz.2, if_true]
    by_cases hr : 0 ≤ z.re
    · have hr0 : z.re = 0 := le_antisymm hz.1 hr
      have hc : -conj z = z := Complex.ext (by simp [hr0]) (by simp)
      obtain ⟨hF, -, hv⟩ := himag z ⟨hr, hz.2⟩ hr0
      simp [hr, hg2, hc, hF, hv]
    · simp [hr]
  have hE3 : EqOn E g3 K3 := fun z hz => by
    simp only [hE]
    by_cases hr : 0 ≤ z.re <;> by_cases hi : 0 ≤ z.im
    · have : z = 0 := Complex.ext (le_antisymm hz.1 hr) (le_antisymm hz.2 hi)
      subst this
      have h0 : (0 : ℂ) ∉ F := fun hF => (h.subset hF).1.ne' rfl
      rcases h.apply_zero with he | he <;> simp [hg3, h0, he]
    · have hr0 : z.re = 0 := le_antisymm hz.1 hr
      have hc : conj z = -z := Complex.ext (by simp [hr0]) (by simp)
      obtain ⟨hF, hv, -⟩ := himag (-z) (hm3 hz) (by simp [hr0])
      simp [hr, hi, hg4, hg3, hc, hF, hv]
    · have hi0 : z.im = 0 := le_antisymm hz.2 hi
      have hc : -conj z = -z := by rw [conj_eq_iff_im.2 hi0]
      obtain ⟨hF, hv⟩ := hreal (-z) (hm3 hz) (by simp [hi0])
      simp [hr, hi, hg2, hg3, hc, hF, hv]
    · simp [hr, hi]
  set A := (hfin (-I / τ) (Or.inr (Or.inl rfl))).toFinset with hA
  set B := (hfin (τ * I) (Or.inr (Or.inr rfl))).toFinset with hB
  set Z := (hfin 0 (Or.inl rfl)).toFinset with hZ
  set P : Finset ℂ :=
    F ∪ A.image (fun z => conj z) ∪ B.image (fun z => -conj z) ∪ Z.image (fun z : ℂ => -z)
    with hP
  have hq : ∀ {z : ℂ}, z ∈ A ∨ z ∈ B ∨ z ∈ Z → z ∈ quadrant := fun {z} hz => by
    rcases hz with hz | hz | hz <;>
      simp only [hA, hB, hZ, Finite.mem_toFinset] at hz <;> exact hz.1.1
  have hPq : ∀ z ∈ closedQuadrant, z ∈ P ↔ z ∈ F := fun z hz => by
    refine ⟨fun hzP => ?_, fun hzF => by simp [hP, hzF]⟩
    simp only [hP, Finset.mem_union, Finset.mem_image] at hzP
    rcases hzP with ((hzP | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
    · exact hzP
    · have := (hq (Or.inl hw)).2; have := hz.2; simp at this; linarith
    · have := (hq (Or.inr (Or.inl hw))).1; have := hz.1; simp at this; linarith
    · have := (hq (Or.inr (Or.inr hw))).1; have := hz.1; simp at this; linarith
  have hs4 : ∀ z ∈ K4, z ∉ P → conj z ∉ F → e (conj z) ≠ -I / τ := fun z hz hzP hzF he' => by
    refine hzP ?_
    simp only [hP, Finset.mem_union, Finset.mem_image]
    refine Or.inl (Or.inl (Or.inr ⟨conj z, ?_, conj_conj z⟩))
    exact (Finite.mem_toFinset _).2
      ⟨⟨h.mem_quadrant_of_special hτ (hm4 hz) (Or.inr (Or.inl rfl)) he', hzF⟩, he'⟩
  have hs2 : ∀ z ∈ K2, z ∉ P → -conj z ∉ F →
      e (-conj z) ≠ τ * I := fun z hz hzP hzF he' => by
    refine hzP ?_
    simp only [hP, Finset.mem_union, Finset.mem_image]
    refine Or.inl (Or.inr ⟨-conj z, ?_, by simp⟩)
    exact (Finite.mem_toFinset _).2
      ⟨⟨h.mem_quadrant_of_special hτ (hm2 hz) (Or.inr (Or.inr rfl)) he', hzF⟩, he'⟩
  have hs3 : ∀ z ∈ K3, z ∉ P → -z ∉ F → e (-z) ≠ 0 := fun z hz hzP hzF he' => by
    refine hzP ?_
    simp only [hP, Finset.mem_union, Finset.mem_image]
    refine Or.inr ⟨-z, ?_, neg_neg z⟩
    exact (Finite.mem_toFinset _).2
      ⟨⟨h.mem_quadrant_of_special hτ (hm3 hz) (Or.inl rfl) he', hzF⟩, he'⟩
  have hτI : (τ * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hτ) I_ne_zero
  -- at the image of the second centre the inverse of the reflection is continuous as well
  have hcont2 : ∀ u : ℂ, u ≠ τ * I → ContinuousAt (fun w => (freeReflect τ w)⁻¹) u := fun u hu => by
    have hnum : conj u + τ * I ≠ 0 := fun h0 => hu (by
      have := congrArg conj h0
      simp only [map_add, map_mul, conj_ofReal, conj_I, conj_conj, map_zero] at this
      linear_combination this)
    have heq : (fun w => (freeReflect τ w)⁻¹) =
        fun w => (1 + τ * I * conj w) / (conj w + τ * I) := funext fun w => inv_div _ _
    rw [heq]
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hnum
  -- continuity
  have hcont : ∀ z ∉ P, ContinuousAt E z := fun z hzP => by
    rw [← continuousWithinAt_univ]
    have hu : (univ : Set ℂ) = ((closedQuadrant ∪ K4) ∪ K2) ∪ K3 := by
      refine (eq_univ_of_forall fun z => ?_).symm
      rcases le_total 0 z.re with hr | hr <;> rcases le_total 0 z.im with hi | hi
      · exact Or.inl (Or.inl (Or.inl ⟨hr, hi⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hr, hi⟩))
      · exact Or.inl (Or.inr ⟨hr, hi⟩)
      · exact Or.inr ⟨hr, hi⟩
    have hout : ∀ {K : Set ℂ} {g : ℂ → ℂ}, IsClosed K → EqOn E g K →
        (z ∈ K → ContinuousWithinAt g K z) → ContinuousWithinAt E K z := fun {K g} hK hEq hg => by
      by_cases hzK : z ∈ K
      · exact (hg hzK).congr hEq (hEq hzK)
      · exact continuousWithinAt_of_notMem_closure (by rwa [hK.closure_eq])
    have hcl : ∀ (f g : ℂ → ℝ), Continuous f → Continuous g →
        IsClosed {z : ℂ | f z ≤ 0 ∧ g z ≤ 0} := fun f g hf hg =>
      (isClosed_le hf continuous_const).inter (isClosed_le hg continuous_const)
    rw [hu]
    refine ((ContinuousWithinAt.union ?_ ?_).union ?_).union ?_
    · refine hout isClosed_closedQuadrant hE1 fun hzK => ?_
      have hzF : z ∉ F := fun hF => hzP ((hPq z hzK).2 hF)
      exact (h.continuousOn z ⟨hzK, hzF⟩).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ (F.finite_toSet.isClosed.isOpen_compl.mem_nhds hzF))
    · refine hout ((isClosed_le continuous_const continuous_re).inter
        (isClosed_le continuous_im continuous_const)) hE4 fun hzK => ?_
      exact continuousWithinAt_piece h.continuousOn h.pole continuous_conj
        (starRingEnd ℂ).injective hm4 hzK
        (fun hF => continuousAt_freeReflect hτ (hs4 z hzK hzP hF))
        fun _ => tendsto_freeReflect_cobounded hτ
    · refine hout ((isClosed_le continuous_re continuous_const).inter
        (isClosed_le continuous_const continuous_im)) hE2 fun hzK => ?_
      exact continuousWithinAt_piece (M := fun w => (freeReflect τ w)⁻¹) h.continuousOn h.pole
        continuous_conj.neg (neg_injective.comp (starRingEnd ℂ).injective) hm2 hzK
        (fun hF => hcont2 _ (hs2 z hzK hzP hF))
        fun _ => by
          simpa using (tendsto_freeReflect_cobounded hτ).inv₀ (inv_ne_zero hτI)
    · refine hout (hcl re im continuous_re continuous_im) hE3 fun hzK => ?_
      exact continuousWithinAt_piece (M := fun w : ℂ => w⁻¹) h.continuousOn h.pole continuous_neg
        neg_injective hm3 hzK (fun hF => continuousAt_inv₀ (hs3 z hzK hzP hF))
        fun _ => tendsto_inv₀_cobounded
  -- differentiability
  have hdiff : DifferentiableOn ℂ E (↑P : Set ℂ)ᶜ := by
    refine differentiableOn_of_off_axes P.finite_toSet.isClosed.isOpen_compl
      (continuousOn_of_forall_continuousAt fun z hz => hcont z hz)
      (C := ↑(F.image (fun z => conj z) ∪ F.image (fun z => -conj z) ∪ F.image fun z : ℂ => -z))
      (Finset.countable_toSet _) fun z hzP hr hi hC => ?_
    simp only [Finset.coe_union, Finset.coe_image, mem_union, mem_image, Finset.mem_coe, not_or,
      not_exists, not_and] at hC
    obtain ⟨⟨hc4, hc2⟩, hc3⟩ := hC
    have hq' : ∀ {w : ℂ}, w ∈ quadrant → w ∉ F → DifferentiableAt ℂ e w := fun {w} hw hwF =>
      h.differentiableOn.differentiableAt
        ((isOpen_quadrant.sdiff F.finite_toSet.isClosed).mem_nhds ⟨hw, hwF⟩)
    have hσ : ∀ {w : ℂ}, DifferentiableAt ℂ e w → 1 + τ * I * conj (e w) ≠ 0 →
        DifferentiableAt ℂ (fun y => freeReflect τ (e (conj y))) (conj w) := fun {w} hw hden => by
      have hden' : 1 - τ * I * e w ≠ 0 := fun h0 => hden (by
        have := congrArg conj h0
        simpa [map_sub, map_mul, conj_ofReal, conj_I, sub_eq_add_neg] using this)
      have heq : (fun y => freeReflect τ (e (conj y))) =
          conj ∘ (fun y => (e y - τ * I) / (1 - τ * I * e y)) ∘ conj := by
        funext y
        simp [freeReflect, Function.comp, map_div₀, conj_ofReal, sub_eq_add_neg]
      rw [heq]
      exact ((hw.sub_const _).div ((hw.const_mul _).const_sub _) hden').conj_conj
    have hden : ∀ {u : ℂ}, u ≠ -I / τ → 1 + τ * I * conj u ≠ 0 := fun {u} hu h0 => hu (by
      have := congrArg conj h0
      simp only [map_add, map_one, map_mul, conj_ofReal, conj_I, conj_conj, map_zero] at this
      rw [eq_div_iff (ofReal_ne_zero.2 hτ)]
      linear_combination I * this + (τ : ℂ) * u * I_sq)
    rcases lt_or_gt_of_ne hr with hr | hr <;> rcases lt_or_gt_of_ne hi with hi | hi
    · -- the third quadrant
      have hzq : -z ∈ quadrant := ⟨by simpa using hr, by simpa using hi⟩
      have hzF : -z ∉ F := fun hF => hc3 (-z) hF (neg_neg z)
      refine DifferentiableAt.congr_of_eventuallyEq (f := fun y => (e (-y))⁻¹)
        (((hq' hzq hzF).comp z differentiableAt_id.neg).inv
          (hs3 z ⟨hr.le, hi.le⟩ hzP hzF)) ?_
      filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hr,
        (isOpen_lt continuous_im continuous_const).mem_nhds hi,
        continuous_neg.continuousAt.preimage_mem_nhds
          (F.finite_toSet.isClosed.isOpen_compl.mem_nhds hzF)] with y hy hy' hyF
      rw [hE3 ⟨hy.le, hy'.le⟩]
      exact if_neg hyF
    · -- the second quadrant
      have hzq : -conj z ∈ quadrant := ⟨by simpa using hr, by simpa using hi⟩
      have hzF : -conj z ∉ F := fun hF => hc2 (-conj z) hF (by simp)
      have hu := hs2 z ⟨hr.le, hi.le⟩ hzP hzF
      have hne : 1 + τ * I * conj (e (-conj z)) ≠ 0 ∨ e (-conj z) = -I / τ := by
        by_cases hc : e (-conj z) = -I / τ
        · exact Or.inr hc
        · exact Or.inl (hden hc)
      have hnum : e (-conj z) - τ * I ≠ 0 := sub_ne_zero.2 hu
      have hd : DifferentiableAt ℂ
          (fun y => (1 - τ * I * e y) / (e y - τ * I)) (-conj z) :=
        (((hq' hzq hzF).const_mul _).const_sub _).div ((hq' hzq hzF).sub_const _) hnum
      have hd' : DifferentiableAt ℂ
          (fun y => (1 - τ * I * e (-y)) / (e (-y) - τ * I)) (conj z) :=
        hd.comp (f := fun y : ℂ => -y) (conj z) differentiableAt_id.neg
      refine DifferentiableAt.congr_of_eventuallyEq
        (f := conj ∘ (fun y => (1 - τ * I * e (-y)) / (e (-y) - τ * I)) ∘ conj)
        (by simpa using hd'.conj_conj) ?_
      filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hr,
        (isOpen_lt continuous_const continuous_im).mem_nhds hi,
        (continuous_conj.neg.continuousAt (x := z)).preimage_mem_nhds
          (F.finite_toSet.isClosed.isOpen_compl.mem_nhds hzF)] with y hy hy' hyF
      rw [hE2 ⟨hy.le, hy'.le⟩, hg2]
      simp only [mem_preimage, Pi.neg_apply, mem_compl_iff, Finset.mem_coe] at hyF
      simp only [if_neg hyF]
      simp [freeReflect, Function.comp, map_div₀, conj_ofReal, sub_eq_add_neg]
    · -- the fourth quadrant
      have hzq : conj z ∈ quadrant := ⟨by simpa using hr, by simpa using hi⟩
      have hzF : conj z ∉ F := fun hF => hc4 (conj z) hF (conj_conj z)
      refine DifferentiableAt.congr_of_eventuallyEq (f := fun y => freeReflect τ (e (conj y)))
        (by simpa using hσ (hq' hzq hzF) (hden (hs4 z ⟨hr.le, hi.le⟩ hzP hzF))) ?_
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hr,
        (isOpen_lt continuous_im continuous_const).mem_nhds hi,
        (continuous_conj.continuousAt (x := z)).preimage_mem_nhds
          (F.finite_toSet.isClosed.isOpen_compl.mem_nhds hzF)] with y hy hy' hyF
      rw [hE4 ⟨hy.le, hy'.le⟩]
      exact if_neg hyF
    · -- the first quadrant
      have hzF : z ∉ F := fun hF => hzP ((hPq z ⟨hr.le, hi.le⟩).2 hF)
      refine (hq' ⟨hr, hi⟩ hzF).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hr,
        (isOpen_lt continuous_const continuous_im).mem_nhds hi] with y hy hy'
      exact hE1 ⟨hy.le, hy'.le⟩
  -- the poles
  have hlimA : ∀ {w c : ℂ}, w ∈ quadrant → w ∉ F → e w = c → {z ∈ quadrant \ ↑F | e z = c}.Finite →
      Tendsto e (𝓝[≠] w) (𝓝[≠] c) := fun {w c} hw hwF hc hf => by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [← hc]
      exact ((h.continuousOn w ⟨⟨hw.1.le, hw.2.le⟩, hwF⟩).continuousAt
        (mem_of_superset ((isOpen_quadrant.sdiff F.finite_toSet.isClosed).mem_nhds ⟨hw, hwF⟩)
          fun y hy => ⟨⟨hy.1.1.le, hy.1.2.le⟩, hy.2⟩)).mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (((hf.sdiff (t := {w})).isClosed.isOpen_compl).mem_nhds (x := w) (by simp)),
        eventually_nhdsWithin_of_eventually_nhds
          ((isOpen_quadrant.sdiff F.finite_toSet.isClosed).mem_nhds ⟨hw, hwF⟩),
        self_mem_nhdsWithin] with y hy hyq hyw hyc
      exact hy ⟨⟨hyq, hyc⟩, hyw⟩
  have hpoles : ∀ a ∈ P, Tendsto E (𝓝[≠] a) (cobounded ℂ) := fun a ha => by
    simp only [hP, Finset.mem_union, Finset.mem_image] at ha
    rcases ha with ((ha | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
    · refine (h.pole a ha).congr' (eventually_nhdsWithin_of_eventually_nhds ?_)
      filter_upwards [isOpen_quadrant.mem_nhds (h.subset ha)] with y hy
      exact (hE1 ⟨hy.1.le, hy.2.le⟩).symm
    · simp only [hA, Finite.mem_toFinset] at hw
      obtain ⟨⟨hwq, hwF⟩, hwe⟩ := hw
      have hnhd : quadrant \ ↑F ∈ 𝓝 w :=
        (isOpen_quadrant.sdiff F.finite_toSet.isClosed).mem_nhds ⟨hwq, hwF⟩
      have hs : Tendsto conj (𝓝[≠] conj w) (𝓝[≠] w) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (continuous_conj.tendsto (conj w)).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun y hy h' => hy (by
            rw [mem_singleton_iff] at h' ⊢
            rw [← h', conj_conj]))
      have hlim := (hlimA hwq hwF hwe (hfin _ (Or.inr (Or.inl rfl)))).comp hs
      have hnum : Tendsto (fun u => conj u + τ * I) (𝓝[≠] (-I / τ : ℂ))
          (𝓝 (conj (-I / τ : ℂ) + τ * I)) :=
        ((continuous_conj.add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
      have hden0 : Tendsto (fun u => 1 + τ * I * conj u) (𝓝[≠] (-I / τ : ℂ)) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (eventually_nhdsWithin_of_forall fun u hu h0 => hu ?_)
        · have : (1 : ℂ) + τ * I * conj (-I / τ : ℂ) = 0 := by
            have := ofReal_ne_zero.2 hτ
            rw [map_div₀, map_neg, conj_I, conj_ofReal]
            field_simp
            linear_combination I_sq
          rw [← this]
          exact ((continuous_const.add (continuous_const.mul continuous_conj)).tendsto _).mono_left
            nhdsWithin_le_nhds
        · have := congrArg conj h0
          simp only [map_add, map_one, map_mul, conj_ofReal, conj_I, conj_conj, map_zero] at this
          rw [mem_singleton_iff, eq_div_iff (ofReal_ne_zero.2 hτ)]
          linear_combination I * this + (τ : ℂ) * u * I_sq
      have hn0 : conj (-I / τ : ℂ) + τ * I ≠ 0 := by
        rw [map_div₀, map_neg, conj_I, conj_ofReal, neg_neg]
        intro h0
        have := ofReal_ne_zero.2 hτ
        field_simp at h0
        have h1 : (1 : ℝ) + τ ^ 2 = 0 := by
          have := congrArg im (show (I : ℂ) * (1 + (τ : ℂ) ^ 2) = 0 by linear_combination h0)
          simpa [pow_two] using this
        nlinarith [sq_nonneg τ]
      have hbig : Tendsto (freeReflect τ) (𝓝[≠] (-I / τ : ℂ)) (cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        have := (tendsto_norm_atTop_iff_cobounded.2 (tendsto_inv₀_nhdsNE_zero.comp hden0))
        refine (Tendsto.pos_mul_atTop (norm_pos_iff.2 hn0) hnum.norm this).congr fun u => ?_
        simp [freeReflect, Function.comp, div_eq_mul_inv]
      refine (hbig.comp hlim).congr' ?_
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        ((continuous_conj.continuousAt (x := conj w)).preimage_mem_nhds
          (by simpa using hnhd))] with y hy
      obtain ⟨⟨h1, h2⟩, hyF⟩ := hy
      rw [Complex.conj_re] at h1
      rw [Complex.conj_im] at h2
      rw [hE4 ⟨h1.le, by linarith⟩]
      exact (if_neg hyF).symm
    · simp only [hB, Finite.mem_toFinset] at hw
      obtain ⟨⟨hwq, hwF⟩, hwe⟩ := hw
      have hnhd : quadrant \ ↑F ∈ 𝓝 w :=
        (isOpen_quadrant.sdiff F.finite_toSet.isClosed).mem_nhds ⟨hwq, hwF⟩
      have hs : Tendsto (fun y => -conj y) (𝓝[≠] (-conj w)) (𝓝[≠] w) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_conj.neg.tendsto' (-conj w) w) (by simp)).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun y hy h' => hy (by
            rw [mem_singleton_iff] at h' ⊢
            rw [← h']
            simp))
      have hlim := (hlimA hwq hwF hwe (hfin _ (Or.inr (Or.inr rfl)))).comp hs
      have hden : Tendsto (fun u => 1 + τ * I * conj u) (𝓝[≠] (τ * I : ℂ))
          (𝓝 (1 + τ * I * conj (τ * I : ℂ))) :=
        ((continuous_const.add (continuous_const.mul continuous_conj)).tendsto _).mono_left
          nhdsWithin_le_nhds
      have hnum0 : Tendsto (fun u => conj u + τ * I) (𝓝[≠] (τ * I : ℂ)) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (eventually_nhdsWithin_of_forall fun u hu h0 => hu ?_)
        · have : conj (τ * I : ℂ) + τ * I = 0 := by simp [conj_ofReal]
          rw [← this]
          exact ((continuous_conj.add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
        · have := congrArg conj h0
          simp only [map_add, map_mul, conj_ofReal, conj_I, conj_conj, map_zero] at this
          rw [mem_singleton_iff]
          linear_combination this
      have hd0 : (1 : ℂ) + τ * I * conj (τ * I : ℂ) ≠ 0 := fun h0 => by
        have := congrArg re h0
        simp at this
        nlinarith [sq_nonneg τ]
      have hbig : Tendsto (fun u => (freeReflect τ u)⁻¹) (𝓝[≠] (τ * I : ℂ)) (cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        have := (tendsto_norm_atTop_iff_cobounded.2 (tendsto_inv₀_nhdsNE_zero.comp hnum0))
        refine (Tendsto.pos_mul_atTop (norm_pos_iff.2 hd0) hden.norm this).congr fun u => ?_
        simp [freeReflect, Function.comp, div_eq_mul_inv, mul_comm]
      refine (hbig.comp hlim).congr' ?_
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        ((continuous_conj.neg.continuousAt (x := -conj w)).preimage_mem_nhds
          (by simpa using hnhd))] with y hy
      obtain ⟨⟨h1, h2⟩, hyF⟩ := hy
      simp only [Pi.neg_apply, neg_re, conj_re] at h1
      simp only [Pi.neg_apply, neg_im, conj_im, neg_neg] at h2
      rw [hE2 ⟨by linarith, h2.le⟩]
      exact (if_neg hyF).symm
    · simp only [hZ, Finite.mem_toFinset] at hw
      obtain ⟨⟨hwq, hwF⟩, hwe⟩ := hw
      have hnhd : quadrant \ ↑F ∈ 𝓝 w :=
        (isOpen_quadrant.sdiff F.finite_toSet.isClosed).mem_nhds ⟨hwq, hwF⟩
      have hs : Tendsto (fun y : ℂ => -y) (𝓝[≠] (-w)) (𝓝[≠] w) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (continuous_neg.tendsto (-w)).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun y hy h' => hy (by
            rw [mem_singleton_iff] at h' ⊢
            rw [← h']
            simp))
      refine (tendsto_inv₀_nhdsNE_zero.comp
        ((hlimA hwq hwF hwe (hfin _ (Or.inl rfl))).comp hs)).congr' ?_
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        ((continuous_neg.continuousAt (x := -w)).preimage_mem_nhds
          (by simpa using hnhd))] with y hy
      obtain ⟨⟨h1, h2⟩, hyF⟩ := hy
      simp only [neg_re] at h1
      simp only [neg_im] at h2
      rw [hE3 ⟨by linarith, by linarith⟩]
      exact (if_neg hyF).symm
  -- infinity
  have hinf : Tendsto E (cocompact ℂ) (𝓝 1) := by
    have hsplit : cocompact ℂ ≤ ((cocompact ℂ ⊓ 𝓟 closedQuadrant) ⊔ (cocompact ℂ ⊓ 𝓟 K4)) ⊔
        ((cocompact ℂ ⊓ 𝓟 K2) ⊔ (cocompact ℂ ⊓ 𝓟 K3)) := by
      rw [← inf_sup_left, ← inf_sup_left, ← inf_sup_left, sup_principal, sup_principal,
        sup_principal]
      refine le_inf le_rfl (le_principal_iff.2 (mem_of_superset univ_mem fun z _ => ?_))
      rcases le_total 0 z.re with hr | hr <;> rcases le_total 0 z.im with hi | hi
      · exact Or.inl (Or.inl ⟨hr, hi⟩)
      · exact Or.inl (Or.inr ⟨hr, hi⟩)
      · exact Or.inr (Or.inl ⟨hr, hi⟩)
      · exact Or.inr (Or.inr ⟨hr, hi⟩)
    have hev : ∀ {K : Set ℂ} {g : ℂ → ℂ}, EqOn E g K →
        Tendsto g (cocompact ℂ ⊓ 𝓟 K) (𝓝 1) → Tendsto E (cocompact ℂ ⊓ 𝓟 K) (𝓝 1) :=
      fun hEq hg => hg.congr' (eventually_inf_principal.2 (Eventually.of_forall fun y hy =>
        (hEq hy).symm))
    refine Tendsto.mono_left ((tendsto_sup.2 ⟨?_, ?_⟩).sup ?_) hsplit
    · exact hev hE1 h.tendsto_one
    · exact hev hE4 (tendsto_piece h.tendsto_one (fun y => Complex.norm_conj y) hm4
        (continuousAt_freeReflect hτ fun h1 => by
          simpa [div_re, normSq_apply] using congrArg re h1) (freeReflect_one τ))
    · refine tendsto_sup.2 ⟨hev hE2 ?_, hev hE3 ?_⟩
      · exact tendsto_piece (M := fun w => (freeReflect τ w)⁻¹) h.tendsto_one
          (fun y => by simp) hm2 (hcont2 1 fun h1 => by simpa using congrArg re h1)
          (by simp [freeReflect_one])
      · exact tendsto_piece (M := fun w : ℂ => w⁻¹) h.tendsto_one (fun y => norm_neg y) hm3
          (continuousAt_inv₀ one_ne_zero) inv_one
  refine ⟨P, E, fun z hz => hdiff.differentiableAt
    (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hz), hpoles, hinf, hPq,
    fun z hz => hE1 hz.1, fun z hz _ => ?_, fun z hz _ => ?_, fun z hz _ => ?_, fun a ha => ?_⟩
  · rw [hE4 ⟨by simpa using hz.1.1, by simpa using hz.1.2⟩, hg4]
    simp only [conj_conj]
    exact if_neg hz.2
  · rw [hE2 ⟨by simpa using hz.1.1, by simpa using hz.1.2⟩, hg2]
    simp only [map_neg, conj_conj, neg_neg]
    exact if_neg hz.2
  · rw [hE3 ⟨by simpa using hz.1.1, by simpa using hz.1.2⟩, hg3]
    simp only [neg_neg]
    exact if_neg hz.2
  · obtain ⟨h1, h2⟩ := h.subset ha
    refine ⟨?_, ?_, ?_⟩
    · rw [hE4 ⟨by simpa using h1.le, by simpa using h2.le⟩]
      simp [hg4, ha]
    · rw [hE2 ⟨by simpa using h1.le, by simpa using h2.le⟩]
      simp [hg2, ha]
    · rw [hE3 ⟨by simpa using h1.le, by simpa using h2.le⟩]
      simp [hg3, ha]

end IsFreeFunction

end FloerAnalysis.Link
