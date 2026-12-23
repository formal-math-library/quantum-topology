/-
Maps to the circle that have lifts on the Heegaard surface of a diagram.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.DualLift

/-!
# Lifts on the surface of a diagram

A map from a closed three-manifold to the circle lifts to the line as soon as it does on the
Heegaard surface of a diagram, and there as soon as it does off finitely many points.  This
compares products of maps that are dual to domains of two pairs among three families of circles.

## Main definitions

* `HeegaardFloer.AnalyticDiagram.HasSurfaceLifts`: lifts off two families and their difference.

## Main results

* `HeegaardFloer.AnalyticDiagram.exists_lift_of_finite`: lifts off finitely many points of a
  surface.
* `HeegaardFloer.AnalyticDiagram.exists_lift_of_families`: lifts off circles that cross.
* `HeegaardFloer.AnalyticDiagram.exists_lift_of_hasSurfaceLifts`: products with equal sums of
  differences.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Topology Filter Manifold3 HeegaardFloer.CurveFamily HeegaardFloer.HasChernPairing
  FloerAnalysis

noncomputable section

namespace HeegaardFloer.AnalyticDiagram

/-- A map from a surface to the circle which has a real lift off finitely many points has one
everywhere. -/
theorem exists_lift_of_finite {S : Type*} [TopologicalSpace S] [T1Space S] [ChartedSpace ℂ S]
    {θ : S → ℂ} (hθ : Continuous θ) (hθ1 : ∀ x, ‖θ x‖ = 1) {E : Set S} (hE : E.Finite)
    {f : S → ℝ} (hf : ContinuousOn f Eᶜ) (hfθ : ∀ q ∉ E, θ q = Circle.exp (2 * π * f q)) :
    ∃ F : S → ℝ, Continuous F ∧ ∀ q, θ q = Circle.exp (2 * π * F q) := by
  classical
  have key : ∀ p : S, ∃ W : Set S, IsOpen W ∧ p ∈ W ∧ ∃ L : S → ℝ, ContinuousOn L W ∧
      (∀ q ∈ W, θ q = Circle.exp (2 * π * L q)) ∧ ∀ q ∈ W, q ≠ p → q ∉ E ∧ f q = L q := by
    intro p
    obtain ⟨O, hO, hpO, l, hl, hlθ⟩ := SpinAdmissible.exists_local_lift hθ hθ1 p
    let c := chartAt ℂ p
    have hV : IsOpen (O ∩ (E \ {p})ᶜ) := hO.inter (hE.subset sdiff_subset).isClosed.isOpen_compl
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
      (c.isOpen_inter_preimage_symm hV) (c p)
      ⟨c.map_source (mem_chart_source ℂ p), by
        rw [mem_preimage, c.left_inv (mem_chart_source ℂ p)]
        exact ⟨hpO, fun h => h.2 rfl⟩⟩
    let W : Set S := c.source ∩ c ⁻¹' ball (c p) r
    have hW : IsOpen W := c.isOpen_inter_preimage isOpen_ball
    have hWV : ∀ q ∈ W, q ∈ O ∧ (q ≠ p → q ∉ E) := fun q hq => by
      have := (hball hq.2).2
      rw [mem_preimage, c.left_inv hq.1] at this
      exact ⟨this.1, fun hne hqE => this.2 ⟨hqE, hne⟩⟩
    have hpre : IsPreconnected (W \ {p}) := by
      have h : W \ {p} = (fun z : ℂ => c.symm (c p + r * z)) '' {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} := by
        ext q
        constructor
        · rintro ⟨⟨hq, hqb⟩, hqp⟩
          refine ⟨(c q - c p) / r, ⟨?_, ?_⟩, ?_⟩
          · rw [norm_pos_iff]
            refine div_ne_zero (sub_ne_zero.2 fun h => hqp ?_) (Complex.ofReal_ne_zero.2 hr.ne')
            exact c.injOn hq (mem_chart_source ℂ p) h
          · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr,
              ← dist_eq_norm]
            exact hqb
          · show c.symm (c p + r * ((c q - c p) / r)) = q
            rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne'), add_sub_cancel, c.left_inv hq]
        · rintro ⟨z, ⟨hz0, hz1⟩, rfl⟩
          have hzb : c p + r * z ∈ ball (c p) r := by
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hr.le]
            exact mul_lt_of_lt_one_right hr hz1
          have hzt := (hball hzb).1
          refine ⟨⟨c.map_target hzt, ?_⟩, fun h => ?_⟩
          · rwa [mem_preimage, c.right_inv hzt]
          · have h' := congrArg c (show c.symm (c p + r * z) = p from h)
            rw [c.right_inv hzt, add_eq_left, mul_eq_zero] at h'
            exact h'.elim (Complex.ofReal_ne_zero.2 hr.ne') (norm_pos_iff.1 hz0)
      rw [h]
      refine Surface.PuncturedPlane.isPreconnected_punctured_ball.image _
        (c.continuousOn_symm.comp (by fun_prop) fun z hz => (hball ?_).1)
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      exact mul_lt_of_lt_one_right hr hz.2
    refine ⟨W, hW, ⟨mem_chart_source ℂ p, mem_ball_self hr⟩, ?_⟩
    rcases (W \ {p}).eq_empty_or_nonempty with h0 | ⟨q₀, hq₀⟩
    · exact ⟨l, hl.mono fun q hq => (hWV q hq).1, fun q hq => hlθ q (hWV q hq).1,
        fun q hq hne => absurd (show q ∈ W \ {p} from ⟨hq, hne⟩) (h0 ▸ notMem_empty q)⟩
    · have hint : ∀ q ∈ W \ {p}, ∃ m : ℤ, f q - l q = m := fun q hq =>
        SpinAdmissible.exists_int_of_exp_eq ((hfθ q ((hWV q hq.1).2 hq.2)).symm.trans
          (hlθ q (hWV q hq.1).1))
      obtain ⟨m, hm⟩ := hint q₀ hq₀
      have hconst : ∀ q ∈ W \ {p}, f q - l q = m := fun q hq =>
        (SpinAdmissible.eq_of_isPreconnected_of_intValued (f := fun q => f q - l q) hpre
          ((hf.mono fun q hq => (hWV q hq.1).2 hq.2).sub (hl.mono fun q hq => (hWV q hq.1).1))
          hint hq hq₀).trans hm
      refine ⟨fun q => m + l q, continuousOn_const.add (hl.mono fun q hq => (hWV q hq).1),
        fun q hq => ?_, fun q hq hne => ⟨(hWV q hq).2 hne, by linarith [hconst q ⟨hq, hne⟩]⟩⟩
      rw [hlθ q (hWV q hq).1, mul_add, Circle.exp_add, Circle.coe_mul,
        show Circle.exp (2 * π * m) = 1 from Circle.exp_eq_one.2 ⟨m, by ring⟩, Circle.coe_one,
        one_mul]
  choose W hW hpW L hL hLθ hLf using key
  have hF : ∀ p ∈ E, ∀ q ∈ W p, (if q ∈ E then L q q else f q) = L p q := fun p hp q hq => by
    by_cases h : q = p
    · subst h
      rw [if_pos hp]
    · rw [if_neg (hLf p q hq h).1, (hLf p q hq h).2]
  refine ⟨fun q => if q ∈ E then L q q else f q, continuous_iff_continuousAt.2 fun p => ?_,
    fun q => ?_⟩
  · by_cases hp : p ∈ E
    · exact ((hL p).continuousAt ((hW p).mem_nhds (hpW p))).congr
        (Filter.eventuallyEq_of_mem ((hW p).mem_nhds (hpW p)) fun q hq => (hF p hp q hq).symm)
    · have hEo := hE.isClosed.isOpen_compl.mem_nhds hp
      exact (hf.continuousAt hEo).congr
        (Filter.eventuallyEq_of_mem hEo fun q hq => (if_neg hq).symm)
  · by_cases hq : q ∈ E
    · simp only [if_pos hq]
      exact hLθ q q (hpW q)
    · simp only [if_neg hq]
      exact hfθ q hq

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}
  {a b c : Fin (D.genus + 1 - 1) → Circle → D.Surface}

/-- A map to the circle which has on the surface of a diagram a lift off one family of circles and
one off two others which cross it lifts everywhere, when the two lifts agree off all the circles. -/
theorem exists_lift_of_families (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hac : Crosses a c) {θ : M → ℂ}
    (hθ : Continuous θ) (hθ1 : ∀ x, ‖θ x‖ = 1) {f g : D.Surface → ℝ}
    (hf : ContinuousOn f (circleSet a)ᶜ) (hg : ContinuousOn g (circleSet b ∪ circleSet c)ᶜ)
    (hfθ : ∀ q ∉ circleSet a, θ (D.inclusion q) = Circle.exp (2 * π * f q))
    (hgθ : ∀ q ∉ circleSet b ∪ circleSet c, θ (D.inclusion q) = Circle.exp (2 * π * g q))
    (hfg : ∀ q ∉ circleSet a ∪ (circleSet b ∪ circleSet c), f q = g q) :
    ∃ h : M → ℝ, Continuous h ∧ ∀ x, θ x = Complex.exp (2 * π * h x * Complex.I) := by
  classical
  have hι := D.isDiagram.complexStructure.isEmbedding
  have hr := D.isDiagram.complexStructure.range_eq
  have : T2Space D.Surface := hι.t2Space
  set A := circleSet a
  set B := circleSet b ∪ circleSet c
  have hB : IsClosed B :=
    (DomainBoundary.isClosed_curves hb).union (DomainBoundary.isClosed_curves hc)
  have hE : (A ∩ B).Finite := by
    rw [inter_union_distrib_left]
    exact (finite_curves_inter ha hb hab).union (finite_curves_inter ha hc hac)
  have hd : ContinuousOn (fun q => if q ∈ A then g q else f q) (A ∩ B)ᶜ := by
    intro q hq
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hqA : q ∈ A
    · have hqB : Bᶜ ∈ 𝓝 q := hB.isOpen_compl.mem_nhds fun h => hq ⟨hqA, h⟩
      refine (hg.continuousAt hqB).congr (eventuallyEq_of_mem hqB fun y hy => ?_)
      by_cases hyA : y ∈ A
      · exact (if_pos hyA).symm
      · exact ((if_neg hyA).trans (hfg y fun h => h.elim hyA hy)).symm
    · have hqA' : Aᶜ ∈ 𝓝 q := (DomainBoundary.isClosed_curves ha).isOpen_compl.mem_nhds hqA
      exact (hf.continuousAt hqA').congr (eventuallyEq_of_mem hqA' fun y hy => (if_neg hy).symm)
  obtain ⟨F, hF, hFθ⟩ := exists_lift_of_finite (θ := θ ∘ D.inclusion) (hθ.comp hι.continuous)
    (fun _ => hθ1 _) hE hd fun q hq => by
      by_cases hqA : q ∈ A
      · simp only [if_pos hqA]
        exact hgθ q fun h => hq ⟨hqA, h⟩
      · simp only [if_neg hqA]
        exact hfθ q hqA
  let j : D.Surface ≃ₜ ↥(D.lowerBody ∩ D.upperBody) :=
    hι.toHomeomorph.trans (Homeomorph.setCongr hr)
  let G : M → ℝ := fun q =>
    if h : q ∈ D.lowerBody ∩ D.upperBody then F (j.symm ⟨q, h⟩) else 0
  have hGF : ∀ q (hq : q ∈ D.lowerBody ∩ D.upperBody), G q = F (j.symm ⟨q, hq⟩) :=
    fun q hq => dif_pos hq
  have hG : ContinuousOn G (D.lowerBody ∩ D.upperBody) :=
    continuousOn_iff_continuous_restrict.2
      ((hF.comp j.symm.continuous).congr fun y => (hGF y y.2).symm)
  refine SpinAdmissible.exists_lift_of_isHeegaardSplitting
    D.isDiagram.isPointed.isHeegaardSplitting hθ hθ1 hG fun q hq => ?_
  rw [hGF q hq]
  have hj : D.inclusion (j.symm ⟨q, hq⟩) = q := congrArg Subtype.val (j.apply_symm_apply ⟨q, hq⟩)
  conv_lhs => rw [← hj]
  exact hFθ _

/-- The map `θ` has on the surface a lift off the circles `a` and one off the circles `b`, with the
difference `φ`. -/
def HasSurfaceLifts (a b : Fin (D.genus + 1 - 1) → Circle → D.Surface) (φ : M → ℤ)
    (θ : M → ℂ) : Prop :=
  ∃ f g : D.Surface → ℝ, ContinuousOn f (circleSet a)ᶜ ∧ ContinuousOn g (circleSet b)ᶜ ∧
    (∀ q ∉ circleSet a, θ (D.inclusion q) = Circle.exp (2 * π * f q)) ∧
    (∀ q ∉ circleSet b, θ (D.inclusion q) = Circle.exp (2 * π * g q)) ∧
    ∀ q ∉ circleSet a ∪ circleSet b, f q - g q = φ (D.inclusion q)

/-- The lifts in the other order have the opposite difference. -/
theorem HasSurfaceLifts.symm {φ : M → ℤ} {θ : M → ℂ} (h : HasSurfaceLifts a b φ θ) :
    HasSurfaceLifts b a (-φ) θ := by
  obtain ⟨f, g, hf, hg, hfθ, hgθ, hfg⟩ := h
  exact ⟨g, f, hg, hf, hgθ, hfθ, fun q hq => by
    rw [union_comm] at hq
    rw [Pi.neg_apply, Int.cast_neg, ← hfg q hq, neg_sub]⟩

/-- A map dual to a domain has such lifts. -/
theorem HasSurfaceLifts.of_isDual {φ : M → ℤ} {θ : M → ℂ}
    (h : IsDual D.lowerBody D.upperBody (fun i => D.inclusion ∘ a i) (fun i => D.inclusion ∘ b i)
      φ θ) : HasSurfaceLifts a b φ θ := by
  have hι := D.isDiagram.complexStructure.isEmbedding
  have hr := D.isDiagram.complexStructure.range_eq
  obtain ⟨f, g, hf, hg, hfθ, hgθ, hfg⟩ := SpinAdmissible.exists_surface_lifts h
  have hmem : ∀ {c : Fin (D.genus + 1 - 1) → Circle → D.Surface} {q}, q ∉ circleSet c →
      D.inclusion q ∈ (D.lowerBody ∩ D.upperBody) \ circleSet fun i => D.inclusion ∘ c i :=
    fun {c _} hq => ⟨hr ▸ mem_range_self _, by
      rwa [show circleSet (fun i => D.inclusion ∘ c i) = D.inclusion '' circleSet c by
        simp only [circleSet, range_comp, image_iUnion], hι.injective.mem_set_image]⟩
  exact ⟨f ∘ D.inclusion, g ∘ D.inclusion, hf.comp hι.continuous.continuousOn fun q hq => hmem hq,
    hg.comp hι.continuous.continuousOn fun q hq => hmem hq, fun q hq => hfθ _ (hmem hq),
    fun q hq => hgθ _ (hmem hq), fun q hq => hfg _ ⟨(hmem fun h => hq (Or.inl h)).1, fun h =>
      h.elim (hmem fun h => hq (Or.inl h)).2 (hmem fun h => hq (Or.inr h)).2⟩⟩

/-- **Products of maps with equal sums of differences are homotopic.**  The maps have lifts off one
common family and one of two others, and the sums of the differences agree up to a function that is
locally constant off these two. -/
theorem exists_lift_of_hasSurfaceLifts (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hac : Crosses a c) {θ₁ θ₂ η₁ η₂ : M → ℂ}
    (hθ₁ : Continuous θ₁) (hθ₂ : Continuous θ₂) (hη₁ : Continuous η₁) (hη₂ : Continuous η₂)
    (nθ₁ : ∀ x, ‖θ₁ x‖ = 1) (nθ₂ : ∀ x, ‖θ₂ x‖ = 1) (nη₁ : ∀ x, ‖η₁ x‖ = 1)
    (nη₂ : ∀ x, ‖η₂ x‖ = 1) {φ₁ φ₂ ψ₁ ψ₂ W : M → ℤ}
    (h₁ : HasSurfaceLifts a b φ₁ θ₁) (h₂ : HasSurfaceLifts a c φ₂ θ₂)
    (g₁ : HasSurfaceLifts a b ψ₁ η₁) (g₂ : HasSurfaceLifts a c ψ₂ η₂)
    (hW : ∀ q ∉ circleSet b ∪ circleSet c, ∀ᶠ y in 𝓝 q, W (D.inclusion y) = W (D.inclusion q))
    (hsum : ∀ q ∉ circleSet a ∪ (circleSet b ∪ circleSet c),
      φ₁ (D.inclusion q) + φ₂ (D.inclusion q) - (ψ₁ (D.inclusion q) + ψ₂ (D.inclusion q)) =
        W (D.inclusion q)) :
    ∃ h : M → ℝ, Continuous h ∧
      ∀ x, θ₁ x * θ₂ x = η₁ x * η₂ x * Complex.exp (2 * π * h x * Complex.I) := by
  obtain ⟨f₁, f₁', cf₁, cf₁', e₁, e₁', d₁⟩ := h₁
  obtain ⟨f₂, f₂', cf₂, cf₂', e₂, e₂', d₂⟩ := h₂
  obtain ⟨p₁, p₁', cp₁, cp₁', l₁, l₁', m₁⟩ := g₁
  obtain ⟨p₂, p₂', cp₂, cp₂', l₂, l₂', m₂⟩ := g₂
  have hne : ∀ x, η₁ x * η₂ x ≠ 0 := fun x h0 => by
    have h := congrArg norm h0
    rw [norm_mul, nη₁, nη₂, norm_zero] at h
    norm_num at h
  have hexp : ∀ {t₁ t₂ u₁ u₂ : ℂ} {x₁ x₂ y₁ y₂ w : ℝ}, t₁ = Circle.exp (2 * π * x₁) →
      t₂ = Circle.exp (2 * π * x₂) → u₁ = Circle.exp (2 * π * y₁) →
      u₂ = Circle.exp (2 * π * y₂) → (∃ m : ℤ, w = m) →
      t₁ * t₂ / (u₁ * u₂) = Circle.exp (2 * π * (x₁ + x₂ - (y₁ + y₂) + w)) := by
    rintro t₁ t₂ u₁ u₂ x₁ x₂ y₁ y₂ w rfl rfl rfl rfl ⟨m, rfl⟩
    rw [mul_add _ _ (m : ℝ), mul_sub, mul_add, mul_add, Circle.exp_add,
      show Circle.exp (2 * π * m) = 1 from Circle.exp_eq_one.2 ⟨m, by ring⟩, mul_one,
      Circle.exp_sub, Circle.exp_add, Circle.exp_add, Circle.coe_div, Circle.coe_mul,
      Circle.coe_mul]
  have hWc : ContinuousOn (fun q => (W (D.inclusion q) : ℝ)) (circleSet b ∪ circleSet c)ᶜ :=
    fun q hq =>
    ((continuousAt_const (y := (W (D.inclusion q) : ℝ))).congr ((hW q hq).mono fun y hy =>
      (congrArg (fun n : ℤ => (n : ℝ)) hy).symm)).continuousWithinAt
  have hb' : (circleSet b ∪ circleSet c)ᶜ ⊆ (circleSet b)ᶜ := fun _ h h' => h (Or.inl h')
  have hc' : (circleSet b ∪ circleSet c)ᶜ ⊆ (circleSet c)ᶜ := fun _ h h' => h (Or.inr h')
  obtain ⟨h, hh, he⟩ := exists_lift_of_families ha hb hc hab hac
    (θ := fun x => θ₁ x * θ₂ x / (η₁ x * η₂ x)) ((hθ₁.mul hθ₂).div₀ (hη₁.mul hη₂) hne)
    (fun x => by simp [nθ₁, nθ₂, nη₁, nη₂])
    (f := fun q => f₁ q + f₂ q - (p₁ q + p₂ q) + 0)
    (g := fun q => f₁' q + f₂' q - (p₁' q + p₂' q) + W (D.inclusion q))
    (((cf₁.add cf₂).sub (cp₁.add cp₂)).add continuousOn_const)
    ((((cf₁'.mono hb').add (cf₂'.mono hc')).sub ((cp₁'.mono hb').add (cp₂'.mono hc'))).add hWc)
    (fun q hq => hexp (e₁ q hq) (e₂ q hq) (l₁ q hq) (l₂ q hq) ⟨0, Int.cast_zero.symm⟩)
    (fun q hq => hexp (e₁' q (hb' hq)) (e₂' q (hc' hq)) (l₁' q (hb' hq)) (l₂' q (hc' hq))
      ⟨_, rfl⟩)
    fun q hq => by
      have ha' : q ∉ circleSet a := fun h => hq (Or.inl h)
      have hbq : q ∉ circleSet a ∪ circleSet b := fun h =>
        h.elim ha' fun h => hq (Or.inr (Or.inl h))
      have hcq : q ∉ circleSet a ∪ circleSet c := fun h =>
        h.elim ha' fun h => hq (Or.inr (Or.inr h))
      have := congrArg (fun n : ℤ => (n : ℝ)) (hsum q hq)
      push_cast at this
      rw [← d₁ q hbq, ← d₂ q hcq, ← m₁ q hbq, ← m₂ q hcq] at this
      linarith
  exact ⟨h, hh, fun x => by rw [← he x, mul_div_cancel₀ _ (hne x)]⟩

end HeegaardFloer.AnalyticDiagram
