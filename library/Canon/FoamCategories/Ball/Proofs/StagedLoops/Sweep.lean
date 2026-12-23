/-
The sweep of the arc over the rest as a carried step.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Chain
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Levels
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Loop
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Regular
import Canon.FoamCategories.Ball.Proofs.StagedLoops.SweptRegular

/-!
# The sweep of the arc

On one side the arc is swept through the affine positions in the order of their levels.  Between
special levels the positions are regular; at a special level a step near it is carried.  So the
whole sweep is carried between fixed marks at the double points of the rest and tracked points on
the rest, the tracked points stepping aside at their own levels.

## Main results

* `FloerLinks.Sweep.IsSweepRest.isCarriedBetween_side`: **the sweep on one side.**
-/

noncomputable section

open FoamCat FoamCat.DrawingCode Knot Set Filter
open FloerLinks.SphereLoops
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ} {α P : Type*}

/-- The rest meets the graph of the affine position of one level in the points of that level. -/
theorem restGap_sideLine_eq_zero_iff {M : Link (𝓡 3) Space n} {c σ t : ℝ} (hc : c ≠ 0)
    (hσ : σ = 1 ∨ σ = -1) {j : Fin n} {θ : ℝ} :
    restGap M (sideLine c σ t) j θ = 0 ↔ level M c σ j θ = t := by
  have e : restGap M (sideLine c σ t) j θ = σ / c * (t - level M c σ j θ) := by
    simp only [restGap, sideLine, level]
    rcases hσ with rfl | rfl <;> field_simp <;> ring
  have hne : σ / c ≠ 0 := div_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) hc
  rw [e, mul_eq_zero, or_iff_right hne, sub_eq_zero, eq_comm]

/-- Marks at double points of the rest and tracked points on the rest that are not double. -/
def IsRestPlaces (M : Link (𝓡 3) Space n) (i : Fin n) (a b : ℝ) (A : α → Fin n × ℝ)
    (T : P → Fin n × ℝ) : Prop :=
  (∀ x, OffArc i a b (A x).1 (A x).2 ∧ IsDouble M (M (A x).1 (A x).2)) ∧
    ∀ p, OffArc i a b (T p).1 (T p).2 ∧ ¬ IsDouble M (M (T p).1 (T p).2)

namespace IsSweepRest

variable {L M : Link (𝓡 3) Space n} {i : Fin n} {a b : ℝ} {ρ : ℝ → ℝ} {c θ₁ θ₂ : ℝ}
  (h : IsSweepRest L M i a b ρ c θ₁ θ₂) {σ : ℝ}

include h

/-- Tracked points moved along the rest past no double point run free. -/
theorem runsFree {s : ℝ} {r : ℝ → ℝ} {Qv : Link (𝓡 3) Space n}
    (hQ : ∀ j θ, Qv j θ = sweptCurve M i ρ s r j θ) {A : α → Fin n × ℝ}
    (hA : ∀ x, OffArc i a b (A x).1 (A x).2 ∧ IsDouble M (M (A x).1 (A x).2))
    {T T' : P → Fin n × ℝ} (hcomp : ∀ p, (T' p).1 = (T p).1)
    (hrun : ∀ p, ∀ u ∈ uIcc (T p).2 (T' p).2,
      OffArc i a b (T p).1 u ∧ ¬ IsDouble M (M (T p).1 u))
    (hT : ∀ p, ¬ IsDouble Qv (Qv (T p).1 (T p).2))
    (hT' : ∀ p, ¬ IsDouble Qv (Qv (T p).1 (T' p).2)) : RunsFree Qv A T T' := by
  refine fun p => ⟨hcomp p, hT p, hT' p, fun u hu x e => ?_⟩
  obtain ⟨hoff, hfree⟩ := hrun p u hu
  rw [h.swept_off hQ (hA x).1, h.swept_off hQ hoff] at e
  refine hfree ?_
  by_cases he : M (A x).1 (A x).2 = M (T p).1 u
  · exact he ▸ (hA x).2
  · exact ⟨mem_iUnion.2 ⟨_, u, rfl⟩, _, mem_iUnion.2 ⟨_, _, rfl⟩, he, e⟩

/-- **A regular stretch of positions** between constant places. -/
theorem isCarriedBetween_stretch (hN : 2 ≤ N) {Q : ℝ → Link (𝓡 3) Space n}
    (hQ : Link.IsLinkFamily Q) {x y : ℝ} (hxy : x ≤ y) {s : ℝ → ℝ} {r : ℝ → ℝ → ℝ}
    (hQeq : ∀ u j θ, Q u j θ = sweptCurve M i ρ (s u) (r u) j θ)
    (hreg : ∀ u ∈ Icc x y, IsRegularSweep M i a b θ₁ θ₂ (r u))
    {A : α → Fin n × ℝ} {T : P → Fin n × ℝ} (hAT : IsRestPlaces M i a b A T)
    (hgap : ∀ u ∈ Icc x y, ∀ p, restGap M (r u) (T p).1 (T p).2 ≠ 0) :
    IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y))
      A A T T :=
  isCarriedBetween_of_regular hN hQ hxy (fun u hu => h.exists_projection (hQeq u) (hreg u hu))
    (A := fun e => (A e).1) (μ := fun e _ => (A e).2) (fun _ => continuousOn_const)
    (fun u _ e => h.isDouble_swept (hQeq u) (hAT.1 e).1 (hAT.1 e).2)
    (C := fun p => (T p).1) (τ := fun p _ => (T p).2) (fun _ => continuousOn_const)
    fun u hu p => h.not_isDouble_swept (hQeq u) (hAT.2 p).1 (hAT.2 p).2 (hgap u hu p)

variable (hN : 2 ≤ N) (hσ : σ = 1 ∨ σ = -1) [Finite P] {A : α → Fin n × ℝ}

section Lines

variable
  {Q : ℝ → Link (𝓡 3) Space n} (hQ : Link.IsLinkFamily Q)
  (hQeq : ∀ t j θ, Q t j θ = sweptCurve M i ρ σ (sideLine c σ t) j θ)
  (hstep : ∀ {T : P → Fin n × ℝ}, IsRestPlaces M i a b A T → ∀ t₀,
    (t₀ = M i θ₁ 0 ∨ t₀ = M i θ₂ 0 ∨ ∃ j θ, OffArc i a b j θ ∧
      (deriv (level M c σ j) θ = 0 ∨ IsDouble M (M j θ)) ∧ level M c σ j θ = t₀) →
    (∀ p, level M c σ (T p).1 (T p).2 ≠ t₀) →
    ∃ δ > 0, ∀ t t', t₀ - δ < t → t < t₀ → t₀ < t' → t' < t₀ + δ →
      IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q t = Q t) (rfl : Q t' = Q t'))
        A A T T)

include hN hσ hQeq hstep

/-- **The affine positions are carried** between levels that are not special. -/
theorem isCarriedBetween_lines {x y : ℝ} (hxy : x ≤ y) {T : P → Fin n × ℝ}
    (hAT : IsRestPlaces M i a b A T)
    (hends : ∀ t, t = x ∨ t = y → t ≠ M i θ₁ 0 ∧ t ≠ M i θ₂ 0 ∧
      (∀ j θ, OffArc i a b j θ → (deriv (level M c σ j) θ = 0 ∨ IsDouble M (M j θ)) →
        level M c σ j θ ≠ t) ∧ ∀ p, level M c σ (T p).1 (T p).2 ≠ t) :
    IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y))
      A A T T := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨S, hS⟩ := h.exists_specialLevels hσ
  -- the exceptional levels that occur
  set E : Finset ℝ := ({M i θ₁ 0, M i θ₂ 0} ∪ S.filter (fun t => ∃ j θ, OffArc i a b j θ ∧
    (deriv (level M c σ j) θ = 0 ∨ IsDouble M (M j θ)) ∧ level M c σ j θ = t)) ∪
    Finset.univ.image fun p => level M c σ (T p).1 (T p).2 with hE
  have hEoff : ∀ t, t ∉ E ↔ t ≠ M i θ₁ 0 ∧ t ≠ M i θ₂ 0 ∧
      (∀ j θ, OffArc i a b j θ → (deriv (level M c σ j) θ = 0 ∨ IsDouble M (M j θ)) →
        level M c σ j θ ≠ t) ∧ ∀ p, level M c σ (T p).1 (T p).2 ≠ t := by
    intro t
    simp only [hE, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists, not_and]
    constructor
    · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
      exact ⟨h₁, h₂, fun j θ hoff hs e => h₃ (e ▸ hS j θ hoff hs) j θ hoff hs e, h₄⟩
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      exact ⟨⟨⟨h₁, h₂⟩, fun _ j θ hoff hs e => h₃ j θ hoff hs e⟩, h₄⟩
  have hline' : ∀ t, t ∉ E → IsRegularSweep M i a b θ₁ θ₂ (sideLine c σ t) := fun t ht =>
    h.isRegularSweep_sideLine hσ ((hEoff t).1 ht).1 ((hEoff t).1 ht).2.1 fun j θ hoff e =>
      not_or.1 fun hs => ((hEoff t).1 ht).2.2.1 j θ hoff hs e
  refine isCarriedBetween_of_forall_near hQ hxy E ((hEoff x).2 (hends x (.inl rfl)))
    ((hEoff y).2 (hends y (.inr rfl))) (M := fun _ => A) (τ := fun _ => T)
    (fun u _ hu => h.exists_projection (hQeq u) (hline' u hu))
    (fun u _ _ e => h.isDouble_swept (hQeq u) (hAT.1 e).1 (hAT.1 e).2)
    (fun u _ hu p => h.not_isDouble_swept (hQeq u) (hAT.2 p).1 (hAT.2 p).2
      (fun e => ((hEoff u).1 hu).2.2.2 p ((restGap_sideLine_eq_zero_iff h.pos.ne' hσ).1 e)))
    fun u₀ _ => ?_
  -- points aside, none of them of the level of the time
  have haside : ∀ p, ∃ v, level M c σ (T p).1 v ≠ u₀ ∧
      ∀ r ∈ uIcc (T p).2 v, OffArc i a b (T p).1 r ∧ ¬ IsDouble M (M (T p).1 r) := fun p => by
    obtain ⟨v, -, hv, hrun⟩ := h.exists_level_notMem hσ (hAT.2 p).1 (hAT.2 p).2 {u₀} one_pos
    exact ⟨v, by simpa using hv, hrun⟩
  choose v hv hrun using haside
  set T' : P → Fin n × ℝ := fun p => ((T p).1, v p)
  have hAT' : IsRestPlaces M i a b A T' :=
    ⟨hAT.1, fun p => hrun p (v p) right_mem_uIcc⟩
  have hev : ∀ᶠ t in 𝓝 u₀, (∀ p, level M c σ (T' p).1 (T' p).2 ≠ t) ∧ ∀ e ∈ E, e ≠ u₀ → e ≠ t :=
    (eventually_all.2 fun p =>
      (isOpen_ne.eventually_mem (hv p).symm).mono fun _ ht => Ne.symm ht).and
      ((Finset.eventually_all E).2 fun e he => by
        by_cases h' : e = u₀
        · exact Eventually.of_forall fun _ hne => absurd h' hne
        · exact (isOpen_ne.eventually_mem (Ne.symm h')).mono fun _ ht _ => Ne.symm ht)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hfreeT : ∀ t, t ∉ E → |t - u₀| < δ₀ → RunsFree (Q t) A T T' := fun t htE ht =>
    h.runsFree (hQeq t) hAT.1 (fun _ => rfl) hrun
      (fun p => h.not_isDouble_swept (hQeq t) (hAT.2 p).1 (hAT.2 p).2 fun e =>
        ((hEoff t).1 htE).2.2.2 p ((restGap_sideLine_eq_zero_iff h.pos.ne' hσ).1 e))
      fun p => h.not_isDouble_swept (hQeq t) (hAT'.2 p).1 (hAT'.2 p).2 fun e =>
        (hball (by rwa [Real.dist_eq])).1 p ((restGap_sideLine_eq_zero_iff h.pos.ne' hσ).1 e)
  -- the step with the points aside
  obtain ⟨δ, hδ, hsteps⟩ : ∃ δ > 0, δ ≤ δ₀ ∧ ∀ x' y', x' ∉ E → y' ∉ E → u₀ - δ < x' → x' ≤ u₀ →
      u₀ ≤ y' → y' < u₀ + δ → IsCarriedBetween N k
        (Link.Isotopy.alongTo hQ (rfl : Q x' = Q x') (rfl : Q y' = Q y')) A A T' T' := by
    by_cases hsp : u₀ = M i θ₁ 0 ∨ u₀ = M i θ₂ 0 ∨ ∃ j θ, OffArc i a b j θ ∧
        (deriv (level M c σ j) θ = 0 ∨ IsDouble M (M j θ)) ∧ level M c σ j θ = u₀
    · have huE : u₀ ∈ E := by
        by_contra hu
        obtain ⟨h₁, h₂, h₃, -⟩ := (hEoff u₀).1 hu
        rcases hsp with e | e | ⟨j, θ, hoff, hs, e⟩
        exacts [h₁ e, h₂ e, h₃ j θ hoff hs e]
      obtain ⟨δ₁, hδ₁, hs⟩ := hstep hAT' u₀ hsp hv
      refine ⟨min δ₁ δ₀, lt_min hδ₁ hδ₀, min_le_right _ _, fun x' y' hx' hy' h₁ h₂ h₃ h₄ =>
        hs x' y' (by linarith [min_le_left δ₁ δ₀])
          (lt_of_le_of_ne h₂ fun e => hx' (e ▸ huE))
          (lt_of_le_of_ne h₃ fun e => hy' (e ▸ huE)) (by linarith [min_le_left δ₁ δ₀])⟩
    · push Not at hsp
      refine ⟨δ₀, hδ₀, le_rfl, fun x' y' _ _ h₁ h₂ h₃ h₄ => ?_⟩
      have hnear : ∀ t ∈ Icc x' y', |t - u₀| < δ₀ := fun t ht =>
        abs_sub_lt_iff.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine h.isCarriedBetween_stretch hN hQ (h₂.trans h₃) hQeq
        (fun t ht => ?_) hAT' fun t ht p e =>
          (hball (by rw [Real.dist_eq]; exact hnear t ht)).1 p
            ((restGap_sideLine_eq_zero_iff h.pos.ne' hσ).1 e)
      have hne := (hball (show dist t u₀ < δ₀ by rw [Real.dist_eq]; exact hnear t ht)).2
      have key : ∀ e, e ∈ E → e ≠ u₀ → t ≠ e := fun e he he' => (hne e he he').symm
      refine h.isRegularSweep_sideLine hσ (key _ (by simp [hE]) fun e => hsp.1 e.symm)
        (key _ (by simp [hE]) fun e => hsp.2.1 e.symm) fun j θ hoff e => not_or.1 fun hs => ?_
      refine key t ?_ (fun e' => hsp.2.2 j θ hoff hs (e.trans e')) rfl
      simp only [hE, Finset.mem_union, Finset.mem_filter]
      exact .inl (.inr ⟨e ▸ hS j θ hoff hs, j, θ, hoff, hs, e⟩)
  refine ⟨δ, hδ, fun x' _ y' _ hx' hy' h₁ h₂ h₃ h₄ => ?_⟩
  exact (hsteps.2 x' y' hx' hy' h₁ h₂ h₃ h₄).slide
    (hfreeT x' hx' (abs_sub_lt_iff.2 ⟨by linarith, by linarith [hsteps.1]⟩))
    (hfreeT y' hy' (abs_sub_lt_iff.2 ⟨by linarith [hsteps.1], by linarith⟩))

end Lines

omit [Finite P] in
/-- **A straight piece of large positions** is carried. -/
theorem isCarriedBetween_large (hN : 2 ≤ N) {QV : ℝ × ℝ → Link (𝓡 3) Space n}
    (hQV : Link.IsLinkFamily QV) {s : ℝ}
    (hQVeq : ∀ v j θ, QV v j θ = sweptCurve M i ρ s (fun z => v.1 + v.2 * z) j θ)
    {v v' : ℝ × ℝ} (hlarge : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z,
      z ∈ Icc (M i θ₂ 0) (M i θ₁ 0) ∨ |z| ≤ 1 →
        1 / 4 < |((1 - u) * v.1 + u * v'.1) + ((1 - u) * v.2 + u * v'.2) * z|)
    {T : P → Fin n × ℝ} (hAT : IsRestPlaces M i a b A T) :
    IsCarriedBetween N k (Link.Isotopy.alongTo hQV (rfl : QV v = QV v) (rfl : QV v' = QV v'))
      A A T T := by
  set w : ℝ → ℝ × ℝ := fun u => ((1 - u) * v.1 + u * v'.1, (1 - u) * v.2 + u * v'.2)
  have hw : ContDiff ℝ ∞ w := by fun_prop
  have hw0 : w 0 = v := by simp [w]
  have hw1 : w 1 = v' := by simp [w]
  suffices hkey : ∀ x y, w 0 = x → w 1 = y → IsCarriedBetween N k
      (Link.Isotopy.alongTo hQV (rfl : QV x = QV x) (rfl : QV y = QV y)) A A T T from
    hkey v v' hw0 hw1
  rintro x y rfl rfl a' b' m m' π π' ha hb
  refine (h.isCarriedBetween_stretch hN (Link.IsLinkFamily.comp hQV hw)
    zero_le_one (fun u => hQVeq (w u))
    (fun u hu => h.isRegularSweep_of_far (by fun_prop) fun z hz =>
      hlarge u hu z (.inl hz)) hAT (fun u hu p e => ?_) ha hb).of_isIsotopic
      (isIsotopic_comp_alongTo hQV hw rfl rfl)
  have h0 := h.abs_coord_le_one (hAT.2 p).1 0
  have h1 := h.abs_coord_le_one (hAT.2 p).1 1
  have hl := hlarge u hu _ (.inr h0)
  rw [restGap, sub_eq_zero] at e
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
  simp only [w] at h1
  linarith

include hN hσ in
/-- **The sweep on one side** is carried, from the constant position of one sign to that of the
other. -/
theorem isCarriedBetween_side {QV : ℝ × ℝ → Link (𝓡 3) Space n} (hQV : Link.IsLinkFamily QV)
    (hQVeq : ∀ v j θ, QV v j θ = sweptCurve M i ρ σ (fun z => v.1 + v.2 * z) j θ)
    (hstep : ∀ {Q : ℝ → Link (𝓡 3) Space n} (hQ : Link.IsLinkFamily Q),
      (∀ t j θ, Q t j θ = sweptCurve M i ρ σ (sideLine c σ t) j θ) →
      ∀ {T : P → Fin n × ℝ}, IsRestPlaces M i a b A T → ∀ t₀,
      (t₀ = M i θ₁ 0 ∨ t₀ = M i θ₂ 0 ∨ ∃ j θ, OffArc i a b j θ ∧
        (deriv (level M c σ j) θ = 0 ∨ IsDouble M (M j θ)) ∧ level M c σ j θ = t₀) →
      (∀ p, level M c σ (T p).1 (T p).2 ≠ t₀) →
      ∃ δ > 0, ∀ t t', t₀ - δ < t → t < t₀ → t₀ < t' → t' < t₀ + δ →
        IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q t = Q t) (rfl : Q t' = Q t'))
          A A T T)
    {T : P → Fin n × ℝ} (hAT : IsRestPlaces M i a b A T) :
    IsCarriedBetween N k
      (Link.Isotopy.alongTo hQV (rfl : QV (σ, 0) = QV (σ, 0)) (rfl : QV (-σ, 0) = QV (-σ, 0)))
      A A T T := by
  set B : ℝ := |M i θ₁ 0| + |M i θ₂ 0| + 5 with hB
  set l : ℝ → ℝ × ℝ := fun t => (-(σ * t) / (4 * c), σ / (4 * c))
  have hl : ContDiff ℝ ∞ l := by fun_prop
  have hlQ : ∀ t j θ, QV (l t) j θ = sweptCurve M i ρ σ (sideLine c σ t) j θ := fun t j θ => by
    rw [hQVeq, show (fun z => (l t).1 + (l t).2 * z) = sideLine c σ t from funext fun z => by
      simp only [l, sideLine]
      ring]
  have hc := h.pos
  have hc2 := h.le_half
  have hlevel : ∀ j θ, OffArc i a b j θ → |level M c σ j θ| < B := fun j θ hoff => by
    have h0 := abs_le.1 (h.abs_coord_le_one hoff 0)
    have h1 := abs_le.1 (h.abs_coord_le_one hoff 1)
    rw [abs_lt, hB, level]
    constructor <;> rcases hσ with rfl | rfl <;>
      nlinarith [abs_nonneg (M i θ₁ 0), abs_nonneg (M i θ₂ 0)]
  have hBpos : 0 < B := by positivity
  have hturn : |M i θ₁ 0| < B ∧ |M i θ₂ 0| < B :=
    ⟨by linarith [abs_nonneg (M i θ₂ 0)], by linarith [abs_nonneg (M i θ₁ 0)]⟩
  have hends : ∀ t, t = -B ∨ t = B → t ≠ M i θ₁ 0 ∧ t ≠ M i θ₂ 0 ∧
      (∀ j θ, OffArc i a b j θ → (deriv (level M c σ j) θ = 0 ∨ IsDouble M (M j θ)) →
        level M c σ j θ ≠ t) ∧ ∀ p, level M c σ (T p).1 (T p).2 ≠ t := by
    intro t ht
    have habs : ∀ x, |x| < B → x ≠ t := fun x hx e => by
      rcases ht with rfl | rfl <;> simp [e, abs_of_pos hBpos] at hx
    exact ⟨(habs _ hturn.1).symm, (habs _ hturn.2).symm,
      fun j θ hoff _ => habs _ (hlevel j θ hoff), fun p => habs _ (hlevel _ _ (hAT.2 p).1)⟩
  -- the bound on the far pieces
  have hfar : ∀ z, z ∈ Icc (M i θ₂ 0) (M i θ₁ 0) ∨ |z| ≤ 1 → |z| ≤ B - 4 := by
    rintro z (hz | hz)
    · rw [abs_le, hB]
      constructor <;> linarith [hz.1, hz.2, le_abs_self (M i θ₁ 0), neg_abs_le (M i θ₂ 0),
        abs_nonneg (M i θ₁ 0), abs_nonneg (M i θ₂ 0)]
    · linarith [abs_nonneg (M i θ₁ 0), abs_nonneg (M i θ₂ 0)]
  have hbound : ∀ (τ e u z : ℝ), (τ = 1 ∨ τ = -1) → u ∈ Icc (0 : ℝ) 1 → 1 ≤ e →
      1 / 4 < |τ * ((1 - u) + u * e)| := fun τ e u z hτ hu he => by
    have : (1 : ℝ) ≤ (1 - u) + u * e := by nlinarith [hu.1]
    rw [abs_mul, abs_of_pos (by linarith : 0 < (1 - u) + u * e)]
    rcases hτ with rfl | rfl <;> norm_num <;> linarith
  have hquot : ∀ z, |z| ≤ B - 4 → 1 ≤ (B + z) / (4 * c) ∧ 1 ≤ (B - z) / (4 * c) := fun z hz => by
    have := abs_le.1 hz
    constructor <;> rw [le_div_iff₀ (by linarith)] <;> linarith
  have h₁ := h.isCarriedBetween_large  (A := A) (T := T) hN (k := k) hQV hQVeq
    (v := (σ, 0)) (v' := l (-B)) (fun u hu z hz => by
      have hb := hbound σ ((B + z) / (4 * c)) u z hσ hu (hquot z (hfar z hz)).1
      convert hb using 2
      simp only [l]
      ring) hAT
  have h₂ := h.isCarriedBetween_lines  hN hσ
    (Link.IsLinkFamily.comp hQV hl) (fun t => hlQ t)
    (hstep (Link.IsLinkFamily.comp hQV hl) (fun t => hlQ t)) (neg_le_self hBpos.le) hAT hends
  have h₃ := h.isCarriedBetween_large  (A := A) (T := T) hN (k := k) hQV hQVeq
    (v := l B) (v' := (-σ, 0)) (fun u hu z hz => by
      have hb := hbound (-σ) ((B - z) / (4 * c)) (1 - u) z
        (by rcases hσ with rfl | rfl <;> norm_num) ⟨by linarith [hu.2], by linarith [hu.1]⟩
        (hquot z (hfar z hz)).2
      convert hb using 2
      simp only [l]
      ring) hAT
  have h₂' : IsCarriedBetween N k
      (Link.Isotopy.alongTo hQV (rfl : QV (l (-B)) = _) (rfl : QV (l B) = _)) A A T T :=
    fun _ _ _ _ _ _ ha hb => (h₂ ha hb).of_isIsotopic (isIsotopic_comp_alongTo hQV hl rfl rfl)
  have hex : ∀ t, t = -B ∨ t = B → ∃ (b' : SameLink.Drawing (QV (l t)))
      (m : α → Fin b'.diagram.numCrossings) (π : P → b'.diagram.Piece),
      IsPlacedAt b' m π A T := fun t ht => by
    obtain ⟨e₁, e₂, e₃, e₄⟩ := hends t ht
    exact exists_drawing_isPlacedAt (h.exists_projection (hlQ t)
      (h.isRegularSweep_sideLine hσ e₁ e₂ fun j θ hoff e => not_or.1 fun hs => e₃ j θ hoff hs e))
      (fun e => h.isDouble_swept (hlQ t) (hAT.1 e).1 (hAT.1 e).2)
      fun p => h.not_isDouble_swept (hlQ t) (hAT.2 p).1 (hAT.2 p).2
        (fun e => e₄ p ((restGap_sideLine_eq_zero_iff hc.ne' hσ).1 e))
  exact (h₁.alongTo_trans hQV h₂' (hex _ (.inl rfl))).alongTo_trans hQV h₃ (hex _ (.inr rfl))

end IsSweepRest

end FloerLinks.Sweep
