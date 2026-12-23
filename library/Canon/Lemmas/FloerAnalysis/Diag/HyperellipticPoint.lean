/-
Points of a hyperelliptic curve given by their weighted coordinates.
-/
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticModel

/-!
# Weighted coordinates on a hyperelliptic curve

The point with given weighted coordinates depends continuously and holomorphically on them.

## Main definitions

* `FloerAnalysis.Diag.Hyperelliptic.point`: the point.

## Main results

* `FloerAnalysis.Diag.Hyperelliptic.continuousOn_point`,
  `FloerAnalysis.Diag.Hyperelliptic.mdifferentiableOn_point`: its dependence on the coordinates.
-/

open Set Topology Filter
open scoped Manifold

noncomputable section

namespace FloerAnalysis.Diag.Hyperelliptic

variable {g : ℕ}

/-- The triple consists of weighted coordinates of a point. -/
def IsWeighted (g : ℕ) (p q Y : ℂ) : Prop :=
  (p ≠ 0 ∨ q ≠ 0) ∧ Y ^ 2 = form g p q

theorem isWeighted_one_zero (g : ℕ) : IsWeighted g 1 0 Complex.I :=
  ⟨Or.inl one_ne_zero, by simp [form]⟩

/-- The point with weighted coordinates. -/
def ofWeighted {p q Y : ℂ} (h : IsWeighted g p q Y) : Curve g :=
  ⟨enc g p q Y, p, q, Y, h.1, h.2, rfl⟩

open Classical in
/-- The point with given weighted coordinates, where there is one. -/
def point (g : ℕ) (p q Y : ℂ) : Curve g :=
  if h : IsWeighted g p q Y then ofWeighted h else ofWeighted (isWeighted_one_zero g)

/-- The ambient point. -/
theorem val_point {p q Y : ℂ} (h : IsWeighted g p q Y) : val (point g p q Y) = enc g p q Y :=
  congrArg val (dif_pos h)

/-- Every point has weighted coordinates. -/
theorem exists_point_eq (r : Curve g) : ∃ p q Y, IsWeighted g p q Y ∧ point g p q Y = r := by
  obtain ⟨p, q, Y, h, hY, hr⟩ := exists_enc r
  exact ⟨p, q, Y, ⟨h, hY⟩, val_injective ((val_point ⟨h, hY⟩).trans hr.symm)⟩

/-- The affine coordinates from the weighted ones. -/
theorem coords_point {p q Y : ℂ} (h : IsWeighted g p q Y) :
    (point g p q Y ∈ piece false ↔ q ≠ 0) ∧ (point g p q Y ∈ piece true ↔ p ≠ 0) ∧
      (q ≠ 0 → coords false (point g p q Y) = (p / q, Y / q ^ (g + 1))) ∧
      (p ≠ 0 → coords true (point g p q Y) = (q / p, Y / p ^ (g + 1))) :=
  coords_of_eq_enc h.1 (val_point h)

/-- Scaling does not move the point. -/
theorem point_mul {l : ℂ} (hl : l ≠ 0) {p q Y : ℂ} (h : IsWeighted g p q Y) :
    IsWeighted g (l * p) (l * q) (l ^ (g + 1) * Y) ∧
      point g (l * p) (l * q) (l ^ (g + 1) * Y) = point g p q Y := by
  have h' : IsWeighted g (l * p) (l * q) (l ^ (g + 1) * Y) := by
    refine ⟨h.1.imp (mul_ne_zero hl) (mul_ne_zero hl), ?_⟩
    rw [form_mul, mul_pow, h.2, ← pow_mul, mul_comm 2]
  exact ⟨h', val_injective (by rw [val_point h', val_point h, enc_mul hl])⟩

/-- Equal points have proportional coordinates. -/
theorem mul_eq_mul_of_point_eq {p q Y p' q' Y' : ℂ} (h : IsWeighted g p q Y)
    (h' : IsWeighted g p' q' Y') (e : point g p q Y = point g p' q' Y') : p * q' = p' * q := by
  obtain ⟨hf, ht, hcf, hct⟩ := coords_point h
  obtain ⟨hf', ht', hcf', hct'⟩ := coords_point h'
  rcases eq_or_ne q 0 with hq | hq
  · have : q' = 0 := by
      by_contra hq'
      exact hf.1 (e ▸ hf'.2 hq') hq
    rw [hq, this, mul_zero, mul_zero]
  · have hq' : q' ≠ 0 := hf'.1 (e ▸ hf.2 hq)
    have := congrArg Prod.fst ((hcf hq).symm.trans ((congrArg _ e).trans (hcf' hq')))
    exact (div_eq_div_iff hq hq').1 this

/-- Over a point of the line the third coordinate determines the point. -/
theorem eq_of_point_eq {p q Y Y' : ℂ} (h : IsWeighted g p q Y) (h' : IsWeighted g p q Y')
    (e : point g p q Y = point g p q Y') : Y = Y' := by
  obtain ⟨-, -, hcf, hct⟩ := coords_point h
  obtain ⟨-, -, hcf', hct'⟩ := coords_point h'
  rcases h.1 with hp | hq
  · have := congrArg Prod.snd ((hct hp).symm.trans ((congrArg _ e).trans (hct' hp)))
    exact (div_left_inj' (pow_ne_zero _ hp)).1 this
  · have := congrArg Prod.snd ((hcf hq).symm.trans ((congrArg _ e).trans (hcf' hq)))
    exact (div_left_inj' (pow_ne_zero _ hq)).1 this

/-- Proportional coordinates give the same points. -/
theorem exists_point_of_mul {l : ℂ} (hl : l ≠ 0) {p q Y : ℂ} (h : IsWeighted g (l * p) (l * q) Y) :
    ∃ Y', IsWeighted g p q Y' ∧ point g p q Y' = point g (l * p) (l * q) Y := by
  have := point_mul (inv_ne_zero hl) h
  rw [inv_mul_cancel_left₀ hl, inv_mul_cancel_left₀ hl] at this
  exact ⟨_, this⟩

instance : Nontrivial (Curve g) := by
  have h : IsWeighted g 1 0 (-Complex.I) :=
    ⟨Or.inl one_ne_zero, by rw [neg_sq]; exact (isWeighted_one_zero g).2⟩
  exact ⟨⟨point g 1 0 Complex.I, point g 1 0 (-Complex.I), fun e => Complex.I_ne_zero
    (self_eq_neg.1 (eq_of_point_eq (isWeighted_one_zero g) h e))⟩⟩

/-- The point depends continuously on its coordinates. -/
theorem continuousWithinAt_point {X : Type*} [TopologicalSpace X] {s : Set X} {p q Y : X → ℂ}
    {x : X} (hx : x ∈ s) (hp : ContinuousWithinAt p s x) (hq : ContinuousWithinAt q s x)
    (hY : ContinuousWithinAt Y s x) (h : ∀ x ∈ s, IsWeighted g (p x) (q x) (Y x)) :
    ContinuousWithinAt (fun x => point g (p x) (q x) (Y x)) s x := by
  refine (IsInducing.subtypeVal (t := carrier g)).continuousWithinAt_iff.2 ?_
  refine ContinuousWithinAt.congr (f := fun x => enc g (p x) (q x) (Y x)) ?_
    (fun y hy => val_point (h y hy)) (val_point (h x hx))
  have hN : Complex.normSq (p x) + Complex.normSq (q x) ≠ 0 := (normSq_add_pos (h x hx).1).ne'
  have hn : ∀ {f : X → ℂ}, ContinuousWithinAt f s x →
      ContinuousWithinAt (fun y => Complex.normSq (f y)) s x := fun hf =>
    Complex.continuous_normSq.continuousAt.comp_continuousWithinAt hf
  have hc := (hn hp).add (hn hq)
  have hcc : ContinuousWithinAt
      (fun y => ((Complex.normSq (p y) + Complex.normSq (q y) : ℝ) : ℂ)) s x :=
    Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hc
  have hNc : ((Complex.normSq (p x) + Complex.normSq (q x) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hN
  have hconj : ∀ {f : X → ℂ}, ContinuousWithinAt f s x →
      ContinuousWithinAt (fun y => (starRingEnd ℂ) (f y)) s x := fun hf =>
    Complex.continuous_conj.continuousAt.comp_continuousWithinAt hf
  exact ((hp.mul (hconj hq)).div hcc hNc).prodMk (((hn hq).div hc hN).prodMk
    (((hn hp).div hc hN).prodMk
      (((hY.mul ((hconj hq).pow _)).div (hcc.pow _) (pow_ne_zero _ hNc)).prodMk
        ((hY.mul ((hconj hp).pow _)).div (hcc.pow _) (pow_ne_zero _ hNc)))))

/-- The point depends continuously on its coordinates. -/
theorem continuousOn_point {X : Type*} [TopologicalSpace X] {s : Set X} {p q Y : X → ℂ}
    (hp : ContinuousOn p s) (hq : ContinuousOn q s) (hY : ContinuousOn Y s)
    (h : ∀ x ∈ s, IsWeighted g (p x) (q x) (Y x)) :
    ContinuousOn (fun x => point g (p x) (q x) (Y x)) s := fun x hx =>
  continuousWithinAt_point hx (hp x hx) (hq x hx) (hY x hx) h

/-- The point depends holomorphically on its coordinates. -/
theorem mdifferentiableOn_point {U : Set ℂ} (hU : IsOpen U) {p q Y : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p U) (hq : DifferentiableOn ℂ q U) (hY : DifferentiableOn ℂ Y U)
    (h : ∀ z ∈ U, IsWeighted g (p z) (q z) (Y z)) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z => point g (p z) (q z) (Y z)) U := by
  have hc := continuousOn_point (g := g) hp.continuousOn hq.continuousOn hY.continuousOn h
  intro z hz
  have hcz := hc.continuousAt (hU.mem_nhds hz)
  refine MDifferentiableAt.mdifferentiableWithinAt ?_
  set e := chartAt ℂ (point g (p z) (q z) (Y z))
  obtain ⟨k, hsub, hek, -⟩ : IsCompatibleChart e :=
    chart_mem_atlas ℂ (point g (p z) (q z) (Y z))
  have hs : ∀ᶠ w in 𝓝 z, w ∈ U ∧ point g (p w) (q w) (Y w) ∈ e.source :=
    (hU.eventually_mem hz).and (hcz (e.open_source.mem_nhds (mem_chart_source ℂ _)))
  have hd : DifferentiableAt ℂ (fun w => coords k (point g (p w) (q w) (Y w))) z := by
    have hpz := hp.differentiableAt (hU.mem_nhds hz)
    have hqz := hq.differentiableAt (hU.mem_nhds hz)
    have hYz := hY.differentiableAt (hU.mem_nhds hz)
    have hzk := hsub hs.self_of_nhds.2
    cases k
    · have h0 : q z ≠ 0 := (coords_point (h z hz)).1.1 hzk
      refine ((hpz.div hqz h0).prodMk
        (hYz.div (hqz.pow (g + 1)) (pow_ne_zero _ h0))).congr_of_eventuallyEq ?_
      filter_upwards [hs] with w hw
      exact (coords_point (h w hw.1)).2.2.1 ((coords_point (h w hw.1)).1.1 (hsub hw.2))
    · have h0 : p z ≠ 0 := (coords_point (h z hz)).2.1.1 hzk
      refine ((hqz.div hpz h0).prodMk
        (hYz.div (hpz.pow (g + 1)) (pow_ne_zero _ h0))).congr_of_eventuallyEq ?_
      filter_upwards [hs] with w hw
      exact (coords_point (h w hw.1)).2.2.2 ((coords_point (h w hw.1)).2.1.1 (hsub hw.2))
  have hd' : DifferentiableAt ℂ (fun w => e (point g (p w) (q w) (Y w))) z := by
    rcases hek with he | he
    · refine hd.fst.congr_of_eventuallyEq ?_
      filter_upwards [hs] with w hw using he _ hw.2
    · refine hd.snd.congr_of_eventuallyEq ?_
      filter_upwards [hs] with w hw using he _ hw.2
  refine (mdifferentiableAt_iff_target ..).2 ⟨hcz, ?_⟩
  exact hd'.mdifferentiableAt

end FloerAnalysis.Diag.Hyperelliptic

end
