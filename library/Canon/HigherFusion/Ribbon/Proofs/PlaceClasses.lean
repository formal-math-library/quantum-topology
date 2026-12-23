import Canon.HigherFusion.Ribbon.Proofs.Sweeps
import Canon.HigherFusion.Ribbon.Proofs.EndsIdentity
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.Analysis.SmoothWave

/-!
# The classes between places of a family of tangles

A place of a family is a point of its simplex and one of its intervals of heights; the family has
a configuration there.  Between two places, the second in the same or a later interval, the family
is read along the sweep that first moves the point and then climbs.  The classes so read compose,
the class from a place to itself is the identity, and both operators carry them to such classes.

## Main definitions

* `HigherFusion.Ribbon.placeSweep`: the sweep between two places.
* `HigherFusion.Ribbon.JoinsPlaces`: the class between two places.

## Main results

* `HigherFusion.Ribbon.JoinsPlaces.comp`: the classes compose.
* `HigherFusion.Ribbon.JoinsPlaces.eq_strands`, `HigherFusion.Ribbon.JoinsPlaces.of_spatial`,
  `HigherFusion.Ribbon.JoinsPlaces.of_reindex`.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

open HigherBord TangleB

variable {k k' : Fin 3 → ℕ} {l m : ℕ}

/-- The time `α t - β`, with coefficients that may vary with the parameter. -/
def lineTime (α β : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  α z.1 * z.2 - β z.1

/-- Times that grow, are below zero before the first quarter and above one after the last. -/
structure IsWindow (α β : ℝ → ℝ) : Prop where
  smooth₁ : ContDiff ℝ ∞ α
  smooth₂ : ContDiff ℝ ∞ β
  pos : ∀ u, 0 < α u
  before : ∀ u, α u / 4 - β u ≤ 0
  after : ∀ u, 1 ≤ 3 * α u / 4 - β u

/-- The smooth step in a window. -/
def step (α β : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (lineTime α β z)

namespace IsWindow

variable {α β : ℝ → ℝ} (h : IsWindow α β)
include h

/-- A step is smooth and its rate is that of the smooth transition times the rate of the time. -/
theorem smooth_step : ContDiff ℝ ∞ (step α β) ∧ ∀ z : ℝ × ℝ, fderiv ℝ (step α β) z (0, 1) =
    deriv Real.smoothTransition (lineTime α β z) * α z.1 := by
  have hl : ContDiff ℝ ∞ (lineTime α β) :=
    ((h.smooth₁.comp contDiff_fst).mul contDiff_snd).sub (h.smooth₂.comp contDiff_fst)
  refine ⟨Real.smoothTransition.contDiff.comp hl, fun z => ?_⟩
  have h1 := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (lineTime α β z)).hasDerivAt.comp_hasFDerivAt z (hl.differentiable (by simp) z).hasFDerivAt
  have h2 : fderiv ℝ (lineTime α β) z (0, 1) = α z.1 := by
    have hc := (hl.differentiable (by simp) (z.1, z.2)).hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
    exact hc.unique (by simpa [lineTime, comp_def] using
      (((hasDerivAt_id z.2).const_mul (α z.1)).sub_const (β z.1)))
  rw [show step α β = Real.smoothTransition ∘ lineTime α β from rfl, h1.fderiv]
  simp [h2]

/-- Outside the window the step stands still at zero or one. -/
theorem step_before {u t : ℝ} (ht : t ≤ 1 / 4) :
    lineTime α β (u, t) ≤ 0 ∧ step α β (u, t) = 0 := by
  have e : lineTime α β (u, t) ≤ 0 := by
    have := h.before u
    have := mul_le_mul_of_nonneg_left ht (h.pos u).le
    simp only [lineTime] at *
    linarith
  exact ⟨e, Real.smoothTransition.zero_of_nonpos e⟩

/-- Outside the window the step stands still at zero or one. -/
theorem step_after {u t : ℝ} (ht : 3 / 4 ≤ t) :
    1 ≤ lineTime α β (u, t) ∧ step α β (u, t) = 1 := by
  have e : 1 ≤ lineTime α β (u, t) := by
    have := h.after u
    have := mul_le_mul_of_nonneg_left ht (h.pos u).le
    simp only [lineTime] at *
    linarith
  exact ⟨e, Real.smoothTransition.one_of_one_le e⟩

/-- A step stands still where its time is not between zero and one. -/
theorem step_still {z : ℝ × ℝ} (hz : lineTime α β z ≤ 0 ∨ 1 ≤ lineTime α β z) :
    fderiv ℝ (step α β) z (0, 1) = 0 := by
  rw [h.smooth_step.2]
  rcases hz with hz | hz
  · rw [Real.deriv_smoothTransition_of_nonpos hz, zero_mul]
  · rw [Real.deriv_smoothTransition_of_one_le hz, zero_mul]

end IsWindow

/-- The point reached from `p` by the shares `a` of the way from `p` to `q` and `b` of that from
`q` to `r`. -/
def wayPoint (p q r : ExtSimplex l) (a b : ℝ) : ExtSimplex l :=
  ⟨p.1 + a • (q.1 - p.1) + b • (r.1 - q.1), by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, p.2, q.2, r.2]⟩

/-- Pushing keeps the shares. -/
theorem map_wayPoint (f : Fin (m + 1) → Fin (l + 1)) (p q r : ExtSimplex m) (a b : ℝ) :
    ExtSimplex.map f (wayPoint p q r a b) =
      wayPoint (ExtSimplex.map f p) (ExtSimplex.map f q) (ExtSimplex.map f r) a b :=
  ExtSimplex.ext (by simp [wayPoint, ExtSimplex.map_val])

/-- The sweep between two places: it moves the point and then climbs. -/
def placeSweep (I : ∀ i, IntSimplex (k i) l) (p q : ExtSimplex l) (i j : Fin (k 2 + 1)) :
    PathChart l :=
  sweep I ![i, j, j]
    (fun z => wayPoint p q q (step (fun _ => 8) (fun _ => 5 / 2) z) 0)
    fun _ => step (fun _ => 8) fun _ => 9 / 2

/-- Two moves, the second shared between the times of two steps, and two climbs. -/
theorem isSweep_phases {n : ℕ} {i : Fin 3 → Fin n} (hi : i 0 ≤ i 1 ∧ i 1 ≤ i 2)
    {p q r : ExtSimplex l}
    {α β₀ β₁ : ℝ → ℝ} {γ : Fin 2 → ℝ → ℝ} {w : ℝ → ℝ} (h₀ : IsWindow α β₀) (h₁ : IsWindow α β₁)
    (hc : ∀ j, IsWindow α (γ j)) (hw : ContDiff ℝ ∞ w) (hγ : ∀ u, γ 0 u ≤ γ 1 u)
    (hsep : ∀ j u, β₀ u + 1 ≤ γ j u ∧ (γ j u + 1 ≤ β₁ u ∨ β₁ u + 1 ≤ γ j u)) :
    IsSweep i (fun z => wayPoint p q r (step α β₀ z)
      ((1 - w z.1) * step α β₁ z + w z.1 * step α β₀ z)) fun j => step α (γ j) := by
  set B : ℝ × ℝ → ℝ := fun z => (1 - w z.1) * step α β₁ z + w z.1 * step α β₀ z
  have hB : ContDiff ℝ ∞ B := ((contDiff_const.sub (hw.comp contDiff_fst)).mul h₁.smooth_step.1).add
    ((hw.comp contDiff_fst).mul h₀.smooth_step.1)
  have hρ : ContDiff ℝ ∞ fun z => p.1 + step α β₀ z • (q.1 - p.1) + B z • (r.1 - q.1) :=
    (contDiff_const.add (h₀.smooth_step.1.smul contDiff_const)).add (hB.smul contDiff_const)
  refine
    { mono := hi
      smooth_point := hρ
      smooth := fun j => (hc j).smooth_step.1
      deriv_nonneg := fun j z => by
        rw [(hc j).smooth_step.2]
        exact mul_nonneg (Real.deriv_smoothTransition_nonneg _) ((hc j).pos _).le
      flat := fun j z hz => ?_
      mem := fun j z => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      second_le := fun z => Real.smoothTransition.monotone (by
        simp only [lineTime]
        linarith [hγ z.1])
      moves := fun j z hz => ?_
      bottom := fun u t ht => ?_
      top := fun u t ht => ?_ }
  · rw [(hc j).smooth_step.2, mul_eq_zero, or_iff_left ((hc j).pos _).ne'] at hz
    by_contra hne
    rw [not_or] at hne
    refine (Real.deriv_smoothTransition_pos ?_ ?_).ne' hz <;> by_contra h
    · exact hne.1 (Real.smoothTransition.zero_of_nonpos (not_lt.1 h))
    · exact hne.2 (Real.smoothTransition.one_of_one_le (not_lt.1 h))
  · have hin : 0 < lineTime α (γ j) z ∧ lineTime α (γ j) z < 1 := by
      constructor <;> by_contra h
      · exact hz ((hc j).step_still (.inl (not_lt.1 h)))
      · exact hz ((hc j).step_still (.inr (not_lt.1 h)))
    simp only [lineTime] at hin
    obtain ⟨s₀, s₁⟩ := hsep j z.1
    have e₀ := h₀.step_still (z := z) (.inr (by simp only [lineTime]; linarith [hin.1]))
    have e₁ := h₁.step_still (z := z) (s₁.elim (fun s => .inl (by simp only [lineTime]; linarith))
      fun s => .inr (by simp only [lineTime]; linarith))
    have key : ∀ (u : ℝ) (f : ℝ × ℝ → ℝ), ContDiff ℝ ∞ f →
        HasDerivAt (fun t => f (u, t)) (fderiv ℝ f (u, z.2) (0, 1)) z.2 := fun u f hf =>
      (hf.differentiable (by simp) (u, z.2)).hasFDerivAt.comp_hasDerivAt z.2
        ((hasDerivAt_const z.2 u).prodMk (hasDerivAt_id z.2))
    have d₀ := key z.1 _ h₀.smooth_step.1
    have d₁ := key z.1 _ h₁.smooth_step.1
    rw [Prod.mk.eta, e₀] at d₀
    rw [Prod.mk.eta, e₁] at d₁
    have dB : HasDerivAt (fun t => B (z.1, t)) 0 z.2 := by
      simpa [B, Pi.add_def] using (d₁.const_mul (1 - w z.1)).add (d₀.const_mul (w z.1))
    have hd := (hρ.differentiable (by simp) (z.1, z.2)).hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
    refine (hd.unique ?_)
    simpa [comp_def, Pi.add_def] using ((d₀.smul_const (q.1 - p.1)).const_add p.1).add
      (dB.smul_const (r.1 - q.1))
  · refine ⟨?_, fun j => ⟨?_, (hc j).step_still (.inl ((hc j).step_before ht.le).1)⟩⟩
    · simp only [(h₀.step_before ht.le).2, (h₁.step_before ht.le).2,
        (h₀.step_before (u := 0) (t := 0) (by norm_num)).2,
        (h₁.step_before (u := 0) (t := 0) (by norm_num)).2]
      simp
    · rw [((hc j).step_before ht.le).2, ((hc j).step_before (u := 0) (t := 0) (by norm_num)).2]
  · refine ⟨?_, fun j => ⟨?_, (hc j).step_still (.inr ((hc j).step_after ht.le).1)⟩⟩
    · simp only [(h₀.step_after ht.le).2, (h₁.step_after ht.le).2,
        (h₀.step_after (u := 0) (t := 1) (by norm_num)).2,
        (h₁.step_after (u := 0) (t := 1) (by norm_num)).2]
      simp
    · rw [((hc j).step_after ht.le).2, ((hc j).step_after (u := 0) (t := 1) (by norm_num)).2]

/-- The window in which the sweep between places moves. -/
theorem isWindow_move : IsWindow (fun _ => 8) fun _ => 5 / 2 :=
  ⟨contDiff_const, contDiff_const, fun _ => by norm_num, fun _ => by norm_num,
    fun _ => by norm_num⟩

/-- The window in which the sweep between places climbs. -/
theorem isWindow_climb : IsWindow (fun _ => 8) fun _ => 9 / 2 :=
  ⟨contDiff_const, contDiff_const, fun _ => by norm_num, fun _ => by norm_num,
    fun _ => by norm_num⟩

variable {I : ∀ i, IntSimplex (k i) l} {p q r : ExtSimplex l} {i j j' : Fin (k 2 + 1)}

/-- The sweep between places is a reading. -/
theorem isReading_placeSweep (hij : i ≤ j) : IsReading I (placeSweep I p q i j) := by
  have h := isSweep_phases (p := p) (q := q) (r := q) (i := ![i, j, j]) ⟨hij, le_rfl⟩
    (w := fun _ => 0) (γ := fun _ _ => 9 / 2) isWindow_move isWindow_move (fun _ => isWindow_climb)
    contDiff_const (fun _ => le_rfl) fun _ _ => ⟨by norm_num, .inr (by norm_num)⟩
  refine IsSweep.isReading ?_
  convert h using 2
  exact ExtSimplex.ext (by simp [wayPoint])

/-- The ends of the sweep between places. -/
theorem placeSweep_rest :
    (placeSweep I p q i j).rest (0, 0) = restAt I p i ∧
      (placeSweep I p q i j).rest (0, 1) = restAt I q j := by
  have e₀ := (isWindow_move.step_before (u := 0) (t := 0) (by norm_num)).2
  have e₁ := (isWindow_move.step_after (u := 0) (t := 1) (by norm_num)).2
  have c₀ := (isWindow_climb.step_before (u := 0) (t := 0) (by norm_num)).2
  have c₁ := (isWindow_climb.step_after (u := 0) (t := 1) (by norm_num)).2
  have hp : wayPoint p q q 0 0 = p := ExtSimplex.ext (by simp [wayPoint])
  have hq : wayPoint p q q 1 0 = q := ExtSimplex.ext (by simp [wayPoint])
  constructor
  · refine (sweep_rest (j := i) ?_).trans (by rw [e₀, hp])
    simp [c₀]
  · refine (sweep_rest (j := j) ?_).trans (by rw [e₁, hq])
    simp [c₁]

variable {σ : OrientedTangSimplex k l} {a b c : ℕ} {P₀ : PointConfig a} {P₁ : PointConfig b}
  {P₂ : PointConfig c} {S₀ : Straightening P₀} {S₁ : Straightening P₁} {S₂ : Straightening P₂}

/-- The configuration of a family at a place. -/
def HasConfig (σ : OrientedTangSimplex k l) (p : ExtSimplex l) (i : Fin (k 2 + 1))
    (P : PointConfig a) : Prop :=
  IsEndOf σ (restAt σ.I p i) (0, 0) P

/-- The class between two places. -/
def JoinsPlaces (σ : OrientedTangSimplex k l) (p q : ExtSimplex l) (i j : Fin (k 2 + 1))
    (S₀ : Straightening P₀) (S₁ : Straightening P₁) (f : FramedHom S₀.word S₁.word) : Prop :=
  ReadsAs σ (placeSweep σ.I p q i j) S₀ S₁ 0 f

/-- A family has a configuration at every place. -/
theorem exists_hasConfig (σ : OrientedTangSimplex k l) (p : ExtSimplex l) (i : Fin (k 2 + 1)) :
    ∃ (n : ℕ) (P : PointConfig n), HasConfig σ p i P :=
  (isReading_restAt σ.I p i).exists_isEndOf
    ((isReading_restAt σ.I p i).waits 0 0 (by norm_num) (by simp))

/-- Between places with configurations there is one class. -/
theorem HasConfig.exists_joinsPlaces {p q : ExtSimplex l} {i j : Fin (k 2 + 1)} (hij : i ≤ j)
    (h₀ : HasConfig σ p i P₀) (h₁ : HasConfig σ q j P₁) (S₀ : Straightening P₀)
    (S₁ : Straightening P₁) : ∃ f, JoinsPlaces σ p q i j S₀ S₁ f := by
  refine (isReading_placeSweep hij).exists_readsAs ?_ ?_ S₀ S₁ (by simp)
  · unfold IsEndOf; rw [placeSweep_rest.1]; exact h₀
  · unfold IsEndOf; rw [placeSweep_rest.2]; exact h₁

/-- The interpolated coefficient of a time. -/
theorem contDiff_between (x y : ℝ) :
    ContDiff ℝ ∞ fun u => x - y * Real.smoothTransition u :=
  contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff)

/-- **Classes between places compose.**  One path after the other deforms to the sweep from the
first place to the last: the second move slides before the first climb, then the climbs merge. -/
theorem JoinsPlaces.comp {p q r : ExtSimplex l} {i j j' : Fin (k 2 + 1)} (hij : i ≤ j)
    (hjk : j ≤ j') {f : FramedHom S₀.word S₁.word} (hf : JoinsPlaces σ p q i j S₀ S₁ f)
    {g : FramedHom S₁.word S₂.word} (hg : JoinsPlaces σ q r j j' S₁ S₂ g) :
    JoinsPlaces σ p r i j' S₀ S₂ (FramedHom.comp f g) := by
  set st := Real.smoothTransition
  have hst0 : st 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hst1 : st 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hst : ∀ u, 0 ≤ st u ∧ st u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hcomp := ReadsAs.concat hf hg (placeSweep_rest.2.trans placeSweep_rest.1.symm)
  -- the slide of the second move
  have v₀ : IsWindow (fun _ => 64) fun _ => 37 / 2 :=
    ⟨contDiff_const, contDiff_const, fun _ => by norm_num, fun _ => by norm_num,
      fun _ => by norm_num⟩
  have v₁ : IsWindow (fun _ => 64) fun _ => 85 / 2 :=
    ⟨contDiff_const, contDiff_const, fun _ => by norm_num, fun _ => by norm_num,
      fun _ => by norm_num⟩
  let γ : Fin 2 → ℝ → ℝ := ![fun _ => 41 / 2, fun _ => 89 / 2]
  have vc : ∀ j, IsWindow (fun _ => 64) (γ j) := by
    simp only [Fin.forall_fin_two, γ]
    constructor <;> exact ⟨contDiff_const, contDiff_const, fun _ => by norm_num,
      fun _ => by norm_num, fun _ => by norm_num⟩
  have hA : IsSweep ![i, j, j'] (fun z => wayPoint p q r (step (fun _ => 64) (fun _ => 37 / 2) z)
      ((1 - st z.1) * step (fun _ => 64) (fun _ => 85 / 2) z +
        st z.1 * step (fun _ => 64) (fun _ => 37 / 2) z)) fun j => step (fun _ => 64) (γ j) :=
    isSweep_phases ⟨hij, hjk⟩ v₀ v₁ vc Real.smoothTransition.contDiff
      (fun _ => by norm_num [γ]) (by
        simp only [Fin.forall_fin_two, γ]
        exact ⟨fun _ => ⟨by norm_num, .inl (by norm_num)⟩,
          fun _ => ⟨by norm_num, .inr (by norm_num)⟩⟩)
  -- the merging of the climbs
  let α : ℝ → ℝ := fun u => 64 - 56 * st u
  let β : ℝ → ℝ := fun u => 37 / 2 - 16 * st u
  let δ : Fin 2 → ℝ → ℝ := ![fun u => 41 / 2 - 16 * st u, fun u => 89 / 2 - 40 * st u]
  have w₀ : IsWindow α β :=
    ⟨contDiff_between _ _, contDiff_between _ _, fun u => by simp only [α]; linarith [hst u],
      fun u => by simp only [α, β]; linarith [hst u],
      fun u => by simp only [α, β]; linarith [hst u]⟩
  have wc : ∀ j, IsWindow α (δ j) := by
    simp only [Fin.forall_fin_two, δ]
    constructor <;> exact ⟨contDiff_between _ _, contDiff_between _ _,
      fun u => by simp only [α]; linarith [hst u],
      fun u => by simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [hst u],
      fun u => by simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [hst u]⟩
  have hB : IsSweep ![i, j, j'] (fun z => wayPoint p q r (step α β z)
      ((1 - (0 : ℝ)) * step α β z + (0 : ℝ) * step α β z)) fun j => step α (δ j) :=
    isSweep_phases ⟨hij, hjk⟩ (w := fun _ => 0) w₀ w₀ wc contDiff_const
      (fun u => by simp only [δ, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [hst u]) (by
        simp only [Fin.forall_fin_two, δ, β, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨fun u => ⟨by linarith [hst u], .inr (by linarith [hst u])⟩,
          fun u => ⟨by linarith [hst u], .inr (by linarith [hst u])⟩⟩)
  have hrate : ∀ {a b : ℝ → ℝ}, IsWindow a b → ∀ u t, fderiv ℝ (step a b) (u, t) (0, 1) =
      deriv st (a u * t - b u) * a u := fun h u t => h.smooth_step.2 (u, t)
  -- the concatenation is the first slide at its start
  have hstart : ReadsAs σ (sweep σ.I _ _ _) S₀ S₂ 0 (FramedHom.comp f g) :=
    hcomp.congr_slice (u' := 0) hA.isReading fun t => by
      have eA : ∀ t, 8 * (8 * t - 2) - 5 / 2 = 64 * t - (37 / 2 : ℝ) := fun t => by ring
      have eC : ∀ t, 8 * (8 * t - 2) - 9 / 2 = 64 * t - (41 / 2 : ℝ) := fun t => by ring
      have eB : ∀ t, 8 * (8 * t - 5) - 5 / 2 = 64 * t - (85 / 2 : ℝ) := fun t => by ring
      have eD : ∀ t, 8 * (8 * t - 5) - 9 / 2 = 64 * t - (89 / 2 : ℝ) := fun t => by ring
      simp only [PathChart.concat, placeSweep, sweep]
      simp only [hrate (vc 0), hrate (vc 1), hrate isWindow_climb]
      simp only [step, lineTime, γ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, hst0]
      split_ifs with ht
      · have z₁ : (64 : ℝ) * t - 85 / 2 ≤ 0 := by linarith
        have z₂ : (64 : ℝ) * t - 89 / 2 ≤ 0 := by linarith
        have z₃ : deriv st (64 * t - 89 / 2) = 0 := Real.deriv_smoothTransition_of_nonpos z₂
        have hp : ∀ a, wayPoint p q r a 0 = wayPoint p q q a 0 :=
          fun a => ExtSimplex.ext (by simp [wayPoint])
        simp only [eA, eC, Real.smoothTransition.zero_of_nonpos z₁,
          Real.smoothTransition.zero_of_nonpos z₂, z₃,
          mul_zero, zero_mul, add_zero, sub_zero, hp]
        refine ⟨?_, ?_, trivial, fun _ => ⟨trivial, trivial⟩⟩ <;> ring
      · have z₁ : (1 : ℝ) ≤ 64 * t - 37 / 2 := by linarith [not_le.1 ht]
        have z₂ : (1 : ℝ) ≤ 64 * t - 41 / 2 := by linarith [not_le.1 ht]
        have z₃ : deriv st (64 * t - 41 / 2) = 0 := Real.deriv_smoothTransition_of_one_le z₂
        have hp : ∀ b, wayPoint p q r 1 b = wayPoint q r r b 0 :=
          fun b => ExtSimplex.ext (by simp [wayPoint])
        simp only [eB, eD, Real.smoothTransition.one_of_one_le z₁,
          Real.smoothTransition.one_of_one_le z₂, z₃,
          mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero, one_mul, hp]
        refine ⟨?_, ?_, trivial, fun _ => ⟨trivial, trivial⟩⟩ <;> ring
  have hmid := hstart.of_family.congr_slice (u' := 0) hB.isReading fun t => by
    simp only [sweep]
    simp only [hrate (vc 0), hrate (vc 1), hrate (wc 0), hrate (wc 1)]
    simp only [step, lineTime, γ,
      δ, α, β, Matrix.cons_val_zero, Matrix.cons_val_one, hst0, hst1, mul_zero, sub_zero,
      sub_self, zero_mul, zero_add, one_mul, add_zero, and_self, implies_true]
  refine hmid.of_family.congr_slice (u' := 0) (isReading_placeSweep (hij.trans hjk)) fun t => ?_
  have hp : ∀ a, wayPoint p q r a a = wayPoint p r r a 0 :=
    fun a => ExtSimplex.ext (by simp only [wayPoint]; module)
  have n₁ : (64 : ℝ) - 56 = 8 := by norm_num
  have n₂ : (37 / 2 : ℝ) - 16 = 5 / 2 := by norm_num
  have n₃ : (41 / 2 : ℝ) - 16 = 9 / 2 := by norm_num
  have n₄ : (89 / 2 : ℝ) - 40 = 9 / 2 := by norm_num
  simp only [placeSweep, sweep]
  simp only [hrate (wc 0), hrate (wc 1), hrate isWindow_climb]
  simp only [step, lineTime, δ, α, β, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hst1, mul_one,
    sub_zero, one_mul, zero_mul, add_zero, hp, n₁, n₂, n₃, n₄]
  refine ⟨?_, ?_, trivial, fun _ => ⟨trivial, trivial⟩⟩ <;> ring

/-- The configurations at the ends of a class between places. -/
theorem JoinsPlaces.hasConfig {f : FramedHom S₀.word S₁.word}
    (hf : JoinsPlaces σ p q i j S₀ S₁ f) : HasConfig σ p i P₀ ∧ HasConfig σ q j P₁ := by
  obtain ⟨h₀, h₁⟩ := ReadsAs.isEndOf hf
  unfold IsEndOf at h₀ h₁
  rw [placeSweep_rest.1] at h₀
  rw [placeSweep_rest.2] at h₁
  exact ⟨h₀, h₁⟩

/-- **The class from a place to itself is the identity.** -/
theorem JoinsPlaces.eq_strands {f : FramedHom S₀.word S₀.word}
    (hf : JoinsPlaces σ p p i i S₀ S₀ f) : f = FramedHom.strands S₀.word := by
  have e : placeSweep σ.I p p i i = restAt σ.I p i := by
    simp only [placeSweep, sweep, restAt, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, sub_self, zero_mul, add_zero]
    congr
    all_goals
      funext
      try refine ExtSimplex.ext ?_
      simp [wayPoint]
  have hP : IsEndOf σ (restAt σ.I p i) (0, 0) P₀ := hf.hasConfig.1
  unfold JoinsPlaces at hf
  rw [e] at hf
  exact hf.2.eq_strands hP

/-- One class between two places. -/
theorem JoinsPlaces.unique {f f' : FramedHom S₀.word S₁.word}
    (hf : JoinsPlaces σ p q i j S₀ S₁ f) (hf' : JoinsPlaces σ p q i j S₀ S₁ f') : f = f' :=
  ReadsAs.unique hf hf'

section Spatial

variable {f : Fin (m + 1) → Fin (l + 1)} {p' q' : ExtSimplex m} {i' j' : Fin (k 2 + 1)}

/-- The configurations of a pullback are those at the image places. -/
theorem HasConfig.of_spatial (h : HasConfig (σ.spatial f) p' i' P₀) :
    HasConfig σ (ExtSimplex.map f p') i' P₀ :=
  IsEndOf.of_spatial h

/-- The classes of a pullback are those between the image places. -/
theorem JoinsPlaces.of_spatial {g : FramedHom S₀.word S₁.word}
    (h : JoinsPlaces (σ.spatial f) p' q' i' j' S₀ S₁ g) :
    JoinsPlaces σ (ExtSimplex.map f p') (ExtSimplex.map f q') i' j' S₀ S₁ g := by
  have e : (placeSweep (σ.spatial f).I p' q' i' j').push f =
      placeSweep σ.I (ExtSimplex.map f p') (ExtSimplex.map f q') i' j' := by
    simp only [placeSweep, ← map_wayPoint]
    rfl
  have := ReadsAs.of_spatial h
  rwa [e] at this

end Spatial

section Reindex

variable {g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)} (hg : KeepsFrame g)
  {i' j' : Fin (k' 2 + 1)}
include hg

/-- The configurations of a restriction are those in the selected intervals. -/
theorem HasConfig.of_reindex (h : HasConfig (σ.reindex g) p i' P₀) :
    HasConfig σ p (g 2 i') P₀ := by
  have e := restAt_reindex σ.I hg p i'
  have hr := isReading_restAt (σ.reindex g).I p i'
  have := IsEndOf.of_reindex (z := ((0 : ℝ), (0 : ℝ))) h fun y hy => hr.mem_reindex hg hy
  unfold HasConfig
  rw [← e]
  exact this

/-- The classes of a restriction are those between the selected intervals. -/
theorem JoinsPlaces.of_reindex {f : FramedHom S₀.word S₁.word} (hij : i' ≤ j')
    (h : JoinsPlaces (σ.reindex g) p q i' j' S₀ S₁ f) :
    JoinsPlaces σ p q (g 2 i') (g 2 j') S₀ S₁ f := by
  have e : placeSweep (fun a => (σ.I a).reindex (g a)) p q i' j' =
      placeSweep σ.I p q (g 2 i') (g 2 j') := by
    rw [placeSweep, sweep_reindex σ.I hg, placeSweep,
      show g 2 ∘ ![i', j', j'] = ![g 2 i', g 2 j', g 2 j'] from funext fun x => by
        fin_cases x <;> rfl]
  have hr : IsReading σ.I (placeSweep σ.I p q (g 2 i') (g 2 j')) :=
    isReading_placeSweep ((g 2).monotone hij)
  have hr' : IsReading (σ.reindex g).I (placeSweep σ.I p q (g 2 i') (g 2 j')) :=
    e ▸ isReading_placeSweep hij
  unfold JoinsPlaces at h ⊢
  rw [show (σ.reindex g).I = fun a => (σ.I a).reindex (g a) from rfl, e] at h
  exact ReadsAs.of_reindex h hr fun y hy => hr'.mem_reindex hg hy

end Reindex

end HigherFusion.Ribbon
