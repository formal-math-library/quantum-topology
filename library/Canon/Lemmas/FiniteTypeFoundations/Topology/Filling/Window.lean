/-
A window with vertical lines, and pieces cut out by it.
-/
import Canon.Lemmas.FiniteTypeFoundations.Capping.LocalDegree
import Canon.Lemmas.FiniteTypeFoundations.Capping.Positive
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TrivialYGraph
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryExists
import Canon.Lemmas.Topology.LocalDegree
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.TopManifold.EuclideanOrientationPair

/-!
# The window with vertical lines

The window of `m` lines is a box crossed by `m` vertical lines.  Off the lines it is connected,
and a radial squeeze embeds this part off small tubes around the lines without moving the points
away from them.  An open embedding of it which keeps the orientation makes it a piece of a
cobordism.

## Main results

* `FiniteTypeFoundations.isPreconnected_punctured`: the window off the lines is connected.
* `FiniteTypeFoundations.exists_windowSqueeze`: the squeeze.
* `FiniteTypeFoundations.isOrientedPiece_of_carries`: open parts of three-space as pieces.
-/

open Set Metric Topology TopManifold AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

open FiniteTypeFoundations.LocalDegree DoubleModels

/-- The open window of `m` lines. -/
def window (m : ℕ) : Set Space :=
  {x | x 0 ∈ Ioo (0 : ℝ) ((m : ℝ) + 1) ∧ x 1 ∈ Ioo (-1) 1 ∧ x 2 ∈ Ioo (-1) 2}

/-- The horizontal coordinates from the line with the number `p`, as a complex number. -/
def lineCoord {m : ℕ} (p : Fin m) (x : Space) : ℂ :=
  ⟨x 0 - ((p : ℝ) + 1), x 1⟩

/-- The closed tubes of radius `ρ` around the `m` lines; for `ρ = 0` the lines. -/
def lineTubes (m : ℕ) (ρ : ℝ) : Set Space :=
  {x | ∃ p : Fin m, ‖lineCoord p x‖ ≤ ρ}

variable {m : ℕ}

theorem continuous_lineCoord (p : Fin m) : Continuous (lineCoord p) := by
  have : lineCoord p =
      fun x : Space => ((x 0 - ((p : ℝ) + 1) : ℝ) : ℂ) + (x 1 : ℝ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp [lineCoord]
  rw [this]
  fun_prop

theorem isOpen_window : IsOpen (window m) := by
  simp only [window, ofPred_and]
  exact (isOpen_Ioo.preimage (continuous_coord 0)).inter
    ((isOpen_Ioo.preimage (continuous_coord 1)).inter (isOpen_Ioo.preimage (continuous_coord 2)))

theorem isClosed_lineTubes (ρ : ℝ) : IsClosed (lineTubes m ρ) := by
  simp only [lineTubes, ofPred_exists]
  exact isClosed_iUnion_of_finite fun p =>
    isClosed_le (continuous_lineCoord p).norm continuous_const

/-- The window off the lines, as an open set of three-space. -/
def punctured (m : ℕ) : TopologicalSpace.Opens Space :=
  ⟨window m \ lineTubes m 0, isOpen_window.sdiff (isClosed_lineTubes 0)⟩

theorem mem_punctured {x : Space} :
    x ∈ punctured m ↔ x ∈ window m ∧ ∀ p : Fin m, lineCoord p x ≠ 0 := by
  show x ∈ window m ∧ _ ↔ _
  simp [lineTubes, norm_le_zero_iff]

instance : Nonempty (punctured m) :=
  ⟨⟨!₂[1 / 2, 0, 0], mem_punctured.2 ⟨by
    refine ⟨⟨by simp, ?_⟩, by simp, by simp⟩
    have := m.cast_nonneg (α := ℝ)
    simp; linarith,
    fun p h => by
      have h0 := congrArg Complex.re h
      simp [lineCoord] at h0
      linarith [(p : ℕ).cast_nonneg (α := ℝ)]⟩⟩⟩

/-- **The window off the lines is connected.** -/
theorem isPreconnected_punctured : IsPreconnected (punctured m : Set Space) := by
  let box : Set ℝ → Set ℝ → Set Space := fun A B =>
    {x | x 0 ∈ A ∧ x 1 ∈ B ∧ x 2 ∈ Ioo (-1 : ℝ) 2}
  have hbox : ∀ {a b c d : ℝ}, IsPreconnected (box (Ioo a b) (Ioo c d)) := fun {a b c d} =>
    (((convex_Ioo a b).linear_preimage (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 0)).inter
      (((convex_Ioo c d).linear_preimage (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 1)).inter
        ((convex_Ioo (-1 : ℝ) 2).linear_preimage
          (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 2)))).isPreconnected
  have hmeet : ∀ {A B C D : Set ℝ}, (A ∩ C).Nonempty → (B ∩ D).Nonempty →
      (box A B ∩ box C D).Nonempty := by
    rintro A B C D ⟨a, ha, hc⟩ ⟨b, hb, hd⟩
    refine ⟨!₂[a, b, 0], ?_, ?_⟩ <;>
      refine ⟨?_, ?_, ?_⟩ <;> simp <;> assumption
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  let up := box (Ioo 0 ((m : ℝ) + 1)) (Ioo 0 1)
  let low := box (Ioo 0 ((m : ℝ) + 1)) (Ioo (-1) 0)
  let strip : Fin (m + 1) → Set Space := fun a =>
    box (Ioo (a : ℝ) ((a : ℝ) + 1)) (Ioo (-1) 1)
  have hle : ∀ a : Fin (m + 1), (a : ℝ) ≤ m := fun a => by exact_mod_cast a.is_le
  have hcover : (punctured m : Set Space) = ⋃ a, (up ∪ strip 0 ∪ low) ∪ strip a := by
    ext x
    rw [SetLike.mem_coe, mem_punctured, mem_iUnion]
    constructor
    · rintro ⟨⟨h0, h1, h2⟩, hne⟩
      rcases lt_trichotomy (x 1) 0 with h | h | h
      · exact ⟨0, .inl (.inr ⟨h0, ⟨h1.1, h⟩, h2⟩)⟩
      · have hfl : ⌊x 0⌋₊ < m + 1 :=
          (Nat.floor_lt h0.1.le).2 (by push_cast; exact h0.2)
        refine ⟨⟨⌊x 0⌋₊, hfl⟩, .inr ⟨⟨?_, Nat.lt_floor_add_one _⟩, h1, h2⟩⟩
        refine lt_of_le_of_ne (Nat.floor_le h0.1.le) fun e => ?_
        have e' : ((⌊x 0⌋₊ : ℕ) : ℝ) = x 0 := e
        rcases Nat.eq_zero_or_pos ⌊x 0⌋₊ with hz | hz
        · rw [hz] at e'
          exact h0.1.ne (by simpa using e')
        · refine hne ⟨⌊x 0⌋₊ - 1, by omega⟩ (Complex.ext ?_ (by simp [lineCoord, h]))
          simp [lineCoord, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hz.ne'), e']
      · exact ⟨0, .inl (.inl (.inl ⟨h0, ⟨h, h1.2⟩, h2⟩))⟩
    · rintro ⟨a, hx⟩
      have key : ∀ {a b c d : ℝ}, 0 ≤ a → b ≤ (m : ℝ) + 1 → -1 ≤ c → d ≤ 1 →
          ((0 ≤ c ∨ d ≤ 0) ∨ ∀ p : Fin m, ¬ (a < (p : ℝ) + 1 ∧ (p : ℝ) + 1 < b)) →
          x ∈ box (Ioo a b) (Ioo c d) → x ∈ window m ∧ ∀ p : Fin m, lineCoord p x ≠ 0 := by
        rintro a b c d ha hb hc hd hcase ⟨⟨u, u'⟩, ⟨v, v'⟩, w⟩
        refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, w⟩, fun p e => ?_⟩
        have er : x 0 - ((p : ℝ) + 1) = 0 := congrArg Complex.re e
        have ei : x 1 = 0 := congrArg Complex.im e
        rcases hcase with (h | h) | h
        · linarith
        · linarith
        · exact h p ⟨by linarith, by linarith⟩
      have hstrip : ∀ (n : Fin (m + 1)) (p : Fin m),
          ¬ ((n : ℝ) < (p : ℝ) + 1 ∧ (p : ℝ) + 1 < (n : ℝ) + 1) := by
        rintro n p ⟨h, h'⟩
        have h₁ : (n : ℕ) < (p : ℕ) + 1 := by exact_mod_cast h
        have h₂ : (p : ℕ) + 1 < (n : ℕ) + 1 := by exact_mod_cast h'
        omega
      have hs : ∀ n, x ∈ strip n → x ∈ window m ∧ ∀ p : Fin m, lineCoord p x ≠ 0 := fun n =>
        key (Nat.cast_nonneg _) (by linarith [hle n]) le_rfl le_rfl (.inr (hstrip n))
      rcases hx with ((hx | hx) | hx) | hx
      · exact key le_rfl le_rfl (by norm_num) le_rfl (.inl (.inl le_rfl)) hx
      · exact hs 0 hx
      · exact key le_rfl le_rfl le_rfl (by norm_num) (.inl (.inr le_rfl)) hx
      · exact hs a hx
  have hU : ∀ a, (up ∩ strip a).Nonempty := fun a =>
    hmeet ⟨(a : ℝ) + 1 / 2, ⟨by positivity, by linarith [hle a]⟩, by norm_num⟩
      ⟨1 / 2, by norm_num, by norm_num⟩
  have hcore : IsPreconnected (up ∪ strip 0 ∪ low) :=
    (hbox.union' (hU 0) hbox).union' ((hmeet (A := Ioo ((0 : Fin (m + 1)) : ℝ) _)
      (B := Ioo (-1) 1) (C := Ioo 0 ((m : ℝ) + 1)) (D := Ioo (-1) 0)
      ⟨1 / 2, by norm_num, by constructor <;> linarith⟩
      ⟨-1 / 2, by norm_num, by norm_num⟩).mono fun _ h => ⟨.inr h.1, h.2⟩) hbox
  obtain ⟨y, hy⟩ := hU 0
  rw [hcover]
  exact isPreconnected_iUnion ⟨y, mem_iInter.2 fun a => .inl (.inl (.inl hy.1))⟩ fun a =>
    hcore.union' ((hU a).mono fun _ h => ⟨.inl (.inl h.1), h.2⟩) hbox

/-- The horizontal vector with a given complex number as coordinates. -/
def planeVec (z : ℂ) : Space :=
  !₂[z.re, z.im, 0]

theorem lineCoord_add_planeVec (p : Fin m) (x : Space) (z : ℂ) :
    lineCoord p (x + planeVec z) = lineCoord p x + z := by
  apply Complex.ext <;> simp [lineCoord, planeVec]; ring

/-- **The squeeze off the lines.** It embeds the window off the lines in the window off the tubes
of radius `ρ` and keeps the points at distance at least `R` from the lines. -/
theorem exists_windowSqueeze {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (hR : R ≤ 1 / 2) :
    ∃ s : Space → Space, ContinuousOn s (punctured m) ∧ InjOn s (punctured m) ∧
      MapsTo s (punctured m) (window m \ lineTubes m ρ) ∧
      ∀ x, (∀ p : Fin m, R ≤ ‖lineCoord p x‖) → s x = x := by
  let a : Fin m → Space → ℂ := fun p x =>
    ((ρ * max 0 (1 - ‖lineCoord p x‖ / R) / ‖lineCoord p x‖ : ℝ) : ℂ) * lineCoord p x
  let s : Space → Space := fun x => x + planeVec (∑ p, a p x)
  have hR0 : 0 < R := hρ.trans hρR
  have hfar : ∀ p x, R ≤ ‖lineCoord p x‖ → a p x = 0 := fun p x h => by
    have : max 0 (1 - ‖lineCoord p x‖ / R) = 0 :=
      max_eq_left (by rw [sub_nonpos, one_le_div hR0]; exact h)
    simp [a, this]
  have hdist : ∀ {p q : Fin m} (x : Space), p ≠ q → 1 ≤ ‖lineCoord p x‖ + ‖lineCoord q x‖ := by
    intro p q x h
    refine le_trans ?_ (norm_sub_le _ _)
    have e : lineCoord p x - lineCoord q x = ((((q : ℕ) : ℤ) - (p : ℕ) : ℤ) : ℂ) := by
      apply Complex.ext <;> simp [lineCoord]
    rw [e, Complex.norm_intCast]
    have : ((q : ℕ) : ℤ) - (p : ℕ) ≠ 0 := fun e => h (Fin.ext (by omega))
    exact_mod_cast Int.one_le_abs this
  -- a point near one line
  have hnear : ∀ (p : Fin m) x, lineCoord p x ≠ 0 → ‖lineCoord p x‖ < R →
      lineCoord p (s x) =
        ((1 + ρ * (1 / ‖lineCoord p x‖ - 1 / R) : ℝ) : ℂ) * lineCoord p x ∧
      ‖lineCoord p (s x)‖ = ρ + (1 - ρ / R) * ‖lineCoord p x‖ := by
    intro p x h0 h
    have hs : ∑ q, a q x = a p x := Finset.sum_eq_single p
      (fun q _ hq => hfar q x (by linarith [hdist x hq]))
      (fun hq => absurd (Finset.mem_univ p) hq)
    have hd : 0 < ‖lineCoord p x‖ := norm_pos_iff.2 h0
    have hm : max 0 (1 - ‖lineCoord p x‖ / R) = 1 - ‖lineCoord p x‖ / R :=
      max_eq_right (by rw [sub_nonneg, div_le_one hR0]; exact h.le)
    have e : lineCoord p (s x) =
        ((1 + ρ * (1 / ‖lineCoord p x‖ - 1 / R) : ℝ) : ℂ) * lineCoord p x := by
      rw [show s x = x + planeVec (a p x) by simp only [s, hs], lineCoord_add_planeVec]
      simp only [a, hm]
      have hd' : (‖lineCoord p x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
      have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR0.ne'
      push_cast
      field_simp
    refine ⟨e, ?_⟩
    have hpos : 0 < 1 + ρ * (1 / ‖lineCoord p x‖ - 1 / R) := by
      have : 1 / R ≤ 1 / ‖lineCoord p x‖ := one_div_le_one_div_of_le hd h.le
      nlinarith
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    field_simp
    ring
  have hfix : ∀ x, (∀ p : Fin m, R ≤ ‖lineCoord p x‖) → s x = x := fun x h => by
    have : ∑ p, a p x = 0 := Finset.sum_eq_zero fun p _ => hfar p x (h p)
    simp only [s, this]
    ext i
    fin_cases i <;> simp [planeVec]
  have hbound : ∀ (p : Fin m) x, lineCoord p x ≠ 0 → ‖lineCoord p x‖ < R →
      ρ < ‖lineCoord p (s x)‖ ∧ ‖lineCoord p (s x)‖ < R := fun p x h0 h => by
    have hd : 0 < ‖lineCoord p x‖ := norm_pos_iff.2 h0
    have hc : 0 < 1 - ρ / R := by rw [sub_pos, div_lt_one hR0]; exact hρR
    rw [(hnear p x h0 h).2]
    refine ⟨by nlinarith, ?_⟩
    have : (1 - ρ / R) * ‖lineCoord p x‖ < (1 - ρ / R) * R := mul_lt_mul_of_pos_left h hc
    nlinarith [div_mul_cancel₀ ρ hR0.ne']
  refine ⟨s, ?_, ?_, ?_, hfix⟩
  · have hv : Continuous planeVec := by unfold planeVec; fun_prop
    refine continuousOn_id.add (hv.comp_continuousOn (continuousOn_finsetSum _ fun p _ => ?_))
    have hc := (continuous_lineCoord p).continuousOn (s := (punctured m : Set Space))
    refine (Complex.continuous_ofReal.comp_continuousOn (((continuousOn_const.mul
      (continuousOn_const.sup (continuousOn_const.sub (hc.norm.div_const R)))).div hc.norm
        fun x hx => norm_ne_zero_iff.2 ((mem_punctured.1 hx).2 p)))).mul hc
  · intro x hx y hy e
    obtain ⟨-, hx0⟩ := mem_punctured.1 hx
    obtain ⟨-, hy0⟩ := mem_punctured.1 hy
    by_cases h : ∀ p : Fin m, R ≤ ‖lineCoord p x‖ <;> by_cases h' : ∀ p : Fin m, R ≤ ‖lineCoord p y‖
    · rwa [hfix x h, hfix y h'] at e
    · push Not at h'
      obtain ⟨p, hp⟩ := h'
      exact absurd (h p) (not_le.2 (by rw [← hfix x h, e]; exact (hbound p y (hy0 p) hp).2))
    · push Not at h
      obtain ⟨p, hp⟩ := h
      exact absurd (h' p) (not_le.2 (by rw [← hfix y h', ← e]; exact (hbound p x (hx0 p) hp).2))
    · push Not at h h'
      obtain ⟨p, hp⟩ := h
      obtain ⟨q, hq⟩ := h'
      obtain rfl : p = q := by
        by_contra hpq
        have h1 := (hbound p x (hx0 p) hp).2
        have h2 := (hbound q y (hy0 q) hq).2
        rw [e] at h1
        linarith [hdist (s y) hpq]
      have hn := (hnear p x (hx0 p) hp).2
      rw [e, (hnear p y (hy0 p) hq).2] at hn
      have hc : 1 - ρ / R ≠ 0 := (by rw [sub_pos, div_lt_one hR0]; exact hρR :
        0 < 1 - ρ / R).ne'
      have hd : ‖lineCoord p y‖ = ‖lineCoord p x‖ := mul_left_cancel₀ hc (by linarith)
      have hl := congrArg (lineCoord p) e
      rw [(hnear p x (hx0 p) hp).1, (hnear p y (hy0 p) hq).1, hd] at hl
      have hpos : (1 + ρ * (1 / ‖lineCoord p x‖ - 1 / R) : ℝ) ≠ 0 := by
        have : 1 / R ≤ 1 / ‖lineCoord p x‖ :=
          one_div_le_one_div_of_le (norm_pos_iff.2 (hx0 p)) hp.le
        nlinarith
      have hl' := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hpos) hl
      have e0 : x 0 = y 0 := by simpa [lineCoord] using congrArg Complex.re hl'
      have e1 : x 1 = y 1 := by simpa [lineCoord] using congrArg Complex.im hl'
      have e2 : x 2 = y 2 := by simpa [s, planeVec] using congrArg (fun v : Space => v 2) e
      ext i
      fin_cases i <;> assumption
  · intro x hx
    obtain ⟨hw, hx0⟩ := mem_punctured.1 hx
    by_cases h : ∀ p : Fin m, R ≤ ‖lineCoord p x‖
    · rw [hfix x h]
      exact ⟨hw, fun ⟨p, hp⟩ => absurd (h p) (not_le.2 (hp.trans_lt hρR))⟩
    push Not at h
    obtain ⟨p, hp⟩ := h
    obtain ⟨h1, h2⟩ := hbound p x (hx0 p) hp
    refine ⟨⟨?_, ?_, ?_⟩, fun ⟨q, hq⟩ => ?_⟩
    · have := abs_lt.1 (((Complex.abs_re_le_norm _).trans_lt h2).trans_le hR)
      simp only [lineCoord] at this
      have h3 : ((p : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast p.2
      exact ⟨by linarith [(p : ℕ).cast_nonneg (α := ℝ)], by linarith⟩
    · have := abs_lt.1 (((Complex.abs_im_le_norm _).trans_lt h2).trans_le hR)
      simp only [lineCoord] at this
      exact ⟨by linarith, by linarith⟩
    · have : s x 2 = x 2 := by simp [s, planeVec]
      rw [this]
      exact hw.2.2
    · by_cases hpq : p = q
      · subst hpq; linarith
      · linarith [hdist (s x) hpq]

variable {g f : ℕ}

/-- **An open part of three-space is a piece** under an open embedding which carries the standard
classes to those of the cobordism. -/
theorem isOrientedPiece_of_carries (M : Cobordism g f) {W : TopologicalSpace.Opens Space}
    [Nonempty W] {ψ : Space → M.carrier}
    (hemb : IsOpenEmbedding ((W : Set Space).domRestrict ψ))
    (hint : MapsTo ψ W (manifoldInterior 3 M.carrier))
    (hcar : ∀ w ∈ W, Carries spaceClass (localClass M.orientation) ψ w) :
    IsOrientedPiece ((Manifold.Orientation.euclidean 3).restrictOpens W) M.orientation
      fun w : W => ψ w := by
  refine ⟨hemb, fun w => ?_⟩
  have : T2Space M.carrier := M.isTopologicalManifold.2.1
  set T := (extChartAt (𝓡 3) w).target
  have hval : ∀ q ∈ T, (((extChartAt (𝓡 3) w).symm q : W) : Space) = q := fun q hq => by
    have h1 := (extChartAt (𝓡 3) w).right_inv hq
    rw [Manifold.extChartAt_opens_apply] at h1
    simpa [chartAt_self_eq] using h1
  have hwT : (w : Space) ∈ T := by
    have h1 := mem_extChartAt_target (I := 𝓡 3) w
    rw [Manifold.extChartAt_opens_apply] at h1
    simpa [T, chartAt_self_eq] using h1
  have heq : EqOn ((fun w : W => ψ w) ∘ (extChartAt (𝓡 3) w).symm) ψ T :=
    fun q hq => congrArg ψ (hval q hq)
  have hg : ContinuousOn ((fun w : W => ψ w) ∘ (extChartAt (𝓡 3) w).symm) T :=
    hemb.continuous.comp_continuousOn (continuousOn_extChartAt_symm w)
  refine ⟨hg, hint w.2, ?_⟩
  have hi : InjOn ((fun w : W => ψ w) ∘ (extChartAt (𝓡 3) w).symm) T := fun a ha b hb e => by
    rw [← hval a ha, ← hval b hb, hemb.injective e]
  have hω : Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin)
      (((Manifold.Orientation.euclidean 3).restrictOpens W).toFun w) = spaceOrientation := by
    show Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin)
      (Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin.symm) spaceOrientation) = _
    exact reindex_reindex_finCongr _ _
  rw [hω, localClass_eq M.orientation ⟨ψ w, hint w.2⟩]
  have hT : IsOpen T := isOpen_extChartAt_target w
  have key := (hasSimplexClass_iff_carries hg hi hT Subset.rfl hwT (localClass M.orientation)).2
    ((hcar w w.2).congr (Filter.eventuallyEq_of_mem (hT.mem_nhds hwT) heq).symm)
  rwa [heq hwT] at key

end FiniteTypeFoundations

end
