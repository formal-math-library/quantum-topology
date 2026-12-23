/-
The turn of a complex function without zeros round a box.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The turn round a box

The turn of a continuous complex function without zeros along an interval is the growth of one of
its continuous logarithms, and that round a box is the sum of the turns along the four sides, run
through anticlockwise.  It vanishes when there is no zero in the box, adds over boxes side by side
and does not change along homotopies; a transversal linear zero turns once.

## Main definitions

* `FloerLinks.OnePigment.MoveWrithe.IsUnitOn`: continuous without zeros.
* `FloerLinks.OnePigment.MoveWrithe.boxTurn`: the turn round a box.

## Main results

* `FloerLinks.OnePigment.MoveWrithe.boxTurn_eq_of_homotopy`: invariance.
* `FloerLinks.OnePigment.MoveWrithe.boxTurn_of_pos`: one transversal zero.
-/

noncomputable section

open Set Complex ComplexConjugate ContinuousLog
open scoped Real

namespace FloerLinks.OnePigment.MoveWrithe

/-- The function is continuous and has no zero on the set. -/
def IsUnitOn {X : Type*} [TopologicalSpace X] (f : X → ℂ) (s : Set X) : Prop :=
  ContinuousOn f s ∧ ∀ x ∈ s, f x ≠ 0

theorem IsUnitOn.mono {X : Type*} [TopologicalSpace X] {f : X → ℂ} {s t : Set X}
    (h : IsUnitOn f s) (hts : t ⊆ s) : IsUnitOn f t :=
  ⟨h.1.mono hts, fun x hx => h.2 x (hts hx)⟩

theorem IsUnitOn.comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → ℂ}
    {s : Set X} (h : IsUnitOn f s) {g : Y → X} {t : Set Y} (hg : ContinuousOn g t)
    (hm : MapsTo g t s) : IsUnitOn (fun y => f (g y)) t :=
  ⟨h.1.comp hg hm, fun _ hy => h.2 _ (hm hy)⟩

open Classical in
/-- The growth of a continuous logarithm along the interval, zero if there is none. -/
def pathTurn (g : ℝ → ℂ) (a b : ℝ) : ℂ :=
  if h : HasLogOn g (Icc a b) then h.choose b - h.choose a else 0

variable {a b c d : ℝ} {f : ℝ × ℝ → ℂ}

/-- Any continuous logarithm grows by the turn. -/
theorem pathTurn_eq {g L : ℝ → ℂ} (hab : a ≤ b) (hL : ContinuousOn L (Icc a b))
    (h : ∀ x ∈ Icc a b, g x = exp (L x)) : pathTurn g a b = L b - L a := by
  have hg : HasLogOn g (Icc a b) := ⟨L, hL, h⟩
  obtain ⟨hφ, hφe⟩ := hg.choose_spec
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq isPreconnected_Icc hφ hL
    (fun x hx => by rw [← hφe x hx, ← h x hx]) (left_mem_Icc.2 hab)
  rw [pathTurn, dif_pos hg, hn b (right_mem_Icc.2 hab), hn a (left_mem_Icc.2 hab)]
  ring

/-- A function without zeros on an interval has a logarithm. -/
theorem IsUnitOn.hasLogOn {g : ℝ → ℂ} (h : IsUnitOn g (Icc a b)) : HasLogOn g (Icc a b) :=
  hasLogOn_of_isCompact_convex isCompact_Icc (convex_Icc a b) h.1 h.2

/-- The turn sees the values only. -/
theorem pathTurn_congr {g g' : ℝ → ℂ} (hab : a ≤ b) (hg : IsUnitOn g (Icc a b))
    (he : EqOn g' g (Icc a b)) : pathTurn g' a b = pathTurn g a b := by
  obtain ⟨L, hL, h⟩ := hg.hasLogOn
  rw [pathTurn_eq hab hL fun x hx => (he hx).trans (h x hx), pathTurn_eq hab hL h]

/-- Intervals side by side. -/
theorem pathTurn_add {g : ℝ → ℂ} {e : ℝ} (hae : a ≤ e) (heb : e ≤ b)
    (hg : IsUnitOn g (Icc a b)) : pathTurn g a e + pathTurn g e b = pathTurn g a b := by
  obtain ⟨L, hL, h⟩ := hg.hasLogOn
  have h₁ : Icc a e ⊆ Icc a b := Icc_subset_Icc le_rfl heb
  have h₂ : Icc e b ⊆ Icc a b := Icc_subset_Icc hae le_rfl
  rw [pathTurn_eq hae (hL.mono h₁) fun x hx => h x (h₁ hx),
    pathTurn_eq heb (hL.mono h₂) fun x hx => h x (h₂ hx), pathTurn_eq (hae.trans heb) hL h]
  ring

/-- A change of the parameter that keeps the ends. -/
theorem pathTurn_comp {g : ℝ → ℂ} {a' b' : ℝ} {φ : ℝ → ℝ} (hab : a ≤ b) (hab' : a' ≤ b')
    (hg : IsUnitOn g (Icc a' b')) (hφ : ContinuousOn φ (Icc a b))
    (hm : MapsTo φ (Icc a b) (Icc a' b')) (ha : φ a = a') (hb : φ b = b') :
    pathTurn (fun x => g (φ x)) a b = pathTurn g a' b' := by
  obtain ⟨L, hL, h⟩ := hg.hasLogOn
  rw [pathTurn_eq hab (L := fun x => L (φ x)) (hL.comp hφ hm) fun x hx => h _ (hm hx),
    pathTurn_eq hab' hL h, ha, hb]

/-- Products add the turns. -/
theorem pathTurn_mul {g g' : ℝ → ℂ} (hab : a ≤ b) (hg : IsUnitOn g (Icc a b))
    (hg' : IsUnitOn g' (Icc a b)) :
    pathTurn (fun x => g x * g' x) a b = pathTurn g a b + pathTurn g' a b := by
  obtain ⟨L, hL, h⟩ := hg.hasLogOn
  obtain ⟨L', hL', h'⟩ := hg'.hasLogOn
  rw [pathTurn_eq hab (L := fun x => L x + L' x) (hL.add hL') fun x hx => by
      rw [exp_add, h x hx, h' x hx],
    pathTurn_eq hab hL h, pathTurn_eq hab hL' h']
  ring

/-- Conjugation conjugates the turn. -/
theorem pathTurn_conj {g : ℝ → ℂ} (hab : a ≤ b) (hg : IsUnitOn g (Icc a b)) :
    pathTurn (fun x => conj (g x)) a b = conj (pathTurn g a b) := by
  obtain ⟨L, hL, h⟩ := hg.hasLogOn
  rw [pathTurn_eq hab (L := fun x => conj (L x)) (continuous_conj.comp_continuousOn hL)
      fun x hx => by rw [h x hx, exp_conj],
    pathTurn_eq hab hL h, map_sub]

/-- The sides of a box. -/
def boxSides (a b c d : ℝ) : Set (ℝ × ℝ) :=
  Icc a b ×ˢ {c} ∪ {b} ×ˢ Icc c d ∪ Icc a b ×ˢ {d} ∪ {a} ×ˢ Icc c d

theorem boxSides_subset (hab : a ≤ b) (hcd : c ≤ d) : boxSides a b c d ⊆ Icc a b ×ˢ Icc c d := by
  rintro ⟨x, y⟩ (((⟨hx, rfl⟩ | ⟨rfl, hy⟩) | ⟨hx, rfl⟩) | ⟨rfl, hy⟩)
  exacts [⟨hx, left_mem_Icc.2 hcd⟩, ⟨right_mem_Icc.2 hab, hy⟩, ⟨hx, right_mem_Icc.2 hcd⟩,
    ⟨left_mem_Icc.2 hab, hy⟩]

/-- The turn round a box, anticlockwise. -/
def boxTurn (f : ℝ × ℝ → ℂ) (a b c d : ℝ) : ℂ :=
  pathTurn (fun x => f (x, c)) a b + pathTurn (fun y => f (b, y)) c d -
    pathTurn (fun x => f (x, d)) a b - pathTurn (fun y => f (a, y)) c d

/-- A function without zeros on the sides has none along each of them. -/
theorem IsUnitOn.sides (h : IsUnitOn f (boxSides a b c d)) :
    IsUnitOn (fun x => f (x, c)) (Icc a b) ∧ IsUnitOn (fun y => f (b, y)) (Icc c d) ∧
      IsUnitOn (fun x => f (x, d)) (Icc a b) ∧ IsUnitOn (fun y => f (a, y)) (Icc c d) :=
  ⟨h.comp (by fun_prop) fun _ hx => .inl (.inl (.inl ⟨hx, rfl⟩)),
    h.comp (by fun_prop) fun _ hy => .inl (.inl (.inr ⟨rfl, hy⟩)),
    h.comp (by fun_prop) fun _ hx => .inl (.inr ⟨hx, rfl⟩),
    h.comp (by fun_prop) fun _ hy => .inr ⟨rfl, hy⟩⟩

/-- The turn sees the values on the sides only. -/
theorem boxTurn_congr {g : ℝ × ℝ → ℂ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : IsUnitOn f (boxSides a b c d)) (he : EqOn g f (boxSides a b c d)) :
    boxTurn g a b c d = boxTurn f a b c d := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hf.sides
  simp only [boxTurn]
  rw [pathTurn_congr hab h₁ fun x hx => he (.inl (.inl (.inl ⟨hx, rfl⟩))),
    pathTurn_congr hcd h₂ fun y hy => he (.inl (.inl (.inr ⟨rfl, hy⟩))),
    pathTurn_congr hab h₃ fun x hx => he (.inl (.inr ⟨hx, rfl⟩)),
    pathTurn_congr hcd h₄ fun y hy => he (.inr ⟨rfl, hy⟩)]

/-- Without a zero in the box the turn is zero. -/
theorem boxTurn_eq_zero (hab : a ≤ b) (hcd : c ≤ d) (h : IsUnitOn f (Icc a b ×ˢ Icc c d)) :
    boxTurn f a b c d = 0 := by
  obtain ⟨L, hL, he⟩ := hasLogOn_of_isCompact_convex (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc a b).prod (convex_Icc c d)) h.1 h.2
  have hx : ∀ y ∈ Icc c d, pathTurn (fun x => f (x, y)) a b = L (b, y) - L (a, y) := fun y hy =>
    pathTurn_eq (L := fun x => L (x, y)) hab (hL.comp (by fun_prop) fun x hx => ⟨hx, hy⟩)
      fun x hx => he _ ⟨hx, hy⟩
  have hy : ∀ x ∈ Icc a b, pathTurn (fun y => f (x, y)) c d = L (x, d) - L (x, c) := fun x hx =>
    pathTurn_eq (L := fun y => L (x, y)) hcd (hL.comp (by fun_prop) fun y hy => ⟨hx, hy⟩)
      fun y hy => he _ ⟨hx, hy⟩
  rw [boxTurn, hx c (left_mem_Icc.2 hcd), hy b (right_mem_Icc.2 hab), hx d (right_mem_Icc.2 hcd),
    hy a (left_mem_Icc.2 hab)]
  ring

/-- Two boxes side by side. -/
theorem boxTurn_split_fst {e : ℝ} (hae : a ≤ e) (heb : e ≤ b)
    (h : IsUnitOn f (boxSides a b c d)) :
    boxTurn f a e c d + boxTurn f e b c d = boxTurn f a b c d := by
  obtain ⟨h₁, -, h₃, -⟩ := h.sides
  simp only [boxTurn]
  linear_combination pathTurn_add hae heb h₁ - pathTurn_add hae heb h₃

/-- Two boxes one above the other. -/
theorem boxTurn_split_snd {e : ℝ} (hce : c ≤ e) (hed : e ≤ d)
    (h : IsUnitOn f (boxSides a b c d)) :
    boxTurn f a b c e + boxTurn f a b e d = boxTurn f a b c d := by
  obtain ⟨-, h₂, -, h₄⟩ := h.sides
  simp only [boxTurn]
  linear_combination pathTurn_add hce hed h₂ - pathTurn_add hce hed h₄

/-- Changes of the parameters that keep the sides. -/
theorem boxTurn_comp {a' b' c' d' : ℝ} {φ ψ : ℝ → ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hab' : a' ≤ b')
    (hcd' : c' ≤ d') (h : IsUnitOn f (boxSides a' b' c' d')) (hφ : ContinuousOn φ (Icc a b))
    (hφm : MapsTo φ (Icc a b) (Icc a' b')) (ha : φ a = a') (hb : φ b = b')
    (hψ : ContinuousOn ψ (Icc c d)) (hψm : MapsTo ψ (Icc c d) (Icc c' d')) (hc : ψ c = c')
    (hd : ψ d = d') :
    boxTurn (fun p => f (φ p.1, ψ p.2)) a b c d = boxTurn f a' b' c' d' := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.sides
  simp only [boxTurn, ha, hb, hc, hd]
  rw [pathTurn_comp hab hab' h₁ hφ hφm ha hb, pathTurn_comp hcd hcd' h₂ hψ hψm hc hd,
    pathTurn_comp hab hab' h₃ hφ hφm ha hb, pathTurn_comp hcd hcd' h₄ hψ hψm hc hd]

/-- **Homotopies keep the turn.** -/
theorem boxTurn_eq_of_homotopy {F : ℝ × ℝ × ℝ → ℂ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hab : a ≤ b)
    (hcd : c ≤ d) (h : IsUnitOn F (Icc t₀ t₁ ×ˢ boxSides a b c d)) :
    boxTurn (fun p => F (t₀, p)) a b c d = boxTurn (fun p => F (t₁, p)) a b c d := by
  -- along a side the turns at the two times differ by those of its ends
  have key : ∀ {u v : ℝ} (P : ℝ → ℝ × ℝ), u ≤ v → Continuous P →
      MapsTo P (Icc u v) (boxSides a b c d) →
      pathTurn (fun x => F (t₁, P x)) u v - pathTurn (fun x => F (t₀, P x)) u v =
        pathTurn (fun t => F (t, P v)) t₀ t₁ - pathTurn (fun t => F (t, P u)) t₀ t₁ := by
    intro u v P huv hP hm
    have h' : IsUnitOn (fun p : ℝ × ℝ => F (p.1, P p.2)) (Icc t₀ t₁ ×ˢ Icc u v) :=
      h.comp (by fun_prop) fun p hp => ⟨hp.1, hm hp.2⟩
    have h0 := boxTurn_eq_zero ht huv h'
    simp only [boxTurn] at h0
    linear_combination h0
  have e₁ := key (fun x => (x, c)) hab (by fun_prop) fun x hx => .inl (.inl (.inl ⟨hx, rfl⟩))
  have e₂ := key (fun y => (b, y)) hcd (by fun_prop) fun y hy => .inl (.inl (.inr ⟨rfl, hy⟩))
  have e₃ := key (fun x => (x, d)) hab (by fun_prop) fun x hx => .inl (.inr ⟨hx, rfl⟩)
  have e₄ := key (fun y => (a, y)) hcd (by fun_prop) fun y hy => .inr ⟨rfl, hy⟩
  simp only [boxTurn]
  linear_combination -e₁ - e₂ + e₃ + e₄

/-- Products add the turns. -/
theorem boxTurn_mul {g : ℝ × ℝ → ℂ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : IsUnitOn f (boxSides a b c d)) (hg : IsUnitOn g (boxSides a b c d)) :
    boxTurn (fun p => f p * g p) a b c d = boxTurn f a b c d + boxTurn g a b c d := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hf.sides
  obtain ⟨k₁, k₂, k₃, k₄⟩ := hg.sides
  simp only [boxTurn]
  rw [pathTurn_mul hab h₁ k₁, pathTurn_mul hcd h₂ k₂, pathTurn_mul hab h₃ k₃,
    pathTurn_mul hcd h₄ k₄]
  ring

/-- Conjugation conjugates the turn. -/
theorem boxTurn_conj (hab : a ≤ b) (hcd : c ≤ d) (hf : IsUnitOn f (boxSides a b c d)) :
    boxTurn (fun p => conj (f p)) a b c d = conj (boxTurn f a b c d) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hf.sides
  simp only [boxTurn]
  rw [pathTurn_conj hab h₁, pathTurn_conj hcd h₂, pathTurn_conj hab h₃, pathTurn_conj hcd h₄,
    map_sub, map_sub, map_add]

/-- A number above the real line times one right of the imaginary line, both products right of
it, adds the logarithms. -/
theorem log_mul_of_re_pos {q z : ℂ} (hq : 0 < q.im) (hz : 0 < z.re) (hqz : 0 < (q * z).re) :
    log (q * z) = log q + log z := by
  have hq0 : q ≠ 0 := fun e => by simp [e] at hq
  have hz0 : z ≠ 0 := fun e => by simp [e] at hz
  refine log_mul hq0 hz0 ⟨?_, ?_⟩
  · have := arg_nonneg_iff.2 hq.le
    have := (abs_lt.1 ((abs_arg_lt_pi_div_two_iff).2 (.inl hz))).1
    linarith [Real.pi_pos]
  · by_contra hlt
    have hre : (q * z).re = ‖q‖ * ‖z‖ * Real.cos (q.arg + z.arg) := by
      rw [mul_re, Real.cos_add, cos_arg hq0, cos_arg hz0, sin_arg, sin_arg]
      field_simp
    have := arg_le_pi q
    have := (abs_lt.1 ((abs_arg_lt_pi_div_two_iff).2 (.inl hz))).2
    have hcos := Real.cos_neg_of_pi_div_two_lt_of_lt (x := q.arg + z.arg)
      (by linarith [Real.pi_pos]) (by linarith)
    have := mul_neg_of_pos_of_neg (mul_pos (norm_pos_iff.2 hq0) (norm_pos_iff.2 hz0)) hcos
    linarith

/-- Along a path kept right of the imaginary line by a factor the turn is read by the principal
logarithm. -/
theorem pathTurn_of_re_pos {g : ℝ → ℂ} {k : ℂ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (h : ∀ x ∈ Icc a b, 0 < (k * g x).re) :
    pathTurn g a b = log (k * g b) - log (k * g a) := by
  have hk : k ≠ 0 := fun e => by
    have := h a (left_mem_Icc.2 hab)
    simp [e] at this
  have hne : ∀ x ∈ Icc a b, k * g x ≠ 0 := fun x hx e => by
    have := h x hx
    simp [e] at this
  rw [pathTurn_eq hab (L := fun x => log (k * g x) - log k)
    (((continuousOn_const.mul hg).clog fun x hx => Or.inl (h x hx)).sub continuousOn_const)
    fun x hx => by rw [exp_sub, exp_log (hne x hx), exp_log hk, mul_div_cancel_left₀ _ hk]]
  ring

/-- **One turn round a transversal zero.** -/
theorem boxTurn_of_pos {v w : ℂ} (hvw : 0 < (conj v * w).im) {σ τ : ℝ → ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) (hσ : ContinuousOn σ (Icc a b)) (hτ : ContinuousOn τ (Icc c d)) (hσa : σ a < 0)
    (hσb : 0 < σ b) (hτc : τ c < 0) (hτd : 0 < τ d) :
    boxTurn (fun p => σ p.1 • v + τ p.2 • w) a b c d = 2 * π * I := by
  have hv : v ≠ 0 := fun e => by simp [e] at hvw
  have hw : w ≠ 0 := fun e => by simp [e] at hvw
  have hn : 0 < normSq v := normSq_pos.2 hv
  set z : ℂ := w / v with hz
  have hzim : 0 < z.im := by
    have e : z = conj v * w / (normSq v : ℂ) := by
      have hv' : conj v ≠ 0 := (map_ne_zero _).2 hv
      rw [hz, ← mul_conj]
      field_simp
    rw [e, div_ofReal_im]
    exact div_pos hvw hn
  have hzi : z⁻¹.im < 0 := by
    rw [inv_im]
    exact div_neg_of_neg_of_pos (neg_lt_zero.2 hzim) (normSq_pos.2 fun e => by simp [e] at hzim)
  have hz0 : z ≠ 0 := div_ne_zero hw hv
  set g : ℝ × ℝ → ℂ := fun p => σ p.1 • v + τ p.2 • w with hg
  -- the factor of each side
  have r₁ : ∀ p, τ p.2 < 0 → 0 < (I / v * g p).re := fun p hp => by
    have e : I / v * g p = I * (σ p.1 + τ p.2 * z) := by
      simp only [hg, real_smul, hz]; field_simp
    rw [e]; simpa using mul_neg_of_neg_of_pos hp hzim
  have r₂ : ∀ p, 0 < σ p.1 → 0 < (I / w * g p).re := fun p hp => by
    have e : I / w * g p = I * (σ p.1 * z⁻¹ + τ p.2) := by
      simp only [hg, real_smul, hz]; field_simp
    rw [e]; simpa using mul_neg_of_pos_of_neg hp hzi
  have r₃ : ∀ p, 0 < τ p.2 → 0 < (-I / v * g p).re := fun p hp => by
    have e : -I / v * g p = -I * (σ p.1 + τ p.2 * z) := by
      simp only [hg, real_smul, hz]; field_simp
    rw [e]; simpa using mul_pos hp hzim
  have r₄ : ∀ p, σ p.1 < 0 → 0 < (-I / w * g p).re := fun p hp => by
    have e : -I / w * g p = -I * (σ p.1 * z⁻¹ + τ p.2) := by
      simp only [hg, real_smul, hz]; field_simp
    rw [e]; simpa using mul_pos_of_neg_of_neg hp hzi
  have hcx : ∀ y, ContinuousOn (fun x => g (x, y)) (Icc a b) := fun y =>
    (hσ.smul (continuousOn_const (c := v))).add (continuousOn_const (c := τ y • w))
  have hcy : ∀ x, ContinuousOn (fun y => g (x, y)) (Icc c d) := fun x =>
    (continuousOn_const (c := σ x • v)).add (hτ.smul (continuousOn_const (c := w)))
  rw [boxTurn, pathTurn_of_re_pos hab (hcx c) fun x _ => r₁ (x, c) hτc,
    pathTurn_of_re_pos hcd (hcy b) fun y _ => r₂ (b, y) hσb,
    pathTurn_of_re_pos hab (hcx d) fun x _ => r₃ (x, d) hτd,
    pathTurn_of_re_pos hcd (hcy a) fun y _ => r₄ (a, y) hσa]
  -- the four corners
  have hq : 0 < (-z⁻¹).im := by simpa using hzi
  have k₁ : I / v = z * (I / w) := by rw [hz]; field_simp
  have k₂ : I / w = -z⁻¹ * (-I / v) := by rw [hz]; field_simp
  have k₃ : -I / v = z * (-I / w) := by rw [hz]; field_simp
  have k₄ : -I / w = -z⁻¹ * (I / v) := by rw [hz]; field_simp
  have c₁ := log_mul_of_re_pos hzim (r₂ (b, c) hσb) (by rw [← mul_assoc, ← k₁]; exact r₁ (b, c) hτc)
  have c₂ := log_mul_of_re_pos hq (r₃ (b, d) hτd) (by rw [← mul_assoc, ← k₂]; exact r₂ (b, d) hσb)
  have c₃ := log_mul_of_re_pos hzim (r₄ (a, d) hσa) (by rw [← mul_assoc, ← k₃]; exact r₃ (a, d) hτd)
  have c₄ := log_mul_of_re_pos hq (r₁ (a, c) hτc) (by rw [← mul_assoc, ← k₄]; exact r₄ (a, c) hσa)
  rw [← mul_assoc, ← k₁] at c₁
  rw [← mul_assoc, ← k₂] at c₂
  rw [← mul_assoc, ← k₃] at c₃
  rw [← mul_assoc, ← k₄] at c₄
  have hsum : log z + log (-z⁻¹) = π * I := by
    rw [← log_neg_one, ← log_mul hz0 (neg_ne_zero.2 (inv_ne_zero hz0)),
      mul_neg, mul_inv_cancel₀ hz0]
    have h₁ := arg_nonneg_iff.2 hzim.le
    have h₂ := arg_nonneg_iff.2 hq.le
    refine ⟨by linarith [Real.pi_pos], ?_⟩
    rw [arg_neg_eq_arg_add_pi_of_im_neg hzi, arg_inv, if_neg fun e => by
      rw [arg_eq_pi_iff] at e; linarith [e.2]]
    linarith
  linear_combination c₁ + c₂ + c₃ + c₄ + 2 * hsum

end FloerLinks.OnePigment.MoveWrithe

end
