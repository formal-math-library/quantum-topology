import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Base
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.NoetherianSpace

noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open ModularFunctor.LabelSet
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction

namespace Stars

/-- the point at t / N turns of the unit circle -/
def ζ (N : ℕ) (t : ℝ) : ℂ := (Circle.exp (2 * π * t / N) : ℂ)

/-- the weights of the point (1 - a) ζ (i + u) of the star of v -/
def W {V : Type} {N : ℕ} [NeZero N] (v : V) (p : Fin N → V) (i : Fin N) (a u : ℝ) : V → ℝ :=
  fun y => if y = v then a else if y = p i then (1 - a) * (1 - u)
    else if y = p (i + 1) then (1 - a) * u else 0

lemma norm_ζ (N : ℕ) (t : ℝ) : ‖ζ N t‖ = 1 := Circle.norm_coe _

lemma ζ_add_nat {N : ℕ} (hN : 0 < N) (t : ℝ) (m : ℕ) : ζ N (t + N * m) = ζ N t := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have : 2 * π * (t + N * m) / N = 2 * π * t / N + ((m : ℤ) : ℝ) * (2 * π) := by
    field_simp; push_cast; ring
  simp only [ζ, this, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

lemma ζ_mod {N : ℕ} (hN : 0 < N) (k : ℕ) (u : ℝ) :
    ζ N (((k % N : ℕ) : ℝ) + u) = ζ N ((k : ℝ) + u) := by
  have hk : (k : ℝ) = ((k % N : ℕ) : ℝ) + N * ((k / N : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div k N).symm
  rw [hk, show ((k % N : ℕ) : ℝ) + N * ((k / N : ℕ) : ℝ) + u =
    (((k % N : ℕ) : ℝ) + u) + N * ((k / N : ℕ) : ℝ) by ring, ζ_add_nat hN]

lemma fin_val_succ {N : ℕ} [NeZero N] (i : Fin N) :
    ((i + 1 : Fin N) : ℕ) = ((i : ℕ) + 1) % N := by
  rw [Fin.val_add]; simp

lemma ζ_succ {N : ℕ} [NeZero N] (i : Fin N) :
    ζ N ((((i + 1 : Fin N) : ℕ) : ℝ) + 0) = ζ N (((i : ℕ) : ℝ) + 1) := by
  rw [fin_val_succ, ζ_mod (Nat.pos_of_neZero N)]; push_cast; ring_nf

lemma fin_ne_succ {N : ℕ} [NeZero N] (hN : 3 ≤ N) (i : Fin N) : i + 1 ≠ i := by
  intro h
  have := congrArg Fin.val h
  rw [fin_val_succ] at this
  have hi := i.isLt
  rcases Nat.lt_or_ge ((i : ℕ) + 1) N with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at this; omega
  · rw [show (i : ℕ) + 1 = N by omega, Nat.mod_self] at this; omega

lemma fin_ne_succ2 {N : ℕ} [NeZero N] (hN : 3 ≤ N) (i : Fin N) : i + 1 + 1 ≠ i := by
  intro h
  have := congrArg Fin.val h
  rw [fin_val_succ, fin_val_succ] at this
  have hi := i.isLt
  rcases Nat.lt_or_ge ((i : ℕ) + 1) N with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at this
    rcases Nat.lt_or_ge ((i : ℕ) + 1 + 1) N with h2 | h2
    · rw [Nat.mod_eq_of_lt h2] at this; omega
    · rw [show (i : ℕ) + 1 + 1 = N by omega, Nat.mod_self] at this; omega
  · rw [show (i : ℕ) + 1 = N by omega, Nat.mod_self] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega

lemma rep_ex {N : ℕ} (hN : 0 < N) (z : ℂ) (hz : ‖z‖ ≤ 1) : ∃ (i : Fin N) (a u : ℝ),
    a ∈ Icc (0 : ℝ) 1 ∧ u ∈ Icc (0 : ℝ) 1 ∧ z = ((1 - a : ℝ) : ℂ) * ζ N ((i : ℕ) + u) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set θ := toIcoMod Real.two_pi_pos 0 (arg z) with hθdef
  have hθ : θ ∈ Ico 0 (0 + 2 * π) := toIcoMod_mem_Ico _ _ _
  rw [zero_add] at hθ
  set τ := N * θ / (2 * π) with hτ
  have hτ0 : 0 ≤ τ := by have := hθ.1; positivity
  have hτN : τ < N := by
    rw [hτ, div_lt_iff₀ Real.two_pi_pos]; nlinarith [hθ.2]
  refine ⟨⟨⌊τ⌋₊, (Nat.floor_lt hτ0).mpr hτN⟩, 1 - ‖z‖, τ - ⌊τ⌋₊,
    ⟨by linarith, by linarith [norm_nonneg z]⟩,
    ⟨by linarith [Nat.floor_le hτ0], by linarith [Nat.lt_floor_add_one τ]⟩, ?_⟩
  have e1 : 2 * π * (((⌊τ⌋₊ : ℕ) : ℝ) + (τ - ⌊τ⌋₊)) / N = θ := by
    rw [hτ]; field_simp; ring
  have e2 : Circle.exp θ = Circle.exp (arg z) := by
    rw [hθdef, toIcoMod, zsmul_eq_mul, Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one]
  simp only [ζ, e1, e2, Circle.coe_exp]
  push_cast
  rw [sub_sub_cancel, norm_mul_exp_arg_mul_I]

lemma core {N : ℕ} (hN : 0 < N) (i i' : Fin N) (u u' : ℝ) (hu : u ∈ Ico (0 : ℝ) 1)
    (hu' : u' ∈ Ico (0 : ℝ) 1) (h : ζ N ((i : ℕ) + u) = ζ N ((i' : ℕ) + u')) :
    i = i' ∧ u = u' := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h' : Circle.exp (2 * π * ((i : ℕ) + u) / N) = Circle.exp (2 * π * ((i' : ℕ) + u') / N) :=
    Subtype.ext h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h'
  have hm' : ((i : ℕ) : ℝ) + u = (i' : ℕ) + u' + m * N := by
    have hπ := Real.pi_pos
    field_simp at hm
    nlinarith [hm]
  have hi : ((i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
  have hi' : ((i' : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast i'.isLt
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h0' : (0 : ℝ) ≤ (i' : ℕ) := Nat.cast_nonneg _
  have hm1 : (m : ℝ) < 1 := by
    by_contra hc; replace hc := not_lt.mp hc; nlinarith [hu.1, hu.2, hu'.1, hu'.2]
  have hm2 : (-1 : ℝ) < m := by
    by_contra hc; replace hc := not_lt.mp hc; nlinarith [hu.1, hu.2, hu'.1, hu'.2]
  have hm0 : m = 0 := by
    have a1 : m < 1 := by exact_mod_cast hm1
    have a2 : -1 < m := by exact_mod_cast hm2
    omega
  rw [hm0] at hm'
  simp only [Int.cast_zero, zero_mul, add_zero] at hm'
  have hii : i = i' := by
    apply Fin.ext
    by_contra hc
    rcases Nat.lt_or_gt_of_ne hc with hc | hc
    · have : ((i : ℕ) : ℝ) + 1 ≤ (i' : ℕ) := by exact_mod_cast hc
      linarith [hu.2, hu'.1]
    · have : ((i' : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hc
      linarith [hu'.2, hu.1]
  subst hii
  exact ⟨rfl, by linarith⟩

section weights
variable {V : Type} {N : ℕ} [NeZero N] (v : V) (p : Fin N → V)

lemma W_one (hN : 3 ≤ N) (hp : Function.Injective p) (hpv : ∀ i, p i ≠ v) (i : Fin N)
    (a : ℝ) : W v p i a 1 = W v p (i + 1) a 0 := by
  have h1 : p (i + 1) ≠ p i := hp.ne (fin_ne_succ hN i)
  have h2 : p (i + 1 + 1) ≠ p i := hp.ne (fin_ne_succ2 hN i)
  funext y
  simp only [W]
  by_cases hv : y = v
  · simp [hv]
  by_cases hi : y = p i
  · subst hi; simp [hpv, h1.symm, h2.symm]
  by_cases hi1 : y = p (i + 1)
  · subst hi1; simp [hpv, h1]
  simp [hv, hi, hi1]

lemma W_apex (i i' : Fin N) (u u' : ℝ) : W v p i 1 u = W v p i' 1 u' := by
  funext y; simp [W]

lemma W_nonneg (i : Fin N) (a u : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) (y : V) :
    0 ≤ W v p i a u y := by
  have h1 : 0 ≤ 1 - a := by linarith [ha.2]
  have h2 : 0 ≤ 1 - u := by linarith [hu.2]
  simp only [W]
  split_ifs
  · exact ha.1
  · exact mul_nonneg h1 h2
  · exact mul_nonneg h1 hu.1
  · exact le_rfl

lemma W_supp (i : Fin N) (a u : ℝ) (y : V) (h0 : y ≠ v) (h1 : y ≠ p i)
    (h2 : y ≠ p (i + 1)) : W v p i a u y = 0 := by
  simp [W, h0, h1, h2]

lemma sum_three [Fintype V] (w : V → ℝ) (a b c : V) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hw : ∀ y, y ≠ a → y ≠ b → y ≠ c → w y = 0) :
    ∑ y, w y = w a + w b + w c := by
  rw [← Finset.sum_subset (Finset.subset_univ {a, b, c}) (fun y _ hy => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact hw y hy.1 hy.2.1 hy.2.2)]
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, add_assoc]

lemma W_sum [Fintype V] (hN : 3 ≤ N) (hp : Function.Injective p) (hpv : ∀ i, p i ≠ v)
    (i : Fin N) (a u : ℝ) : ∑ y, W v p i a u y = 1 := by
  have h1 : p (i + 1) ≠ p i := hp.ne (fin_ne_succ hN i)
  rw [sum_three _ v (p i) (p (i + 1)) (hpv i).symm (hpv (i + 1)).symm h1.symm
    (W_supp v p i a u)]
  rw [show W v p i a u v = a by simp [W], show W v p i a u (p i) = (1 - a) * (1 - u) by
    simp [W, hpv], show W v p i a u (p (i + 1)) = (1 - a) * u by simp [W, hpv, h1]]
  ring

/-- every representation can be moved to one with u < 1 -/
lemma norm_rep (hN : 3 ≤ N) (hp : Function.Injective p) (hpv : ∀ i, p i ≠ v) (i : Fin N)
    (a u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ∃ (i' : Fin N) (u' : ℝ), u' ∈ Ico (0 : ℝ) 1 ∧
      ζ N ((i' : ℕ) + u') = ζ N ((i : ℕ) + u) ∧ W v p i' a u' = W v p i a u := by
  rcases lt_or_eq_of_le hu.2 with h | h
  · exact ⟨i, u, ⟨hu.1, h⟩, rfl, rfl⟩
  · subst h
    exact ⟨i + 1, 0, ⟨le_rfl, one_pos⟩, ζ_succ i, (W_one v p hN hp hpv i a).symm⟩

lemma W_eq (hN : 3 ≤ N) (hp : Function.Injective p) (hpv : ∀ i, p i ≠ v) (i i' : Fin N)
    (a a' u u' : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (ha' : a' ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hu' : u' ∈ Icc (0 : ℝ) 1)
    (h : ((1 - a : ℝ) : ℂ) * ζ N ((i : ℕ) + u) = ((1 - a' : ℝ) : ℂ) * ζ N ((i' : ℕ) + u')) :
    W v p i a u = W v p i' a' u' := by
  have hn := congrArg norm h
  simp only [norm_mul, norm_ζ, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ha.2), abs_of_nonneg (sub_nonneg.mpr ha'.2)] at hn
  have haa : a = a' := by linarith
  subst haa
  by_cases ha1 : a = 1
  · subst ha1; exact W_apex v p _ _ _ _
  have hne : ((1 - a : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; intro h0; exact ha1 (by linarith)
  have hz := mul_left_cancel₀ hne h
  obtain ⟨j, s, hs, hjs, hW⟩ := norm_rep v p hN hp hpv i a u hu
  obtain ⟨j', s', hs', hjs', hW'⟩ := norm_rep v p hN hp hpv i' a u' hu'
  obtain ⟨rfl, rfl⟩ := core (Nat.pos_of_neZero N) j j' s s' hs hs'
    (by rw [hjs, hjs', hz])
  rw [← hW, ← hW']

lemma z_eq (hN : 3 ≤ N) (hp : Function.Injective p) (hpv : ∀ i, p i ≠ v) (i i' : Fin N)
    (a a' u u' : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hu' : u' ∈ Icc (0 : ℝ) 1) (h : W v p i a u = W v p i' a' u') :
    ((1 - a : ℝ) : ℂ) * ζ N ((i : ℕ) + u) = ((1 - a' : ℝ) : ℂ) * ζ N ((i' : ℕ) + u') := by
  have haa : a = a' := by simpa [W] using congrFun h v
  subst haa
  by_cases ha1 : a = 1
  · subst ha1; simp
  have ha1' : 0 < 1 - a := by
    rcases lt_or_eq_of_le ha.2 with h' | h'
    · linarith
    · exact absurd h' ha1
  obtain ⟨j, s, hs, hjs, hW⟩ := norm_rep v p hN hp hpv i a u hu
  obtain ⟨j', s', hs', hjs', hW'⟩ := norm_rep v p hN hp hpv i' a u' hu'
  rw [← hjs, ← hjs']
  rw [← hW, ← hW'] at h
  have hsj : 0 < (1 - a) * (1 - s) := mul_pos ha1' (by linarith [hs.2])
  have hsj' : 0 < (1 - a) * (1 - s') := mul_pos ha1' (by linarith [hs'.2])
  have e1 := congrFun h (p j)
  by_cases hjj : j = j'
  · subst hjj
    have e2 := congrFun h (p (j + 1))
    have hne : p (j + 1) ≠ p j := hp.ne (fin_ne_succ hN j)
    simp only [W, if_neg (hpv (j + 1)), if_neg hne, ↓reduceIte] at e2
    have : s = s' := by
      have := mul_left_cancel₀ ha1'.ne' e2
      exact this
    rw [this]
  by_cases hj : j = j' + 1
  · subst hj
    have e2 := congrFun h (p j')
    have hne1 : p j' ≠ p (j' + 1) := hp.ne (fin_ne_succ hN j').symm
    have hne2 : p j' ≠ p (j' + 1 + 1) := hp.ne (fin_ne_succ2 hN j').symm
    simp only [W, if_neg (hpv j'), if_neg hne1, if_neg hne2, ↓reduceIte] at e2
    linarith
  · have hne1 : p j ≠ p j' := hp.ne hjj
    have hne2 : p j ≠ p (j' + 1) := hp.ne hj
    simp only [W, if_neg (hpv j), if_neg hne1, if_neg hne2, ↓reduceIte] at e1
    linarith

end weights

/-- the parametrisation of the closed unit disc by N sectors -/
def q (N : ℕ) (x : Fin N × unitInterval × unitInterval) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨((1 - x.2.1 : ℝ) : ℂ) * ζ N ((x.1 : ℕ) + x.2.2), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_ζ, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr x.2.1.2.2)]
    linarith [x.2.1.2.1]⟩

lemma q_cont (N : ℕ) : Continuous (q N) := by
  apply Continuous.subtype_mk
  apply continuous_prod_of_discrete_left.mpr
  intro i
  simp only [ζ]
  fun_prop

lemma q_surj {N : ℕ} (hN : 0 < N) : Function.Surjective (q N) := by
  intro z
  obtain ⟨i, a, u, ha, hu, h⟩ := rep_ex hN z (by
    have := z.2; rwa [Metric.mem_closedBall, dist_zero_right] at this)
  exact ⟨(i, ⟨a, ha⟩, ⟨u, hu⟩), Subtype.ext h.symm⟩

lemma q_quot {N : ℕ} (hN : 0 < N) : IsQuotientMap (q N) :=
  IsQuotientMap.of_surjective_continuous (q_surj hN) (q_cont N)

end Stars

open StandardSurfaceConstruction.Stars in
theorem starDisc : RealFacts → StarDisc := by
  intro hRF V ι _ K Y R v N _ p hK hN hp hpv hlink
  obtain ⟨-, h2, h3, h4, -, -⟩ := hRF V ι K Y R hK
  have hN0 : 0 < N := by omega
  let Wx : Fin N × unitInterval × unitInterval → V → ℝ := fun x => W v p x.1 x.2.1 x.2.2
  have hqW : ∀ x x', q N x = q N x' → Wx x = Wx x' := fun x x' h =>
    W_eq v p hN hp hpv _ _ _ _ _ _ x.2.1.2 x'.2.1.2 x.2.2.2 x'.2.2.2 (congrArg Subtype.val h)
  have hWq : ∀ x x', Wx x = Wx x' → q N x = q N x' := fun x x' h =>
    Subtype.ext (z_eq v p hN hp hpv _ _ _ _ _ _ x.2.1.2 x.2.2.2 x'.2.2.2 h)
  obtain ⟨r, hr⟩ : ∃ r : Metric.closedBall (0 : ℂ) 1 → Fin N × unitInterval × unitInterval,
      ∀ z, q N (r z) = z := ⟨fun z => Classical.choose (q_surj hN0 z),
    fun z => Classical.choose_spec (q_surj hN0 z)⟩
  have hWt : ∀ x, Wx (r (q N x)) = Wx x := fun x => hqW _ _ (hr _)
  have hpt : ∀ x, ∃ y, R.IsPt y (Wx x) := by
    intro x
    have hne : p (x.1 + 1) ≠ p x.1 := hp.ne (fin_ne_succ hN x.1)
    have hf : K.pos ![v, p x.1, p (x.1 + 1)] ∨ K.pos ![v, p (x.1 + 1), p x.1] :=
      (hlink _ _).2 ⟨x.1, Or.inl ⟨rfl, rfl⟩⟩
    have hs : ∀ f : Fin 3 → V, (f = ![v, p x.1, p (x.1 + 1)] ∨ f = ![v, p (x.1 + 1), p x.1]) →
        ∀ y, y ∉ range f → Wx x y = 0 := by
      rintro f hf y hy
      apply W_supp
      all_goals
        intro hc; apply hy
        rcases hf with rfl | rfl
        · first | exact ⟨0, hc.symm⟩ | exact ⟨1, hc.symm⟩ | exact ⟨2, hc.symm⟩
        · first | exact ⟨0, hc.symm⟩ | exact ⟨2, hc.symm⟩ | exact ⟨1, hc.symm⟩
    rcases hf with hf | hf
    · exact h2 _ _ (W_nonneg v p _ _ _ x.2.1.2 x.2.2.2) (W_sum v p hN hp hpv _ _ _) hf
        (hs _ (Or.inl rfl))
    · exact h2 _ _ (W_nonneg v p _ _ _ x.2.1.2 x.2.2.2) (W_sum v p hN hp hpv _ _ _) hf
        (hs _ (Or.inr rfl))
  obtain ⟨D0, hD0⟩ : ∃ D0 : Metric.closedBall (0 : ℂ) 1 → Y.carrier,
      ∀ z, R.IsPt (D0 z) (Wx (r z)) :=
    ⟨fun z => Classical.choose (hpt (r z)), fun z => Classical.choose_spec (hpt (r z))⟩
  have hWc : ∀ y, Continuous fun z => Wx (r z) y := by
    intro y
    apply (q_quot hN0).continuous_iff.mpr
    have : ((fun z => Wx (r z) y) ∘ q N) = fun x => Wx x y := funext fun x => by
      simp only [Function.comp, hWt]
    rw [this]
    apply continuous_prod_of_discrete_left.mpr
    intro i
    simp only [Wx, W]
    split_ifs <;> fun_prop
  have hg : Continuous fun z => Y.pl.homeo.symm (D0 z) := by
    apply continuous_induced_rng.2
    have : (Subtype.val ∘ fun z => Y.pl.homeo.symm (D0 z)) =
        fun z => ∑ y, Wx (r z) y • R.vtx y := funext fun z => (hD0 z).2.2
    rw [this]
    exact continuous_finsetSum _ fun y _ => (hWc y).smul continuous_const
  have hDc : Continuous D0 := by
    have : D0 = fun z => Y.pl.homeo (Y.pl.homeo.symm (D0 z)) := by simp
    rw [this]; exact Y.pl.homeo.continuous.comp hg
  refine ⟨⟨D0, hDc⟩, ?_, ?_, ?_⟩
  · intro z z' h
    have e : Wx (r z) = Wx (r z') := h4 _ _ _ (hD0 z)
      (by have h' : D0 z = D0 z' := h; rw [h']; exact hD0 z')
    rw [← hr z, ← hr z', hWq _ _ e]
  · intro x w hx
    constructor
    · rintro ⟨z, rfl⟩
      have e : w = Wx (r z) := h4 _ _ _ hx (hD0 z)
      exact ⟨(r z).1, fun y h0 h1 h2 => by rw [e]; exact W_supp v p _ _ _ y h0 h1 h2⟩
    · rintro ⟨i, hi⟩
      have hne : p (i + 1) ≠ p i := hp.ne (fin_ne_succ hN i)
      have hsum := sum_three w v (p i) (p (i + 1)) (hpv i).symm (hpv (i + 1)).symm hne.symm hi
      rw [hx.2.1] at hsum
      have hw0 := hx.1
      have ha : w v ∈ Icc (0 : ℝ) 1 := ⟨hw0 v, by linarith [hw0 (p i), hw0 (p (i + 1))]⟩
      obtain ⟨u, hu, hwu⟩ : ∃ u ∈ Icc (0 : ℝ) 1, w = W v p i (w v) u := by
        rcases lt_or_eq_of_le ha.2 with h1 | h1
        · have hpos : 0 < 1 - w v := by linarith
          refine ⟨w (p (i + 1)) / (1 - w v), ⟨div_nonneg (hw0 _) hpos.le,
            (div_le_one hpos).mpr (by linarith [hw0 (p i)])⟩, ?_⟩
          funext y
          simp only [W]
          by_cases hv : y = v
          · simp [hv]
          by_cases hb : y = p i
          · subst hb; simp only [if_neg (hpv i), ↓reduceIte]; field_simp; linarith
          by_cases hc : y = p (i + 1)
          · subst hc; simp only [if_neg (hpv (i + 1)), if_neg hne, ↓reduceIte]; field_simp
          · simp only [if_neg hv, if_neg hb, if_neg hc]; exact hi y hv hb hc
        · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
          have hb0 : w (p i) = 0 := by linarith [hw0 (p i), hw0 (p (i + 1))]
          have hc0 : w (p (i + 1)) = 0 := by linarith [hw0 (p i), hw0 (p (i + 1))]
          funext y
          simp only [W, h1, sub_self, zero_mul]
          by_cases hv : y = v
          · simp [hv, h1]
          · simp only [if_neg hv]
            split_ifs with hb hc
            · rw [hb, hb0]
            · rw [hc, hc0]
            · exact hi y hv hb hc
      let x0 : Fin N × unitInterval × unitInterval := (i, ⟨w v, ha⟩, ⟨u, hu⟩)
      refine ⟨q N x0, h3 _ _ w ?_ hx⟩
      have := hD0 (q N x0)
      rw [hWt] at this
      rw [hwu]
      exact this
  · intro i a u z ha hu hz
    have e : z = q N (i, ⟨a, ha⟩, ⟨u, hu⟩) := Subtype.ext hz
    have := hD0 z
    rw [e, hWt] at this
    rw [e]
    exact this

end StandardSurfaceConstruction

end
