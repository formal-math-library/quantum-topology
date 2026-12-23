/-
Pulled tight curves, periodic ones included, have embedded lifts.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.PeriodicMeeting
import Canon.Lemmas.BorderedFloer.CurvePosition.PulledTight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Embedded lifts of pulled tight curves

The class of a curve that is not null-homotopic is the `n`-th power of a primitive one.  A line or
deep horocycle of the primitive element run round `n` times with a small wobble meets each
translate off its axis once, and each translate along the axis by a power of the primitive element
twice in every period, as often as every lift of the class has to.  So a pulled tight curve has no
further meetings and its lifts are embedded.

## Main results

* `BorderedFloer.CurvePosition.exists_isPrimitive_pow`: powers of primitive elements.
* `BorderedFloer.CurvePosition.exists_periodic_model`: the positions described above.
* `BorderedFloer.CurvePosition.injective_lift_of_minimal`: embedded lifts.
* `BorderedFloer.CurvePosition.finite_selfIntersections_of_minimal`: finitely many double points.
-/

open Set Filter Topology Real
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurvePosition

open PuncturedTorus

/-! ### Powers of primitive elements -/

/-- A proper power is longer than its root. -/
theorem norm_lt_norm_pow {g : FreeGroup (Fin 2)} (hg : g ≠ 1) {n : ℕ} (hn : 2 ≤ n) :
    g.norm < (g ^ n).norm := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set C := FreeGroup.reduceCyclically.conjugator g.toWord
  set R := FreeGroup.reduceCyclically g.toWord
  have he : C ++ R ++ FreeGroup.invRev C = g.toWord :=
    FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically g.toWord
  have hR : R ≠ [] := fun e => hg (by
    rw [← FreeGroup.mk_toWord (x := g), ← he, e, List.append_nil, ← FreeGroup.mul_mk,
      ← FreeGroup.inv_mk, mul_inv_cancel])
  have hlen := List.length_pos_of_ne_nil hR
  have hlen' := congrArg List.length he
  rw [FreeGroup.norm, FreeGroup.norm, FreeGroup.toWord_pow,
    FreeGroup.reduceCyclically.reduce_flatten_replicate_succ FreeGroup.isReduced_toWord, ← hlen']
  simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
    smul_eq_mul, C, R] at hlen ⊢
  nlinarith

/-- A nonneutral element is a power of a primitive one. -/
theorem exists_isPrimitive_pow {W : FreeGroup (Fin 2)} (hW : W ≠ 1) :
    ∃ (V : FreeGroup (Fin 2)) (n : ℕ), n ≠ 0 ∧ IsPrimitive V ∧ W = V ^ n := by
  induction h : W.norm using Nat.strong_induction_on generalizing W with
  | _ N ih =>
    by_cases hp : IsPrimitive W
    · exact ⟨W, 1, one_ne_zero, hp, (pow_one W).symm⟩
    simp only [IsPrimitive, not_forall, not_not] at hp
    obtain ⟨g, k, hk, e⟩ := hp
    have hg : g ≠ 1 := fun e' => hW (by rw [e, e', one_pow])
    obtain ⟨V, n, hn, hV, e'⟩ := ih g.norm (by rw [← h, e]; exact norm_lt_norm_pow hg hk) hg rfl
    exact ⟨V, n * k, Nat.mul_ne_zero hn (by omega), hV, by rw [e, e', pow_mul]⟩

/-- The axis of a power. -/
def Axis.pow {V : FreeGroup (Fin 2)} (A : Axis V) {n : ℕ} (hn : n ≠ 0) : Axis (V ^ n) where
  e := A.e
  f := A.f
  h := A.h
  ℓ := n * A.ℓ
  N := A.N
  size := A.size
  form_ee := A.form_ee
  form_ff := A.form_ff
  form_hh := A.form_hh
  form_ef := A.form_ef
  form_eh := A.form_eh
  form_fh := A.form_fh
  timelike_f := A.timelike_f
  cr_ef := A.cr_ef
  ℓ_ne := mul_ne_zero (Nat.cast_ne_zero.2 hn) A.ℓ_ne
  boost_e := by rw [← zpow_natCast]; exact (A.boost_zpow n).1
  boost_f := by
    rw [← zpow_natCast, ← A.pt_zero, (A.boost_zpow n).2, zero_add, A.pt_zero]
    simp [Axis.pt, mul_comm]
  boost_h := by
    rw [← zpow_natCast, A.boost_h_of_shift (A.boost_zpow n).2]
    simp [mul_comm]
  integral := A.integral
  size_pos := A.size_pos
  N_eq := A.N_eq

/-- The graphs over the axis of a power are those over the axis run round several times. -/
theorem Axis.pow_strip_line {V : FreeGroup (Fin 2)} (A : Axis V) {n : ℕ} (hn : n ≠ 0)
    (σ : ℝ → ℝ) : (A.pow hn).strip.line σ = (A.strip.pow hn).line σ := by
  funext t
  show pr ((A.pow hn).point (t, σ t)) = pr (A.point (n * t, σ t))
  simp only [Axis.point, Axis.pt, Axis.pow]
  ring_nf

/-! ### The count -/

/-- Two meetings of the wobble in one period with shifts that differ by whole periods and with the
second time in one half of the period are one. -/
theorem eq_of_sin_eq {s t s' t' : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (hs' : s' ∈ Ico (0 : ℝ) 1) (ht' : t' ∈ Ico (0 : ℝ) 1)
    (h : sin (2 * π * s) = sin (2 * π * t)) (hne : ∀ k : ℤ, s - t ≠ k)
    (h' : sin (2 * π * s') = sin (2 * π * t')) (hne' : ∀ k : ℤ, s' - t' ≠ k)
    (hk : ∃ k : ℤ, (s - t) - (s' - t') = k) (hhalf : t < 1 / 2 ↔ t' < 1 / 2) :
    s = s' ∧ t = t' := by
  have key : ∀ {s t : ℝ}, sin (2 * π * s) = sin (2 * π * t) → (∀ k : ℤ, s - t ≠ k) →
      ∃ j : ℤ, s + t = j + 1 / 2 := fun {s t} h hne => by
    obtain ⟨j, hj | hj⟩ := Real.sin_eq_sin_iff.1 h
    · refine absurd ?_ (hne (-j))
      push_cast
      have : 2 * π * (t - s - j) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left (by positivity)
      linarith
    · refine ⟨j, ?_⟩
      have : 2 * π * (t + s - j - 1 / 2) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left (by positivity)
      linarith
  obtain ⟨j, hj⟩ := key h hne
  obtain ⟨j', hj'⟩ := key h' hne'
  obtain ⟨k, hk⟩ := hk
  obtain ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩, ⟨hs0', hs1'⟩, ⟨ht0', ht1'⟩⟩ := hs, ht, hs', ht'
  have h2 : 2 * (t - t') = ((j - j' - k : ℤ) : ℝ) := by push_cast; linarith
  have hlt : |2 * (t - t')| < 1 := by
    rw [abs_lt]
    by_cases hb : t < 1 / 2
    · have := hhalf.1 hb
      constructor <;> linarith
    · have hb' := not_lt.1 fun hc => hb (hhalf.2 hc)
      rw [not_lt] at hb
      constructor <;> linarith
  rw [h2] at hlt
  have h0 : j - j' - k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  rw [h0, Int.cast_zero] at h2
  have htt : t = t' := by linarith
  have hk' : (k : ℝ) = s - s' := by linarith
  have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by
    have : |(k : ℝ)| < 1 := by rw [hk', abs_lt]; constructor <;> linarith
    exact_mod_cast this)
  rw [hk0, Int.cast_zero] at hk'
  exact ⟨by linarith, htt⟩

/-- A wobbling line of `V` run round `n` times, whose translates off the powers of `V` meet it once
and only where every lift of the `n`-th power meets them: it has finitely many double points, and
lifts with no more are embedded. -/
theorem Strip.periodic_model_spec {V : FreeGroup (Fin 2)} (S : Strip V) (hV : V ≠ 1) {n : ℕ}
    (hn : n ≠ 0) {σ : ℝ → ℝ} (hσ : Continuous σ) (hσ1 : Function.Periodic σ 1)
    (hsin : ∀ s t, σ s = σ t → sin (2 * π * s) = sin (2 * π * t))
    (hmeet : ∀ g, (∀ m : ℤ, g ≠ V ^ m) → ∀ s t,
      (S.pow hn).line σ s = act g ((S.pow hn).line σ t) →
        (∀ s' t', (S.pow hn).line σ s' = act g ((S.pow hn).line σ t') → s' = s ∧ t' = t) ∧
          ∀ L', IsEquivariantCurve (V ^ n) L' → ∃ s' t', L' s' = act g (L' t')) :
    (selfIntersections fun t => proj ((S.pow hn).line σ t)).Finite ∧
      ∀ (L' γ : ℝ → ℝ × ℝ) (c : ℤ × ℤ), IsEquivariantCurve (V ^ n) L' →
        (∀ t, proj (L' t) = γ t + latticePoint c) →
        (selfIntersections γ).encard ≤
          (selfIntersections fun t => proj ((S.pow hn).line σ t)).encard →
        Function.Injective L' := by
  classical
  set L := (S.pow hn).line σ
  set M := selfMeetings fun t => proj (L t)
  have hL : IsEquivariantCurve (V ^ n) L := (S.pow hn).isEquivariantCurve_line hσ hσ1
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hinj : ∀ a b : ℤ, V ^ a = V ^ b → a = b := fun a b e => by
    by_contra hne
    refine hV ((IsMulTorsionFree.zpow_eq_one_iff_left (sub_ne_zero.2 hne)).1 ?_)
    rw [zpow_sub, e, mul_inv_cancel]
  have hpow : ∀ a : ℤ, (V ^ n) ^ a = V ^ ((n : ℤ) * a) := fun a => by rw [zpow_mul, zpow_natCast]
  have hB : ∀ x ∈ M, ∀ m : ℤ, L x.1 = act (V ^ m) (L x.2) →
      x.1 = x.2 + m / n ∧ sin (2 * π * x.1) = sin (2 * π * x.2) ∧ ∀ k : ℤ, x.1 - x.2 ≠ k := by
    intro x hx m e
    rw [show L x.2 = (S.pow hn).toFun (x.2, σ x.2) from rfl, S.pow_act_zpow_toFun hn] at e
    have e' := congrArg (S.pow hn).coord e
    rw [(S.pow hn).coord_toFun, show L x.1 = (S.pow hn).toFun (x.1, σ x.1) from rfl,
      (S.pow hn).coord_toFun, Prod.mk.injEq] at e'
    refine ⟨e'.1, hsin _ _ e'.2, fun k hk => ?_⟩
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hne, -⟩ := hx
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by
      have : |(k : ℝ)| < 1 := by rw [← hk, abs_lt]; constructor <;> linarith
      exact_mod_cast this)
    rw [hk0, Int.cast_zero] at hk
    exact hne (by linarith)
  have hfin : M.Finite := by
    refine Set.Finite.subset ((finite_translates_meeting hL hL).biUnion fun g _ =>
      (?_ : {x ∈ M | L x.1 = act g (L x.2)}.Finite)) fun x hx => ?_
    · by_cases hg : ∃ m : ℤ, g = V ^ m
      · obtain ⟨m, rfl⟩ := hg
        refine Set.Finite.of_finite_image (f := fun x : ℝ × ℝ => decide (x.2 < 1 / 2))
          (Set.toFinite _) ?_
        intro x hx y hy e
        obtain ⟨a1, a2, a3⟩ := hB x hx.1 m hx.2
        obtain ⟨b1, b2, b3⟩ := hB y hy.1 m hy.2
        obtain ⟨u, v⟩ := eq_of_sin_eq hx.1.1 hx.1.2.1 hy.1.1 hy.1.2.1 a2 a3 b2 b3
          ⟨0, by push_cast; linarith⟩ (decide_eq_decide.1 e)
        exact Prod.ext u v
      · push Not at hg
        refine Set.Subsingleton.finite fun x hx y hy => ?_
        obtain ⟨u, v⟩ := (hmeet g hg _ _ hx.2).1 _ _ hy.2
        exact Prod.ext u.symm v.symm
    · obtain ⟨⟨a, b⟩, ⟨c, d⟩, -, p, hp⟩ := id hx
      obtain ⟨g, hg, -⟩ := (proj_eq_proj_add_iff (hL.2.1 x.1) (hL.2.1 x.2) p).1 hp
      exact mem_biUnion (x := g) ⟨x.1, ⟨a, b.le⟩, x.2, ⟨c, d.le⟩, hg⟩ ⟨hx, hg⟩
  have hfin' : (selfIntersections fun t => proj (L t)).Finite :=
    hfin.subset fun x ⟨h1, h2, h3, h4⟩ =>
      ⟨⟨h1, h2.trans h3⟩, ⟨h1.trans h2.le, h3⟩, h2.ne, h4⟩
  refine ⟨hfin', fun L' γ c hL' hγ hle => ?_⟩
  have hP : ∀ g, (∀ m : ℤ, g ≠ V ^ m) → ∀ k : ℤ, g ≠ (V ^ n) ^ k := fun g h k => by
    rw [hpow]
    exact h _
  obtain ⟨ι, hι1, hι2⟩ := exists_injOn_of_meet hL hL' hγ (P := fun g => ∀ m : ℤ, g ≠ V ^ m) hP
    (fun g a b h m e => h (-(n * a) + m - n * b) (by
      rw [hpow, hpow] at e
      rw [zpow_sub, zpow_add, ← e]
      group))
    (fun g hg s t e => ⟨(hmeet g hg s t e).1, (hmeet g hg s t e).2 L' hL'⟩)
  have hex : ∀ r : ℤ, ∃ p : Bool → ℝ × ℝ, ¬ (n : ℤ) ∣ r →
      (∀ b, L' (p b).1 = act (V ^ r) (L' (p b).2)) ∧
        ∀ b b', (Int.fract (p b).1, Int.fract (p b).2) =
          (Int.fract (p b').1, Int.fract (p b').2) → b = b' := by
    intro r
    by_cases hr : (n : ℤ) ∣ r
    · exact ⟨fun _ => 0, fun h => absurd hr h⟩
    obtain ⟨x, y, hx, hy, hne⟩ := S.exists_two_meetings hn hL' hr
    refine ⟨fun b => cond b x y, fun _ => ⟨fun b => by cases b <;> assumption, fun b b' e => ?_⟩⟩
    cases b <;> cases b' <;> first | rfl | exact absurd e hne | exact absurd e.symm hne
  choose p hp using hex
  set A := {x ∈ M | ∀ g, L x.1 = act g (L x.2) → ∀ m : ℤ, g ≠ V ^ m}
  have hnA : ∀ x ∈ M, x ∉ A → ∃ m : ℤ, L x.1 = act (V ^ m) (L x.2) ∧ ¬ (n : ℤ) ∣ m := by
    intro x hx hxA
    obtain ⟨g, hg, m, rfl⟩ : ∃ g, L x.1 = act g (L x.2) ∧ ∃ m : ℤ, g = V ^ m := by
      by_contra hc
      exact hxA ⟨hx, fun g hg m e => hc ⟨g, hg, m, e⟩⟩
    refine ⟨m, hg, ?_⟩
    rintro ⟨k, rfl⟩
    refine (hB x hx _ hg).2.2 k ?_
    rw [(hB x hx _ hg).1]
    push_cast
    field_simp
    ring
  choose! μ hμ hμn using hnA
  have hdvd : ∀ m : ℤ, ¬ (n : ℤ) ∣ m → ¬ (n : ℤ) ∣ m % n := fun m h h' =>
    h (Int.dvd_of_emod_eq_zero (by
      rw [← Int.emod_emod, Int.emod_eq_zero_of_dvd h']))
  set y : ℝ × ℝ → ℝ × ℝ := fun x => p (μ x % n) (decide (x.2 < 1 / 2))
  set κ : ℝ × ℝ → ℝ × ℝ := fun x =>
    if x ∈ A then ι x else (Int.fract (y x).1, Int.fract (y x).2)
  have hBm : ∀ x ∈ M, x ∉ A → κ x ∈ selfMeetings γ ∧
      ∃ k : ℤ, L' (κ x).1 = act (V ^ (μ x % n + n * k)) (L' (κ x).2) := by
    intro x hx hxA
    have hd := hdvd _ (hμn x hx hxA)
    obtain ⟨h1, h2⟩ := fract_mem_selfMeetings hL' hγ (g := V ^ (μ x % n))
      (fun k e => hd ⟨k, hinj _ _ (e.trans (hpow k))⟩) ((hp _ hd).1 _)
    simp only [κ, if_neg hxA]
    refine ⟨h1, ⌊(y x).2⌋ - ⌊(y x).1⌋, ?_⟩
    rw [hpow, hpow, ← zpow_neg, ← zpow_add, ← zpow_add] at h2
    convert h2 using 3
    ring
  have hκA : ∀ x ∈ A, κ x = ι x := fun x hx => if_pos hx
  refine injective_of_injOn (W := V ^ n) ?_ hfin' hL' hγ hle (ι := κ) (fun x hx => ?_)
    (fun x hx x' hx' e => ?_) fun x hx k e => ?_
  · intro e
    rw [← zpow_natCast, ← zpow_zero V] at e
    exact hn (by exact_mod_cast hinj _ _ e)
  · by_cases hxA : x ∈ A
    · rw [hκA x hxA]
      exact (hι1 hxA).1
    · exact (hBm x hx hxA).1
  · by_cases hxA : x ∈ A <;> by_cases hxA' : x' ∈ A
    · exact hι2 hxA hxA' (by rwa [← hκA x hxA, ← hκA x' hxA'])
    · obtain ⟨k, hk⟩ := (hBm x' hx' hxA').2
      rw [← e, hκA x hxA] at hk
      exact absurd rfl ((hι1 hxA).2 _ hk _)
    · obtain ⟨k, hk⟩ := (hBm x hx hxA).2
      rw [e, hκA x' hxA'] at hk
      exact absurd rfl ((hι1 hxA').2 _ hk _)
    · obtain ⟨k, hk⟩ := (hBm x hx hxA).2
      obtain ⟨k', hk'⟩ := (hBm x' hx' hxA').2
      rw [e] at hk
      have hkk := hinj _ _ (eq_of_act_eq (hL'.2.1 _) (hk.symm.trans hk'))
      have hmod : μ x % n = μ x' % n := by
        have := congrArg (· % (n : ℤ)) hkk
        simpa using this
      have hhalf : decide (x.2 < 1 / 2) = decide (x'.2 < 1 / 2) := by
        refine (hp _ (hdvd _ (hμn x' hx' hxA'))).2 _ _ ?_
        simp only [κ, if_neg hxA, if_neg hxA', y, hmod] at e
        exact e
      obtain ⟨j, hj⟩ : (n : ℤ) ∣ μ x - μ x' := Int.ModEq.dvd hmod.symm
      obtain ⟨a1, a2, a3⟩ := hB x hx _ (hμ x hx hxA)
      obtain ⟨b1, b2, b3⟩ := hB x' hx' _ (hμ x' hx' hxA')
      obtain ⟨u, v⟩ := eq_of_sin_eq hx.1 hx.2.1 hx'.1 hx'.2.1 a2 a3 b2 b3 ⟨j, by
        rw [a1, b1, add_sub_cancel_left, add_sub_cancel_left, ← sub_div, div_eq_iff hn',
          mul_comm]
        exact_mod_cast hj⟩ (decide_eq_decide.1 hhalf)
      exact Prod.ext u v
  · by_cases hxA : x ∈ A
    · rw [hκA x hxA, hpow] at e
      exact (hι1 hxA).2 _ e _ rfl
    · obtain ⟨j, hj⟩ := (hBm x hx hxA).2
      rw [hpow] at e
      have h := hinj _ _ (eq_of_act_eq (hL'.2.1 _) (hj.symm.trans e))
      exact hdvd _ (hμn x hx hxA) ⟨k - j, by rw [mul_sub, ← h]; ring⟩

/-- Every class that is not trivial has a position with finitely many double points such that
lifts of curves with no more are embedded. -/
theorem exists_periodic_model {W : FreeGroup (Fin 2)} (hW : W ≠ 1) :
    ∃ (W₀ : FreeGroup (Fin 2)) (γ₀ : ℝ → ℝ × ℝ), ConjClasses.mk W = ConjClasses.mk W₀ ∧
      IsImmersedCurve γ₀ ∧ holonomy γ₀ = ConjClasses.mk W₀ ∧ (selfIntersections γ₀).Finite ∧
      ∀ (L' γ : ℝ → ℝ × ℝ) (c : ℤ × ℤ), IsEquivariantCurve W₀ L' →
        (∀ t, proj (L' t) = γ t + latticePoint c) →
        (selfIntersections γ).encard ≤ (selfIntersections γ₀).encard →
        Function.Injective L' := by
  obtain ⟨V, n, hn, hV, rfl⟩ := exists_isPrimitive_pow hW
  rcases isPeripheral_or_nonempty_axis hV with h | ⟨⟨A⟩⟩
  · obtain ⟨V₀, e, ⟨P⟩⟩ := exists_cusp_of_isPeripheral h
    obtain ⟨k, hk⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 e)
    have hV₀ : V₀ ≠ 1 := hk ▸ (hV.conj k).ne_one
    set σ : ℝ → ℝ := fun t => -2 + wobble (1 / 2) t
    have hw := isSmall_wobble (ε := 1 / 2) (by norm_num)
    have hσd : ∀ t, σ t < -1 := fun t => by
      simp only [σ]
      linarith [(abs_le.1 (hw.abs_le t)).2]
    have hσ : ContDiff ℝ ∞ σ := contDiff_const.add hw.contDiff
    have hσ1 : Function.Periodic σ 1 := fun t => by simp only [σ, hw.periodic t]
    obtain ⟨h1, h2⟩ := P.strip.periodic_model_spec hV₀ hn hσ.continuous hσ1 (fun s t h => by
      simp only [σ, wobble] at h
      linarith) fun g hg s t e => by
        obtain ⟨m, hm⟩ := P.eq_zpow_of_fix g (boost_corner_of_height_lt
          ((P.strip.pow hn).mem_disc (t, σ t))
          (show height ((P.strip.pow hn).toFun (t, σ t)) < -1 by
            rw [← P.coord_snd _ ((P.strip.pow hn).mem_disc _)]
            show (P.strip.coord (P.strip.toFun (n * t, σ t))).2 < -1
            rw [P.strip.coord_toFun]
            exact hσd t)
          (show height (act g ((P.strip.pow hn).line σ t)) < -1 by
            rw [← e, show (P.strip.pow hn).line σ s = (P.strip.pow hn).toFun (s, σ s) from rfl,
              ← P.coord_snd _ ((P.strip.pow hn).mem_disc _)]
            show (P.strip.coord (P.strip.toFun (n * s, σ s))).2 < -1
            rw [P.strip.coord_toFun]
            exact hσd s))
        exact absurd hm (hg m)
    refine ⟨V₀ ^ n, _, ?_, ((P.strip.pow hn).isImmersedCurve_proj_line hσ hσ1).1,
      ((P.strip.pow hn).isImmersedCurve_proj_line hσ hσ1).2, h1, h2⟩
    exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨k, by rw [← conj_pow, hk]⟩)
  · obtain ⟨ε, hε, -, hth⟩ := (A.pow hn).exists_threshold (A.pow hn)
    set σ := wobble ε
    have hw := isSmall_wobble hε.le
    obtain ⟨h1, h2⟩ := A.strip.periodic_model_spec hV.ne_one hn hw.contDiff.continuous hw.periodic
      (fun s t h => mul_left_cancel₀ (by positivity) h) fun g hg s t e => by
        simp only [← A.pow_strip_line hn] at e ⊢
        have hne : ¬(boost g (A.pow hn).e = (A.pow hn).e ∨
            boost g (A.pow hn).e = -(A.pow hn).e) := fun hfix => by
          obtain ⟨m, hm⟩ := A.eq_zpow_of_fix hV hfix
          exact hg m hm
        obtain ⟨hlink, huniq, -⟩ := hth _ _ hw hw g hne s t e
        exact ⟨huniq, fun L' hL' =>
          exists_meet (A.pow hn) ((A.pow hn).conj g) hL' (hL'.translate g) hlink⟩
    exact ⟨V ^ n, _, rfl, ((A.strip.pow hn).isImmersedCurve_proj_line hw.contDiff hw.periodic).1,
      ((A.strip.pow hn).isImmersedCurve_proj_line hw.contDiff hw.periodic).2, h1, h2⟩

/-- The holonomy of a pulled tight curve is not trivial. -/
theorem ne_one_of_isPulledTight {c : DecoratedCurve} (ht : c.IsPulledTight)
    {W : FreeGroup (Fin 2)} (hW : holonomy c.curve = ConjClasses.mk W) : W ≠ 1 := by
  rintro rfl
  obtain ⟨x, hx⟩ := (isNullHomotopic_iff c.isImmersed.1).2 hW
  exact ht.1 x hx

/-- Every lift of a pulled tight curve, periodic or not, is embedded. -/
theorem injective_lift_of_minimal {c : DecoratedCurve} (ht : c.IsPulledTight)
    {W : FreeGroup (Fin 2)} {L : ℝ → ℝ × ℝ} (hL : IsEquivariantCurve W L) {q : ℤ × ℤ}
    (hp : ∀ t, proj (L t) = c.curve t + latticePoint q) : Function.Injective L := by
  have hW := holonomy_eq_of_lift c.isImmersed.1 hL hp
  obtain ⟨W₀, γ₀, e, himm, hhol, -, h⟩ := exists_periodic_model (ne_one_of_isPulledTight ht hW)
  have hle := ht.2 _ himm ((isFreelyHomotopic_iff_holonomy_eq c.isImmersed.1 himm.1).2
    (by rw [hW, hhol, e]))
  obtain ⟨k, hk⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 e)
  have hL' := hL.translate k
  rw [hk] at hL'
  have hp' : ∀ t, proj (act k (L t)) = c.curve t + latticePoint (q + ab k) := fun t => by
    rw [proj_act _ (hL.2.1 t), hp, latticePoint_add, add_assoc]
  intro s t hst
  exact h _ _ _ hL' hp' hle (show act k (L s) = act k (L t) by rw [hst])

/-- A pulled tight curve meets itself finitely often. -/
theorem finite_selfIntersections_of_minimal {c : DecoratedCurve} (ht : c.IsPulledTight) :
    (selfIntersections c.curve).Finite := by
  obtain ⟨W, hW⟩ := ConjClasses.exists_rep (holonomy c.curve)
  obtain ⟨W₀, γ₀, e, himm, hhol, hfin, -⟩ :=
    exists_periodic_model (ne_one_of_isPulledTight ht hW.symm)
  exact finite_of_encard_le_coe ((ht.2 _ himm ((isFreelyHomotopic_iff_holonomy_eq c.isImmersed.1
    himm.1).2 (by rw [hhol, ← e]; exact hW.symm))).trans hfin.cast_ncard_eq.symm.le)

end BorderedFloer.CurvePosition
