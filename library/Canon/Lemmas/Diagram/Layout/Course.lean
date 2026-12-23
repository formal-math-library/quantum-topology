/-
The courses of an oriented code along parameter circles, and their changes of parameter.
-/
import Canon.Lemmas.Diagram.MarkedArcs
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Grid.Retiming
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Logic.Equiv.Fintype

/-!
# Courses of an oriented code

A course of an oriented code places its darts on parameter circles so that the two darts of a
strand share their parameter, the circles run along each arc without meeting another dart, and a
parameter and a direction determine the dart.  A marking is a course, and so is what is left of a
marking of a code with more crossings.  Two courses of one code differ by a numbering of the
circles and changes of parameter, because both visit the darts of each component in one cyclic
order.

## Main results

* `Diagram.exists_isCircleReparam_through`: a change of parameter through a list of values.
* `Diagram.PD.IsMarking.isCourse`: a marking is a course.
* `Diagram.PD.IsCourse.exists_lift`: the parameters along one component, lifted to the line.
* `Diagram.PD.IsCourse.exists_reparam`: two courses differ by numbering and changes of parameter.
-/

open Set

noncomputable section

namespace Diagram

/-- Some change of parameter of the circle takes the `j`-th of `m` equally spaced parameters to
the `j`-th of any `m` values that increase within one period. -/
theorem exists_isCircleReparam_through {m : ℕ} (hm : 0 < m) {V : ℕ → ℝ} (hV : StrictMono V)
    (hVm : V m = V 0 + 2 * Real.pi) :
    ∃ φ : ℝ → ℝ, IsCircleReparam φ ∧ ∀ j < m, φ (j * (2 * Real.pi / m)) = V j := by
  -- between two values their mean, then repeated
  let W : ℕ → ℝ := fun n => (V (n / 2) + V ((n + 1) / 2)) / 2
  have hW : StrictMono W := strictMono_nat_of_lt_succ fun n => by
    have h1 : V (n / 2) ≤ V ((n + 1) / 2) := hV.monotone (by omega)
    have h2 : V ((n + 1) / 2) ≤ V ((n + 1 + 1) / 2) := hV.monotone (by omega)
    have h3 : V (n / 2) < V ((n + 1 + 1) / 2) := hV (by omega)
    simp only [W]
    linarith
  have hWm : W (2 * m) = W 0 + 2 * Real.pi := by
    simp only [W, show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega, hVm]
    norm_num
  let τ : ℤ → ℝ := fun i =>
    (i / (2 * m : ℤ) : ℤ) * (2 * Real.pi) + W (i % (2 * m : ℤ)).toNat
  have hpos : (0 : ℤ) < 2 * m := by omega
  have hdiv : ∀ (i q : ℤ) (r : ℕ), (r : ℤ) < 2 * m → i = q * (2 * m) + r →
      τ i = q * (2 * Real.pi) + W r := by
    intro i q r hr hi
    have e1 : i / (2 * m : ℤ) = q := by
      rw [hi, add_comm, Int.add_mul_ediv_right _ _ hpos.ne',
        Int.ediv_eq_zero_of_lt (Int.natCast_nonneg r) hr, zero_add]
    have e2 : i % (2 * m : ℤ) = r := by
      rw [hi, add_comm, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (Int.natCast_nonneg r) hr]
    simp only [τ, e1, e2, Int.toNat_natCast]
  have hrep : ∀ i : ℤ, ∃ (q : ℤ) (r : ℕ), (r : ℤ) < 2 * m ∧ i = q * (2 * m) + r := by
    intro i
    refine ⟨i / (2 * m : ℤ), (i % (2 * m : ℤ)).toNat, ?_, ?_⟩
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]
      exact Int.emod_lt_of_pos _ hpos
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]
      linarith [Int.mul_ediv_add_emod i (2 * m : ℤ)]
  have hτ : StrictMono τ := strictMono_int_of_lt_succ fun i => by
    obtain ⟨q, r, hr, hi⟩ := hrep i
    rw [hdiv i q r hr hi]
    rcases (Nat.succ_le_of_lt (by exact_mod_cast hr : r < 2 * m)).lt_or_eq with h | h
    · rw [hdiv (i + 1) q (r + 1) (by exact_mod_cast h) (by push_cast; linarith)]
      linarith [hW (Nat.lt_succ_self r)]
    · rw [hdiv (i + 1) (q + 1) 0 (by exact_mod_cast hpos)
        (by
          have h' : ((r : ℤ) + 1) = 2 * m := by exact_mod_cast h
          push_cast
          linarith)]
      have h1 := hW (Nat.lt_succ_self r)
      rw [h, hWm] at h1
      push_cast
      linarith
  have hper : ∀ i, τ (i + 2 * m) = τ i + 2 * Real.pi := fun i => by
    obtain ⟨q, r, hr, hi⟩ := hrep i
    rw [hdiv i q r hr hi, hdiv (i + 2 * m) (q + 1) r hr (by rw [hi]; ring)]
    push_cast
    ring
  obtain ⟨φ, h1, h2, h3, h4⟩ := Grid.exists_retiming hm hτ hper
  refine ⟨φ, ⟨h1, h3, h2⟩, fun j hj => ?_⟩
  have h5 := h4 ((2 * j : ℕ) : ℤ)
  rw [hdiv _ 0 (2 * j) (by exact_mod_cast (by omega : 2 * j < 2 * m)) (by push_cast; ring)] at h5
  push_cast at h5
  rw [show (j : ℝ) * (2 * Real.pi / m) = 2 * j * (Real.pi / m) by ring, h5]
  simp only [W, show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega]
  ring

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation}

/-- The functions `comp` and `par` place the darts of the oriented code on `k` parameter circles:
the two darts of a strand share their place, a circle runs along each arc without meeting another
dart, and a place and a direction determine the dart. -/
structure IsCourse (o : P.Orientation) (comp : P.Dart → Fin k) (par : P.Dart → ℝ) : Prop where
  /-- The two darts of a strand share their place. -/
  opp : ∀ d, comp (P.opp d) = comp d ∧ par (P.opp d) = par d
  /-- From a dart at which a strand leaves, the circle runs to the end of its arc. -/
  step : ∀ d, o.out d = true → ∃ δ > 0,
    SameParam (comp (P.edge d)) (comp d) (par (P.edge d)) (par d + δ) ∧
      ∀ θ ∈ Ioo 0 δ, ∀ e, ¬ SameParam (comp e) (comp d) (par e) (par d + θ)
  /-- A place and a direction determine the dart. -/
  inj : ∀ d e, SameParam (comp d) (comp e) (par d) (par e) → o.out d = o.out e → d = e

variable {comp comp' : P.Dart → Fin k} {par par' : P.Dart → ℝ}

/-- A marking is a course. -/
theorem IsMarking.isCourse {D : PlaneDiagram k} (h : P.IsMarking o D comp par) :
    IsCourse o comp par where
  opp := h.1
  step d hd := by
    obtain ⟨δ, hδ, hsδ, hfree⟩ := h.2.2.2.2.2.1 d hd
    refine ⟨δ, hδ, hsδ, fun θ hθ e he => hfree θ hθ ?_⟩
    rw [← D.apply_eq_of_sameParam he]
    exact h.mem_crossings e
  inj _ _ hs ho := h.dart_ext hs ho

namespace IsCourse

/-- Two darts at one place are equal or make a strand. -/
theorem eq_or_eq_opp (h : IsCourse o comp par) {d e : P.Dart}
    (hs : SameParam (comp d) (comp e) (par d) (par e)) : d = e ∨ d = P.opp e := by
  by_cases ho : o.out d = o.out e
  · exact Or.inl (h.inj d e hs ho)
  · refine Or.inr (h.inj d _ (by rw [(h.opp e).1, (h.opp e).2]; exact hs) ?_)
    rw [o.out_opp]
    revert ho
    cases o.out d <;> cases o.out e <;> simp

/-- Of the two darts of a strand one leaves. -/
theorem exists_out (o : P.Orientation) (d : P.Dart) :
    ∃ e, o.out e = true ∧ (e = d ∨ e = P.opp d) := by
  cases ho : o.out d
  · exact ⟨P.opp d, by rw [o.out_opp, ho]; rfl, Or.inr rfl⟩
  · exact ⟨d, ho, Or.inl rfl⟩

/-- The two darts of a strand are at one place. -/
theorem place_eq (h : IsCourse o comp par) {d e : P.Dart} (he : e = d ∨ e = P.opp d) :
    comp e = comp d ∧ par e = par d := by
  rcases he with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact h.opp d

/-- A circle runs at most once around before it meets a dart. -/
theorem le_two_pi {d : P.Dart} {δ : ℝ}
    (hfree : ∀ θ ∈ Ioo 0 δ, ∀ e, ¬ SameParam (comp e) (comp d) (par e) (par d + θ)) :
    δ ≤ 2 * Real.pi :=
  not_lt.1 fun hlt => hfree _ ⟨Real.two_pi_pos, hlt⟩ d ⟨rfl, -1, by push_cast; ring⟩

/-- **The lift of one component.**  The parameters of the darts met from a dart at which a strand
leaves, going along the arcs and straight on at the crossings, lift to increasing numbers; after
one round they have grown by one period; and the round meets every leaving dart of the circle. -/
theorem exists_lift (h : IsCourse o comp par) {d₀ : P.Dart} (hd₀ : o.out d₀ = true) :
    ∃ V : ℕ → ℝ, StrictMono V ∧
      0 < Function.minimalPeriod (P.oppPerm * P.edgePerm) d₀ ∧
      V (Function.minimalPeriod (P.oppPerm * P.edgePerm) d₀) = V 0 + 2 * Real.pi ∧
      (∀ n, o.out ((P.oppPerm * P.edgePerm)^[n] d₀) = true ∧
        SameParam (comp ((P.oppPerm * P.edgePerm)^[n] d₀)) (comp d₀)
          (par ((P.oppPerm * P.edgePerm)^[n] d₀)) (V n)) ∧
      ∀ e, o.out e = true → comp e = comp d₀ →
        ∃ n < Function.minimalPeriod (P.oppPerm * P.edgePerm) d₀,
          (P.oppPerm * P.edgePerm)^[n] d₀ = e := by
  classical
  have hstep := h.step
  choose! δ hδ hsδ hfree using hstep
  set f : P.Dart → P.Dart := ⇑(P.oppPerm * P.edgePerm)
  have hf : ∀ d, f d = P.opp (P.edge d) := fun d => rfl
  set w : ℕ → P.Dart := fun n => f^[n] d₀
  have hw0 : w 0 = d₀ := rfl
  have hsucc : ∀ n, w (n + 1) = P.opp (P.edge (w n)) := fun n =>
    Function.iterate_succ_apply' f n d₀
  have hout : ∀ n, o.out (w n) = true := fun n => by
    induction n with
    | zero => exact hd₀
    | succ n ih => rw [hsucc, o.out_opp, o.out_edge, ih]; rfl
  let V : ℕ → ℝ := fun n => par d₀ + ∑ j ∈ Finset.range n, δ (w j)
  have hVsucc : ∀ n, V (n + 1) = V n + δ (w n) := fun n => by
    simp only [V, Finset.sum_range_succ]
    ring
  have hV0 : V 0 = par d₀ := by simp [V]
  have hmono : StrictMono V := strictMono_nat_of_lt_succ fun n => by
    rw [hVsucc]
    linarith [hδ _ (hout n)]
  have hsame : ∀ n, SameParam (comp (w n)) (comp d₀) (par (w n)) (V n) := fun n => by
    induction n with
    | zero => exact ⟨rfl, 0, by simp [hV0, hw0]⟩
    | succ n ih =>
      rw [hsucc, (h.opp _).1, (h.opp _).2, hVsucc]
      exact (hsδ _ (hout n)).trans (ih.add_right _)
  have hbetween : ∀ n t, V n < t → t < V (n + 1) → ∀ e,
      ¬ SameParam (comp e) (comp d₀) (par e) t := by
    intro n t h1 h2 e he
    rw [hVsucc] at h2
    refine hfree _ (hout n) (t - V n) ⟨by linarith, by linarith⟩ e
      (he.trans (SameParam.symm ?_))
    have := (hsame n).add_right (t - V n)
    rwa [add_sub_cancel] at this
  have hex : ∀ i t, V 0 ≤ t → t < V i → ∀ e, o.out e = true →
      SameParam (comp e) (comp d₀) (par e) t → ∃ j < i, w j = e ∧ V j = t := by
    intro i
    induction i with
    | zero => exact fun t h1 h2 => absurd h2 (not_lt.2 h1)
    | succ i ih =>
      intro t h1 h2 e he hes
      rcases lt_trichotomy t (V i) with hlt | rfl | hgt
      · obtain ⟨j, hj, hje⟩ := ih t h1 hlt e he hes
        exact ⟨j, hj.trans (Nat.lt_succ_self i), hje⟩
      · exact ⟨i, Nat.lt_succ_self i,
          h.inj _ _ ((hsame i).trans hes.symm) ((hout i).trans he.symm), rfl⟩
      · exact absurd hes (hbetween i t hgt h2 e)
  set m := Function.minimalPeriod f d₀
  have hm : 0 < m := by
    refine Function.minimalPeriod_pos_of_mem_periodicPts ?_
    refine ⟨orderOf (P.oppPerm * P.edgePerm), orderOf_pos _, ?_⟩
    show f^[orderOf (P.oppPerm * P.edgePerm)] d₀ = d₀
    simp only [f]
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  have hwm : w m = d₀ := Function.iterate_minimalPeriod
  have hfirst : ∀ j < m, w j = d₀ → j = 0 := fun j hj hjd => by
    by_contra h0
    exact absurd (Function.IsPeriodicPt.minimalPeriod_le (Nat.pos_of_ne_zero h0) hjd) (by omega)
  obtain ⟨-, q, hq⟩ := hsame m
  rw [hwm, ← hV0] at hq
  have hgt : V 0 < V m := hmono hm
  have hperiod : V m = V 0 + 2 * Real.pi := by
    rcases lt_trichotomy (V m) (V 0 + 2 * Real.pi) with hlt | heq | hlt
    · exfalso
      have h1 : 0 < ((-q : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
      have h2 : ((-q : ℤ) : ℝ) * (2 * Real.pi) < 2 * Real.pi := by push_cast; linarith
      have h3 : (0 : ℝ) < ((-q : ℤ) : ℝ) := (mul_pos_iff_of_pos_right Real.two_pi_pos).1 h1
      have h4 : ((-q : ℤ) : ℝ) < 1 := by nlinarith [Real.two_pi_pos]
      norm_cast at h3 h4
      omega
    · exact heq
    · exfalso
      obtain ⟨j, hj, hjd, hjt⟩ := hex m _ (by linarith [Real.two_pi_pos]) hlt d₀ hd₀
        ⟨rfl, -1, by rw [hV0]; push_cast; ring⟩
      rw [hfirst j hj hjd] at hjt
      linarith [Real.two_pi_pos]
  refine ⟨V, hmono, hm, hperiod, fun n => ⟨hout n, hsame n⟩, fun e he hc => ?_⟩
  obtain ⟨j, hj, hje, -⟩ := hex m (toIcoMod Real.two_pi_pos (V 0) (par e))
    (toIcoMod_mem_Ico _ _ _).1 (by rw [hperiod]; exact (toIcoMod_mem_Ico _ _ _).2) e he
    ⟨hc, toIcoDiv Real.two_pi_pos (V 0) (par e), by
      rw [self_sub_toIcoMod, zsmul_eq_mul]⟩
  exact ⟨j, hj, hje⟩

/-- Two darts on one circle of a course are on one circle of every other course. -/
theorem comp_eq_comp (h : IsCourse o comp par) {k' : ℕ} {comp' : P.Dart → Fin k'}
    {par' : P.Dart → ℝ} (h' : IsCourse o comp' par') {d e : P.Dart}
    (hde : comp d = comp e) : comp' d = comp' e := by
  obtain ⟨d₁, hd, hd'⟩ := exists_out o d
  obtain ⟨e₁, he, he'⟩ := exists_out o e
  obtain ⟨V, -, -, -, -, hcov⟩ := h.exists_lift hd
  obtain ⟨U, -, -, -, hU, -⟩ := h'.exists_lift hd
  obtain ⟨n, -, hn⟩ := hcov e₁ he (by rw [(h.place_eq he').1, (h.place_eq hd').1, hde])
  have h1 := (hU n).2.1
  rw [hn, (h'.place_eq he').1, (h'.place_eq hd').1] at h1
  exact h1.symm

/-- **Two courses of one code** differ by a numbering of the circles and changes of parameter. -/
theorem exists_reparam (h : IsCourse o comp par) (h' : IsCourse o comp' par') :
    ∃ (σ : Equiv.Perm (Fin k)) (φ : Fin k → ℝ → ℝ), (∀ i, IsCircleReparam (φ i)) ∧
      ∀ d, SameParam (σ (comp d)) (comp' d) (φ (comp d) (par d)) (par' d) := by
  classical
  let f : {i // ∃ d, comp d = i} → {i // ∃ d, comp' d = i} := fun i =>
    ⟨comp' i.2.choose, _, rfl⟩
  have hf : ∀ (d : P.Dart), (f ⟨comp d, d, rfl⟩ : Fin k) = comp' d := fun d =>
    h.comp_eq_comp h' (⟨d, rfl⟩ : ∃ d', comp d' = comp d).choose_spec
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨_, d, rfl⟩ ⟨_, e, rfl⟩ hde
      have hde' := congrArg Subtype.val hde
      rw [hf, hf] at hde'
      exact Subtype.ext (h'.comp_eq_comp h hde')
    · rintro ⟨_, d, rfl⟩
      exact ⟨⟨comp d, d, rfl⟩, Subtype.ext (hf d)⟩
  set σ := (Equiv.ofBijective f hbij).extendSubtype
  have hσ : ∀ d, σ (comp d) = comp' d := fun d => by
    rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨d, rfl⟩]
    exact hf d
  have hφ : ∀ i, ∃ φ, IsCircleReparam φ ∧ ∀ d, comp d = i →
      ∃ q : ℤ, φ (par d) - par' d = q * (2 * Real.pi) := by
    intro i
    by_cases hi : ∃ d, comp d = i
    · obtain ⟨d, rfl⟩ := hi
      obtain ⟨d₀, hd₀, hdd⟩ := exists_out o d
      obtain ⟨V, hV, hm, hVm, hVw, hcov⟩ := h.exists_lift hd₀
      obtain ⟨U, hU, -, hUm, hUw, -⟩ := h'.exists_lift hd₀
      obtain ⟨ψ, hψ, hψV⟩ := exists_isCircleReparam_through hm hV hVm
      obtain ⟨χ, hχ, hχU⟩ := exists_isCircleReparam_through hm hU hUm
      refine ⟨χ ∘ Function.invFun ψ, hχ.comp hψ.invFun, fun e he => ?_⟩
      obtain ⟨e₁, he₁, hee⟩ := exists_out o e
      obtain ⟨n, hn, rfl⟩ := hcov e₁ he₁
        (by rw [(h.place_eq hee).1, (h.place_eq hdd).1, he])
      obtain ⟨-, q, hq⟩ := (hVw n).2
      obtain ⟨-, q', hq'⟩ := (hUw n).2
      rw [(h.place_eq hee).2] at hq
      rw [(h'.place_eq hee).2] at hq'
      refine ⟨q - q', ?_⟩
      rw [show par e = V n + q * (2 * Real.pi) by linarith, (hχ.comp hψ.invFun).add_int_mul,
        Function.comp_apply, ← hψV n hn, MonotoneInterpolation.invFun_apply hψ.2.2, hχU n hn]
      push_cast
      linarith
    · exact ⟨id, isCircleReparam_id, fun d hd => absurd ⟨d, hd⟩ hi⟩
  choose φ hφ hφd using hφ
  exact ⟨σ, φ, hφ, fun d => ⟨hσ d, hφd _ d rfl⟩⟩

end IsCourse

end PD

end Diagram
