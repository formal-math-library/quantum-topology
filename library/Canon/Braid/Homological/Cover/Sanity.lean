import Canon.Braid.Homological.Cover
import Canon.Lemmas.Braid.Homological.Connected
import Canon.Lemmas.Topology.ContinuousLog
import Canon.Lemmas.Topology.PuncturedPlaneLoop
import Mathlib.Topology.Covering.Quotient

/-!
# Tests for the Lawrence–Krammer cover

The projection of `LKCover P` onto the configuration space is onto, paths lift uniquely, and the
covering group `ℤ × ℤ` acts freely and transitively on the fibres; the projection is a covering
map, the quotient map of this action.  Explicit loops pin down the meaning of the two generators:
the lifts of a loop in which one point of the pair runs once counterclockwise around a marked
point end at the translate of their origin by `q = (1, 0)`, and the lifts of a loop in which the
two points change places by a counterclockwise half rotation end at the translate by `t = (0, 1)`.
In general the exponent of `t` is odd along a loop in which the two points change places and even
along a loop in which both return.  The cover is path connected as soon as there is a marked
point, and without marked points it is the product of `ℤ` and a smaller cover.
-/

namespace Braid

namespace LKCoverSanity

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The total space of the covering space `LKCover P` is the space of triples, and its covering
projection forgets the two logarithms. -/
theorem proj_apply (x : LKCover P) : (LKCover P).proj x = x.1.1 :=
  rfl

/-- Every configuration lies below a point of the cover. -/
theorem proj_surjective : Function.Surjective (LKCover.proj P) :=
  LKCover.proj_surjective P

/-- The covering transformations preserve the fibres of the projection. -/
theorem proj_deck (g : Multiplicative (ℤ × ℤ)) (x : LKCover P) :
    LKCover.proj P (LKCover.deck P g x) = LKCover.proj P x :=
  rfl

/-- The covering transformation `q = (1, 0)` adds `2 π i` to the first logarithm and leaves the
second alone. -/
theorem deck_q (x : LKCover P) :
    (LKCover.deck P (Multiplicative.ofAdd (1, 0)) x).1.2 =
      (x.1.2.1 + 2 * Real.pi * Complex.I, x.1.2.2) := by
  show ((x.1.2.1 + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)),
    (x.1.2.2 + ((0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I))) = _
  simp

/-- The covering transformation `t = (0, 1)` adds `2 π i` to the second logarithm and leaves the
first alone. -/
theorem deck_t (x : LKCover P) :
    (LKCover.deck P (Multiplicative.ofAdd (0, 1)) x).1.2 =
      (x.1.2.1, x.1.2.2 + 2 * Real.pi * Complex.I) := by
  show ((x.1.2.1 + ((0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)),
    (x.1.2.2 + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I))) = _
  simp

/-- The covering group acts freely: a covering transformation with a fixed point is trivial. -/
theorem deck_free (g : Multiplicative (ℤ × ℤ)) (x : LKCover P) (h : LKCover.deck P g x = x) :
    g = 1 := by
  have h1 : x.1.2.1 + ((Multiplicative.toAdd g).1 : ℂ) * (2 * Real.pi * Complex.I) = x.1.2.1 :=
    congrArg (fun y : LKCover P => y.1.2.1) h
  have h2 : x.1.2.2 + ((Multiplicative.toAdd g).2 : ℂ) * (2 * Real.pi * Complex.I) = x.1.2.2 :=
    congrArg (fun y : LKCover P => y.1.2.2) h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have h1' : ((Multiplicative.toAdd g).1 : ℂ) = 0 := by
    have : ((Multiplicative.toAdd g).1 : ℂ) * (2 * Real.pi * Complex.I) = 0 := by
      linear_combination h1
    exact (mul_eq_zero.1 this).resolve_right hpi
  have h2' : ((Multiplicative.toAdd g).2 : ℂ) = 0 := by
    have : ((Multiplicative.toAdd g).2 : ℂ) * (2 * Real.pi * Complex.I) = 0 := by
      linear_combination h2
    exact (mul_eq_zero.1 this).resolve_right hpi
  have h3 : Multiplicative.toAdd g = 0 :=
    Prod.ext (by exact_mod_cast h1') (by exact_mod_cast h2')
  exact Multiplicative.toAdd.injective h3

/-- The covering group acts transitively on the fibres of the projection. -/
theorem exists_deck_eq (x y : LKCover P) (h : LKCover.proj P x = LKCover.proj P y) :
    ∃ g, LKCover.deck P g x = y := by
  have h1 : Complex.exp y.1.2.1 = Complex.exp x.1.2.1 := by
    rw [y.2.1, x.2.1]
    exact congrArg (PairConfig.punctureProd P) h.symm
  have h2 : Complex.exp y.1.2.2 = Complex.exp x.1.2.2 := by
    rw [y.2.2, x.2.2]
    exact congrArg (PairConfig.sepSq P) h.symm
  obtain ⟨a, ha⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  obtain ⟨b, hb⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  refine ⟨Multiplicative.ofAdd (a, b), ?_⟩
  apply Subtype.ext
  exact Prod.ext h (Prod.ext ha.symm hb.symm)

/-- The base point of the cover lies above the base point of the configuration space. -/
theorem proj_base : LKCover.proj P (LKCover.base P) = PairConfig.base P :=
  rfl

/-- Every point of the cover above the base configuration is a translate of the base point: another
choice of the base point differs from this one by a covering transformation. -/
theorem exists_deck_base (x : LKCover P) (hx : LKCover.proj P x = PairConfig.base P) :
    ∃ g, LKCover.deck P g (LKCover.base P) = x :=
  exists_deck_eq P (LKCover.base P) x hx.symm

/-- The two logarithms at the base point are principal values: their imaginary parts lie in the
interval `(-π, π]`. -/
theorem base_im :
    (LKCover.base P).1.2.1.im ∈ Set.Ioc (-Real.pi) Real.pi ∧
      (LKCover.base P).1.2.2.im ∈ Set.Ioc (-Real.pi) Real.pi :=
  ⟨⟨Complex.neg_pi_lt_log_im _, Complex.log_im_le_pi _⟩,
    ⟨Complex.neg_pi_lt_log_im _, Complex.log_im_le_pi _⟩⟩

/-- The two points of the base configuration are at distance `6 / 5`, so the second logarithm at
the base point is the real number `log (36 / 25)`. -/
theorem base_snd : (LKCover.base P).1.2.2 = (Real.log (36 / 25) : ℂ) := by
  show Complex.log ((baseWest - baseEast) ^ 2) = _
  have h : baseWest - baseEast = ((-6 / 5 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [baseWest, baseEast]
      norm_num
    · simp [baseWest, baseEast]
  rw [h, ← Complex.ofReal_pow, ← Complex.ofReal_log (by positivity)]
  norm_num

/-- The product function is continuous on the configuration space. -/
theorem continuous_punctureProd : Continuous (PairConfig.punctureProd P) :=
  PairConfig.continuous_punctureProd P

/-- The squared difference is continuous on the configuration space. -/
theorem continuous_sepSq : Continuous (PairConfig.sepSq P) :=
  PairConfig.continuous_sepSq P

/-- **Path lifting.**  Every path of the configuration space lifts to the cover, from any point
above its origin. -/
theorem exists_path_lift (γ : C(unitInterval, PairConfig P)) (x : LKCover P)
    (hx : LKCover.proj P x = γ 0) :
    ∃ Γ : C(unitInterval, LKCover P), Γ 0 = x ∧ ∀ s, LKCover.proj P (Γ s) = γ s := by
  obtain ⟨U, hU, hUexp, hU0⟩ := Complex.exists_continuous_log_path
    (g := fun s => PairConfig.punctureProd P (γ s))
    ((continuous_punctureProd P).comp γ.continuous)
    (fun s => PairConfig.punctureProd_ne_zero P _) (u := x.1.2.1)
    (by rw [x.2.1]; exact congrArg _ hx)
  obtain ⟨V, hV, hVexp, hV0⟩ := Complex.exists_continuous_log_path
    (g := fun s => PairConfig.sepSq P (γ s))
    ((continuous_sepSq P).comp γ.continuous)
    (fun s => PairConfig.sepSq_ne_zero P _) (u := x.1.2.2)
    (by rw [x.2.2]; exact congrArg _ hx)
  refine ⟨⟨fun s => ⟨(γ s, U s, V s), hUexp s, hVexp s⟩, ?_⟩, ?_, fun s => rfl⟩
  · exact Continuous.subtype_mk (γ.continuous.prodMk (hU.prodMk hV)) _
  · apply Subtype.ext
    exact Prod.ext hx.symm (Prod.ext hU0 hV0)

/-- Along a path `Γ` of the cover the first logarithm follows every continuous logarithm of the
product function of the configuration. -/
theorem logProd_eq_of_path (Γ : C(unitInterval, LKCover P)) (a : unitInterval → ℂ)
    (ha : Continuous a) (ha0 : a 0 = 0)
    (h : ∀ s, PairConfig.punctureProd P (LKCover.proj P (Γ s)) =
      PairConfig.punctureProd P (LKCover.proj P (Γ 0)) * Complex.exp (a s)) (s : unitInterval) :
    (Γ s).1.2.1 = (Γ 0).1.2.1 + a s := by
  have hc : Continuous fun r : unitInterval => (Γ r).1.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp Γ.continuous))
  have hg : Continuous fun r : unitInterval => (Γ r).1.2.1 - (Γ 0).1.2.1 - a r :=
    (hc.sub continuous_const).sub ha
  have hint : ∀ r : unitInterval, ∃ n : ℤ, (Γ r).1.2.1 - (Γ 0).1.2.1 - a r =
      n * (2 * Real.pi * Complex.I) := by
    intro r
    have h1 : Complex.exp (Γ r).1.2.1 = Complex.exp ((Γ 0).1.2.1 + a r) := by
      rw [Complex.exp_add, (Γ r).2.1, (Γ 0).2.1]
      exact h r
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    exact ⟨n, by rw [hn]; ring⟩
  have h0 := Complex.eq_of_continuous_of_forall_exists_int_mul hg hint s 0
  simp only [ha0, sub_self] at h0
  linear_combination h0

/-- Along a path `Γ` of the cover the second logarithm follows every continuous logarithm of the
squared difference of the two points of the configuration. -/
theorem logSep_eq_of_path (Γ : C(unitInterval, LKCover P)) (b : unitInterval → ℂ)
    (hb : Continuous b) (hb0 : b 0 = 0)
    (h : ∀ s, PairConfig.sepSq P (LKCover.proj P (Γ s)) =
      PairConfig.sepSq P (LKCover.proj P (Γ 0)) * Complex.exp (b s)) (s : unitInterval) :
    (Γ s).1.2.2 = (Γ 0).1.2.2 + b s := by
  have hc : Continuous fun r : unitInterval => (Γ r).1.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp Γ.continuous))
  have hg : Continuous fun r : unitInterval => (Γ r).1.2.2 - (Γ 0).1.2.2 - b r :=
    (hc.sub continuous_const).sub hb
  have hint : ∀ r : unitInterval, ∃ n : ℤ, (Γ r).1.2.2 - (Γ 0).1.2.2 - b r =
      n * (2 * Real.pi * Complex.I) := by
    intro r
    have h1 : Complex.exp (Γ r).1.2.2 = Complex.exp ((Γ 0).1.2.2 + b r) := by
      rw [Complex.exp_add, (Γ r).2.2, (Γ 0).2.2]
      exact h r
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    exact ⟨n, by rw [hn]; ring⟩
  have h0 := Complex.eq_of_continuous_of_forall_exists_int_mul hg hint s 0
  simp only [hb0, sub_self] at h0
  linear_combination h0

/-- **Uniqueness of lifts.**  Two paths of the cover above the same path of the configuration
space that start at the same point are equal. -/
theorem path_lift_unique (Γ Γ' : C(unitInterval, LKCover P))
    (h : ∀ s, LKCover.proj P (Γ s) = LKCover.proj P (Γ' s)) (h0 : Γ 0 = Γ' 0) : Γ = Γ' := by
  ext s
  apply Subtype.ext
  refine Prod.ext (h s) (Prod.ext ?_ ?_)
  · have h1 := logProd_eq_of_path P Γ (fun s => (Γ' s).1.2.1 - (Γ' 0).1.2.1)
      ((continuous_fst.comp (continuous_snd.comp
        (continuous_subtype_val.comp Γ'.continuous))).sub continuous_const) (sub_self _)
      (fun s => by
        have hne := PairConfig.punctureProd_ne_zero P (LKCover.proj P (Γ' 0))
        rw [h s, h 0, Complex.exp_sub, (Γ' s).2.1, (Γ' 0).2.1]
        show PairConfig.punctureProd P (LKCover.proj P (Γ' s)) =
          PairConfig.punctureProd P (LKCover.proj P (Γ' 0)) *
            (PairConfig.punctureProd P (LKCover.proj P (Γ' s)) /
              PairConfig.punctureProd P (LKCover.proj P (Γ' 0)))
        field_simp) s
    rw [h1, h0]
    ring
  · have h1 := logSep_eq_of_path P Γ (fun s => (Γ' s).1.2.2 - (Γ' 0).1.2.2)
      ((continuous_snd.comp (continuous_snd.comp
        (continuous_subtype_val.comp Γ'.continuous))).sub continuous_const) (sub_self _)
      (fun s => by
        have hne := PairConfig.sepSq_ne_zero P (LKCover.proj P (Γ' 0))
        rw [h s, h 0, Complex.exp_sub, (Γ' s).2.2, (Γ' 0).2.2]
        show PairConfig.sepSq P (LKCover.proj P (Γ' s)) =
          PairConfig.sepSq P (LKCover.proj P (Γ' 0)) *
            (PairConfig.sepSq P (LKCover.proj P (Γ' s)) /
              PairConfig.sepSq P (LKCover.proj P (Γ' 0)))
        field_simp) s
    rw [h1, h0]
    ring

/-- **Lifts from the base point.**  Every path of the configuration space that starts at the base
configuration has exactly one lift to the cover that starts at the base point: this is how the
source lifts arcs and surfaces, from the chosen lift of the base point. -/
theorem existsUnique_lift_base (γ : C(unitInterval, PairConfig P))
    (h0 : γ 0 = PairConfig.base P) :
    ∃! Γ : C(unitInterval, LKCover P),
      Γ 0 = LKCover.base P ∧ ∀ s, LKCover.proj P (Γ s) = γ s := by
  obtain ⟨Γ, hΓ0, hΓ⟩ := exists_path_lift P γ (LKCover.base P) h0.symm
  refine ⟨Γ, ⟨hΓ0, hΓ⟩, fun Γ' h' => ?_⟩
  exact path_lift_unique P Γ' Γ (fun s => (h'.2 s).trans (hΓ s).symm) (h'.1.trans hΓ0.symm)

/-- The point `e ^ (i θ) / 2` of the disc. -/
noncomputable def halfPoint (θ : ℝ) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨(1 / 2 : ℂ) * Complex.exp (θ * Complex.I), by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I]
    norm_num⟩

/-- The antipode `- e ^ (i θ) / 2` of `halfPoint θ`. -/
noncomputable def halfPointNeg (θ : ℝ) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨-((1 / 2 : ℂ) * Complex.exp (θ * Complex.I)), by
    rw [mem_closedBall_zero_iff, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I]
    norm_num⟩

theorem halfPoint_ne_halfPointNeg (θ : ℝ) : halfPoint θ ≠ halfPointNeg θ := by
  intro h
  have h' : (1 / 2 : ℂ) * Complex.exp (θ * Complex.I) =
      -((1 / 2 : ℂ) * Complex.exp (θ * Complex.I)) := congrArg Subtype.val h
  have h2 : Complex.exp (θ * Complex.I) = 0 := by linear_combination h'
  exact Complex.exp_ne_zero _ h2

/-- The half rotation of a pair of antipodal points of the circle of radius `1 / 2` in the disc
without marked points: at time `s` the pair is `{e ^ (π i s) / 2, - e ^ (π i s) / 2}`.  The two
points change places. -/
noncomputable def swapLoop (s : unitInterval) :
    PairConfig (∅ : Finset (Metric.ball (0 : ℂ) 1)) :=
  PairConfig.mk ∅ (halfPoint (Real.pi * s)) (halfPointNeg (Real.pi * s)) (by simp [punctures])
    (by simp [punctures]) (halfPoint_ne_halfPointNeg _)

theorem swapLoop_one : swapLoop 1 = swapLoop 0 := by
  refine Quotient.sound (Or.inr ?_)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · show (1 / 2 : ℂ) * Complex.exp ((Real.pi * ((1 : unitInterval) : ℝ) : ℝ) * Complex.I) =
      -((1 / 2 : ℂ) * Complex.exp ((Real.pi * ((0 : unitInterval) : ℝ) : ℝ) * Complex.I))
    simp [Complex.exp_pi_mul_I]
  · show -((1 / 2 : ℂ) * Complex.exp ((Real.pi * ((1 : unitInterval) : ℝ) : ℝ) * Complex.I)) =
      (1 / 2 : ℂ) * Complex.exp ((Real.pi * ((0 : unitInterval) : ℝ) : ℝ) * Complex.I)
    simp [Complex.exp_pi_mul_I]

theorem punctureProd_empty (c : PairConfig (∅ : Finset (Metric.ball (0 : ℂ) 1))) :
    PairConfig.punctureProd ∅ c = 1 := by
  induction c using Quotient.inductionOn with
  | _ w => exact Finset.prod_empty

theorem sepSq_swapLoop (s : unitInterval) :
    PairConfig.sepSq ∅ (swapLoop s) = Complex.exp (2 * Real.pi * Complex.I * s) := by
  show ((1 / 2 : ℂ) * Complex.exp ((Real.pi * (s : ℝ) : ℝ) * Complex.I) -
    -((1 / 2 : ℂ) * Complex.exp ((Real.pi * (s : ℝ) : ℝ) * Complex.I))) ^ 2 = _
  have h : ((1 / 2 : ℂ) * Complex.exp ((Real.pi * (s : ℝ) : ℝ) * Complex.I) -
      -((1 / 2 : ℂ) * Complex.exp ((Real.pi * (s : ℝ) : ℝ) * Complex.I))) =
      Complex.exp ((Real.pi * (s : ℝ) : ℝ) * Complex.I) := by ring
  rw [h, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **The exchange of the two points is the covering transformation `t`.**  In the disc without
marked points, every lift to the cover of the loop in which two antipodal points change places
by a half rotation ends at the translate of its origin by `t = (0, 1)`. -/
theorem swapLoop_monodromy (Γ : C(unitInterval, LKCover (∅ : Finset (Metric.ball (0 : ℂ) 1))))
    (hΓ : ∀ s, LKCover.proj ∅ (Γ s) = swapLoop s) :
    Γ 1 = LKCover.deck ∅ (Multiplicative.ofAdd (0, 1)) (Γ 0) := by
  have hu := logProd_eq_of_path ∅ Γ (fun _ => 0) continuous_const rfl
    (fun s => by rw [punctureProd_empty, punctureProd_empty, Complex.exp_zero, mul_one]) 1
  have hv := logSep_eq_of_path ∅ Γ (fun s => 2 * Real.pi * Complex.I * s) (by fun_prop)
    (by simp)
    (fun s => by
      rw [hΓ, hΓ, sepSq_swapLoop, sepSq_swapLoop]
      simp) 1
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show LKCover.proj ∅ (Γ 1) = LKCover.proj ∅ (Γ 0)
    rw [hΓ, hΓ, swapLoop_one]
  · show (Γ 1).1.2.1 = (Γ 0).1.2.1 + ((0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
    rw [hu]
    simp
  · show (Γ 1).1.2.2 = (Γ 0).1.2.2 + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
    rw [hv]
    simp

/-- The disc with one marked point, at the origin. -/
noncomputable def originPuncture : Finset (Metric.ball (0 : ℂ) 1) :=
  {⟨0, Metric.mem_ball_self one_pos⟩}

theorem punctures_originPuncture : punctures originPuncture = {0} := by
  simp [punctures, originPuncture]

/-- The point `3 / 4` of the disc. -/
noncomputable def farPoint : Metric.closedBall (0 : ℂ) 1 :=
  ⟨(3 / 4 : ℂ), by
    rw [mem_closedBall_zero_iff]
    norm_num⟩

theorem halfPoint_ne_zero (θ : ℝ) : (halfPoint θ : ℂ) ≠ 0 :=
  mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)

theorem halfPoint_ne_farPoint (θ : ℝ) : halfPoint θ ≠ farPoint := by
  intro h
  have h' : ‖(1 / 2 : ℂ) * Complex.exp (θ * Complex.I)‖ = ‖(3 / 4 : ℂ)‖ :=
    congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => ‖(z : ℂ)‖) h
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I] at h'
  norm_num at h'

/-- A loop around the marked point of the disc with one marked point at the origin: the first
point runs once counterclockwise through the circle of radius `1 / 2` about the origin, the
second point rests at `3 / 4`. -/
noncomputable def circleLoop (s : unitInterval) : PairConfig originPuncture :=
  PairConfig.mk originPuncture (halfPoint (2 * Real.pi * s)) farPoint
    (by rw [punctures_originPuncture]; exact halfPoint_ne_zero _)
    (by rw [punctures_originPuncture]; show (3 / 4 : ℂ) ≠ 0; norm_num)
    (halfPoint_ne_farPoint _)

theorem circleLoop_one : circleLoop 1 = circleLoop 0 := by
  refine Quotient.sound (Or.inl ?_)
  refine Prod.ext (Subtype.ext ?_) rfl
  show (1 / 2 : ℂ) * Complex.exp ((2 * Real.pi * ((1 : unitInterval) : ℝ) : ℝ) * Complex.I) =
    (1 / 2 : ℂ) * Complex.exp ((2 * Real.pi * ((0 : unitInterval) : ℝ) : ℝ) * Complex.I)
  simp [Complex.exp_two_pi_mul_I]

theorem punctureProd_circleLoop (s : unitInterval) :
    PairConfig.punctureProd originPuncture (circleLoop s) =
      (3 / 8 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * s) := by
  show (∏ p ∈ originPuncture,
    (((1 / 2 : ℂ) * Complex.exp ((2 * Real.pi * (s : ℝ) : ℝ) * Complex.I) - (p : ℂ)) *
      ((3 / 4 : ℂ) - (p : ℂ)))) = _
  rw [originPuncture, Finset.prod_singleton]
  have h : ((2 * Real.pi * (s : ℝ) : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I * s := by
    push_cast
    ring
  rw [h]
  ring

theorem sepSq_circleLoop (s : unitInterval) :
    PairConfig.sepSq originPuncture (circleLoop s) =
      ((1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * s) - 3 / 4) ^ 2 := by
  show ((1 / 2 : ℂ) * Complex.exp ((2 * Real.pi * (s : ℝ) : ℝ) * Complex.I) - (3 / 4 : ℂ)) ^ 2 = _
  have h : ((2 * Real.pi * (s : ℝ) : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I * s := by
    push_cast
    ring
  rw [h]

/-- The function `1 - (2 / 3) e ^ (2 π i s)` takes its values in the right half plane. -/
theorem one_sub_mem_slitPlane (s : unitInterval) :
    1 - (2 / 3 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * s) ∈ Complex.slitPlane := by
  have h : (2 * Real.pi * Complex.I * (s : ℂ)) = ((2 * Real.pi * (s : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [Complex.mem_slitPlane_iff, h]
  left
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  norm_num
  have hc := Real.cos_le_one (2 * Real.pi * (s : ℝ))
  linarith

/-- **A loop around a marked point is the covering transformation `q`.**  In the disc with one
marked point, every lift to the cover of the loop in which one point of the pair runs once
counterclockwise around the marked point, while the other rests outside the circle, ends at the
translate of its origin by `q = (1, 0)`. -/
theorem circleLoop_monodromy (Γ : C(unitInterval, LKCover originPuncture))
    (hΓ : ∀ s, LKCover.proj originPuncture (Γ s) = circleLoop s) :
    Γ 1 = LKCover.deck originPuncture (Multiplicative.ofAdd (1, 0)) (Γ 0) := by
  have hu := logProd_eq_of_path originPuncture Γ (fun s => 2 * Real.pi * Complex.I * s)
    (by fun_prop) (by simp)
    (fun s => by
      rw [hΓ, hΓ, punctureProd_circleLoop, punctureProd_circleLoop]
      simp) 1
  have hb : Continuous fun s : unitInterval =>
      2 * Complex.log (1 - (2 / 3 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * s)) -
        2 * Complex.log (1 / 3) :=
    (continuous_const.mul (Continuous.clog (by fun_prop) one_sub_mem_slitPlane)).sub
      continuous_const
  have e2 : ∀ x : ℂ, Complex.exp (2 * x) = Complex.exp x ^ 2 := fun x => by
    rw [two_mul, Complex.exp_add, sq]
  have hv := logSep_eq_of_path originPuncture Γ _ hb (by norm_num)
    (fun s => by
      rw [hΓ, hΓ, sepSq_circleLoop, sepSq_circleLoop, Complex.exp_sub, e2, e2,
        Complex.exp_log (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane s)),
        Complex.exp_log (by norm_num)]
      simp only [Set.Icc.coe_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      ring) 1
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show LKCover.proj originPuncture (Γ 1) = LKCover.proj originPuncture (Γ 0)
    rw [hΓ, hΓ, circleLoop_one]
  · show (Γ 1).1.2.1 = (Γ 0).1.2.1 + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
    rw [hu]
    simp
  · show (Γ 1).1.2.2 = (Γ 0).1.2.2 + ((0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
    rw [hv]
    simp [Complex.exp_two_pi_mul_I]
    norm_num

/-- The action of `ℤ × ℤ` on the cover by covering transformations. -/
@[implicit_reducible]
noncomputable def deckAction : MulAction (Multiplicative (ℤ × ℤ)) (LKCover P) where
  smul g x := LKCover.deck P g x
  one_smul x := by
    show LKCover.deck P 1 x = x
    rw [map_one]
    rfl
  mul_smul g g' x := by
    show LKCover.deck P (g * g') x = LKCover.deck P g (LKCover.deck P g' x)
    rw [map_mul]
    rfl

/-- **The cover is a covering space of the configuration space, with covering group `ℤ × ℤ`**:
the projection is a quotient map whose fibres are the orbits of the covering transformations,
and every point has a neighbourhood disjoint from its translates. -/
theorem isQuotientCoveringMap_proj :
    letI := deckAction P
    IsQuotientCoveringMap (LKCover.proj P) (Multiplicative (ℤ × ℤ)) := by
  let _ := deckAction P
  refine
    { toIsQuotientMap :=
        (LKCover.isOpenMap_proj P).isQuotientMap (LKCover.continuous_proj P) (proj_surjective P)
      continuous_const_smul := fun g => (LKCover.deck P g).continuous
      apply_eq_iff_mem_orbit := ?_
      disjoint := ?_ }
  · intro e₁ e₂
    constructor
    · intro h
      obtain ⟨g, hg⟩ := exists_deck_eq P e₂ e₁ h.symm
      exact ⟨g, hg⟩
    · rintro ⟨g, rfl⟩
      exact proj_deck P g e₂
  · intro e
    have hu : Continuous fun y : LKCover P => y.1.2.1 :=
      continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
    have hv : Continuous fun y : LKCover P => y.1.2.2 :=
      continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
    refine ⟨{y | ‖y.1.2.1 - e.1.2.1‖ < Real.pi ∧ ‖y.1.2.2 - e.1.2.2‖ < Real.pi}, ?_, ?_⟩
    · refine IsOpen.mem_nhds ?_ ⟨by simpa using Real.pi_pos, by simpa using Real.pi_pos⟩
      exact (isOpen_lt (hu.sub continuous_const).norm continuous_const).inter
        (isOpen_lt (hv.sub continuous_const).norm continuous_const)
    · rintro g ⟨z, ⟨y, hy, rfl⟩, hz⟩
      have ha := LKCover.eq_zero_of_norm_lt (Multiplicative.toAdd g).1 y.1.2.1 e.1.2.1 hy.1 hz.1
      have hb := LKCover.eq_zero_of_norm_lt (Multiplicative.toAdd g).2 y.1.2.2 e.1.2.2 hy.2 hz.2
      exact Multiplicative.toAdd.injective (Prod.ext ha hb)

/-- **Monodromy.**  Let `Γ` be a path of the cover above a closed path of configurations, and let
`a` and `b` be continuous logarithms, vanishing at the origin, of the quotients of the two
functions along it, with end values `2 π i m` and `2 π i n`.  Then `Γ` ends at the translate of
its origin by `(m, n)`. -/
theorem end_eq_deck (Γ : C(unitInterval, LKCover P)) (a b : unitInterval → ℂ)
    (ha : Continuous a) (hb : Continuous b) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (hprod : ∀ s, PairConfig.punctureProd P (LKCover.proj P (Γ s)) =
      PairConfig.punctureProd P (LKCover.proj P (Γ 0)) * Complex.exp (a s))
    (hsep : ∀ s, PairConfig.sepSq P (LKCover.proj P (Γ s)) =
      PairConfig.sepSq P (LKCover.proj P (Γ 0)) * Complex.exp (b s))
    (hloop : LKCover.proj P (Γ 1) = LKCover.proj P (Γ 0)) (m n : ℤ)
    (ha1 : a 1 = m * (2 * Real.pi * Complex.I)) (hb1 : b 1 = n * (2 * Real.pi * Complex.I)) :
    Γ 1 = LKCover.deck P (Multiplicative.ofAdd (m, n)) (Γ 0) := by
  apply Subtype.ext
  refine Prod.ext hloop (Prod.ext ?_ ?_)
  · show (Γ 1).1.2.1 = (Γ 0).1.2.1 + (m : ℂ) * (2 * Real.pi * Complex.I)
    rw [logProd_eq_of_path P Γ a ha ha0 hprod 1, ha1]
  · show (Γ 1).1.2.2 = (Γ 0).1.2.2 + (n : ℂ) * (2 * Real.pi * Complex.I)
    rw [logSep_eq_of_path P Γ b hb hb0 hsep 1, hb1]

/-- A path of the cover above a closed path of configurations is closed exactly when it ends
where the covering transformation `(0, 0)` sends its origin: when both logarithms return to their
initial values. -/
theorem closed_iff (Γ : C(unitInterval, LKCover P))
    (hloop : LKCover.proj P (Γ 1) = LKCover.proj P (Γ 0)) :
    Γ 1 = Γ 0 ↔ (Γ 1).1.2.1 = (Γ 0).1.2.1 ∧ (Γ 1).1.2.2 = (Γ 0).1.2.2 :=
  ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext hloop (Prod.ext h.1 h.2))⟩

/-- Along a path of the cover above the path of configurations `{α₁, α₂}` given by two arcs, the
second logarithm follows twice a continuous logarithm of the difference `α₁ - α₂`. -/
theorem exists_log_diff (α₁ α₂ : C(unitInterval, Metric.closedBall (0 : ℂ) 1))
    (h1 : ∀ s, (α₁ s : ℂ) ∉ punctures P) (h2 : ∀ s, (α₂ s : ℂ) ∉ punctures P)
    (h12 : ∀ s, α₁ s ≠ α₂ s) (Γ : C(unitInterval, LKCover P))
    (hΓ : ∀ s, LKCover.proj P (Γ s) = PairConfig.mk P (α₁ s) (α₂ s) (h1 s) (h2 s) (h12 s)) :
    ∃ L : unitInterval → ℂ, Continuous L ∧
      (∀ s, Complex.exp (L s) = (α₁ s : ℂ) - (α₂ s : ℂ)) ∧
      ∀ s, (Γ s).1.2.2 = (Γ 0).1.2.2 + 2 * (L s - L 0) := by
  have hne : ∀ s, (α₁ s : ℂ) - (α₂ s : ℂ) ≠ 0 := fun s =>
    sub_ne_zero.2 fun h => h12 s (Subtype.ext h)
  obtain ⟨L, hL, hLexp, -⟩ := Complex.exists_continuous_log_path
    (g := fun s => (α₁ s : ℂ) - (α₂ s : ℂ))
    ((continuous_subtype_val.comp α₁.continuous).sub (continuous_subtype_val.comp α₂.continuous))
    hne (u := Complex.log ((α₁ 0 : ℂ) - (α₂ 0 : ℂ))) (Complex.exp_log (hne 0))
  refine ⟨L, hL, hLexp, fun s => ?_⟩
  refine logSep_eq_of_path P Γ (fun s => 2 * (L s - L 0))
    (continuous_const.mul (hL.sub continuous_const)) (by simp) (fun s => ?_) s
  rw [hΓ, hΓ]
  show ((α₁ s : ℂ) - (α₂ s : ℂ)) ^ 2 = ((α₁ 0 : ℂ) - (α₂ 0 : ℂ)) ^ 2 * _
  rw [← hLexp s, ← hLexp 0, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Along a path of the cover above the path of configurations `{α₁, α₂}` given by two arcs, the
first logarithm follows the sum, over the marked points `p`, of a continuous logarithm of
`α₁ - p` and of a continuous logarithm of `α₂ - p`.  (Along a closed arc such a logarithm changes
by `2 π i` times the winding number of the arc around `p`.) -/
theorem exists_log_punctures (α₁ α₂ : C(unitInterval, Metric.closedBall (0 : ℂ) 1))
    (h1 : ∀ s, (α₁ s : ℂ) ∉ punctures P) (h2 : ∀ s, (α₂ s : ℂ) ∉ punctures P)
    (h12 : ∀ s, α₁ s ≠ α₂ s) (Γ : C(unitInterval, LKCover P))
    (hΓ : ∀ s, LKCover.proj P (Γ s) = PairConfig.mk P (α₁ s) (α₂ s) (h1 s) (h2 s) (h12 s)) :
    ∃ L₁ L₂ : Metric.ball (0 : ℂ) 1 → unitInterval → ℂ,
      (∀ p ∈ P, Continuous (L₁ p) ∧ Continuous (L₂ p) ∧
        (∀ s, Complex.exp (L₁ p s) = (α₁ s : ℂ) - p) ∧
        ∀ s, Complex.exp (L₂ p s) = (α₂ s : ℂ) - p) ∧
      ∀ s, (Γ s).1.2.1 =
        (Γ 0).1.2.1 + ∑ p ∈ P, ((L₁ p s - L₁ p 0) + (L₂ p s - L₂ p 0)) := by
  have hne : ∀ (α : C(unitInterval, Metric.closedBall (0 : ℂ) 1)),
      (∀ s, (α s : ℂ) ∉ punctures P) → ∀ p ∈ P, ∀ s, (α s : ℂ) - (p : ℂ) ≠ 0 :=
    fun α hα p hp s => sub_ne_zero.2 fun h => hα s ⟨p, hp, h.symm⟩
  have hex : ∀ (α : C(unitInterval, Metric.closedBall (0 : ℂ) 1)),
      (∀ s, (α s : ℂ) ∉ punctures P) → ∀ p : Metric.ball (0 : ℂ) 1,
      ∃ L : unitInterval → ℂ, p ∈ P →
        Continuous L ∧ ∀ s, Complex.exp (L s) = (α s : ℂ) - p := by
    intro α hα p
    by_cases hp : p ∈ P
    · obtain ⟨L, hL, hLexp, -⟩ := Complex.exists_continuous_log_path
        (g := fun s => (α s : ℂ) - (p : ℂ))
        ((continuous_subtype_val.comp α.continuous).sub continuous_const) (hne α hα p hp)
        (u := Complex.log ((α 0 : ℂ) - (p : ℂ))) (Complex.exp_log (hne α hα p hp 0))
      exact ⟨L, fun _ => ⟨hL, hLexp⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hp⟩
  choose L₁ hL₁ using hex α₁ h1
  choose L₂ hL₂ using hex α₂ h2
  refine ⟨L₁, L₂, fun p hp => ⟨(hL₁ p hp).1, (hL₂ p hp).1, (hL₁ p hp).2, (hL₂ p hp).2⟩,
    fun s => ?_⟩
  refine logProd_eq_of_path P Γ
    (fun s => ∑ p ∈ P, ((L₁ p s - L₁ p 0) + (L₂ p s - L₂ p 0)))
    (continuous_finsetSum _ fun p hp =>
      (((hL₁ p hp).1.sub continuous_const).add ((hL₂ p hp).1.sub continuous_const)))
    (by simp) (fun s => ?_) s
  rw [hΓ, hΓ]
  show ∏ p ∈ P, (((α₁ s : ℂ) - (p : ℂ)) * ((α₂ s : ℂ) - (p : ℂ))) =
    (∏ p ∈ P, (((α₁ 0 : ℂ) - (p : ℂ)) * ((α₂ 0 : ℂ) - (p : ℂ)))) * _
  rw [Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← (hL₁ p hp).2 s, ← (hL₂ p hp).2 s, ← (hL₁ p hp).2 0, ← (hL₂ p hp).2 0,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

/-- **When the two points change places the exponent of `t` is odd.**  Let two arcs `α₁`, `α₂`
of the disc form a path of configurations in which the two points change places: `α₁` ends where
`α₂` starts and `α₂` ends where `α₁` starts.  Then every lift of this closed path to the cover
ends at the translate of its origin by some `(m, n)` with `n` odd. -/
theorem odd_of_exchange (α₁ α₂ : C(unitInterval, Metric.closedBall (0 : ℂ) 1))
    (h1 : ∀ s, (α₁ s : ℂ) ∉ punctures P) (h2 : ∀ s, (α₂ s : ℂ) ∉ punctures P)
    (h12 : ∀ s, α₁ s ≠ α₂ s) (hex : α₁ 1 = α₂ 0 ∧ α₂ 1 = α₁ 0)
    (Γ : C(unitInterval, LKCover P))
    (hΓ : ∀ s, LKCover.proj P (Γ s) = PairConfig.mk P (α₁ s) (α₂ s) (h1 s) (h2 s) (h12 s)) :
    ∃ m n : ℤ, Odd n ∧ Γ 1 = LKCover.deck P (Multiplicative.ofAdd (m, n)) (Γ 0) := by
  obtain ⟨L, -, hLexp, hL⟩ := exists_log_diff P α₁ α₂ h1 h2 h12 Γ hΓ
  have hloop : LKCover.proj P (Γ 0) = LKCover.proj P (Γ 1) := by
    rw [hΓ, hΓ]
    exact Quotient.sound (Or.inr (Prod.ext hex.2.symm hex.1.symm))
  obtain ⟨g, hg⟩ := exists_deck_eq P (Γ 0) (Γ 1) hloop
  have h3 : Complex.exp (L 1 - L 0 - Real.pi * Complex.I) = 1 := by
    rw [Complex.exp_sub, Complex.exp_sub, hLexp, hLexp, Complex.exp_pi_mul_I, hex.1, hex.2]
    have hne : (α₂ 0 : ℂ) - (α₁ 0 : ℂ) ≠ 0 := sub_ne_zero.2 fun h => h12 0 (Subtype.ext h.symm)
    have : (α₁ 0 : ℂ) - (α₂ 0 : ℂ) = -((α₂ 0 : ℂ) - (α₁ 0 : ℂ)) := by ring
    rw [this]
    field_simp
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h3
  have h4 : (Γ 1).1.2.2 = (Γ 0).1.2.2 +
      ((Multiplicative.toAdd g).2 : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [← hg]
    rfl
  have h5 : (((Multiplicative.toAdd g).2 : ℤ) : ℂ) = ((2 * k + 1 : ℤ) : ℂ) := by
    have h6 : (((Multiplicative.toAdd g).2 : ℂ) - (2 * k + 1)) * (2 * Real.pi * Complex.I) = 0 := by
      linear_combination (-1 : ℂ) * h4 + hL 1 + 2 * hk
    rcases mul_eq_zero.1 h6 with h7 | h7
    · push_cast
      linear_combination h7
    · exact absurd h7 Complex.two_pi_I_ne_zero
  refine ⟨(Multiplicative.toAdd g).1, (Multiplicative.toAdd g).2, ?_, hg.symm⟩
  rw [Int.cast_injective h5]
  exact odd_two_mul_add_one k

/-- **When both points return to their places the exponent of `t` is even.**  Let two closed
arcs `α₁`, `α₂` of the disc form a path of configurations.  Then every lift of this closed path to
the cover ends at the translate of its origin by some `(m, n)` with `n` even. -/
theorem even_of_closed (α₁ α₂ : C(unitInterval, Metric.closedBall (0 : ℂ) 1))
    (h1 : ∀ s, (α₁ s : ℂ) ∉ punctures P) (h2 : ∀ s, (α₂ s : ℂ) ∉ punctures P)
    (h12 : ∀ s, α₁ s ≠ α₂ s) (hcl : α₁ 1 = α₁ 0 ∧ α₂ 1 = α₂ 0)
    (Γ : C(unitInterval, LKCover P))
    (hΓ : ∀ s, LKCover.proj P (Γ s) = PairConfig.mk P (α₁ s) (α₂ s) (h1 s) (h2 s) (h12 s)) :
    ∃ m n : ℤ, Even n ∧ Γ 1 = LKCover.deck P (Multiplicative.ofAdd (m, n)) (Γ 0) := by
  obtain ⟨L, -, hLexp, hL⟩ := exists_log_diff P α₁ α₂ h1 h2 h12 Γ hΓ
  have hloop : LKCover.proj P (Γ 0) = LKCover.proj P (Γ 1) := by
    rw [hΓ, hΓ]
    exact Quotient.sound (Or.inl (Prod.ext hcl.1.symm hcl.2.symm))
  obtain ⟨g, hg⟩ := exists_deck_eq P (Γ 0) (Γ 1) hloop
  have h3 : Complex.exp (L 1 - L 0) = 1 := by
    rw [Complex.exp_sub, hLexp, hLexp, hcl.1, hcl.2]
    exact div_self (sub_ne_zero.2 fun h => h12 0 (Subtype.ext h))
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h3
  have h4 : (Γ 1).1.2.2 = (Γ 0).1.2.2 +
      ((Multiplicative.toAdd g).2 : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [← hg]
    rfl
  have h5 : (((Multiplicative.toAdd g).2 : ℤ) : ℂ) = ((2 * k : ℤ) : ℂ) := by
    have h6 : (((Multiplicative.toAdd g).2 : ℂ) - 2 * k) * (2 * Real.pi * Complex.I) = 0 := by
      linear_combination (-1 : ℂ) * h4 + hL 1 + 2 * hk
    rcases mul_eq_zero.1 h6 with h7 | h7
    · push_cast
      linear_combination h7
    · exact absurd h7 Complex.two_pi_I_ne_zero
  refine ⟨(Multiplicative.toAdd g).1, (Multiplicative.toAdd g).2, ?_, hg.symm⟩
  rw [Int.cast_injective h5]
  exact even_two_mul k

theorem norm_exp_two_pi (s : unitInterval) :
    ‖Complex.exp (2 * Real.pi * Complex.I * s)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

theorem norm_exp_pi (s : unitInterval) : ‖Complex.exp (Real.pi * Complex.I * s)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-- For `‖c‖ < 1`, a continuous logarithm of `s ↦ (1 + c e ^ (2 π i s)) / (1 + c)` that vanishes
at both ends of the interval. -/
noncomputable def smallLog (c : ℂ) (s : unitInterval) : ℂ :=
  Complex.log (1 + c * Complex.exp (2 * Real.pi * Complex.I * s)) - Complex.log (1 + c)

theorem one_add_mem_slitPlane {c : ℂ} (hc : ‖c‖ < 1) (s : unitInterval) :
    1 + c * Complex.exp (2 * Real.pi * Complex.I * s) ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_of_norm_lt_one ?_
  rw [norm_mul, norm_exp_two_pi, mul_one]
  exact hc

theorem continuous_smallLog {c : ℂ} (hc : ‖c‖ < 1) : Continuous (smallLog c) :=
  (Continuous.clog (by fun_prop) (one_add_mem_slitPlane hc)).sub continuous_const

theorem smallLog_zero (c : ℂ) : smallLog c 0 = 0 := by
  simp [smallLog]

theorem smallLog_one (c : ℂ) : smallLog c 1 = 0 := by
  simp [smallLog, Complex.exp_two_pi_mul_I]

theorem exp_smallLog {c : ℂ} (hc : ‖c‖ < 1) (s : unitInterval) :
    Complex.exp (smallLog c s) =
      (1 + c * Complex.exp (2 * Real.pi * Complex.I * s)) / (1 + c) := by
  rw [smallLog, Complex.exp_sub,
    Complex.exp_log (Complex.slitPlane_ne_zero (one_add_mem_slitPlane hc s)),
    Complex.exp_log (Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one hc))]

variable {P}

/-- The marked point `p` has room of radius `2 r` around it: no other marked point and no point
outside the disc lies within distance `2 r` of `p`. -/
def Roomy (P : Finset (Metric.ball (0 : ℂ) 1)) (p : Metric.ball (0 : ℂ) 1) (r : ℝ) : Prop :=
  p ∈ P ∧ 0 < r ∧ (∀ p' ∈ P, p' ≠ p → 2 * r < ‖(p : ℂ) - (p' : ℂ)‖) ∧ ‖(p : ℂ)‖ + 2 * r ≤ 1

theorem exists_roomy (hP : P.Nonempty) : ∃ p r, Roomy P p r := by
  obtain ⟨p, hp⟩ := hP
  have hfin : (Subtype.val '' ((P.erase p : Finset (Metric.ball (0 : ℂ) 1)) :
      Set (Metric.ball (0 : ℂ) 1)) : Set ℂ).Finite := (P.erase p).finite_toSet.image _
  have hnot : (p : ℂ) ∉ (Subtype.val '' ((P.erase p : Finset (Metric.ball (0 : ℂ) 1)) :
      Set (Metric.ball (0 : ℂ) 1)) : Set ℂ) := by
    rintro ⟨p', hp', h⟩
    rw [Subtype.ext h] at hp'
    exact (Finset.notMem_erase p P) hp'
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl (p : ℂ) hnot
  have hp1 : ‖(p : ℂ)‖ < 1 := mem_ball_zero_iff.1 p.2
  refine ⟨p, min ε (1 - ‖(p : ℂ)‖) / 3, hp, by positivity, fun p' hp' hne => ?_, ?_⟩
  · have h1 : ε ≤ ‖(p : ℂ) - (p' : ℂ)‖ := by
      by_contra hcon
      refine hball (show (p' : ℂ) ∈ Metric.ball (p : ℂ) ε from ?_)
        ⟨p', Finset.mem_erase.2 ⟨hne, hp'⟩, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
      exact not_le.1 hcon
    have h2 := min_le_left ε (1 - ‖(p : ℂ)‖)
    linarith
  · have h2 := min_le_right ε (1 - ‖(p : ℂ)‖)
    linarith

variable {p : Metric.ball (0 : ℂ) 1} {r : ℝ}

theorem Roomy.norm_le (h : Roomy P p r) {z : ℂ} (hz : ‖z - p‖ ≤ 2 * r) : ‖z‖ ≤ 1 := by
  have h1 : ‖z‖ ≤ ‖z - p‖ + ‖(p : ℂ)‖ := by
    have := norm_add_le (z - p) (p : ℂ)
    rwa [sub_add_cancel] at this
  linarith [h.2.2.2]

theorem Roomy.notMem (h : Roomy P p r) {z : ℂ} (hz1 : r ≤ ‖z - p‖) (hz2 : ‖z - p‖ ≤ 2 * r) :
    z ∉ punctures P := by
  rintro ⟨p', hp', rfl⟩
  by_cases hpp : p' = p
  · rw [hpp, sub_self, norm_zero] at hz1
    linarith [h.2.1]
  · have := h.2.2.1 p' hp' hpp
    rw [norm_sub_rev] at hz2
    linarith

theorem Roomy.pos (h : Roomy P p r) : 0 < r :=
  h.2.1

/-- The first point of the loop around `p`: it runs once counterclockwise through the circle of
radius `r` about `p`. -/
noncomputable def circlePt (p : Metric.ball (0 : ℂ) 1) (r : ℝ) (s : unitInterval) : ℂ :=
  p + r * Complex.exp (2 * Real.pi * Complex.I * s)

/-- The two points of the exchange loop: antipodes on the circle of radius `r / 2` about
`p + 3 r / 2`. -/
noncomputable def swapPt (p : Metric.ball (0 : ℂ) 1) (r : ℝ) (ε : ℝ) (s : unitInterval) : ℂ :=
  p + 3 * r / 2 + ε * (r / 2) * Complex.exp (Real.pi * Complex.I * s)

theorem norm_circlePt_sub (h : Roomy P p r) (s : unitInterval) : ‖circlePt p r s - p‖ = r := by
  rw [circlePt, add_sub_cancel_left, norm_mul, norm_exp_two_pi, mul_one, Complex.norm_real,
    Real.norm_of_nonneg h.pos.le]

theorem norm_far_sub (h : Roomy P p r) : ‖((p : ℂ) + 2 * r) - p‖ = 2 * r := by
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg h.pos.le]
  simp

theorem norm_swapPt_sub (h : Roomy P p r) {ε : ℝ} (hε : |ε| = 1) (s : unitInterval) :
    r ≤ ‖swapPt p r ε s - p‖ ∧ ‖swapPt p r ε s - p‖ ≤ 2 * r := by
  have hr := h.pos
  have e1 : swapPt p r ε s - p = ((3 * r / 2 : ℝ) : ℂ) +
      ((ε * (r / 2) : ℝ) : ℂ) * Complex.exp (Real.pi * Complex.I * s) := by
    rw [swapPt]
    push_cast
    ring
  have e2 : ‖((3 * r / 2 : ℝ) : ℂ)‖ = 3 * r / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have e3 : ‖((ε * (r / 2) : ℝ) : ℂ) * Complex.exp (Real.pi * Complex.I * s)‖ = r / 2 := by
    rw [norm_mul, norm_exp_pi, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, hε, one_mul,
      abs_of_pos (by positivity)]
  rw [e1]
  constructor
  · have := norm_sub_norm_le ((3 * r / 2 : ℝ) : ℂ)
      (-(((ε * (r / 2) : ℝ) : ℂ) * Complex.exp (Real.pi * Complex.I * s)))
    rw [sub_neg_eq_add, norm_neg, e2, e3] at this
    linarith
  · have := norm_add_le ((3 * r / 2 : ℝ) : ℂ)
      (((ε * (r / 2) : ℝ) : ℂ) * Complex.exp (Real.pi * Complex.I * s))
    rw [e2, e3] at this
    linarith

/-- A loop of configurations around the marked point `p`: the first point runs once
counterclockwise through the circle of radius `r` about `p`, the second rests at `p + 2 r`. -/
noncomputable def loopQ (h : Roomy P p r) (s : unitInterval) : PairConfig P :=
  PairConfig.mk P
    ⟨circlePt p r s, mem_closedBall_zero_iff.2
      (h.norm_le (by rw [norm_circlePt_sub h]; linarith [h.pos]))⟩
    ⟨(p : ℂ) + 2 * r, mem_closedBall_zero_iff.2 (h.norm_le (norm_far_sub h).le)⟩
    (h.notMem (norm_circlePt_sub h s).ge (by rw [norm_circlePt_sub h]; linarith [h.pos]))
    (h.notMem (by rw [norm_far_sub h]; linarith [h.pos]) (norm_far_sub h).le)
    (fun e => by
      have e1 : ‖circlePt p r s - p‖ = ‖((p : ℂ) + 2 * r) - p‖ := by
        rw [show circlePt p r s = (p : ℂ) + 2 * r from congrArg Subtype.val e]
      rw [norm_circlePt_sub h, norm_far_sub h] at e1
      linarith [h.pos])

/-- A loop of configurations in which the two points `p + r` and `p + 2 r` change places by a
counterclockwise half rotation about their midpoint. -/
noncomputable def loopT (h : Roomy P p r) (s : unitInterval) : PairConfig P :=
  PairConfig.mk P
    ⟨swapPt p r (-1) s, mem_closedBall_zero_iff.2
      (h.norm_le (norm_swapPt_sub h (by simp) s).2)⟩
    ⟨swapPt p r 1 s, mem_closedBall_zero_iff.2 (h.norm_le (norm_swapPt_sub h (by simp) s).2)⟩
    (h.notMem (norm_swapPt_sub h (by simp) s).1 (norm_swapPt_sub h (by simp) s).2)
    (h.notMem (norm_swapPt_sub h (by simp) s).1 (norm_swapPt_sub h (by simp) s).2)
    (fun e => by
      have e1 : swapPt p r (-1) s = swapPt p r 1 s := congrArg Subtype.val e
      have e2 : (r : ℂ) * Complex.exp (Real.pi * Complex.I * s) = 0 := by
        rw [swapPt, swapPt] at e1
        push_cast at e1
        linear_combination (-1 : ℂ) * e1
      rcases mul_eq_zero.1 e2 with e3 | e3
      · exact h.pos.ne' (by exact_mod_cast e3)
      · exact Complex.exp_ne_zero _ e3)

theorem continuous_loopQ (h : Roomy P p r) : Continuous (loopQ h) := by
  refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_const
  unfold circlePt
  fun_prop

theorem continuous_loopT (h : Roomy P p r) : Continuous (loopT h) := by
  refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
  · unfold swapPt
    fun_prop
  · unfold swapPt
    fun_prop

theorem loopQ_one (h : Roomy P p r) : loopQ h 1 = loopQ h 0 := by
  refine Quotient.sound (Or.inl (Prod.ext (Subtype.ext ?_) rfl))
  show circlePt p r 1 = circlePt p r 0
  simp [circlePt, Complex.exp_two_pi_mul_I]

theorem loopT_one (h : Roomy P p r) : loopT h 1 = loopT h 0 := by
  refine Quotient.sound (Or.inr (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
  · show swapPt p r (-1) 1 = swapPt p r 1 0
    simp [swapPt, Complex.exp_pi_mul_I]
  · show swapPt p r 1 1 = swapPt p r (-1) 0
    simp [swapPt, Complex.exp_pi_mul_I]

theorem loopT_zero (h : Roomy P p r) : loopT h 0 = loopQ h 0 := by
  refine Quotient.sound (Or.inl (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
  · show swapPt p r (-1) 0 = circlePt p r 0
    simp [swapPt, circlePt]
    ring
  · show swapPt p r 1 0 = (p : ℂ) + 2 * r
    simp [swapPt]
    ring

theorem norm_ratio_lt (h : Roomy P p r) {p' : Metric.ball (0 : ℂ) 1} (hp' : p' ∈ P)
    (hne : p' ≠ p) : ‖(r : ℂ) / ((p : ℂ) - p')‖ < 1 := by
  have h1 := h.2.2.1 p' hp' hne
  have hr := h.pos
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one (by linarith)]
  linarith

/-- A continuous logarithm of the product function along `loopQ`: the factor of `p` winds once
around the origin, and every other factor stays in a half plane. -/
noncomputable def logProdQ (P : Finset (Metric.ball (0 : ℂ) 1)) (p : Metric.ball (0 : ℂ) 1)
    (r : ℝ) (s : unitInterval) : ℂ :=
  ∑ p' ∈ P, if p' = p then 2 * Real.pi * Complex.I * s else smallLog (r / ((p : ℂ) - p')) s

theorem continuous_logProdQ (h : Roomy P p r) : Continuous (logProdQ P p r) := by
  unfold logProdQ
  refine continuous_finsetSum _ fun p' hp' => ?_
  by_cases hpp : p' = p
  · simp only [if_pos hpp]
    fun_prop
  · simp only [if_neg hpp]
    exact continuous_smallLog (norm_ratio_lt h hp' hpp)

theorem logProdQ_zero : logProdQ P p r 0 = 0 := by
  unfold logProdQ
  refine Finset.sum_eq_zero fun p' _ => ?_
  split_ifs
  · simp
  · exact smallLog_zero _

theorem logProdQ_one (h : Roomy P p r) : logProdQ P p r 1 = 2 * Real.pi * Complex.I := by
  unfold logProdQ
  simp only [smallLog_one, Set.Icc.coe_one, Complex.ofReal_one, mul_one]
  rw [Finset.sum_ite_eq' P p, if_pos h.1]

theorem punctureProd_loopQ (h : Roomy P p r) (s : unitInterval) :
    PairConfig.punctureProd P (loopQ h s) =
      PairConfig.punctureProd P (loopQ h 0) * Complex.exp (logProdQ P p r s) := by
  show (∏ p' ∈ P, ((circlePt p r s - (p' : ℂ)) * (((p : ℂ) + 2 * r) - (p' : ℂ)))) =
    (∏ p' ∈ P, ((circlePt p r 0 - (p' : ℂ)) * (((p : ℂ) + 2 * r) - (p' : ℂ)))) * _
  rw [logProdQ, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p' hp' => ?_
  by_cases hpp : p' = p
  · rw [if_pos hpp, hpp]
    simp only [circlePt, Set.Icc.coe_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring
  · rw [if_neg hpp, exp_smallLog (norm_ratio_lt h hp' hpp)]
    have h1 : (p : ℂ) - p' ≠ 0 := sub_ne_zero.2 fun e => hpp (Subtype.ext e.symm)
    have h2 : 1 + (r : ℂ) / ((p : ℂ) - p') ≠ 0 :=
      Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one (norm_ratio_lt h hp' hpp))
    rw [← mul_div_assoc, eq_div_iff h2]
    simp only [circlePt, Set.Icc.coe_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp
    ring

theorem sepSq_loopQ (h : Roomy P p r) (s : unitInterval) :
    PairConfig.sepSq P (loopQ h s) =
      PairConfig.sepSq P (loopQ h 0) * Complex.exp (2 * smallLog (-1 / 2) s) := by
  show (circlePt p r s - ((p : ℂ) + 2 * r)) ^ 2 = (circlePt p r 0 - ((p : ℂ) + 2 * r)) ^ 2 * _
  have hc : ‖(-1 / 2 : ℂ)‖ < 1 := by
    rw [norm_div, norm_neg, norm_one, Complex.norm_ofNat]
    norm_num
  rw [show (2 : ℂ) * smallLog (-1 / 2) s = ((2 : ℕ) : ℂ) * smallLog (-1 / 2) s by push_cast; ring,
    Complex.exp_nat_mul, exp_smallLog hc]
  simp only [circlePt, Set.Icc.coe_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  ring

/-- **Winding once around a marked point is the covering transformation `q`.**  Every lift of the
loop `loopQ` ends at the translate of its origin by `q = (1, 0)`. -/
theorem monodromy_loopQ (h : Roomy P p r) (Γ : C(unitInterval, LKCover P))
    (hΓ : ∀ s, LKCover.proj P (Γ s) = loopQ h s) :
    Γ 1 = LKCover.deck P (Multiplicative.ofAdd (1, 0)) (Γ 0) := by
  have hc : ‖(-1 / 2 : ℂ)‖ < 1 := by
    rw [norm_div, norm_neg, norm_one, Complex.norm_ofNat]
    norm_num
  refine end_eq_deck P Γ (logProdQ P p r) (fun s => 2 * smallLog (-1 / 2) s)
    (continuous_logProdQ h) (continuous_const.mul (continuous_smallLog hc)) logProdQ_zero
    (by simp [smallLog_zero]) (fun s => ?_) (fun s => ?_) ?_ 1 0 ?_ ?_
  · rw [hΓ, hΓ]
    exact punctureProd_loopQ h s
  · rw [hΓ, hΓ]
    exact sepSq_loopQ h s
  · rw [hΓ, hΓ]
    exact loopQ_one h
  · rw [logProdQ_one h]
    simp
  · simp [smallLog_one]

theorem lt_norm_centre_sub (h : Roomy P p r) {p' : Metric.ball (0 : ℂ) 1} (hp' : p' ∈ P) :
    r / 2 < ‖(p : ℂ) + 3 * r / 2 - p'‖ := by
  have hr := h.pos
  have e : ‖((3 * r / 2 : ℝ) : ℂ)‖ = 3 * r / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  by_cases hpp : p' = p
  · have e1 : (p : ℂ) + 3 * r / 2 - p' = ((3 * r / 2 : ℝ) : ℂ) := by
      rw [hpp]
      push_cast
      ring
    rw [e1, e]
    linarith
  · have h1 := h.2.2.1 p' hp' hpp
    have h2 : ‖(p : ℂ) - p'‖ ≤ ‖(p : ℂ) + 3 * r / 2 - p'‖ + ‖((3 * r / 2 : ℝ) : ℂ)‖ := by
      have e2 : (p : ℂ) - p' = ((p : ℂ) + 3 * r / 2 - p') - ((3 * r / 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [e2]
      exact norm_sub_le _ _
    rw [e] at h2
    linarith

theorem norm_centre_ratio_lt (h : Roomy P p r) {p' : Metric.ball (0 : ℂ) 1} (hp' : p' ∈ P) :
    ‖-(((r : ℂ) / 2) ^ 2 / ((p : ℂ) + 3 * r / 2 - p') ^ 2)‖ < 1 := by
  have hr := h.pos
  have h1 := lt_norm_centre_sub h hp'
  have e : ‖(r : ℂ) / 2‖ = r / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_ofNat]
  rw [norm_neg, norm_div, norm_pow, norm_pow, e, div_lt_one (pow_pos (by linarith) 2)]
  exact pow_lt_pow_left₀ h1 (by positivity) (by norm_num)

/-- A continuous logarithm of the product function along `loopT`: no factor leaves a half
plane. -/
noncomputable def logProdT (P : Finset (Metric.ball (0 : ℂ) 1)) (p : Metric.ball (0 : ℂ) 1)
    (r : ℝ) (s : unitInterval) : ℂ :=
  ∑ p' ∈ P, smallLog (-(((r : ℂ) / 2) ^ 2 / ((p : ℂ) + 3 * r / 2 - p') ^ 2)) s

theorem continuous_logProdT (h : Roomy P p r) : Continuous (logProdT P p r) := by
  unfold logProdT
  exact continuous_finsetSum _ fun p' hp' => continuous_smallLog (norm_centre_ratio_lt h hp')

theorem punctureProd_loopT (h : Roomy P p r) (s : unitInterval) :
    PairConfig.punctureProd P (loopT h s) =
      PairConfig.punctureProd P (loopT h 0) * Complex.exp (logProdT P p r s) := by
  show (∏ p' ∈ P, ((swapPt p r (-1) s - (p' : ℂ)) * (swapPt p r 1 s - (p' : ℂ)))) =
    (∏ p' ∈ P, ((swapPt p r (-1) 0 - (p' : ℂ)) * (swapPt p r 1 0 - (p' : ℂ)))) * _
  rw [logProdT, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p' hp' => ?_
  rw [exp_smallLog (norm_centre_ratio_lt h hp')]
  have h1 : (p : ℂ) + 3 * r / 2 - p' ≠ 0 := by
    intro e
    have := lt_norm_centre_sub h hp'
    rw [e, norm_zero] at this
    linarith [h.pos]
  have h2 : 1 + -(((r : ℂ) / 2) ^ 2 / ((p : ℂ) + 3 * r / 2 - p') ^ 2) ≠ 0 :=
    Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one (norm_centre_ratio_lt h hp'))
  have hE : Complex.exp (2 * Real.pi * Complex.I * s) =
      Complex.exp (Real.pi * Complex.I * s) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have key : ∀ M e : ℂ, M ≠ 0 →
      (M - (r : ℂ) / 2 * e) * (M + (r : ℂ) / 2 * e) * (1 + -(((r : ℂ) / 2) ^ 2 / M ^ 2)) =
        (M - (r : ℂ) / 2) * (M + (r : ℂ) / 2) * (1 + -(((r : ℂ) / 2) ^ 2 / M ^ 2) * e ^ 2) := by
    intro M e hM
    field_simp
    ring
  rw [hE, ← mul_div_assoc, eq_div_iff h2]
  simp only [swapPt, Set.Icc.coe_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    Complex.ofReal_neg, Complex.ofReal_one]
  linear_combination key ((p : ℂ) + 3 * r / 2 - p') (Complex.exp (Real.pi * Complex.I * s)) h1

theorem sepSq_loopT (h : Roomy P p r) (s : unitInterval) :
    PairConfig.sepSq P (loopT h s) =
      PairConfig.sepSq P (loopT h 0) * Complex.exp (2 * Real.pi * Complex.I * s) := by
  show (swapPt p r (-1) s - swapPt p r 1 s) ^ 2 = (swapPt p r (-1) 0 - swapPt p r 1 0) ^ 2 * _
  have hE : Complex.exp (2 * Real.pi * Complex.I * s) =
      Complex.exp (Real.pi * Complex.I * s) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hE]
  simp only [swapPt, Set.Icc.coe_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    Complex.ofReal_neg, Complex.ofReal_one]
  ring

/-- **Exchanging the two points is the covering transformation `t`.**  Every lift of the loop
`loopT` ends at the translate of its origin by `t = (0, 1)`. -/
theorem monodromy_loopT (h : Roomy P p r) (Γ : C(unitInterval, LKCover P))
    (hΓ : ∀ s, LKCover.proj P (Γ s) = loopT h s) :
    Γ 1 = LKCover.deck P (Multiplicative.ofAdd (0, 1)) (Γ 0) := by
  refine end_eq_deck P Γ (logProdT P p r) (fun s => 2 * Real.pi * Complex.I * s)
    (continuous_logProdT h) (by fun_prop)
    (Finset.sum_eq_zero fun p' _ => smallLog_zero _) (by simp) (fun s => ?_) (fun s => ?_) ?_ 0 1
    ?_ ?_
  · rw [hΓ, hΓ]
    exact punctureProd_loopT h s
  · rw [hΓ, hΓ]
    exact sepSq_loopT h s
  · rw [hΓ, hΓ]
    exact loopT_one h
  · rw [logProdT, Finset.sum_eq_zero fun p' _ => smallLog_one _]
    simp
  · simp

/-- Every point above the configuration `{p + r, p + 2 r}` is joined by a path of the cover to
its translate by `q`: the lift of the loop around the marked point `p`. -/
theorem joined_deck_q (h : Roomy P p r) (x : LKCover P) (hx : LKCover.proj P x = loopQ h 0) :
    Joined x (LKCover.deck P (Multiplicative.ofAdd (1, 0)) x) := by
  obtain ⟨Γ, hΓ0, hΓ⟩ := exists_path_lift P ⟨loopQ h, continuous_loopQ h⟩ x hx
  have h1 := monodromy_loopQ h Γ hΓ
  rw [hΓ0] at h1
  exact ⟨{ toContinuousMap := Γ, source' := hΓ0, target' := h1 }⟩

/-- Every point above the configuration `{p + r, p + 2 r}` is joined by a path of the cover to
its translate by `t`: the lift of the loop in which the two points change places. -/
theorem joined_deck_t (h : Roomy P p r) (x : LKCover P) (hx : LKCover.proj P x = loopQ h 0) :
    Joined x (LKCover.deck P (Multiplicative.ofAdd (0, 1)) x) := by
  obtain ⟨Γ, hΓ0, hΓ⟩ := exists_path_lift P ⟨loopT h, continuous_loopT h⟩ x
    (hx.trans (loopT_zero h).symm)
  have h1 := monodromy_loopT h Γ hΓ
  rw [hΓ0] at h1
  exact ⟨{ toContinuousMap := Γ, source' := hΓ0, target' := h1 }⟩

/-- Every point above the configuration `{p + r, p + 2 r}` is joined by a path of the cover to all
its translates. -/
theorem joined_deck (h : Roomy P p r) (g : Multiplicative (ℤ × ℤ)) (x : LKCover P)
    (hx : LKCover.proj P x = loopQ h 0) : Joined x (LKCover.deck P g x) := by
  let H : Subgroup (Multiplicative (ℤ × ℤ)) :=
    { carrier := {g | ∀ x, LKCover.proj P x = loopQ h 0 → Joined x (LKCover.deck P g x)}
      one_mem' := fun x _ => by
        rw [map_one]
        exact Joined.refl x
      mul_mem' := fun {g g'} hg hg' x hx => by
        rw [map_mul]
        exact (hg' x hx).trans (hg _ hx)
      inv_mem' := fun {g} hg x hx => by
        have h1 := hg (LKCover.deck P g⁻¹ x) hx
        have e : LKCover.deck P g (LKCover.deck P g⁻¹ x) = x :=
          calc LKCover.deck P g (LKCover.deck P g⁻¹ x) = LKCover.deck P (g * g⁻¹) x := by
                rw [map_mul]
                rfl
            _ = x := by
                rw [mul_inv_cancel, map_one]
                rfl
        rw [e] at h1
        exact h1.symm }
  have hq : Multiplicative.ofAdd ((1, 0) : ℤ × ℤ) ∈ H := fun x hx => joined_deck_q h x hx
  have ht : Multiplicative.ofAdd ((0, 1) : ℤ × ℤ) ∈ H := fun x hx => joined_deck_t h x hx
  have e : g = Multiplicative.ofAdd ((1, 0) : ℤ × ℤ) ^ (Multiplicative.toAdd g).1 *
      Multiplicative.ofAdd ((0, 1) : ℤ × ℤ) ^ (Multiplicative.toAdd g).2 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_zpow, toAdd_zpow]
    refine Prod.ext ?_ ?_ <;> simp
  have hg : g ∈ H := by
    rw [e]
    exact H.mul_mem (H.zpow_mem hq _) (H.zpow_mem ht _)
  exact hg x hx

/-- **The cover is connected when there is a marked point.**  The loops around a marked point
and the exchange of the two points realise the two generators of the covering group, so the fibre
above one configuration lies in one path component; every other point is joined to this fibre by
the lift of a path of the configuration space. -/
theorem pathConnectedSpace_of_nonempty (hP : P.Nonempty) : PathConnectedSpace (LKCover P) := by
  obtain ⟨p, r, h⟩ := exists_roomy hP
  have key : ∀ x : LKCover P, ∃ x', LKCover.proj P x' = loopQ h 0 ∧ Joined x x' := by
    intro x
    obtain ⟨γ⟩ := PathConnectedSpace.joined (LKCover.proj P x) (loopQ h 0)
    obtain ⟨Γ, hΓ0, hΓ⟩ := exists_path_lift P γ.toContinuousMap x γ.source.symm
    exact ⟨Γ 1, (hΓ 1).trans γ.target, ⟨{ toContinuousMap := Γ, source' := hΓ0, target' := rfl }⟩⟩
  obtain ⟨x₀, -⟩ := proj_surjective P (loopQ h 0)
  refine ⟨⟨x₀⟩, fun x y => ?_⟩
  obtain ⟨x', hx', hxx'⟩ := key x
  obtain ⟨y', hy', hyy'⟩ := key y
  obtain ⟨g, hg⟩ := exists_deck_eq P x' y' (hx'.trans hy'.symm)
  have h1 := joined_deck h g x' hx'
  rw [hg] at h1
  exact (hxx'.trans h1).trans hyy'.symm

/-- **Without marked points the cover is a disjoint union of copies of a smaller cover.**  The
product function is then the constant `1`, so the first logarithm is an integer multiple of
`2 π i`, constant on components; the cover is the product of `ℤ` and the covering space of the
configuration space on which only a logarithm of the squared difference is chosen. -/
theorem nonempty_homeomorph_empty :
    Nonempty (LKCover (∅ : Finset (Metric.ball (0 : ℂ) 1)) ≃ₜ
      ℤ × {w : PairConfig (∅ : Finset (Metric.ball (0 : ℂ) 1)) × ℂ //
        Complex.exp w.2 = PairConfig.sepSq ∅ w.1}) := by
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hex : ∀ x : LKCover (∅ : Finset (Metric.ball (0 : ℂ) 1)),
      ∃ n : ℤ, x.1.2.1 = n * (2 * Real.pi * Complex.I) := fun x =>
    Complex.exp_eq_one_iff.1 (x.2.1.trans (punctureProd_empty _))
  choose idx hidx using hex
  have hcont : Continuous idx := by
    refine Complex.isClosedEmbedding_intCast.isInducing.continuous_iff.2 ?_
    have e : ((↑) : ℤ → ℂ) ∘ idx = fun x => x.1.2.1 / (2 * Real.pi * Complex.I) := by
      funext x
      rw [hidx x, Function.comp_apply, mul_div_cancel_right₀ _ hpi]
    rw [e]
    exact (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).div_const _
  refine ⟨
    { toFun := fun x => (idx x, ⟨(x.1.1, x.1.2.2), x.2.2⟩)
      invFun := fun y => ⟨(y.2.1.1, (y.1 : ℂ) * (2 * Real.pi * Complex.I), y.2.1.2),
        (Complex.exp_int_mul_two_pi_mul_I y.1).trans (punctureProd_empty _).symm, y.2.2⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl (Prod.ext (hidx x).symm rfl))
      right_inv := fun y => ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }⟩
  · refine Prod.ext ?_ rfl
    have h1 := hidx ⟨(y.2.1.1, (y.1 : ℂ) * (2 * Real.pi * Complex.I), y.2.1.2),
      (Complex.exp_int_mul_two_pi_mul_I y.1).trans (punctureProd_empty _).symm, y.2.2⟩
    exact (Int.cast_injective (mul_right_cancel₀ hpi h1)).symm
  · refine hcont.prodMk (Continuous.subtype_mk ?_ _)
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  · refine Continuous.subtype_mk ?_ _
    refine (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      (Continuous.prodMk ?_ (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
    exact (Complex.isClosedEmbedding_intCast.continuous.comp continuous_fst).mul continuous_const

/-- Without marked points the cover is not connected: the first logarithm takes the values `0`
and `2 π i` but no value in between. -/
theorem not_connectedSpace_empty :
    ¬ ConnectedSpace (LKCover (∅ : Finset (Metric.ball (0 : ℂ) 1))) := by
  intro hc
  obtain ⟨x, -⟩ := proj_surjective ∅ (PairConfig.base ∅)
  have hg : Continuous fun y : LKCover (∅ : Finset (Metric.ball (0 : ℂ) 1)) => y.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have h := Complex.eq_of_continuous_of_forall_exists_int_mul hg
    (fun y => Complex.exp_eq_one_iff.1 (y.2.1.trans (punctureProd_empty _)))
    (LKCover.deck ∅ (Multiplicative.ofAdd (1, 0)) x) x
  have h2 : (LKCover.deck ∅ (Multiplicative.ofAdd (1, 0)) x).1.2.1 =
      x.1.2.1 + 2 * Real.pi * Complex.I := congrArg Prod.fst (deck_q ∅ x)
  simp only [h2] at h
  exact Complex.two_pi_I_ne_zero (by linear_combination h)

/-- Without marked points the first logarithm at the base point is `0`. -/
theorem base_fst_empty : (LKCover.base (∅ : Finset (Metric.ball (0 : ℂ) 1))).1.2.1 = 0 := by
  show Complex.log (PairConfig.punctureProd ∅ (PairConfig.base ∅)) = 0
  rw [punctureProd_empty, Complex.log_one]

/-- When the origin is the only marked point the first logarithm at the base point is `π i`:
the product of the two points of the base configuration is `-1`. -/
theorem base_fst_originPuncture :
    (LKCover.base originPuncture).1.2.1 = Real.pi * Complex.I := by
  have h : PairConfig.punctureProd originPuncture (PairConfig.base originPuncture) = -1 := by
    show (∏ p ∈ originPuncture, ((baseWest - (p : ℂ)) * (baseEast - (p : ℂ)))) = -1
    rw [originPuncture, Finset.prod_singleton]
    apply Complex.ext <;> norm_num [baseWest, baseEast]
  show Complex.log (PairConfig.punctureProd originPuncture (PairConfig.base originPuncture)) = _
  rw [h, Complex.log_neg_one]

/-- The covering transformations carry the base point to pairwise different points: the covering
group acts freely on the fibre of the base configuration. -/
theorem deck_base_injective (P : Finset (Metric.ball (0 : ℂ) 1)) :
    Function.Injective fun g : Multiplicative (ℤ × ℤ) => LKCover.deck P g (LKCover.base P) := by
  intro g g' h
  have h' : LKCover.deck P (g'⁻¹ * g) (LKCover.base P) = LKCover.base P := by
    have h1 : LKCover.deck P g (LKCover.base P) = LKCover.deck P g' (LKCover.base P) := h
    rw [map_mul, Homeomorph.mul_apply, h1, ← Homeomorph.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, Homeomorph.one_apply]
  have h2 := deck_free P (g'⁻¹ * g) (LKCover.base P) h'
  exact (inv_mul_eq_one.1 h2).symm

end LKCoverSanity

end Braid
