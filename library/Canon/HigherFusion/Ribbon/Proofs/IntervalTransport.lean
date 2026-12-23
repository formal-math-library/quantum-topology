import Canon.Lemmas.HigherFusion.Ribbon.SeparatedIntervals
import Canon.TangleGeneral.Generation.Proofs.BoxmoveFamily

/-!
# Transporting separated intervals by moves of the coordinates

Two families of separated intervals over one simplex, with the same numbers of intervals, differ
by a canonical move of the coordinates: the endpoints are strictly increasing knots, and for knots
`x` and `y` the function `G x y` that adds to the coordinate a smooth step of height
`y (n+1) - y n` between `x n` and `x (n+1)` is a diffeomorphism sending `x n` to `x n + y n`, so
`(G y x)⁻¹ ∘ G x y` sends `x` to `y`.  The move is natural in the parameter and is the identity
when the families agree.

## Main definitions

* `HigherFusion.transportMove`: the move.

## Main results

* `HigherFusion.intervals_transportMove`: it pulls the second family back to the first.
* `HigherFusion.transportMove_spatial`, `HigherFusion.transportMove_self`.
-/

open scoped ContDiff

open HigherBord TangleGeneral.Generation

noncomputable section

namespace HigherFusion

variable {d k l m : ℕ}

/-- The endpoints of a family of intervals in their order, constant from the last on. -/
def knot (I : IntSimplex k l) (n : ℕ) (s : ExtSimplex l) : ℝ :=
  if n % 2 = 0 ∧ n ≤ 2 * k then I.a ⟨min (n / 2) k, by omega⟩ s
  else I.b ⟨min (n / 2) k, by omega⟩ s

/-- The even knots are the left endpoints. -/
theorem knot_even (I : IntSimplex k l) (j : Fin (k + 1)) (s : ExtSimplex l) :
    knot I (2 * j) s = I.a j s := by
  rw [knot, if_pos (by omega)]
  congr 1
  exact Fin.ext (show min (2 * (j : ℕ) / 2) k = j by omega)

/-- The odd knots are the right endpoints. -/
theorem knot_odd (I : IntSimplex k l) (j : Fin (k + 1)) (s : ExtSimplex l) :
    knot I (2 * j + 1) s = I.b j s := by
  rw [knot, if_neg (by omega)]
  congr 1
  exact Fin.ext (show min ((2 * (j : ℕ) + 1) / 2) k = j by omega)

/-- From the last endpoint on the knots are constant. -/
theorem knot_of_le (I : IntSimplex k l) {n : ℕ} (hn : 2 * k + 1 ≤ n) (s : ExtSimplex l) :
    knot I n s = I.b (Fin.last k) s := by
  rw [knot, if_neg (by omega)]
  congr 1
  exact Fin.ext (show min (n / 2) k = k by omega)

/-- The knots are smooth. -/
theorem isSmooth_knot (I : IntSimplex k l) (n : ℕ) : ExtSimplex.IsSmooth (knot I n) := by
  unfold knot
  split
  · exact I.smooth_a _
  · exact I.smooth_b _

/-- The knots of a separated family increase strictly. -/
theorem knot_lt_succ {I : IntSimplex k l} (hI : IsSeparatedFamily I) {n : ℕ}
    (hn : n < 2 * k + 1) (s : ExtSimplex l) : knot I n s < knot I (n + 1) s := by
  rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hq : q ≤ k := by omega
    rw [← two_mul, knot_even I ⟨q, by omega⟩, knot_odd I ⟨q, by omega⟩]
    exact I.lt _ s
  · have hq : q + 1 ≤ k := by omega
    rw [knot_odd I ⟨q, by omega⟩, show 2 * q + 1 + 1 = 2 * (q + 1) by ring,
      knot_even I ⟨q + 1, by omega⟩]
    exact hI _ _ (by simp [Fin.lt_def]) s

/-- The knots of a separated family are in their order. -/
theorem monotone_knot {I : IntSimplex k l} (hI : IsSeparatedFamily I) (s : ExtSimplex l) :
    Monotone fun n => knot I n s := by
  refine monotone_nat_of_le_succ fun n => ?_
  rcases lt_or_ge n (2 * k + 1) with hn | hn
  · exact (knot_lt_succ hI hn s).le
  · exact ((knot_of_le I hn s).trans (knot_of_le I (hn.trans n.le_succ) s).symm).le

/-- The sum of the smooth steps between the knots of `I` by the spacings of the knots of `J`. -/
def stepSum (I J : IntSimplex k l) (s : ExtSimplex l) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (2 * k + 1), (knot J (n + 1) s - knot J n s) *
    Real.smoothTransition ((t - knot I n s) / (knot I (n + 1) s - knot I n s))

/-- The steps are not decreasing. -/
theorem monotone_stepSum {I J : IntSimplex k l} (hI : IsSeparatedFamily I)
    (hJ : IsSeparatedFamily J) (s : ExtSimplex l) : Monotone (stepSum I J s) := by
  intro t t' h
  refine Finset.sum_le_sum fun n hn => ?_
  refine mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone ?_)
    (sub_nonneg.2 (knot_lt_succ hJ (Finset.mem_range.1 hn) s).le)
  exact div_le_div_of_nonneg_right (sub_le_sub_right h _)
    (sub_nonneg.2 (knot_lt_succ hI (Finset.mem_range.1 hn) s).le)

/-- At a knot of `I` the steps so far give the knot of `J`. -/
theorem stepSum_knot {I J : IntSimplex k l} (hI : IsSeparatedFamily I) {n : ℕ}
    (hn : n ≤ 2 * k + 1) (s : ExtSimplex l) :
    stepSum I J s (knot I n s) = knot J n s - knot J 0 s := by
  rw [← Finset.sum_range_sub (fun p => knot J p s) n, stepSum,
    ← Finset.sum_range_add_sum_Ico _ hn]
  have h1 : ∑ p ∈ Finset.Ico n (2 * k + 1), (knot J (p + 1) s - knot J p s) *
      Real.smoothTransition ((knot I n s - knot I p s) /
        (knot I (p + 1) s - knot I p s)) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_Ico] at hp
    rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (monotone_knot hI s hp.1))
      (sub_nonneg.2 (knot_lt_succ hI hp.2 s).le)
  rw [h1, add_zero]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_range] at hp
  rw [Real.smoothTransition.one_of_one_le, mul_one]
  rw [one_le_div (sub_pos.2 (knot_lt_succ hI (by omega) s))]
  exact sub_le_sub_right (monotone_knot hI s hp) _

/-- The steps are smooth in the parameter and the coordinate. -/
theorem exists_contDiff_stepSum {I J : IntSimplex k l} (hI : IsSeparatedFamily I) :
    ∃ G : (Fin (l + 1) → ℝ) × ℝ → ℝ, ContDiff ℝ ∞ G ∧
      ∀ (s : ExtSimplex l) (t : ℝ), G (s.1, t) = t + knot J 0 s + stepSum I J s t := by
  have h : ∀ (K : IntSimplex k l) (n : ℕ),
      ContDiff ℝ ∞ fun p : (Fin (l + 1) → ℝ) × ℝ => knot K n (retractToSimplex p.1) :=
    fun K n => ((isSmooth_knot K n).comp_curve (contDiff_retractToSimplex l)).comp contDiff_fst
  refine ⟨fun p => p.2 + knot J 0 (retractToSimplex p.1) +
    stepSum I J (retractToSimplex p.1) p.2, (contDiff_snd.add (h J 0)).add ?_, fun s t => ?_⟩
  · refine ContDiff.sum fun n hn => ((h J (n + 1)).sub (h J n)).mul
      (Real.smoothTransition.contDiff.comp ?_)
    exact (contDiff_snd.sub (h I n)).div ((h I (n + 1)).sub (h I n))
      fun p => (sub_pos.2 (knot_lt_succ hI (Finset.mem_range.1 hn) _)).ne'
  · simp only [retractToSimplex_val]

variable {k : Fin d → ℕ}

/-- The move that sends every knot `x n` of the first families to `x n + y n`. -/
def stepMove (I J : ∀ i, IntSimplex (k i) l) (hI : ∀ i, IsSeparatedFamily (I i))
    (hJ : ∀ i, IsSeparatedFamily (J i)) : BoxMove d l where
  toFun i s t := t + knot (J i) 0 s + stepSum (I i) (J i) s t
  smooth i := exists_contDiff_stepSum (hI i)
  deriv_pos i s t := by
    obtain ⟨G, hG, hGt⟩ := exists_contDiff_stepSum (J := J i) (hI i)
    have hd : DifferentiableAt ℝ (fun t => t + knot (J i) 0 s + stepSum (I i) (J i) s t) t := by
      simp only [← hGt]
      exact ((hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) t
    have hs : DifferentiableAt ℝ (stepSum (I i) (J i) s) t := by
      have := hd.sub (differentiableAt_id.add (differentiableAt_const (knot (J i) 0 s)))
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
      simp
    rw [deriv_fun_add (by fun_prop) hs, deriv_add_const, deriv_id'']
    exact add_pos_of_pos_of_nonneg one_pos (monotone_stepSum (hI i) (hJ i) s).deriv_nonneg
  surjective i s u := by
    obtain ⟨G, hG, hGt⟩ := exists_contDiff_stepSum (J := J i) (hI i)
    let c := ∑ n ∈ Finset.range (2 * k i + 1), (knot (J i) (n + 1) s - knot (J i) n s)
    have hb : ∀ t, 0 ≤ stepSum (I i) (J i) s t ∧ stepSum (I i) (J i) s t ≤ c := fun t => by
      have hp : ∀ n ∈ Finset.range (2 * k i + 1), 0 ≤ knot (J i) (n + 1) s - knot (J i) n s :=
        fun n hn => sub_nonneg.2 (knot_lt_succ (hJ i) (Finset.mem_range.1 hn) s).le
      refine ⟨Finset.sum_nonneg fun n hn => mul_nonneg (hp n hn)
        (Real.smoothTransition.nonneg _), Finset.sum_le_sum fun n hn => ?_⟩
      exact mul_le_of_le_one_right (hp n hn) (Real.smoothTransition.le_one _)
    have hc : Continuous fun t => t + knot (J i) 0 s + stepSum (I i) (J i) s t := by
      simp only [← hGt]
      exact hG.continuous.comp (continuous_const.prodMk continuous_id)
    have h0 := hb (u - knot (J i) 0 s - c)
    have h1 := hb (u - knot (J i) 0 s)
    refine mem_range_of_exists_le_of_exists_ge hc ⟨u - knot (J i) 0 s - c, ?_⟩
      ⟨u - knot (J i) 0 s, ?_⟩ <;> linarith

/-- The move sends the knots to the sums of the knots. -/
theorem stepMove_knot (I J : ∀ i, IntSimplex (k i) l) (hI : ∀ i, IsSeparatedFamily (I i))
    (hJ : ∀ i, IsSeparatedFamily (J i)) (i : Fin d) (s : ExtSimplex l) {n : ℕ}
    (hn : n ≤ 2 * k i + 1) :
    (stepMove I J hI hJ).toFun i s (knot (I i) n s) = knot (I i) n s + knot (J i) n s := by
  change knot (I i) n s + knot (J i) 0 s + stepSum (I i) (J i) s (knot (I i) n s) = _
  rw [stepSum_knot (hI i) hn]
  ring

/-- The move of the coordinates that carries separated intervals `I` to separated intervals
`J`. -/
def transportMove (I J : ∀ i, IntSimplex (k i) l) (hI : ∀ i, IsSeparatedFamily (I i))
    (hJ : ∀ i, IsSeparatedFamily (J i)) : BoxMove d l where
  toFun i s t := (stepMove J I hJ hI).inv i s ((stepMove I J hI hJ).toFun i s t)
  smooth i := by
    obtain ⟨G, hG, hGt⟩ := (stepMove I J hI hJ).smooth i
    obtain ⟨H, hH, hHt⟩ := (stepMove J I hJ hI).exists_inverse i
    refine ⟨fun p => H (p.1, G p), hH.comp (contDiff_fst.prodMk hG), fun s t => ?_⟩
    change H (s.1, G (s.1, t)) = _
    rw [hGt]
    conv_lhs => rw [← (stepMove J I hJ hI).toFun_inv i s ((stepMove I J hI hJ).toFun i s t)]
    rw [hHt]
  deriv_pos i s t := by
    let φ := stepMove I J hI hJ
    let ψ := stepMove J I hJ hI
    obtain ⟨G, hG, hGt⟩ := φ.smooth i
    obtain ⟨H, hH, hHt⟩ := ψ.exists_inverse i
    have he : (fun t => ψ.inv i s (φ.toFun i s t)) = fun t => H (s.1, G (s.1, t)) := by
      funext u
      rw [hGt]
      conv_rhs => rw [← ψ.toFun_inv i s (φ.toFun i s u)]
      rw [hHt]
    have hd : HasDerivAt (fun t => ψ.inv i s (φ.toFun i s t))
        (deriv (fun t => ψ.inv i s (φ.toFun i s t)) t) t := by
      rw [he]
      exact (((hH.comp (contDiff_const.prodMk (hG.comp (contDiff_const.prodMk
        contDiff_id)))).differentiable (by simp)) t).hasDerivAt
    have hc := (ψ.hasDerivAt i s (ψ.inv i s (φ.toFun i s t))).comp t hd
    have e : (ψ.toFun i s ∘ fun t => ψ.inv i s (φ.toFun i s t)) = φ.toFun i s :=
      funext fun u => ψ.toFun_inv i s _
    rw [e] at hc
    have hpos := hc.unique (φ.hasDerivAt i s t) ▸ φ.deriv_pos i s t
    exact pos_of_mul_pos_right hpos (ψ.deriv_pos i s _).le
  surjective i s := (OrderIso.surjective _).comp ((stepMove I J hI hJ).surjective i s)

/-- The move sends the knots of `I` to those of `J`. -/
theorem transportMove_knot (I J : ∀ i, IntSimplex (k i) l) (hI : ∀ i, IsSeparatedFamily (I i))
    (hJ : ∀ i, IsSeparatedFamily (J i)) (i : Fin d) (s : ExtSimplex l) {n : ℕ}
    (hn : n ≤ 2 * k i + 1) :
    (transportMove I J hI hJ).toFun i s (knot (I i) n s) = knot (J i) n s := by
  refine ((stepMove J I hJ hI).strictMono i s).injective ?_
  change (stepMove J I hJ hI).toFun i s ((stepMove J I hJ hI).inv i s _) = _
  rw [BoxMove.toFun_inv, stepMove_knot I J hI hJ i s hn, stepMove_knot J I hJ hI i s hn, add_comm]

/-- The second families pulled back along the move are the first. -/
theorem intervals_transportMove (I J : ∀ i, IntSimplex (k i) l)
    (hI : ∀ i, IsSeparatedFamily (I i)) (hJ : ∀ i, IsSeparatedFamily (J i)) :
    (transportMove I J hI hJ).intervals J = I := by
  funext i
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  · refine ((transportMove I J hI hJ).strictMono i s).injective ?_
    change (transportMove I J hI hJ).toFun i s ((transportMove I J hI hJ).inv i s _) = _
    rw [BoxMove.toFun_inv, ← knot_even (I i), transportMove_knot I J hI hJ i s (by omega),
      knot_even]
  · refine ((transportMove I J hI hJ).strictMono i s).injective ?_
    change (transportMove I J hI hJ).toFun i s ((transportMove I J hI hJ).inv i s _) = _
    rw [BoxMove.toFun_inv, ← knot_odd (I i), transportMove_knot I J hI hJ i s (by omega),
      knot_odd]

/-- The move between equal families changes no coordinate. -/
theorem transportMove_self (I J : ∀ i, IntSimplex (k i) l) (h : I = J)
    (hI : ∀ i, IsSeparatedFamily (I i)) (hJ : ∀ i, IsSeparatedFamily (J i)) (i : Fin d)
    (s : ExtSimplex l) (t : ℝ) : (transportMove I J hI hJ).toFun i s t = t := by
  subst h
  exact ((stepMove I I hI hI).strictMono i s).injective ((stepMove I I hI hI).toFun_inv i s _)

/-- Transport commutes with restriction of the parameter. -/
theorem transportMove_spatial (f : Fin (m + 1) → Fin (l + 1)) (I J : ∀ i, IntSimplex (k i) l)
    (hI : ∀ i, IsSeparatedFamily (I i)) (hJ : ∀ i, IsSeparatedFamily (J i)) :
    (transportMove I J hI hJ).spatial f =
      transportMove (fun i => (I i).spatial f) (fun i => (J i).spatial f)
        (fun i => (hI i).spatial f) fun i => (hJ i).spatial f := by
  refine BoxMove.ext (funext fun i => funext fun s => funext fun t => ?_)
  refine ((stepMove J I hJ hI).strictMono i (ExtSimplex.map f s)).injective ?_
  refine ((stepMove J I hJ hI).toFun_inv i _ _).trans ?_
  exact ((stepMove (fun i => (J i).spatial f) (fun i => (I i).spatial f)
    (fun i => (hJ i).spatial f) fun i => (hI i).spatial f).toFun_inv i s _).symm

end HigherFusion

end
