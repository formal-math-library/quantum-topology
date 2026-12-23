import Canon.ConformalNet.Axioms
import Canon.ConformalNet.Trivial
import Canon.Lemmas.Checks.ConstantConformalNet
import Canon.Lemmas.ConformalNet.MovingBump
import Canon.Lemmas.ConformalNet.PairNetAxioms
import Canon.Lemmas.ConformalNet.Reverse
import Canon.Lemmas.ConformalNet.SlowWiggle
import Canon.Lemmas.ConformalNet.SmallNets
import Canon.Lemmas.ConformalNet.SquareNet
import Canon.Lemmas.ConformalNet.TensorConformal
import Canon.Lemmas.FurtherNotions.ConformalNets.DirectSumNet
import Canon.Lemmas.FurtherNotions.FockNet.EvenNet
import Canon.Lemmas.FurtherNotions.FockNet.Net
import Canon.Lemmas.VonNeumann.ScalarBimodule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for the axioms of conformal nets

* All operators on the Fock spaces of the square-integrable functions on intervals form a conformal
  net, in which a smaller interval has a smaller algebra.
* The trivial net is conformal. So is the constant net `ℂ²` with identity maps, which is not
  irreducible.
* Tensor products and finite direct sums of conformal nets are conformal.
* A net is isomorphic to a conformal one exactly when it satisfies the axioms and its algebras have
  separable preduals, so the spaces on which they act do not matter.
* The constant net of the bounded functions on the circle lacks the split property.
* All operators on the Fock spaces of the symmetric squares of the functions on intervals are not
  strongly additive. Nor is the even part of the Fock net, in which two overlapping intervals do
  generate their union but the two halves of an interval do not generate it.
* With the entries exchanged by reversing embeddings the constant net `ℂ²` is not conformal: its
  two actions on the standard form do not extend to a doubled interval.
* All operators on `ℂ²` with transposition do not form a conformal net: locality fails.
* All operators on the finite sets of one-sided points of an interval are not continuous in the
  embedding, though they have the vacuum sector property; their spaces are not separable.
* By inner covariance diffeomorphisms that are the identity near the ends fix the centre. The vacuum
  sector property at left ends implies that at right ends.
* Translations by `1 / (n + 1)` converge smoothly to the identity, wiggles whose slopes stay away
  from `1` do not, nor do bumps that move to an end of the interval, although all derivatives
  converge at every point.  A smooth limit keeps the orientation.
-/

noncomputable section

namespace ConformalNet.AxiomsTests

open Filter Topology VonNeumannAlgebra VonNeumannAlgebra.Plane SmallNets
open scoped InnerProductSpace ContDiff

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- A smooth limit has the orientation of almost all terms. -/
theorem eventually_isPreserving_iff {I J : Interval} {f : ℕ → Interval.Emb I J}
    {g : Interval.Emb I J} (h : Interval.Emb.TendstoSmooth f g) :
    ∀ᶠ n in atTop, ((f n).IsPreserving ↔ g.IsPreserving) := by
  obtain ⟨F, G, -, -, hf, hg, hu⟩ := h
  have ht : ∀ t ∈ I.carrier, Tendsto (fun n => F n t) atTop (𝓝 (G t)) := fun t ht => by
    simpa using (hu 0).tendsto_at ht
  have hd : Tendsto (fun n => F n I.hi - F n I.lo) atTop (𝓝 (G I.hi - G I.lo)) :=
    (ht _ I.hi_mem).sub (ht _ I.lo_mem)
  by_cases hp : g.IsPreserving
  · have h0 : 0 < G I.hi - G I.lo := sub_pos.2 ((isPreserving_iff_lt g hg).1 hp)
    filter_upwards [hd.eventually (eventually_gt_nhds h0)] with n hn
    exact iff_of_true ((isPreserving_iff_lt (f n) (hf n)).2 (sub_pos.1 hn)) hp
  · have h0 : G I.hi - G I.lo < 0 := by
      have ha := (Interval.Emb.not_isPreserving_iff g).1 hp (Interval.Emb.lo_lt_hi I)
      have hlo : G I.lo = g ⟨I.lo, I.lo_mem⟩ := hg ⟨I.lo, I.lo_mem⟩
      have hhi : G I.hi = g ⟨I.hi, I.hi_mem⟩ := hg ⟨I.hi, I.hi_mem⟩
      rw [hlo, hhi]
      exact sub_neg.2 (Subtype.coe_lt_coe.2 ha)
    filter_upwards [hd.eventually (eventually_lt_nhds h0)] with n hn
    refine iff_of_false (fun hq => ?_) hp
    have := (isPreserving_iff_lt (f n) (hf n)).1 hq
    linarith

/-- A constant sequence converges to its term. -/
theorem tendstoSmooth_const {I J : Interval} (g : Interval.Emb I J) :
    Interval.Emb.TendstoSmooth (fun _ => g) g := by
  obtain ⟨G, hG, hg⟩ := g.exists_extension
  refine ⟨fun _ => G, G, fun _ => hG, hG, fun _ x => (hg x).1, fun x => (hg x).1, fun k => ?_⟩
  exact Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun _ _ _ => by
    simpa using hε

/-- A sequence of reflections does not converge to a translation. -/
theorem not_tendstoSmooth_reflect :
    ¬ Interval.Emb.TendstoSmooth
      (fun _ => Interval.Emb.reflect (I := ⟨0, 1, one_pos⟩) (J := ⟨0, 1, one_pos⟩) 1
        (by norm_num) (by norm_num))
      (Interval.Emb.id ⟨0, 1, one_pos⟩) := fun h => by
  obtain ⟨n, hn⟩ := (eventually_isPreserving_iff h).exists
  exact Interval.Emb.not_isPreserving_reflect _ _ _ (hn.2 Interval.Emb.isPreserving_id)

/-- Translations by `1 / (n + 1)` converge to the inclusion. -/
theorem tendstoSmooth_shift :
    Interval.Emb.TendstoSmooth
      (fun n : ℕ => Interval.Emb.shift (I := ⟨0, 1, one_pos⟩) (J := ⟨0, 2, two_pos⟩)
        (1 / ((n : ℝ) + 1)) (by positivity)
        (by
          have : 1 / ((n : ℝ) + 1) ≤ 1 :=
            div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
          show (1 : ℝ) + 1 / ((n : ℝ) + 1) ≤ 2
          linarith))
      (Interval.Emb.incl (J := ⟨0, 2, two_pos⟩) (le_refl (0 : ℝ)) one_le_two) := by
  refine ⟨fun n t => t + 1 / ((n : ℝ) + 1), fun t => t, fun n => contDiff_id.add contDiff_const,
    contDiff_id, fun n x => rfl, fun x => rfl, fun k => ?_⟩
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  cases k with
  | zero =>
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_lt_nhds hε)]
      with n hn x _
    simp only [iteratedDeriv_zero, Real.dist_eq]
    rw [abs_sub_comm, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    exact hn
  | succ k =>
    refine Eventually.of_forall fun n x _ => ?_
    rw [iteratedDeriv_succ', iteratedDeriv_succ',
      show deriv (fun t : ℝ => t + 1 / ((n : ℝ) + 1)) = deriv fun t : ℝ => t from
        funext fun t => deriv_add_const (1 / ((n : ℝ) + 1))]
    simpa using hε

/-- The embedding `t ↦ t + sin ((n + 1) t) / (2 (n + 1))` of `[0, 1]` into `[-1, 2]`. -/
def wiggle (n : ℕ) : Interval.Emb ⟨0, 1, one_pos⟩ ⟨-1, 2, by norm_num⟩ :=
  Interval.Emb.ofFun (fun t : ℝ => t + Real.sin (((n : ℝ) + 1) * t) / (2 * ((n : ℝ) + 1)))
    (contDiff_id.add ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _))
    (fun x _ => by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : HasDerivAt (fun t : ℝ => t + Real.sin (((n : ℝ) + 1) * t) / (2 * ((n : ℝ) + 1)))
          (1 + Real.cos (((n : ℝ) + 1) * x) / 2) x := by
        refine ((hasDerivAt_id x).add
          (((hasDerivAt_id x).const_mul ((n : ℝ) + 1)).sin.div_const _)).congr_deriv ?_
        simp only [id_eq, mul_one]
        field_simp
      rw [h1.deriv]
      linarith [Real.neg_one_le_cos (((n : ℝ) + 1) * x)])
    fun x hx => by
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hs : |Real.sin (((n : ℝ) + 1) * x) / (2 * ((n : ℝ) + 1))| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 * ((n : ℝ) + 1) by linarith),
          div_le_iff₀ (by linarith)]
        linarith [Real.abs_sin_le_one (((n : ℝ) + 1) * x)]
      obtain ⟨ha, hb⟩ := abs_le.1 hs
      obtain ⟨hc, hd⟩ := hx
      exact ⟨by linarith, by linarith⟩

/-- Embeddings with wiggles of height `1 / n` and slope near `1 / 2` do not converge smoothly. -/
theorem not_tendstoSmooth_wiggle :
    ¬ Interval.Emb.TendstoSmooth wiggle (Interval.Emb.incl (by norm_num) (by norm_num)) := by
  rintro ⟨F, G, hF, hG, hFx, hGx, hu⟩
  have hmem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have hud := uniqueDiffOn_Icc (one_pos (α := ℝ)) 0 hmem
  have hd : ∀ n, deriv (F n) 0 = 3 / 2 := fun n => by
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => t + Real.sin (((n : ℝ) + 1) * t) / (2 * ((n : ℝ) + 1)))
        (3 / 2) 0 := by
      have hs := ((hasDerivAt_id (0 : ℝ)).const_mul ((n : ℝ) + 1)).sin.div_const
        (2 * ((n : ℝ) + 1))
      refine ((hasDerivAt_id (0 : ℝ)).add hs).congr_deriv ?_
      simp only [id_eq, mul_zero, Real.cos_zero, mul_one, one_mul]
      field_simp
      ring
    have heq : Set.EqOn (F n)
        (fun t : ℝ => t + Real.sin (((n : ℝ) + 1) * t) / (2 * ((n : ℝ) + 1))) (Set.Icc 0 1) :=
      fun t ht => hFx n ⟨t, ht⟩
    rw [← ((hF n).differentiable (by simp) 0).derivWithin hud, derivWithin_congr heq (heq hmem),
      h1.differentiableAt.derivWithin hud, h1.deriv]
  have hG0 : deriv G 0 = 1 := by
    have heq : Set.EqOn G (fun t : ℝ => t) (Set.Icc 0 1) := fun t ht => hGx ⟨t, ht⟩
    rw [← (hG.differentiable (by simp) 0).derivWithin hud, derivWithin_congr heq (heq hmem)]
    exact (hasDerivWithinAt_id (0 : ℝ) _).derivWithin hud
  have ht := (hu 1).tendsto_at hmem
  simp only [iteratedDeriv_one, hd, hG0] at ht
  have := tendsto_nhds_unique tendsto_const_nhds ht
  norm_num at this

/-- Embeddings with flatter wiggles, whose derivatives of order at most `m` converge uniformly, do
not converge smoothly. -/
theorem not_tendstoSmooth_slowWiggle (m : ℕ) :
    ¬ Interval.Emb.TendstoSmooth (Interval.Emb.slowWiggle m)
      (Interval.Emb.incl (by norm_num) (by norm_num)) :=
  fun ⟨_, _, hF, hG, hFx, hGx, hu⟩ =>
    Interval.Emb.not_tendstoUniformlyOn_iteratedDeriv_slowWiggle m hF hG hFx hGx (hu (m + 1))

/-- Embeddings with a bump that moves to an end, whose derivatives all converge at every point but
not uniformly, do not converge smoothly. -/
theorem not_tendstoSmooth_movingBump :
    ¬ Interval.Emb.TendstoSmooth Interval.Emb.movingBump
      (Interval.Emb.incl (by norm_num) (by norm_num)) :=
  fun ⟨_, _, hF, hG, hFx, hGx, hu⟩ => by
    have h := hu 1
    simp only [iteratedDeriv_one] at h
    exact Interval.Emb.not_tendstoUniformlyOn_deriv_movingBump hF hG hFx hGx h

/-- The trivial net is a conformal net. -/
theorem isConformal_trivial : Net.trivial.IsConformal where
  separable _ := inferInstanceAs (TopologicalSpace.SeparableSpace ℂ)
  continuous _ _ _ _ _ _ hε := Eventually.of_forall fun _ _ _ =>
    (norm_eq_zero.2 (sub_eq_zero.2 rfl)).le.trans hε.le
  locality _ _ _ x y := scalarAlgebra_mul_comm x y
  strongAdditivity f g _ := isGeneratedBy_of_surjective (fun x => x) (fun y => ⟨y, rfl⟩)
    (Set.union_subset (Set.range_subset_iff.2 fun x => x.2) (Set.range_subset_iff.2 fun x => x.2))
    Set.subset_union_left
  split _ _ _ _ _ := exists_productHom_scalar scalarAlgebra.alg
  innerCovariance _ _ _ := ⟨1, one_mem _, fun x => by
    show x = 1 * x * star 1
    rw [star_one, one_mul, mul_one]⟩
  vacuumSectorLo _ _ _ _ := ⟨ScalarBimodule.standard, ScalarBimodule.act ℂ,
    ScalarBimodule.isNormalMap_act ℂ, fun _ => rfl, fun _ => rfl⟩
  vacuumSectorHi _ _ _ _ := ⟨ScalarBimodule.standard, ScalarBimodule.act ℂ,
    ScalarBimodule.isNormalMap_act ℂ, fun _ => rfl, fun _ => rfl⟩

/-- The constant net `ℂ²` with identity maps is a conformal net. -/
theorem isConformal_twoPointNet : twoPointNet.IsConformal where
  separable _ := inferInstanceAs (TopologicalSpace.SeparableSpace Space)
  continuous _ _ _ _ _ _ hε := Eventually.of_forall fun _ _ _ =>
    (norm_eq_zero.2 (sub_eq_zero.2 rfl)).le.trans hε.le
  locality _ _ _ x y := diag_mul_comm _ _
  strongAdditivity f g _ := isGeneratedBy_of_surjective (fun x => twoPointNet.map f x)
    (diagPower_surjective false)
    (Set.union_subset (Set.range_subset_iff.2 fun x => (twoPointNet.map f x).2)
      (Set.range_subset_iff.2 fun x => (twoPointNet.map g x).2))
    Set.subset_union_left
  split _ _ _ _ _ := exists_productHom_diag
  innerCovariance _ _ _ := ⟨1, one_mem _, fun x => by
    show x = 1 * x * star 1
    rw [star_one, one_mul, mul_one]⟩
  vacuumSectorLo _ _ _ _ := ⟨diagStandard, diag.toStarSubalgebra.subtype,
    isNormalMap_subtype, fun _ => rfl, fun _ => rfl⟩
  vacuumSectorHi _ _ _ _ := ⟨diagStandard, diag.toStarSubalgebra.subtype,
    isNormalMap_subtype, fun _ => rfl, fun _ => rfl⟩

/-- Exchanging the entries under reflections destroys the vacuum sector. -/
theorem not_isConformal_exchangeNet : ¬ exchangeNet.IsConformal := fun h => by
  let I : Interval := ⟨0, 2, two_pos⟩
  obtain ⟨S, Φ, -, hl, hr⟩ := h.vacuumSectorLo I (m := 1) (show (0 : ℝ) < 1 from one_pos)
    (show (1 : ℝ) < 2 from one_lt_two)
  set z : diag.toStarSubalgebra := ⟨first, first_mem_diag⟩
  have hσ : reverses (Interval.Emb.incl (I := I.initial (show (0 : ℝ) < 1 from one_pos))
      (J := I) le_rfl (show (1 : ℝ) ≤ 2 from one_le_two)) = false :=
    reverses_eq_false fun _ _ e => e
  have h1 := hl z
  have h2 := hr z
  have hright : ∀ w : (exchangeNet.alg I).Elements, (S.right w).unop = S.rep w := fun w =>
    S.right_of_mem_center w (mem_commutant_iff.2 fun g hg =>
      congrArg Subtype.val (diag_mul_comm ⟨g, hg⟩ w))
  replace h2 := h2.trans (hright _)
  have hswap : exchangeNet.map (I.initial (show (0 : ℝ) < 1 from one_pos)).reflectLo z =
      ⟨swap first, swap_mem_diag first_mem_diag⟩ := by
    show diagPower (reverses (I.initial (show (0 : ℝ) < 1 from one_pos)).reflectLo) z = _
    rw [reverses_eq_true fun hp => ?_]
    · rfl
    · have hlt : (2 : ℝ) * 0 - 0 < 2 * 0 - 1 := hp (Interval.Emb.lo_lt_hi _)
      norm_num at hlt
  have key : ∀ w : diag.toStarSubalgebra, Φ w = S.rep w := fun w => by
    refine Eq.trans ?_ ((hl w).trans (congrArg S.rep ?_))
    · refine congrArg Φ (Eq.symm ?_)
      show diagPower (reverses _) w = w
      rw [reverses_eq_false fun _ _ e => e]
      rfl
    · show diagPower (reverses _) w = w
      rw [hσ]
      rfl
  replace h2 := ((key _).symm.trans ((congrArg Φ hswap).symm.trans h2))
  have hz : exchangeNet.map (Interval.Emb.incl (I := I.initial (show (0 : ℝ) < 1 from one_pos))
      (J := I) le_rfl (show (1 : ℝ) ≤ 2 from one_le_two)) z = z := by
    show diagPower (reverses _) z = z
    rw [hσ]
    rfl
  exact swap_first_ne (congrArg Subtype.val (S.rep_injective (h2.trans (congrArg S.rep hz))))

/-- All operators on `ℂ²` with transposition do not form a conformal net. -/
theorem not_isConformal_transposeNet : ¬ transposeNet.IsConformal := fun h => by
  let I : Interval := ⟨0, 1, one_pos⟩
  let J : Interval := ⟨1, 2, one_lt_two⟩
  let K : Interval := ⟨0, 2, two_pos⟩
  let f : Interval.Emb I K := Interval.Emb.incl le_rfl one_le_two
  let g : Interval.Emb J K := Interval.Emb.incl zero_le_one le_rfl
  have hd : Disjoint (interior f.range) (interior g.range) := by
    rw [show f.range = Set.Icc (0 : ℝ) 1 from Subtype.range_coe,
      show g.range = Set.Icc (1 : ℝ) 2 from Subtype.range_coe, interior_Icc, interior_Icc]
    exact Set.Ioo_disjoint_Ioo.2 (by norm_num)
  have h' : transposePower (reverses f) first * transposePower (reverses g) lift =
      transposePower (reverses g) lift * transposePower (reverses f) first :=
    congrArg Subtype.val
      (h.locality f g hd ⟨first, mem_allOperators _⟩ ⟨lift, mem_allOperators _⟩)
  rw [reverses_eq_false fun _ _ e => e, reverses_eq_false fun _ _ e => e] at h'
  exact first_mul_lift_ne h'

/-- The scalars on a space that is not separable are not a conformal net. -/
theorem not_isConformal_wideNet : ¬ wideNet.IsConformal := fun h =>
  OperatorSeparability.not_separableSpace_lp ℝ (h.separable ⟨0, 1, one_pos⟩)

/-- In a conformal net the algebras of two adjacent intervals commute. -/
theorem commute_halves (A : Net) (hA : A.IsConformal)
    (x : (A.alg ⟨0, 1, one_pos⟩).Elements) (y : (A.alg ⟨1, 2, one_lt_two⟩).Elements) :
    A.map (Interval.Emb.incl (J := ⟨0, 2, two_pos⟩) (le_refl (0 : ℝ)) one_le_two) x *
        A.map (Interval.Emb.incl (J := ⟨0, 2, two_pos⟩) zero_le_one (le_refl (2 : ℝ))) y =
      A.map (Interval.Emb.incl (J := ⟨0, 2, two_pos⟩) zero_le_one (le_refl (2 : ℝ))) y *
        A.map (Interval.Emb.incl (J := ⟨0, 2, two_pos⟩) (le_refl (0 : ℝ)) one_le_two) x := by
  refine hA.locality _ _ ?_ x y
  rw [show (Interval.Emb.incl (I := ⟨0, 1, one_pos⟩) (J := ⟨0, 2, two_pos⟩) (le_refl (0 : ℝ))
      one_le_two).range = Set.Icc (0 : ℝ) 1 from Subtype.range_coe,
    show (Interval.Emb.incl (I := ⟨1, 2, one_lt_two⟩) (J := ⟨0, 2, two_pos⟩) zero_le_one
      (le_refl (2 : ℝ))).range = Set.Icc (1 : ℝ) 2 from Subtype.range_coe, interior_Icc,
    interior_Icc]
  exact Set.Ioo_disjoint_Ioo.2 (by norm_num)

/-- In a conformal net the operators of converging embeddings converge weakly, also off the unit
ball. -/
theorem tendsto_inner_map (A : Net) (hA : A.IsConformal) {I J : Interval}
    (f : ℕ → Interval.Emb I J) (g : Interval.Emb I J) (hfg : Interval.Emb.TendstoSmooth f g)
    (x : (A.alg I).Elements) (ξ η : (A.alg J).space) :
    Tendsto (fun n => ⟪ξ, (A.map (f n) x).1 η⟫_ℂ) atTop (𝓝 ⟪ξ, (A.map g x).1 η⟫_ℂ) := by
  set r : ℝ := ‖x.1‖ + 1
  have hr : 0 < r := by positivity
  have hx : ‖(((r : ℂ)⁻¹ • x : (A.alg I).Elements)).1‖ ≤ 1 := by
    show ‖(r : ℂ)⁻¹ • x.1‖ ≤ 1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      inv_mul_le_one₀ hr]
    linarith
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hA.continuous f g hfg ξ η (ε / (2 * r)) (by positivity)] with n hn
  have h1 := hn _ hx
  have hs : ∀ e : Interval.Emb I J, ⟪ξ, (A.map e ((r : ℂ)⁻¹ • x)).1 η⟫_ℂ =
      (r : ℂ)⁻¹ * ⟪ξ, (A.map e x).1 η⟫_ℂ := fun e => by
    rw [map_smul]
    show ⟪ξ, ((r : ℂ)⁻¹ • (A.map e x).1) η⟫_ℂ = _
    rw [smul_apply, inner_smul_right]
  rw [hs, hs, ← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    inv_mul_le_iff₀ hr] at h1
  rw [dist_eq_norm]
  refine h1.trans_lt ?_
  have : r * (ε / (2 * r)) = ε / 2 := by field_simp
  linarith

/-- By inner covariance a diffeomorphism that is the identity near the ends fixes the centre. -/
theorem map_eq_self_of_mem_center {A : Net} (hA : A.SatisfiesAxioms) {I : Interval}
    (f : Interval.Emb I I) (hf : f.range = I.carrier)
    (h : ∃ ε > (0 : ℝ), ∀ x : I.carrier, (x : ℝ) < I.lo + ε ∨ I.hi - ε < (x : ℝ) → f x = x)
    {z : (A.alg I).Elements} (hz : ∀ x, z * x = x * z) : A.map f z = z := by
  obtain ⟨u, hu, hfu⟩ := hA.innerCovariance f hf h
  rw [hfu, ← hz, mul_assoc, Unitary.mul_star_self_of_mem hu, mul_one]

/-- The right action on a standard form is faithful. -/
private theorem right_injective {N : VonNeumannAlgCat.{0}} (S : N.alg.StandardForm) :
    Function.Injective fun x : N.alg.toStarSubalgebra => (S.right x).unop := fun x y h => by
  refine star_injective (S.rep_injective (ContinuousLinearMap.ext fun ξ => ?_))
  have e := (S.right_apply x (S.J ξ)).symm.trans
    ((congrArg (fun T : S.space →L[ℂ] S.space => T (S.J ξ)) h).trans (S.right_apply y (S.J ξ)))
  rw [S.J_J] at e
  exact S.J.injective e

/-- The right action, composed with a map that reverses products, is a left action. -/
private def oppositeRep {M N : VonNeumannAlgCat.{0}} (S : N.alg.StandardForm)
    (φ : M.Elements →ₗ[ℂ] N.Elements) (h1 : φ 1 = 1) (hs : ∀ x, φ (star x) = star (φ x))
    (hm : ∀ x y, φ (x * y) = φ y * φ x) :
    M.alg.toStarSubalgebra →⋆ₐ[ℂ] (S.space →L[ℂ] S.space) where
  toFun x := (S.right (φ x)).unop
  map_one' := (congrArg (fun y => (S.right y).unop) h1).trans
    (congrArg MulOpposite.unop S.right.map_one')
  map_mul' x y := (congrArg (fun y => (S.right y).unop) (hm x y)).trans
    (congrArg MulOpposite.unop (S.right.map_mul' _ _))
  map_zero' := (congrArg (fun y => (S.right y).unop) φ.map_zero).trans
    (congrArg MulOpposite.unop S.right.map_zero')
  map_add' x y := (congrArg (fun y => (S.right y).unop) (φ.map_add' x y)).trans
    (congrArg MulOpposite.unop (S.right.map_add' _ _))
  commutes' c := by
    have h : φ (algebraMap ℂ M.alg.toStarSubalgebra c) =
        algebraMap ℂ N.alg.toStarSubalgebra c := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact (φ.map_smul' c 1).trans (congrArg (fun y : N.Elements => c • y) h1)
    exact (congrArg (fun y => (S.right y).unop) h).trans
      (congrArg MulOpposite.unop (S.right.commutes' c))
  map_star' x := (congrArg (fun y => (S.right y).unop) (hs x)).trans
    (congrArg MulOpposite.unop (S.right.map_star' _))

/-- The left action, composed with a map that reverses products, is a right action. -/
private def oppositeRight {M N : VonNeumannAlgCat.{0}} (S : N.alg.StandardForm)
    (φ : M.Elements →ₗ[ℂ] N.Elements) (h1 : φ 1 = 1) (hs : ∀ x, φ (star x) = star (φ x))
    (hm : ∀ x y, φ (x * y) = φ y * φ x) :
    M.alg.toStarSubalgebra →⋆ₐ[ℂ] (S.space →L[ℂ] S.space)ᵐᵒᵖ where
  toFun x := MulOpposite.op (S.rep (φ x))
  map_one' := MulOpposite.unop_injective
    ((congrArg (fun y => S.rep y) h1).trans S.rep.map_one')
  map_mul' x y := MulOpposite.unop_injective
    ((congrArg (fun y => S.rep y) (hm x y)).trans (S.rep.map_mul' _ _))
  map_zero' := MulOpposite.unop_injective
    ((congrArg (fun y => S.rep y) φ.map_zero).trans S.rep.map_zero')
  map_add' x y := MulOpposite.unop_injective
    ((congrArg (fun y => S.rep y) (φ.map_add' x y)).trans (S.rep.map_add' _ _))
  commutes' c := by
    have h : φ (algebraMap ℂ M.alg.toStarSubalgebra c) =
        algebraMap ℂ N.alg.toStarSubalgebra c := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact (φ.map_smul' c 1).trans (congrArg (fun y : N.Elements => c • y) h1)
    exact MulOpposite.unop_injective
      ((congrArg (fun y => S.rep y) h).trans (S.rep.commutes' c))
  map_star' x := MulOpposite.unop_injective
    ((congrArg (fun y => S.rep y) (hs x)).trans (S.rep.map_star' _))

/-- The operators of the right action are those that commute with the left action. -/
private theorem range_oppositeRep {M N : VonNeumannAlgCat.{0}} (S : N.alg.StandardForm)
    (φ : M.Elements →ₗ[ℂ] N.Elements) (h1 : φ 1 = 1) (hs : ∀ x, φ (star x) = star (φ x))
    (hm : ∀ x y, φ (x * y) = φ y * φ x) (hb : Function.Surjective φ) :
    Set.range (oppositeRep S φ h1 hs hm) = (Set.range S.rep).centralizer := by
  ext z
  refine Iff.trans ⟨?_, ?_⟩ (S.mem_commutant z).symm
  · rintro ⟨x, hx⟩
    exact ⟨φ x, hx⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := hb y
    exact ⟨x, (congrArg (fun y => (S.right y).unop) hx).trans hy⟩

/-- Normal maps compose. -/
private theorem isNormalMap_comp {M N : VonNeumannAlgCat.{0}} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : N.alg.toStarSubalgebra → H →L[ℂ] H}
    (hf : IsNormalMap f) {φ : M.alg.toStarSubalgebra → N.alg.toStarSubalgebra}
    (hφ : IsNormalMap fun x => (φ x).1) : IsNormalMap fun x => f (φ x) :=
  ⟨fun x => (hf.1 (φ x)).trans (hφ.1 x), fun a b => (hf.2 (φ a) ((hφ.1 a).trans b)).comp
    (tendsto_inf.2 ⟨tendsto_comap_iff.2 (hφ.2 a b), (tendsto_principal_principal.2
      fun y hy => (hφ.1 y).trans hy).mono_left inf_le_right⟩)⟩

/-- The standard form with the two actions exchanged, along a bijection that reverses products. -/
private def opposite {M N : VonNeumannAlgCat.{0}} (S : N.alg.StandardForm)
    (φ : M.Elements →ₗ[ℂ] N.Elements) (h1 : φ 1 = 1) (hs : ∀ x, φ (star x) = star (φ x))
    (hm : ∀ x y, φ (x * y) = φ y * φ x)
    (hn : IsNormalMap fun x : M.alg.toStarSubalgebra => (φ x).1) (hb : Function.Bijective φ) :
    M.alg.StandardForm where
  space := S.space
  normedAddCommGroup := S.normedAddCommGroup
  innerProductSpace := S.innerProductSpace
  completeSpace := S.completeSpace
  rep := oppositeRep S φ h1 hs hm
  rep_injective := (right_injective S).comp hb.1
  rep_normal := isNormalMap_comp S.right_normal hn
  mem_range_rep z hz := by
    have e := range_oppositeRep S φ h1 hs hm hb.2
    exact (Set.ext_iff.1 e z).2 ((Set.ext_iff.1 ((congrArg
      (fun s : Set (S.space →L[ℂ] S.space) => s.centralizer.centralizer) e).trans
        (Set.centralizer_centralizer_centralizer _)) z).1 hz)
  J := S.J
  J_J := S.J_J
  cone := S.cone
  cone_eq := S.cone_eq
  right := oppositeRight S φ h1 hs hm
  right_apply y ξ := by
    have e : star (φ (star y)) = φ y :=
      (hs (star y)).symm.trans (congrArg φ (star_star (R := M.alg.toStarSubalgebra) y))
    have h := S.right_apply (φ (star y)) (S.J ξ)
    rw [S.J_J] at h
    exact ((congrArg S.J h).trans
      ((S.J_J _).trans (congrArg (fun a => S.rep a ξ) e))).symm
  right_normal := isNormalMap_comp S.rep_normal hn
  mem_commutant z := by
    have e := Set.ext_iff.1 (congrArg (fun s : Set (S.space →L[ℂ] S.space) => s.centralizer)
      (range_oppositeRep S φ h1 hs hm hb.2)) z
    constructor
    · intro hz
      obtain ⟨y, hy⟩ := S.mem_range_rep z (e.1 hz)
      obtain ⟨x, hx⟩ := hb.2 y
      exact ⟨x, (congrArg (fun y => S.rep y) hx).trans hy⟩
    · rintro ⟨y, hy⟩
      have hz : z ∈ Set.range S.rep := ⟨φ y, hy⟩
      exact e.2 (Set.subset_centralizer_centralizer hz)
  right_of_mem_center c hc := by
    have hcomm : ∀ a b : M.Elements, a.1 * b.1 = b.1 * a.1 → φ a * φ b = φ b * φ a :=
      fun a b h => (hm b a).symm.trans
        ((congrArg φ (show b * a = a * b from Subtype.ext h.symm)).trans (hm a b))
    refine (S.right_of_mem_center (φ c) (mem_commutant_iff.2 fun g hg => ?_)).symm
    obtain ⟨x, hx⟩ := hb.2 ⟨g, hg⟩
    have h := congrArg Subtype.val (hcomm x c (mem_commutant_iff.1 hc x.1 x.2))
    rw [hx] at h
    exact h
  J_of_mem_cone := S.J_of_mem_cone
  mul_right_mem_cone a ξ hξ := by
    have e : star (φ (star a)) = φ a :=
      (hs (star a)).symm.trans (congrArg φ (star_star (R := M.alg.toStarSubalgebra) a))
    have hc := Set.mem_centralizer_iff.1
      ((S.mem_commutant (S.right (φ a)).unop).2 ⟨φ a, rfl⟩) (S.rep (φ (star a)))
      ⟨φ (star a), rfl⟩
    have h := S.mul_right_mem_cone (φ (star a)) ξ hξ
    have e1 := (congrArg (fun b => S.rep (φ (star a)) ((S.right b).unop ξ)) e).trans
      (congrArg (fun T : S.space →L[ℂ] S.space => T ξ) hc)
    exact (congrArg (fun v => v ∈ S.cone) e1).mp h

/-- A reflection exchanges an interval and its mirror image in an extension to the double. -/
theorem extendsToDouble_flip {A : Net} {I J D : Interval} {f : Interval.Emb J I}
    {σ τ : Interval.Emb J.reverse D}
    (h : A.ExtendsToDouble (A.alg I.reverse) (A.map f.reverse) σ τ) :
    A.ExtendsToDouble (A.alg I) (A.map f) (τ.comp J.flip) (σ.comp J.flip) := by
  obtain ⟨S, Φ, hΦ, hl, hr⟩ := h
  let g : Interval.Emb I.reverse I := Interval.Emb.reflect 0 (by simp [Interval.reverse])
    (by simp [Interval.reverse])
  have hg : I.flip.comp g = Interval.Emb.id I.reverse := Interval.Emb.ext (funext fun p =>
    Subtype.ext (show -(0 - (p : ℝ)) = p by ring))
  have hb : Function.Bijective (A.map I.flip) :=
    ⟨A.map_injective _, fun y => ⟨A.map g y, by rw [← A.map_comp, hg, A.map_id]⟩⟩
  have hn : ¬ I.flip.IsPreserving := fun hp => by
    have h : -I.lo < -I.hi := hp (Interval.Emb.lo_lt_hi I)
    linarith [I.lt]
  have hf (x : (A.alg J).Elements) :
      A.map I.flip (A.map f x) = A.map f.reverse (A.map J.flip x) := by
    rw [← A.map_comp, ← A.map_comp]
    refine congrArg (fun e => A.map e x) (Interval.Emb.ext (funext fun p => Subtype.ext ?_))
    simp [Interval.Emb.comp, Interval.Emb.reverse, Interval.flip]
  refine ⟨opposite S (A.map I.flip) (A.map_one _) (A.map_star _) (A.map_mul_rev _ hn)
    (A.map_normal _) hb, Φ, hΦ, fun x => ?_, fun x => ?_⟩
  · show _ = (S.right (A.map I.flip (A.map f x))).unop
    rw [hf, A.map_comp]
    exact hr _
  · show _ = S.rep (A.map I.flip (A.map f x))
    rw [hf, A.map_comp]
    exact hl _

/-- **One end suffices**: by reflection the vacuum sector property at left ends gives that at right
ends, for every net. -/
theorem extendsToDouble_hi_of_lo (A : Net)
    (hA : ∀ (I : Interval) {m : ℝ} (h : I.lo < m) (h' : m < I.hi), A.ExtendsToDouble (A.alg I)
      (A.map (Interval.Emb.incl (I := I.initial h) (J := I) (le_refl I.lo) h'.le))
      (Interval.Emb.incl (J := (I.initial h).doubleLo)
        (by simp only [Interval.doubleLo, Interval.initial]; linarith) (le_refl m))
      (I.initial h).reflectLo)
    (I : Interval) {m : ℝ} (h : m < I.hi) (h' : I.lo < m) : A.ExtendsToDouble (A.alg I)
      (A.map (Interval.Emb.incl (I := I.final h) (J := I) h'.le (le_refl I.hi)))
      (Interval.Emb.incl (J := (I.final h).doubleHi) (le_refl m)
        (by simp only [Interval.doubleHi, Interval.final]; linarith))
      (I.final h).reflectHi := by
  have key := hA I.reverse (m := -m) (neg_lt_neg h) (neg_lt_neg h')
  rw [show Interval.Emb.incl (I := I.reverse.initial (neg_lt_neg h)) (J := I.reverse)
      (le_refl (-I.hi)) (neg_lt_neg h').le =
        (Interval.Emb.incl (I := I.final h) (J := I) h'.le (le_refl I.hi)).reverse from
    Interval.Emb.ext (funext fun x => Subtype.ext (neg_neg _).symm)] at key
  refine (extendsToDouble_flip key).comp (Interval.Emb.shift (-(2 * I.hi)) ?_ ?_)
    (Interval.Emb.isPreserving_shift _ _ _) _ _ ?_ ?_
  · simp only [Interval.doubleHi, Interval.doubleLo, Interval.final, Interval.initial,
      Interval.reverse]
    linarith
  · simp only [Interval.doubleHi, Interval.doubleLo, Interval.final, Interval.initial,
      Interval.reverse]
    linarith
  · refine Interval.Emb.ext (funext fun x => Subtype.ext ?_)
    show (x : ℝ) + -(2 * I.hi) = 2 * -I.hi - -(x : ℝ)
    ring
  · refine Interval.Emb.ext (funext fun x => Subtype.ext ?_)
    show 2 * I.hi - (x : ℝ) + -(2 * I.hi) = -(x : ℝ)
    ring

/-- A conformal net may fail to be irreducible. -/
theorem exists_isConformal_not_isIrreducible :
    ∃ A : Net, A.IsConformal ∧ ¬ A.IsIrreducible := by
  refine ⟨twoPointNet, isConformal_twoPointNet, fun h => ?_⟩
  have hz : first ∈ (diag : Set (Space →L[ℂ] Space)) ∩ diag.commutant :=
    ⟨first_mem_diag, mem_commutant_iff.2 fun g hg =>
      congrArg Subtype.val (diag_mul_comm ⟨g, hg⟩ ⟨first, first_mem_diag⟩)⟩
  obtain ⟨c, hc⟩ := (Set.ext_iff.1 (h ⟨0, 1, one_pos⟩).inter_commutant first).1 hz
  change algebraMap ℂ (Space →L[ℂ] Space) c = first at hc
  rw [Algebra.algebraMap_eq_smul_one] at hc
  have h0 := congrFun (congrFun (congrArg mat hc) 0) 0
  have h1 := congrFun (congrFun (congrArg mat hc) 1) 1
  simp [mat_smul, first] at h0 h1
  rw [h1] at h0
  exact zero_ne_one h0

open GroupVonNeumann VonNeumannAlgebra.EllTwo PairNet in
/-- All operators on the finite sets of one-sided points, with transposition for reflections, do
not satisfy the axioms on spaces of any size: translations do not act continuously. -/
theorem not_satisfiesAxioms_pairNet : ¬ PairNet.net.SatisfiesAxioms := by
  classical
  intro hA
  have h := @hA.continuous
  let I : Interval := ⟨0, 1, one_pos⟩
  let J : Interval := ⟨0, 3, by norm_num⟩
  let c : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 2)
  have hc : ∀ n, 1 < c n ∧ c n ≤ 2 := fun n => by
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    refine ⟨lt_add_of_pos_right _ (one_div_pos.2 h2), ?_⟩
    have : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one h2).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  let f : ℕ → Interval.Emb I J := fun n => Interval.Emb.shift (c n)
    (by simp only [I, J]; linarith [(hc n).1]) (by simp only [I, J]; linarith [(hc n).2])
  let g : Interval.Emb I J := Interval.Emb.shift 1 (by norm_num [I, J]) (by norm_num [I, J])
  have hlim : Tendsto c atTop (𝓝 1) := by
    have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).const_add
      (1 : ℝ)
    rw [add_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp, c]
    push_cast
    ring_nf
  have ht : Interval.Emb.TendstoSmooth f g := by
    refine ⟨fun n t => t + c n, fun t => t + 1, fun n => contDiff_id.add contDiff_const,
      contDiff_id.add contDiff_const, fun _ _ => rfl, fun _ => rfl, fun k => ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [Metric.tendsto_nhds.1 hlim δ hδ] with n hn t _
    cases k with
    | zero =>
      rw [iteratedDeriv_zero, iteratedDeriv_zero, dist_comm]
      simpa [Real.dist_eq] using hn
    | succ k =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      simpa using hδ
  let p : Site I := ⟨(⟨0, I.lo_mem⟩, true), fun _ => one_pos, by simp⟩
  let q : Site J := ⟨(⟨1, by constructor <;> norm_num [J]⟩, true),
    fun _ => by norm_num [J], by simp⟩
  let x : Space I →L[ℂ] Space I :=
    InnerProductSpace.rankOne ℂ (delta ({p} : Finset (Site I))) (delta {p})
  have hx : ‖x‖ ≤ 1 := by simp [x, norm_delta]
  obtain ⟨n, hn⟩ := (h f g ht (delta ({q} : Finset (Site J))) (delta {q}) (1 / 2)
    (by norm_num)).exists
  have hn := hn ⟨x, mem_allOperators x⟩ hx
  have e : ∀ F : Interval.Emb I J, F.IsPreserving →
      ⟪delta ({q} : Finset (Site J)), (net.map F ⟨x, mem_allOperators x⟩).1 (delta {q})⟫_ℂ =
        if pull (site F) (site_injective F) {q} = {p} then 1 else 0 := fun F hF => by
    show EllTwo.entry (op F x) {q} {q} = _
    rw [entry_op, if_pos (show Agree (site F) {q} {q} from fun _ _ => Iff.rfl), entry_orient,
      SmallNets.reverses_eq_false hF]
    simp only [EllTwo.entry, x, InnerProductSpace.rankOne_apply, inner_smul_right,
      orthonormal_iff_ite.1 orthonormal_delta]
    by_cases hp : pull (site F) (site_injective F) {q} = {p} <;> simp [hp]
  have hg : pull (site g) (site_injective g) {q} = {p} := by
    have hgp : site g p = q := Site.ext
      (by simp [site, g, Interval.Emb.shift, Interval.Emb.ofFun, p, q])
      (by simp [site, g, p, q, SmallNets.reverses_eq_false (Interval.Emb.isPreserving_shift _ _ _)])
    ext a
    simp [pull, ← hgp, (site_injective g).eq_iff]
  have hfn : pull (site (f n)) (site_injective (f n)) {q} ≠ {p} := fun he => by
    have h1 : site (f n) p = q := by simpa [pull] using Finset.ext_iff.1 he p
    have h2 : (0 : ℝ) + c n = 1 := congrArg (fun r : Site J => (r.1.1 : ℝ)) h1
    linarith [(hc n).1]
  have h1 := (e (f n) (Interval.Emb.isPreserving_shift _ _ _)).trans (if_neg hfn)
  have h2 := (e g (Interval.Emb.isPreserving_shift _ _ _)).trans (if_pos hg)
  have h3 : ‖(0 : ℂ) - 1‖ ≤ 1 / 2 :=
    (congrArg₂ (fun a b : ℂ => ‖a - b‖) h1 h2).symm.trans_le hn
  norm_num at h3

/-- The net of one-sided points has the vacuum sector property at a left end. -/
theorem pairNet_vacuumSectorLo (I : Interval) {m : ℝ} (h : I.lo < m) (h' : m < I.hi) :
    PairNet.net.ExtendsToDouble (PairNet.net.alg I)
      (PairNet.net.map (Interval.Emb.incl (I := I.initial h) (J := I) (le_refl I.lo) h'.le))
      (Interval.Emb.incl (J := (I.initial h).doubleLo)
        (by simp only [Interval.doubleLo, Interval.initial]; linarith) (le_refl m))
      (I.initial h).reflectLo :=
  PairNet.exists_extends_mirror _ _ _ I.lo (fun _ _ hab => hab) (fun _ => rfl) (fun _ => rfl)
    (Or.inl rfl)
    (min_eq_right (by simp only [Interval.doubleLo, Interval.initial]; linarith)).symm
    (max_eq_left (by simp only [Interval.doubleLo, Interval.initial]; linarith)).symm

/-! ### A net that is not constant -/

/-- **A real example: the Fock net is a conformal net.** -/
theorem isConformal_fockNet : FurtherNotions.FockNet.net.IsConformal :=
  FurtherNotions.FockNet.isConformal

/-- In the Fock net a proper subinterval has a proper subalgebra. -/
theorem not_surjective_fockNet {I J : Interval} (f : Interval.Emb I J) (h : f.range ≠ J.carrier) :
    ¬ Function.Surjective (FurtherNotions.FockNet.net.map f) :=
  FurtherNotions.FockNet.not_surjective_map f h

/-- The constant net of the bounded functions on the circle is not conformal: it lacks the split
property. -/
theorem not_satisfiesAxioms_circle : ¬ (Checks.ConstantConformalNet.net
    ⟨GroupVonNeumann.GroupL2 ℤ, Checks.ConstantConformalNet.circle⟩
      Checks.ConstantConformalNet.circle_comm).SatisfiesAxioms :=
  Checks.ConstantConformalNet.not_satisfiesAxioms_circle

/-- The operators on the Fock spaces of the symmetric squares do not form a conformal net: those of
the two halves of an interval do not generate those of the interval. -/
theorem not_satisfiesAxioms_squareNet : ¬ SquareNet.net.SatisfiesAxioms := fun h => by
  let f : Interval.Emb ⟨0, 1, one_pos⟩ ⟨0, 2, two_pos⟩ := Interval.Emb.incl le_rfl one_le_two
  let g : Interval.Emb ⟨1, 2, one_lt_two⟩ ⟨0, 2, two_pos⟩ := Interval.Emb.incl zero_le_one le_rfl
  have hf : f.range = Set.Icc (0 : ℝ) 1 := Subtype.range_coe
  have hg : g.range = Set.Icc (1 : ℝ) 2 := Subtype.range_coe
  refine SquareNet.not_isGeneratedBy f g ?_ (h.strongAdditivity f g ?_)
  · rw [hf, hg, interior_Icc, interior_Icc]
    exact Set.Ioo_disjoint_Ioo.2 (by norm_num)
  · rw [hf, hg]
    exact Set.Icc_union_Icc_eq_Icc zero_le_one one_le_two

/-- The even part of the Fock net is not a conformal net: two intervals that overlap generate the
algebra of their union, but the two halves of an interval do not. -/
theorem not_satisfiesAxioms_evenNet : ¬ FurtherNotions.FockNet.evenNet.SatisfiesAxioms := fun h => by
  let f : Interval.Emb ⟨0, 1, one_pos⟩ ⟨0, 2, two_pos⟩ := Interval.Emb.incl le_rfl one_le_two
  let g : Interval.Emb ⟨1, 2, one_lt_two⟩ ⟨0, 2, two_pos⟩ := Interval.Emb.incl zero_le_one le_rfl
  have hf : f.range = Set.Icc (0 : ℝ) 1 := Subtype.range_coe
  have hg : g.range = Set.Icc (1 : ℝ) 2 := Subtype.range_coe
  refine FurtherNotions.FockNet.not_isGeneratedBy_even f g ?_ (h.strongAdditivity f g ?_)
  · rw [hf, hg, interior_Icc, interior_Icc]
    exact Set.Ioo_disjoint_Ioo.2 (by norm_num)
  · rw [hf, hg]
    exact Set.Icc_union_Icc_eq_Icc zero_le_one one_le_two

/-! ### Operations on nets -/

/-- **A tensor product of conformal nets is conformal.** -/
theorem isConformal_tensorProduct {A B T : Net} (τ : Net.TensorProduct A B T) (hA : A.IsConformal)
    (hB : B.IsConformal) (hT : ∀ I, TopologicalSpace.SeparableSpace (T.alg I).space) :
    T.IsConformal :=
  τ.isConformal hA hB hT

/-- **A finite direct sum of conformal nets is conformal.** -/
theorem isConformal_directSum {C : Net} {n : ℕ} {A : Fin n → Net} (h : C.IsDirectSum A)
    (hA : ∀ i, (A i).IsConformal) (hC : ∀ I, TopologicalSpace.SeparableSpace (C.alg I).space) :
    C.IsConformal :=
  FurtherNotions.ConformalNets.isConformal_of_isDirectSum h (fun i => (hA i).toSatisfiesAxioms) hC

/-- **The spaces do not matter.** A net is isomorphic to a conformal net exactly when it satisfies
the axioms and its algebras have separable preduals, that is, are isomorphic to algebras of
operators on separable spaces. -/
theorem exists_isConformal_iff (A : Net) :
    (∃ B : Net, B.IsConformal ∧ B.IsDirectSum fun _ : Fin 1 => A) ↔
      A.SatisfiesAxioms ∧ ∀ I, ∃ M : VonNeumannAlgCat.{0},
        TopologicalSpace.SeparableSpace M.space ∧
          Nonempty ((A.alg I).Elements ≃⋆ₐ[ℂ] M.Elements) :=
  FurtherNotions.ConformalNets.exists_isConformal_iff

end ConformalNet.AxiomsTests

end
