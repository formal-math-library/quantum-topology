/-
Simple closed curves and separating traces on the cylinder.
-/
import Canon.Bridge.Proofs.AnnulusLemma.BandLift
import Canon.Bridge.Proofs.AnnulusLemma.PlaneSides
import Canon.Lemmas.Covering.ProdMap
import Canon.Lemmas.Jordan.Eilenberg
import Canon.Lemmas.Jordan.Components
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected

/-!
# Curves on the cylinder

A simple closed curve on the cylinder goes round it at most once. A level set separating two
circles of the cylinder that has a band at each of its points between them contains a curve that is
not null-homotopic, since otherwise the lifts of the bands would correct the sign of the function
to one that is constant along a segment joining the two circles in the plane.

Route: the curve is drawn on the covering with as many sheets as its turns, where its translate
by a deck transformation has points inside and outside it.

## Main results

* `AnnulusLemma.natAbs_eq_one_of_simple`: a simple closed curve goes round once.
* `AnnulusLemma.exists_conj_curveClass`: the class of a simple closed curve on the cylinder.
* `AnnulusLemma.exists_essential_band`: an essential curve in a separating level set.
-/

open Set Filter Function Topology
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Real

noncomputable section

namespace AnnulusLemma

/-- A compact set of the plane round which the identity has no logarithm, with a rotate of it
that misses it and is connected, is impossible. -/
theorem not_disjoint_rotate {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K) (h0 : 0 ∉ K)
    (hin : (0 : ℂ) ∈ Jordan.inside K) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ¬ Disjoint K ((fun z => ζ * z) '' K) := by
  intro hdisj
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hKc.nonempty continuous_norm.continuousOn
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hKc.nonempty continuous_norm.continuousOn
  have hnorm : ∀ z, ‖ζ * z‖ = ‖z‖ := fun z => by rw [norm_mul, hζ, one_mul]
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 fun e => h0 (e ▸ ha)
  set K' : Set ℂ := (fun z => ζ * z) '' K
  have hK'c : IsPreconnected K' := hKc.isPreconnected.image _ (by fun_prop)
  have hK'sub : K' ⊆ Jordan.inside K ∪ Jordan.outside K := fun z hz => by
    rw [Jordan.inside_union_outside]
    exact fun h => Set.disjoint_left.1 hdisj h hz
  -- the rotate of a nearest point is inside
  have hball : Metric.ball (0 : ℂ) ‖a‖ ⊆ Jordan.inside K := by
    have hsub : Metric.ball (0 : ℂ) ‖a‖ ⊆ Kᶜ := fun z hz hzK =>
      (mem_ball_zero_iff.1 hz).not_ge (hmin hzK)
    exact ((convex_ball (0 : ℂ) ‖a‖).isPreconnected.subset_connectedComponentIn
      (Metric.mem_ball_self ha0) hsub).trans (Jordan.connectedComponentIn_subset_inside hin)
  have h1 : ζ * a ∈ Jordan.inside K := by
    refine (hK'sub ⟨a, ha, rfl⟩).resolve_right fun hout => ?_
    have hcl : ζ * a ∈ closure (Metric.ball (0 : ℂ) ‖a‖) := by
      rw [closure_ball 0 ha0.ne', mem_closedBall_zero_iff, hnorm]
    obtain ⟨z, hz, hzb⟩ := mem_closure_iff.1 hcl _ (Jordan.isOpen_outside hK.isClosed) hout
    exact Set.disjoint_left.1 (Jordan.disjoint_inside_outside K) (hball hzb) hz
  -- the rotate of a farthest point is outside
  have h2 : ζ * b ∈ Jordan.outside K := by
    refine (hK'sub ⟨b, hb, rfl⟩).resolve_left fun hins => ?_
    have hKsub : K ⊆ Metric.closedBall 0 ‖b‖ := fun z hz =>
      mem_closedBall_zero_iff.2 (hmax hz)
    have hlim : Tendsto (fun t : ℝ => t • (ζ * b)) (𝓝[>] 1) (𝓝 (ζ * b)) := by
      have h : Continuous fun t : ℝ => t • (ζ * b) := by fun_prop
      simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht1⟩ := ((hlim.eventually ((Jordan.isOpen_inside hK.isClosed).mem_nhds
      hins)).and self_mem_nhdsWithin).exists
    refine Set.disjoint_left.1 (Jordan.disjoint_inside_outside K) ht
      (Jordan.compl_closedBall_subset_outside hKsub ?_)
    rw [mem_compl_iff, mem_closedBall_zero_iff, norm_smul, hnorm, Real.norm_of_nonneg
      (zero_le_one.trans (le_of_lt ht1))]
    exact fun h => (lt_mul_of_one_lt_left (ha0.trans_le (hmin hb)) ht1).not_ge h
  obtain ⟨z, hz, hzi, hzo⟩ := hK'c _ _ (Jordan.isOpen_inside hK.isClosed)
    (Jordan.isOpen_outside hK.isClosed) hK'sub ⟨_, ⟨a, ha, rfl⟩, h1⟩ ⟨_, ⟨b, hb, rfl⟩, h2⟩
  exact Set.disjoint_left.1 (Jordan.disjoint_inside_outside K) hzi hzo

/-- A curve `θ ↦ exp (s θ + u θ i)` that closes after one turn has the origin inside. -/
theorem zero_mem_inside_of_turn {w : ℝ → ℂ} (hw : Continuous w)
    (hper : ∀ θ, w (θ + 2 * π) = w θ + 2 * π * Complex.I) :
    (0 : ℂ) ∈ Jordan.inside (range fun θ => Complex.exp (w θ)) := by
  set P : ℝ → ℂ := fun θ => Complex.exp (w θ) with hP
  have hPper : Periodic P (2 * π) := fun θ => by
    rw [hP]
    simp only [hper, Complex.exp_periodic (w θ)]
  have hK : IsCompact (range P) :=
    hPper.compact_of_continuous Real.two_pi_pos.ne' (Complex.continuous_exp.comp hw)
  refine (Jordan.mem_inside_or_mem_outside (K := range P) (a := 0)
    fun ⟨θ, h⟩ => Complex.exp_ne_zero _ h).resolve_right fun hout => ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set b : ℂ := ((-(|R| + 1) : ℝ) : ℂ) with hb
  have hbnorm : ‖b‖ = |R| + 1 := by
    rw [hb, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  have hbout : b ∈ Jordan.outside (range P) := Jordan.compl_closedBall_subset_outside hR (by
    rw [mem_compl_iff, mem_closedBall_zero_iff, hbnorm]
    linarith [le_abs_self R])
  obtain ⟨L, hLc, hL⟩ := Jordan.hasLogOn_div_of_mem_connectedComponentIn hK.isClosed
    (show b ∈ connectedComponentIn (range P)ᶜ 0 from
      Jordan.outside_eq_connectedComponentIn hK hout ▸ hbout)
  have hslit : ∀ z ∈ range P, z - b ∈ Complex.slitPlane := fun z hz => Or.inl <| by
    have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have h2 : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 (hR hz)
    rw [Complex.sub_re, hb, Complex.ofReal_re]
    linarith [neg_abs_le z.re, le_abs_self R]
  let Λ : ℝ → ℂ := fun θ => L (P θ) + Complex.log (P θ - b)
  have hPc : Continuous P := Complex.continuous_exp.comp hw
  have hΛc : Continuous Λ := (hLc.comp_continuous hPc fun θ => mem_range_self θ).add
    ((hPc.sub continuous_const).clog fun θ => hslit _ (mem_range_self θ))
  have hΛ : ∀ θ, Complex.exp (Λ θ) = P θ := fun θ => by
    have hne := Complex.slitPlane_ne_zero (hslit _ (mem_range_self θ))
    show Complex.exp (L (P θ) + Complex.log (P θ - b)) = P θ
    rw [Complex.exp_add, (hL _ (mem_range_self θ)).symm, Complex.exp_log hne]
    simp only [sub_zero]
    exact div_mul_cancel₀ _ hne
  choose n hn using fun θ => Complex.exp_eq_exp_iff_exists_int.1 (hΛ θ)
  have hnc : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    have : (fun θ => ((n θ : ℤ) : ℝ)) = fun θ => (Λ θ - w θ).im / (2 * π) := funext fun θ => by
      rw [hn θ]
      simp
    show Continuous fun θ => ((n θ : ℤ) : ℝ)
    rw [this]
    fun_prop
  have heq : n (0 + 2 * π) = n 0 := PreconnectedSpace.constant inferInstance hnc
  have h1 := hn (0 + 2 * π)
  rw [show Λ (0 + 2 * π) = Λ 0 by simp only [Λ, hPper 0], hn 0, hper, heq] at h1
  refine Complex.two_pi_I_ne_zero ?_
  linear_combination -h1

/-- **A simple closed curve goes round once**: `θ ↦ (u θ, s θ)` is a lift of it. -/
theorem natAbs_eq_one_of_simple {u s : ℝ → ℝ} (hu : Continuous u) (hs : Continuous s) {m : ℤ}
    (huper : ∀ θ, u (θ + 2 * π) = u θ + 2 * π * m) (hsper : ∀ θ, s (θ + 2 * π) = s θ)
    (hinj : ∀ θ φ, Circle.exp (u θ) = Circle.exp (u φ) → s θ = s φ →
      Circle.exp θ = Circle.exp φ) (hm : m ≠ 0) : m.natAbs = 1 := by
  by_contra hne
  have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.2 hm
  let w : ℝ → ℂ := fun θ => (s θ : ℂ) + (u θ / m : ℝ) * Complex.I
  have hwc : Continuous w := by fun_prop
  have hwper : ∀ θ, w (θ + 2 * π) = w θ + 2 * π * Complex.I := fun θ => by
    simp only [w, huper, hsper]
    push_cast
    field_simp
    ring
  set K : Set ℂ := range fun θ => Complex.exp (w θ)
  have hPper : Periodic (fun θ => Complex.exp (w θ)) (2 * π) := fun θ => by
    simp only [hwper, Complex.exp_periodic (w θ)]
  have hK : IsCompact K :=
    hPper.compact_of_continuous Real.two_pi_pos.ne' (Complex.continuous_exp.comp hwc)
  set ζ : ℂ := Complex.exp (((2 * π / m : ℝ) : ℂ) * Complex.I)
  refine not_disjoint_rotate hK (isConnected_range (Complex.continuous_exp.comp hwc))
    (fun ⟨θ, h⟩ => Complex.exp_ne_zero _ h) (zero_mem_inside_of_turn hwc hwper)
    (ζ := ζ) (Complex.norm_exp_ofReal_mul_I _) (Set.disjoint_left.2 ?_)
  rintro _ ⟨θ, rfl⟩ ⟨_, ⟨φ, rfl⟩, h⟩
  change Complex.exp (((2 * π / m : ℝ) : ℂ) * Complex.I) * Complex.exp (w φ) =
    Complex.exp (w θ) at h
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have hre : s θ = s φ := by simpa [w] using (congrArg Complex.re hn).symm
  have him : 2 * π / m + u φ / m = u θ / m + n * (2 * π) := by
    simpa [w] using congrArg Complex.im hn
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (hinj θ φ (Circle.exp_eq_exp.2 ⟨1 - n * m, by
    field_simp at him
    push_cast
    linear_combination -him⟩) hre)
  -- the angles agree, so the rotation is by a whole number of turns
  have hw : Complex.exp (w θ) = Complex.exp (w φ) := by
    rw [hj]
    exact hPper.int_mul j φ
  have h1 : Complex.exp (((2 * π / m : ℝ) : ℂ) * Complex.I) = 1 := by
    have := Complex.exp_eq_exp_iff_exists_int.2 ⟨n, hn⟩
    rw [Complex.exp_add, hw] at this
    exact mul_eq_right₀ (Complex.exp_ne_zero _) |>.1 this
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
  have hk' : 2 * π / m = k * (2 * π) := by simpa using congrArg Complex.im hk
  field_simp at hk'
  have hkm : k * m = 1 := by
    have : (k : ℝ) * m = 1 := by
      rw [mul_comm]
      exact hk'.symm
    exact_mod_cast this
  exact hne (Int.natAbs_of_isUnit (IsUnit.of_mul_eq_one _ ((mul_comm k m) ▸ hkm)))

/-- Paths on the cylinder with lifts that end together have one class. -/
theorem qmk_eq_of_lift {x y : Circle × ℝ} {p q : Path x y} {a b : ℝ × ℝ} (P Q : Path a b)
    (hP : ∀ t, bandCover (P t) = p t) (hQ : ∀ t, bandCover (Q t) = q t) : qmk p = qmk q := by
  obtain rfl : bandCover a = x := by rw [← P.source, hP, p.source]
  obtain rfl : bandCover b = y := by rw [← P.target, hP, p.target]
  rw [show p = P.map bandCover.continuous from Path.ext (funext fun t => (hP t).symm),
    show q = Q.map bandCover.continuous from Path.ext (funext fun t => (hQ t).symm)]
  show (qmk P).map bandCover = (qmk Q).map bandCover
  rw [Subsingleton.elim (qmk P) (qmk Q)]

/-- Lifts of two paths give one of the composite. -/
theorem bandCover_trans {x y z : Circle × ℝ} {p : Path x y} {q : Path y z} {a b c : ℝ × ℝ}
    {P : Path a b} {Q : Path b c} (hP : ∀ t, bandCover (P t) = p t)
    (hQ : ∀ t, bandCover (Q t) = q t) (t : unitInterval) :
    bandCover ((P.trans Q) t) = (p.trans q) t := by
  simp only [Path.trans_apply]
  split_ifs
  exacts [hP _, hQ _]

/-- Translates by whole turns lie over the same point. -/
theorem bandCover_add (z : ℝ × ℝ) (n : ℤ) : bandCover (z + (2 * π * n, 0)) = bandCover z := by
  refine Prod.ext (Circle.exp_eq_exp.2 ⟨n, ?_⟩) (add_zero _)
  show z.1 + 2 * π * n = _
  ring

/-- The loop of `n` turns round the cylinder. -/
def turnLoop (n : ℤ) : Path ((1 : Circle), (0 : ℝ)) (1, 0) :=
  ((Path.segment (0 : ℝ × ℝ) (0 + (2 * π * n, 0))).map bandCover.continuous).cast
    (Prod.ext Circle.exp_zero.symm rfl)
    ((bandCover_add 0 n).trans (show bandCover (0 : ℝ × ℝ) = ((1 : Circle), (0 : ℝ)) from
      Prod.ext Circle.exp_zero rfl)).symm

/-- The lift of the loop of turns. -/
theorem bandCover_segment (n : ℤ) (t : unitInterval) :
    bandCover (Path.segment (0 : ℝ × ℝ) (0 + (2 * π * n, 0)) t) = turnLoop n t := rfl

/-- Turns add. -/
theorem turnLoop_add (a b : ℤ) :
    qmk (turnLoop (b + a)) = qmk ((turnLoop b).trans (turnLoop a)) := by
  let τ : ℝ × ℝ := (2 * π * b, 0)
  let Q : Path ((0 : ℝ × ℝ) + τ) (0 + (2 * π * ((b + a : ℤ) : ℝ), 0)) :=
    ((Path.segment (0 : ℝ × ℝ) (0 + (2 * π * a, 0))).map
      (continuous_id.add (continuous_const (y := τ)))).cast (by simp) (by
        simp only [τ]
        ext <;> simp
        ring)
  refine qmk_eq_of_lift _ ((Path.segment (0 : ℝ × ℝ) (0 + τ)).trans Q) (bandCover_segment _)
    (bandCover_trans (bandCover_segment b) fun t => ?_)
  show bandCover (Path.segment (0 : ℝ × ℝ) (0 + (2 * π * a, 0)) t + τ) = turnLoop a t
  exact (bandCover_add _ b).trans (bandCover_segment a t)

/-- The loop of `n` turns is a power of the core. -/
theorem fromPath_turnLoop (n : ℤ) : FundamentalGroup.fromPath (qmk (turnLoop n)) =
    Canon.curveClass ((ContinuousMap.id Circle).prodMk (.const Circle (0 : ℝ))) ^ n := by
  have hadd : ∀ a b : ℤ, FundamentalGroup.fromPath (qmk (turnLoop (b + a))) =
      FundamentalGroup.fromPath (qmk (turnLoop a)) *
        FundamentalGroup.fromPath (qmk (turnLoop b)) := fun a b => by
    rw [turnLoop_add, Path.Homotopic.Quotient.mk_trans]
    rfl
  let φ : Multiplicative ℤ →* FundamentalGroup (Circle × ℝ) ((1 : Circle), (0 : ℝ)) :=
    MonoidHom.mk' (fun k => FundamentalGroup.fromPath (qmk (turnLoop (Multiplicative.toAdd k))))
      fun a b => by
        show FundamentalGroup.fromPath
          (qmk (turnLoop (Multiplicative.toAdd a + Multiplicative.toAdd b))) = _
        rw [add_comm]
        exact hadd _ _
  have h1 : φ (Multiplicative.ofAdd 1) =
      Canon.curveClass ((ContinuousMap.id Circle).prodMk (.const Circle (0 : ℝ))) := by
    show FundamentalGroup.fromPath (qmk (turnLoop 1)) = FundamentalGroup.fromPath (qmk
      (Canon.circlePath.map ((ContinuousMap.id Circle).prodMk (.const Circle (0 : ℝ))).continuous))
    congr 2
    ext1
    funext t
    rw [← bandCover_segment]
    refine Prod.ext (congrArg Circle.exp ?_) ?_
    · simp [Path.segment, AffineMap.lineMap_apply_module]
      ring
    · simp [Path.segment, AffineMap.lineMap_apply_module]
      rfl
  have := map_zpow φ (Multiplicative.ofAdd 1) n
  rw [h1, show (Multiplicative.ofAdd (1 : ℤ)) ^ n = Multiplicative.ofAdd n by
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one]] at this
  exact this

/-- **The class of a simple closed curve on the cylinder** that is not null-homotopic is that of
the core, up to sign and a path from the base point. -/
theorem exists_conj_curveClass (e : C(Circle, Circle × ℝ)) (he : Injective e)
    (hne : Canon.curveClass e ≠ 1) :
    ∃ α : Path ((1 : Circle), (0 : ℝ)) (e 1),
      let c := Canon.curveClass ((ContinuousMap.id Circle).prodMk (.const Circle (0 : ℝ)))
      FundamentalGroup.fromPath
          (((qmk α).trans (Canon.curveClass e).toPath).trans (qmk α).symm) = c ∨
        FundamentalGroup.fromPath
          (((qmk α).trans (Canon.curveClass e).toPath).trans (qmk α).symm) = c⁻¹ := by
  let g : C(ℝ, Circle) := ⟨fun θ => (e (Circle.exp θ)).1, by fun_prop⟩
  obtain ⟨u, ⟨hu0, hu⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g 0
    (Complex.arg ((g 0 : Circle) : ℂ)) (Circle.exp_arg _)
  have hug : ∀ θ, Circle.exp (u θ) = (e (Circle.exp θ)).1 := congrFun hu
  let s : ℝ → ℝ := fun θ => (e (Circle.exp θ)).2
  have hsc : Continuous s := by fun_prop
  have hexp : ∀ θ : ℝ, Circle.exp (θ + 2 * π) = Circle.exp θ := fun θ =>
    Circle.periodic_exp θ
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
    (show Circle.exp (u (0 + 2 * π)) = Circle.exp (u 0) by rw [hug, hug, hexp])
  have huper : ∀ θ, u (θ + 2 * π) = u θ + 2 * π * m := fun θ => congrFun
    (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun θ => u (θ + 2 * π))
      (g₂ := fun θ => u θ + 2 * π * m) (by fun_prop) (by fun_prop) (funext fun θ => by
        show Circle.exp (u (θ + 2 * π)) = Circle.exp (u θ + 2 * π * m)
        rw [hug, hexp, ← hug]
        exact (Circle.exp_eq_exp.2 ⟨m, by ring⟩).symm) 0 (by
          show u (0 + 2 * π) = u 0 + 2 * π * m
          rw [hm]
          ring)) θ
  have hsper : ∀ θ, s (θ + 2 * π) = s θ := fun θ => by simp only [s, hexp]
  -- the lift of the loop
  let v : ℝ × ℝ := (u 0, s 0)
  have hv : bandCover v = e 1 := Prod.ext ((hug 0).trans (by rw [Circle.exp_zero]))
    (show (e (Circle.exp 0)).2 = _ by rw [Circle.exp_zero])
  let α : Path ((1 : Circle), (0 : ℝ)) (e 1) :=
    ((Path.segment (0 : ℝ × ℝ) v).map bandCover.continuous).cast
      (Prod.ext Circle.exp_zero.symm rfl) hv.symm
  let P : Path v (v + (2 * π * m, 0)) :=
    { toFun := fun t => (u (2 * π * t), s (2 * π * t))
      continuous_toFun := by fun_prop
      source' := by simp [v]
      target' := by
        have h1 : u (2 * π) = u 0 + 2 * π * m := by simpa using huper 0
        have h2 : s (2 * π) = s 0 := by simpa using hsper 0
        simp [v, h1, h2] }
  let Q : Path (v + (2 * π * m, 0)) ((0 : ℝ × ℝ) + (2 * π * m, 0)) :=
    ((Path.segment (0 : ℝ × ℝ) v).symm.map
      (continuous_id.add (continuous_const (y := ((2 * π * m : ℝ), (0 : ℝ)))))).cast rfl rfl
  have key : FundamentalGroup.fromPath
      (((qmk α).trans (Canon.curveClass e).toPath).trans (qmk α).symm) =
        FundamentalGroup.fromPath (qmk (turnLoop m)) := by
    show ((qmk α).trans (qmk (Canon.circlePath.map e.continuous))).trans (qmk α).symm = _
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans]
    refine (qmk_eq_of_lift _ (((Path.segment (0 : ℝ × ℝ) v).trans P).trans Q) (bandCover_segment _)
      (bandCover_trans (bandCover_trans (fun t => rfl) fun t => ?_) fun t => ?_)).symm
    · exact Prod.ext (hug _) rfl
    · exact bandCover_add _ m
  refine ⟨α, ?_⟩
  dsimp only
  rw [key, fromPath_turnLoop]
  by_cases hm0 : m = 0
  · refine absurd ?_ hne
    rw [hm0, fromPath_turnLoop, zpow_zero] at key
    have key' : ((qmk α).trans (Canon.curveClass e).toPath).trans (qmk α).symm =
        Path.Homotopic.Quotient.refl _ := key
    show (Canon.curveClass e).toPath = Path.Homotopic.Quotient.refl _
    have := congrArg (fun z => ((qmk α).symm.trans z).trans (qmk α)) key'
    simpa [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans] using
      (show (qmk α).symm.trans ((qmk α).trans (Canon.curveClass e).toPath) = _ by
        simpa [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans] using this)
  · have hinj : ∀ θ φ, Circle.exp (u θ) = Circle.exp (u φ) → s θ = s φ →
        Circle.exp θ = Circle.exp φ := fun θ φ h1 h2 =>
      he (Prod.ext (by rw [← hug, ← hug, h1]) h2)
    rcases Int.natAbs_eq_iff.1
      (natAbs_eq_one_of_simple u.continuous hsc huper hsper hinj hm0) with h | h
    · exact Or.inl (by rw [h]; exact zpow_one _)
    · exact Or.inr (by rw [h]; exact zpow_neg_one _)

variable {G : C(Circle × ℝ, ℝ)} {c : ℝ}

/-- **An essential band in a separating level set.** -/
theorem exists_essential_band (h0 : ∀ z, G (z, 0) < c) (h1 : ∀ z, c < G (z, 1))
    (B : Set C(Circle × ℝ, Circle × ℝ))
    (hB : ∀ b ∈ B, IsOpenEmbedding b ∧ ∀ z, G (b z) = c ↔ z.2 = 0)
    (hband : ∀ w, G w = c → w.2 ∈ Ioo (0 : ℝ) 1 → ∃ b ∈ B, b (1, 0) = w) :
    ∃ b ∈ B, (b (1, 0)).2 ∈ Ioo (0 : ℝ) 1 ∧
      Canon.curveClass (b.comp ((ContinuousMap.id Circle).prodMk (.const Circle 0))) ≠ 1 := by
  classical
  by_contra! hall
  have hq : IsCoveringMap bandCover := Circle.isCoveringMap_exp.prodMap IsCoveringMap.id
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  set J : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1
  have hJ : IsCompact J := isCompact_singleton.prod isCompact_Icc
  set H : ℝ × ℝ → ℝ := fun y => G (bandCover y)
  have hH : Continuous H := G.continuous.comp bandCover.continuous
  set T : Set (ℝ × ℝ) := J ∩ H ⁻¹' {c}
  have hT : IsCompact T := hJ.inter_right (isClosed_singleton.preimage hH)
  have hH0 : ∀ y : ℝ × ℝ, y.2 = 0 → H y < c := fun y hy => by
    show G (Circle.exp y.1, y.2) < c
    rw [hy]
    exact h0 _
  have hH1 : ∀ y : ℝ × ℝ, y.2 = 1 → c < H y := fun y hy => by
    show c < G (Circle.exp y.1, y.2)
    rw [hy]
    exact h1 _
  have hmid : ∀ y ∈ T, y.2 ∈ Ioo (0 : ℝ) 1 := fun y hy =>
    ⟨hy.1.2.1.lt_of_ne fun e => (hH0 y e.symm).ne hy.2,
      hy.1.2.2.lt_of_ne fun e => (hH1 y e).ne' hy.2⟩
  -- the lifts
  have hlift : ∀ y ∈ T, ∃ (d : C(Circle × ℝ, ℝ × ℝ)) (f : ℝ × ℝ → ℤˣ),
      IsOpenEmbedding d ∧ d (1, 0) = y ∧ (∀ z, H (d z) = c ↔ z.2 = 0) ∧
      (∀ x ∉ d '' {z | z.2 = 0}, ∀ᶠ x' in 𝓝 x, f x' = f x) ∧
      (∀ z, 0 < z.2 → f (d z) = 1) ∧ ∀ z, z.2 < 0 → f (d z) = -1 := by
    intro y hy
    obtain ⟨b, hb, hby⟩ := hband (bandCover y) hy.2 (hmid y hy)
    obtain ⟨hbo, hbc⟩ := hB b hb
    have h2 : (b (1, 0)).2 ∈ Ioo (0 : ℝ) 1 := hby ▸ hmid y hy
    obtain ⟨d, hd, hdy, hdq⟩ := exists_band_lift hq b hbo (hall b hb h2) hby.symm
    obtain ⟨f, hf⟩ := exists_band_side d hd
    exact ⟨d, f, hd, hdy, fun z => by rw [← hbc, ← hdq z], hf⟩
  choose! d f hd hdy hdc hf hfu hfl using hlift
  let K : ℝ × ℝ → Set (ℝ × ℝ) := fun y => (d y) '' {z | z.2 = 0}
  have hKc : ∀ y ∈ T, IsCompact (K y) := fun y _ => by
    refine IsCompact.image ?_ (d y).continuous
    have : {z : Circle × ℝ | z.2 = 0} = univ ×ˢ {(0 : ℝ)} := by ext; simp
    exact this ▸ isCompact_univ.prod isCompact_singleton
  have hKp : ∀ y ∈ T, IsPreconnected (K y) := fun y _ => by
    refine IsPreconnected.image ?_ _ (d y).continuous.continuousOn
    have : {z : Circle × ℝ | z.2 = 0} = univ ×ˢ {(0 : ℝ)} := by ext; simp
    exact this ▸ isPreconnected_univ.prod isPreconnected_singleton
  have hKH : ∀ y ∈ T, ∀ x ∈ K y, H x = c := by
    rintro y hy _ ⟨z, hz, rfl⟩
    exact (hdc y hy z).2 hz
  have hKy : ∀ y ∈ T, y ∈ K y := fun y hy => ⟨(1, 0), rfl, hdy y hy⟩
  have hKH' : ∀ y ∈ T, ∀ x ∈ range (d y), H x = c → x ∈ K y := by
    rintro y hy _ ⟨z, rfl⟩ hx
    exact ⟨z, (hdc y hy z).1 hx, rfl⟩
  have hKsub : ∀ y ∈ T, ∀ y' ∈ T, (K y ∩ K y').Nonempty → K y ⊆ K y' := by
    intro y hy y' hy' ⟨x, hx, hx'⟩ a ha
    by_contra ha'
    obtain ⟨p, hp, hp1, hp2⟩ := hKp y hy (range (d y')) (K y')ᶜ (hd y' hy').isOpen_range
      (hKc y' hy').isClosed.isOpen_compl
      (fun p _ => (em (p ∈ K y')).imp (fun h => image_subset_range _ _ h) id)
      ⟨x, hx, image_subset_range _ _ hx'⟩ ⟨a, ha, ha'⟩
    exact hp2 (hKH' y' hy' p hp1 (hKH y hy p hp))
  have hKmid : ∀ y ∈ T, ∀ x ∈ K y, x.2 ∈ Ioo (0 : ℝ) 1 := by
    intro y hy x hx
    have hoc : OrdConnected (Prod.snd '' K y) :=
      ((hKp y hy).image _ continuous_snd.continuousOn).ordConnected
    have key : ∀ r ∈ uIcc x.2 y.2, ∃ p : ℝ × ℝ, H p = c ∧ p.2 = r := fun r hr => by
      obtain ⟨p, hp, hpr⟩ := hoc.uIcc_subset (mem_image_of_mem _ hx)
        (mem_image_of_mem _ (hKy y hy)) hr
      exact ⟨p, hKH y hy p hp, hpr⟩
    constructor
    · by_contra h
      obtain ⟨p, hp, hp0⟩ := key 0 (mem_uIcc_of_le (not_lt.1 h) (hmid y hy).1.le)
      exact (hH0 p hp0).ne hp
    · by_contra h
      obtain ⟨p, hp, hp1⟩ := key 1 (mem_uIcc_of_ge (hmid y hy).2.le (not_lt.1 h))
      exact (hH1 p hp1).ne' hp
  -- finitely many cores
  obtain ⟨F, hFT, hF, hcov⟩ : ∃ F : Set (ℝ × ℝ), F ⊆ T ∧ F.Finite ∧ T ⊆ ⋃ y ∈ F, range (d y) :=
    hT.elim_finite_subcover_image (fun y hy => (hd y hy).isOpen_range)
      fun y hy => mem_iUnion₂.2 ⟨y, hy, (1, 0), hdy y hy⟩
  let rep : Set (ℝ × ℝ) → ℝ × ℝ := fun C => Classical.epsilon fun y => y ∈ F ∧ K y = C
  let Fc : Finset (Set (ℝ × ℝ)) := hF.toFinset.image K
  have hrep : ∀ C ∈ Fc, rep C ∈ F ∧ K (rep C) = C := by
    intro C hC
    obtain ⟨y, hy, hyC⟩ := Finset.mem_image.1 hC
    exact Classical.epsilon_spec (p := fun y => y ∈ F ∧ K y = C) ⟨y, hF.mem_toFinset.1 hy, hyC⟩
  have hrT : ∀ C ∈ Fc, rep C ∈ T := fun C hC => hFT (hrep C hC).1
  have hFc : ∀ y ∈ F, K y ∈ Fc := fun y hy =>
    Finset.mem_image.2 ⟨y, hF.mem_toFinset.2 hy, rfl⟩
  have huniq : ∀ C ∈ Fc, ∀ C' ∈ Fc, ∀ x, x ∈ C → x ∈ C' → C = C' := fun C hC C' hC' x hx hx' => by
    rw [← (hrep C hC).2] at hx ⊢
    rw [← (hrep C' hC').2] at hx' ⊢
    exact (hKsub _ (hrT C hC) _ (hrT C' hC') ⟨x, hx, hx'⟩).antisymm
      (hKsub _ (hrT C' hC') _ (hrT C hC) ⟨x, hx', hx⟩)
  -- the signs beside the cores and the corrected sign
  let sgn : ℝ × ℝ → ℝ := fun x => if c < H x then 1 else 0
  let wt : Set (ℝ × ℝ) → ℝ := fun C =>
    sgn ((d (rep C)) (1, -1)) - sgn ((d (rep C)) (1, 1))
  let side : Set (ℝ × ℝ) → ℝ × ℝ → ℝ := fun C x => if f (rep C) x = 1 then 1 else 0
  let Ψ : ℝ × ℝ → ℝ := fun x => sgn x + ∑ C ∈ Fc, wt C * side C x
  have hsgn : ∀ x, H x ≠ c → ∀ᶠ x' in 𝓝 x, sgn x' = sgn x := fun x hx => by
    rcases hx.lt_or_gt with h | h
    · filter_upwards [hH.continuousAt.preimage_mem_nhds (Iio_mem_nhds h)] with x' hx'
      simp only [sgn, if_neg (not_lt.2 h.le), if_neg (not_lt.2 (le_of_lt (show H x' < c from hx')))]
    · filter_upwards [hH.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h)] with x' hx'
      simp only [sgn, if_pos h, if_pos (show c < H x' from hx')]
  have hside : ∀ C ∈ Fc, ∀ x ∉ C, ∀ᶠ x' in 𝓝 x, side C x' = side C x := fun C hC x hx => by
    refine (hf _ (hrT C hC) x (by rw [← (hrep C hC).2] at hx; exact hx)).mono fun x' hx' => ?_
    simp only [side, hx']
  have hhalf : ∀ y ∈ T, ∀ (s : Set (Circle × ℝ)), IsPreconnected s → (∀ z ∈ s, z.2 ≠ 0) →
      ∀ z ∈ s, ∀ z' ∈ s, sgn ((d y) z) = sgn ((d y) z') := fun y hy s hs hs0 z hz z' hz' =>
    (hs.image _ (d y).continuous.continuousOn).induction₂ (fun a b => sgn a = sgn b)
      (fun a ha => ((hsgn a (by
          obtain ⟨p, hp, rfl⟩ := ha
          exact fun e => hs0 p hp ((hdc y hy p).1 e))).filter_mono nhdsWithin_le_nhds).mono
        fun _ h => h.symm)
      (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm)
      (mem_image_of_mem _ hz) (mem_image_of_mem _ hz')
  set L : Set (ℝ × ℝ) := ⋃ C ∈ Fc, C
  have hLH : ∀ x ∈ L, H x = c := fun x hx => by
    obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 hx
    exact hKH _ (hrT C hC) x ((hrep C hC).2.symm ▸ hxC)
  have hLnwd : ∀ O : Set (ℝ × ℝ), IsOpen O → O ⊆ L → O = ∅ := by
    intro O hO hOL
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 (hOL hx)
    set y := rep C
    obtain ⟨⟨z, r⟩, hr, hzx⟩ := (hrep C hC).2.symm ▸ hxC
    obtain rfl : r = 0 := hr
    have hc : Continuous fun t : ℝ => (d y) (z, t) := by fun_prop
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (d y) (z, t) ∈ O ∧ 0 < t :=
      Filter.Eventually.and
        (mem_nhdsWithin_of_mem_nhds ((hc.continuousAt (x := 0)).preimage_mem_nhds
        (hO.mem_nhds (hzx.symm ▸ hx)))) self_mem_nhdsWithin
    obtain ⟨t, ht, ht0⟩ := hev.exists
    exact (ne_of_gt (show (0 : ℝ) < t from ht0))
      ((hdc y (hrT C hC) (z, t)).1 (hLH _ (hOL ht)))
  have hloc : ∀ x ∈ J, ∃ O : Set (ℝ × ℝ), IsOpen O ∧ x ∈ O ∧
      ∀ p ∈ O \ L, ∀ p' ∈ O \ L, Ψ p = Ψ p' := by
    intro x hx
    by_cases hxL : x ∈ L
    · obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 hxL
      set y := rep C
      have hev : ∀ᶠ x' in 𝓝 x, x' ∈ range (d y) ∧ ∀ C' ∈ Fc.erase C, side C' x' = side C' x := by
        refine Filter.Eventually.and ((hd y (hrT C hC)).isOpen_range.mem_nhds
          (image_subset_range _ _ ((hrep C hC).2.symm ▸ hxC))) ?_
        rw [Finset.eventually_all]
        exact fun C' hC' => hside C' (Finset.mem_of_mem_erase hC') x fun h =>
          Finset.ne_of_mem_erase hC' (huniq C' (Finset.mem_of_mem_erase hC') C hC x h hxC)
      obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 hev
      have key : ∀ p ∈ O \ L, Ψ p = sgn ((d y) (1, -1)) +
          ∑ C' ∈ Fc.erase C, wt C' * side C' x := by
        rintro p ⟨hpO, hpL⟩
        obtain ⟨⟨⟨z, r⟩, rfl⟩, hoth⟩ := hO p hpO
        have hr : r ≠ 0 := fun e => hpL (mem_iUnion₂.2 ⟨C, hC,
          (hrep C hC).2 ▸ ⟨(z, r), e, rfl⟩⟩)
        show sgn _ + ∑ C' ∈ Fc, wt C' * side C' _ = _
        rw [← Finset.add_sum_erase _ _ hC, Finset.sum_congr rfl fun C' hC' => by rw [hoth C' hC'],
          ← add_assoc]
        congr 1
        rcases hr.lt_or_gt with hr | hr
        · have hs : side C ((d y) (z, r)) = 0 := by
            simp only [side]
            rw [hfl y (hrT C hC) (z, r) hr]
            simp
          rw [hs, mul_zero, add_zero]
          exact hhalf y (hrT C hC) (univ ×ˢ Iio 0) (isPreconnected_univ.prod isPreconnected_Iio)
            (fun q hq => ne_of_lt hq.2) (z, r) ⟨trivial, hr⟩ (1, -1) ⟨trivial, by norm_num⟩
        · have hs : side C ((d y) (z, r)) = 1 := by
            simp only [side]
            rw [hfu y (hrT C hC) (z, r) hr]
            simp
          rw [hs, mul_one, hhalf y (hrT C hC) (univ ×ˢ Ioi 0)
            (isPreconnected_univ.prod isPreconnected_Ioi) (fun q hq => ne_of_gt hq.2) (z, r)
            ⟨trivial, hr⟩ (1, 1) ⟨trivial, by norm_num⟩]
          show _ + (_ - _) = _
          ring
      exact ⟨O, hOo, hxO, fun p hp p' hp' => (key p hp).trans (key p' hp').symm⟩
    · have hxH : H x ≠ c := fun e => hxL <| by
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov ⟨hx, e⟩)
        exact mem_iUnion₂.2 ⟨K y, hFc y hy, hKH' y (hFT hy) x hxy e⟩
      obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 ((hsgn x hxH).and
        ((Finset.eventually_all Fc).2 fun C hC => hside C hC x
          fun h => hxL (mem_iUnion₂.2 ⟨C, hC, h⟩)))
      have key : ∀ p ∈ O, Ψ p = Ψ x := fun p hp => by
        show sgn p + _ = sgn x + _
        rw [(hO p hp).1, Finset.sum_congr rfl fun C hC => by rw [(hO p hp).2 C hC]]
      exact ⟨O, hOo, hxO, fun p hp p' hp' => (key p hp.1).trans (key p' hp'.1).symm⟩
  have hJc : IsPreconnected J := isPreconnected_singleton.prod isPreconnected_Icc
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ J := ⟨rfl, by norm_num⟩
  have h01 : ((0 : ℝ), (1 : ℝ)) ∈ J := ⟨rfl, by norm_num⟩
  have heq := eq_on_preconnected_of_locally_constant hLnwd hJc Ψ hloc h00 h01
    (fun h => (hH0 _ rfl).ne (hLH _ h)) (fun h => (hH1 _ rfl).ne' (hLH _ h))
  -- the side functions agree at the two ends
  have hends : ∀ C ∈ Fc, side C (0, 0) = side C (0, 1) := by
    intro C hC
    have hesc : ∀ {r : Set ℝ}, (∀ a b, r ⊆ Icc a b → False) →
        ∀ K' : Set (ℝ × ℝ), IsCompact K' → ¬ ({0} : Set ℝ) ×ˢ r ⊆ K' := fun {r} hr K' hK' h => by
      obtain ⟨R, hR⟩ := (hK'.image continuous_snd).isBounded.subset_closedBall 0
      refine hr (-R) R fun t ht => ?_
      have := mem_closedBall_zero_iff.1 (hR ⟨(0, t), h ⟨rfl, ht⟩, rfl⟩)
      exact abs_le.1 this
    have hm := hKmid _ (hrT C hC)
    have := eq_of_escaping Complex.equivRealProdCLM.toHomeomorph (hKc _ (hrT C hC))
      (f := f (rep C)) (hf _ (hrT C hC))
      (C := ({0} : Set ℝ) ×ˢ Iic (0 : ℝ)) (C' := ({0} : Set ℝ) ×ˢ Ici (1 : ℝ))
      (isPreconnected_singleton.prod isPreconnected_Iic)
      (isPreconnected_singleton.prod isPreconnected_Ici)
      (Set.disjoint_left.2 fun p hp hpK => (hm p hpK).1.not_ge hp.2)
      (Set.disjoint_left.2 fun p hp hpK => (hm p hpK).2.not_ge hp.2)
      (hesc fun a b h => by
        have h' := h (show min a 0 - 1 ∈ Iic (0 : ℝ) by
          show min a 0 - 1 ≤ 0
          linarith [min_le_right a 0])
        linarith [h'.1, min_le_left a 0])
      (hesc fun a b h => by
        have h' := h (show max b 1 + 1 ∈ Ici (1 : ℝ) by
          show 1 ≤ max b 1 + 1
          linarith [le_max_right b 1])
        linarith [h'.2, le_max_left b 1])
      (z := ((0 : ℝ), (0 : ℝ))) (z' := ((0 : ℝ), (1 : ℝ))) ⟨rfl, self_mem_Iic⟩ ⟨rfl, self_mem_Ici⟩
    simp only [side, this]
  have hsum : ∀ C ∈ Fc, wt C * side C (0, 0) = wt C * side C (0, 1) := fun C hC => by
    rw [hends C hC]
  simp only [Ψ] at heq
  rw [Finset.sum_congr rfl hsum, add_left_inj] at heq
  simp only [sgn, if_neg (not_lt.2 (hH0 ((0 : ℝ), (0 : ℝ)) rfl).le),
    if_pos (hH1 ((0 : ℝ), (1 : ℝ)) rfl)] at heq
  exact zero_ne_one heq

end AnnulusLemma
