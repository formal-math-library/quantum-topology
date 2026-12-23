import Canon.Lemmas.CassonGordon.Filling.Direction
import Canon.Topology.BranchedCover.BranchingIndex
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# The direction of a root near a branch line

Let `g` vanish on the line `W = 0` of `ℝ × ℂ` with derivative injective across it, and let `ξ` be
a continuous `n`-th root of `(Z, t) ↦ g (t, Z ^ n)` on the cylinder that tells the `n` sheets
apart.  In polar coordinates about the axis the direction of `ξ` has a limit at radius zero, and
the limit is an injective function of the direction.

## Main results

* `CassonGordon.tendsto_inv_smul_of_hasStrictFDerivAt`: difference quotients across a zero line.
* `CassonGordon.exists_injective_tendsto_circleArg`: the limit of the direction.
-/

open Set Filter Metric Topology Complex

noncomputable section

namespace CassonGordon

/-- Near a zero line the quotient of a value by the distance from the line tends to the value of
the derivative. -/
theorem tendsto_inv_smul_of_hasStrictFDerivAt {E V W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {F : E × V → W} {L : E × V →L[ℝ] W} {e₀ : E}
    (hF : HasStrictFDerivAt F L (e₀, 0)) (h0 : ∀ᶠ e in 𝓝 e₀, F (e, 0) = 0) (a : V) :
    Tendsto (fun q : ℝ × E × V => q.1⁻¹ • F (q.2.1, q.1 • q.2.2)) (𝓝[>] 0 ×ˢ 𝓝 (e₀, a))
      (𝓝 (L (0, a))) := by
  set l : Filter (ℝ × E × V) := 𝓝[>] 0 ×ˢ 𝓝 (e₀, a)
  have hle : l ≤ 𝓝 (0, e₀, a) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mono nhdsWithin_le_nhds le_rfl
  have hm : Tendsto (fun q : ℝ × E × V => ((q.2.1, q.1 • q.2.2), (q.2.1, (0 : V)))) l
      (𝓝 ((e₀, (0 : V)), (e₀, (0 : V)))) := by
    have hc : Continuous fun q : ℝ × E × V => ((q.2.1, q.1 • q.2.2), (q.2.1, (0 : V))) := by
      fun_prop
    simpa using (hc.tendsto (0, e₀, a)).mono_left hle
  have h0' : ∀ᶠ q in l, F (q.2.1, 0) = 0 :=
    (((continuous_fst.comp continuous_snd).tendsto (0, e₀, a)).mono_left hle).eventually h0
  have hpos : ∀ᶠ q in l, 0 < q.1 :=
    tendsto_fst.eventually eventually_mem_nhdsWithin
  have hnum : Tendsto (fun q : ℝ × E × V => q.1⁻¹ • F (q.2.1, q.1 • q.2.2) - L (0, q.2.2)) l
      (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hb : ∀ᶠ q in l, ‖q.2.2‖ < ‖a‖ + 1 :=
      ((((continuous_snd.comp continuous_snd).norm).tendsto (0, e₀, a)).mono_left hle).eventually
        (eventually_lt_nhds (lt_add_one ‖a‖))
    have hδ : 0 < ε / (‖a‖ + 1) := by positivity
    filter_upwards [hm.eventually (hF.isLittleO.def hδ), h0', hpos, hb] with q hq hq0 hq1 hq2
    have e : (q.2.1, q.1 • q.2.2) - (q.2.1, (0 : V)) = q.1 • ((0 : E), q.2.2) := by simp
    simp only [e, hq0, sub_zero, map_smul] at hq
    rw [norm_smul, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _),
      Real.norm_of_nonneg hq1.le] at hq
    rw [dist_zero_right,
      show q.1⁻¹ • F (q.2.1, q.1 • q.2.2) - L (0, q.2.2) =
        q.1⁻¹ • (F (q.2.1, q.1 • q.2.2) - q.1 • L (0, q.2.2)) by
          rw [smul_sub, inv_smul_smul₀ hq1.ne'],
      norm_smul, norm_inv, Real.norm_of_nonneg hq1.le]
    calc q.1⁻¹ * ‖F (q.2.1, q.1 • q.2.2) - q.1 • L (0, q.2.2)‖
        ≤ q.1⁻¹ * (ε / (‖a‖ + 1) * (q.1 * ‖q.2.2‖)) :=
          mul_le_mul_of_nonneg_left hq (inv_nonneg.2 hq1.le)
      _ = ε / (‖a‖ + 1) * ‖q.2.2‖ := by field_simp
      _ < ε / (‖a‖ + 1) * (‖a‖ + 1) := mul_lt_mul_of_pos_left hq2 hδ
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hL : Tendsto (fun q : ℝ × E × V => L (0, q.2.2)) l (𝓝 (L (0, a))) :=
    ((L.continuous.comp (continuous_const.prodMk (continuous_snd.comp continuous_snd))).tendsto
      (0, e₀, a)).mono_left hle
  simpa using hnum.add hL

/-- A positive factor does not change the direction. -/
theorem circleArg_smul {r : ℝ} (hr : 0 < r) (w : ℂ) : circleArg (r • w) = circleArg w := by
  rw [real_smul, circleArg_ofReal_mul hr]

/-- The points of the circle of order dividing `n` are finite in number. -/
theorem finite_circle_pow_eq_one {n : ℕ} (hn : n ≠ 0) : {w : Circle | w ^ n = 1}.Finite := by
  refine Set.Finite.of_finite_image ?_ Circle.coe_injective.injOn
  refine (Polynomial.nthRootsFinset n (1 : ℂ)).finite_toSet.subset ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset hn.bot_lt, ← Circle.coe_pow, hw,
    Circle.coe_one]

/-- A continuous function on a preconnected set with values among the roots of unity is
constant. -/
theorem eq_of_isPreconnected_of_pow_eq_one {X : Type*} [TopologicalSpace X] {n : ℕ} (hn : n ≠ 0)
    {s : Set X} (hs : IsPreconnected s) {f : X → Circle} (hf : ContinuousOn f s)
    (hpow : ∀ x ∈ s, f x ^ n = 1) {x y : X} (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  exact hs.constant_of_mapsTo (finite_circle_pow_eq_one hn).isDiscrete hf (fun _ h => hpow _ h)
    hx hy

/-- An `n`-th root of the points of the circle, continuous off the antipode of `p`. -/
def rootNear (n : ℕ) (p a : Circle) (b : Circle) : Circle :=
  a * Circle.exp (arg ((b / p : Circle) : ℂ) / n)

/-- It is a root. -/
theorem rootNear_pow {n : ℕ} (hn : n ≠ 0) {p a : Circle} (ha : a ^ n = p) (b : Circle) :
    rootNear n p a b ^ n = b := by
  rw [rootNear, mul_pow, ha, ← Circle.exp_natCast_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn), Circle.exp_arg, mul_div_cancel]

/-- It is continuous at `p`. -/
theorem continuousAt_rootNear (n : ℕ) {p a b : Circle}
    (hb : ((b / p : Circle) : ℂ) ∈ slitPlane) : ContinuousAt (rootNear n p a) b := by
  have h1 : ContinuousAt (fun b : Circle => ((b / p : Circle) : ℂ)) b :=
    (continuous_subtype_val.comp (continuous_id.div' continuous_const)).continuousAt
  exact continuousAt_const.mul (Circle.exp.continuous.continuousAt.comp
    ((ContinuousAt.comp (g := arg) (f := fun b : Circle => ((b / p : Circle) : ℂ))
      (continuousAt_arg hb) h1).div_const _))

/-- Polar coordinates of the punctured cylinder. -/
abbrev polarCylinder : Set (ℝ × Circle × ℝ) := Ioo (0 : ℝ) 1 ×ˢ univ ×ˢ Ioo (-1) 1

/-- The point with given polar coordinates. -/
theorem polarCylinder_mem {q : ℝ × Circle × ℝ} (hq : q ∈ polarCylinder) :
    (q.1 • (q.2.1 : ℂ), q.2.2) ∈ branchingCylinder ∧ q.1 • (q.2.1 : ℂ) ≠ 0 :=
  ⟨⟨mem_ball_zero_iff.2 (by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hq.1.1.le]; exact hq.1.2),
    mem_ball_zero_iff.2 (abs_lt.2 hq.2.2)⟩, smul_ne_zero hq.1.1.ne' (Circle.coe_ne_zero _)⟩

variable {n : ℕ} {ξ : ℂ × ℝ → ℂ} {g : ℝ × ℂ → ℂ}

/-- The direction of the root is continuous in polar coordinates. -/
theorem continuousOn_circleArg_polar (hξc : ContinuousOn ξ branchingCylinder)
    (hξ0 : ∀ q ∈ branchingCylinder, q.1 ≠ 0 → ξ q ≠ 0) :
    ContinuousOn (fun q : ℝ × Circle × ℝ => circleArg (ξ (q.1 • (q.2.1 : ℂ), q.2.2)))
      polarCylinder := by
  intro q hq
  have hc : Continuous fun q : ℝ × Circle × ℝ => (q.1 • (q.2.1 : ℂ), q.2.2) := by fun_prop
  exact ContinuousAt.comp_continuousWithinAt (g := circleArg)
      (f := fun q : ℝ × Circle × ℝ => ξ (q.1 • (q.2.1 : ℂ), q.2.2))
      (continuousAt_circleArg (hξ0 _ (polarCylinder_mem hq).1 (polarCylinder_mem hq).2))
      (ContinuousWithinAt.comp (g := ξ) (f := fun q : ℝ × Circle × ℝ =>
        (q.1 • (q.2.1 : ℂ), q.2.2)) (hξc _ (polarCylinder_mem hq).1) hc.continuousWithinAt
        fun q hq => (polarCylinder_mem hq).1)

/-- **The limit of the direction of the root.** -/
theorem exists_injective_tendsto_circleArg (hn : n ≠ 0) {L : ℝ × ℂ →L[ℝ] ℂ}
    (hg : HasStrictFDerivAt g L ((0 : ℝ), (0 : ℂ)))
    (hg0 : ∀ᶠ t in 𝓝 (0 : ℝ), g (t, 0) = 0)
    (hL : Function.Injective fun W : ℂ => L ((0 : ℝ), W))
    (hξc : ContinuousOn ξ branchingCylinder)
    (hξ0 : ∀ q ∈ branchingCylinder, q.1 ≠ 0 → ξ q ≠ 0)
    (hξ : ∀ q ∈ branchingCylinder, ξ q ^ n = g (q.2, q.1 ^ n))
    (hsep : ∀ q ∈ branchingCylinder, ∀ q' ∈ branchingCylinder,
      q.1 ^ n = q'.1 ^ n → q.2 = q'.2 → ξ q = ξ q' → q = q') :
    ∃ Φ : Circle → Circle, Function.Injective Φ ∧ ∀ a,
      Tendsto (fun q : ℝ × Circle × ℝ => circleArg (ξ (q.1 • (q.2.1 : ℂ), q.2.2)))
        (𝓝[>] 0 ×ˢ 𝓝 (a, (0 : ℝ))) (𝓝 (Φ a)) := by
  set f : ℝ × Circle × ℝ → Circle := fun q => circleArg (ξ (q.1 • (q.2.1 : ℂ), q.2.2))
  set G : ℝ × Circle × ℝ → Circle := fun q =>
    circleArg (g (q.2.2, (q.1 • (q.2.1 : ℂ)) ^ n))
  have hfc : ContinuousOn f polarCylinder := continuousOn_circleArg_polar hξc hξ0
  have hfG : ∀ q ∈ polarCylinder, f q ^ n = G q := fun q hq => by
    simp only [f, G, ← hξ _ (polarCylinder_mem hq).1]
    rw [← zpow_natCast, ← circleArg_zpow (hξ0 _ (polarCylinder_mem hq).1 (polarCylinder_mem hq).2),
      zpow_natCast]
  have hne : ∀ a : Circle, L ((0 : ℝ), (a : ℂ) ^ n) ≠ 0 := fun a h =>
    pow_ne_zero n (Circle.coe_ne_zero a) (hL (h.trans (map_zero L).symm))
  have hG : ∀ a : Circle, Tendsto G (𝓝[>] 0 ×ˢ 𝓝 (a, (0 : ℝ)))
      (𝓝 (circleArg (L (0, (a : ℂ) ^ n)))) := by
    intro a
    have hm : Tendsto (fun q : ℝ × Circle × ℝ => (q.1 ^ n, q.2.2, (q.2.1 : ℂ) ^ n))
        (𝓝[>] 0 ×ˢ 𝓝 (a, (0 : ℝ))) (𝓝[>] 0 ×ˢ 𝓝 ((0 : ℝ), (a : ℂ) ^ n)) := by
      refine Tendsto.prodMk ?_ ?_
      · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h := ((continuous_pow n).tendsto (0 : ℝ)).comp
            ((tendsto_nhdsWithin_iff.1 (tendsto_fst (f := 𝓝[>] (0 : ℝ))
              (g := 𝓝 (a, (0 : ℝ))))).1)
          rw [zero_pow hn] at h
          exact h
        · filter_upwards [tendsto_fst.eventually eventually_mem_nhdsWithin] with q hq
          exact pow_pos (mem_Ioi.1 hq) n
      · exact ((continuous_snd.prodMk ((continuous_subtype_val.comp continuous_fst).pow n)).tendsto
          (a, (0 : ℝ))).comp tendsto_snd
    refine ((continuousAt_circleArg (hne a)).tendsto.comp
      ((tendsto_inv_smul_of_hasStrictFDerivAt hg hg0 _).comp hm)).congr' ?_
    filter_upwards [tendsto_fst.eventually eventually_mem_nhdsWithin] with q hq
    simp only [Function.comp_apply, G, smul_pow]
    exact circleArg_smul (inv_pos.2 (pow_pos (mem_Ioi.1 hq) n)) _
  -- near a direction the root is a constant multiple of a local root
  have hex : ∀ a : Circle, ∃ b : Circle, b ^ n = circleArg (L (0, (a : ℂ) ^ n)) ∧
      Tendsto f (𝓝[>] 0 ×ˢ 𝓝 (a, (0 : ℝ))) (𝓝 b) := by
    intro a
    set p := circleArg (L (0, (a : ℂ) ^ n))
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Circle, a₀ ^ n = p :=
      ⟨rootNear n 1 1 p, rootNear_pow hn (one_pow n) p⟩
    have hp : ((p / p : Circle) : ℂ) ∈ slitPlane := by simp
    have hcont := continuousAt_rootNear n (a := a₀) hp
    have hsl : ∀ᶠ q in 𝓝[>] 0 ×ˢ 𝓝 (a, (0 : ℝ)), ((G q / p : Circle) : ℂ) ∈ slitPlane :=
      (((show Continuous fun b : Circle => ((b / p : Circle) : ℂ) from
        continuous_subtype_val.comp (continuous_id.div' continuous_const)).tendsto p).comp
        (hG a)).eventually (isOpen_slitPlane.mem_nhds hp)
    obtain ⟨S, hS, T, hT, hST⟩ := mem_prod_iff.1 hsl
    obtain ⟨ε, hε, hεS⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hS
    obtain ⟨T₁, hT₁, T₂, hT₂, hTT⟩ := mem_nhds_prod_iff.1 hT
    obtain ⟨δ, hδ, hδT⟩ := Metric.mem_nhds_iff.1 hT₂
    obtain ⟨η, hη, hηT⟩ : ∃ η > 0, ∀ θ : ℝ, |θ| < η → a * Circle.exp θ ∈ T₁ := by
      have hc : ContinuousAt (fun θ : ℝ => a * Circle.exp θ) 0 := by fun_prop
      obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1
        (hc.eventually_mem (by simpa using hT₁))
      exact ⟨η, hη, fun θ hθ => h (by simpa using hθ)⟩
    set C : Set (ℝ × Circle × ℝ) :=
      Ioo 0 (min ε 1) ×ˢ ((fun θ : ℝ => a * Circle.exp θ) '' Ioo (-η) η) ×ˢ
        Ioo (-min δ 1) (min δ 1)
    have hC : IsPreconnected C := isPreconnected_Ioo.prod
      ((isPreconnected_Ioo.image _ (by fun_prop)).prod isPreconnected_Ioo)
    have hCmem : C ∈ 𝓝[>] 0 ×ˢ 𝓝 (a, (0 : ℝ)) := by
      refine prod_mem_prod (Ioo_mem_nhdsGT (lt_min hε one_pos)) (prod_mem_nhds ?_
        (Ioo_mem_nhds (neg_lt_zero.2 (lt_min hδ one_pos)) (lt_min hδ one_pos)))
      have ho : IsOpenMap fun θ : ℝ => a * Circle.exp θ :=
        (Homeomorph.mulLeft a).isOpenMap.comp Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
      exact mem_of_superset ((ho _ isOpen_Ioo).mem_nhds
        ⟨0, ⟨neg_lt_zero.2 hη, hη⟩, by simp⟩) Subset.rfl
    have hCD : C ⊆ polarCylinder := fun q hq =>
      ⟨⟨hq.1.1, hq.1.2.trans_le (min_le_right _ _)⟩, mem_univ _,
        ⟨(neg_le_neg (min_le_right _ _)).trans_lt hq.2.2.1,
          hq.2.2.2.trans_le (min_le_right _ _)⟩⟩
    have hCs : ∀ q ∈ C, ((G q / p : Circle) : ℂ) ∈ slitPlane := by
      rintro ⟨c, u, t⟩ ⟨hc, ⟨θ, hθ, rfl⟩, ht⟩
      exact hST ⟨hεS ⟨hc.1, hc.2.trans_le (min_le_left _ _)⟩,
        hTT ⟨hηT θ (abs_lt.2 hθ), hδT (by
          rw [Metric.mem_ball, Real.dist_0_eq_abs]
          exact (abs_lt.2 ht).trans_le (min_le_left _ _))⟩⟩
    have hω : ContinuousOn (fun q => f q / rootNear n p a₀ (G q)) C := by
      have hGc : ContinuousOn G C := (((hfc.mono hCD).pow n).congr fun q hq =>
        (hfG q (hCD hq)).symm)
      exact (hfc.mono hCD).div' fun q hq =>
        (continuousAt_rootNear n (hCs q hq)).comp_continuousWithinAt (hGc q hq)
    have hω1 : ∀ q ∈ C, (f q / rootNear n p a₀ (G q)) ^ n = 1 := fun q hq => by
      rw [div_pow, rootNear_pow hn ha₀, hfG q (hCD hq), div_self']
    obtain ⟨q₀, hq₀⟩ := Filter.nonempty_of_mem hCmem
    refine ⟨f q₀ / rootNear n p a₀ (G q₀) * rootNear n p a₀ p, ?_, ?_⟩
    · rw [mul_pow, hω1 q₀ hq₀, one_mul, rootNear_pow hn ha₀]
    · refine ((hcont.tendsto.comp (hG a)).const_mul (f q₀ / rootNear n p a₀ (G q₀))).congr' ?_
      filter_upwards [hCmem] with q hq
      rw [eq_of_isPreconnected_of_pow_eq_one hn hC hω hω1 hq₀ hq, Function.comp_apply,
        div_mul_cancel]
  choose Φ hΦn hΦ using hex
  refine ⟨Φ, fun a b hab => ?_, hΦ⟩
  have hab' : (a : ℂ) ^ n = (b : ℂ) ^ n := by
    have h := congrArg (fun w : Circle => w ^ n) hab
    simp only [hΦn] at h
    have hr : 0 < ‖L ((0 : ℝ), (a : ℂ) ^ n)‖ / ‖L ((0 : ℝ), (b : ℂ) ^ n)‖ :=
      div_pos (norm_pos_iff.2 (hne a)) (norm_pos_iff.2 (hne b))
    have e : L ((0 : ℝ), (a : ℂ) ^ n) =
        L ((0 : ℝ), (‖L ((0 : ℝ), (a : ℂ) ^ n)‖ / ‖L ((0 : ℝ), (b : ℂ) ^ n)‖) • (b : ℂ) ^ n) := by
      rw [← Prod.smul_zero_mk, map_smul, real_smul, ofReal_div]
      conv_lhs => rw [← norm_mul_circleArg (L ((0 : ℝ), (a : ℂ) ^ n)), h,
        coe_circleArg (hne b)]
      ring
    have e' := hL e
    have e'' := congrArg norm e'
    rw [norm_smul, norm_pow, norm_pow, Circle.norm_coe, Circle.norm_coe, one_pow, mul_one,
      Real.norm_of_nonneg hr.le] at e''
    rwa [← e'', one_smul] at e'
  -- the other directions over the same one are the other sheets
  set ζ := b / a
  have hζ : ζ ^ n = 1 := by
    rw [div_pow, show b ^ n = a ^ n from Circle.coe_injective (by simpa using hab'.symm), div_self']
  by_contra hne1
  have hmem : ∀ q : ℝ × Circle × ℝ, q ∈ polarCylinder → (q.1, ζ * q.2.1, q.2.2) ∈ polarCylinder :=
    fun q hq => ⟨hq.1, mem_univ _, hq.2.2⟩
  have hrc : Continuous fun q : ℝ × Circle × ℝ => (q.1, ζ * q.2.1, q.2.2) := by fun_prop
  have hw : ContinuousOn (fun q => f (q.1, ζ * q.2.1, q.2.2) / f q) polarCylinder :=
    ((hfc.comp hrc.continuousOn hmem)).div' hfc
  have hw1 : ∀ q ∈ polarCylinder, (f (q.1, ζ * q.2.1, q.2.2) / f q) ^ n = 1 := fun q hq => by
    rw [div_pow, hfG _ (hmem q hq), hfG q hq]
    simp [G, mul_pow, ← Circle.coe_pow, hζ]
  have hD : IsPreconnected polarCylinder := isPreconnected_Ioo.prod
    (isPreconnected_univ.prod isPreconnected_Ioo)
  set q₁ : ℝ × Circle × ℝ := (2⁻¹, 1, 0) with hq₁
  have hq₁D : q₁ ∈ polarCylinder := ⟨by norm_num [hq₁], mem_univ _, by norm_num [hq₁]⟩
  -- the multiplier is not one
  have hw2 : f (q₁.1, ζ * q₁.2.1, q₁.2.2) / f q₁ ≠ 1 := fun h => by
    rw [div_eq_one] at h
    obtain ⟨hm, hm0⟩ := polarCylinder_mem hq₁D
    obtain ⟨hm', hm0'⟩ := polarCylinder_mem (hmem q₁ hq₁D)
    have hp : ((q₁.1 • ((ζ * q₁.2.1 : Circle) : ℂ))) ^ n = (q₁.1 • (q₁.2.1 : ℂ)) ^ n := by
      simp [mul_pow, ← Circle.coe_pow, hζ]
    have hnorm : ‖ξ (q₁.1 • ((ζ * q₁.2.1 : Circle) : ℂ), q₁.2.2)‖ =
        ‖ξ (q₁.1 • (q₁.2.1 : ℂ), q₁.2.2)‖ := by
      refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn).1 ?_
      simp only [← norm_pow]
      rw [hξ _ hm', hξ _ hm, hp]
    have heq := hsep _ hm' _ hm hp rfl (by
      rw [← norm_mul_circleArg (ξ _), hnorm, show circleArg (ξ _) = _ from h]
      exact norm_mul_circleArg _)
    have h1 := smul_right_injective ℂ (show (2⁻¹ : ℝ) ≠ 0 by norm_num) (Prod.ext_iff.1 heq).1
    exact hne1 (div_eq_one.1 ((mul_eq_right (M := Circle)).1 (Circle.coe_injective h1))).symm
  -- compare the limits
  have hlim : Tendsto (fun q : ℝ × Circle × ℝ => f (q.1, ζ * q.2.1, q.2.2))
      (𝓝[>] 0 ×ˢ 𝓝 (a, (0 : ℝ))) (𝓝 (Φ b)) := by
    refine (hΦ b).comp (tendsto_fst.prodMk ?_)
    have hc : Continuous fun q : Circle × ℝ => (ζ * q.1, q.2) := by fun_prop
    have h := (hc.tendsto (a, 0)).comp (tendsto_snd (f := 𝓝[>] (0 : ℝ)))
    rwa [show ζ * a = b from div_mul_cancel b a] at h
  have hev : ∀ᶠ q in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 (a, (0 : ℝ)), q ∈ polarCylinder :=
    prod_mem_prod (Ioo_mem_nhdsGT one_pos)
      (prod_mem_nhds univ_mem (Ioo_mem_nhds (by norm_num) one_pos))
  have h2 := (hlim.div' (hΦ a)).congr' (f₂ := fun _ => f (q₁.1, ζ * q₁.2.1, q₁.2.2) / f q₁)
    (hev.mono fun q hq => eq_of_isPreconnected_of_pow_eq_one hn hD hw hw1 hq hq₁D)
  rw [hab, div_self'] at h2
  exact hw2 (tendsto_const_nhds_iff.1 h2)

end CassonGordon
