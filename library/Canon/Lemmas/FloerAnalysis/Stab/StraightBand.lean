/-
An annulus about a circle in which a crossing family of circles runs radially.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.Stab.CrossingGraph
import Canon.Lemmas.Manifold.Orientation.Transport
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Straight annuli

A smooth circle crossed transversally by a family of circles has an annulus of coordinates,
`W` with `e⁻¹ < ‖W‖ < e`, in which it is the unit circle and every circle of the family meets
the annulus in radial segments.  The coordinates are those of a band, sheared along the circle by
the graphs of the crossing circles.

## Main definitions and results

* `FloerAnalysis.Stab.bandMap`, `FloerAnalysis.Stab.annulus`: a band read on an annulus.
* `FloerAnalysis.Stab.exists_straightAnnulus`: the coordinates.
-/

open Set Filter Topology Function Metric HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Stab

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The annulus of coordinates of a band. -/
def annulus : Set ℂ := {W | Real.exp (-1) < ‖W‖ ∧ ‖W‖ < Real.exp 1}

/-- The annulus is open. -/
theorem isOpen_annulus : IsOpen annulus :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The annulus leaves out the origin, and the height there is less than one. -/
theorem abs_log_lt_of_mem_annulus {W : ℂ} (hW : W ∈ annulus) :
    W ≠ 0 ∧ |Real.log ‖W‖| < 1 := by
  have h0 : 0 < ‖W‖ := (Real.exp_pos _).trans hW.1
  exact ⟨norm_pos_iff.1 h0,
    abs_lt.2 ⟨(Real.lt_log_iff_exp_lt h0).2 hW.1, (Real.log_lt_iff_lt_exp h0).2 hW.2⟩⟩

/-- A band read on the punctured plane: the point `W` has the angle `-arg W` and the height
`log ‖W‖`. -/
def bandMap (G : ℝ × ℝ → S) (W : ℂ) : S := G (-W.arg, Real.log ‖W‖)

variable {G : ℝ × ℝ → S}

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- On an exponential the map is the band at the rotated exponent. -/
theorem bandMap_exp (hper : ∀ s t, G (s + 2 * π, t) = G (s, t)) (w : ℂ) :
    bandMap G (Complex.exp w) = G (-w.im, w.re) := by
  have hp : Periodic (fun s => G (s, w.re)) (2 * π) := fun s => hper s w.re
  have he : Circle.exp (-(Complex.exp w).arg) = Circle.exp (-w.im) := by
    rw [Circle.exp_neg, Circle.exp_neg]
    congr 1
    refine Circle.ext (mul_left_cancel₀ (Complex.exp_ne_zero (w.re : ℂ)) ?_)
    have h := Complex.norm_mul_exp_arg_mul_I (Complex.exp w)
    rw [Complex.norm_exp, Complex.ofReal_exp] at h
    rw [Circle.coe_exp, Circle.coe_exp, h, ← Complex.exp_add, Complex.re_add_im]
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 he
  rw [bandMap, Complex.norm_exp, Real.log_exp, hk]
  exact hp.int_mul k (-w.im)

/-- A band read on the annulus is smooth with injective differential where the band has. -/
theorem contMDiffAt_bandMap (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G)
    (hper : ∀ s t, G (s + 2 * π, t) = G (s, t))
    (hinj : ∀ p : ℝ × ℝ, |p.2| < 1 → Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p))
    {V : ℂ} (hV : V ∈ annulus) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (bandMap G) V ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (bandMap G) V) := by
  obtain ⟨hV0, hlog⟩ := abs_log_lt_of_mem_annulus hV
  set g : ℂ → ℂ := fun W => Complex.log V + Complex.log (W / V) with hg
  set κ : ℂ →L[ℝ] ℝ × ℝ := (-Complex.imCLM).prod Complex.reCLM with hκ
  have h1 : V / V ∈ Complex.slitPlane := by
    rw [div_self hV0]; exact Complex.one_mem_slitPlane
  have hev : bandMap G =ᶠ[𝓝 V] G ∘ κ ∘ g := by
    filter_upwards [(isOpen_compl_singleton (x := (0 : ℂ))).mem_nhds hV0] with W hW
    have hgW : Complex.exp (g W) = W := by
      rw [hg]
      simp only
      rw [Complex.exp_add, Complex.exp_log hV0, Complex.exp_log (div_ne_zero hW hV0),
        mul_div_cancel₀ _ hV0]
    rw [← hgW, bandMap_exp hper, hgW]
    rfl
  have hs : ContDiffAt ℝ ∞ g V := by
    have hl : ContDiffAt ℂ ∞ (fun W => Complex.log (W / V)) V :=
      (Complex.contDiffAt_log h1).comp (f := fun W : ℂ => W / V) V (contDiffAt_id.div_const V)
    exact (contDiffAt_const.add hl).restrict_scalars ℝ
  have hd : HasDerivAt g (1 / V) V := by
    simpa [hg, div_self hV0] using
      ((((hasDerivAt_id V).div_const V).clog h1).const_add (Complex.log V))
  have hκg : ContDiffAt ℝ ∞ (κ ∘ g) V := κ.contDiff.contDiffAt.comp V hs
  have hinjκ : Injective (fderiv ℝ (κ ∘ g) V) := by
    rw [(κ.hasFDerivAt.comp V (hd.hasFDerivAt.restrictScalars ℝ)).fderiv]
    have hκi : Injective κ := fun x y h => Complex.ext (congrArg Prod.snd h)
      (neg_injective (congrArg Prod.fst h))
    refine hκi.comp fun x y h => ?_
    change x * (1 / V) = y * (1 / V) at h
    exact mul_right_cancel₀ (one_div_ne_zero hV0) h
  have hpt : |((κ ∘ g) V).2| < 1 := by
    simpa [hκ, hg, div_self hV0, Complex.log_re] using hlog
  refine ⟨((hG _).comp V hκg.contMDiffAt).congr_of_eventuallyEq hev, ?_⟩
  rw [hev.mfderiv_eq, mfderiv_comp V (hG.mdifferentiableAt (by simp))
    (hκg.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  exact (hinj _ hpt).comp hinjκ

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- A band read on the annulus is injective when the band is injective up to the period. -/
theorem injOn_bandMap (hGinj : ∀ p q : ℝ × ℝ, |p.2| < 1 → |q.2| < 1 → G p = G q →
    p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * π)) : InjOn (bandMap G) annulus := by
  intro V hV W hW h
  obtain ⟨hV0, hV1⟩ := abs_log_lt_of_mem_annulus hV
  obtain ⟨hW0, hW1⟩ := abs_log_lt_of_mem_annulus hW
  obtain ⟨hh, k, hk⟩ := hGinj (-V.arg, _) (-W.arg, _) hV1 hW1 h
  refine Complex.ext_norm_arg
    (Real.log_injOn_pos (norm_pos_iff.2 hV0) (norm_pos_iff.2 hW0) hh) ?_
  have he : Circle.exp V.arg = Circle.exp W.arg :=
    Circle.exp_eq_exp.2 ⟨-k, by push_cast; simp only at hk; linarith⟩
  have := congrArg (fun u : Circle => (u : ℂ).arg) he
  simpa only [Circle.arg_exp (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)] using this

variable [RiemannSurface S] [CompactSpace S] {d : ℕ} {a b : Fin d → Circle → S}

omit [CompactSpace S] in
/-- Near a crossing with the band about a circle of `b`, the union of the circles of `a` is one
of them and is a graph over the height. -/
theorem exists_localGraph (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hna : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hnb : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ)) {j : Fin d}
    {θ₀ s₀ : ℝ} (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G)
    (hG0 : ∀ s, G (s, 0) = b j (Circle.exp (θ₀ + s)))
    (hGd : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (s₀, 0)))
    (hs₀ : G (s₀, 0) ∈ ⋃ k, range (a k)) :
    ∃ (k : Fin d) (f : ℝ → ℝ) (η : ℝ), ContDiff ℝ ∞ f ∧ f 0 = 0 ∧ 0 < η ∧
      ∀ s t : ℝ, |s - s₀| < η → |t| < η →
        (G (s, t) ∈ ⋃ l, range (a l) ↔ s = s₀ + f t) ∧
        (G (s, t) ∈ ⋃ l, range (a l) → G (s, t) ∈ range (a k)) := by
  obtain ⟨k, u, hu⟩ := mem_iUnion.1 hs₀
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  have hcross : a k (Circle.exp θ) = b j (Circle.exp (θ₀ + s₀)) := hu.trans (hG0 s₀)
  set U : Set S := (⋃ (l : Fin d) (_ : l ≠ k), range (a l))ᶜ with hUdef
  have hU : U ∈ 𝓝 (a k (Circle.exp θ)) := by
    refine ((Set.toFinite _).isClosed_biUnion fun l _ =>
      (isCompact_range (ha.continuous l)).isClosed).isOpen_compl.mem_nhds fun h => ?_
    obtain ⟨l, hl, hm⟩ := mem_iUnion₂.1 h
    exact Set.disjoint_left.1 (ha.disjoint hl) hm ⟨_, rfl⟩
  obtain ⟨r, σ, Ψ, -, -, -, -, hΨ, hΨU, -, -, hax⟩ :=
    exists_straightening_crossing (n := ⊤) (by simp) ha hb hab hna hnb hcross hU
  have he : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ Ψ.source := by
    refine (hΨ.contDiffOn_symm.contMDiffOn.comp
      ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ))).mono hΨ.source_subset) fun x hx =>
        mem_image_of_mem _ hx).congr fun x hx => ?_
    show Ψ x = Ψ _
    rw [(chartAt ℂ _).left_inv (hΨ.source_subset hx)]
  have he' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ.symm Ψ.target := by
    rw [hΨ.target_eq]
    refine ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ))).comp hΨ.contDiffOn.contMDiffOn fun w hw =>
      (chartAt ℂ _).map_source (hΨ.source_subset (Ψ.map_target (hΨ.target_eq ▸ hw)))).congr
        fun w hw => ?_
    show Ψ.symm w = _
    rw [Function.comp_apply, Function.comp_apply,
      (chartAt ℂ _).left_inv (hΨ.source_subset (Ψ.map_target (hΨ.target_eq ▸ hw)))]
  have hp : G (s₀, 0) ∈ Ψ.source := hu ▸ hΨ.mem_source
  obtain ⟨f, η, hf, hf0, hη, hfη⟩ := exists_crossingGraph hG hGd he he' hp
    (fun x hx => (hax x hx).1) hs₀
    (fun s hs => (hax _ hs).2.1 (mem_iUnion.2 ⟨j, _, (hG0 s).symm⟩))
  obtain ⟨η', hη', hsub⟩ := Metric.mem_nhds_iff.1
    ((Ψ.open_source.preimage hG.continuous).mem_nhds hp)
  refine ⟨k, f, min η η', hf, hf0, lt_min hη hη', fun s t hs ht =>
    ⟨hfη s t (hs.trans_le (min_le_left _ _)) (ht.trans_le (min_le_left _ _)), fun hm => ?_⟩⟩
  have hmem : G (s, t) ∈ U := hΨU (hsub (by
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
    exact ⟨hs.trans_le (min_le_right _ _), ht.trans_le (min_le_right _ _)⟩))
  obtain ⟨l, hl⟩ := mem_iUnion.1 hm
  by_contra hlk
  exact hmem (mem_iUnion₂.2 ⟨l, fun h => hlk (h ▸ hl), hl⟩)

/-- **Straight annuli.**  About a circle of one family, based at one of its points off the other
family and avoiding a closed set, there are smooth coordinates on an annulus in which the circle
is the unit circle and membership in each circle of the other family depends on the argument
alone. -/
theorem exists_straightAnnulus (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hna : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hnb : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ)) (j : Fin d)
    (θ₀ : ℝ) {K : Set S} (hK : IsClosed K) (hKb : Disjoint (range (b j)) K) :
    ∃ Γ : ℂ → S, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Γ annulus ∧
      (∀ W ∈ annulus, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Γ W)) ∧ InjOn Γ annulus ∧
      Γ 1 = b j (Circle.exp θ₀) ∧ Γ '' sphere 0 1 = range (b j) ∧ MapsTo Γ annulus Kᶜ ∧
      ∀ k W W', W ∈ annulus → W' ∈ annulus → W.arg = W'.arg →
        (Γ W ∈ range (a k) ↔ Γ W' ∈ range (a k)) := by
  classical
  set γ : ℝ → S := fun s => b j (Circle.exp (θ₀ + s)) with hγdef
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ :=
    (hnb j).comp (contDiff_const.add contDiff_id).contMDiff
  have hper : Periodic γ (2 * π) := fun s => by
    simp only [hγdef, ← add_assoc, Circle.periodic_exp (θ₀ + s)]
  have hne : ∀ s, curveVelocity γ s ≠ 0 := fun s => by
    have hlin : HasFDerivAt (fun u : ℝ => θ₀ + u) (ContinuousLinearMap.id ℝ ℝ) s :=
      (hasFDerivAt_id s).const_add θ₀
    have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ((fun θ => b j (Circle.exp θ)) ∘ fun u : ℝ => θ₀ + u) s
        (1 : ℝ) = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => b j (Circle.exp θ)) (θ₀ + s)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => θ₀ + u) s (1 : ℝ)) :=
      mfderiv_comp_apply s ((hnb j).mdifferentiableAt (by simp))
        hlin.hasMFDerivAt.mdifferentiableAt _
    rw [hlin.hasMFDerivAt.mfderiv] at h
    show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ s (1 : ℝ) ≠ (0 : ℂ)
    rw [show γ = (fun θ => b j (Circle.exp θ)) ∘ fun u : ℝ => θ₀ + u from rfl, h]
    exact (RegionIndex.curveVelocity_comp_exp (hb.contMDiff j) (θ₀ + s)).trans_ne
      (hb.velocity_ne_zero j _)
  have hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * π) := fun s t h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hb.injective j h)
    exact ⟨m, by linarith⟩
  obtain ⟨G, hG, hGper, hG0, hGloc, hGinj⟩ := exists_band hγ hper hne hinj hK.isOpen_compl
    fun s => Set.disjoint_left.1 hKb ⟨_, rfl⟩
  have hGd : ∀ p : ℝ × ℝ, |p.2| < 1 → Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p) :=
    fun p hp => (IsLocalDiffeomorphAt.bijective_mfderiv (hGloc p hp).2 (by simp)).1
  have hGperi : ∀ t s, ∀ n : ℤ, G (s + n * (2 * π), t) = G (s, t) := fun t s n => by
    have hp : Periodic (fun u => G (u, t)) (2 * π) := fun u => hGper u t
    exact hp.int_mul n s
  set 𝒜 : Set S := ⋃ k, range (a k) with h𝒜
  have h𝒜c : IsClosed 𝒜 :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (ha.continuous k)).isClosed
  -- the crossings over one period
  set T : Set ℝ := {s | s ∈ Icc 0 (2 * π) ∧ G (s, 0) ∈ 𝒜} with hT
  have hline : Continuous fun s : ℝ => G (s, (0 : ℝ)) :=
    hG.continuous.comp (continuous_id.prodMk continuous_const)
  have hloc : ∀ s₀ : T, ∃ (k : Fin d) (f : ℝ → ℝ) (η : ℝ), ContDiff ℝ ∞ f ∧ f 0 = 0 ∧ 0 < η ∧
      ∀ s t : ℝ, |s - s₀| < η → |t| < η → (G (s, t) ∈ 𝒜 ↔ s = s₀ + f t) ∧
        (G (s, t) ∈ 𝒜 → G (s, t) ∈ range (a k)) := fun s₀ =>
    exists_localGraph ha hb hab hna hnb hG hG0 (hGd _ (by simp)) s₀.2.2
  choose κ f η hf hf0 hη hfη using hloc
  have hTfin : T.Finite := by
    have hTc : IsCompact T := (isCompact_Icc.inter_right (h𝒜c.preimage hline))
    obtain ⟨F, hF⟩ := hTc.elim_finite_subcover (fun s₀ : T => ball (s₀ : ℝ) (η s₀))
      (fun _ => isOpen_ball) fun s hs => mem_iUnion.2 ⟨⟨s, hs⟩, mem_ball_self (hη _)⟩
    refine (F.finite_toSet.image Subtype.val).subset fun s hs => ?_
    obtain ⟨i, hi, hsi⟩ := mem_iUnion₂.1 (hF hs)
    refine ⟨i, hi, ?_⟩
    have := ((hfη i s 0 (by rwa [mem_ball, Real.dist_eq] at hsi)
      (by rw [abs_zero]; exact hη i)).1).1 hs.2
    rw [this, hf0, add_zero]
  set T₀ : Set ℝ := {s ∈ T | s < 2 * π} with hT₀
  have : Finite T₀ := (hTfin.subset (sep_subset _ _)).to_subtype
  obtain ⟨instT⟩ := nonempty_fintype T₀
  let ι : T₀ → T := fun i => ⟨i, i.2.1⟩
  have hrep : ∀ s, G (s, 0) ∈ 𝒜 → ∃ (i : T₀) (n : ℤ), s = i + n * (2 * π) := by
    intro s hs
    have hm := toIcoMod_mem_Ico Real.two_pi_pos 0 s
    rw [zero_add] at hm
    have e : s = toIcoMod Real.two_pi_pos 0 s + toIcoDiv Real.two_pi_pos 0 s * (2 * π) := by
      rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
    refine ⟨⟨_, ⟨Ico_subset_Icc_self hm, ?_⟩, hm.2⟩, _, e⟩
    rw [e, hGperi] at hs
    exact hs
  -- cut-offs that separate the crossings
  have hwin : ∀ᶠ c in 𝓝[<] (1 : ℝ), ∀ i l : T₀, i ≠ l → Real.cos ((i : ℝ) - l) ≤ c := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun l => ?_
    by_cases hil : i = l
    · exact Filter.Eventually.of_forall fun c h => absurd hil h
    refine ((eventually_ge_nhds ?_).filter_mono nhdsWithin_le_nhds).mono fun c hc _ => hc
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h => hil (Subtype.ext (sub_eq_zero.1
      ((Real.cos_eq_one_iff_of_lt_of_lt ?_ ?_).1 h)))
    · linarith [i.2.1.1.1, l.2.2]
    · linarith [l.2.1.1.1, i.2.2]
  obtain ⟨c₀, hc₀d, hc₀⟩ := (hwin.and eventually_mem_nhdsWithin).exists
  rw [mem_Iio] at hc₀
  set χ : T₀ → ℝ → ℝ := fun i s =>
    Real.smoothTransition (2 * (Real.cos (s - i) - c₀) / (1 - c₀)) with hχ
  have hχs : ∀ i, ContDiff ℝ ∞ (χ i) := fun i => Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul ((Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)).sub
      contDiff_const)).div_const _)
  have hχper : ∀ i, Periodic (χ i) (2 * π) := fun i s => by
    simp only [hχ, add_sub_right_comm s (2 * π), Real.cos_add_two_pi]
  have hχ1 : ∀ i : T₀, χ i i = 1 := fun i => Real.smoothTransition.one_of_one_le (by
    rw [sub_self, Real.cos_zero, le_div_iff₀ (by linarith)]; linarith)
  have hχ0 : ∀ i l : T₀, i ≠ l → χ l i = 0 := fun i l h =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith [hc₀d i l h]) (by linarith))
  -- the shear
  set u : ℝ × ℝ → ℝ := fun p => ∑ i : T₀, χ i p.1 * f (ι i) p.2 with hu
  have hus : ContDiff ℝ ∞ u := ContDiff.sum fun i _ =>
    ((hχs i).comp contDiff_fst).mul ((hf _).comp contDiff_snd)
  have hbound : ∀ i, ∃ B, ∀ s, |deriv (χ i) s| ≤ B := fun i => by
    have hp : Periodic (deriv (χ i)) (2 * π) := fun s => by
      rw [← deriv_comp_add_const, funext (hχper i)]
    obtain ⟨B, hB⟩ := ((hp.compact_of_continuous Real.two_pi_pos.ne'
      ((hχs i).continuous_deriv (by simp))).isBounded).exists_norm_le
    exact ⟨B, fun s => hB _ (mem_range_self s)⟩
  choose B hB using hbound
  obtain ⟨τ, hτ, hτ1, hτB, hτη, hτT⟩ : ∃ τ > 0, τ ≤ 1 ∧
      (∀ t, |t| < τ → ∑ i : T₀, B i * |f (ι i) t| < 1) ∧
      (∀ t, |t| < τ → ∀ i : T₀, |f (ι i) t| < η (ι i) ∧ |t| < η (ι i)) ∧
      ∀ t, |t| < τ → ∀ s, G (s, t) ∈ 𝒜 →
        ∃ (i : T₀) (n : ℤ), |s - n * (2 * π) - i| < η (ι i) ∧ |t| < η (ι i) := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∑ i : T₀, B i * |f (ι i) t| < 1 := by
      refine (continuous_finsetSum _ fun i _ =>
        continuous_const.mul (hf (ι i)).continuous.abs).continuousAt.eventually_lt
          continuousAt_const ?_
      simp [hf0]
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : T₀, |f (ι i) t| < η (ι i) ∧ |t| < η (ι i) :=
      Filter.eventually_all.2 fun i =>
        ((hf _).continuous.abs.continuousAt.eventually_lt continuousAt_const
          (by simpa [hf0] using hη _)).and
        (continuous_abs.continuousAt.eventually_lt continuousAt_const (by simpa using hη _))
    set N : Set (ℝ × ℝ) := {p | G p ∉ 𝒜} ∪ ⋃ (i : T₀) (n : ℤ),
      {p | |p.1 - n * (2 * π) - i| < η (ι i) ∧ |p.2| < η (ι i)} with hN
    have hNo : IsOpen N := (h𝒜c.isOpen_compl.preimage hG.continuous).union
      (isOpen_iUnion fun i => isOpen_iUnion fun n =>
        (isOpen_lt ((continuous_fst.sub continuous_const).sub continuous_const).abs
          continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const))
    have hsub : Icc 0 (2 * π) ×ˢ {(0 : ℝ)} ⊆ N := by
      rintro ⟨s, t⟩ ⟨-, rfl⟩
      by_cases hs : G (s, 0) ∈ 𝒜
      · obtain ⟨i, n, rfl⟩ := hrep s hs
        exact Or.inr (mem_iUnion₂.2 ⟨i, n, by simpa using hη (ι i), by simpa using hη (ι i)⟩)
      · exact Or.inl hs
    obtain ⟨V, V', -, hV', hIV, h0V, hVN⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton hNo hsub
    obtain ⟨τ, hτ, hτsub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (h1.and h2)
      (Filter.inter_mem (ball_mem_nhds (0 : ℝ) one_pos) (hV'.mem_nhds (h0V rfl))))
    have hmem : ∀ t, |t| < min τ 1 → t ∈ ball (0 : ℝ) τ := fun t ht => by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs]; exact ht.trans_le (min_le_left _ _)
    refine ⟨min τ 1, lt_min hτ one_pos, min_le_right _ _,
      fun t ht => (hτsub (hmem t ht)).1.1, fun t ht => (hτsub (hmem t ht)).1.2,
      fun t ht s hs => ?_⟩
    set m := toIcoDiv Real.two_pi_pos 0 s
    have hm := toIcoMod_mem_Ico Real.two_pi_pos 0 s
    rw [zero_add, toIcoMod, zsmul_eq_mul] at hm
    rcases hVN (mk_mem_prod (hIV (Ico_subset_Icc_self hm)) (hτsub (hmem t ht)).2.2) with h | h
    · refine absurd ?_ h
      rw [show s - m * (2 * π) = s + ((-m : ℤ) : ℝ) * (2 * π) by push_cast; ring, hGperi]
      exact hs
    · obtain ⟨i, n, hn⟩ := mem_iUnion₂.1 h
      refine ⟨i, m + n, ?_, hn.2⟩
      push_cast
      rw [add_mul, ← sub_sub]
      exact hn.1
  set sh : ℝ → ℝ → ℝ := fun t s => s + u (s, t) with hsh
  have hmono : ∀ t, |t| < τ → StrictMono (sh t) := by
    intro t ht
    have hd : ∀ s, HasDerivAt (sh t) (1 + ∑ i : T₀, deriv (χ i) s * f (ι i) t) s := fun s =>
      (hasDerivAt_id s).add (HasDerivAt.fun_sum fun i _ =>
        (((hχs i).differentiable (by simp) s).hasDerivAt).mul_const (f (ι i) t))
    refine strictMono_of_deriv_pos fun s => ?_
    rw [(hd s).deriv]
    have hle : |∑ i : T₀, deriv (χ i) s * f (ι i) t| ≤ ∑ i : T₀, B i * |f (ι i) t| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hB i s) (abs_nonneg _))
    have := abs_lt.1 (hle.trans_lt (hτB t ht))
    linarith [this.1]
  have huper : ∀ t s, ∀ n : ℤ, u (s + n * (2 * π), t) = u (s, t) := fun t s n =>
    Finset.sum_congr rfl fun i _ => by simp only [(hχper i).int_mul n s]
  have hshp : ∀ t s, ∀ n : ℤ, sh t (s + n * (2 * π)) = sh t s + n * (2 * π) := fun t s n => by
    simp only [hsh, huper t s n]
    ring
  have hshi : ∀ t (i : T₀) (n : ℤ), sh t (i + n * (2 * π)) = i + f (ι i) t + n * (2 * π) := by
    intro t i n
    rw [hshp]
    congr 1
    simp only [hsh, hu]
    rw [Finset.sum_eq_single i (fun l _ hl => by rw [hχ0 i l (Ne.symm hl), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), hχ1, one_mul]
  have hcrit : ∀ t, |t| < τ → ∀ s k, G (sh t s, t) ∈ range (a k) ↔
      ∃ (i : T₀) (n : ℤ), s = i + n * (2 * π) ∧ k = κ (ι i) := by
    intro t ht s k
    have key : ∀ i : T₀, G ((i : ℝ) + f (ι i) t, t) ∈ range (a (κ (ι i))) := fun i => by
      have h := hfη (ι i) ((i : ℝ) + f (ι i) t) t
        (by simpa [ι] using (hτη t ht i).1) (hτη t ht i).2
      exact h.2 (h.1.2 rfl)
    constructor
    · intro hk
      obtain ⟨i, n, hn, hnt⟩ := hτT t ht _ (mem_iUnion.2 ⟨k, hk⟩)
      have hG' : G (sh t s - n * (2 * π), t) = G (sh t s, t) := by
        rw [show sh t s - n * (2 * π) = sh t s + ((-n : ℤ) : ℝ) * (2 * π) by push_cast; ring,
          hGperi]
      have h := hfη (ι i) (sh t s - n * (2 * π)) t (by simpa [ι] using hn) hnt
      have hmem : G (sh t s - n * (2 * π), t) ∈ 𝒜 := hG'.symm ▸ mem_iUnion.2 ⟨k, hk⟩
      have heq : sh t s - n * (2 * π) = i + f (ι i) t := h.1.1 hmem
      have hs : s = i + n * (2 * π) := (hmono t ht).injective (by rw [hshi]; linarith)
      refine ⟨i, n, hs, ?_⟩
      by_contra hne
      exact Set.disjoint_left.1 (ha.disjoint hne) hk (hG' ▸ h.2 hmem)
    · rintro ⟨i, n, rfl, rfl⟩
      rw [hshi, hGperi]
      exact key i
  -- the sheared band
  set H : ℝ × ℝ → ℝ × ℝ := fun p => (sh (τ * p.2) p.1, τ * p.2) with hH
  have hHs : ContDiff ℝ ∞ H :=
    (contDiff_fst.add (hus.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))).prodMk
      (contDiff_const.mul contDiff_snd)
  have habs : ∀ p : ℝ × ℝ, |p.2| < 1 → |τ * p.2| < τ := fun p hp => by
    rw [abs_mul, abs_of_pos hτ]; exact mul_lt_of_lt_one_right hτ hp
  have hH2 : ∀ p : ℝ × ℝ, |p.2| < 1 → |(H p).2| < 1 := fun p hp => (habs p hp).trans_le hτ1
  have hHd : ∀ p : ℝ × ℝ, |p.2| < 1 → Injective (fderiv ℝ H p) := by
    rintro ⟨s, t⟩ hp
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hxy
    have hd := (hHs.differentiable (by simp) (s, t)).hasFDerivAt
    have hy : y = 0 := by
      have h2 : HasFDerivAt (fun p : ℝ × ℝ => τ * p.2)
          (τ • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) := by
        simpa using hasFDerivAt_snd.const_mul τ
      have := congrArg (fun M => M ((x, y) : ℝ × ℝ))
        (((hasFDerivAt_snd (p := H (s, t))).comp (s, t) hd).unique
          (f := fun p : ℝ × ℝ => τ * p.2) h2)
      simpa [hxy, hτ.ne'] using this
    subst hy
    have hline1 : HasFDerivAt (fun v : ℝ => (v, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
      hasFDerivAt_prodMk_left s t
    have h1 := (hasFDerivAt_fst.comp (s, t) hd).comp s hline1
    have hd1 : HasDerivAt (sh (τ * t)) (1 + ∑ i : T₀, deriv (χ i) s * f (ι i) (τ * t)) s :=
      (hasDerivAt_id s).add (HasDerivAt.fun_sum fun i _ =>
        (((hχs i).differentiable (by simp) s).hasDerivAt).mul_const (f (ι i) (τ * t)))
    have hu1 := congrArg (fun M => M x) (h1.unique hd1.hasFDerivAt)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, hxy,
      ContinuousLinearMap.toSpanSingleton_apply, map_zero, smul_eq_mul] at hu1
    have hpos : 0 < 1 + ∑ i : T₀, deriv (χ i) s * f (ι i) (τ * t) := by
      have hle : |∑ i : T₀, deriv (χ i) s * f (ι i) (τ * t)| ≤
          ∑ i : T₀, B i * |f (ι i) (τ * t)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hB i s) (abs_nonneg _))
      linarith [(abs_lt.1 (hle.trans_lt (hτB _ (habs (s, t) hp)))).1]
    rcases mul_eq_zero.1 hu1.symm with h | h
    · rw [h]; rfl
    · exact absurd h hpos.ne'
  have hper' : ∀ s t, (G ∘ H) (s + 2 * π, t) = (G ∘ H) (s, t) := fun s t => by
    have h := hshp (τ * t) s 1
    simp only [Int.cast_one, one_mul] at h
    simp only [Function.comp_apply, hH, h, hGper]
  have hGH : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (G ∘ H) := hG.comp hHs.contMDiff
  have hd' : ∀ p : ℝ × ℝ, |p.2| < 1 →
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (G ∘ H) p) := fun p hp => by
    rw [mfderiv_comp p (hG.mdifferentiableAt (by simp))
      (hHs.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (hGd _ (hH2 p hp)).comp (hHd p hp)
  have hinj' : ∀ p q : ℝ × ℝ, |p.2| < 1 → |q.2| < 1 → (G ∘ H) p = (G ∘ H) q →
      p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * π) := fun p q hp hq h => by
    obtain ⟨h2, k, hk⟩ := hGinj _ _ (hH2 p hp) (hH2 q hq) h
    have h2' : p.2 = q.2 := mul_left_cancel₀ hτ.ne' h2
    refine ⟨h2', k, ?_⟩
    have : p.1 = q.1 + k * (2 * π) := (hmono _ (habs p hp)).injective (by
      rw [hshp]
      simp only [hH, h2'] at hk ⊢
      linarith)
    linarith
  have hu0 : ∀ s, u (s, 0) = 0 := fun s => Finset.sum_eq_zero fun i _ => by simp [hf0]
  have hcore : ∀ s, G (H (s, 0)) = γ s := fun s => by simp [hH, hsh, hu0, hG0]
  refine ⟨bandMap (G ∘ H),
    fun W hW => (contMDiffAt_bandMap hGH hper' hd' hW).1.contMDiffWithinAt,
    fun W hW => (contMDiffAt_bandMap hGH hper' hd' hW).2, injOn_bandMap hinj', ?_, ?_, ?_, ?_⟩
  · have h := bandMap_exp hper' 0
    rw [Complex.exp_zero] at h
    simp [h, hcore, hγdef]
  · ext x
    constructor
    · rintro ⟨W, hW, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hW
      exact ⟨_, (by rw [bandMap, hW, Real.log_one]; exact hcore _ : bandMap (G ∘ H) W = γ _).symm⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective v
      refine ⟨Complex.exp (((-(θ - θ₀) : ℝ) : ℂ) * Complex.I), by simp [Complex.norm_exp], ?_⟩
      rw [bandMap_exp hper']
      simp [hcore, hγdef]
  · exact fun W hW => (hGloc _ (hH2 _ (abs_log_lt_of_mem_annulus hW).2)).1
  · intro k W W' hW hW' harg
    show G (sh (τ * Real.log ‖W‖) (-W.arg), τ * Real.log ‖W‖) ∈ range (a k) ↔
      G (sh (τ * Real.log ‖W'‖) (-W'.arg), τ * Real.log ‖W'‖) ∈ range (a k)
    rw [hcrit (τ * Real.log ‖W‖) (habs (-W.arg, _) (abs_log_lt_of_mem_annulus hW).2),
      hcrit (τ * Real.log ‖W'‖) (habs (-W'.arg, _) (abs_log_lt_of_mem_annulus hW').2), harg]

end FloerAnalysis.Stab

end
