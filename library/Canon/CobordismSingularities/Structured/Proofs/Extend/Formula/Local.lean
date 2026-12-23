import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.Member
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Band
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Segment

/-!
# The formulas of a stage in finitely many coordinates

At the points of a band the value of the approximation is a smooth map of finitely many
coordinates, so along every vector of the band it and its retraction are differentiable,
coordinate by coordinate.

## Main results

* `CobordismSingularities.Extend.contDiff_squashCoord`: squashing is smooth.
* `CobordismSingularities.Extend.IsStage.exists_approxValue_local`: the smooth maps.
* `CobordismSingularities.Extend.IsStage.eventually_approx_mem`,
  `IsStage.differentiableAt_retract_approxValue`: the retracted values.
-/

open Filter Function HigherBord Set Topology
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k} {i : Fin k}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {W : ℝ} {τ A C : (Fin (l + 1) → ℝ) → ℝ}
  {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
  {p : X.toStructured.Tuple m K l} {j : Fin ((i : ℕ) + 1)} {β : Fin m}
  {q : FamilyVector n l × PointVector}

/-- Squashing is smooth. -/
theorem contDiff_squashCoord (hW : 0 < W) : ContDiff ℝ ∞ (squashCoord W) := by
  refine contDiff_iff_contDiffAt.2 fun a => ?_
  by_cases ha : a = 0
  · subst ha
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (eventually_of_mem (Metric.ball_mem_nhds 0 (half_pos hW)) fun b hb => ?_)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hb
    have h2 : |b / W| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hW, div_le_iff₀ hW]
      linarith
    have h3 : (b / W) ^ 2 ≤ (1 / 2) ^ 2 :=
      sq_le_sq.2 (by rwa [abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)])
    rw [squashCoord, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  · exact (contDiffAt_abs ha).mul ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul ((contDiff_id.div_const W).pow 2)).sub contDiff_const)).contDiffAt)

/-- The free part in finitely many coordinates. -/
theorem restrictSeq_freePart (N : ℕ) (v : ℕ → ℝ) :
    restrictSeq N (freePart k i v) = keepCoords N (range (linkCoord k i)) (restrictSeq N v) := by
  rw [keepCoords_restrictSeq, freePart_eq_indicator i.isLt.le]

/-- The value of the approximation in a band is that at the source. -/
theorem approxValue_bandVector (hq : q ∈ wallSource p i j β) (a b : ℝ) :
    approxValue i W G j β (bandVector p i j β q a b).1 = sourceApprox i W G p j β q := by
  rw [approxValue, sourceApprox, (freePart_bandVector q a b).1, stratumPoint_bandVector hq]

variable (h : IsStage X i R W τ A C G p) (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)

include h hX hk in
/-- **At the points of the bands the approximation is a smooth map of finitely many
coordinates.** -/
theorem IsStage.exists_approxValue_local (β : Fin m) :
    ∃ (N : ℕ) (O : Fin ((i : ℕ) + 1) → Set (Ambient N n l))
      (Φ : Fin ((i : ℕ) + 1) → Ambient N n l → Fin N → ℝ),
      k ≤ N ∧ (∀ zS ∈ p.strata i.succ β, (R zS.2.proj).N ≤ N) ∧
      (∀ j, IsOpen (O j) ∧ ContDiffOn ℝ ∞ (Φ j) (O j) ∧
        ∀ y : TotalInf n l, (∀ c, N ≤ c → y.1 c = 0) → restrictPoint N y ∈ O j →
          approxValue i W G j β y = extendZero N (Φ j (restrictPoint N y))) ∧
      ∀ j, ∀ q ∈ wallSource p i j β, ∀ a b : ℝ,
        (∀ c, N ≤ c → (bandVector p i j β q a b).1.1 c = 0 ∧
          (bandVector p i j β q a b).2.1 c = 0 ∧ linkEmb k i q.2.1 c = 0 ∧
            linkEmb k i q.2.2 c = 0) ∧
        restrictPoint N (bandVector p i j β q a b).1 ∈ O j := by
  obtain ⟨N₀, O₀, F, hF⟩ := h.approx β
  obtain ⟨N₁, hN₁⟩ := exists_isWallRoom (X := X) (p := p) (i := i) (β := β) (R := R) hX hk
  let N := max N₀ N₁
  have hN : N₀ ≤ N := le_max_left _ _
  have hroom := hN₁ N (le_max_right _ _)
  let cut : Ambient N n l → Fin N₀ → ℝ := fun z c => z.1 (Fin.castLE hN c)
  let pr : Ambient N n l → (Fin N₀ → ℝ) × Ambient N₀ n l := fun z =>
    (keepCoords N₀ (range (linkCoord k i)) (cut z),
      (fun c => if (c : ℕ) < k - ((i : ℕ) + 1) then
          squashCoord W (keepCoords N₀ (stratumCoords k ((i : ℕ) + 1)) (cut z) c)
        else keepCoords N₀ (stratumCoords k ((i : ℕ) + 1)) (cut z) c, z.2))
  have hcut : ContDiff ℝ ∞ cut :=
    contDiff_pi.2 fun c => (contDiff_apply ℝ ℝ (Fin.castLE hN c)).comp contDiff_fst
  have hpr : ContDiff ℝ ∞ pr := by
    refine ((keepCoords N₀ _).contDiff.comp hcut).prodMk
      ((contDiff_pi.2 fun c => ?_).prodMk contDiff_snd)
    have hc := (contDiff_apply ℝ ℝ c).comp
      ((keepCoords N₀ (stratumCoords k ((i : ℕ) + 1))).contDiff.comp hcut)
    split_ifs
    · exact (contDiff_squashCoord h.pos).comp hc
    · exact hc
  have hpr' : ∀ y : TotalInf n l, pr (restrictPoint N y) =
      (restrictSeq N₀ (freePart k i y.1),
        restrictPoint N₀ (squashPoint k i W (stratumPoint k i y))) := fun y => by
    refine Prod.ext (restrictSeq_freePart N₀ y.1).symm (Prod.ext (funext fun c => ?_) rfl)
    have hc : keepCoords N₀ (stratumCoords k ((i : ℕ) + 1)) (cut (restrictPoint N y)) c =
        (stratumPoint k i y).1 c :=
      congrFun (keepCoords_restrictSeq N₀ _ y.1) c
    simp only [pr, restrictPoint, squashPoint, restrictSeq] at hc ⊢
    rw [hc]
  let Φ : Fin ((i : ℕ) + 1) → Ambient N n l → Fin N → ℝ := fun j z c =>
    if hc : (c : ℕ) < N₀ then F j (pr z) ⟨c, hc⟩
    else keepCoords N (range (linkCoord k i)) z.1 c
  refine ⟨N, fun j => pr ⁻¹' O₀ j, Φ, hroom.le, hroom.width,
    fun j => ⟨(hF.isOpen j).preimage hpr.continuous, ?_, fun y hy0 hyO => ?_⟩,
    fun j q hq a b => ⟨fun c hc => ?_, ?_⟩⟩
  · refine contDiffOn_pi.2 fun c => ?_
    by_cases hc : (c : ℕ) < N₀
    · simp only [Φ, dif_pos hc]
      exact contDiffOn_pi.1 ((hF.contDiffOn j).comp hpr.contDiffOn fun _ hz => hz) _
    · simp only [Φ, dif_neg hc]
      exact ((contDiff_apply ℝ ℝ c).comp
        ((keepCoords N _).contDiff.comp contDiff_fst)).contDiffOn
  · have hO : pr (restrictPoint N y) ∈ O₀ j := hyO
    rw [hpr'] at hO
    refine (hF.eq j _ _ hO).trans (funext fun c => ?_)
    simp only [extendMap, Φ, extendZero, hpr']
    by_cases hc : c < N₀
    · rw [dif_pos hc, dif_pos (hc.trans_le hN), dif_pos hc]
    · rw [dif_neg hc]
      by_cases hc' : c < N
      · rw [dif_pos hc', dif_neg hc]
        exact congrFun (restrictSeq_freePart (k := k) (i := i) N y.1) ⟨c, hc'⟩
      · rw [dif_neg hc', freePart_eq_indicator i.isLt.le]
        simp [hy0 c (not_lt.1 hc')]
  · obtain ⟨h1, h2, -, h4, h5⟩ := hroom.zero j q hq c hc
    have hne : c ≠ radialCoord k i := by
      have := hroom.le
      have := i.isLt
      unfold radialCoord
      omega
    exact ⟨(update_of_ne hne _ _).trans h1, (update_of_ne hne _ _).trans h2, h4, h5⟩
  · show pr _ ∈ O₀ j
    rw [hpr', stratumPoint_bandVector hq, (freePart_bandVector q a b).1]
    obtain ⟨y, -, u, -, hy, -, -, hu, hO, -⟩ := hF.source j q hq
    rw [← hy, hu, restrictSeq_extendZero]
    exact (congrArg (fun v => (y, v, _)) (restrictSeq_extendZero N₀ u.1)).symm ▸ hO

include h hX hk in
/-- Along a vector of a band the value of the approximation is differentiable. -/
theorem IsStage.differentiableAt_approxValue (hq : q ∈ wallSource p i j β) (a b : ℝ) (c : ℕ) :
    DifferentiableAt ℝ
      (fun t => approxValue i W G j β (lineMap (bandVector p i j β q a b) t) c) 0 := by
  obtain ⟨N, O, Φ, -, -, hΦ, hsrc⟩ := h.exists_approxValue_local hX hk β
  obtain ⟨hO, hs, heq⟩ := hΦ j
  obtain ⟨h0, hmem⟩ := hsrc j q hq a b
  set z := bandVector p i j β q a b
  have hγ : Differentiable ℝ fun t : ℝ => restrictPoint N (lineMap z t) := by
    show Differentiable ℝ fun t : ℝ =>
      ((restrictSeq N z.1.1 + t • restrictSeq N z.2.1, z.1.2.1 + t • z.2.2, z.1.2.2.1) :
        Ambient N n l)
    fun_prop
  have hγ0 : restrictPoint N (lineMap z 0) = restrictPoint N z.1 := by
    simp [lineMap]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), restrictPoint N (lineMap z t) ∈ O j :=
    hγ.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds (hγ0 ▸ hmem))
  have hd : DifferentiableAt ℝ (fun t => Φ j (restrictPoint N (lineMap z t))) 0 :=
    (((hs.contDiffAt (hO.mem_nhds (hγ0 ▸ hmem))).differentiableAt (by simp)).comp 0 (hγ 0))
  refine DifferentiableAt.congr_of_eventuallyEq
    (f := fun t => extendZero N (Φ j (restrictPoint N (lineMap z t))) c) ?_
    (hev.mono fun t ht => congrFun (heq _ (fun c hc => ?_) ht) c)
  · unfold extendZero
    split_ifs with hc
    · exact differentiableAt_pi.1 hd ⟨c, hc⟩
    · exact differentiableAt_const _
  · show z.1.1 c + t • z.2.1 c = 0
    simp [(h0 c hc).1, (h0 c hc).2.1]

/-- The profile of a band is smooth. -/
theorem contDiff_bandProfile (W : ℝ) : ContDiff ℝ ∞ (bandProfile W) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((((contDiff_const.mul contDiff_id).div_const W).pow 2).sub contDiff_const).div_const 3))

/-- The profile of a band lies between zero and one. -/
theorem bandProfile_mem_Icc (W a : ℝ) : bandProfile W a ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

include h in
/-- The time of a stage is between zero and one. -/
theorem IsStage.time_mem_Icc (s : ExtSimplex l) (W' a : ℝ) :
    τ s.1 * bandProfile W' a ∈ Icc (0 : ℝ) 1 :=
  unitInterval.mul_mem (h.mem_Icc s).1 (bandProfile_mem_Icc W' a)

/-- A curve in the free coordinates gives a differentiable retracted curve. -/
theorem differentiableAt_retract {x : (X.toStructured.bundle i.succ).Base} {γ : ℝ → ℕ → ℝ}
    (hγ : ∀ c, DifferentiableAt ℝ (fun t => γ t c) 0)
    (h0 : (restrictSeq (R x).N (γ 0), 0) ∈ (R x).O j) (c : ℕ) :
    DifferentiableAt ℝ (fun t => retract X i R x j (γ t) c) 0 := by
  unfold retract extendZero
  split_ifs with hc
  · have hs : DifferentiableAt ℝ ((R x).R j) (restrictSeq (R x).N (γ 0), 0) :=
      (((R x).isBandedRetraction.contDiffOn j).contDiffAt
        (((R x).isBandedRetraction.isOpen j).mem_nhds h0)).differentiableAt (by simp)
    exact differentiableAt_pi.1 (hs.comp (0 : ℝ)
      (f := fun t => (restrictSeq (R x).N (γ t), (0 : Fin 0 → ℝ)))
      ((differentiableAt_pi.2 fun d : Fin (R x).N => hγ d).prodMk
        (differentiableAt_const _))) ⟨c, hc⟩
  · exact differentiableAt_const _

include h hX hk in
/-- Along a vector in a band the retraction is defined at the values of the approximation for
small times. -/
theorem IsStage.eventually_approx_mem (hq : q ∈ wallSource p i j β)
    {zS : X.toStructured.Graph i.succ l} (hS : zS ∈ p.strata i.succ β) (hzS : zS.1 = q.1)
    (a b : ℝ) : ∀ᶠ t in 𝓝 (0 : ℝ), (restrictSeq (R zS.2.proj).N
      (approxValue i W G j β (lineMap (bandVector p i j β q a b) t)), 0) ∈ (R zS.2.proj).O j := by
  have hd : DifferentiableAt ℝ (fun t => restrictSeq (R zS.2.proj).N
      (approxValue i W G j β (lineMap (bandVector p i j β q a b) t))) 0 :=
    differentiableAt_pi.2 fun c : Fin (R zS.2.proj).N =>
      h.differentiableAt_approxValue hX hk hq a b c
  refine (hd.continuousAt.prodMk continuousAt_const).eventually
    (((R zS.2.proj).isBandedRetraction.isOpen j).mem_nhds ?_)
  convert (h.segPoint_mem hq hS hzS (σ := 1) (by norm_num)).1 using 2
  simp [segPoint, lineMap, approxValue_bandVector hq]

include h hX hk in
/-- The retracted values of the approximation along a vector in a band are differentiable. -/
theorem IsStage.differentiableAt_retract_approxValue (hq : q ∈ wallSource p i j β)
    {zS : X.toStructured.Graph i.succ l} (hS : zS ∈ p.strata i.succ β) (hzS : zS.1 = q.1)
    (a b : ℝ) (c : ℕ) :
    DifferentiableAt ℝ (fun t => retract X i R zS.2.proj j
      (approxValue i W G j β (lineMap (bandVector p i j β q a b) t)) c) 0 :=
  differentiableAt_retract (fun d => h.differentiableAt_approxValue hX hk hq a b d)
    (h.eventually_approx_mem hX hk hq hS hzS a b).self_of_nhds c

end CobordismSingularities.Extend
