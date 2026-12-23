/-
Radial moves and changes of coordinates in an interior disc of a surface.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.SquareDisc
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.RadialSqueeze

/-!
# Moves in discs

In the coordinates of an interior disc relative to its centre, the squeeze is an isotopy scaling
each point by a positive factor, a constant one near the centre, and diffeomorphisms of the plane
preserving the disc give new coordinates on it.

## Main definitions

* `DefectTQFT.Net.Disc.point U q`: the point of relative coordinates `q`.

## Main results

* `DefectTQFT.Net.Disc.exists_radialMove`: the squeeze in relative coordinates.
* `DefectTQFT.Net.Disc.exists_changedDisc`: the new coordinates.
-/

open Set Filter Function
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.Net

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The squared length of a pair. -/
def lenSq (q : ℝ × ℝ) : ℝ := q.1 ^ 2 + q.2 ^ 2

/-- The length scales. -/
theorem lenSq_smul (g : ℝ) (q : ℝ × ℝ) : lenSq (g • q) = g ^ 2 * lenSq q := by
  simp [lenSq]
  ring

/-- The point of given coordinates relative to the centre. -/
def Disc.point (U : Disc X) (q : ℝ × ℝ) : X :=
  U.coord.symm (U.centre + !₂[q.1, q.2])

variable (U : Disc X)

/-- The distance from the centre in relative coordinates. -/
theorem Disc.dist_coord (x : X) : dist (U.coord x) U.centre ^ 2 = lenSq (U.rel x) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, lenSq]
  simp [Disc.rel, Real.dist_eq, sq_abs]

/-- Points of a disc have short coordinates, which give them back. -/
theorem Disc.rel_spec {x : X} (hx : x ∈ U.carrier) :
    lenSq (U.rel x) ≤ U.radius ^ 2 ∧ U.point (U.rel x) = x := by
  refine ⟨U.dist_coord x ▸ pow_le_pow_left₀ dist_nonneg hx.2 2, ?_⟩
  have e : U.centre + !₂[(U.rel x).1, (U.rel x).2] = U.coord x := by
    ext i
    fin_cases i <;> simp [Disc.rel]
  rw [Disc.point, e]
  exact U.coord.left_inv (U.coord_source.symm ▸ hx.1)

/-- Short coordinates are those of points of the disc. -/
theorem Disc.point_spec (h : U.radius < U.centre 0) {q : ℝ × ℝ} (hq : lenSq q ≤ U.radius ^ 2) :
    U.point q ∈ U.carrier ∧ U.rel (U.point q) = q := by
  have hz : U.centre + !₂[q.1, q.2] ∈ Metric.closedBall U.centre U.radius := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, EuclideanSpace.norm_eq,
      Real.sqrt_le_iff, Fin.sum_univ_two]
    refine ⟨U.radius_pos.le, ?_⟩
    simpa [lenSq] using hq
  have hup : U.centre + !₂[q.1, q.2] ∈ upper := by
    show 0 ≤ (U.centre + !₂[q.1, q.2]) 0
    simp only [lenSq] at hq
    simp
    nlinarith [sq_nonneg q.2, U.radius_pos]
  have ht := U.mem_target hz hup
  have e := U.coord.right_inv ht
  refine ⟨⟨U.coord_source ▸ U.coord.map_target ht, ?_⟩, ?_⟩
  · rw [mem_preimage, Disc.point, e]
    exact hz
  · rw [Disc.rel, Disc.point, e]
    simp

/-- The open disc in relative coordinates. -/
theorem Disc.mem_openPart_iff {x : X} (hx : x ∈ U.carrier) :
    x ∈ U.openPart ↔ lenSq (U.rel x) < U.radius ^ 2 := by
  rw [← U.dist_coord]
  exact ⟨fun h => pow_lt_pow_left₀ h.2 dist_nonneg two_ne_zero,
    fun h => ⟨hx.1, lt_of_pow_lt_pow_left₀ 2 U.radius_pos.le h⟩⟩

/-- The relative coordinates are continuous on the disc. -/
theorem Disc.continuousOn_rel : ContinuousOn U.rel U.carrier := by
  have h : ∀ i, ContinuousOn (fun x => U.coord x i - U.centre i) U.carrier := fun i =>
    ((EuclideanSpace.proj i).continuous.comp_continuousOn U.continuousOn_coord).sub
      continuousOn_const
  exact (h 0).prodMk (h 1)

variable [IsManifold (𝓡∂ 2) ∞ X]

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- The relative coordinates are smooth on the chart. -/
theorem Disc.contMDiffOn_rel : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ U.rel U.chart.source := by
  have hs : ContDiff ℝ ∞ fun z : Plane => (z 0 - U.centre 0, z 1 - U.centre 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const)
  exact hs.contMDiff.comp_contMDiffOn (U.chart.contMDiffOn_extend U.chart_mem)

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- The point is smooth in the open disc. -/
theorem Disc.contMDiffAt_point [T2Space X] (h : U.radius < U.centre 0) {q : ℝ × ℝ}
    (hq : lenSq q < U.radius ^ 2) : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ U.point q := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => U.centre + !₂[p.1, p.2] := by
    refine contDiff_const.add (contDiff_euclidean.2 fun i => ?_)
    fin_cases i
    exacts [contDiff_fst, contDiff_snd]
  have hz : U.centre + !₂[q.1, q.2] ∈ Metric.ball U.centre U.radius := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, EuclideanSpace.norm_eq,
      Real.sqrt_lt' U.radius_pos, Fin.sum_univ_two]
    simpa [lenSq] using hq
  exact ((U.parametrisation h).1.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).comp q
    hs.contMDiff.contMDiffAt

/-- **Radial moves.**  The squeeze scales relative coordinates by positive factors, near the centre
by `k`, in both directions. -/
theorem Disc.exists_radialMove [T2Space X] (h : U.radius < U.centre 0) {r R k : ℝ} (hr : 0 < r)
    (hrR : r < R) (hR : R < U.radius) (hk0 : 0 < k) (hk : k ≤ 1) :
    ∃ ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X, ψ.support ⊆ U.carrier ∧
      (∀ x ∈ U.carrier, ψ.toFun 1 x ∈ U.carrier ∧
        ∃ g : ℝ, 0 < g ∧ U.rel (ψ.toFun 1 x) = g • U.rel x) ∧
      (∀ x ∈ U.carrier, ψ.invFun 1 x ∈ U.carrier ∧
        ∃ g : ℝ, 0 < g ∧ U.rel (ψ.invFun 1 x) = g • U.rel x) ∧
      (∀ x ∈ U.carrier, lenSq (U.rel x) ≤ r ^ 2 → U.rel (ψ.toFun 1 x) = k • U.rel x) ∧
      ∀ x ∈ U.carrier, lenSq (U.rel x) ≤ (k * r) ^ 2 →
        U.rel (ψ.invFun 1 x) = k⁻¹ • U.rel x := by
  obtain ⟨ψ, hψs, hψ⟩ := U.exists_squeeze h hr hrR hR hk0 hk
  obtain ⟨-, ht, -⟩ := U.parametrisation h
  have hsub : ψ.support ⊆ U.carrier := by
    rw [hψs]
    rintro _ ⟨z, hz, rfl⟩
    have hz' := Metric.closedBall_subset_ball hR hz
    refine ⟨U.coord_source ▸ U.coord.map_target (ht hz'), ?_⟩
    rw [mem_preimage, U.coord.right_inv (ht hz')]
    exact Metric.ball_subset_closedBall hz'
  have hval : ∀ x ∈ U.carrier, ψ.toFun 1 x ∈ U.carrier ∧
      ∃ g : ℝ, 0 < g ∧ U.rel (ψ.toFun 1 x) = g • U.rel x ∧
        (lenSq (U.rel x) ≤ r ^ 2 → g = k) := by
    intro x hx
    rcases (Metric.mem_closedBall.1 hx.2).lt_or_eq with hlt | heq
    · set g := squeezeFactor r R k 1 (‖U.coord x - U.centre‖ ^ 2)
      have e : ψ.toFun 1 x = U.coord.symm (U.centre + g • (U.coord x - U.centre)) := by
        refine (congrArg (ψ.toFun 1) (U.coord.left_inv (U.coord_source.symm ▸ hx.1)).symm).trans
          ((hψ 1 _ (Metric.mem_ball.2 hlt)).trans ?_)
        rfl
      have hg : 0 < g := hk0.trans_le (le_squeezeFactor hk _ _)
      have hpt : ψ.toFun 1 x = U.point (g • U.rel x) := by
        rw [e, Disc.point]
        congr 1
        ext i
        fin_cases i <;> simp [Disc.rel]
      have hg1 : g ≤ 1 := by
        show squeezeFactor r R k 1 _ ≤ 1
        rw [squeezeFactor, Real.smoothTransition.one_of_one_le le_rfl]
        nlinarith [Real.smoothTransition.le_one ((‖U.coord x - U.centre‖ ^ 2 - r ^ 2) /
          (R ^ 2 - r ^ 2))]
      have hlen : lenSq (g • U.rel x) ≤ U.radius ^ 2 := by
        rw [lenSq_smul]
        refine le_trans ?_ (U.rel_spec hx).1
        exact mul_le_of_le_one_left (by unfold lenSq; positivity)
          (pow_le_one₀ hg.le hg1)
      obtain ⟨h1, h2⟩ := U.point_spec h hlen
      refine ⟨hpt ▸ h1, g, hg, hpt ▸ h2, fun hl => ?_⟩
      rw [← U.dist_coord, dist_eq_norm] at hl
      show squeezeFactor r R k 1 _ = k
      rw [squeezeFactor_of_le (pow_lt_pow_left₀ hrR hr.le two_ne_zero) hl,
        Real.smoothTransition.one_of_one_le le_rfl]
      ring
    · have hns : x ∉ ψ.support := by
        rw [hψs]
        rintro ⟨z, hz, rfl⟩
        rw [U.coord.right_inv (ht (Metric.closedBall_subset_ball hR hz))] at heq
        linarith [Metric.mem_closedBall.1 hz]
      rw [ψ.fixed 1 x hns]
      refine ⟨hx, 1, one_pos, (one_smul ℝ _).symm, fun hl => ?_⟩
      rw [← U.dist_coord, heq] at hl
      nlinarith
  have hinv : ∀ x ∈ U.carrier, ψ.invFun 1 x ∈ U.carrier := fun x hx => by
    by_contra hn
    have := ψ.right_inv 1 x
    rw [ψ.fixed 1 _ fun hs => hn (hsub hs)] at this
    exact hn (this.symm ▸ hx)
  refine ⟨ψ, hsub, fun x hx => ?_, fun x hx => ?_, fun x hx hl => ?_, fun x hx hl => ?_⟩
  · obtain ⟨h1, g, hg, h2, -⟩ := hval x hx
    exact ⟨h1, g, hg, h2⟩
  · obtain ⟨-, g, hg, h2, -⟩ := hval _ (hinv x hx)
    rw [ψ.right_inv] at h2
    exact ⟨hinv x hx, g⁻¹, inv_pos.2 hg, by rw [h2, inv_smul_smul₀ hg.ne']⟩
  · obtain ⟨-, g, -, h2, h3⟩ := hval x hx
    rw [h2, h3 hl]
  · have hy : lenSq (k⁻¹ • U.rel x) ≤ r ^ 2 := by
      rw [lenSq_smul, inv_pow, inv_mul_le_iff₀ (pow_pos hk0 2)]
      linarith [mul_pow k r 2]
    obtain ⟨h1, h2⟩ := U.point_spec h (hy.trans (pow_le_pow_left₀ hr.le (by linarith) 2))
    obtain ⟨h4, g, -, h5, h3⟩ := hval _ h1
    rw [h2] at h5 h3
    rw [h3 hy, smul_inv_smul₀ hk0.ne'] at h5
    have e : ψ.toFun 1 (U.point (k⁻¹ • U.rel x)) = x := by
      rw [← (U.rel_spec h4).2, h5, (U.rel_spec hx).2]
    rw [← e, ψ.left_inv, h2]
    rw [e]

/-- The coordinates of the plane, as a pair. -/
private def planePair : Plane →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 2)).prod (EuclideanSpace.proj (1 : Fin 2))

/-- **Changed coordinates.**  A diffeomorphism of the plane which fixes what lies beyond length
`ρ` gives new relative coordinates on the smaller concentric discs. -/
theorem Disc.exists_changedDisc [T2Space X] (h : U.radius < U.centre 0) {F G : ℝ × ℝ → ℝ × ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hl : LeftInverse G F) (hr : RightInverse G F)
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (hR : R < U.radius)
    (hfix : ∀ q, ρ ^ 2 ≤ lenSq q → F q = q) :
    ∃ V : Disc X, V.radius = R ∧ V.chart.source ⊆ U.carrier ∧
      (∀ x ∈ V.chart.source, V.rel x = F (U.rel x)) ∧
      (∀ x ∈ U.carrier, x ∈ V.carrier ↔ lenSq (U.rel x) ≤ R ^ 2) ∧
      V.carrier ⊆ (𝓡∂ 2).interior X ∧ V.centre = U.centre := by
  obtain ⟨R', hRR', hR'⟩ := exists_between hR
  have hball : ∀ {r : ℝ}, ρ < r → ∀ q, (lenSq (G q) ≤ r ^ 2 ↔ lenSq q ≤ r ^ 2) ∧
      (lenSq (G q) < r ^ 2 ↔ lenSq q < r ^ 2) := by
    intro r hr' q
    have hρr : ρ ^ 2 < r ^ 2 := pow_lt_pow_left₀ hr' hρ.le two_ne_zero
    by_cases hq : ρ ^ 2 ≤ lenSq q
    · rw [show G q = q from (congrArg G (hfix q hq)).symm.trans (hl q)]
      simp
    · have hG' : lenSq (G q) < ρ ^ 2 := by
        by_contra hn
        have := hfix (G q) (not_lt.1 hn)
        rw [hr q] at this
        rw [← this] at hn
        exact hq (not_lt.1 hn)
      rw [not_le] at hq
      exact ⟨iff_of_true (hG'.trans hρr).le (hq.trans hρr).le,
        iff_of_true (hG'.trans hρr) (hq.trans hρr)⟩
  set c := U.centre
  set w : Plane → ℝ × ℝ := fun z => planePair z - planePair c with hw
  have hwa : ∀ z, w z = (z 0 - c 0, z 1 - c 1) := fun z => rfl
  have hlen : ∀ z, lenSq (w z) = dist z c ^ 2 := fun z => by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, hwa, lenSq]
    simp [Real.dist_eq, sq_abs]
  have hwb : Bijective planePair := by
    refine ⟨fun z z' h => ?_, fun p => ⟨!₂[p.1, p.2], rfl⟩⟩
    ext i
    fin_cases i
    exacts [congrArg Prod.fst h, congrArg Prod.snd h]
  set τ : Plane → Plane := fun z => c + !₂[(G (w z)).1, (G (w z)).2] with hτ
  have hτs : ContDiff ℝ ∞ τ := by
    have hG' : ContDiff ℝ ∞ fun z => G (w z) := hG.comp (planePair.contDiff.sub contDiff_const)
    refine contDiff_const.add (contDiff_euclidean.2 fun i => ?_)
    fin_cases i
    exacts [hG'.fst, hG'.snd]
  have hτball : ∀ {r : ℝ}, ρ < r → ∀ z, (z ∈ Metric.closedBall c r ↔
      τ z ∈ Metric.closedBall c r) ∧ (z ∈ Metric.ball c r ↔ τ z ∈ Metric.ball c r) := by
    intro r hr' z
    have e : dist (τ z) c ^ 2 = lenSq (G (w z)) := by
      rw [← hlen]
      simp [hτ, hwa]
    have h0 : 0 < r := hρ.trans hr'
    obtain ⟨h1, h2⟩ := hball hr' (w z)
    rw [← e, hlen] at h1 h2
    simp only [Metric.mem_closedBall, Metric.mem_ball]
    constructor
    · rw [← pow_le_pow_iff_left₀ dist_nonneg h0.le two_ne_zero, ← h1,
        pow_le_pow_iff_left₀ dist_nonneg h0.le two_ne_zero]
    · rw [← pow_lt_pow_iff_left₀ dist_nonneg h0.le two_ne_zero, ← h2,
        pow_lt_pow_iff_left₀ dist_nonneg h0.le two_ne_zero]
  obtain ⟨hs, ht, hbij⟩ := U.parametrisation h
  set P : Plane → X := fun z => U.coord.symm (τ z) with hP
  set B := Metric.ball c R'
  have hin : ∀ z ∈ B, τ z ∈ Metric.ball c U.radius := fun z hz =>
    Metric.ball_subset_ball hR'.le (((hτball (hρR.trans hRR')) z).2.1 hz)
  have hPs : ContMDiffOn 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ P B := hs.comp hτs.contMDiff.contMDiffOn hin
  have hτi : Injective τ := fun z z' e => by
    refine hwb.1 (sub_left_injective (b := planePair c) (hr.injective ?_))
    have e' := add_left_cancel e
    exact Prod.ext (congrArg (fun v : Plane => v 0) e') (congrArg (fun v : Plane => v 1) e')
  have hPi : InjOn P B := fun z hz z' hz' e =>
    hτi (U.coord.symm.injOn (ht (hin z hz)) (ht (hin z' hz')) e)
  have hPb : ∀ z ∈ B, Bijective (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) P z) := fun z hz => by
    have e : mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) P z = _ := mfderiv_comp z
      ((hs.contMDiffAt (Metric.isOpen_ball.mem_nhds (hin z hz))).mdifferentiableAt (by simp))
      ((hτs.contMDiff.contMDiffAt).mdifferentiableAt (by simp))
    rw [e]
    refine (hbij _ (hin z hz)).comp ?_
    rw [mfderiv_eq_fderiv]
    set τ' : Plane → Plane := fun z => c + !₂[(F (w z)).1, (F (w z)).2]
    have hτ's : ContDiff ℝ ∞ τ' := by
      have hF' : ContDiff ℝ ∞ fun z => F (w z) := hF.comp (planePair.contDiff.sub contDiff_const)
      refine contDiff_const.add (contDiff_euclidean.2 fun i => ?_)
      fin_cases i
      exacts [hF'.fst, hF'.snd]
    have hid : (fun z => τ' (τ z)) = id := funext fun y => by
      have : w (τ y) = G (w y) := by simp [hwa, hτ]
      simp only [τ', this, hr _]
      ext i
      fin_cases i <;> simp [hwa]
    have hd := congrArg (fun f => fderiv ℝ f z) hid
    simp only [fderiv_id] at hd
    rw [show (fun z => τ' (τ z)) = τ' ∘ τ from rfl, fderiv_comp z
      (hτ's.differentiable (by simp) _) (hτs.differentiable (by simp) _)] at hd
    have hinj : Injective (fderiv ℝ τ z) := fun v v' e => by
      simpa [e] using (DFunLike.congr_fun hd v).symm.trans
        ((congrArg (fderiv ℝ τ' (τ z)) e).trans (DFunLike.congr_fun hd v'))
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ τ z).toLinearMap)).1 hinj⟩
  obtain ⟨V, hVc, hVR, hVs, hVcar, hVint, hVco⟩ := exists_disc_of_parametrisation
    (hρ.trans hρR) hRR' (by linarith) hPs hPi hPb
  have hVrel : ∀ z ∈ B, V.rel (P z) = w z ∧ U.rel (P z) = G (w z) ∧ P z ∈ U.carrier :=
    fun z hz => by
    have hzt := ht (hin z hz)
    have hcz : U.coord (P z) = τ z := U.coord.right_inv hzt
    refine ⟨by rw [Disc.rel, hVco z hz, hVc, hwa], by rw [Disc.rel, hcz]; simp [hτ, c],
      U.coord_source ▸ U.coord.map_target hzt, ?_⟩
    rw [mem_preimage, hcz]
    exact Metric.ball_subset_closedBall (hin z hz)
  refine ⟨V, hVR, ?_, fun x hx => ?_, fun x hx => ⟨fun hxV => ?_, fun hl' => ?_⟩, hVint, hVc⟩
  · rw [hVs]
    rintro _ ⟨z, hz, rfl⟩
    exact (hVrel z hz).2.2
  · rw [hVs] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨h1, h2, -⟩ := hVrel z hz
    rw [h1, h2, hr]
  · rw [hVcar] at hxV
    obtain ⟨z, hz, rfl⟩ := hxV
    obtain ⟨-, h2, -⟩ := hVrel z (Metric.closedBall_subset_ball hRR' hz)
    rw [h2, (hball hρR _).1, hlen]
    exact pow_le_pow_left₀ dist_nonneg hz 2
  · set z : Plane := c + !₂[(F (U.rel x)).1, (F (U.rel x)).2] with hz
    have hwz : w z = F (U.rel x) := by simp [hwa, hz]
    have hz' : z ∈ Metric.closedBall c R := by
      rw [Metric.mem_closedBall, ← pow_le_pow_iff_left₀ dist_nonneg (hρ.trans hρR).le two_ne_zero,
        ← hlen, hwz, ← (hball hρR _).1, hl]
      exact hl'
    obtain ⟨-, h2, h3⟩ := hVrel z (Metric.closedBall_subset_ball hRR' hz')
    rw [hwz, hl] at h2
    refine hVcar ▸ ⟨z, hz', ?_⟩
    rw [← (U.rel_spec h3).2, h2, (U.rel_spec hx).2]

end DefectTQFT.Net

end
