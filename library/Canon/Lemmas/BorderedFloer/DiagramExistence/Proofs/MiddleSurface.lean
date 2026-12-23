/-
The punctured middle level pushed down to the marked circle.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.Finger
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables

/-!
# The middle surface

The middle level is made a Riemann surface in which the landed disc is a holomorphic disc.  Its
inclusion, replaced over that disc by the cap, is a smooth embedding of the surface without the
centre of the disc into the manifold; it tends to the marked circle at the centre, and the vertical
direction is its positive normal, pointing into the upper part.

## Main definitions

* `BorderedFloer.middleLevel`, `BorderedFloer.capMap`, `BorderedFloer.IsMiddleSurface`.

## Main results

* `BorderedFloer.IsLanded.exists_isMiddleSurface`.
* `BorderedFloer.IsMiddleSurface.contMDiffAt_capMap`, `image_capMap`, `isEmbedding_capMap`,
  `continuousOn_capMap_polar`, `exists_coorientation`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Function Filter Metric

noncomputable section

namespace BorderedFloer

open Canon

variable {M N : BordismB.ClosedOrientedManifold 2} {W : BordismB M N}
  {f : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q} {δ low high c : ℝ}
  {top : W.carrier} {Θ : ℝ → W.carrier → W.carrier} {k : ℕ} {Z : PointedMatchedCircle k}
  {ψ : Z.Surface ≃ₜ M.carrier}

/-- The middle level in the interior. -/
abbrev middleLevel (W : BordismB M N) (f : W.carrier → ℝ) (c : ℝ) : Set W.carrier :=
  {q | q ∈ (𝓡∂ 3).interior W.carrier ∧ f q = c}

open scoped Classical in
/-- The identity, replaced on the landed disc by the cap. -/
def capMap (W : BordismB M N) (f : W.carrier → ℝ) (δ c : ℝ) (Θ : ℝ → W.carrier → W.carrier)
    (ψ : Z.Surface ≃ₜ M.carrier) (q : W.carrier) : W.carrier :=
  if h : ∃ u ∈ ball (0 : ℂ) 1, levelDisc W f δ c Θ ψ u = q then capPoint W f δ c Θ ψ h.choose
  else q

/-- The middle level is a Riemann surface, `E` its chart at the landed disc. -/
structure IsMiddleSurface (W : BordismB M N) (f : W.carrier → ℝ)
    (v : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q) (δ c : ℝ) (Θ : ℝ → W.carrier → W.carrier)
    (ψ : Z.Surface ≃ₜ M.carrier) [ChartedSpace ℂ (middleLevel W f c)]
    (E : OpenPartialHomeomorph (middleLevel W f c) ℂ) : Prop where
  /-- The image of the chart. -/
  target : E.target = ball 0 1
  /-- The chart is the landed disc, scaled. -/
  eq_levelDisc : ∀ u ∈ ball (0 : ℂ) 1,
    (E.symm u : W.carrier) = levelDisc W f δ c Θ ψ ((31 / 32 : ℝ) • u)
  /-- The chart is holomorphic. -/
  mdifferentiableOn : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E E.source
  /-- Its inverse is holomorphic. -/
  mdifferentiableOn_symm : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E.symm E.target
  /-- The inclusion is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ (Subtype.val : middleLevel W f c → W.carrier)
  /-- The field is the positive normal. -/
  positive : ∀ z : middleLevel W f c, Sutured.IsPositiveFrame W.orientation (z : W.carrier)
    ![v (z : W.carrier),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (Subtype.val : middleLevel W f c → W.carrier) z (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (Subtype.val : middleLevel W f c → W.carrier) z Complex.I]
  /-- The charts are read by smooth functions on the manifold. -/
  coordinate : ∀ z : middleLevel W f c, ∃ g : W.carrier → ℂ,
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ g (z : W.carrier) ∧
      ∀ᶠ x : middleLevel W f c in 𝓝 z, g (x : W.carrier) = chartAt ℂ z x

/-- A positive frame of a map stays one for a map equal to it nearby. -/
theorem isPositiveFrame_congr {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {g g' : S → W.carrier} {z : S} (he : g' =ᶠ[𝓝 z] g)
    (h : Sutured.IsPositiveFrame W.orientation (g z)
      ![v (g z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g z (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g z Complex.I]) :
    Sutured.IsPositiveFrame W.orientation (g' z)
      ![v (g' z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g' z (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g' z Complex.I] := by
  have key : ∀ (q : W.carrier) (D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)), g z = q →
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g z : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = D →
      Sutured.IsPositiveFrame W.orientation q
        ![v q, (D 1 : EuclideanSpace ℝ (Fin 3)), D Complex.I] := by
    rintro _ _ rfl rfl
    exact h
  exact key _ _ he.self_of_nhds.symm he.mfderiv_eq.symm

/-- The last vector of a positive frame may be moved to the front, and scaled. -/
theorem isPositiveFrame_rotate {q : W.carrier} {u x y : TangentSpace (𝓡∂ 3) q}
    (h : Sutured.IsPositiveFrame W.orientation q ![u, x, y]) {s : ℝ} (hs : 0 < s) :
    Sutured.IsPositiveFrame W.orientation q ![x, y, s • u] := by
  rw [Sutured.isPositiveFrame_iff_det] at h ⊢
  have hrot : ∀ a b e : EuclideanSpace ℝ (Fin 3),
      Sutured.spaceDet ![a, b, s • e] = s * Sutured.spaceDet ![e, a, b] := fun a b e => by
    simp [Sutured.spaceDet, Module.Basis.det_apply, Matrix.det_fin_three,
      Module.Basis.toMatrix_apply]
    ring
  rw [show Sutured.frameDet ![x, y, s • u] = s * Sutured.frameDet ![u, x, y] from hrot _ _ _,
    mul_left_comm]
  exact mul_pos hs h

/-- Every point with radius between one half and eleven sixteenths is the image of a parameter. -/
theorem exists_capPolar_eq {w : ℂ} (h : ‖w‖ ∈ Ioo (1 / 2 : ℝ) (11 / 16)) :
    ∃ u ∈ ball (0 : ℂ) 1 \ {0}, capPolar u = w ∧ capRadius ‖u‖ = ‖w‖ := by
  have h1 : capRadius 1 = 11 / 16 := by rw [capRadius_of_le (by norm_num), mul_one]
  obtain ⟨s, hs, hsw⟩ := intermediate_value_Ioo zero_le_one
    contDiff_capRadius.continuous.continuousOn
    (show ‖w‖ ∈ Ioo (capRadius 0) (capRadius 1) by rwa [capRadius_zero, h1])
  have hw : 0 < ‖w‖ := lt_trans (by norm_num) h.1
  set u : ℂ := (s / ‖w‖) • w
  have hu : ‖u‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs.1.le hw.le), div_mul_cancel₀ _ hw.ne']
  refine ⟨u, ⟨mem_ball_zero_iff.2 (hu ▸ hs.2), fun h0 => ?_⟩, ?_, hu ▸ hsw⟩
  · rw [mem_singleton_iff.1 h0, norm_zero] at hu
    exact hs.1.ne hu
  · rw [capPolar, hu, hsw, smul_smul, div_mul_div_cancel₀ hs.1.ne', div_self hw.ne', one_smul]

/-- The middle level is compact. -/
theorem IsMiddleFlow.compactSpace_middleLevel [IsEmpty N.carrier]
    (F : IsMiddleFlow W f v δ low high top c v' Θ) : CompactSpace (middleLevel W f c) := by
  have he : middleLevel W f c = {q | f q = c} :=
    Set.ext fun q => ⟨And.right, fun hq => ⟨F.middle_mem_interior hq, hq⟩⟩
  exact isCompact_iff_compactSpace.1
    (he ▸ (isClosed_eq F.height.contMDiff.continuous continuous_const).isCompact)

namespace IsLanded

variable [IsEmpty N.carrier] (F : IsMiddleFlow W f v δ low high top c v' Θ)
  (h : IsLanded W f v δ low high c Θ ψ)

include F h

/-- On the disc the map is the cap. -/
theorem capMap_levelDisc {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    capMap W f δ c Θ ψ (levelDisc W f δ c Θ ψ u) = capPoint W f δ c Θ ψ u := by
  classical
  have hex : ∃ w ∈ ball (0 : ℂ) 1, levelDisc W f δ c Θ ψ w = levelDisc W f δ c Θ ψ u :=
    ⟨u, hu, rfl⟩
  rw [capMap, dif_pos hex, h.injOn_levelDisc F hex.choose_spec.1 hu hex.choose_spec.2]

omit [IsEmpty N.carrier] F h in
/-- Off the disc of radius seventeen eighteenths the map is the identity. -/
theorem capMap_eq_self {q : W.carrier}
    (hq : q ∉ levelDisc W f δ c Θ ψ '' closedBall 0 (17 / 18)) :
    capMap W f δ c Θ ψ q = q := by
  classical
  rw [capMap]
  split_ifs with hex
  · obtain ⟨hu, hq'⟩ := hex.choose_spec
    rw [capPoint_eq_levelDisc (le_of_not_ge fun hle => hq ⟨_, mem_closedBall_zero_iff.2 hle, hq'⟩),
      hq']
  · rfl

/-- The closed disc of radius seventeen eighteenths is closed in the manifold. -/
theorem isClosed_image_levelDisc :
    IsClosed (levelDisc W f δ c Θ ψ '' closedBall 0 (17 / 18)) := by
  refine ((isCompact_closedBall 0 (17 / 18)).image_of_continuousOn fun u hu => ?_).isClosed
  exact (h.isPositiveFrame_levelDisc F
    (closedBall_subset_ball (by norm_num) hu)).1.continuousAt.continuousWithinAt

/-- The columns over the disc are continuous down to height zero. -/
theorem continuousOn_landedPoint :
    ContinuousOn (landedPoint W f δ c Θ ψ) (Ico 0 high ×ˢ closedBall (0 : ℂ) (3 / 4)) := by
  have hg : ContinuousOn (fun y : ℝ × ℂ => ((y.1, ψ (Z.planePoint (conj y.2))) : ℝ × M.carrier))
      (Ico 0 high ×ˢ closedBall (0 : ℂ) (3 / 4)) :=
    continuous_fst.continuousOn.prodMk (ψ.continuous.comp_continuousOn
      (Z.continuousOn_planePoint.comp (Complex.continuous_conj.comp continuous_snd).continuousOn
        fun y hy => mem_closedBall_zero_iff.2 (by
          simp only [Complex.norm_conj]
          linarith [mem_closedBall_zero_iff.1 hy.2])))
  exact F.continuousOn_column.comp hg fun y hy =>
    h.mem_domain hy.1 (mem_closedBall_zero_iff.1 hy.2)

/-- **The middle level as a Riemann surface.** -/
theorem exists_isMiddleSurface :
    ∃ (_ : ChartedSpace ℂ (middleLevel W f c))
      (_ : RiemannSurface (middleLevel W f c))
      (E : OpenPartialHomeomorph (middleLevel W f c) ℂ), IsMiddleSurface W f v δ c Θ ψ E := by
  have hpos : ∀ q ∈ (𝓡∂ 3).interior W.carrier, f q = c →
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (v q)) := fun q _ hq =>
    F.height.mfderiv_pos q fun hc => by
      obtain ⟨-, -, i, hi, -⟩ := F.height.critical q hc
      rcases hi with ⟨-, rfl⟩ | ⟨-, hl⟩ | ⟨-, hh, -⟩
      · linarith [F.height.high_lt, F.mem.2]
      · linarith [F.mem.1]
      · linarith [F.mem.2]
  obtain ⟨cs, hR, hι, -, hframe, hπ, e, het, heΨ, hem, hem'⟩ :=
    Sutured.exists_levelSurface_disc (o := W.orientation) (r := 31 / 32) F.height.contMDiff
      F.height.contMDiff_field hpos
      (fun u hu => (h.isPositiveFrame_levelDisc F hu).1.contMDiffWithinAt)
      (fun u hu => h.levelDisc_mem F hu) (h.injOn_levelDisc F)
      (fun u hu => (h.isPositiveFrame_levelDisc F hu).2) (by norm_num)
  set s : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero (32 / 31 : ℝ) (by norm_num)
  refine ⟨cs, hR, e.trans s.toOpenPartialHomeomorph, ?_, fun u hu => ?_, ?_, ?_, hι, hframe, hπ⟩
  · ext u
    simp [s, het]
  · have hu' : (31 / 32 : ℝ) • u ∈ e.target := by
      rw [het, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_ball_zero_iff.1 hu]
    rw [← heΨ _ hu']
    simp [s]
  · have hs : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun u : ℂ => (32 / 31 : ℝ) • u :=
      (differentiable_id.const_smul (32 / 31 : ℝ)).mdifferentiable
    simpa [s, comp_def] using hs.comp_mdifferentiableOn hem
  · have hs : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun u : ℂ => (32 / 31 : ℝ)⁻¹ • u :=
      (differentiable_id.const_smul (32 / 31 : ℝ)⁻¹).mdifferentiable
    refine (hem'.comp hs.mdifferentiableOn fun u hu => ?_).congr fun u hu => by simp [s]
    simpa [s] using hu.2

end IsLanded

/-- Off the centre the chart is not zero. -/
theorem scaled_ne_zero {X : Type*} [TopologicalSpace X] {E : OpenPartialHomeomorph X ℂ} {z : X}
    (hz : z ∈ E.source) (hp : z ≠ E.symm 0) : (31 / 32 : ℝ) • E z ≠ 0 :=
  smul_ne_zero (by norm_num) fun h0 => hp (by rw [← h0, E.left_inv hz])

namespace IsMiddleSurface

variable [IsEmpty N.carrier] [ChartedSpace ℂ (middleLevel W f c)]
  [RiemannSurface (middleLevel W f c)] {E : OpenPartialHomeomorph (middleLevel W f c) ℂ}
  (S : IsMiddleSurface W f v δ c Θ ψ E) (F : IsMiddleFlow W f v δ low high top c v' Θ)
  (h : IsLanded W f v δ low high c Θ ψ)

include S

omit [IsEmpty N.carrier] [RiemannSurface (middleLevel W f c)] in
/-- The source of the chart is the disc. -/
theorem mem_source_iff {z : middleLevel W f c} :
    z ∈ E.source ↔ (z : W.carrier) ∈ levelDisc W f δ c Θ ψ '' ball 0 (31 / 32) := by
  constructor
  · intro hz
    have hu : E z ∈ ball (0 : ℂ) 1 := S.target ▸ E.map_source hz
    refine ⟨(31 / 32 : ℝ) • E z, ?_, by rw [← S.eq_levelDisc _ hu, E.left_inv hz]⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [mem_ball_zero_iff.1 hu]
  · rintro ⟨u, hu, hz⟩
    have hu' : (32 / 31 : ℝ) • u ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_ball_zero_iff.1 hu]
    have hz' : E.symm ((32 / 31 : ℝ) • u) = z := Subtype.ext (by
      rw [S.eq_levelDisc _ hu', smul_smul, ← hz]
      norm_num)
    exact hz' ▸ E.map_target (S.target.symm ▸ hu')

omit [IsEmpty N.carrier] [RiemannSurface (middleLevel W f c)] in
/-- On the source of the chart the point is on the disc. -/
theorem levelDisc_apply {z : middleLevel W f c} (hz : z ∈ E.source) :
    (31 / 32 : ℝ) • E z ∈ ball (0 : ℂ) 1 ∧
      levelDisc W f δ c Θ ψ ((31 / 32 : ℝ) • E z) = z := by
  have hu : E z ∈ ball (0 : ℂ) 1 := S.target ▸ E.map_source hz
  refine ⟨?_, by rw [← S.eq_levelDisc _ hu, E.left_inv hz]⟩
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [mem_ball_zero_iff.1 hu]

omit [IsEmpty N.carrier] in
/-- The scaled chart is smooth over the reals. -/
theorem contMDiffAt_scaled {z : middleLevel W f c} (hz : z ∈ E.source) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => (31 / 32 : ℝ) • E z) z :=
  ((contDiff_id.const_smul (31 / 32 : ℝ)).contMDiff (E z)).comp z
    ((StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn E.open_source
      S.mdifferentiableOn).contMDiffAt (E.open_source.mem_nhds hz))

include F h

omit [RiemannSurface (middleLevel W f c)] in
/-- Near a point of the chart the map is the cap. -/
theorem capMap_eventuallyEq {z : middleLevel W f c} (hz : z ∈ E.source) :
    (fun z : middleLevel W f c => capMap W f δ c Θ ψ z) =ᶠ[𝓝 z]
      fun z => capPoint W f δ c Θ ψ ((31 / 32 : ℝ) • E z) := by
  filter_upwards [E.open_source.mem_nhds hz] with x hx
  obtain ⟨hu, he⟩ := S.levelDisc_apply hx
  rw [← he]
  exact h.capMap_levelDisc F hu

omit [RiemannSurface (middleLevel W f c)] in
/-- Away from the chart the map is the identity nearby. -/
theorem capMap_eventuallyEq_val {z : middleLevel W f c} (hz : z ∉ E.source) :
    (fun z : middleLevel W f c => capMap W f δ c Θ ψ z) =ᶠ[𝓝 z] Subtype.val := by
  have hcl : (z : W.carrier) ∉ levelDisc W f δ c Θ ψ '' closedBall 0 (17 / 18) := fun hmem =>
    hz (S.mem_source_iff.2 (image_mono (closedBall_subset_ball (by norm_num)) hmem))
  filter_upwards [((h.isClosed_image_levelDisc F).isOpen_compl.preimage
    continuous_subtype_val).mem_nhds hcl] with x hx
  exact IsLanded.capMap_eq_self hx

/-- **The map is smooth and positive off the centre.** -/
theorem contMDiffAt_capMap {z : middleLevel W f c} (hp : z ≠ E.symm 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ (fun z : middleLevel W f c => capMap W f δ c Θ ψ z) z ∧
      Sutured.IsPositiveFrame W.orientation (capMap W f δ c Θ ψ z)
        ![v (capMap W f δ c Θ ψ z),
          mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun z : middleLevel W f c => capMap W f δ c Θ ψ z) z (1 : ℂ),
          mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun z : middleLevel W f c => capMap W f δ c Θ ψ z) z
            Complex.I] := by
  by_cases hz : z ∈ E.source
  · set m : middleLevel W f c → ℂ := fun z => (31 / 32 : ℝ) • E z
    obtain ⟨hu, -⟩ := S.levelDisc_apply hz
    have hu0 := scaled_ne_zero hz hp
    have hm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ m z := S.contMDiffAt_scaled hz
    have hev := S.capMap_eventuallyEq F h hz
    obtain ⟨hLs, hLp⟩ := h.isPositiveFrame_levelDisc F hu
    obtain ⟨hCs, hCp⟩ := h.isPositiveFrame_capPoint F hu0 (mem_ball_zero_iff.1 hu)
    have hι : (Subtype.val : middleLevel W f c → W.carrier) =ᶠ[𝓝 z]
        levelDisc W f δ c Θ ψ ∘ m := by
      filter_upwards [E.open_source.mem_nhds hz] with x hx
      exact (S.levelDisc_apply hx).2.symm
    set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) m z
    have hD : 0 < D.det := by
      have h1 := isPositiveFrame_congr hι.symm (S.positive z)
      rw [mfderiv_comp z (hLs.mdifferentiableAt (by simp)) (hm.mdifferentiableAt (by simp))] at h1
      exact (Sutured.isPositiveFrame_map_iff hLp D).1 h1
    refine ⟨(ContMDiffAt.comp (g := capPoint W f δ c Θ ψ) (f := m) z hCs hm).congr_of_eventuallyEq
        hev,
      isPositiveFrame_congr (g := capPoint W f δ c Θ ψ ∘ m) hev ?_⟩
    rw [mfderiv_comp z (hCs.mdifferentiableAt (by simp)) (hm.mdifferentiableAt (by simp))]
    exact (Sutured.isPositiveFrame_map_iff hCp D).2 hD
  · have hev := S.capMap_eventuallyEq_val F h hz
    exact ⟨S.contMDiff.contMDiffAt.congr_of_eventuallyEq hev,
      isPositiveFrame_congr hev (S.positive z)⟩

/-- The map is injective on the differential. -/
theorem injective_mfderiv_capMap {z : middleLevel W f c} (hp : z ≠ E.symm 0) :
    Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun z : middleLevel W f c => capMap W f δ c Θ ψ z) z) :=
  Sutured.injective_of_isPositiveFrame (S.contMDiffAt_capMap F h hp).2

omit [RiemannSurface (middleLevel W f c)] in
/-- A point of the surface off the centre is on the disc or not. -/
theorem capMap_cases {z : middleLevel W f c} (hp : z ≠ E.symm 0) :
    (∃ u, u ≠ 0 ∧ u ∈ ball (0 : ℂ) 1 ∧ (z : W.carrier) = levelDisc W f δ c Θ ψ u ∧
      capMap W f δ c Θ ψ z = capPoint W f δ c Θ ψ u) ∨
    (z : W.carrier) ∉ levelDisc W f δ c Θ ψ '' ball 0 1 ∧ capMap W f δ c Θ ψ z = z := by
  by_cases hd : (z : W.carrier) ∈ levelDisc W f δ c Θ ψ '' ball 0 1
  · obtain ⟨u, hu, he⟩ := hd
    refine .inl ⟨u, fun h0 => hp ?_, hu, he.symm, by rw [← he]; exact h.capMap_levelDisc F hu⟩
    refine Subtype.ext ?_
    rw [S.eq_levelDisc 0 (mem_ball_self one_pos), smul_zero, ← he, h0]
  · exact .inr ⟨hd, IsLanded.capMap_eq_self fun hm =>
      hd (image_mono (closedBall_subset_ball (by norm_num)) hm)⟩

omit [RiemannSurface (middleLevel W f c)] in
/-- Off the centre the image has positive height. -/
theorem f_capMap_pos {z : middleLevel W f c} (hp : z ≠ E.symm 0) :
    0 < f (capMap W f δ c Θ ψ z) := by
  rcases S.capMap_cases F h hp with ⟨u, hu0, hu, -, he⟩ | ⟨-, he⟩
  · have hr := capRadius_mem ⟨norm_pos_iff.2 hu0, mem_ball_zero_iff.1 hu⟩
    have hh := capHeight_mem F.middle_pos hr.1
    rw [he, capPoint, h.f_landedPoint F ⟨hh.1.le, hh.2.trans_lt F.mem.2⟩
      (by rw [norm_capPolar hu0]; linarith [hr.2])]
    exact hh.1
  · rw [he, z.2.2]
    exact F.middle_pos

omit [RiemannSurface (middleLevel W f c)] in
/-- The map is injective off the centre. -/
theorem injOn_capMap :
    InjOn (fun z : middleLevel W f c => capMap W f δ c Θ ψ z) {E.symm 0}ᶜ := by
  have key : ∀ {a b : middleLevel W f c}, a ≠ E.symm 0 →
      capMap W f δ c Θ ψ a = capMap W f δ c Θ ψ b → ∀ u, u ≠ 0 → u ∈ ball (0 : ℂ) 1 →
      capMap W f δ c Θ ψ b = capPoint W f δ c Θ ψ u → (a : W.carrier) = levelDisc W f δ c Θ ψ u := by
    intro a b ha hab u hu0 hu hb
    rcases S.capMap_cases F h ha with ⟨u', hu'0, hu', ha', he⟩ | ⟨ha', he⟩
    · rw [he, hb] at hab
      rwa [h.injOn_capPoint F ⟨hu', hu'0⟩ ⟨hu, hu0⟩ hab] at ha'
    · -- the cap at full height is the disc
      rw [he, hb] at hab
      have hr := capRadius_mem ⟨norm_pos_iff.2 hu0, mem_ball_zero_iff.1 hu⟩
      have hh := capHeight_mem F.middle_pos hr.1
      have hn : ‖capPolar u‖ ≤ 3 / 4 := by rw [norm_capPolar hu0]; linarith [hr.2]
      have hf := h.f_landedPoint F (y := (capHeight c (capRadius ‖u‖), capPolar u))
        ⟨hh.1.le, hh.2.trans_lt F.mem.2⟩ hn
      have hc' : capHeight c (capRadius ‖u‖) = c :=
        hf.symm.trans ((congrArg f hab.symm).trans a.2.2)
      refine absurd ⟨(16 / 11 : ℝ) • capPolar u, ?_, ?_⟩ ha'
      · rw [mem_ball_zero_iff, norm_smul, norm_capPolar hu0, Real.norm_of_nonneg (by norm_num)]
        linarith [hr.2]
      · rw [levelDisc, smul_smul, show (11 / 16 : ℝ) * (16 / 11) = 1 by norm_num, one_smul, hab,
          capPoint, hc']
  intro a ha b hb hab
  rcases S.capMap_cases F h hb with ⟨u, hu0, hu, hb', he⟩ | ⟨-, he⟩
  · exact Subtype.ext ((key ha hab u hu0 hu he).trans hb'.symm)
  · rcases S.capMap_cases F h ha with ⟨u, hu0, hu, ha', he'⟩ | ⟨-, he'⟩
    · exact Subtype.ext (ha'.trans (key hb hab.symm u hu0 hu he').symm)
    · exact Subtype.ext (he'.symm.trans (hab.trans he))

omit [RiemannSurface (middleLevel W f c)] in
/-- At the centre the height of the map tends to zero. -/
theorem tendsto_f_capMap :
    Tendsto (fun z : middleLevel W f c => f (capMap W f δ c Θ ψ z)) (𝓝[≠] E.symm 0) (𝓝 0) := by
  have h0 : (0 : ℂ) ∈ E.target := by rw [S.target]; exact mem_ball_self one_pos
  have hp : E.symm 0 ∈ E.source := E.map_target h0
  have hcont : ContinuousAt (fun z => capHeight c (capRadius ‖(31 / 32 : ℝ) • E z‖)) (E.symm 0) :=
    ((contDiff_capHeight c).continuous.comp contDiff_capRadius.continuous).continuousAt.comp
      ((E.continuousAt hp).const_smul (31 / 32 : ℝ)).norm
  have hval : capHeight c (capRadius ‖(31 / 32 : ℝ) • E (E.symm 0)‖) = 0 := by
    rw [E.right_inv h0, smul_zero, norm_zero, capRadius_zero, capHeight_half]
  refine (hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (E.open_source.mem_nhds hp), self_mem_nhdsWithin]
    with z hz hzp
  obtain ⟨hu, he⟩ := S.levelDisc_apply hz
  have hu0 := scaled_ne_zero hz hzp
  have hr := capRadius_mem ⟨norm_pos_iff.2 hu0, mem_ball_zero_iff.1 hu⟩
  have hh := capHeight_mem F.middle_pos hr.1
  rw [← he, h.capMap_levelDisc F hu, capPoint,
    h.f_landedPoint F ⟨hh.1.le, hh.2.trans_lt F.mem.2⟩
      (by rw [norm_capPolar hu0]; linarith [hr.2])]

/-- **The punctured surface is embedded.** -/
theorem isEmbedding_capMap : Topology.IsEmbedding
    (({E.symm 0}ᶜ : Set (middleLevel W f c)).domRestrict
      fun z : middleLevel W f c => capMap W f δ c Θ ψ z) := by
  have := F.compactSpace_middleLevel
  set p := E.symm 0
  set g : middleLevel W f c → W.carrier := fun z => capMap W f δ c Θ ψ z
  have hc : ∀ z, z ≠ p → ContinuousAt g z := fun z hz =>
    (S.contMDiffAt_capMap F h hz).1.continuousAt
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.1 (continuous_iff_continuousAt.2 fun z =>
    (hc z z.2).comp continuous_subtype_val.continuousAt)) ?_⟩,
    fun a b e => Subtype.ext (S.injOn_capMap F h a.2 b.2 e)⟩
  refine (TopologicalSpace.le_def).2 fun U hU => ?_
  obtain ⟨V, hV, rfl⟩ := hU
  -- the complement is closed in the image, the height being positive off the centre
  refine ⟨(closure (g '' (Vᶜ \ {p})))ᶜ, isClosed_closure.isOpen_compl, ?_⟩
  ext z
  simp only [mem_preimage, mem_compl_iff, domRestrict_apply]
  constructor
  · exact fun hz => by_contra fun hzV => hz (subset_closure ⟨z, ⟨hzV, z.2⟩, rfl⟩)
  intro hzV hmem
  rw [mem_closure_iff_clusterPt, ← Filter.map_principal (f := g),
    ← mapClusterPt_def] at hmem
  obtain ⟨U, hUle, hUt⟩ := mapClusterPt_iff_ultrafilter.1 hmem
  obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds U (by simp)
  have hUc : (Vᶜ \ {p}) ∈ U := hUle (mem_principal_self _)
  by_cases hyp : y = p
  · subst hyp
    have h1 : Tendsto (fun x => f (g x)) U (𝓝 0) :=
      (S.tendsto_f_capMap F h).mono_left (le_inf hy (le_principal_iff.2
        (Filter.mem_of_superset hUc fun x hx => hx.2)))
    have h2 : Tendsto (fun x => f (g x)) U (𝓝 (f (g z))) :=
      (F.height.contMDiff.continuous.tendsto _).comp hUt
    exact (S.f_capMap_pos F h z.2).ne' (tendsto_nhds_unique h2 h1)
  · have h1 : g y = g z := tendsto_nhds_unique ((hc y hyp).tendsto.mono_left hy) hUt
    have hyz : y = z := S.injOn_capMap F h hyp z.2 h1
    obtain ⟨x, hxV, hx, -⟩ := U.nonempty_of_mem
      (Filter.inter_mem (hy (hV.mem_nhds (hyz ▸ hzV))) hUc)
    exact hx hxV

omit [RiemannSurface (middleLevel W f c)] in
/-- **The image of the punctured surface and the marked circle is the common surface.** -/
theorem image_capMap :
    (fun z : middleLevel W f c => capMap W f δ c Θ ψ z) '' {E.symm 0}ᶜ ∪
      (range fun t => column W f δ c Θ 0 (ψ (PointedMatchedCircle.Surface.markedCircle Z t))) =
    fingerSurface W f δ c Θ ψ := by
  have hc := F.middle_pos
  have hmc : ∀ t, PointedMatchedCircle.Surface.markedCircle Z t =
      Z.planePoint (((1 / 2 : ℝ) : ℂ) * Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)) :=
    fun t => Z.polar_eq_planePoint ⟨by norm_num, by norm_num⟩ t
  ext q
  constructor
  · rintro (⟨z, hz, rfl⟩ | ⟨t, rfl⟩)
    · rcases S.capMap_cases F h hz with ⟨u, hu0, hu, -, he⟩ | ⟨hd, he⟩
      · have hr := capRadius_mem ⟨norm_pos_iff.2 hu0, mem_ball_zero_iff.1 hu⟩
        have hn : ‖conj (capPolar u)‖ = capRadius ‖u‖ := by
          rw [Complex.norm_conj, norm_capPolar hu0]
        rcases le_or_gt (capRadius ‖u‖) (5 / 8) with h5 | h5
        · refine .inr ⟨_, ⟨conj (capPolar u), ⟨mem_closedBall_zero_iff.2 (hn ▸ h5), fun hb => ?_⟩,
            rfl⟩, ?_⟩
          · linarith [mem_ball_zero_iff.1 hb, hr.1]
          · show column W f δ c Θ _ _ = capMap W f δ c Θ ψ z
            rw [he, fingerTop_planePoint c ψ (hn ▸ by linarith), hn,
              floorHeight_of_half_lt hc hr.1]
            rfl
        · have he' : capMap W f δ c Θ ψ z =
              column W f δ c Θ c (ψ (Z.planePoint (conj (capPolar u)))) := by
            rw [he, capPoint, capHeight_of_le c h5.le]
            rfl
          have hmem : ∀ {w : ℂ}, ‖w‖ ≤ 3 / 4 →
              (c, ψ (Z.planePoint w)) ∈ columnDomain W f δ low high Θ := fun hw =>
            F.middle_mem_domain (h.disc_notMem _ hw) (right_mem_Icc.2 hc.le) |> fun hd => hd
          refine .inl ⟨(congrArg f he').trans (F.f_column (hmem (hn ▸ by linarith [hr.2]))), ?_⟩
          rintro ⟨x, ⟨w, hw, rfl⟩, hx⟩
          rw [mem_ball_zero_iff] at hw
          have h1 := F.injOn_column (hmem (by linarith)) (hmem (hn ▸ by linarith [hr.2]))
            (hx.trans he')
          have h2 := Z.eq_of_planePoint_eq (by linarith) (hn ▸ by linarith [hr.2])
            (ψ.injective (congrArg Prod.snd h1))
          rw [h2, hn] at hw
          linarith
      · refine .inl ⟨(congrArg f he).trans z.2.2, ?_⟩
        rintro ⟨x, ⟨w, hw, rfl⟩, hx⟩
        refine hd ⟨(16 / 11 : ℝ) • conj w, ?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_smul, Complex.norm_conj, Real.norm_of_nonneg (by norm_num)]
          linarith [mem_ball_zero_iff.1 hw]
        · rw [levelDisc, smul_smul, show (11 / 16 : ℝ) * (16 / 11) = 1 by norm_num, one_smul,
            landedPoint, Complex.conj_conj]
          exact hx.trans he
    · refine .inr ⟨_, ⟨((1 / 2 : ℝ) : ℂ) * Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I),
        ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · exact mem_closedBall_zero_iff.2 (le_of_eq_of_le
          (show ‖((1 / 2 : ℝ) : ℂ) * Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)‖ = 1 / 2 by
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
              Complex.norm_of_nonneg (by norm_num)]) (by norm_num))
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_of_nonneg (by norm_num)]
        exact lt_irrefl _
      · show column W f δ c Θ _ _ = column W f δ c Θ 0 _
        have hn : ‖((1 / 2 : ℝ) : ℂ) * Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)‖ = 1 / 2 := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
            Complex.norm_of_nonneg (by norm_num)]
        rw [fingerTop_planePoint c ψ (hn.trans_le (by norm_num)), hn, floorHeight_of_le_half hc le_rfl, hmc]
  · rintro (⟨hq, hnot⟩ | ⟨_, ⟨w, ⟨hw, hw'⟩, rfl⟩, rfl⟩)
    · refine .inl ?_
      set z : middleLevel W f c := ⟨q, F.middle_mem_interior hq, hq⟩
      by_cases hd : q ∈ levelDisc W f δ c Θ ψ '' ball 0 1
      · obtain ⟨u, hu, he⟩ := hd
        have hlow : 5 / 8 ≤ ‖(11 / 16 : ℝ) • u‖ := not_lt.1 fun hlt => hnot
          ⟨_, ⟨conj ((11 / 16 : ℝ) • u), mem_ball_zero_iff.2 (by rwa [Complex.norm_conj]), rfl⟩, he⟩
        have hhigh : ‖(11 / 16 : ℝ) • u‖ < 11 / 16 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          linarith [mem_ball_zero_iff.1 hu]
        obtain ⟨u', ⟨hu', hu'0⟩, hpu, hru⟩ :=
          exists_capPolar_eq (w := (11 / 16 : ℝ) • u) ⟨by linarith, hhigh⟩
        have hm := (h.levelDisc_mem F hu')
        refine ⟨⟨_, hm⟩, fun h0 => hu'0 ?_, ?_⟩
        · have h1 : levelDisc W f δ c Θ ψ u' = levelDisc W f δ c Θ ψ 0 := by
            simpa [S.eq_levelDisc 0 (mem_ball_self one_pos)] using congrArg Subtype.val h0
          exact h.injOn_levelDisc F hu' (mem_ball_self one_pos) h1
        · show capMap W f δ c Θ ψ (levelDisc W f δ c Θ ψ u') = q
          rw [h.capMap_levelDisc F hu', capPoint, hpu, hru, capHeight_of_le c hlow, ← he]
          rfl
      · refine ⟨z, fun h0 => hd ⟨0, mem_ball_self one_pos, ?_⟩,
          IsLanded.capMap_eq_self fun hm => hd (image_mono (closedBall_subset_ball (by norm_num)) hm)⟩
        have := congrArg Subtype.val (show z = E.symm 0 from h0)
        simpa [S.eq_levelDisc 0 (mem_ball_self one_pos)] using this.symm
    · have hwb : ‖w‖ ≤ 5 / 8 := mem_closedBall_zero_iff.1 hw
      have htop := fingerTop_planePoint c ψ (z := w) (by linarith)
      show column W f δ c Θ (fingerTop c ψ (ψ (Z.planePoint w))) (ψ (Z.planePoint w)) ∈ _
      rcases (not_lt.1 fun hl => hw' (mem_ball_zero_iff.2 hl) : 1 / 2 ≤ ‖w‖).eq_or_lt with h1 | h1
      · refine .inr ⟨Complex.arg w / (2 * π), ?_⟩
        have hwe : ((1 / 2 : ℝ) : ℂ) *
            Complex.exp (((2 * π * (Complex.arg w / (2 * π)) : ℝ) : ℂ) * Complex.I) = w := by
          rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', h1]
          exact Complex.norm_mul_exp_arg_mul_I w
        simp only
        rw [hmc, hwe, htop, floorHeight_of_le_half hc h1.symm.le]
      · refine .inl ?_
        obtain ⟨u, ⟨hu, hu0⟩, hpu, hru⟩ := exists_capPolar_eq (w := conj w)
          ⟨by rwa [Complex.norm_conj], by rw [Complex.norm_conj]; linarith⟩
        refine ⟨⟨_, h.levelDisc_mem F hu⟩, fun h0 => hu0 ?_, ?_⟩
        · have h2 : levelDisc W f δ c Θ ψ u = levelDisc W f δ c Θ ψ 0 := by
            simpa [S.eq_levelDisc 0 (mem_ball_self one_pos)] using congrArg Subtype.val h0
          exact h.injOn_levelDisc F hu (mem_ball_self one_pos) h2
        · show capMap W f δ c Θ ψ (levelDisc W f δ c Θ ψ u) = _
          rw [h.capMap_levelDisc F hu, capPoint, hpu, hru, Complex.norm_conj, htop,
            floorHeight_of_half_lt hc h1, landedPoint, Complex.conj_conj]

omit [RiemannSurface (middleLevel W f c)] in
/-- **The ends of the rays tend to the marked circle**, the turn `t` going clockwise. -/
theorem continuousOn_capMap_polar :
    ContinuousOn (fun a : ℝ × ℝ => if a.2 = 0 then
        column W f δ c Θ 0 (ψ (PointedMatchedCircle.Surface.markedCircle Z a.1))
      else capMap W f δ c Θ ψ
        (E.symm ((a.2 : ℂ) * Complex.exp (((-(2 * π * a.1) : ℝ) : ℂ) * Complex.I))))
      (Icc 0 1 ×ˢ Ico 0 1) := by
  have hc := F.middle_pos
  set r : ℝ × ℝ → ℝ := fun a => capRadius (31 / 32 * a.2)
  set g : ℝ × ℝ → ℝ × ℂ := fun a =>
    (capHeight c (r a), (r a : ℂ) * Complex.exp (((-(2 * π * a.1) : ℝ) : ℂ) * Complex.I))
  have hr : Continuous r := contDiff_capRadius.continuous.comp (continuous_const.mul continuous_snd)
  have hg : Continuous g := by
    refine ((contDiff_capHeight c).continuous.comp hr).prodMk
      ((Complex.continuous_ofReal.comp hr).mul (Complex.continuous_exp.comp ?_))
    fun_prop
  have hrm : ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, 1 / 2 ≤ r a ∧ r a < 11 / 16 := fun a ha => by
    rcases ha.2.1.eq_or_lt with h0 | h0
    · simp only [r, ← h0, mul_zero, capRadius_zero]
      norm_num
    · have := capRadius_mem (s := 31 / 32 * a.2) ⟨by positivity, by linarith [ha.2.2]⟩
      exact ⟨this.1.le, this.2⟩
  have hmaps : MapsTo g (Icc 0 1 ×ˢ Ico 0 1) (Ico 0 high ×ˢ closedBall (0 : ℂ) (3 / 4)) :=
    fun a ha => by
      obtain ⟨h1, h2⟩ := hrm a ha
      refine ⟨?_, mem_closedBall_zero_iff.2 ?_⟩
      · rcases h1.eq_or_lt with h3 | h3
        · simp only [g, ← h3, capHeight_half]
          exact ⟨le_rfl, hc.trans F.mem.2⟩
        · exact ⟨(capHeight_mem hc h3).1.le, (capHeight_mem hc h3).2.trans_lt F.mem.2⟩
      · simp only [g]
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_of_nonneg (by linarith)]
        linarith
  refine ((h.continuousOn_landedPoint F).comp hg.continuousOn hmaps).congr fun a ha => ?_
  have hexp : conj (Complex.exp (((-(2 * π * a.1) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((2 * π * a.1 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf
  simp only [comp_apply]
  split_ifs with h0
  · rw [landedPoint, show (g a).1 = 0 by
      simp only [g, r, h0, mul_zero, capRadius_zero, capHeight_half]]
    simp only [g, r, h0, mul_zero, capRadius_zero, map_mul, Complex.conj_ofReal, hexp]
    rw [PointedMatchedCircle.Surface.markedCircle, Z.polar_eq_planePoint ⟨by norm_num,
      by norm_num⟩]
  · have hpos : 0 < a.2 := lt_of_le_of_ne ha.2.1 (Ne.symm h0)
    set w := (a.2 : ℂ) * Complex.exp (((-(2 * π * a.1) : ℝ) : ℂ) * Complex.I)
    have hw : ‖w‖ = a.2 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hpos.le]
    have hwb : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hw ▸ ha.2.2)
    have hu : (31 / 32 : ℝ) • w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_smul, hw, Real.norm_of_nonneg (by norm_num)]
      linarith [ha.2.2]
    have hn : ‖(31 / 32 : ℝ) • w‖ = 31 / 32 * a.2 := by
      rw [norm_smul, hw, Real.norm_of_nonneg (by norm_num)]
    rw [S.eq_levelDisc _ hwb, h.capMap_levelDisc F hu, capPoint, hn]
    refine congrArg (landedPoint W f δ c Θ ψ) (Prod.ext rfl ?_)
    rw [capPolar, hn]
    simp only [g, r, w, Complex.real_smul]
    push_cast
    have hne : (a.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0
    field_simp

/-- **The vertical direction points into the upper part.** -/
theorem exists_coorientation {z : middleLevel W f c} (hp : z ≠ E.symm 0) :
    ∃ γ : ℝ → W.carrier, γ 0 = capMap W f δ c Θ ψ z ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ upperPart W f δ c Θ ψ) ∧
      MDifferentiableAt 𝓘(ℝ) (𝓡∂ 3) γ 0 ∧
      Sutured.IsPositiveFrame W.orientation (capMap W f δ c Θ ψ z)
        ![mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun z : middleLevel W f c => capMap W f δ c Θ ψ z) z (1 : ℂ),
          mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun z : middleLevel W f c => capMap W f δ c Θ ψ z) z Complex.I,
          (mfderiv 𝓘(ℝ) (𝓡∂ 3) γ 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))] := by
  have hfr := (S.contMDiffAt_capMap F h hp).2
  suffices hγ : ∃ (γ : ℝ → W.carrier) (s : ℝ), 0 < s ∧ γ 0 = capMap W f δ c Θ ψ z ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ upperPart W f δ c Θ ψ) ∧ MDifferentiableAt 𝓘(ℝ) (𝓡∂ 3) γ 0 ∧
      (mfderiv 𝓘(ℝ) (𝓡∂ 3) γ 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
        s • (v (capMap W f δ c Θ ψ z) : EuclideanSpace ℝ (Fin 3)) by
    obtain ⟨γ, s, hs, h1, h2, h3, h4⟩ := hγ
    refine ⟨γ, h1, h2, h3, ?_⟩
    rw [h4]
    exact isPositiveFrame_rotate hfr hs
  rcases S.capMap_cases F h hp with ⟨u, hu0, hu, -, he⟩ | ⟨-, he⟩
  · -- up the column
    set a := capHeight c (capRadius ‖u‖)
    set x := ψ (Z.planePoint (conj (capPolar u)))
    have hr := capRadius_mem ⟨norm_pos_iff.2 hu0, mem_ball_zero_iff.1 hu⟩
    have hh : a ∈ Ioc 0 c := capHeight_mem F.middle_pos hr.1
    have hn : ‖conj (capPolar u)‖ = capRadius ‖u‖ := by rw [Complex.norm_conj, norm_capPolar hu0]
    have hdom : ∀ t ∈ Ico 0 high, (t, x) ∈ columnDomain W f δ low high Θ := fun t ht =>
      .inr ⟨ht, h.disc_notMem _ (hn ▸ by linarith [hr.2])⟩
    obtain ⟨s, hs, hd⟩ := F.exists_hasMFDerivAt_column (a := (a, x))
      (hdom a ⟨hh.1.le, hh.2.trans_lt F.mem.2⟩) hh.1
    have hsh : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => a + t) 0
        (ContinuousLinearMap.id ℝ ℝ) :=
      hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id (0 : ℝ)).const_add a)
    have hγ := (show HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun t => column W f δ c Θ t x) (a + 0) _ by
      rw [add_zero]; exact hd).comp 0 hsh
    refine ⟨fun t => column W f δ c Θ (a + t) x, s, hs,
      show column W f δ c Θ (a + 0) x = _ by rw [add_zero, he]; rfl, ?_,
      hγ.mdifferentiableAt, ?_⟩
    · rcases hh.2.eq_or_lt with hac | hac
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < high - c by linarith [F.mem.2]))]
          with t ht ht'
        rw [mem_Ioi] at ht
        rw [mem_Iio] at ht'
        refine .inl ?_
        show c ≤ f _
        rw [F.f_column (hdom _ ⟨by linarith [hh.1], by linarith⟩)]
        linarith
      · have h5 : capRadius ‖u‖ ≤ 5 / 8 := le_of_not_gt fun h5 =>
          hac.ne (capHeight_of_le c h5.le)
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 hac))] with t ht ht'
        rw [mem_Ioi] at ht
        rw [mem_Iio] at ht'
        refine .inr ⟨(a + t, x), ⟨⟨_, mem_closedBall_zero_iff.2 (hn ▸ h5), rfl⟩, ?_, by linarith⟩,
          rfl⟩
        show fingerTop c ψ x ≤ a + t
        rw [fingerTop_planePoint c ψ (hn ▸ by linarith), hn,
          floorHeight_of_half_lt F.middle_pos hr.1]
        linarith
    · rw [he]
      exact (DFunLike.congr_fun hγ.mfderiv (1 : ℝ)).trans (one_smul ℝ _)
  · -- along the flow
    have hv : v' (z : W.carrier) = v (z : W.carrier) := F.eq_field _ (by
      rw [z.2.2]; linarith [F.lt_middle, F.height.pos])
    have hd := F.flow.isMIntegralCurve (z : W.carrier) 0
    refine ⟨fun t => Θ t z, 1, one_pos, (F.flow.map_zero _).trans he.symm, ?_,
      hd.mdifferentiableAt, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine .inl ?_
      have h1 := F.flow.monotone_height (z : W.carrier) (mem_Ioi.1 ht).le
      simp only [F.flow.map_zero, z.2.2] at h1
      show c ≤ f _
      linarith
    · rw [hd.mfderiv, he, one_smul]
      have key : ∀ q, q = (z : W.carrier) →
          (v' q : EuclideanSpace ℝ (Fin 3)) = v (z : W.carrier) := by rintro q rfl; exact hv
      exact (one_smul ℝ _).trans (key _ (F.flow.map_zero _))

end IsMiddleSurface

end BorderedFloer
