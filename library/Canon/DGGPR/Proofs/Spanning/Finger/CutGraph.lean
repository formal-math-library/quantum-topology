/-
The graph over the surface under a finger.
-/
import Canon.DGGPR.Proofs.Spanning.Finger.CutWindow
import Canon.DGGPR.Proofs.Spanning.Finger.EndTransfer
import Canon.Lemmas.DGGPR.LawsHold.CollarAbsorption

/-!
# The cut graph

The cut drawing, embedded by the chart followed by the shift, is a graph from the incoming
surface to the surface under the finger.  Its figure is the shifted figure of the given graph
without the arch up to height `1`.

## Main results

* `DGGPR.Finger.Site.IsPushedDown.exists_cutGraph`: the cut graph and its figure.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Manifold
open CGP (planeEuclid)

noncomputable section

universe v u

namespace DGGPR.Finger

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A point of a drawing is a point of its figure or of a square of its figure. -/
theorem mem_support_iff_figure {A B : Boundary C} (D : Diagram A B) {x : ℝ × ℝ × ℝ} :
    x ∈ D.support ↔ (∃ w ∈ D.figure.1, w.1 = x) ∨ ∃ w ∈ D.figure.2, x ∈ range w.1 := by
  constructor
  · rintro (hx | hx)
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hx
      exact Or.inl ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact Or.inr ⟨_, ⟨c, rfl⟩, ⟨q, hq⟩, rfl⟩
  · rintro (⟨_, ⟨r, s, hs, a, -, b, -, c, rfl⟩, rfl⟩ | ⟨_, ⟨c, rfl⟩, ⟨q, hq⟩, rfl⟩)
    · exact Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩)
    · exact Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩)

variable {R S : DecoratedSurface C} {W : BordismB R.surface S.surface} {σ : Site S}
  {T : CobordismGraph (S := R) (S' := S) W}

/-- A leg of the cut drawing is a product near the top face. -/
theorem Column.isProductEnd_newEnd (col : Column σ T) {Ψ : W.carrier → W.carrier}
    {N : Set (ℝ × ℝ × ℝ)}
    (hΨ : ∀ p : E3, 0 ≤ p 2 → Ψ (σ.outWindow W p) = σ.outWindow W (legShift p))
    (hN : ∀ z ∈ openCube, col.shift.symm z ∈ T.nhd →
      (∀ p : E3, 0 < p 2 → 0 < legShift p 2 →
        T.chart col.nonempty_nhd (col.shift.symm z) = σ.outWindow W p → z ∈ N))
    (top : Bool) :
    IsProductEnd W.outCollar N (fun z => Ψ (T.chart col.nonempty_nhd (col.shift.symm z))) true
      (col.newEnd top) (σ.mark top) := by
  set b₁ := outward top * √(1 / 2)
  set p₀ : E3 := !₂[0, outward top, 0]
  have hp₀ : legShift.symm p₀ = arch b₁ := by
    have h := legShift_leg top 1
    rw [lower_one] at h
    rw [arch_foot, show p₀ = legShift !₂[0, outward top, 1] from h.symm, legShift.symm_apply_apply]
  obtain ⟨O₁, hO₁s, hO₁o, hO₁⟩ := mem_nhds_iff.1 (col.eventually_chart b₁
    (by rw [arch_foot]; simp only [Matrix.cons_val]; norm_num))
  set O := legShift.symm ⁻¹' (O₁ ∩ {p : E3 | 0 < p 2})
  have hO : IsOpen O := (hO₁o.inter (isOpen_Ioi.preimage
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)).preimage legShift.symm.continuous
  have hp₀O : p₀ ∈ O := by
    show legShift.symm p₀ ∈ O₁ ∩ _
    rw [hp₀]
    exact ⟨hO₁, lt_of_lt_of_le (by norm_num) (two_thirds_le_arch_height b₁)⟩
  set b := OpenPartialHomeomorph.univBall (0 : E2) col.width
  set inv : ℝ × ℝ → E2 := fun q => b.symm (planeEuclid (q - col.center))
  set m : E2 → ℝ × ℝ :=
    fun a => (col.center.1 + squash col.width a 0, col.center.2 + squash col.width a 1)
  have hm : ∀ a, planeEuclid (m a - col.center) = squash col.width a := fun a => by
    ext i
    fin_cases i <;> simp [m]
  have hminv : ∀ a, inv (m a) = a := fun a => by
    show b.symm (planeEuclid (m a - col.center)) = a
    rw [hm]
    exact b.left_inv (by simp [b, OpenPartialHomeomorph.univBall_source])
  set U₀ : Set (ℝ × ℝ) := (fun q => planeEuclid (q - col.center)) ⁻¹' Metric.ball 0 col.width
  have hU₀ : IsOpen U₀ := Metric.isOpen_ball.preimage (by fun_prop)
  have hmU : m (Site.legFoot top) ∈ U₀ := by
    show planeEuclid (m (Site.legFoot top) - col.center) ∈ Metric.ball (0 : E2) col.width
    rw [hm]
    exact squash_mem_ball col.width_pos _
  have hinv : ∀ q ∈ U₀, ContDiffAt ℝ ∞ inv q := fun q hq =>
    (OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt
      (Metric.isOpen_ball.mem_nhds hq)).comp q
      ((planeEuclid : (ℝ × ℝ) →L[ℝ] E2).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
  set J : (ℝ × ℝ) × ℝ → E3 := fun z =>
    z.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) + planeIncl (inv z.1)
  have hJ : J ⁻¹' O ∈ 𝓝 (m (Site.legFoot top), (0 : ℝ)) := by
    have hc : ContinuousAt J (m (Site.legFoot top), (0 : ℝ)) :=
      (continuousAt_snd.smul continuousAt_const).add (planeIncl.continuous.continuousAt.comp
        (ContinuousAt.comp (g := inv) (f := Prod.fst) (x := (m (Site.legFoot top), (0 : ℝ)))
          (hinv _ hmU).continuousAt continuousAt_fst))
    refine hc.preimage_mem_nhds (hO.mem_nhds ?_)
    convert hp₀O using 1
    simp only [J, hminv]
    ext i
    fin_cases i <;> simp [p₀, Site.legFoot, planeIncl]
  obtain ⟨U₁, hU₁, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hJ
  obtain ⟨U₂, hU₂s, hU₂, hmU₂⟩ := mem_nhds_iff.1 hU₁
  obtain ⟨δ, hδ, hVδ⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨rfl, rfl, fun q => σ.plane (inv q), col.height, U₀ ∩ U₂, δ, hU₀.inter hU₂,
    ⟨hmU, hmU₂⟩, hδ, col.contDiff_height.continuous.continuousOn,
    fun u hu => ⟨col.height_pos u, col.height_lt_one hu.1⟩, ?_, ?_, ?_, fun q hq u hu => ?_⟩
  · rw [show level true = col.height 0 from col.height_zero.symm]
    exact (col.contDiff_height.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  · show σ.plane (inv (m (Site.legFoot top))) = σ.plane (Site.legFoot top)
    rw [hminv]
  · have hmd : HasFDerivAt m
        (((EuclideanSpace.proj (0 : Fin 2)).comp
          (fderiv ℝ (squash col.width) (Site.legFoot top))).prod
          ((EuclideanSpace.proj (1 : Fin 2)).comp
            (fderiv ℝ (squash col.width) (Site.legFoot top)))) (Site.legFoot top) := by
      have hs := ((contDiff_squash col.width).differentiable (by simp) (Site.legFoot top)).hasFDerivAt
      exact (((EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp _ hs).const_add _).prodMk
        (((EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp _ hs).const_add _)
    have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => σ.plane (inv q))
        (m (Site.legFoot top)) :=
      (σ.contMDiff_plane.mdifferentiableAt (by simp)).comp _
        ((hinv _ hmU).differentiableAt (by simp)).mdifferentiableAt
    have h := congrArg (fun f => mfderiv (𝓡 2) (𝓡 2) f (Site.legFoot top)
      (EuclideanSpace.single 0 1 : E2))
      (funext fun a => congrArg σ.plane (hminv a) :
        (fun q => σ.plane (inv q)) ∘ m = σ.plane)
    rw [mfderiv_comp (Site.legFoot top) hg hmd.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv (f := m), hmd.fderiv] at h
    exact h
  · have hp : J (q, u) ∈ O := hUV (show (q, u) ∈ U₁ ×ˢ V from ⟨hU₂s hq.2,
      hVδ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu.1]; exact hu.2)⟩)
    set p := J (q, u)
    have hp2 : p 2 = u := by simp [p, J, planeIncl]
    have hpl : planePart p = inv q := by
      ext i
      fin_cases i <;> simp [p, J, planeIncl]
    have hz : (q.1, q.2, col.height u) = col.cube p := by
      have h : squash col.width (inv q) = planeEuclid (q - col.center) :=
        b.right_inv (by
          rw [OpenPartialHomeomorph.univBall_target (0 : E2) col.width_pos]
          exact hq.1)
      simp [Column.cube, windowMap, hpl, hp2, h]
    obtain ⟨h1, h2⟩ := hO₁s hp.1
    have hpos : 0 < legShift (legShift.symm p) 2 := by
      rw [legShift.apply_symm_apply, hp2]
      exact hu.1
    rw [hz]
    show _ ∧ Ψ (T.chart col.nonempty_nhd (col.shift.symm (col.cube p))) = _
    rw [col.shift_symm_cube]
    refine ⟨hN _ (col.cube_mem_openCube (hp2 ▸ hu.1)) (by rw [col.shift_symm_cube]; exact h1)
      _ hp.2 hpos (by rw [col.shift_symm_cube]; exact h2), ?_⟩
    rw [show T.chart col.nonempty_nhd (col.cube (legShift.symm p)) = _ from h2, hΨ _ (le_of_lt hp.2), legShift.apply_symm_apply]
    show W.outCollar (halfLineMk (p 2), σ.plane (planePart p)) = _
    rw [hp2, hpl]

variable (hpd : σ.IsPushedDown T)

include hpd

/-- **The cut graph**, with the shift that embeds it. -/
theorem Site.IsPushedDown.exists_cutGraph :
    ∃ (T' : CobordismGraph (S := R) (S' := σ.surface) W) (Ψ : W.carrier → W.carrier),
      (∀ p : E3, 0 ≤ p 2 → Ψ (σ.outWindow W p) = σ.outWindow W (legShift p)) ∧
      (∀ w ∉ σ.shiftRange W, Ψ =ᶠ[𝓝 w] id) ∧
      (∀ z ∈ T.figure.1, z.1 ∉ σ.cutSet W →
        MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Ψ z.1) ∧
      T'.figure.1 = (BordismFigure.map Ψ
        ({z ∈ T.figure.1 | z.1 ∉ σ.cutSet W}, (∅ : Set ((unitSquare → W.carrier) × Arrow C)))).1 ∧
      T'.figure.2 = T.figure.2 := by
  obtain ⟨col⟩ := hpd.exists_column
  obtain ⟨Ψ, Z, hZ, hZe, hΨw, hΨid, hΨinj, hΨd⟩ := σ.exists_windowShift W legShift
    isCompact_legSupport (fun _ h => legShift_of_notMem h) det_fderiv_legShift_pos
  have hΨid' : ∀ w ∉ σ.shiftRange W, Ψ =ᶠ[𝓝 w] id := hΨid
  have hZsub : Z ⊆ σ.shiftRange W := by
    rw [hZe]
    exact image_mono inter_subset_left
  obtain ⟨D', hD'⟩ := col.exists_cutDiagram
  set φ := T.chart col.nonempty_nhd
  set removed := T.diagram.strand col.ribbon ''
    Ioo (col.cut !T.diagram.graph.dir col.ribbon) (col.cut (T.diagram.graph.dir col.ribbon))
  set N : Set (ℝ × ℝ × ℝ) := openCube ∩ col.shift.symm ⁻¹' (T.nhd ∩ φ ⁻¹' Zᶜ)
  have hNo : IsOpen N := isOpen_openCube.inter
    (((T.contMDiffOn_chart _).continuousOn.isOpen_inter_preimage T.isOpen_nhd
      hZ.isOpen_compl).preimage col.shift.symm.continuous)
  -- the points of the cut drawing
  have hpoints : ∀ z ∈ D'.support, ∃ y ∈ T.diagram.support, y ∉ removed ∧ col.shift y = z := by
    intro z hz
    rcases (mem_support_iff_figure D').1 hz with ⟨w, hw, rfl⟩ | ⟨w, hw, hzw⟩
    · rw [hD'] at hw
      obtain ⟨v, ⟨hv, hvr⟩, rfl⟩ := hw
      exact ⟨v.1, (mem_support_iff_figure T.diagram).2 (Or.inl ⟨v, hv, rfl⟩), hvr, rfl⟩
    · rw [hD'] at hw
      obtain ⟨_, ⟨c, rfl⟩, rfl⟩ := hw
      obtain ⟨q, rfl⟩ := hzw
      refine ⟨T.diagram.plaque c q.1, Or.inr (mem_iUnion.2 ⟨c, q.1, q.2, rfl⟩), ?_, rfl⟩
      rintro ⟨u, hu, e⟩
      obtain ⟨b, hb, rfl⟩ := col.exists_of_mem_Icc (Ioo_subset_Icc_self hu)
      rw [(col.strand_time b (lt_of_le_of_lt hb (by norm_num))).1] at e
      refine col.plaque_ne c q.1 q.2 _ ?_ e.symm
      linarith [not_lt.1 fun h => not_lt.2 hb ((one_lt_arch_height_iff b).1 h)]
  have hsub : D'.support ∩ openCube ⊆ N := by
    rintro z ⟨hz, hzc⟩
    obtain ⟨y, hy, hyr, rfl⟩ := hpoints z hz
    obtain ⟨h1, h2⟩ := hpd.chart_notMem col hZe hy hzc hyr
    refine ⟨hzc, ?_⟩
    show col.shift.symm (col.shift y) ∈ T.nhd ∩ φ ⁻¹' Zᶜ
    rw [col.shift.symm_apply_apply]
    exact ⟨T.support_subset_nhd ⟨hy, h1⟩, h2⟩
  set χ : ℝ × ℝ × ℝ → W.carrier := fun z => Ψ (φ (col.shift.symm z))
  have hχ : ∀ z ∈ N, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ z := fun z hz =>
    ((hΨd _ hz.2.2).1).comp z (((T.contMDiffOn_chart col.nonempty_nhd).contMDiffAt
      (T.isOpen_nhd.mem_nhds hz.2.1)).comp z col.shift.symm.contMDiff.contMDiffAt)
  have hpres : ∀ z ∈ N,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt W.orientation
        χ z := fun z hz => by
    have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) col.shift.symm z := by
      set o := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
      have hid : o.PreservesAt o (⇑col.shift ∘ ⇑col.shift.symm) z := by
        rw [show (⇑col.shift ∘ ⇑col.shift.symm) = id from funext col.shift.apply_symm_apply]
        exact o.preservesAt_id z
      exact Manifold.Orientation.PreservesAt.of_comp_left (col.preserves_shift o _) hid
        (col.shift.mdifferentiable (by simp) _) (col.shift.symm.mdifferentiable (by simp) _)
    exact Manifold.Orientation.PreservesAt.comp (f := φ ∘ ⇑col.shift.symm) (g := Ψ) (x := z)
      (hΨd _ hz.2.2).2 ((T.preservesAt_chart col.nonempty_nhd _ hz.2.1).comp h1
      (T.mdifferentiableAt_chart _ hz.2.1) (col.shift.symm.mdifferentiable (by simp) _))
      (((hΨd _ hz.2.2).1).mdifferentiableAt (by simp))
      ((T.mdifferentiableAt_chart _ hz.2.1).comp z (col.shift.symm.mdifferentiable (by simp) _))
  -- the old ends
  have hold : ∀ (top : Bool) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)
      (F : ClosedOrientedManifold 2) (c : EuclideanHalfSpace 1 × F.carrier → W.carrier)
      (p : MarkedPoint C F) (P : Set F.carrier), a ∈ (if top then T.top else T.bottom).pts →
      Topology.IsOpenEmbedding c → IsClosed P → p.pt ∉ P →
      (∀ (u : ℝ) y, y ∉ P → c (halfLineMk u, y) ∉ σ.shiftRange W) →
      IsProductEnd c T.nhd φ top a p → IsProductEnd c N χ top a p := by
    intro top a F c p P ha hc hP hp hout h
    refine h.transfer hc (T.contMDiffOn_chart _).continuousOn
      (O := (col.cube '' legSupport)ᶜ ∩ {z | (z.1, z.2.1) ∈ openSquare}) ?_ hP hp ?_
    · refine inter_mem (col.isClosed_cube_legSupport.isOpen_compl.mem_nhds (col.face_notMem ha))
        (((isOpen_Ioo.prod isOpen_Ioo).preimage
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mem_nhds ?_)
      exact (if top then T.top else T.bottom).mem_openSquare a ha
    · rintro z ⟨hzK, hzs⟩ hzN hz01 u y hy he
      have hs : col.shift.symm z = z := col.shift_symm_of_notMem hzK
      have hw : φ z ∉ σ.shiftRange W := by
        rw [show φ z = _ from he]
        exact hout u y hy
      refine ⟨⟨⟨hzs, hz01⟩, ?_⟩, ?_⟩
      · show col.shift.symm z ∈ T.nhd ∩ φ ⁻¹' Zᶜ
        rw [hs]
        exact ⟨hzN, fun h => hw (hZsub h)⟩
      · show Ψ (φ (col.shift.symm z)) = φ z
        rw [hs]
        exact (hΨid' _ hw).self_of_nhds
  have hbot : ∀ a ∈ T.bottom.pts, ∀ p : MarkedPoint C R.surface,
      IsProductEnd W.inCollar T.nhd φ false a p → IsProductEnd W.inCollar N χ false a p :=
    fun a ha p => hold false a _ _ p ∅ ha W.isOpenEmbedding_inCollar isClosed_empty
      (notMem_empty _) fun u y _ ⟨_, _, e⟩ => W.inCollar_ne_outCollar _ _ e.symm
  have hPc : IsClosed (σ.plane '' (planePart '' legSupport)) :=
    ((isCompact_legSupport.image planePart.continuous).image
      σ.contMDiff_plane.continuous).isClosed
  have htop : ∀ a ∈ T.top.pts, ∀ p ∈ S.marks,
      IsProductEnd W.outCollar T.nhd φ true a p → IsProductEnd W.outCollar N χ true a p :=
    fun a ha p hp => hold true a _ _ p _ ha W.isOpenEmbedding_outCollar hPc
      (fun ⟨_, _, e⟩ => σ.plane_ne hp _ e) fun u y hy ⟨q, hq, e⟩ =>
        hy ⟨planePart q, mem_image_of_mem _ hq.1, (Prod.ext_iff.1 (W.injective_outCollar e)).2⟩
  have hnew : ∀ top, IsProductEnd W.outCollar N χ true (col.newEnd top) (σ.mark top) :=
    col.isProductEnd_newEnd hΨw fun z hz hzN p hp hTp he => by
      refine ⟨hz, hzN, fun hmem => ?_⟩
      rw [hZe] at hmem
      obtain ⟨p', ⟨⟨-, hp'⟩, hbad⟩, e⟩ := hmem
      obtain rfl := σ.injOn_outWindow W hp' (show 0 ≤ p 2 from hp.le) (e.trans he)
      rcases hbad with h | h
      exacts [h.not_gt hp, h.not_gt hTp]
  obtain ⟨z₀, hz₀⟩ : N.Nonempty := by
    obtain ⟨-, -, g, k, U, δ, -, haU, hδ, -, -, -, -, -, hq⟩ := hnew true
    exact ⟨_, (hq _ haU (δ / 2) ⟨by linarith, by linarith⟩).1⟩
  let T' : CobordismGraph (S := R) (S' := σ.surface) W :=
    { bottom := T.bottom
      top := col.newTop
      diagram := D'
      nhd := N
      chart := fun _ => χ
      isOpen_nhd := hNo
      support_subset_nhd := hsub
      contMDiffOn_chart := fun _ z hz => (hχ z hz).contMDiffWithinAt
      injOn_chart := fun _ z hz z' hz' e => col.shift.symm.injective
        (T.injOn_chart _ hz.2.1 hz'.2.1 (hΨinj hz.2.2 hz'.2.2 e))
      preservesAt_chart := fun _ => hpres
      bottom_end := fun a ha => by
        obtain ⟨p, hp, h, hprod⟩ := T.bottom_end a ha
        exact ⟨p, hp, ⟨z₀, hz₀⟩, hbot a ha p hprod⟩
      marks_bottom := fun p hp => by
        obtain ⟨a, ha, h, hprod⟩ := T.marks_bottom p hp
        exact ⟨a, ha, ⟨z₀, hz₀⟩, hbot a ha p hprod⟩
      top_end := fun a ha => by
        rcases col.mem_newTop.1 ha with ⟨top, rfl⟩ | ha
        · exact ⟨σ.mark top, σ.mem_marks_surface.2 (Or.inl ⟨top, rfl⟩), ⟨z₀, hz₀⟩, hnew top⟩
        · obtain ⟨p, hp, h, hprod⟩ := T.top_end a ha
          exact ⟨p, σ.mem_marks_surface.2 (Or.inr hp), ⟨z₀, hz₀⟩, htop a ha p hp hprod⟩
      marks_top := fun p hp => by
        rcases σ.mem_marks_surface.1 hp with ⟨top, rfl⟩ | hp
        · exact ⟨_, col.mem_newTop.2 (Or.inl ⟨top, rfl⟩), ⟨z₀, hz₀⟩, hnew top⟩
        · obtain ⟨a, ha, h, hprod⟩ := T.marks_top p hp
          exact ⟨a, col.mem_newTop.2 (Or.inr ha), ⟨z₀, hz₀⟩, htop a ha p hp hprod⟩ }
  -- points of the figure outside the cut
  have hkept : ∀ w ∈ T.diagram.figure.1, w.1 ∈ openCube →
      (w.1 ∉ removed ∧ col.shift w.1 ∈ openCube ↔ φ w.1 ∉ σ.cutSet W) := by
    intro w hw hwc
    have hy : w.1 ∈ T.diagram.support := (mem_support_iff_figure _).2 (Or.inl ⟨w, hw, rfl⟩)
    constructor
    · rintro ⟨hr, hc⟩ ⟨_, ⟨b, hb, rfl⟩, e⟩
      have hle : ¬1 < arch b 2 := fun h => not_lt.2 hb ((one_lt_arch_height_iff b).1 h)
      obtain ⟨b', hb', he', hyc, hys⟩ := hpd.exists_arch_of_chart col ⟨hy, hwc⟩ (by linarith)
        (le_trans (by norm_num) (two_thirds_le_arch_height b)) e.symm
      obtain rfl := injective_arch he'
      have hb2 : b ^ 2 = 1 / 2 := le_antisymm hb
        (not_lt.1 fun h => hr ⟨_, (col.time_mem_iff (b := b)).1.2 h, hys.symm⟩)
      obtain ⟨top, htop⟩ := exists_leg hb2.ge hb'
      rw [hyc, (col.shift_arch htop).1] at hc
      have h1 : arch b 2 = 1 := by
        rw [arch_apply_two, hb2, show (1 + 1 / 2 : ℝ) / 2 = 3 / 4 by norm_num, rise_three_quarters]
      rw [h1, lower_one, (col.cube_leg top 0).1, col.height_zero] at hc
      exact lt_irrefl (1 : ℝ) hc.2.2
    · intro hne
      have hne' : ∀ b : ℝ, b ^ 2 ≤ 1 / 2 → w.1 ≠ col.cube (arch b) := fun b hb e => by
        refine hne ⟨_, ⟨b, hb, rfl⟩, ?_⟩
        show σ.outWindow W (arch b) = φ w.1
        rw [e]
        refine ((col.eventually_chart b ?_).self_of_nhds).2.symm
        linarith [not_lt.1 fun h => not_lt.2 hb ((one_lt_arch_height_iff b).1 h)]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, hu, e⟩
        obtain ⟨b, hb, rfl⟩ := col.exists_of_mem_Icc (Ioo_subset_Icc_self hu)
        exact hne' b hb (e.symm.trans (col.strand_time b (lt_of_le_of_lt hb (by norm_num))).1)
      · by_cases hm : w.1 ∈ col.cube '' legSupport
        · obtain ⟨r, s, hs, a, -, b, -, c, rfl⟩ := hw
          obtain ⟨-, β, hβ, -, -, he⟩ := col.exists_arch_of_mem hs hm
          have hβ' : 1 / 2 < β ^ 2 := not_le.1 fun h => hne' β h he
          obtain ⟨top, htop⟩ := exists_leg hβ'.le hβ
          show col.shift (T.diagram.strand r s) ∈ openCube
          rw [he, (col.shift_arch htop).1]
          refine col.cube_mem_openCube ?_
          simpa [lower_one] using strictMono_lower ((one_lt_arch_height_iff β).2 hβ')
        · rwa [col.shift_of_notMem hm]
  have hpush : ∀ w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, w.1 ∈ T.nhd → φ w.1 ∉ Z →
      pushPoint χ (col.shift w.1, fderiv ℝ col.shift w.1 w.2.1, fderiv ℝ col.shift w.1 w.2.2.1,
        w.2.2.2) = pushPoint (Ψ ∘ φ) w := by
    intro w hwN hwZ
    obtain ⟨y, v₁, v₂, G⟩ := w
    have hχd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ (col.shift y) := by
      refine MDifferentiableAt.comp (g := Ψ ∘ φ) (f := ⇑col.shift.symm) (col.shift y) ?_
        (col.shift.symm.mdifferentiable (by simp) _)
      rw [col.shift.symm_apply_apply]
      exact ((hΨd _ hwZ).1.mdifferentiableAt (by simp)).comp y (T.mdifferentiableAt_chart _ hwN)
    have e : χ ∘ col.shift = Ψ ∘ φ := funext fun x => by
      simp only [χ, Function.comp_apply, col.shift.symm_apply_apply]
    have h := mfderiv_comp y hχd (col.shift.mdifferentiable (by simp) y)
    rw [e] at h
    refine figurePoint_ext (congrFun e y) ?_ ?_ _ <;>
      (rw [h, mfderiv_eq_fderiv]; rfl)
  refine ⟨T', Ψ, hΨw, hΨid', fun z hz hzc => ?_, ?_, ?_⟩
  · obtain ⟨h, w, hw, hwc, rfl⟩ := (T.mem_figure_fst_iff z).1 hz
    obtain ⟨hr, hc⟩ := (hkept w hw hwc).2 hzc
    exact (hΨd _ (hpd.chart_notMem col hZe
      ((mem_support_iff_figure _).2 (Or.inl ⟨w, hw, rfl⟩)) hc hr).2).1.mdifferentiableAt (by simp)
  · ext z
    rw [T'.mem_figure_fst_iff]
    constructor
    · rintro ⟨h, w', hw', hw'c, rfl⟩
      change w' ∈ D'.figure.1 at hw'
      rw [hD'] at hw'
      obtain ⟨w, ⟨hw, hwr⟩, rfl⟩ := hw'
      have hy : w.1 ∈ T.diagram.support := (mem_support_iff_figure _).2 (Or.inl ⟨w, hw, rfl⟩)
      obtain ⟨hwc, hwZ⟩ := hpd.chart_notMem col hZe hy hw'c hwr
      refine ⟨pushPoint φ w, ⟨(T.mem_figure_fst_iff _).2 ⟨_, w, hw, hwc, rfl⟩,
        (hkept w hw hwc).1 ⟨hwr, hw'c⟩⟩, ?_⟩
      exact (map_pushPoint (j := Ψ) (φ := φ) w ((hΨd _ hwZ).1.mdifferentiableAt (by simp))
        (T.mdifferentiableAt_chart _ (T.support_subset_nhd ⟨hy, hwc⟩))).trans
        (hpush w (T.support_subset_nhd ⟨hy, hwc⟩) hwZ).symm
    · rintro ⟨_, ⟨hz, hzc⟩, rfl⟩
      obtain ⟨h, w, hw, hwc, rfl⟩ := (T.mem_figure_fst_iff _).1 hz
      obtain ⟨hr, hc⟩ := (hkept w hw hwc).2 hzc
      have hy : w.1 ∈ T.diagram.support := (mem_support_iff_figure _).2 (Or.inl ⟨w, hw, rfl⟩)
      have hwZ := (hpd.chart_notMem col hZe hy hc hr).2
      refine ⟨⟨z₀, hz₀⟩, (col.shift w.1, fderiv ℝ col.shift w.1 w.2.1,
        fderiv ℝ col.shift w.1 w.2.2.1, w.2.2.2), ?_, hc, ?_⟩
      · show _ ∈ D'.figure.1
        rw [hD']
        exact ⟨w, ⟨hw, hr⟩, rfl⟩
      · exact (hpush w (T.support_subset_nhd ⟨hy, hwc⟩) hwZ).trans
          (map_pushPoint (j := Ψ) (φ := φ) w ((hΨd _ hwZ).1.mdifferentiableAt (by simp))
            (T.mdifferentiableAt_chart _ (T.support_subset_nhd ⟨hy, hwc⟩))).symm
  · -- the coupons
    have hfix : ∀ (c : Fin T.diagram.graph.coupons) (q : unitSquare),
        χ (col.shift (T.diagram.plaque c q.1)) = φ (T.diagram.plaque c q.1) := fun c q => by
      show Ψ (φ (col.shift.symm (col.shift _))) = _
      rw [col.shift.symm_apply_apply]
      exact (hΨid' _ (hpd.chart_plaque_notMem col c q.2)).self_of_nhds
    ext z
    rw [T'.mem_figure_snd_iff, T.mem_figure_snd_iff]
    constructor
    · rintro ⟨h, w', hw', e, hs⟩
      change w' ∈ D'.figure.2 at hw'
      rw [hD'] at hw'
      obtain ⟨_, ⟨c, rfl⟩, rfl⟩ := hw'
      refine ⟨col.nonempty_nhd, _, ⟨c, rfl⟩, e, ?_⟩
      have e' : χ ∘ (⇑col.shift ∘ unitSquare.domRestrict (T.diagram.plaque c)) =
          φ ∘ unitSquare.domRestrict (T.diagram.plaque c) := funext (hfix c)
      exact e' ▸ hs
    · rintro ⟨h, _, ⟨c, rfl⟩, e, hs⟩
      refine ⟨⟨z₀, hz₀⟩, (⇑col.shift ∘ unitSquare.domRestrict (T.diagram.plaque c),
        Arrow.mk (T.diagram.colouring.coupon c)), ?_, e, ?_⟩
      · show _ ∈ D'.figure.2
        rw [hD']
        exact ⟨_, ⟨c, rfl⟩, rfl⟩
      · have e' : χ ∘ (⇑col.shift ∘ unitSquare.domRestrict (T.diagram.plaque c)) =
            φ ∘ unitSquare.domRestrict (T.diagram.plaque c) := funext (hfix c)
        show IsSameCoupon (χ ∘ (⇑col.shift ∘ unitSquare.domRestrict (T.diagram.plaque c))) z.1
        rw [e']
        exact hs

end DGGPR.Finger

end
