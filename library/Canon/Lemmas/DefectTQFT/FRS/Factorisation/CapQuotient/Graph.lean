/-
The ribbon graph of a gluing cobordism.
-/
import Canon.Lemmas.CGP.GluingExists.CoreFigure
import Canon.Lemmas.DGGPR.Operations.CoreFigure
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.LayoutChart

/-!
# The ribbon graph of a gluing cobordism

The drawing with the chart into the glued cylinder is a graph: the strands over the marked points
off the centres run into both collars, and the two feet of each arch into the incoming one, with
the positions and framings of the marked points.

## Main definitions

* `DefectTQFT.FRS.CapLayout.IsFitted`: scales and width fit the pairs.
* `DefectTQFT.FRS.CapProjection.graph`: the graph.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Filter Manifold Function
open CGP (tube tubeCentre tubeWidth planeEuclid)
open DGGPR.Spanning (arcEnd endHeight)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

open CapModel HalfAngle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}
  {n : ℕ} {D : MarkTubes S n}

/-- The marked points at the centres have the framings of the scales, and the width of the
coupons is within the coordinates about the arches. -/
structure CapLayout.IsFitted (L : CapLayout P D) : Prop where
  exists_mark : ∀ j b, ∃ m ∈ S.marks, m.pt = P.cap j b (pole b) ∧ m.positive = false ∧
    m.colour = P.colour j b ∧
    (m.vec : EuclideanSpace ℝ (Fin 2)) = L.scale j b •
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap j b) (pole b) (0, 1, 0) : EuclideanSpace ℝ (Fin 2))
  width_lt : ∀ j, L.width < archRadius n (L.col j)

theorem sideOf_eq {b : Bool} {σ : ℝ} (h : 0 < side b * σ) : sideOf σ = b := by
  cases b <;> simp only [side, Bool.false_eq_true, if_false, if_true] at h
  · exact decide_eq_false (by linarith)
  · exact decide_eq_true (by linarith)

/-- The way through over one side. -/
theorem ArcPairs.through_side {X : Type} (q : Icc (0 : ℝ) 1 × S.surface.carrier → X)
    (i : Fin P.num) {b : Bool} {σ a y : ℝ} (hσ : 0 < side b * σ)
    (h : (σ, a, y) ∈ throughDomain) :
    P.through q i (σ, a, y) =
      q (topHeight (side b * σ), P.cap i b (discPoint b (planeEuclid (a, -y)))) := by
  rw [P.through_eq q i h]
  simp only [sideOf_eq hσ, throughPlane]
  rw [show |σ| = side b * σ by rw [← abs_side_mul b σ, abs_of_pos hσ]]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem discPoint_zero (b : Bool) : discPoint b 0 = pole b := by
  cases b <;> simp [discPoint, pole, side]

theorem contDiffAt_discPoint (b : Bool) {v : Plane} (hv : ‖v‖ < 1) :
    ContDiffAt ℝ ∞ (discPoint b) v := by
  refine (contDiff_piLp_apply 2).contDiffAt.prodMk
    ((contDiff_piLp_apply 2).contDiffAt.prodMk (contDiffAt_const.mul ?_))
  exact (contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)).sqrt
    (by simp only [id]; nlinarith [norm_nonneg v])

namespace CapProjection

variable (G : CapProjection P glue) {L : CapLayout P D}

/-- The point of the surface under a point near an end of an arch on the bottom face. -/
def footPoint (L : CapLayout P D) (j : Fin P.num) (b : Bool) (q : ℝ × ℝ) : S.surface.carrier :=
  P.cap j b (discPoint b (planeEuclid
    ((q.1 - (L.endPoint (Sum.inr (j, b)) false).1.1) / tubeWidth n,
      outward b * ((q.2 - (L.endPoint (Sum.inr (j, b)) false).1.2) / tubeWidth n))))

theorem footPoint_endPoint (j : Fin P.num) (b : Bool) :
    footPoint L j b (L.endPoint (Sum.inr (j, b)) false).1 = P.cap j b (pole b) := by
  simp [footPoint, Prod.mk_zero_zero, discPoint_zero]

theorem mfderiv_footPoint (j : Fin P.num) (b : Bool) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (footPoint L j b) (L.endPoint (Sum.inr (j, b)) false).1
      (L.endPoint (Sum.inr (j, b)) false).2.1 : EuclideanSpace ℝ (Fin 2)) =
      L.scale j b •
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap j b) (pole b) (0, 1, 0) :
          EuclideanSpace ℝ (Fin 2)) := by
  set e := (L.endPoint (Sum.inr (j, b)) false).1
  set f : ℝ × ℝ → ℝ × ℝ × ℝ := fun q => discPoint b (planeEuclid
    ((q.1 - e.1) / tubeWidth n, outward b * ((q.2 - e.2) / tubeWidth n)))
  have hf0 : f e = pole b := by simp [f, Prod.mk_zero_zero, discPoint_zero]
  have hin : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      planeEuclid ((q.1 - e.1) / tubeWidth n, outward b * ((q.2 - e.2) / tubeWidth n)) :=
    planeEuclid.contDiff.comp (((contDiff_fst.sub contDiff_const).div_const _).prodMk
      (contDiff_const.mul ((contDiff_snd.sub contDiff_const).div_const _)))
  have hf : DifferentiableAt ℝ f e :=
    ((contDiffAt_discPoint b (by simp [Prod.mk_zero_zero])).comp e
      hin.contDiffAt).differentiableAt (by simp)
  have hv : fderiv ℝ f e (L.endPoint (Sum.inr (j, b)) false).2.1 = (0, L.scale j b, 0) := by
    set c : ℝ → ℝ × ℝ := fun t => e + t • (L.endPoint (Sum.inr (j, b)) false).2.1
    have hc : HasDerivAt c (L.endPoint (Sum.inr (j, b)) false).2.1 0 := by
      simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add e
    have h1 := (show HasFDerivAt f (fderiv ℝ f e) (c 0) by
      simpa [c] using hf.hasFDerivAt).comp_hasDerivAt 0 hc
    refine h1.unique ?_
    have ho : outward b * outward b = 1 := by cases b <;> simp [outward]
    have hwn := (CGP.tubeWidth_pos n).ne'
    have he : f ∘ c = fun t => ((0 : ℝ), L.scale j b * t,
        side b * √(1 - (L.scale j b * t) ^ 2)) := by
      funext t
      have e2 : outward b * (t * (outward b * (L.scale j b * tubeWidth n)) / tubeWidth n) =
          L.scale j b * t := by
        field_simp
        linear_combination t * L.scale j b * ho
      simp only [f, c, comp_apply, CapLayout.endPoint, Bool.false_eq_true, if_false,
        Prod.smul_mk, smul_eq_mul, mul_zero]
      simp [e, CapLayout.endPoint, discPoint, e2, CGP.norm_planeEuclid_sq]
    rw [he]
    refine (hasDerivAt_const _ _).prodMk (HasDerivAt.prodMk ?_ ?_)
    · simpa using (hasDerivAt_id (0 : ℝ)).const_mul (L.scale j b)
    · have h2 := (((((hasDerivAt_id (0 : ℝ)).const_mul (L.scale j b)).pow 2).const_sub 1).sqrt
        (by simp)).const_mul (side b)
      simpa using h2
  obtain ⟨O, hO, hsub, hcap⟩ := P.contMDiffOn_cap j b
  have hcap' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap j b) (f e) := by
    rw [hf0]
    exact (hcap.contMDiffAt
      (hO.mem_nhds (hsub (CapLayout.pole_mem_hemisphere b)))).mdifferentiableAt (by simp)
  refine (congrArg (fun M => M (L.endPoint (Sum.inr (j, b)) false).2.1)
    (mfderiv_comp e hcap' hf.mdifferentiableAt)).trans ?_
  rw [mfderiv_eq_fderiv]
  show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap j b) (f e) (fderiv ℝ f e _) = _
  rw [hv, hf0, show ((0, L.scale j b, 0) : ℝ × ℝ × ℝ) = L.scale j b • (0, 1, 0) by simp]
  exact map_smul _ _ _

/-- The height in the drawing at a depth below an end of an arch. -/
def footHeight (b : Bool) (u : ℝ) : ℝ :=
  if b then 1 - depthInv (1 - collarProfile u) else depthInv (collarProfile u - 1)

theorem tendsto_footHeight (b : Bool) :
    ContinuousOn (footHeight b) (Ioo 0 1) ∧ Tendsto (footHeight b) (𝓝[>] 0) (𝓝 0) := by
  have hi : Continuous depthInv := by unfold depthInv; fun_prop
  have hc : ContinuousOn collarProfile (Ioi (-(1 / 2) : ℝ)) :=
    contDiffOn_collarProfile.continuousOn
  have hk : ContinuousOn (footHeight b) (Ioi (-(1 / 2) : ℝ)) := by
    unfold footHeight
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact hi.comp_continuousOn (hc.sub continuousOn_const)
    · exact continuousOn_const.sub (hi.comp_continuousOn (continuousOn_const.sub hc))
  refine ⟨hk.mono fun u hu => show -(1 / 2 : ℝ) < u by linarith [hu.1], ?_⟩
  have h0 : footHeight b 0 = 0 := by
    cases b <;> norm_num [footHeight, collarProfile_zero, depthInv]
  have h := (hk.continuousAt
    (Ioi_mem_nhds (show -(1 / 2 : ℝ) < 0 by norm_num))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rwa [h0] at h

/-- The parameter and the depth of the points at one height over the foot of an arch. -/
theorem footHeight_spec (b : Bool) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < footHeight b u ∧
      depthAt (if b then 1 - footHeight b u else footHeight b u) =
        side b * (1 - collarProfile u) := by
  obtain ⟨-, hp, -⟩ := CGP.collarHeight_bottom
  obtain ⟨h0, h1⟩ := hp u hu
  cases b <;> simp only [footHeight, side, Bool.false_eq_true, if_false, if_true, neg_mul,
    one_mul, neg_sub, sub_sub_cancel]
  · refine ⟨?_, depthAt_depthInv (by linarith)⟩
    have := depthInv_lt (τ := -1) (τ' := collarProfile u - 1) (by linarith) (by linarith)
    norm_num [depthInv] at this ⊢
    exact this
  · refine ⟨?_, depthAt_depthInv (by linarith)⟩
    have := depthInv_lt (τ := 1 - collarProfile u) (τ' := 1) (by linarith) le_rfl
    norm_num [depthInv] at this ⊢
    exact this

theorem nonempty_of_free {i : Fin n} (hi : (D.mark i).pt ∉ P.centres) :
    (G.drawingNhd L).Nonempty :=
  ⟨((tubeCentre n i).1, (tubeCentre n i).2, 1 / 2), Or.inl ⟨i, hi, CGP.tubeCentre_mem_tube n i,
    by norm_num, by simpa [D.coord_centre] using G.mark_mem_safe _ (D.mark_mem i) hi⟩⟩

theorem nonempty_of_pair (j : Fin P.num) : (G.drawingNhd L).Nonempty :=
  ⟨_, Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _
    ((archCoord_spec n (L.col j)).2.2.2.2.1 (1 / 2) (by norm_num))⟩)⟩

theorem isProductEnd_bottom_free (h : (G.drawingNhd L).Nonempty) {i : Fin n}
    (hi : (D.mark i).pt ∉ P.centres) :
    IsProductEnd G.space.inCollar (G.drawingNhd L) (G.drawingChart L h) false (D.endPoint i)
      (D.mark i) := by
  obtain ⟨hk1, hk2, hk3⟩ := CGP.collarHeight_bottom
  refine ⟨rfl, rfl, D.coord i, _, tube n i ∩ D.coord i ⁻¹' G.safe, 1,
    (CGP.isOpen_tube n i).inter (G.isOpen_safe.preimage (D.contMDiff_coord i).continuous),
    ⟨CGP.tubeCentre_mem_tube n i, ?_⟩, one_pos, hk1, hk2, hk3, D.coord_centre i,
    D.mfderiv_coord_frame i, fun q hq u hu => ⟨Or.inl ⟨i, hi, hq.1, hk2 u hu, hq.2⟩, ?_⟩⟩
  · show D.coord i (tubeCentre n i) ∈ G.safe
    rw [D.coord_centre]
    exact G.mark_mem_safe _ (D.mark_mem i) hi
  · rw [G.chart_of_mem_free L h (p := (q.1, q.2, collarProfile u)) hi hq.1, G.inCollar_eq,
      cylinderInCollar, halfLineCoord_mk_of_nonneg hu.1.le]

theorem exists_isProductEnd_top (hf : IsFolded P glue) (h : (G.drawingNhd L).Nonempty) {i : Fin n}
    (hi : (D.mark i).pt ∉ P.centres) :
    ∃ m' ∈ T.marks, m'.pt = glue (D.mark i).pt ∧
      IsProductEnd G.space.outCollar (G.drawingNhd L) (G.drawingChart L h) true (D.endPoint i)
        m' := by
  obtain ⟨hcl, m', hm', hpt, hpos, hcol, hvec⟩ := hf.marks _ (D.mark_mem i) hi
  obtain ⟨hk1, hk2, hk3⟩ := CGP.collarHeight_top
  have hsub : Ioo (0 : ℝ) (min 1 G.height) ⊆ Ioo (0 : ℝ) 1 :=
    Ioo_subset_Ioo_right (min_le_left _ _)
  refine ⟨m', hm', hpt, hcol.symm, hpos.symm, glue ∘ D.coord i, _,
    tube n i ∩ D.coord i ⁻¹' G.safe, min 1 G.height,
    (CGP.isOpen_tube n i).inter (G.isOpen_safe.preimage (D.contMDiff_coord i).continuous),
    ⟨CGP.tubeCentre_mem_tube n i, ?_⟩, lt_min one_pos G.height_pos, hk1.mono hsub,
    fun u hu => hk2 u (hsub hu), hk3, ?_, ?_,
    fun q hq u hu => ⟨Or.inl ⟨i, hi, hq.1, hk2 u (hsub hu), hq.2⟩, ?_⟩⟩
  · show D.coord i (tubeCentre n i) ∈ G.safe
    rw [D.coord_centre]
    exact G.mark_mem_safe _ (D.mark_mem i) hi
  · show glue (D.coord i (tubeCentre n i)) = m'.pt
    rw [D.coord_centre, hpt]
  · show (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (glue ∘ D.coord i) (tubeCentre n i) (D.frame i) :
      EuclideanSpace ℝ (Fin 2)) = m'.vec
    have hg : MDifferentiableAt (𝓡 2) (𝓡 2) glue (D.coord i (tubeCentre n i)) := by
      rw [D.coord_centre]
      exact (hf.smooth _ hcl).1.mdifferentiableAt (by simp)
    refine (mfderiv_comp_apply _ hg ((D.contMDiff_coord i).mdifferentiableAt (by simp)) _).trans ?_
    rw [← hvec]
    exact (congrArg (mfderiv (𝓡 2) (𝓡 2) glue (D.coord i (tubeCentre n i)))
      (D.mfderiv_coord_frame i)).trans (congrArg (fun s => (mfderiv (𝓡 2) (𝓡 2) glue s
        (D.mark i).vec : EuclideanSpace ℝ (Fin 2))) (D.coord_centre i))
  · rw [G.chart_of_mem_free L h (p := (q.1, q.2, 1 - collarProfile u)) hi hq.1, comp_apply,
      G.outCollar_eq _ hq.2 _ (by
        rw [halfLineCoord_mk_of_nonneg hu.1.le]; exact hu.2.trans_le (min_le_right _ _)),
      cylinderOutCollar, halfLineCoord_mk_of_nonneg hu.1.le]

theorem isProductEnd_bottom_pair (h : (G.drawingNhd L).Nonempty) (j : Fin P.num) (b : Bool)
    {m : MarkedPoint C S.surface} (hpt : m.pt = P.cap j b (pole b)) (hpos : m.positive = false)
    (hcol : m.colour = P.colour j b)
    (hvec : (m.vec : EuclideanSpace ℝ (Fin 2)) = L.scale j b •
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap j b) (pole b) (0, 1, 0) :
        EuclideanSpace ℝ (Fin 2))) :
    IsProductEnd G.space.inCollar (G.drawingNhd L) (G.drawingChart L h) false
      (L.endPoint (Sum.inr (j, b)) false) m := by
  obtain ⟨-, hρ, hρ', hU, -, -, hend, -⟩ := archCoord_spec n (L.col j)
  obtain ⟨hk, hk0⟩ := tendsto_footHeight b
  obtain ⟨δ, hδ, hsmall⟩ := (eventually_nhdsWithin_iff.trans Metric.eventually_nhds_iff).1
    (hk0.eventually (Iio_mem_nhds hρ))
  set e := (L.endPoint (Sum.inr (j, b)) false).1 with he
  have hw := CGP.tubeWidth_pos n
  set V : Set (ℝ × ℝ) := {q : ℝ × ℝ | |(q.1 - e.1) / tubeWidth n| < archRadius n (L.col j)} ∩
    {q : ℝ × ℝ | |(q.2 - e.2) / tubeWidth n| < archRadius n (L.col j)}
  have hrad : ∀ u ∈ Ioo (0 : ℝ) (min δ 1), footHeight b u < archRadius n (L.col j) := fun u hu =>
    hsmall (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hu.1]
               exact hu.2.trans_le (min_le_left _ _)) hu.1
  have h01 : ∀ {u}, u ∈ Ioo (0 : ℝ) (min δ 1) → u ∈ Ioo (0 : ℝ) 1 := fun hu =>
    Ioo_subset_Ioo_right (min_le_right _ _) hu
  refine ⟨hcol.symm, hpos.symm, footPoint L j b, footHeight b, V, min δ 1,
    (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const),
    ⟨by simp [← he, hρ], by simp [← he, hρ]⟩, lt_min hδ one_pos,
    hk.mono (Ioo_subset_Ioo_right (min_le_right _ _)), fun u hu =>
      ⟨(footHeight_spec b (h01 hu)).1, (hrad u hu).trans (hρ'.trans (by norm_num))⟩,
    by simpa [level] using hk0, (footPoint_endPoint j b).trans hpt.symm,
    (mfderiv_footPoint j b).trans hvec.symm, fun q hq u hu => ?_⟩
  obtain ⟨hk1, hk2⟩ := footHeight_spec b (h01 hu)
  set A := (q.1 - e.1) / tubeWidth n with hA
  set Y := (q.2 - e.2) / tubeWidth n with hY
  set z := arcEnd false b (footHeight b u) A Y with hz
  have hmem : z ∈ archDomain n (L.col j) :=
    hend b _ A Y hk1 (hrad u hu) hq.1 hq.2
  have hp : archPoint n (L.col j) z = (q.1, q.2, footHeight b u) := by
    rw [hz, archPoint_arcEnd n _ b ((hrad u hu).trans hρ')]
    have := hw.ne'
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp only [hA, e, CapLayout.endPoint, Bool.false_eq_true, if_false]
      field_simp
      ring
    · simp only [hY, e, CapLayout.endPoint, Bool.false_eq_true, if_false]
      field_simp
      ring
  obtain ⟨-, -, ht, -, hinv⟩ := hU z hmem
  refine ⟨Or.inr (mem_iUnion.2 ⟨j, z, hmem, hp⟩), ?_⟩
  rw [← hp, G.chart_of_mem_col L h ht, hinv]
  obtain ⟨h0, h1⟩ := CGP.collarHeight_bottom.2.1 u (h01 hu)
  have hσ : (depthShape z).1 = side b * (1 - collarProfile u) := by
    simp only [depthShape, hz, arcEnd]
    exact hk2
  have hpl : ((depthShape z).2.1, -(depthShape z).2.2) = (A, outward b * Y) := by
    cases b <;> simp [depthShape, hz, arcEnd, outward]
  have hth : ((depthShape z).1, (depthShape z).2.1, (depthShape z).2.2) ∈ throughDomain :=
    depthShape_mem hmem
  show P.through G.proj j ((depthShape z).1, (depthShape z).2.1, (depthShape z).2.2) = _
  rw [P.through_side G.proj j (b := b) (by rw [hσ, side_mul_side_mul]; linarith) hth, hpl, hσ,
    side_mul_side_mul, G.inCollar_eq, cylinderInCollar, halfLineCoord_mk_of_nonneg hu.1.le,
    topHeight, sub_sub_cancel]
  rfl

/-- The points of the drawing in the open cube lie in the tubes. -/
theorem support_subset_drawingNhd (hL : L.IsFitted) :
    L.diagram.support ∩ openCube ⊆ G.drawingNhd L := by
  rintro _ ⟨hp | hp, hcube⟩
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨k, rfl⟩ := L.number.surjective r
    simp only [CapLayout.diagram, Equiv.symm_apply_apply] at hcube ⊢
    rcases k with i | ⟨j, b⟩
    · exact Or.inl ⟨i.1, i.2, CGP.tubeCentre_mem_tube n i.1, hcube.2, by
        simpa [CapLayout.curve, D.coord_centre] using G.mark_mem_safe _ (D.mark_mem i.1) i.2⟩
    · refine Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _
        ((archCoord_spec n (L.col j)).2.2.2.2.1 _ ?_)⟩)
      obtain ⟨hp0, -⟩ := CapLayout.param_mem (b := b) hs
      refine ⟨lt_of_le_of_ne hp0.1 fun e => ?_, lt_of_le_of_ne hp0.2 fun e => ?_⟩
      · refine hcube.2.1.ne' ?_
        show (archPoint n (L.col j) (CapLayout.param b s, 0, 0)).2.2 = 0
        rw [← e, archPoint_of_lt n _ (by norm_num)]
      · refine hcube.2.1.ne' ?_
        show (archPoint n (L.col j) (CapLayout.param b s, 0, 0)).2.2 = 0
        rw [e, show ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = arcEnd false true 0 0 0 by simp [arcEnd],
          archPoint_arcEnd n _ true (by norm_num)]
  · obtain ⟨c, x, hx, rfl⟩ := mem_iUnion.1 hp
    refine Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _
      ((archCoord_spec n (L.col c)).2.2.2.2.2.1 _ ?_ _ ?_)⟩)
    · have h0 := sub_pos.2 couponBase_bounds.2.1
      constructor <;> nlinarith [hx.2.1, hx.2.2]
    · rw [abs_mul, abs_of_pos L.width_pos]
      have : |x.1 - 1 / 2| ≤ 1 := abs_le.2 ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
      nlinarith [L.width_pos, hL.width_lt c]

/-- **The graph.** -/
def graph (hf : IsFolded P glue) (hL : L.IsFitted) :
    CobordismGraph (S := S) (S' := T) G.space where
  bottom := L.bottom
  top := L.top
  diagram := L.diagram
  nhd := G.drawingNhd L
  chart := G.drawingChart L
  isOpen_nhd := G.isOpen_drawingNhd L
  support_subset_nhd := G.support_subset_drawingNhd hL
  contMDiffOn_chart h p hp := (G.contMDiffAt_drawingChart L h hp).1.contMDiffWithinAt
  injOn_chart h := G.injOn_drawingChart L h
  preservesAt_chart h p hp := (G.contMDiffAt_drawingChart L h hp).2
  bottom_end := by
    rintro _ ⟨i | ⟨j, b⟩, rfl⟩
    · exact ⟨_, D.mark_mem i.1, G.nonempty_of_free i.2, G.isProductEnd_bottom_free _ i.2⟩
    · obtain ⟨m, hm, h1, h2, h3, h4⟩ := hL.exists_mark j b
      exact ⟨m, hm, G.nonempty_of_pair j, G.isProductEnd_bottom_pair _ j b h1 h2 h3 h4⟩
  marks_bottom p hp := by
    by_cases hc : p.pt ∈ P.centres
    · obtain ⟨⟨j, b⟩, e⟩ := hc
      obtain ⟨m, hm, h1, h2, h3, h4⟩ := hL.exists_mark j b
      obtain rfl := S.injOn_pt hm hp (h1.trans e)
      exact ⟨_, ⟨Sum.inr (j, b), rfl⟩, G.nonempty_of_pair j,
        G.isProductEnd_bottom_pair _ j b h1 h2 h3 h4⟩
    · obtain ⟨i, rfl⟩ := D.exists_mark p hp
      exact ⟨_, ⟨Sum.inl ⟨i, hc⟩, rfl⟩, G.nonempty_of_free hc, G.isProductEnd_bottom_free _ hc⟩
  top_end := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨m', hm', -, he⟩ := G.exists_isProductEnd_top hf (G.nonempty_of_free i.2) i.2
    exact ⟨m', hm', _, he⟩
  marks_top p hp := by
    obtain ⟨m, hm, hc, hg⟩ := hf.marks_surj p hp
    obtain ⟨i, rfl⟩ := D.exists_mark m hm
    obtain ⟨m', hm', hpt, he⟩ :=
      G.exists_isProductEnd_top hf (G.nonempty_of_free (L := L) hc) hc
    obtain rfl := T.injOn_pt hm' hp (hpt.trans hg)
    exact ⟨_, ⟨⟨i, hc⟩, rfl⟩, _, he⟩

end CapProjection

end DefectTQFT.FRS

end
