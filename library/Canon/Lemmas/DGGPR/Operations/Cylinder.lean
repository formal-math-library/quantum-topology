/-
Identity cylinders of decorated surfaces coloured by a category.
-/
import Canon.Lemmas.DGGPR.Operations.CoreFigure
import Canon.Lemmas.CGP.CylinderCobordism
import Canon.Lemmas.CGP.CylinderMap
import Canon.Lemmas.CGP.PositiveLoop

/-!
# Identity cylinders

The cylinder over a decorated surface coloured by a category with the vertical ribbons over its
marked points is an admissible identity cylinder.

## Main definitions

* `DGGPR.MarkTubes S n`: disjoint discs around the numbered marked points of `S`.
* `DGGPR.MarkTubes.graph`: the vertical ribbons as a graph in the cylinder.

## Main results

* `DGGPR.DecoratedCobordism.exists_isMappingCylinder_refl`: identity cylinders exist.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Manifold
open CGP (cylinderPoint tube tubeCentre planeEuclid collarHeight_bottom collarHeight_top)

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u}

/-- The marked points of a decorated surface, numbered, with oriented discs around them whose
images are disjoint and the vectors of the plane over their framings. -/
structure MarkTubes (S : DecoratedSurface C) (n : ℕ) where
  /-- The marked points. -/
  mark : Fin n → MarkedPoint C S.surface
  mark_mem : ∀ i, mark i ∈ S.marks
  exists_mark : ∀ p ∈ S.marks, ∃ i, mark i = p
  /-- The disc around a marked point. -/
  disc : Fin n → EuclideanSpace ℝ (Fin 2) → S.surface.carrier
  injective_disc : ∀ i, Function.Injective (disc i)
  contMDiff_disc : ∀ i, ContMDiff (𝓡 2) (𝓡 2) ∞ (disc i)
  preserves_disc : ∀ i, (Manifold.Orientation.euclidean 2).Preserves S.surface.orientation (disc i)
  disc_zero : ∀ i, disc i 0 = (mark i).pt
  eq_of_disc_eq : ∀ i j x y, disc i x = disc j y → i = j
  /-- The framing in the plane. -/
  frameVec : Fin n → EuclideanSpace ℝ (Fin 2)
  mfderiv_frameVec : ∀ i, mfderiv (𝓡 2) (𝓡 2) (disc i) 0 (frameVec i) = (mark i).vec

/-- The marked points of a decorated surface can be numbered with disjoint discs around them. -/
theorem exists_markTubes (S : DecoratedSurface C) : ∃ n, Nonempty (MarkTubes S n) := by
  have : Finite ↥S.marks := S.finite_marks.to_subtype
  obtain ⟨n, ⟨e₀⟩⟩ := Finite.exists_equiv_fin ↥S.marks
  obtain ⟨U, hU, hUd⟩ := (S.finite_marks.image MarkedPoint.pt).t2_separation
  set mark : Fin n → MarkedPoint C S.surface := fun i => (e₀.symm i : MarkedPoint C S.surface)
  have hd := fun i => CGP.exists_orientation_preserving_disc S.surface
    (hU (mark i).pt).2.isClosed_compl (fun h => h (hU (mark i).pt).1)
  choose d hde hds hdo hd0 hdU using hd
  have hframe : ∀ i, ∀ v : TangentSpace (𝓡 2) (mark i).pt, ∃ a : EuclideanSpace ℝ (Fin 2),
      mfderiv (𝓡 2) (𝓡 2) (d i) 0 a = v := by
    intro i
    rw [← hd0 i]
    obtain ⟨A, hA, -⟩ := hdo i 0
    exact fun v => ⟨A.symm v, by rw [← hA, LinearEquiv.apply_symm_apply]⟩
  choose a ha using fun i => hframe i (mark i).vec
  refine ⟨n, ⟨{
    mark := mark
    mark_mem := fun i => (e₀.symm i).2
    exists_mark := fun p hp => ⟨e₀ ⟨p, hp⟩, by simp [mark]⟩
    disc := d
    injective_disc := fun i => (hde i).injective
    contMDiff_disc := hds
    preserves_disc := hdo
    disc_zero := hd0
    eq_of_disc_eq := fun i j x y h => by
      by_contra hij
      have hne : (mark i).pt ≠ (mark j).pt := fun e => hij (e₀.symm.injective
        (Subtype.ext (S.injOn_pt (e₀.symm i).2 (e₀.symm j).2 e)))
      exact Set.disjoint_left.1 (hUd ⟨mark i, (e₀.symm i).2, rfl⟩ ⟨mark j, (e₀.symm j).2, rfl⟩
        hne) (not_not.1 (hdU i x)) (h ▸ not_not.1 (hdU j y))
    frameVec := a
    mfderiv_frameVec := ha }⟩⟩

namespace MarkTubes

variable {S : DecoratedSurface C} {n : ℕ} (D : MarkTubes S n)

/-- The map of the plane to the surface which is the disc of a marked point moved to its
position in the square. -/
def coord (i : Fin n) (q : ℝ × ℝ) : S.surface.carrier :=
  D.disc i (planeEuclid (q - tubeCentre n i))

theorem coord_centre (i : Fin n) : D.coord i (tubeCentre n i) = (D.mark i).pt := by
  simp [coord, D.disc_zero]

theorem contMDiff_coord (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (D.coord i) := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => planeEuclid (q - tubeCentre n i) :=
    planeEuclid.contDiff.comp (contDiff_id.sub contDiff_const)
  exact (D.contMDiff_disc i).comp h.contMDiff

/-- The framing of the drawn strand over a marked point. -/
def frame (i : Fin n) : ℝ × ℝ :=
  planeEuclid.symm (D.frameVec i)

theorem mfderiv_coord_frame (i : Fin n) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (D.coord i) (tubeCentre n i) (D.frame i) = (D.mark i).vec := by
  have hg : HasFDerivAt (fun q : ℝ × ℝ => planeEuclid (q - tubeCentre n i))
      ((planeEuclid : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        (ContinuousLinearMap.id ℝ (ℝ × ℝ))) (tubeCentre n i) :=
    planeEuclid.hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const _)
  have h0 : planeEuclid (tubeCentre n i - tubeCentre n i) = 0 := by simp
  have h1 := mfderiv_comp (tubeCentre n i)
    ((D.contMDiff_disc i).mdifferentiableAt (by simp) :
      MDifferentiableAt (𝓡 2) (𝓡 2) (D.disc i) (planeEuclid (tubeCentre n i - tubeCentre n i)))
    hg.differentiableAt.mdifferentiableAt
  refine (congrArg (fun L => L (D.frame i)) h1).trans ?_
  rw [mfderiv_eq_fderiv, hg.fderiv]
  show mfderiv (𝓡 2) (𝓡 2) (D.disc i) (planeEuclid (tubeCentre n i - tubeCentre n i))
    (planeEuclid (planeEuclid.symm (D.frameVec i))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, h0]
  exact D.mfderiv_frameVec i

theorem frame_ne_zero (i : Fin n) : D.frame i ≠ 0 := fun h => (D.mark i).vec_ne_zero (by
  rw [← D.mfderiv_coord_frame i, h]
  exact map_zero _)

/-- The points of the square under the vertical strands. -/
def points : MovingPoints (Fin n) C where
  pos i _ := tubeCentre n i
  frame i _ := D.frame i
  colour i := (D.mark i).colour
  dir i := (D.mark i).positive
  pos_contDiff _ := contDiff_const
  frame_contDiff _ := contDiff_const
  pos_mem i _ := CGP.tubeCentre_mem_openSquare n i
  frame_ne_zero i _ := D.frame_ne_zero i
  pos_injective i j _ h :=
    CGP.eq_of_mem_tube (CGP.tubeCentre_mem_tube n i) (h ▸ CGP.tubeCentre_mem_tube n j)
  const_near := ⟨1, one_pos, fun _ _ => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- The point of the faces under and over a strand. -/
def endPoint (i : Fin n) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  (tubeCentre n i, D.frame i, (D.mark i).colour, (D.mark i).positive)

/-- The tubes over the squares around the strands. -/
def nhd (_D : MarkTubes S n) : Set (ℝ × ℝ × ℝ) :=
  {p | (∃ i, (p.1, p.2.1) ∈ tube n i) ∧ p.2.2 ∈ Ioo (0 : ℝ) 1}

theorem nhd_nonempty (i : Fin n) : D.nhd.Nonempty :=
  ⟨((tubeCentre n i).1, (tubeCentre n i).2, 1 / 2), ⟨i, CGP.tubeCentre_mem_tube n i⟩, by norm_num⟩

open Classical in
/-- The map of the tubes into the cylinder. -/
def chart (h : D.nhd.Nonempty) (p : ℝ × ℝ × ℝ) : (BordismB.cylinder S.surface).carrier :=
  cylinderPoint S.surface p.2.2
    (if hp : ∃ i, (p.1, p.2.1) ∈ tube n i then D.coord hp.choose (p.1, p.2.1)
    else (D.mark h.choose_spec.1.choose).pt)

theorem chart_of_mem (h : D.nhd.Nonempty) {i : Fin n} {p : ℝ × ℝ × ℝ}
    (hp : (p.1, p.2.1) ∈ tube n i) :
    D.chart h p = cylinderPoint S.surface p.2.2 (D.coord i (p.1, p.2.1)) := by
  have hp' : ∃ i, (p.1, p.2.1) ∈ tube n i := ⟨i, hp⟩
  rw [chart, dif_pos hp', CGP.eq_of_mem_tube hp'.choose_spec hp]

theorem eventuallyEq_chart (h : D.nhd.Nonempty) {i : Fin n} {p : ℝ × ℝ × ℝ}
    (hp : (p.1, p.2.1) ∈ tube n i) :
    D.chart h =ᶠ[𝓝 p] fun x => cylinderPoint S.surface x.2.2 (D.coord i (x.1, x.2.1)) := by
  have ho : IsOpen ((fun x : ℝ × ℝ × ℝ => (x.1, x.2.1)) ⁻¹' tube n i) :=
    (CGP.isOpen_tube n i).preimage (by fun_prop)
  filter_upwards [ho.mem_nhds hp] with x hx
  exact D.chart_of_mem h hx

theorem contMDiffAt_chart (h : D.nhd.Nonempty) {p : ℝ × ℝ × ℝ} (hp : p ∈ D.nhd) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (D.chart h) p := by
  obtain ⟨⟨i, hi⟩, ht⟩ := hp
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (D.eventuallyEq_chart h hi)
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun p : ℝ × ℝ × ℝ => (p.2.2, D.coord i (p.1, p.2.1))) p :=
    contDiff_snd.snd.contMDiff.contMDiffAt.prodMk ((D.contMDiff_coord i).contMDiffAt.comp p
      (contDiff_fst.prodMk contDiff_snd.fst).contMDiff.contMDiffAt)
  exact ((CGP.contMDiffOn_cylinderPoint S.surface).contMDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)).comp p h1

theorem isProductEnd_top (i : Fin n) :
    IsProductEnd (BordismB.cylinder S.surface).outCollar D.nhd (D.chart (D.nhd_nonempty i)) true
      (D.endPoint i) (D.mark i) := by
  obtain ⟨hk1, hk2, hk3⟩ := collarHeight_top
  refine ⟨rfl, rfl, D.coord i, _, tube n i, 1, CGP.isOpen_tube n i, CGP.tubeCentre_mem_tube n i,
    one_pos, hk1, hk2, hk3, D.coord_centre i, D.mfderiv_coord_frame i,
    fun q hq u hu => ⟨⟨⟨i, hq⟩, hk2 u hu⟩, ?_⟩⟩
  rw [D.chart_of_mem _ (p := (q.1, q.2, 1 - collarProfile u)) hq,
    CGP.cylinder_outCollar_eq S.surface hu.1.le]

theorem isProductEnd_bottom (i : Fin n) :
    IsProductEnd (BordismB.cylinder S.surface).inCollar D.nhd (D.chart (D.nhd_nonempty i)) false
      (D.endPoint i) (D.mark i) := by
  obtain ⟨hk1, hk2, hk3⟩ := collarHeight_bottom
  refine ⟨rfl, rfl, D.coord i, _, tube n i, 1, CGP.isOpen_tube n i, CGP.tubeCentre_mem_tube n i,
    one_pos, hk1, hk2, hk3, D.coord_centre i, D.mfderiv_coord_frame i,
    fun q hq u hu => ⟨⟨⟨i, hq⟩, hk2 u hu⟩, ?_⟩⟩
  rw [D.chart_of_mem _ (p := (q.1, q.2, collarProfile u)) hq,
    CGP.cylinder_inCollar_eq S.surface hu.1.le]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The vertical ribbons over the marked points, as a graph in the cylinder. -/
def graph : CobordismGraph (S := S) (S' := S) (BordismB.cylinder S.surface) where
  bottom := D.points.boundary 0
  top := D.points.boundary 1
  diagram := D.points.diagram
  nhd := D.nhd
  chart := D.chart
  isOpen_nhd := by
    show IsOpen ({p : ℝ × ℝ × ℝ | ∃ i, (p.1, p.2.1) ∈ tube n i} ∩
      (fun p : ℝ × ℝ × ℝ => p.2.2) ⁻¹' Ioo (0 : ℝ) 1)
    refine IsOpen.inter ?_ (isOpen_Ioo.preimage (by fun_prop))
    simp only [ofPred_exists]
    exact isOpen_iUnion fun i => (CGP.isOpen_tube n i).preimage (by fun_prop)
  support_subset_nhd := by
    rintro p ⟨hp | hp, hcube⟩
    · obtain ⟨_, ⟨i, rfl⟩, s, -, rfl⟩ := hp
      exact ⟨⟨i, CGP.tubeCentre_mem_tube n i⟩, hcube.2⟩
    · obtain ⟨_, ⟨c, rfl⟩, -⟩ := hp
      exact c.elim0
  contMDiffOn_chart h _ hp := (D.contMDiffAt_chart h hp).contMDiffWithinAt
  injOn_chart h := by
    rintro p ⟨⟨i, hi⟩, hp⟩ q ⟨⟨j, hj⟩, hq⟩ e
    rw [D.chart_of_mem h hi, D.chart_of_mem h hj] at e
    obtain ⟨e1, e2⟩ := CGP.cylinderPoint_inj S.surface (Ioo_subset_Icc_self hp)
      (Ioo_subset_Icc_self hq) e
    obtain rfl := D.eq_of_disc_eq _ _ _ _ e2
    have e3 := sub_left_injective (planeEuclid.injective (D.injective_disc i e2))
    exact Prod.ext (Prod.mk.inj e3).1 (Prod.ext (Prod.mk.inj e3).2 e1)
  preservesAt_chart h := by
    rintro p ⟨⟨i, hi⟩, hp⟩
    refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_
      (D.eventuallyEq_chart h hi).symm
    simpa [coord] using CGP.preservesAt_cylinderPoint_comp S.surface (D.contMDiff_disc i)
      (D.preserves_disc i) one_pos (tubeCentre n i) hp
  bottom_end := by
    rintro _ ⟨i, rfl⟩
    exact ⟨D.mark i, D.mark_mem i, _, D.isProductEnd_bottom i⟩
  marks_bottom p hp := by
    obtain ⟨i, rfl⟩ := D.exists_mark p hp
    exact ⟨_, ⟨i, rfl⟩, _, D.isProductEnd_bottom i⟩
  top_end := by
    rintro _ ⟨i, rfl⟩
    exact ⟨D.mark i, D.mark_mem i, _, D.isProductEnd_top i⟩
  marks_top p hp := by
    obtain ⟨i, rfl⟩ := D.exists_mark p hp
    exact ⟨_, ⟨i, rfl⟩, _, D.isProductEnd_top i⟩

/-- The figure over the point of a strand at one height. -/
theorem image_strand (h : D.nhd.Nonempty) (i : Fin n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    pushPoint (D.chart h) ''
        {z ∈ D.points.diagram.figure.1 | z.1 = ((tubeCentre n i).1, (tubeCentre n i).2, t)} =
      coreFigure (fun z : ℝ × S.surface.carrier => cylinderPoint S.surface z.1 z.2) (D.mark i)
        t := by
  have hp : (((tubeCentre n i).1, (tubeCentre n i).2, t) : ℝ × ℝ × ℝ) ∈ D.nhd :=
    ⟨⟨i, CGP.tubeCentre_mem_tube n i⟩, ht⟩
  refine image_at_core (γ := fun _ => tubeCentre n i) (γ' := 0) (A := fun x => (x.1, x.2.1))
    (l := id) (g := D.coord i) (ν := D.frame i) (a := tubeCentre n i) (v := D.frame i)
    D.points.diagram ?_ ((D.contMDiffAt_chart h hp).mdifferentiableAt (by simp))
    (D.eventuallyEq_chart h (CGP.tubeCentre_mem_tube n i)) (by fun_prop)
    ((D.contMDiff_coord i).mdifferentiableAt (by simp)) differentiableAt_id (by simp)
    (hasDerivAt_const _ _) (Eventually.of_forall fun _ => rfl) ?_ (D.coord_centre i)
    (D.mfderiv_coord_frame i) ?_
  · exact ((CGP.contMDiffOn_cylinderPoint S.surface).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)).mdifferentiableAt (by simp)
  · have hπ : HasFDerivAt (fun x : ℝ × ℝ × ℝ => (x.1, x.2.1)) _
        ((tubeCentre n i).1, (tubeCentre n i).2, t) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp _ (hasFDerivAt_snd (𝕜 := ℝ)))
    simp [hπ.fderiv]
  · rw [MovingPoints.figure_diagram]
    refine ⟨i, t, Ioo_subset_Icc_self ht, 1, one_pos, 1, one_pos, 0, ?_⟩
    simp [points, MovingPoints.curve, MovingPoints.velocity, MovingPoints.normal]

/-- **The figure of the vertical ribbons.** -/
theorem figure_graph : D.graph.figure = verticalFigure S (cylinderPoint S.surface) := by
  refine Prod.ext (Set.ext fun z => ?_) (eq_empty_iff_forall_notMem.2 fun z hz => ?_)
  · constructor
    · intro hz
      obtain ⟨h, w, hw, hc, rfl⟩ := (D.graph.mem_figure_fst_iff z).1 hz
      obtain ⟨i, t, -, a, -, b, -, c, e₀⟩ :
          w ∈ D.points.figure.1 := (MovingPoints.figure_diagram D.points).le.1 hw
      have hw1 : w.1 = ((tubeCentre n i).1, (tubeCentre n i).2, t) := congrArg Prod.fst e₀
      rw [hw1] at hc
      have hm : pushPoint (D.chart h) w ∈ pushPoint (D.chart h) ''
          {v ∈ D.points.diagram.figure.1 | v.1 = ((tubeCentre n i).1, (tubeCentre n i).2, t)} :=
        mem_image_of_mem _ ⟨hw, hw1⟩
      rw [D.image_strand h i hc.2] at hm
      obtain ⟨α, hα, β, hβ, γ, e⟩ := hm
      exact ⟨D.mark i, D.mark_mem i, t, hc.2, α, hα, β, hβ, γ, e⟩
    · rintro ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
      obtain ⟨i, rfl⟩ := D.exists_mark p hp
      obtain ⟨w, ⟨hw, hw1⟩, e⟩ := (D.image_strand (D.nhd_nonempty i) i ht).ge
        ⟨a, ha, b, hb, c, rfl⟩
      exact (D.graph.mem_figure_fst_iff _).2 ⟨D.nhd_nonempty i, w, hw,
        hw1 ▸ ⟨CGP.tubeCentre_mem_openSquare n i, ht⟩, e⟩
  · obtain ⟨-, w, ⟨c, rfl⟩, -⟩ := (D.graph.mem_figure_snd_iff z).1 hz
    exact c.elim0

end MarkTubes

namespace DecoratedCobordism

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Identity cylinders exist and are admissible.** -/
theorem exists_isMappingCylinder_refl (S : DecoratedSurface C) :
    ∃ X : DecoratedCobordism S S, X.IsAdmissible ∧
      X.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _) := by
  obtain ⟨n, ⟨D⟩⟩ := exists_markTubes S
  refine ⟨⟨BordismB.cylinder S.surface, D.graph, 0⟩, fun x hx => ?_,
    BordismB.cylinderDiffeomorph S.surface, CGP.isCylinderMap_cylinder S.surface, D.figure_graph,
    rfl⟩
  exact absurd hx (CGP.not_disjoint_connectedComponent_inEnd (Diffeomorph.refl _ _ _)
    (fun y => S.surface.orientation.preservesAt_id y) x)

end DecoratedCobordism

end DGGPR

end
