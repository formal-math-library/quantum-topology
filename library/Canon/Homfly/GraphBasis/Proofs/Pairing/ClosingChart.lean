/-
Charts of the outside of the model handlebody above the upper sheet.
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.Lift
import Canon.Homfly.GraphBasis.Proofs.Pairing.SheetChart
import Canon.Lemmas.CGP.Pants.PositiveMap

/-!
# Sheared charts of the outside

The points of space off the model handlebody are points of its outside.  A cube placed over the
plane and sheared vertically by a function that vanishes near given points stands, over these
points, vertically on the upper sheet, so there it is a product with the collar of the outside.

## Main definitions

* `SkeinStructure.GraphBasis.Model.Outside.fromSpace`: the point of the outside at a point of
  space off the handlebody.
* `SkeinStructure.GraphBasis.closingShear`: the sheared placing of the cube.
* `SkeinStructure.GraphBasis.closingGraph`, `SkeinStructure.GraphBasis.closingCobordism`: the
  closing of a surface with marked points on the upper sheet drawn in a sheared cube.

## Main results

* `SkeinStructure.GraphBasis.isProductEnd_closingShear`: the sheared cube ends as a product.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function
open DGGPR.StateSpace.SphereGluing (near far turnInv)

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

namespace Model

variable (G : ℕ)

/-- The bicollar is vertical over the upper sheet. -/
theorem bicollar_sheetPoint {q : ℝ × ℝ} (hq : q ∈ flat G) (t : ℝ) :
    bicollar G (t, sheetPoint G q) =
      (q.1, q.2, √(Canon.HandlebodyProfile.edge - Canon.DoubleModel.collarLevel G (-t))) :=
  spaceCollar_sheetPoint G hq (-t)

namespace Outside

/-- A point off the handlebody is not the origin. -/
theorem ne_zero_of_notMem_solid {p : ℝ × ℝ × ℝ} (hp : p ∉ Model.solid G) : p ≠ 0 :=
  fun h => hp (h ▸ Model.openSolid_subset_solid G (zero_mem_openSolid G))

/-- The point of the outside at a point of space off the handlebody. -/
def fromSpace (p : ℝ × ℝ × ℝ) : (bordism G).carrier :=
  ofSpace G (turnInv p)

/-- Off the handlebody a point of space taken to the outside reads as its inversion. -/
theorem toSpace_fromSpace {p : ℝ × ℝ × ℝ} (hp : p ∉ Model.solid G) :
    toSpace G (fromSpace G p) = turnInv p :=
  toSpace_ofSpace G (openSolid_subset_solid G (turnInv_mem_openSolid G hp))

/-- The collar of the outside is that of the handlebody seen from outside. -/
theorem inCollar_eq_fromSpace (u : EuclideanHalfSpace 1) (x : (surface G).carrier) :
    (bordism G).inCollar (u, x) = fromSpace G (bicollar G (u.1 0, x)) :=
  ((congrArg (ofSpace G) (toSpace_inCollar G u x)).symm.trans (ofSpace_toSpace G _)).symm

/-- Off the handlebody the map to the outside is smooth. -/
theorem contMDiffOn_fromSpace :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (fromSpace G) (Model.solid G)ᶜ := by
  refine (contMDiffOn_ofSpace G).comp (fun p hp => ?_) fun p hp => turnInv_mem_openSolid G hp
  exact (contDiffAt_turnInv (ne_zero_of_notMem_solid G hp)).contMDiffAt.contMDiffWithinAt

/-- Off the handlebody the map to the outside is injective. -/
theorem injOn_fromSpace : InjOn (fromSpace G) (Model.solid G)ᶜ := fun p hp q hq h => by
  have e := congrArg (toSpace G) h
  rw [toSpace_fromSpace G hp, toSpace_fromSpace G hq] at e
  rw [← DGGPR.StateSpace.SphereGluing.turnInv_turnInv p, e,
    DGGPR.StateSpace.SphereGluing.turnInv_turnInv]

/-- The inversion preserves the orientation of space. -/
theorem preservesAt_turnInv {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) turnInv p := by
  refine Manifold.Orientation.PreservesAt.of_comp_left
    (DGGPR.StateSpace.SphereGluing.preservesAt_near _)
    ((DGGPR.StateSpace.SphereGluing.preservesAt_far p).congr_of_eventuallyEq ?_)
    ((DGGPR.StateSpace.SphereGluing.isLocalDiffeomorph_near _).mdifferentiableAt (by simp))
    ((contDiffAt_turnInv hp).contMDiffAt.mdifferentiableAt (by simp))
  filter_upwards [isOpen_ne.mem_nhds hp] with q hq
  exact DGGPR.StateSpace.SphereGluing.far_eq_near hq

/-- Off the handlebody the map to the outside keeps the orientation. -/
theorem preservesAt_fromSpace {p : ℝ × ℝ × ℝ} (hp : p ∉ Model.solid G) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (bordism G).orientation (fromSpace G) p :=
  (preservesAt_ofSpace G (turnInv_mem_openSolid G hp)).comp
    (preservesAt_turnInv (ne_zero_of_notMem_solid G hp))
    (((contMDiffOn_ofSpace G).contMDiffAt
      ((isOpen_openSolid G).mem_nhds (turnInv_mem_openSolid G hp))).mdifferentiableAt (by simp))
    ((contDiffAt_turnInv (ne_zero_of_notMem_solid G hp)).contMDiffAt.mdifferentiableAt (by simp))

end Outside

end Model

variable (G : ℕ) (o w : ℝ × ℝ) (c : ℝ) (s : ℝ × ℝ → ℝ)

/-- The cube placed over the plane above the upper sheet and sheared vertically by `s`. -/
def closingShear (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (o.1 + w.1 * p.1, o.2 + w.2 * p.2.1, sheetHeight G + c * p.2.2 + s (p.1, p.2.1))

variable {G o w c s}

/-- A shear with nonzero sides is injective. -/
theorem injective_closingShear (hw : w.1 ≠ 0) (hw' : w.2 ≠ 0) (hc : c ≠ 0) :
    Function.Injective (closingShear G o w c s) := by
  rintro ⟨x, y, t⟩ ⟨x', y', t'⟩ h
  simp only [closingShear, Prod.mk.injEq, add_right_inj, mul_right_inj' hw,
    mul_right_inj' hw'] at h
  obtain ⟨rfl, rfl, h⟩ := h
  simp only [add_left_inj, add_right_inj, mul_right_inj' hc] at h
  rw [h]

/-- A shear by a smooth function is smooth. -/
theorem contDiff_closingShear (hs : ContDiff ℝ ∞ s) : ContDiff ℝ ∞ (closingShear G o w c s) := by
  unfold closingShear
  fun_prop

/-- A shear with positive sides keeps the orientation. -/
theorem preservesAt_closingShear (hw : 0 < w.1) (hw' : 0 < w.2) (hc : 0 < c)
    (hs : ContDiff ℝ ∞ s) (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      (closingShear G o w c s) p := by
  let P : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have h : HasFDerivAt (closingShear G o w c s)
      ((w.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((w.2 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          (c • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
            (fderiv ℝ s (P p)).comp P))) p :=
    ((hasFDerivAt_fst.const_mul w.1).const_add o.1).prodMk
      (((((hasFDerivAt_fst.comp p hasFDerivAt_snd)).const_mul w.2).const_add o.2).prodMk
        ((((hasFDerivAt_snd.comp p hasFDerivAt_snd).const_mul c).const_add (sheetHeight G)).add
          (((hs.differentiable (by simp) _).hasFDerivAt).comp p P.hasFDerivAt)))
  refine CGP.Pants.preservesAt_of_det3_fderiv_pos ?_
  rw [h.fderiv]
  simp [det3, P, Prod.mk_zero_zero]
  positivity

/-- The drawing part of space on which the sheared cube is outside the handlebody. -/
def closingNhd (G : ℕ) (o w : ℝ × ℝ) (c : ℝ) (s : ℝ × ℝ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  openCube ∩ closingShear G o w c s ⁻¹' (Model.solid G)ᶜ

/-- The part of the cube that a shear places off the handlebody is open. -/
theorem isOpen_closingNhd (hs : ContDiff ℝ ∞ s) : IsOpen (closingNhd G o w c s) := by
  have hK : IsClosed (Model.solid G) := (Model.range_toSpace G ▸
    isCompact_range (Model.contMDiff_toSpace G).continuous).isClosed
  exact isOpen_openCube.inter (hK.isOpen_compl.preimage (contDiff_closingShear hs).continuous)

/-- A point over a flat point above the upper sheet is off the handlebody. -/
theorem notMem_solid_of_sheetHeight_lt {p : ℝ × ℝ × ℝ} (hp : (p.1, p.2.1) ∈ Model.flat G)
    (h : sheetHeight G < p.2.2) : p ∉ Model.solid G := by
  rw [mem_solid_iff, sheetProfile_of_mem_flat G hp, not_le]
  exact pow_lt_pow_left₀ h (sheetHeight_pos G).le two_ne_zero

/-- Where a graph ends as a product its neighbourhood is not empty. -/
theorem nonempty_nhd_of_isProductEnd {C : Type u} {F : ClosedOrientedManifold 2} {X : Type*}
    {e : EuclideanHalfSpace 1 × F.carrier → X} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X}
    {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : DGGPR.MarkedPoint C F}
    (h : DGGPR.IsProductEnd e N φ top a p) : N.Nonempty := by
  obtain ⟨-, -, g, k, U, δ, -, ha, hδ, -, -, -, -, -, hN⟩ := h
  exact ⟨_, (hN a.1 ha (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩).1⟩

/-- **The sheared cube ends as a product on the upper sheet** over a point of the bottom face near
which the shear vanishes. -/
theorem isProductEnd_closingShear {C : Type u} (hc : 0 < c)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a.1 ∈ openSquare)
    (hflat : Model.fillingPlace o w a.1 ∈ Model.flat G) (hs : ∀ᶠ q in 𝓝 a.1, s q = 0)
    {v : {v : ℝ × ℝ // v ≠ 0}} (hv : v.1 = (w.1 * a.2.1.1, w.2 * a.2.1.2)) :
    DGGPR.IsProductEnd (Model.Outside.bordism G).inCollar (closingNhd G o w c s)
      (Model.Outside.fromSpace G ∘ closingShear G o w c s) false a
      (Model.sheetMark G ⟨_, hflat⟩ v a.2.2) := by
  set k : ℝ → ℝ := fun t => (√(Canon.HandlebodyProfile.edge -
    Canon.DoubleModel.collarLevel G (-t)) - sheetHeight G) / c with hk
  have hkc : Continuous k :=
    ((continuous_const.sub ((Canon.DoubleModel.contDiff_collarLevel G).continuous.comp
      continuous_neg)).sqrt.sub continuous_const).div_const c
  have hk0 : k 0 = 0 := by
    simp [hk, sheetHeight, Canon.DoubleModel.collarLevel_zero]
  have hkpos : ∀ t, 0 < t → 0 < k t := fun t ht => by
    refine div_pos (sub_pos.2 ?_) hc
    refine Real.sqrt_lt_sqrt (sub_nonneg.2 (Model.level_half_lt_edge G).le) (sub_lt_sub_left ?_ _)
    rw [← Canon.DoubleModel.collarLevel_zero]
    exact Canon.DoubleModel.strictMono_collarLevel G (neg_lt_zero.2 ht)
  obtain ⟨δ, hδ, hkδ⟩ := Metric.eventually_nhds_iff.1
    ((hkc.tendsto 0).eventually (Iio_mem_nhds (show k 0 < 1 by simp [hk0])))
  have hk01 : ∀ t ∈ Ioo 0 δ, k t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨hkpos t ht.1, hkδ (show dist t 0 < δ by
      rw [Real.dist_0_eq_abs, abs_of_pos ht.1]; exact ht.2)⟩
  have hcp : Continuous (Model.fillingPlace o w) := by unfold Model.fillingPlace; fun_prop
  obtain ⟨U, hU, hUo, haU⟩ := eventually_nhds_iff.1 (hs.and
    (((isOpen_Ioo.prod isOpen_Ioo).eventually_mem ha).and
      (((Model.isOpen_flat G).preimage hcp).eventually_mem hflat)))
  refine ⟨rfl, rfl, fun q => Model.sheetPoint G (Model.fillingPlace o w q), k, U, δ, hUo, haU, hδ,
    hkc.continuousOn, hk01, ?_, rfl, ?_, fun q hq t ht => ?_⟩
  · exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa [level, hk0] using hkc.tendsto 0)
  · have hd : HasFDerivAt (Model.fillingPlace o w)
        ((w.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) a.1 :=
      ((hasFDerivAt_fst.const_mul w.1).const_add o.1).prodMk
        ((hasFDerivAt_snd.const_mul w.2).const_add o.2)
    refine (DFunLike.congr_fun (mfderiv_comp a.1 (Model.mdifferentiableAt_sheetPoint G hflat)
      hd.differentiableAt.mdifferentiableAt) a.2.1).trans ?_
    refine congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (Model.sheetPoint G) _) ?_
    rw [mfderiv_eq_fderiv, hd.fderiv, hv]
    rfl
  obtain ⟨hs0, hsq, hf⟩ := hU q hq
  have he : closingShear G o w c s (q.1, q.2, k t) =
      Model.bicollar G (t, Model.sheetPoint G (Model.fillingPlace o w q)) := by
    rw [Model.bicollar_sheetPoint G hf]
    simp [closingShear, Model.fillingPlace, hs0, hk, mul_div_cancel₀ _ hc.ne']
  refine ⟨⟨⟨hsq, hk01 t ht⟩, ?_⟩, ?_⟩
  · refine notMem_solid_of_sheetHeight_lt (by simpa [closingShear, Model.fillingPlace] using hf) ?_
    simp [closingShear, hs0, mul_pos hc (hkpos t ht.1)]
  · rw [comp_apply, he, Model.Outside.inCollar_eq_fromSpace,
      show (Manifold.halfLineMk t).1 0 = t from Manifold.halfLineCoord_mk_of_nonneg ht.1.le]

section Graph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {l : Model.Lagrangian G} {n : ℕ} {place : Fin n → {q : ℝ × ℝ // q ∈ Model.flat G}}
  {hplace : Function.Injective place}
  {v : {v : ℝ × ℝ // v ≠ 0}} {row : Fin n → C × Bool} {A : Boundary C}

/-- The hypotheses on a drawing in the cube to be placed by a shear as a closing of the marked
surface: the shear is smooth and vanishes near the points of the bottom face, these lie under the
marked points, and the drawing lands off the handlebody. -/
structure IsClosingShear (place : Fin n → {q : ℝ × ℝ // q ∈ Model.flat G})
    (v : {v : ℝ × ℝ // v ≠ 0}) (row : Fin n → C × Bool) (o w : ℝ × ℝ) (c : ℝ) (s : ℝ × ℝ → ℝ)
    (D : Diagram A (Boundary.empty : Boundary C)) : Prop where
  pos : 0 < w.1 ∧ 0 < w.2 ∧ 0 < c
  contDiff : ContDiff ℝ ∞ s
  exists_pts : ∃ (x : Fin n → ℝ × ℝ) (u : ℝ × ℝ), A.pts = range (fun i => (x i, u, row i)) ∧
    v.1 = (w.1 * u.1, w.2 * u.2) ∧
    ∀ i, Model.fillingPlace o w (x i) = (place i).1 ∧ ∀ᶠ q in 𝓝 (x i), s q = 0
  notMem_solid : ∀ p ∈ D.support ∩ openCube, closingShear G o w c s p ∉ Model.solid G

variable {D : Diagram A (Boundary.empty : Boundary C)}

/-- **The closing graph**: a drawing in the sheared cube, as a graph in the outside. -/
def closingGraph (l : Model.Lagrangian G) (hplace : Function.Injective place)
    (h : IsClosingShear place v row o w c s D) :
    DGGPR.CobordismGraph (S := Model.markedSurface G l place hplace v row)
      (S' := DGGPR.DecoratedSurface.empty) (Model.Outside.bordism G) where
  bottom := A
  top := Boundary.empty
  diagram := D
  nhd := closingNhd G o w c s
  chart _ := Model.Outside.fromSpace G ∘ closingShear G o w c s
  isOpen_nhd := isOpen_closingNhd h.contDiff
  support_subset_nhd p hp := ⟨hp.2, h.notMem_solid p hp⟩
  contMDiffOn_chart _ := (Model.Outside.contMDiffOn_fromSpace G).comp
    (contDiff_closingShear h.contDiff).contMDiff.contMDiffOn fun _ hp => hp.2
  injOn_chart _ := (Model.Outside.injOn_fromSpace G).comp
    (injective_closingShear h.pos.1.ne' h.pos.2.1.ne' h.pos.2.2.ne').injOn fun _ hp => hp.2
  preservesAt_chart _ p hp := (Model.Outside.preservesAt_fromSpace G hp.2).comp
    (preservesAt_closingShear h.pos.1 h.pos.2.1 h.pos.2.2 h.contDiff p)
    (((Model.Outside.contMDiffOn_fromSpace G).contMDiffAt
      ((Model.range_toSpace G ▸ isCompact_range
        (Model.contMDiff_toSpace G).continuous).isClosed.isOpen_compl.mem_nhds hp.2)
      ).mdifferentiableAt (by simp))
    ((contDiff_closingShear h.contDiff).contMDiff.mdifferentiableAt (by simp))
  bottom_end a ha := by
    obtain ⟨x, u, hA, hv, hx⟩ := h.exists_pts
    obtain ⟨i, rfl⟩ : a ∈ range fun i => (x i, u, row i) := hA ▸ ha
    have hflat : Model.fillingPlace o w (x i) ∈ Model.flat G := (hx i).1 ▸ (place i).2
    have hp := isProductEnd_closingShear (c := c) h.pos.2.2 (a := (x i, u, row i))
      (A.mem_openSquare _ ha) hflat (hx i).2 hv
    rw [show (⟨_, hflat⟩ : {q // q ∈ Model.flat G}) = place i from Subtype.ext (hx i).1] at hp
    exact ⟨_, mem_range_self i, nonempty_nhd_of_isProductEnd hp, hp⟩
  marks_bottom p hp := by
    obtain ⟨i, rfl⟩ := hp
    obtain ⟨x, u, hA, hv, hx⟩ := h.exists_pts
    have ha : (x i, u, row i) ∈ A.pts := hA ▸ mem_range_self i
    have hflat : Model.fillingPlace o w (x i) ∈ Model.flat G := (hx i).1 ▸ (place i).2
    have hp := isProductEnd_closingShear (c := c) h.pos.2.2 (a := (x i, u, row i))
      (A.mem_openSquare _ ha) hflat (hx i).2 hv
    rw [show (⟨_, hflat⟩ : {q // q ∈ Model.flat G}) = place i from Subtype.ext (hx i).1] at hp
    exact ⟨_, ha, nonempty_nhd_of_isProductEnd hp, hp⟩
  top_end _ ha := ha.elim
  marks_top _ hp := hp.elim

/-- **The closing graph read in space** through the inversion has the figure of the drawing
placed by the shear. -/
theorem map_figure_closingGraph (h : IsClosingShear place v row o w c s D)
    (hne : (closingNhd G o w c s).Nonempty) :
    ManifoldFigure.map 𝓘(ℝ, ℝ × ℝ × ℝ) (turnInv ∘ Model.Outside.toSpace G)
        (closingGraph l hplace h).figure =
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (closingShear G o w c s)
        ({z ∈ D.figure.1 | z.1 ∈ openCube}, D.figure.2) := by
  refine map_figure_eq (closingGraph l hplace h) hne (fun p hp => ?_) fun p hp => ?_
  · have hp' : closingShear G o w c s p ∉ Model.solid G := hp.2
    refine ((contDiffAt_turnInv ?_).contMDiffAt.comp _
      (Model.Outside.contMDiff_toSpace G).contMDiffAt).mdifferentiableAt (by simp)
    rw [show (closingGraph l hplace h).chart hne p =
      Model.Outside.fromSpace G (closingShear G o w c s p) from rfl,
      Model.Outside.toSpace_fromSpace G hp']
    exact DGGPR.StateSpace.SphereGluing.turnInv_ne_zero
      (Model.Outside.ne_zero_of_notMem_solid G hp')
  · show turnInv (Model.Outside.toSpace G
      (Model.Outside.fromSpace G (closingShear G o w c s p))) = _
    rw [Model.Outside.toSpace_fromSpace G hp.2,
      DGGPR.StateSpace.SphereGluing.turnInv_turnInv]

/-- The marked points in space are the drawing's points of the bottom face. -/
theorem turnInv_toSpace_inEnd (h : IsClosingShear place v row o w c s D) :
    (turnInv ∘ Model.Outside.toSpace G) '' ((Model.Outside.bordism G).inEnd ''
        (DGGPR.MarkedPoint.pt '' (Model.markedSurface G l place hplace v row).marks)) =
      (fun a => closingShear G o w c s (a.1.1, a.1.2, 0)) '' A.pts := by
  obtain ⟨x, u, hA, hv, hx⟩ := h.exists_pts
  have hmarks : (Model.markedSurface G l place hplace v row).marks =
      range fun i => Model.sheetMark G (place i) v (row i) := rfl
  rw [hA, hmarks]
  simp only [← range_comp]
  refine congrArg range (funext fun i => ?_)
  show turnInv (Model.Outside.toSpace G ((Model.Outside.bordism G).inCollar
    (Manifold.halfLineMk 0, Model.sheetPoint G (place i).1))) = _
  rw [Model.Outside.toSpace_inCollar, DGGPR.StateSpace.SphereGluing.turnInv_turnInv,
    show (Manifold.halfLineMk 0).1 0 = 0 from Manifold.halfLineCoord_mk_of_nonneg le_rfl,
    Model.bicollar_sheetPoint G (place i).2, ← (hx i).1]
  simp [closingShear, Model.fillingPlace, (hx i).2.self_of_nhds, sheetHeight,
    Canon.DoubleModel.collarLevel_zero]

/-- **The closing graph read in space** has the points of the drawing placed by the shear. -/
theorem image_support_closingGraph (h : IsClosingShear place v row o w c s D) :
    (turnInv ∘ Model.Outside.toSpace G) '' (closingGraph l hplace h).support =
      closingShear G o w c s '' D.support := by
  have hrepr : (closingGraph l hplace h).support =
      (Model.Outside.fromSpace G ∘ closingShear G o w c s) '' (D.support ∩ openCube) ∪
        (Model.Outside.bordism G).inEnd ''
          (DGGPR.MarkedPoint.pt '' (Model.markedSurface G l place hplace v row).marks) := by
    unfold DGGPR.CobordismGraph.support
    rw [show (DGGPR.DecoratedSurface.empty : DGGPR.DecoratedSurface C).marks = ∅ from rfl,
      image_empty, image_empty, union_empty]
    refine congrArg (· ∪ _) (subset_antisymm (iUnion_subset fun _ => subset_rfl) ?_)
    rintro _ ⟨p, hp, rfl⟩
    exact mem_iUnion.2 ⟨⟨p, hp.2, h.notMem_solid p hp⟩, p, hp, rfl⟩
  rw [hrepr, image_union, turnInv_toSpace_inEnd h, ← image_comp]
  have e : EqOn ((turnInv ∘ Model.Outside.toSpace G) ∘ Model.Outside.fromSpace G ∘
      closingShear G o w c s) (closingShear G o w c s) (D.support ∩ openCube) := fun p hp => by
    simp only [comp_apply, Model.Outside.toSpace_fromSpace G (h.notMem_solid p hp),
      DGGPR.StateSpace.SphereGluing.turnInv_turnInv]
  rw [e.image_eq]
  ext z
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact mem_image_of_mem _ hp.1
    · obtain ⟨b, -, hb⟩ := D.boundary_covered false a ha
      refine ⟨_, Or.inl (mem_iUnion.2 ⟨b.1, level b.2, ?_, hb⟩), by simp [level]⟩
      cases b.2 <;> simp [level]
  · rintro ⟨p, hp, rfl⟩
    rcases DGGPR.mem_openCube_or_face D hp with hc | ⟨top, a, ha, rfl⟩
    · exact Or.inl (mem_image_of_mem _ ⟨hp, hc⟩)
    · cases top
      · exact Or.inr ⟨a, ha, by simp [level]⟩
      · exact ha.elim

/-- The closing graph stays away from infinity. -/
theorem toSpace_ne_zero_of_mem_support (h : IsClosingShear place v row o w c s D)
    {x : (Model.Outside.bordism G).carrier} (hx : x ∈ (closingGraph l hplace h).support) :
    Model.Outside.toSpace G x ≠ 0 := by
  obtain ⟨p, hp, he⟩ := (image_support_closingGraph h).le (mem_image_of_mem _ hx)
  intro h0
  simp only [comp_apply, h0, show turnInv 0 = 0 by simp [turnInv]] at he
  rcases DGGPR.mem_openCube_or_face D hp with hc | ⟨top, a, ha, rfl⟩
  · exact Model.Outside.ne_zero_of_notMem_solid G (h.notMem_solid p ⟨hp, hc⟩) he
  · cases top
    · obtain ⟨x', u, hA, -, hx'⟩ := h.exists_pts
      obtain ⟨i, rfl⟩ : a ∈ range fun i => (x' i, u, row i) := hA ▸ ha
      have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) he
      simp [closingShear, level, (hx' i).2.self_of_nhds] at this
      exact (sheetHeight_pos G).ne' this
    · exact ha.elim

variable (l hplace) in
/-- **The closing** of weight zero. -/
def closingCobordism (h : IsClosingShear place v row o w c s D) :
    DGGPR.DecoratedCobordism (Model.markedSurface G l place hplace v row)
      DGGPR.DecoratedSurface.empty where
  toBordismB := Model.Outside.bordism G
  graph := closingGraph l hplace h
  weight := 0

end Graph

end SkeinStructure.GraphBasis

end
