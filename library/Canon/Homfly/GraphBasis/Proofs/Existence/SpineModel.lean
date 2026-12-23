/-
The spine in the standard handlebody.
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.Drawing
import Canon.Homfly.GraphBasis.Proofs.Existence.SurfaceInSpace
import Canon.Homfly.GraphBasis.Proofs.Pairing.SheetChart

/-!
# The spine as a filling of the marked model surface

The drawing, carried back from the cube to space, is a filling of the model surface with marked
points on the upper sheet over the feet.  Read in space its graph is the spine.

## Main definitions

* `SkeinStructure.GraphBasis.spineMark`, `spineSurface`: the marked surface.
* `SkeinStructure.GraphBasis.spineFilling`: the filling.

## Main results

* `SkeinStructure.GraphBasis.exists_homeomorph_support_compl`: the product structure of the
  complement of the graph.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB CategoryTheory MonoidalCategory Set Function Filter DGGPR
open Canon.HandlebodyProfile (rounded)

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable (G n : ℕ)

/-- The point of the plane below the mark `m`, as a point of the flat part. -/
def markPlace (m : Fin n) : {q : ℝ × ℝ // q ∈ Model.flat G} :=
  ⟨foot n m, core_subset_flat G n (foot_mem_core G n m)⟩

/-- The feet of the marks are distinct. -/
theorem injective_markPlace : Function.Injective (markPlace G n) := fun m m' h => by
  have h' : node n ((m : ℕ) + 1) = node n ((m' : ℕ) + 1) :=
    congrArg (fun x => x.1.1) h
  have := (strictMono_node n).injective h'
  exact Fin.ext (by omega)

/-- The framing of the marks in the plane. -/
def markVector : {v : ℝ × ℝ // v ≠ 0} :=
  ⟨(0, -(2 * halfSide G)), fun h => by
    have := halfSide_pos G
    have := congrArg Prod.snd h
    simp only [Prod.snd_zero] at this
    linarith⟩

variable {C : Type u} (row : Fin n → C × Bool)

/-- The marked point at the end of the segment `m`. -/
abbrev spineMark (m : Fin n) : MarkedPoint C (Model.surface G) :=
  Model.sheetMark G (markPlace G n m) (markVector G) (row m)

/-- The model surface with these marks. -/
abbrev spineSurface : DecoratedSurface C :=
  Model.markedSurface G ⟨_, (exists_isLagrangianB (Model.surface G)).choose_spec⟩ (markPlace G n)
    (injective_markPlace G n) (markVector G) row

/-- The marked points are distinct. -/
theorem injective_pt_spineMark : Function.Injective fun m => (spineMark G n row m).pt :=
  fun _ _ h =>
  injective_markPlace G n (Subtype.ext (Model.sheetPoint_injOn G (markPlace G n _).2
    (markPlace G n _).2 h))

/-- The origin of the shear that carries the cube back to the box round the handlebody. -/
abbrev cubeOrigin : ℝ × ℝ := (-halfSide G, -halfSide G)

/-- The sides of the box round the handlebody. -/
abbrev cubeSides : ℝ × ℝ := (2 * halfSide G, 2 * halfSide G)

/-- The map from the cube back to space. -/
abbrev cubeShear : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  Model.shearMap G (cubeOrigin G) (cubeSides G) 2 0

/-- The map back to space undoes the map to the cube. -/
theorem cubeShear_toCube (p : ℝ × ℝ × ℝ) : cubeShear G (toCube G p) = p := by
  have := halfSide_pos G
  have := sheetHeight_pos G
  simp only [cubeShear, Model.shearMap, toCube, cubeScale, Prod.fst_add, Prod.snd_add,
    Pi.zero_apply, add_zero]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> field_simp <;> ring

/-- The place of a mark goes back to its foot. -/
theorem fillingPlace_markPosition (m : Fin n) :
    Model.fillingPlace (cubeOrigin G) (cubeSides G) (markPosition G n m) = foot n m := by
  have := halfSide_pos G
  refine Prod.ext ?_ ?_ <;> simp only [Model.fillingPlace, markPosition, foot] <;>
    field_simp <;> ring

/-- A marked point read in space is over its foot. -/
theorem toSpace_outEnd_spineMark (m : Fin n) :
    Model.toSpace G ((Model.bordism G).outEnd (spineMark G n row m).pt) =
      ((foot n m).1, (foot n m).2, sheetHeight G) := by
  refine (Model.toSpace_outCollar_sheetPoint G (markPlace G n m).2 le_rfl).trans ?_
  rw [Canon.DoubleModel.collarLevel_zero]
  rfl

/-- The marked points are the tops of the segments. -/
theorem mem_pt_marks_iff (x : (Model.surface G).carrier) :
    x ∈ MarkedPoint.pt '' (spineSurface G n row).marks ↔
      (surfaceHomeomorph G x : ℝ × ℝ × ℝ) ∈ spineTops G n := by
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    show Model.toSpace G _ ∈ _
    rw [toSpace_outEnd_spineMark]
    exact ⟨mem_range_self m, rfl⟩
  · rintro ⟨⟨m, hm⟩, hz⟩
    refine ⟨_, mem_range_self m, (surfaceHomeomorph G).injective (Subtype.ext ?_)⟩
    show Model.toSpace G _ = _
    rw [toSpace_outEnd_spineMark]
    exact Prod.ext (congrArg Prod.fst hm :) (Prod.ext (congrArg Prod.snd hm :) hz.symm)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Limits.HasZeroMorphisms C]

/-- The drawing goes back onto the spine. -/
theorem cubeShear_image_support :
    cubeShear G '' (spineDiagram G n row).support = spineSet G n := by
  rw [support_spineDiagram, image_image]
  simp [cubeShear_toCube]

/-- The drawing is placed by the shear as a filling. -/
theorem isFillingShear_spineDiagram :
    Model.IsFillingShear G (markPlace G n) (markVector G) row (cubeOrigin G) (cubeSides G) 2 0
      (spineDiagram G n row) where
  pos := by
    have := halfSide_pos G
    refine ⟨?_, ?_, two_pos⟩ <;> positivity
  contDiff := contDiff_const
  exists_pts := ⟨markPosition G n, (0, -1), rfl, by simp [markVector],
    fun m => ⟨fillingPlace_markPosition G n m, Eventually.of_forall fun _ => rfl⟩⟩
  mem_openSolid := by
    rintro q ⟨hq, hc⟩
    have hp : cubeShear G q ∈ spineSet G n :=
      cubeShear_image_support G n row ▸ mem_image_of_mem _ hq
    refine Model.mem_openSolid_of_abs_lt G (fst_snd_mem_flat G n hp) ?_
    obtain ⟨h0, h1⟩ : q.2.2 ∈ Ioo (0 : ℝ) 1 := hc.2
    have hH := sheetHeight_pos G
    show |sheetHeight G * (1 + 2 * (q.2.2 - 1)) + 0| < sheetHeight G
    rw [abs_lt]
    constructor <;> nlinarith

/-- The filling of the marked model surface by the spine. -/
def spineFilling : DecoratedCobordism DecoratedSurface.empty (spineSurface G n row) :=
  Model.fillingCobordism _ (injective_markPlace G n) (isFillingShear_spineDiagram G n row)

/-- **The points of the graph are the points over the spine.** -/
theorem mem_support_iff (w : (Model.bordism G).carrier) :
    w ∈ (spineFilling G n row).graph.support ↔ Model.toSpace G w ∈ spineSet G n := by
  refine ((Model.injective_toSpace G).mem_set_image (s := (spineFilling G n row).graph.support)
    (a := w)).symm.trans (iff_of_eq (congrArg (Model.toSpace G w ∈ ·) ?_))
  exact (Model.image_support_fillingGraph (hplace := injective_markPlace G n)
    (isFillingShear_spineDiagram G n row)).trans (cubeShear_image_support G n row)

/-- **The complement of the graph is the surface off the marks times `[0, 1)`.** -/
theorem exists_homeomorph_support_compl :
    ∃ h : {x : (Model.bordism G).carrier // x ∉ (spineFilling G n row).graph.support} ≃ₜ
        {p : (spineSurface G n row).surface.carrier //
          p ∉ MarkedPoint.pt '' (spineSurface G n row).marks} × Ico (0 : ℝ) 1,
      ∀ x p, x.1 = (Model.bordism G).outEnd p.1 → h x = (p, ⟨0, le_rfl, zero_lt_one⟩) := by
  obtain ⟨e, he⟩ := exists_homeomorph_spine_compl G n
  let a : {x : (Model.bordism G).carrier // x ∉ (spineFilling G n row).graph.support} ≃ₜ
      {p : Model.solid G // p.1 ∉ spineSet G n} :=
    ((Model.isEmbedding_toSpace G).toHomeomorph.trans
      (Homeomorph.setCongr (Model.range_toSpace G))).subtype
      fun x => not_congr (mem_support_iff G n row x)
  let b : {p : (spineSurface G n row).surface.carrier //
        p ∉ MarkedPoint.pt '' (spineSurface G n row).marks} ≃ₜ
      {p : surfaceInSpace G // p.1 ∉ spineTops G n} :=
    (surfaceHomeomorph G).subtype fun x => not_congr (mem_pt_marks_iff G n row x)
  refine ⟨a.trans (e.trans (b.symm.prodCongr (Homeomorph.refl _))), fun x p hxp => ?_⟩
  show Prod.map b.symm id (e (a x)) = _
  rw [he (a x) (b p) (congrArg (Model.toSpace G) hxp)]
  exact Prod.ext (b.symm_apply_apply p) rfl

end SkeinStructure.GraphBasis

end
