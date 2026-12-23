import Canon.Geometry.Manifold.Bordism.Halation
import Canon.Geometry.Manifold.Bordism.Halation.Germ
import Canon.Lemmas.Bordism.HalationCoorientation
import Canon.Lemmas.Bordism.HalationInclusion
import Canon.Lemmas.Bordism.InteriorHalation
import Canon.Lemmas.Bordism.InteriorModel
import Canon.Lemmas.Manifold.Orientation.Opens
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section

namespace HalationChecks

open CategoryTheory Limits Opposite Manifold Module TopologicalSpace Topology SmoothManifoldCat
open scoped ContDiff

/-- The point `ℝ⁰`. -/
abbrev point : SmoothManifoldCat where
  E := EuclideanSpace ℝ (Fin 0)
  H := EuclideanSpace ℝ (Fin 0)
  I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
  M := EuclideanSpace ℝ (Fin 0)

/-- The real line. -/
abbrev line : SmoothManifoldCat where
  E := ℝ
  H := ℝ
  I := 𝓘(ℝ, ℝ)
  M := ℝ

/-- The plane `ℝ × ℝ`. -/
abbrev plane : SmoothManifoldCat where
  E := ℝ × ℝ
  H := ℝ × ℝ
  I := 𝓘(ℝ, ℝ × ℝ)
  M := ℝ × ℝ

/-- The closed half-line `[0, ∞)`. -/
abbrev halfLine : SmoothManifoldCat where
  E := EuclideanSpace ℝ (Fin 1)
  H := EuclideanHalfSpace 1
  I := 𝓡∂ 1
  M := EuclideanHalfSpace 1
  t2Space := inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  secondCountableTopology :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})

/-- The `x`-axis `x ↦ (x, 0)` of the plane. -/
def xAxis : line.InteriorEmbedding plane where
  toFun x := (x, 0)
  isSmoothEmbedding := by
    refine ⟨⟨ℝ, inferInstance, inferInstance, fun x => ?_⟩, isEmbedding_prodMkLeft 0⟩
    refine IsImmersionAtOfComplement.mk_of_charts (.refl ℝ (ℝ × ℝ)) (chartAt ℝ x)
      (chartAt (ℝ × ℝ) (x, (0 : ℝ))) (mem_chart_source _ x) (mem_chart_source _ _)
      (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas _)
      (by simp [chartAt_self_eq]) ?_
    intro u _
    simp [chartAt_self_eq]
  range_subset_interior := by simp [ModelWithCorners.interior_eq_univ]


/-- The origin of the real line, as an embedding of the point. -/
def origin : point.InteriorEmbedding line where
  toFun _ := 0
  isSmoothEmbedding := by
    refine ⟨⟨ℝ, inferInstance, inferInstance, fun x => ?_⟩, IsEmbedding.of_subsingleton _⟩
    refine IsImmersionAtOfComplement.mk_of_charts
      (LinearEquiv.ofFinrankEq (EuclideanSpace ℝ (Fin 0) × ℝ) ℝ (by simp)).toContinuousLinearEquiv
      (chartAt _ x) (chartAt ℝ (0 : ℝ)) (mem_chart_source _ x) (mem_chart_source ℝ (0 : ℝ))
      (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas (0 : ℝ))
      (by simp) ?_
    intro u _
    obtain rfl : u = 0 := Subsingleton.elim _ _
    simp [chartAt_self_eq, Prod.mk_zero_zero]
  range_subset_interior := by simp [ModelWithCorners.interior_eq_univ]

/-- The real line in itself. -/
def lineSelf : line.InteriorEmbedding line :=
  ⟨id, IsSmoothEmbedding.id, by simp [ModelWithCorners.interior_eq_univ]⟩

/-- An embedding into the interior is a homeomorphism onto its image. -/
theorem isEmbedding_toFun {X Y : SmoothManifoldCat} (e : X.InteriorEmbedding Y) :
    IsEmbedding e.toFun :=
  e.isSmoothEmbedding.isEmbedding

theorem not_exists_interiorEmbedding_const :
    ¬ ∃ e : line.InteriorEmbedding line, e.toFun = fun _ => 0 := by
  rintro ⟨e, he⟩
  have h := e.isSmoothEmbedding.isEmbedding.injective (a₁ := 0) (a₂ := 1) (by simp [he])
  norm_num at h

theorem isEmpty_interiorEmbedding_line_point : IsEmpty (line.InteriorEmbedding point) :=
  ⟨fun e => by
    have h := e.isSmoothEmbedding.isEmbedding.injective (a₁ := (0 : ℝ)) (a₂ := 1)
      (Subsingleton.elim _ _)
    norm_num at h⟩

section TwoPoints

/-- The two points with the discrete topology, charted on `ℝ⁰`. -/
local instance : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Bool := ChartedSpace.ofDiscreteTopology

/-- The two points are a manifold of dimension `0`. -/
local instance : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ∞ Bool :=
  IsManifold.of_discreteTopology _

/-- The discrete space of two points, a manifold of dimension `0`. -/
abbrev twoPoints : SmoothManifoldCat where
  E := EuclideanSpace ℝ (Fin 0)
  H := EuclideanSpace ℝ (Fin 0)
  I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
  M := Bool

/-- The map of the two points to the point is a smooth immersion, as is every map between
manifolds of dimension `0`. -/
theorem isImmersion_twoPoints_point :
    IsImmersion twoPoints.I point.I ∞ (fun _ : twoPoints.M => (0 : point.M)) := by
  refine ⟨EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, fun x => ?_⟩
  refine IsImmersionAtOfComplement.mk_of_charts
    (LinearEquiv.ofFinrankEq (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0))
      (EuclideanSpace ℝ (Fin 0)) (by simp)).toContinuousLinearEquiv
    (chartAt _ x) (chartAt _ (0 : EuclideanSpace ℝ (Fin 0))) (mem_chart_source _ x)
    (mem_chart_source _ (0 : EuclideanSpace ℝ (Fin 0)))
    (IsManifold.chart_mem_maximalAtlas x)
    (IsManifold.chart_mem_maximalAtlas (0 : EuclideanSpace ℝ (Fin 0))) (by simp) ?_
  intro u _
  exact Subsingleton.elim _ _

/-- Two points do not embed in one, although they immerse: an embedding into the interior is
injective, which a smooth immersion need not be. -/
theorem isEmpty_interiorEmbedding_twoPoints_point :
    IsEmpty (twoPoints.InteriorEmbedding point) :=
  ⟨fun e => Bool.noConfusion
    ((isEmbedding_toFun e).injective (a₁ := true) (a₂ := false) (Subsingleton.elim _ _))⟩

end TwoPoints

/-- The boundary point of the closed half-line. -/
def halfOrigin : EuclideanHalfSpace 1 := ⟨0, le_rfl⟩

theorem not_exists_interiorEmbedding_halfLine_id :
    ¬ ∃ e : halfLine.InteriorEmbedding halfLine, e.toFun = id := by
  rintro ⟨e, he⟩
  have h0 : halfOrigin ∈ (𝓡∂ 1).interior (EuclideanHalfSpace 1) :=
    e.range_subset_interior ⟨halfOrigin, by rw [he]; rfl⟩
  have h1 : extChartAt (𝓡∂ 1) halfOrigin halfOrigin ∈ interior (Set.range (𝓡∂ 1)) := h0
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at h1
  rw [extChartAt_coe, chartAt_self_eq] at h1
  simp [halfOrigin] at h1

/-- The inclusion of an open subset of the interior of `Y` is an embedding into the interior
of `Y`. -/
def ofOpensEmbedding (Y : SmoothManifoldCat) (U : Opens Y.M)
    (hU : (U : Set Y.M) ⊆ Y.I.interior Y.M) : (Y.ofOpens U).InteriorEmbedding Y where
  toFun := Subtype.val
  isSmoothEmbedding := IsSmoothEmbedding.of_opens (I := Y.I) U
  range_subset_interior := by rw [Subtype.range_coe]; exact hU

/-- The open half-line `(0, ∞)`, an open subset of the closed half-line. -/
def openHalfLine : Opens (EuclideanHalfSpace 1) :=
  ⟨{x | 0 < x.1 0}, isOpen_lt continuous_const
    ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val)⟩

theorem openHalfLine_subset_interior :
    (openHalfLine : Set (EuclideanHalfSpace 1)) ⊆ (𝓡∂ 1).interior (EuclideanHalfSpace 1) := by
  intro x hx
  show extChartAt (𝓡∂ 1) x x ∈ interior (Set.range (𝓡∂ 1))
  rw [interior_range_modelWithCornersEuclideanHalfSpace, extChartAt_coe, chartAt_self_eq]
  exact hx

/-- The open half-line in the closed half-line: an embedding into the interior of a manifold
with nonempty boundary. -/
def openHalfLineEmbedding : (halfLine.ofOpens openHalfLine).InteriorEmbedding halfLine :=
  ofOpensEmbedding halfLine openHalfLine openHalfLine_subset_interior

theorem range_openHalfLineEmbedding :
    Set.range openHalfLineEmbedding.toFun = {x : EuclideanHalfSpace 1 | 0 < x.1 0} :=
  Subtype.range_coe

/-- The coordinate `(u, w) ↦ u 0` of `ℝ¹ × ℝ⁰`, a continuous linear equivalence onto `ℝ`. -/
def coordEquiv : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0)) ≃L[ℝ] ℝ :=
  (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 0))).trans
    ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ))

theorem coordEquiv_apply (u : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin 0)) :
    coordEquiv (u, w) = u 0 := by
  simp [coordEquiv]

/-- The closed half-line in the line, `x ↦ x 0`: an embedding into the interior whose source
has a boundary point. -/
def halfLineInLine : halfLine.InteriorEmbedding line where
  toFun x := x.1 0
  isSmoothEmbedding := by
    refine ⟨⟨EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, fun x => ?_⟩,
      ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
        (Homeomorph.funUnique (Fin 1) ℝ)).isEmbedding.comp IsEmbedding.subtypeVal⟩
    refine IsImmersionAtOfComplement.mk_of_charts coordEquiv
      (chartAt _ x) (chartAt ℝ (x.1 0)) (mem_chart_source _ x) (mem_chart_source ℝ (x.1 0))
      (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas (x.1 0))
      (by simp [chartAt_self_eq]) ?_
    intro u hu
    have hu' : 0 ≤ u 0 := by
      simpa [chartAt_self_eq, OpenPartialHomeomorph.extend, modelWithCornersEuclideanHalfSpace]
        using hu
    simp [chartAt_self_eq, coordEquiv_apply, OpenPartialHomeomorph.extend,
      modelWithCornersEuclideanHalfSpace, hu']
  range_subset_interior := by simp [ModelWithCorners.interior_eq_univ]

/-- The origin of the half-line is a boundary point of the source. -/
theorem not_isInteriorPoint_halfOrigin :
    halfOrigin ∉ (𝓡∂ 1).interior (EuclideanHalfSpace 1) := by
  intro h0
  have h1 : extChartAt (𝓡∂ 1) halfOrigin halfOrigin ∈ interior (Set.range (𝓡∂ 1)) := h0
  rw [interior_range_modelWithCornersEuclideanHalfSpace, extChartAt_coe, chartAt_self_eq] at h1
  simp [halfOrigin] at h1

/-- The boundary point of the half-line goes to the origin of the line. -/
theorem halfLineInLine_halfOrigin : halfLineInLine.toFun halfOrigin = 0 :=
  rfl

/-- The image of the closed half-line is the closed ray `[0, ∞)` of the line. -/
theorem range_halfLineInLine : Set.range halfLineInLine.toFun = Set.Ici 0 := by
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    exact x.2
  · intro ht
    exact ⟨⟨EuclideanSpace.single 0 t, by simpa using ht⟩, by simp [halfLineInLine]⟩

theorem dim_halfLineInLine : halfLineInLine.dim = 1 := by
  simp [InteriorEmbedding.dim]

theorem codim_halfLineInLine : halfLineInLine.codim = 0 := by
  simp [InteriorEmbedding.codim, InteriorEmbedding.dim]


/-! ### Open submanifolds -/

/-- The manifold `Z` has no boundary. -/
def IsBoundaryless (Z : SmoothManifoldCat) : Prop :=
  BoundarylessManifold Z.I Z.M

/-- The smooth map `f` is a smooth embedding. -/
def IsEmb {X Y : SmoothManifoldCat} (f : X ⟶ Y) : Prop :=
  IsSmoothEmbedding X.I Y.I ∞ f.1

/-- The inclusion of the open submanifold `U` into `Y`. -/
def ofOpensIncl (Y : SmoothManifoldCat) (U : Opens Y.M) : Y.ofOpens U ⟶ Y :=
  ⟨Subtype.val, (contMDiff_subtype_val (I := Y.I) : ContMDiff Y.I Y.I ∞ (Subtype.val : U → Y.M))⟩

theorem isEmb_ofOpensIncl (Y : SmoothManifoldCat) (U : Opens Y.M) :
    IsEmb (ofOpensIncl Y U) ∧ Set.range (ofOpensIncl Y U).1 = U :=
  ⟨(IsSmoothEmbedding.of_opens (I := Y.I) U :
      IsSmoothEmbedding Y.I Y.I ∞ (Subtype.val : U → Y.M)), Subtype.range_coe⟩

theorem isBoundaryless_ofOpens_iff (Y : SmoothManifoldCat) (U : Opens Y.M) :
    IsBoundaryless (Y.ofOpens U) ↔ (U : Set Y.M) ⊆ Y.I.interior Y.M := by
  constructor
  · intro h x hx
    have h' : BoundarylessManifold Y.I U := h
    exact Y.I.isInteriorPoint_iff_isInteriorPoint_val.mp
      (BoundarylessManifold.isInteriorPoint (I := Y.I) (x := (⟨x, hx⟩ : U)))
  · intro h
    exact (⟨fun x => Y.I.isInteriorPoint_iff_isInteriorPoint_val.mpr (h x.2)⟩ :
      BoundarylessManifold Y.I U)

theorem isEmpty_ofOpens_bot (Y : SmoothManifoldCat) : IsEmpty (Y.ofOpens ⊥).M :=
  ⟨fun x => x.2⟩

theorem not_isBoundaryless_ofOpens_top_halfLine : ¬ IsBoundaryless (halfLine.ofOpens ⊤) := by
  rw [isBoundaryless_ofOpens_iff]
  intro h
  have h1 : extChartAt (𝓡∂ 1) halfOrigin halfOrigin ∈ interior (Set.range (𝓡∂ 1)) :=
    h (Set.mem_univ halfOrigin)
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at h1
  rw [extChartAt_coe, chartAt_self_eq] at h1
  simp [halfOrigin] at h1

/-! ### The inverse system of neighbourhoods -/

section System

variable {X Y : SmoothManifoldCat} (e : X.InteriorEmbedding Y)

theorem isBoundaryless_nbhdDiagram_obj (U : e.NbhdIndex) :
    IsBoundaryless (e.nbhdDiagram.obj U) :=
  (isBoundaryless_ofOpens_iff Y U.1).2 U.2.2

theorem exists_nbhdDiagram_obj_eq (U : Opens Y.M) (hX : Set.range e.toFun ⊆ U)
    (hU : IsBoundaryless (Y.ofOpens U)) :
    ∃ V : e.NbhdIndex, e.nbhdDiagram.obj V = Y.ofOpens U :=
  ⟨⟨U, hX, (isBoundaryless_ofOpens_iff Y U).1 hU⟩, rfl⟩

theorem nbhdDiagram_map_apply {U V : e.NbhdIndex} (h : U ⟶ V) (z : (e.nbhdDiagram.obj U).M) :
    ((e.nbhdDiagram.map h).1 z).1 = z.1 :=
  rfl

theorem corestrict_apply (U : e.NbhdIndex) (x : X.M) : ((e.corestrict U).1 x).1 = e.toFun x :=
  rfl

theorem corestrict_comp_nbhdDiagram_map {U V : e.NbhdIndex} (h : U ⟶ V) :
    e.corestrict U ≫ e.nbhdDiagram.map h = e.corestrict V :=
  rfl

end System


/-! ### Germs: the copresheaf of the pro-manifold of neighbourhoods -/

section Germ

variable {X Y : SmoothManifoldCat} (e : X.InteriorEmbedding Y)

/-- The germ along `X` of a smooth map defined on the neighbourhood `U` of `X` in `Y`: its class
in the copresheaf of the pro-manifold of neighbourhoods. -/
def germ (U : e.NbhdIndex) {Z : SmoothManifoldCat} (f : e.nbhdDiagram.obj U ⟶ Z) :
    e.nbhd.copresheaf.obj Z :=
  (colimit.ι (e.nbhd.diagram.op ⋙ coyoneda) (op U)).app Z f

/-- A smooth map out of `M`, as an element of the copresheaf of the constant pro-manifold. -/
def constGerm (M : SmoothManifoldCat) {Z : SmoothManifoldCat} (f : M ⟶ Z) :
    (ProManifold.of M).copresheaf.obj Z :=
  (colimit.ι ((ProManifold.of M).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩)).app Z f

theorem germ_nbhdDiagram_map_comp {U V : e.NbhdIndex} (h : U ⟶ V) {Z : SmoothManifoldCat}
    (f : e.nbhdDiagram.obj V ⟶ Z) : germ e U (e.nbhdDiagram.map h ≫ f) = germ e V f :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (colimit.w (e.nbhd.diagram.op ⋙ coyoneda) h.op) Z) f

theorem exists_germ_eq {Z : SmoothManifoldCat} (s : e.nbhd.copresheaf.obj Z) :
    ∃ (U : e.NbhdIndex) (f : e.nbhdDiagram.obj U ⟶ Z), germ e U f = s := by
  obtain ⟨U, f, hf⟩ := Types.jointly_surjective'
    ((colimitObjIsoColimitCompEvaluation (e.nbhd.diagram.op ⋙ coyoneda) Z).hom s)
  refine ⟨U.unop, f, ?_⟩
  have h1 := ConcreteCategory.congr_hom (colimitObjIsoColimitCompEvaluation_ι_app_hom
    (e.nbhd.diagram.op ⋙ coyoneda) U Z) f
  exact (colimitObjIsoColimitCompEvaluation (e.nbhd.diagram.op ⋙ coyoneda) Z).toEquiv.injective
    (h1.trans hf)

theorem toNbhd_germ (U : e.NbhdIndex) {Z : SmoothManifoldCat} (f : e.nbhdDiagram.obj U ⟶ Z) :
    e.toNbhd.hom.unop.app Z (germ e U f) = constGerm X (e.corestrict U ≫ f) := by
  have h : colimit.ι (e.nbhd.diagram.op ⋙ coyoneda) (op U) ≫ e.toNbhd.hom.unop =
      coyoneda.map (e.corestrict U).op ≫
        colimit.ι ((ProManifold.of X).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩) := by
    unfold InteriorEmbedding.toNbhd
    exact colimit.ι_desc (F := e.nbhd.diagram.op ⋙ coyoneda) _ (op U)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h Z) f

theorem germ_eq_germ_iff {U V : e.NbhdIndex} {Z : SmoothManifoldCat} (f : e.nbhdDiagram.obj U ⟶ Z)
    (g : e.nbhdDiagram.obj V ⟶ Z) :
    germ e U f = germ e V g ↔ ∃ (W : e.NbhdIndex) (hU : W ⟶ U) (hV : W ⟶ V),
      e.nbhdDiagram.map hU ≫ f = e.nbhdDiagram.map hV ≫ g := by
  let F := (e.nbhd.diagram.op ⋙ coyoneda) ⋙ (evaluation SmoothManifoldCat Type).obj Z
  let φ := colimitObjIsoColimitCompEvaluation (e.nbhd.diagram.op ⋙ coyoneda) Z
  have hφ : ∀ (W : e.NbhdIndex) (k : e.nbhdDiagram.obj W ⟶ Z),
      φ.hom (germ e W k) = colimit.ι F (op W) k := fun W k =>
    ConcreteCategory.congr_hom (colimitObjIsoColimitCompEvaluation_ι_app_hom
      (e.nbhd.diagram.op ⋙ coyoneda) (op W) Z) k
  have key : germ e U f = germ e V g ↔ colimit.ι F (op U) f = colimit.ι F (op V) g :=
    ⟨fun h => by rw [← hφ, ← hφ, h],
      fun h => φ.toEquiv.injective ((hφ U f).trans (h.trans (hφ V g).symm))⟩
  refine key.trans ((Types.FilteredColimit.colimit_eq_iff F (i := op U) (j := op V)
    (xi := f) (xj := g)).trans ?_)
  constructor
  · rintro ⟨W, a, b, h⟩
    exact ⟨W.unop, a.unop, b.unop, h⟩
  · rintro ⟨W, a, b, h⟩
    exact ⟨op W, a.op, b.op, h⟩

end Germ

/-! ### Constant pro-manifolds -/

theorem constGerm_bijective (M Z : SmoothManifoldCat) :
    Function.Bijective (constGerm M (Z := Z)) := by
  let G := (ProManifold.of M).diagram.op ⋙ coyoneda
  let F := G ⋙ (evaluation SmoothManifoldCat Type).obj Z
  let φ := colimitObjIsoColimitCompEvaluation G Z
  have hφ : ∀ k : M ⟶ Z, φ.hom (constGerm M k) = colimit.ι F (op ⟨⟨⟩⟩) k := fun k =>
    ConcreteCategory.congr_hom (colimitObjIsoColimitCompEvaluation_ι_app_hom G (op ⟨⟨⟩⟩) Z) k
  constructor
  · intro f g h
    have h' : colimit.ι F (op ⟨⟨⟩⟩) f = colimit.ι F (op ⟨⟨⟩⟩) g := by rw [← hφ, ← hφ, h]
    obtain ⟨k, a, b, hab⟩ := (Types.FilteredColimit.colimit_eq_iff F).1 h'
    have hf : F.map a f = f := Category.id_comp f
    have hg : F.map b g = g := Category.id_comp g
    rw [← hf, ← hg, hab]
  · intro s
    obtain ⟨U, f, hf⟩ := Types.jointly_surjective' (φ.hom s)
    exact ⟨f, φ.toEquiv.injective ((hφ f).trans hf)⟩

/-- The map of constant pro-manifolds given by a smooth map. -/
def constMap {M N : SmoothManifoldCat} (f : M ⟶ N) : ProManifold.of M ⟶ ProManifold.of N :=
  ⟨(colimit.desc ((ProManifold.of N).diagram.op ⋙ coyoneda)
    { pt := (ProManifold.of M).copresheaf
      ι := { app := fun _ => coyoneda.map f.op ≫
                colimit.ι ((ProManifold.of M).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩)
             naturality := fun _ _ _ => by ext; rfl } }).op⟩

theorem constMap_constGerm {M N Z : SmoothManifoldCat} (f : M ⟶ N) (g : N ⟶ Z) :
    (constMap f).hom.unop.app Z (constGerm N g) = constGerm M (f ≫ g) := by
  have h : colimit.ι ((ProManifold.of N).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩) ≫ (constMap f).hom.unop =
      coyoneda.map f.op ≫ colimit.ι ((ProManifold.of M).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩) := by
    unfold constMap
    exact colimit.ι_desc (F := (ProManifold.of N).diagram.op ⋙ coyoneda) _ (op ⟨⟨⟩⟩)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h Z) g

/-! ### Halations and their dimension -/

section Halation

variable {X : SmoothManifoldCat}

theorem isHalationOfDim_toNbhd {Y : SmoothManifoldCat} (e : X.InteriorEmbedding Y) :
    ProManifold.IsHalationOfDim e.toNbhd e.dim :=
  ⟨Y, e, rfl, ⟨Iso.refl _⟩⟩

theorem isHalationOfDim_of_iso {P Q : ProManifold} {f : ProManifold.of X ⟶ P}
    {g : ProManifold.of X ⟶ Q} {n : ℕ} (φ : Under.mk f ≅ Under.mk g)
    (h : ProManifold.IsHalationOfDim f n) : ProManifold.IsHalationOfDim g n := by
  obtain ⟨Y, e, hn, ⟨ψ⟩⟩ := h
  exact ⟨Y, e, hn, ⟨φ.symm ≪≫ ψ⟩⟩

theorem exists_halation_of_interiorEmbedding {Y : SmoothManifoldCat} (e : X.InteriorEmbedding Y) :
    ∃ A : ProManifold.Halation X, A.obj = Under.mk e.toNbhd :=
  ⟨⟨Under.mk e.toNbhd, e.dim, isHalationOfDim_toNbhd e⟩, rfl⟩

theorem exists_interiorEmbedding_of_halation (A : ProManifold.Halation X) :
    ∃ (Y : SmoothManifoldCat) (e : X.InteriorEmbedding Y), Nonempty (A.obj ≅ Under.mk e.toNbhd) := by
  obtain ⟨n, Y, e, -, ⟨φ⟩⟩ := A.property
  exact ⟨Y, e, ⟨φ⟩⟩

theorem exists_halation_of_iso (A : ProManifold.Halation X) (B : Under (ProManifold.of X))
    (φ : A.obj ≅ B) : ∃ A' : ProManifold.Halation X, A'.obj = B := by
  obtain ⟨n, h⟩ := A.property
  exact ⟨⟨B, n, isHalationOfDim_of_iso (f := A.obj.hom) (g := B.hom) φ h⟩, rfl⟩

/-- The halations over `X` form a full subcategory of the pro-manifolds under `X`. -/
theorem halation_map_bijective (A B : ProManifold.Halation X) :
    Function.Bijective fun φ : A ⟶ B => (φ.hom : A.obj ⟶ B.obj) :=
  ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun f => ⟨⟨f⟩, rfl⟩⟩

theorem not_isHalationOfDim_constMap_bot (f : line.ofOpens ⊥ ⟶ line) (n : ℕ) :
    ¬ ProManifold.IsHalationOfDim (constMap f) n := by
  rintro ⟨Y, e, -, ⟨φ⟩⟩
  let W : e.NbhdIndex := ⟨⊥, by rintro _ ⟨x, rfl⟩; exact x.2.elim, by simp⟩
  let g : e.nbhdDiagram.obj W ⟶ line.ofOpens ⊥ := ⟨fun y => y.2.elim, fun y => y.2.elim⟩
  obtain ⟨k, -⟩ := (constGerm_bijective line (line.ofOpens ⊥)).2
    (φ.hom.right.hom.unop.app (line.ofOpens ⊥) (germ e W g))
  exact (k.1 (0 : ℝ)).2

theorem not_exists_halation_constMap_bot (f : line.ofOpens ⊥ ⟶ line) :
    ¬ ∃ A : ProManifold.Halation (line.ofOpens ⊥), A.obj = Under.mk (constMap f) := by
  rintro ⟨A, hA⟩
  obtain ⟨n, h⟩ := A.property
  rw [hA] at h
  exact not_isHalationOfDim_constMap_bot f n h

theorem exists_germ_ne_and_toNbhd_eq :
    ∃ s t : origin.nbhd.copresheaf.obj line, s ≠ t ∧
      origin.toNbhd.hom.unop.app line s = origin.toNbhd.hom.unop.app line t := by
  let W : origin.NbhdIndex := ⟨⊤, by simp, by simp [ModelWithCorners.interior_eq_univ]⟩
  let f : origin.nbhdDiagram.obj W ⟶ line := ofOpensIncl line W.1
  let g : origin.nbhdDiagram.obj W ⟶ line := ⟨fun _ => 0, contMDiff_const⟩
  refine ⟨germ origin W f, germ origin W g, ?_, ?_⟩
  · rw [Ne, germ_eq_germ_iff]
    rintro ⟨V, a, b, h⟩
    have h0 : (0 : ℝ) ∈ (V.1 : Set ℝ) := V.2.1 ⟨0, rfl⟩
    obtain ⟨ε, hε, hV⟩ := Metric.isOpen_iff.1 V.1.isOpen 0 h0
    have hx : ε / 2 ∈ (V.1 : Set ℝ) := hV (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
    have hval : (ε / 2 : ℝ) = 0 := congrArg (fun k => k.1 ⟨ε / 2, hx⟩) h
    linarith
  · rw [toNbhd_germ, toNbhd_germ]
    exact congrArg (constGerm point) (Subtype.ext (funext fun _ => rfl))

/-- A pro-manifold map `φ : X̂ → X̂'` between the neighbourhood systems of two embeddings of `X`
that has a left inverse forces `dim Y ≤ dim Y'`, as soon as `X` has a point `x`: the identity of
a neighbourhood of `X` in `Y` is carried by `φ` to the class of a smooth map `g₁ : U₁ → V`, the
inverse carries the identity of `V` to the class of a smooth map `h₁ : V → U₀`, and on a smaller
neighbourhood `W` of `X` the composite `h₁ ∘ g₁` is the inclusion. Its differential at `e x` is
the identity, so that of `g₁` is injective. -/
theorem finrank_le_of_comp_eq_id {Y Y' : SmoothManifoldCat} (e : X.InteriorEmbedding Y)
    (e' : X.InteriorEmbedding Y')
    (x : X.M) (φ : e.nbhd ⟶ e'.nbhd) (ψ : e'.nbhd ⟶ e.nbhd) (hφψ : φ ≫ ψ = 𝟙 e.nbhd) :
    finrank ℝ Y.E ≤ finrank ℝ Y'.E := by
  let F := e.nbhd.diagram.op ⋙ coyoneda
  let F' := e'.nbhd.diagram.op ⋙ coyoneda
  have hc : ∀ T, IsColimit (((evaluation _ _).obj T).mapCocone (colimit.cocone F)) := fun T =>
    isColimitOfPreserves _ (colimit.isColimit F)
  have hc' : ∀ T, IsColimit (((evaluation _ _).obj T).mapCocone (colimit.cocone F')) := fun T =>
    isColimitOfPreserves _ (colimit.isColimit F')
  obtain ⟨U₀⟩ : Nonempty e.NbhdIndex := IsCofiltered.nonempty
  let T := Y.ofOpens U₀.1
  let a₀ : e.nbhd.copresheaf.obj T := (colimit.ι F (op U₀)).app T (𝟙 T)
  obtain ⟨V, h₁, hb⟩ := Types.jointly_surjective_of_isColimit (hc' T) (ψ.hom.unop.app T a₀)
  let T' := Y'.ofOpens V.unop.1
  let a₁ : e'.nbhd.copresheaf.obj T' := (colimit.ι F' V).app T' (𝟙 T')
  obtain ⟨U₁, g₁, hc1⟩ := Types.jointly_surjective_of_isColimit (hc T') (φ.hom.unop.app T' a₁)
  have key : (colimit.ι F U₁).app T (g₁ ≫ h₁) = a₀ := by
    have e1 : (colimit.ι F U₁).app T (g₁ ≫ h₁) =
        e.nbhd.copresheaf.map h₁ (φ.hom.unop.app T' a₁) :=
      (NatTrans.naturality_apply (colimit.ι F U₁) h₁ g₁).trans (by rw [← hc1]; rfl)
    have e2 : e.nbhd.copresheaf.map h₁ (φ.hom.unop.app T' a₁) =
        φ.hom.unop.app T (e'.nbhd.copresheaf.map h₁ a₁) :=
      (NatTrans.naturality_apply φ.hom.unop h₁ a₁).symm
    have e3 : e'.nbhd.copresheaf.map h₁ a₁ = ψ.hom.unop.app T a₀ :=
      (NatTrans.naturality_apply (colimit.ι F' V) h₁ (𝟙 T')).symm.trans
        ((congrArg (fun k => (colimit.ι F' V).app T k) (Category.id_comp h₁)).trans hb)
    have e4 : φ.hom.unop.app T (ψ.hom.unop.app T a₀) = a₀ :=
      congrArg (fun m : e.nbhd ⟶ e.nbhd => m.hom.unop.app T a₀) hφψ
    rw [e1, e2, e3, e4]
  obtain ⟨W, f, g, hW⟩ := (Types.FilteredColimit.isColimit_eq_iff _ (hc T)).1 key
  have hW' : e.nbhd.diagram.map f.unop ≫ (g₁ ≫ h₁) = e.nbhd.diagram.map g.unop ≫ 𝟙 T := hW
  let p : (W.unop.1 : Opens Y.M) := ⟨e.toFun x, W.unop.2.1 ⟨x, rfl⟩⟩
  let G : e.nbhd.diagram.obj W.unop ⟶ T' := e.nbhd.diagram.map f.unop ≫ g₁
  let Gf : (W.unop.1 : Opens Y.M) → (V.unop.1 : Opens Y'.M) := fun q => G.1 q
  let Hf : (V.unop.1 : Opens Y'.M) → Y.M := fun v => ((h₁.1 v : (U₀.1 : Opens Y.M)) : Y.M)
  have hcomp : Hf ∘ Gf = (Subtype.val : (W.unop.1 : Opens Y.M) → Y.M) := by
    funext q
    exact congrArg
      (fun m : e.nbhd.diagram.obj W.unop ⟶ T => ((m.1 q : (U₀.1 : Opens Y.M)) : Y.M)) hW'
  have hG : MDifferentiableAt Y.I Y'.I Gf p :=
    ContMDiffAt.mdifferentiableAt (show ContMDiffAt Y.I Y'.I ∞ Gf p from G.2 p) (by simp)
  have hH : MDifferentiableAt Y'.I Y.I Hf (Gf p) :=
    ContMDiffAt.mdifferentiableAt (show ContMDiffAt Y'.I Y.I ∞ Hf (Gf p) from
      (contMDiff_subtype_val (I := Y.I) (U := U₀.1)).contMDiffAt.comp (Gf p) (h₁.2 (Gf p)))
      (by simp)
  have hd := mfderiv_comp p hH hG
  rw [hcomp, Manifold.mfderiv_opens_subtype_val] at hd
  have hinj : Function.Injective (mfderiv Y.I Y'.I Gf p) := fun v w hvw => by
    have h1 : v = mfderiv Y'.I Y.I Hf (Gf p) (mfderiv Y.I Y'.I Gf p v) :=
      congrArg (fun L : Y.E →L[ℝ] Y.E => L v) hd
    have h2 : w = mfderiv Y'.I Y.I Hf (Gf p) (mfderiv Y.I Y'.I Gf p w) :=
      congrArg (fun L : Y.E →L[ℝ] Y.E => L w) hd
    rw [h1, h2, hvw]
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (mfderiv Y.I Y'.I Gf p).toLinearMap) hinj

/-- For nonempty `X`, the dimension of a halation does not depend on the embedding presenting
it: isomorphic halations over `X` come from embeddings into manifolds of the same dimension. -/
theorem dim_eq_of_iso [Nonempty X.M] {Y Y' : SmoothManifoldCat} (e : X.InteriorEmbedding Y)
    (e' : X.InteriorEmbedding Y')
    (i : Under.mk e.toNbhd ≅ Under.mk e'.toNbhd) : e.dim = e'.dim := by
  obtain ⟨x⟩ := ‹Nonempty X.M›
  have h₁ : i.hom.right ≫ i.inv.right = 𝟙 e.nbhd := congrArg CommaMorphism.right i.hom_inv_id
  have h₂ : i.inv.right ≫ i.hom.right = 𝟙 e'.nbhd := congrArg CommaMorphism.right i.inv_hom_id
  exact le_antisymm (finrank_le_of_comp_eq_id e e' x _ _ h₁)
    (finrank_le_of_comp_eq_id e' e x _ _ h₂)

/-- For nonempty `X`, a halation over `X` has exactly one dimension. -/
theorem isHalationOfDim_unique [Nonempty X.M] {P : ProManifold} (f : ProManifold.of X ⟶ P)
    {n m : ℕ} (hn : ProManifold.IsHalationOfDim f n) (hm : ProManifold.IsHalationOfDim f m) :
    n = m := by
  obtain ⟨Y₁, e₁, rfl, ⟨i₁⟩⟩ := hn
  obtain ⟨Y₂, e₂, rfl, ⟨i₂⟩⟩ := hm
  exact dim_eq_of_iso e₁ e₂ (i₁.symm ≪≫ i₂)

/-- The point has a halation: its neighbourhoods in the line. -/
theorem nonempty_halation_point : Nonempty (ProManifold.Halation point) :=
  ⟨⟨Under.mk origin.toNbhd, origin.dim, isHalationOfDim_toNbhd origin⟩⟩

end Halation

/-! ### Dimension, codimension and normal spaces -/

section Normal

theorem dim_origin : origin.dim = 1 := by
  simp [InteriorEmbedding.dim]

theorem dim_xAxis : xAxis.dim = 2 := by
  simp [InteriorEmbedding.dim]

theorem not_isHalationOfDim_origin_zero : ¬ ProManifold.IsHalationOfDim origin.toNbhd 0 := by
  intro h
  have h1 := isHalationOfDim_unique origin.toNbhd h (isHalationOfDim_toNbhd origin)
  rw [dim_origin] at h1
  exact zero_ne_one h1

theorem not_isHalationOfDim_xAxis_one : ¬ ProManifold.IsHalationOfDim xAxis.toNbhd 1 := by
  intro h
  have h1 := isHalationOfDim_unique xAxis.toNbhd h (isHalationOfDim_toNbhd xAxis)
  rw [dim_xAxis] at h1
  norm_num at h1

theorem codim_origin : origin.codim = 1 := by
  simp [InteriorEmbedding.codim, InteriorEmbedding.dim]

theorem codim_xAxis : xAxis.codim = 1 := by
  simp [InteriorEmbedding.codim, InteriorEmbedding.dim]

theorem codim_lineSelf : lineSelf.codim = 0 := by
  simp [InteriorEmbedding.codim, InteriorEmbedding.dim]

section Immersion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace G N]

theorem mfderivWithin_extend_symm_comp_mfderiv_extend [IsManifold I ∞ M]
    {φ : OpenPartialHomeomorph M H} (hφ : φ ∈ IsManifold.maximalAtlas I ∞ M) {x : M}
    (hx : x ∈ φ.source) :
    (mfderivWithin 𝓘(ℝ, E) I (φ.extend I).symm (Set.range I) (φ.extend I x)).comp
      (mfderiv I 𝓘(ℝ, E) (φ.extend I) x) = ContinuousLinearMap.id ℝ _ := by
  have hd : MDifferentiableAt I 𝓘(ℝ, E) (φ.extend I) x :=
    (φ.contMDiffAt_extend hφ hx).mdifferentiableAt (by simp)
  have hs : MDifferentiableWithinAt 𝓘(ℝ, E) I (φ.extend I).symm (Set.range I) (φ.extend I x) := by
    have h₁ : φ.extend I x ∈ I '' φ.target := by
      rw [← φ.extend_target']; exact (φ.extend I).map_source (by rwa [φ.extend_source])
    have h₂ := (contMDiffOn_extend_symm hφ _ h₁).mono_of_mem_nhdsWithin
      (t := Set.range I) (by rw [← φ.extend_target']; exact φ.extend_target_mem_nhdsWithin hx)
    exact h₂.mdifferentiableWithinAt (by simp)
  have U : UniqueMDiffWithinAt I φ.source x := φ.open_source.uniqueMDiffWithinAt hx
  rw [← mfderivWithin_eq_mfderiv U hd, ← mfderivWithin_comp_of_eq hs hd.mdifferentiableWithinAt
    (fun z hz => Set.mem_range_self _) U rfl, ← mfderivWithin_id U]
  apply Filter.EventuallyEq.mfderivWithin_eq
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact φ.extend_left_inv hz
  · exact φ.extend_left_inv hx

theorem injective_mfderiv_of_isImmersionAt [IsManifold I ∞ M] [IsManifold J ∞ N] {f : M → N}
    {x : M} (h : IsImmersionAt I J ∞ f x) : Function.Injective (mfderiv I J f x) := by
  obtain ⟨F, _, _, h⟩ := h
  let k : N → E := fun y => (h.equiv.symm (h.codChart.extend J y)).1
  have hk : ∀ y ∈ h.domChart.source, k (f y) = h.domChart.extend I y := fun y hy => by
    have hy' : h.domChart.extend I y ∈ (h.domChart.extend I).target :=
      (h.domChart.extend I).map_source (by rwa [h.domChart.extend_source])
    have := h.writtenInCharts hy'
    rw [Function.comp_apply, Function.comp_apply, h.domChart.extend_left_inv hy] at this
    change (h.equiv.symm (h.codChart.extend J (f y))).1 = _
    rw [this]
    simp
  have heq : k ∘ f =ᶠ[𝓝 x] h.domChart.extend I :=
    Filter.eventually_of_mem (h.domChart.open_source.mem_nhds h.mem_domChart_source) hk
  have hf : MDifferentiableAt I J f x := h.contMDiffAt.mdifferentiableAt (by simp)
  have hψ : MDifferentiableAt J 𝓘(ℝ, E') (h.codChart.extend J) (f x) :=
    (h.codChart.contMDiffAt_extend h.codChart_mem_maximalAtlas
      h.mem_codChart_source).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E)
      ((ContinuousLinearMap.fst ℝ E F).comp (h.equiv.symm : E' →L[ℝ] E × F))
      (h.codChart.extend J (f x)) :=
    ((ContinuousLinearMap.fst ℝ E F).comp (h.equiv.symm : E' →L[ℝ] E × F)).mdifferentiableAt
  have hk' : MDifferentiableAt J 𝓘(ℝ, E) k (f x) := hL.comp (f x) hψ
  have hc := mfderiv_comp x hk' hf
  rw [heq.mfderiv_eq] at hc
  have hinv := mfderivWithin_extend_symm_comp_mfderiv_extend h.domChart_mem_maximalAtlas
    h.mem_domChart_source (I := I)
  intro v w hvw
  have := congrArg (fun u => (mfderivWithin 𝓘(ℝ, E) I (h.domChart.extend I).symm (Set.range I)
    (h.domChart.extend I x)) (mfderiv J 𝓘(ℝ, E) k (f x) u)) hvw
  have e1 := congrArg (fun T => T v) hinv
  have e2 := congrArg (fun T => T w) hinv
  rw [hc] at e1 e2
  exact (e1.symm.trans this).trans e2

end Immersion

variable {X Y : SmoothManifoldCat} (e : X.InteriorEmbedding Y)

theorem finrank_tangentSpace_eq_dim (y : Y.M) : finrank ℝ (TangentSpace Y.I y) = e.dim :=
  rfl

theorem injective_mfderiv (x : X.M) : Function.Injective (mfderiv X.I Y.I e.toFun x) :=
  injective_mfderiv_of_isImmersionAt (e.isSmoothEmbedding.isImmersion.isImmersionAt x)

theorem finrank_normalSpace (x : X.M) : finrank ℝ (e.normalSpace x) = e.codim := by
  have : FiniteDimensional ℝ (TangentSpace Y.I (e.toFun x)) :=
    inferInstanceAs (FiniteDimensional ℝ Y.E)
  have : FiniteDimensional ℝ (TangentSpace X.I x) := inferInstanceAs (FiniteDimensional ℝ X.E)
  let f : TangentSpace X.I x →ₗ[ℝ] TangentSpace Y.I (e.toFun x) := mfderiv X.I Y.I e.toFun x
  have h₁ : finrank ℝ (e.normalSpace x) + finrank ℝ (LinearMap.range f) =
      finrank ℝ (TangentSpace Y.I (e.toFun x)) :=
    Submodule.finrank_quotient_add_finrank _
  have h₂ : finrank ℝ (LinearMap.range f) = finrank ℝ X.E :=
    LinearMap.finrank_range_of_inj (injective_mfderiv e x)
  have h₃ : finrank ℝ (TangentSpace Y.I (e.toFun x)) = finrank ℝ Y.E := rfl
  simp only [InteriorEmbedding.codim, InteriorEmbedding.dim]
  omega

theorem codim_add_finrank_eq_dim (x : X.M) : e.codim + finrank ℝ X.E = e.dim := by
  have : FiniteDimensional ℝ (TangentSpace Y.I (e.toFun x)) :=
    inferInstanceAs (FiniteDimensional ℝ Y.E)
  have h := LinearMap.finrank_le_finrank_of_injective (f := (mfderiv X.I Y.I e.toFun x :
    TangentSpace X.I x →ₗ[ℝ] TangentSpace Y.I (e.toFun x))) (injective_mfderiv e x)
  have h₁ : finrank ℝ (TangentSpace X.I x) = finrank ℝ X.E := rfl
  have h₂ : finrank ℝ (TangentSpace Y.I (e.toFun x)) = finrank ℝ Y.E := rfl
  simp only [InteriorEmbedding.codim, InteriorEmbedding.dim]
  omega

end Normal

/-! ### Coorientations -/

section Coorientation

variable {X Y : SmoothManifoldCat} (e : X.InteriorEmbedding Y)

/-- The coorientation given by a global continuous frame of the normal spaces of `X` in `Y`. -/
def coorientationOfFrame (v : Fin e.codim → X.M → TangentBundle Y.I Y.M)
    (hv : ∀ k, Continuous (v k)) (hproj : ∀ k x, (v k x).proj = e.toFun x)
    (b : ∀ x, Basis (Fin e.codim) ℝ (e.normalSpace x))
    (hb : ∀ x k, b x k = Submodule.Quotient.mk (v k x).2) : e.Coorientation where
  orientation x := (b x).orientation
  exists_frame _ := ⟨Set.univ, Filter.univ_mem, v, hv, hproj, fun x _ => ⟨b x, hb x, rfl⟩⟩

theorem subsingleton_normalSpace_of_codim_eq_zero (h : e.codim = 0) (x : X.M) :
    Subsingleton (e.normalSpace x) := by
  have : FiniteDimensional ℝ (TangentSpace Y.I (e.toFun x)) :=
    inferInstanceAs (FiniteDimensional ℝ Y.E)
  exact Module.finrank_zero_iff.1 ((finrank_normalSpace e x).trans h)

/-- In codimension `0` the empty frame coorients the embedding. -/
def coorientationOfCodimZero (h : e.codim = 0) : e.Coorientation :=
  haveI : IsEmpty (Fin e.codim) := by rw [h]; infer_instance
  haveI := subsingleton_normalSpace_of_codim_eq_zero e h
  coorientationOfFrame e (fun k => isEmptyElim k) (fun k => isEmptyElim k)
    (fun k => isEmptyElim k) (fun x => Basis.empty (e.normalSpace x)) (fun _ k => isEmptyElim k)

theorem subsingleton_coorientation_of_codim_eq_zero (h : e.codim = 0) :
    Subsingleton e.Coorientation := by
  have : IsEmpty (Fin e.codim) := by rw [h]; infer_instance
  have := subsingleton_normalSpace_of_codim_eq_zero e h
  refine ⟨fun c c' => InteriorEmbedding.Coorientation.ext (funext fun x => ?_)⟩
  obtain ⟨U, hU, v, -, -, hb⟩ := c.exists_frame x
  obtain ⟨U', hU', v', -, -, hb'⟩ := c'.exists_frame x
  obtain ⟨b, -, hbo⟩ := hb x (mem_of_mem_nhds hU)
  obtain ⟨b', -, hbo'⟩ := hb' x (mem_of_mem_nhds hU')
  rw [← hbo, ← hbo', Subsingleton.elim b b']

/-- An embedding of codimension `0` carries exactly one coorientation. -/
theorem nonempty_unique_coorientation_of_codim_eq_zero (h : e.codim = 0) :
    Nonempty (Unique e.Coorientation) :=
  ⟨@Unique.mk' _ ⟨coorientationOfCodimZero e h⟩ (subsingleton_coorientation_of_codim_eq_zero e h)⟩

/-- In codimension `0` a coorientation is the positive orientation of the zero normal space at
every point: the orientation of the empty frame. -/
theorem orientation_eq_positiveOrientation_of_codim_eq_zero (h : e.codim = 0)
    (c : e.Coorientation) (x : X.M) :
    haveI : IsEmpty (Fin e.codim) := by rw [h]; infer_instance
    c.orientation x = positiveOrientation := by
  obtain ⟨U, hU, v, -, -, hb⟩ := c.exists_frame x
  obtain ⟨b, -, hbo⟩ := hb x (mem_of_mem_nhds hU)
  have : IsEmpty (Fin e.codim) := by rw [h]; infer_instance
  rw [← hbo]
  exact b.orientation_isEmpty

end Coorientation

section XAxis

/-- The constant field `(0, s)` of vectors of the plane along the `x`-axis. -/
def normalField (s : ℝ) (x : ℝ) : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  ⟨(x, 0), (0, s)⟩

theorem continuous_normalField (s : ℝ) : Continuous (normalField s) := by
  have h : normalField s = (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm ∘
      fun x : ℝ => (((x, 0) : ℝ × ℝ), ((0, s) : ℝ × ℝ)) := rfl
  rw [h]
  exact (Homeomorph.continuous _).comp
    ((continuous_id.prodMk continuous_const).prodMk continuous_const)

/-- The vector `(0, s)`, as a tangent vector of the plane at the point `(x, 0)`. -/
def normalVec (s : ℝ) (x : ℝ) : TangentSpace plane.I (xAxis.toFun x) :=
  ((0, s) : ℝ × ℝ)

theorem mk_normalVec_ne_zero {s : ℝ} (hs : s ≠ 0) (x : ℝ) :
    (Submodule.Quotient.mk (normalVec s x) : xAxis.normalSpace x) ≠ 0 := by
  intro h
  obtain ⟨t, ht⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) xAxis.toFun x = ContinuousLinearMap.inl ℝ ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    exact (ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt.fderiv
  have h2 : ((ContinuousLinearMap.inl ℝ ℝ ℝ) t : ℝ × ℝ) = (0, s) := by
    rw [← h1]; exact ht
  exact hs (congrArg Prod.snd h2).symm

/-- The basis of the normal space of the `x`-axis at `x` given by the class of `(0, s)`. -/
def normalBasis (s : ℝ) (hs : s ≠ 0) (x : ℝ) : Basis (Fin xAxis.codim) ℝ (xAxis.normalSpace x) :=
  haveI : Unique (Fin xAxis.codim) := by rw [codim_xAxis]; infer_instance
  haveI : FiniteDimensional ℝ (TangentSpace plane.I (xAxis.toFun x)) :=
    inferInstanceAs (FiniteDimensional ℝ (ℝ × ℝ))
  basisOfLinearIndependentOfCardEqFinrank
    (b := fun _ => (Submodule.Quotient.mk (normalVec s x) : xAxis.normalSpace x))
    (linearIndependent_unique_iff.2 (mk_normalVec_ne_zero hs x))
    (by rw [Fintype.card_fin, finrank_normalSpace])

theorem normalBasis_apply (s : ℝ) (hs : s ≠ 0) (x : ℝ) (k : Fin xAxis.codim) :
    normalBasis s hs x k = Submodule.Quotient.mk (normalVec s x) := by
  simp [normalBasis]

/-- The coorientation of the `x`-axis in the plane by the normal `(0, s)`. -/
def xAxisCoorientation (s : ℝ) (hs : s ≠ 0) : xAxis.Coorientation :=
  coorientationOfFrame xAxis (fun _ => normalField s) (fun _ => continuous_normalField s)
    (fun _ _ => rfl) (normalBasis s hs) (normalBasis_apply s hs)

theorem xAxisCoorientation_one_ne_neg_one :
    xAxisCoorientation 1 one_ne_zero ≠ xAxisCoorientation (-1) (by norm_num) := by
  intro h
  have h0 : (normalBasis 1 one_ne_zero 0).orientation =
      (normalBasis (-1) (by norm_num) 0).orientation :=
    congrFun (congrArg InteriorEmbedding.Coorientation.orientation h) (0 : ℝ)
  rw [Basis.orientation_eq_iff_det_pos] at h0
  have hneg : (normalBasis (-1) (by norm_num) 0 : Fin xAxis.codim → xAxis.normalSpace 0) =
      fun k => (-1 : ℝ) • normalBasis 1 one_ne_zero 0 k := by
    funext k
    rw [normalBasis_apply, normalBasis_apply, ← Submodule.Quotient.mk_smul]
    congr 1
    change ((0, -1) : ℝ × ℝ) = (-1 : ℝ) • ((0, 1) : ℝ × ℝ)
    simp
  rw [hneg, AlternatingMap.map_smul_univ, Basis.det_self, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, codim_xAxis] at h0
  norm_num at h0

theorem mfderiv_xAxis (x : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) xAxis.toFun x = ContinuousLinearMap.inl ℝ ℝ ℝ := by
  rw [mfderiv_eq_fderiv]
  exact (ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt.fderiv

/-- The second coordinate of a tangent vector of the plane. -/
def height (p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) : ℝ :=
  Prod.snd (α := ℝ) (β := ℝ) p.2

theorem continuous_height : Continuous height :=
  continuous_snd.comp
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).continuous)

theorem mk_eq_smul_normalBasis (x : ℝ) (w : TangentSpace plane.I (xAxis.toFun x))
    (k : Fin xAxis.codim) :
    (Submodule.Quotient.mk w : xAxis.normalSpace x) =
      height ⟨xAxis.toFun x, w⟩ • normalBasis 1 one_ne_zero x k := by
  rw [normalBasis_apply, ← Submodule.Quotient.mk_smul]
  refine (Submodule.Quotient.eq _).2 ⟨Prod.fst (α := ℝ) (β := ℝ) w, ?_⟩
  have h1 := mfderiv_xAxis x
  have h2 : ∀ u : ℝ × ℝ, ((ContinuousLinearMap.inl ℝ ℝ ℝ) u.1 : ℝ × ℝ) =
      u - u.2 • ((0, 1) : ℝ × ℝ) := fun u => by
    ext <;> simp
  rw [← h1] at h2
  exact h2 w

/-- A basis of the normal line of the `x`-axis whose vector is the class of `w` has the
orientation of the normal `(0, 1)` exactly when `w` points upwards. -/
theorem orientation_eq_normalBasis_iff_pos (x : ℝ)
    (b : Basis (Fin xAxis.codim) ℝ (xAxis.normalSpace x)) (k : Fin xAxis.codim)
    (w : TangentSpace plane.I (xAxis.toFun x)) (hb : b k = Submodule.Quotient.mk w) :
    b.orientation = (normalBasis 1 one_ne_zero x).orientation ↔
      0 < height ⟨xAxis.toFun x, w⟩ := by
  have : Subsingleton (Fin xAxis.codim) := by rw [codim_xAxis]; infer_instance
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_apply,
    Matrix.det_eq_elem_of_subsingleton _ k, Basis.toMatrix_apply, hb,
    mk_eq_smul_normalBasis x w k, map_smul, Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- Along the `x`-axis a coorientation does not change side: it is the side of the normal
`(0, 1)` at one point exactly when it is so at another. -/
theorem orientation_eq_normalBasis_iff (c : xAxis.Coorientation) (x y : ℝ) :
    c.orientation x = (normalBasis 1 one_ne_zero x).orientation ↔
      c.orientation y = (normalBasis 1 one_ne_zero y).orientation := by
  have key : IsLocallyConstant fun x : ℝ =>
      c.orientation x = (normalBasis 1 one_ne_zero x).orientation := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x₀
    obtain ⟨U, hU, v, hv, -, hb⟩ := c.exists_frame x₀
    have k : Fin xAxis.codim := Fin.cast codim_xAxis.symm 0
    have hg : Continuous fun x => height (v k x) := continuous_height.comp (hv k)
    have hiff : ∀ x ∈ U, (c.orientation x = (normalBasis 1 one_ne_zero x).orientation ↔
        0 < height (v k x)) ∧ height (v k x) ≠ 0 := by
      intro x hx
      obtain ⟨b, hbk, hbo⟩ := hb x hx
      refine ⟨by rw [← hbo]; exact orientation_eq_normalBasis_iff_pos x b k _ (hbk k), ?_⟩
      intro h0
      refine b.ne_zero k ?_
      rw [hbk k]
      refine (mk_eq_smul_normalBasis x _ k).trans ?_
      rw [show height ⟨xAxis.toFun x, (v k x).2⟩ = height (v k x) from rfl, h0, zero_smul]
    have h₀ := hiff x₀ (mem_of_mem_nhds hU)
    rcases lt_or_gt_of_ne h₀.2 with h | h
    · filter_upwards [hU, hg.continuousAt.eventually (gt_mem_nhds h)] with x hx hlt
      exact propext ⟨fun hP => absurd ((hiff x hx).1.1 hP) (not_lt.2 hlt.le),
        fun hP => absurd (h₀.1.1 hP) (not_lt.2 h.le)⟩
    · filter_upwards [hU, hg.continuousAt.eventually (lt_mem_nhds h)] with x hx hlt
      exact propext ⟨fun _ => h₀.1.2 h, fun _ => (hiff x hx).1.2 hlt⟩
  exact (key.apply_eq_of_preconnectedSpace x y).to_iff

/-- Two coorientations of the `x`-axis that agree at one point agree at every point: the axis is
connected and the frames are continuous. -/
theorem orientation_eq_iff_of_xAxis (c c' : xAxis.Coorientation) (x y : ℝ) :
    c.orientation x = c'.orientation x ↔ c.orientation y = c'.orientation y := by
  have h : ∀ (z : ℝ) (o₁ o₂ : Orientation ℝ (xAxis.normalSpace z) (Fin xAxis.codim)),
      o₁ = o₂ ↔ (o₁ = (normalBasis 1 one_ne_zero z).orientation ↔
        o₂ = (normalBasis 1 one_ne_zero z).orientation) := by
    intro z o₁ o₂
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    rcases (normalBasis 1 one_ne_zero z).orientation_eq_or_eq_neg o₁ with h₁ | h₁ <;>
      rcases (normalBasis 1 one_ne_zero z).orientation_eq_or_eq_neg o₂ with h₂ | h₂
    · rw [h₁, h₂]
    · exact absurd ((h.1 h₁).symm.trans h₂) (Module.Ray.ne_neg_self _)
    · exact absurd ((h.2 h₂).symm.trans h₁) (Module.Ray.ne_neg_self _)
    · rw [h₁, h₂]
  rw [h x, h y, orientation_eq_normalBasis_iff c x y, orientation_eq_normalBasis_iff c' x y]

/-- The downward normal gives the opposite orientation of each normal line. -/
theorem orientation_normalBasis_neg_one (x : ℝ) :
    (normalBasis (-1) (by norm_num) x).orientation = -(normalBasis 1 one_ne_zero x).orientation := by
  have hk : Fin xAxis.codim := Fin.cast codim_xAxis.symm 0
  rcases (normalBasis 1 one_ne_zero x).orientation_eq_or_eq_neg
    (normalBasis (-1) (by norm_num) x).orientation with h | h
  · exfalso
    have h' := (orientation_eq_normalBasis_iff_pos x (normalBasis (-1) (by norm_num) x) hk
      (normalVec (-1) x) (normalBasis_apply _ _ x hk)).1 h
    have : height ⟨xAxis.toFun x, normalVec (-1) x⟩ = -1 := rfl
    rw [this] at h'
    norm_num at h'
  · exact h

/-- The `x`-axis of the plane has exactly two coorientations, by the upward and by the downward
normal. -/
theorem eq_xAxisCoorientation_or (c : xAxis.Coorientation) :
    c = xAxisCoorientation 1 one_ne_zero ∨ c = xAxisCoorientation (-1) (by norm_num) := by
  by_cases h0 : c.orientation 0 = (normalBasis 1 one_ne_zero 0).orientation
  · left
    exact InteriorEmbedding.Coorientation.ext
      (funext fun x => (orientation_eq_normalBasis_iff c 0 x).1 h0)
  · right
    refine InteriorEmbedding.Coorientation.ext (funext fun x => ?_)
    have hx : c.orientation x ≠ (normalBasis 1 one_ne_zero x).orientation := fun h =>
      h0 ((orientation_eq_normalBasis_iff c 0 x).2 h)
    rcases (normalBasis 1 one_ne_zero x).orientation_eq_or_eq_neg (c.orientation x) with h | h
    · exact absurd h hx
    · exact h.trans (orientation_normalBasis_neg_one x).symm

end XAxis

/-! ### Maps of neighbourhoods are germs of smooth maps -/

section NbhdMap

variable {X Y Y' : SmoothManifoldCat}

/-- Two maps of pro-manifolds into the neighbourhoods of an embedding are equal when they agree
on the class of every smooth map defined on a neighbourhood. -/
theorem nbhd_hom_ext (e : X.InteriorEmbedding Y) {P : ProManifold} (φ ψ : P ⟶ e.nbhd)
    (h : ∀ (U : e.NbhdIndex) (Z : SmoothManifoldCat) (f : e.nbhdDiagram.obj U ⟶ Z),
      φ.hom.unop.app Z (germ e U f) = ψ.hom.unop.app Z (germ e U f)) : φ = ψ := by
  apply InducedCategory.hom_ext
  apply Quiver.Hom.unop_inj
  ext Z s
  obtain ⟨U, f, rfl⟩ := exists_germ_eq e s
  exact h U Z f

/-- The copresheaf of the neighbourhoods acts on classes by composition. -/
theorem copresheaf_map_germ (e : X.InteriorEmbedding Y) (U : e.NbhdIndex) {Z Z' : SmoothManifoldCat}
    (f : e.nbhdDiagram.obj U ⟶ Z) (k : Z ⟶ Z') :
    e.nbhd.copresheaf.map k (germ e U f) = germ e U (f ≫ k) :=
  (NatTrans.naturality_apply (colimit.ι (e.nbhd.diagram.op ⋙ coyoneda) (op U)) k f).symm

variable (e : X.InteriorEmbedding Y) (e' : X.InteriorEmbedding Y') (U : e.NbhdIndex)
  (g : (U.1 : Opens Y.M) → Y'.M) (hgs : ContMDiff Y.I Y'.I ∞ g)
  (hg : ∀ x, g ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ = e'.toFun x)

/-- The points of the neighbourhood `U` of `X` in `Y` that the smooth map `g : U → Y'` carries
into the neighbourhood `V` of `X` in `Y'`, for `g` with `g ∘ e = e'`: a neighbourhood of `X`
in `Y`. -/
def pullIndex (V : e'.NbhdIndex) : e.NbhdIndex :=
  ⟨⟨{y | ∃ hy : y ∈ U.1, g ⟨y, hy⟩ ∈ V.1}, by
      have h : {y : Y.M | ∃ hy : y ∈ U.1, g ⟨y, hy⟩ ∈ V.1} =
          Subtype.val '' (g ⁻¹' (V.1 : Set Y'.M)) := by
        ext y
        constructor
        · rintro ⟨hy, h⟩
          exact ⟨⟨y, hy⟩, h, rfl⟩
        · rintro ⟨⟨y, hy⟩, h, rfl⟩
          exact ⟨hy, h⟩
      rw [h]
      exact U.1.isOpen.isOpenMap_subtype_val _ (V.1.isOpen.preimage hgs.continuous)⟩,
    by
      rintro _ ⟨x, rfl⟩
      exact ⟨U.2.1 ⟨x, rfl⟩, by rw [hg]; exact V.2.1 ⟨x, rfl⟩⟩,
    fun _ ⟨hy, _⟩ => U.2.2 hy⟩

/-- The map `g` from the points of `U` that it carries into `V`, to `V`. -/
def pullMap (V : e'.NbhdIndex) :
    Y.ofOpens (pullIndex e e' U g hgs hg V).1 ⟶ Y'.ofOpens V.1 :=
  ⟨fun y => ⟨g ⟨y.1, y.2.choose⟩, y.2.choose_spec⟩,
    (ContMDiff.subtypeVal_comp_iff (I := Y.I) (I' := Y'.I) V.1 _).mp
      (hgs.comp (contMDiff_inclusion (I := Y.I)
        (show (pullIndex e e' U g hgs hg V).1 ≤ U.1 from fun _ ⟨hy, _⟩ => hy)))⟩

/-- The map of pro-manifolds from the neighbourhoods of `X` in `Y` to those of `X` in `Y'`
given by a smooth map `g : U → Y'` with `g ∘ e = e'`: the class of `f : V → Z` goes to the class
of `f ∘ g` on the points of `U` that `g` carries into `V`. -/
def germMap : e.nbhd ⟶ e'.nbhd :=
  ⟨(colimit.desc (e'.nbhd.diagram.op ⋙ coyoneda)
    { pt := e.nbhd.copresheaf
      ι := { app := fun V => coyoneda.map (pullMap e e' U g hgs hg V.unop).op ≫
                colimit.ι (e.nbhd.diagram.op ⋙ coyoneda) (op (pullIndex e e' U g hgs hg V.unop))
             naturality := fun V V₂ k => by
               have hVU : @LE.le e'.NbhdIndex _ V₂.unop V.unop :=
                 @leOfHom e'.NbhdIndex _ V₂.unop V.unop k.unop
               have hle : pullIndex e e' U g hgs hg V₂.unop ≤ pullIndex e e' U g hgs hg V.unop :=
                 fun _ ⟨hy, h⟩ => ⟨hy, hVU h⟩
               have hc : (e'.nbhd.diagram.op ⋙ coyoneda).map k ≫
                   coyoneda.map (pullMap e e' U g hgs hg V₂.unop).op =
                   coyoneda.map (pullMap e e' U g hgs hg V.unop).op ≫
                     (e.nbhd.diagram.op ⋙ coyoneda).map (homOfLE hle).op := by
                 ext Z f
                 rfl
               exact ((Category.assoc _ _ _).symm.trans
                 ((congrArg (· ≫ colimit.ι (e.nbhd.diagram.op ⋙ coyoneda)
                     (op (pullIndex e e' U g hgs hg V₂.unop))) hc).trans
                   ((Category.assoc _ _ _).trans
                     (congrArg (coyoneda.map (pullMap e e' U g hgs hg V.unop).op ≫ ·)
                       (colimit.w (e.nbhd.diagram.op ⋙ coyoneda) (homOfLE hle).op))))).trans
                 (Category.comp_id _).symm } }).op⟩

theorem germMap_germ (V : e'.NbhdIndex) {Z : SmoothManifoldCat} (f : e'.nbhdDiagram.obj V ⟶ Z) :
    (germMap e e' U g hgs hg).hom.unop.app Z (germ e' V f) =
      germ e (pullIndex e e' U g hgs hg V) (pullMap e e' U g hgs hg V ≫ f) := by
  have h : colimit.ι (e'.nbhd.diagram.op ⋙ coyoneda) (op V) ≫
      (germMap e e' U g hgs hg).hom.unop =
      coyoneda.map (pullMap e e' U g hgs hg V).op ≫
        colimit.ι (e.nbhd.diagram.op ⋙ coyoneda) (op (pullIndex e e' U g hgs hg V)) :=
    colimit.ι_desc _ _
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h Z) f

/-- The map of neighbourhoods given by `g` is a map under `X`. -/
theorem toNbhd_germMap : e.toNbhd ≫ germMap e e' U g hgs hg = e'.toNbhd := by
  refine nbhd_hom_ext e' _ _ fun V Z f => ?_
  have h1 : (e.toNbhd ≫ germMap e e' U g hgs hg).hom.unop.app Z (germ e' V f) =
      e.toNbhd.hom.unop.app Z ((germMap e e' U g hgs hg).hom.unop.app Z (germ e' V f)) := rfl
  rw [h1, germMap_germ, toNbhd_germ, toNbhd_germ]
  refine congrArg (constGerm X) ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) ?_)
  exact Subtype.ext (funext fun x => Subtype.ext (hg x))

variable (V : e'.NbhdIndex) (h : (V.1 : Opens Y'.M) → Y.M) (hhs : ContMDiff Y'.I Y.I ∞ h)
  (hh : ∀ x, h ⟨e'.toFun x, V.2.1 ⟨x, rfl⟩⟩ = e.toFun x)

/-- The maps of neighbourhoods given by `g : U → Y'` and `h : V → Y` compose to the identity of
the neighbourhoods of `X` in `Y` exactly when `h (g y) = y` for the points `y` of a neighbourhood
of `X` in `Y`. -/
theorem germMap_comp_germMap_eq_id_iff :
    germMap e e' U g hgs hg ≫ germMap e' e V h hhs hh = 𝟙 e.nbhd ↔
      ∃ W : e.NbhdIndex, ∀ y ∈ W.1, ∃ (hy : y ∈ U.1) (hz : g ⟨y, hy⟩ ∈ V.1),
        h ⟨g ⟨y, hy⟩, hz⟩ = y := by
  have h2 : ∀ (U₂ : e.NbhdIndex) (Z : SmoothManifoldCat) (f : e.nbhdDiagram.obj U₂ ⟶ Z),
      (germMap e e' U g hgs hg ≫ germMap e' e V h hhs hh).hom.unop.app Z (germ e U₂ f) =
        germ e (pullIndex e e' U g hgs hg (pullIndex e' e V h hhs hh U₂))
          (pullMap e e' U g hgs hg (pullIndex e' e V h hhs hh U₂) ≫
            pullMap e' e V h hhs hh U₂ ≫ f) := fun U₂ Z f => by
    have h1 : (germMap e e' U g hgs hg ≫ germMap e' e V h hhs hh).hom.unop.app Z (germ e U₂ f) =
        (germMap e e' U g hgs hg).hom.unop.app Z
          ((germMap e' e V h hhs hh).hom.unop.app Z (germ e U₂ f)) := rfl
    rw [h1, germMap_germ, germMap_germ]
    rfl
  have h3 : ∀ (U₂ : e.NbhdIndex) (Z : SmoothManifoldCat) (f : e.nbhdDiagram.obj U₂ ⟶ Z),
      (𝟙 e.nbhd : e.nbhd ⟶ _).hom.unop.app Z (germ e U₂ f) = germ e U₂ f := fun _ _ _ => rfl
  constructor
  · intro hid
    have h4 := (h2 U Y (ofOpensIncl Y U.1)).symm.trans
      ((congrArg (fun m : e.nbhd ⟶ e.nbhd => m.hom.unop.app Y (germ e U (ofOpensIncl Y U.1)))
        hid).trans (h3 U Y (ofOpensIncl Y U.1)))
    obtain ⟨W, a, b, hW⟩ := (germ_eq_germ_iff e _ _).1 h4
    refine ⟨W, fun y hy => ?_⟩
    obtain ⟨hyU, hz, -⟩ := leOfHom a hy
    exact ⟨hyU, hz, congrArg (fun m : e.nbhdDiagram.obj W ⟶ Y => m.1 ⟨y, hy⟩) hW⟩
  · rintro ⟨W, hW⟩
    refine nbhd_hom_ext e _ _ fun U₂ Z f => ?_
    rw [h2, h3]
    let W₂ : e.NbhdIndex := ⟨W.1 ⊓ (pullIndex e e' U g hgs hg (pullIndex e' e V h hhs hh U₂)).1,
      fun _ hx => ⟨W.2.1 hx, (pullIndex e e' U g hgs hg (pullIndex e' e V h hhs hh U₂)).2.1 hx⟩,
      fun _ hy => W.2.2 hy.1⟩
    have hWP : W₂ ≤ pullIndex e e' U g hgs hg (pullIndex e' e V h hhs hh U₂) := fun _ hy => hy.2
    have hWU : W₂ ≤ U₂ := fun y hy => by
      obtain ⟨hyU, hz, hy'⟩ := hW y hy.1
      obtain ⟨hyU', hz', hzU⟩ := hy.2
      have hzU' : h ⟨g ⟨y, hyU⟩, hz⟩ ∈ U₂.1 := hzU
      rwa [hy'] at hzU'
    refine (germ_eq_germ_iff e _ _).2 ⟨W₂, homOfLE hWP, homOfLE hWU, ?_⟩
    refine Subtype.ext (funext fun y => ?_)
    obtain ⟨hyU, hz, hy'⟩ := hW y.1 y.2.1
    exact congrArg f.1 (Subtype.ext hy')

/-- Every map under `X` from the neighbourhoods of `X` in `Y` to those of `X` in `Y'` is given by
a smooth map `g : U → Y'` on a neighbourhood `U` of `X` in `Y` with `g ∘ e = e'`. -/
theorem exists_eq_germMap (φ : e.nbhd ⟶ e'.nbhd) (hφ : e.toNbhd ≫ φ = e'.toNbhd) :
    ∃ (U : e.NbhdIndex) (g : (U.1 : Opens Y.M) → Y'.M) (hgs : ContMDiff Y.I Y'.I ∞ g)
      (hg : ∀ x, g ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ = e'.toFun x), φ = germMap e e' U g hgs hg := by
  obtain ⟨V₀⟩ : Nonempty e'.NbhdIndex := IsCofiltered.nonempty
  obtain ⟨U, g₀, hU⟩ : ∃ (U : e.NbhdIndex) (g₀ : Y.ofOpens U.1 ⟶ Y'.ofOpens V₀.1),
      germ e U g₀ = φ.hom.unop.app _ (germ e' V₀ (𝟙 _)) := exists_germ_eq e _
  let g : (U.1 : Opens Y.M) → Y'.M := fun y => ((g₀.1 y : (V₀.1 : Opens Y'.M)) : Y'.M)
  have hgs : ContMDiff Y.I Y'.I ∞ g := (contMDiff_subtype_val (I := Y'.I) (U := V₀.1)).comp
    (show ContMDiff Y.I Y'.I ∞ (fun y : (U.1 : Opens Y.M) => (g₀.1 y : (V₀.1 : Opens Y'.M)))
      from g₀.2)
  have hg : ∀ x, g ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ = e'.toFun x := by
    have h1 := congrArg (fun m : ProManifold.of X ⟶ e'.nbhd =>
      m.hom.unop.app _ (germ e' V₀ (𝟙 _))) hφ
    have h2 : (e.toNbhd ≫ φ).hom.unop.app _ (germ e' V₀ (𝟙 _)) =
        e.toNbhd.hom.unop.app _ (φ.hom.unop.app _ (germ e' V₀ (𝟙 _))) := rfl
    have h3 := h2.symm.trans h1
    have h3' : constGerm X (e.corestrict U ≫ g₀) = constGerm X (e'.corestrict V₀ ≫ 𝟙 _) :=
      (toNbhd_germ e U g₀).symm.trans ((congrArg (fun s => e.toNbhd.hom.unop.app _ s) hU).trans
        (h3.trans (toNbhd_germ e' V₀ (𝟙 _))))
    have h4 := (constGerm_bijective X _).1 h3'
    intro x
    exact congrArg (fun m : X ⟶ Y'.ofOpens V₀.1 => (m.1 x).1) h4
  refine ⟨U, g, hgs, hg, nbhd_hom_ext e' _ _ fun V Z f => ?_⟩
  rw [germMap_germ]
  let V₃ : e'.NbhdIndex := ⟨V.1 ⊓ V₀.1, fun _ hx => ⟨V.2.1 hx, V₀.2.1 hx⟩, fun _ hy => V.2.2 hy.1⟩
  have h3V : V₃ ≤ V := fun _ hy => hy.1
  have h30 : V₃ ≤ V₀ := fun _ hy => hy.2
  obtain ⟨U₃, g₃, hU₃⟩ : ∃ (U₃ : e.NbhdIndex) (g₃ : Y.ofOpens U₃.1 ⟶ Y'.ofOpens V₃.1),
      germ e U₃ g₃ = φ.hom.unop.app _ (germ e' V₃ (𝟙 _)) := exists_germ_eq e _
  have key : ∀ {V₁ : e'.NbhdIndex} (hle : V₃ ≤ V₁) {Z : SmoothManifoldCat}
      (f : e'.nbhdDiagram.obj V₁ ⟶ Z), φ.hom.unop.app Z (germ e' V₁ f) =
        germ e U₃ (g₃ ≫ e'.nbhdDiagram.map (homOfLE hle) ≫ f) := by
    intro V₁ hle Z f
    have e1 : germ e' V₁ f = e'.nbhd.copresheaf.map (e'.nbhdDiagram.map (homOfLE hle) ≫ f)
        (germ e' V₃ (𝟙 _)) := by
      rw [copresheaf_map_germ, ← germ_nbhdDiagram_map_comp e' (homOfLE hle) f]
      exact congrArg (germ e' V₃) (Category.id_comp _).symm
    rw [e1, NatTrans.naturality_apply φ.hom.unop, ← hU₃]
    exact copresheaf_map_germ e U₃ g₃ _
  have k0 := key h30 (𝟙 _)
  rw [← hU] at k0
  obtain ⟨W, a, b, hW⟩ := (germ_eq_germ_iff e _ _).1 k0
  have hpt : ∀ (y : Y.M) (hy : y ∈ W.1), g ⟨y, leOfHom a hy⟩ =
      ((g₃.1 ⟨y, leOfHom b hy⟩ : (V₃.1 : Opens Y'.M)) : Y'.M) := fun y hy =>
    congrArg (fun m : Y.ofOpens W.1 ⟶ Y'.ofOpens V₀.1 => (m.1 ⟨y, hy⟩).1) hW
  rw [key h3V f]
  have hWP : W ≤ pullIndex e e' U g hgs hg V := fun y hy =>
    ⟨leOfHom a hy, (hpt y hy) ▸ h3V (g₃.1 ⟨y, leOfHom b hy⟩).2⟩
  refine (germ_eq_germ_iff e _ _).2 ⟨W, b, homOfLE hWP, ?_⟩
  refine Subtype.ext (funext fun y => ?_)
  exact congrArg f.1 (Subtype.ext (hpt y.1 y.2).symm)

end NbhdMap

/-! ### Restriction to a submanifold -/

section Restrict

/-- The point `0` of the line, as a smooth map from the point. -/
def zeroMap : C^∞⟮point.I, point.M; line.I, line.M⟯ :=
  ⟨fun _ => 0, contMDiff_const⟩

/-- The constant map of the line at `0`. -/
def constZero : C^∞⟮line.I, line.M; line.I, line.M⟯ :=
  ⟨fun _ => 0, contMDiff_const⟩

theorem isSmoothEmbedding_lineSelf_comp_zeroMap :
    IsSmoothEmbedding point.I line.I ∞ (lineSelf.toFun ∘ zeroMap) :=
  origin.isSmoothEmbedding

theorem restrict_lineSelf_zeroMap :
    lineSelf.restrict zeroMap isSmoothEmbedding_lineSelf_comp_zeroMap = origin :=
  rfl

theorem codim_restrict_lineSelf_zeroMap :
    (lineSelf.restrict zeroMap isSmoothEmbedding_lineSelf_comp_zeroMap).codim = 1 ∧
      lineSelf.codim = 0 :=
  ⟨codim_origin, codim_lineSelf⟩

theorem not_isSmoothEmbedding_lineSelf_comp_constZero :
    ¬ IsSmoothEmbedding line.I line.I ∞ (lineSelf.toFun ∘ constZero) := by
  intro h
  have h01 : (0 : ℝ) = 1 := h.isEmbedding.injective (a₁ := 0) (a₂ := 1) rfl
  norm_num at h01

variable {X Y X' : SmoothManifoldCat} (e : X.InteriorEmbedding Y)
  (j : C^∞⟮X'.I, X'.M; X.I, X.M⟯) (hj : IsSmoothEmbedding X'.I Y.I ∞ (e.toFun ∘ j))

theorem restrict_toFun_apply (x : X'.M) : (e.restrict j hj).toFun x = e.toFun (j x) :=
  rfl

theorem dim_restrict : (e.restrict j hj).dim = e.dim :=
  rfl

theorem restrict_id : e.restrict ContMDiffMap.id e.isSmoothEmbedding = e :=
  rfl

theorem exists_nbhdIndex_restrict (U : e.NbhdIndex) :
    ∃ V : (e.restrict j hj).NbhdIndex, V.1 = U.1 :=
  ⟨⟨U.1, by rintro _ ⟨x, rfl⟩; exact U.2.1 ⟨j x, rfl⟩, U.2.2⟩, rfl⟩

theorem exists_nbhdIndex_restrict_lineSelf_ne :
    ∃ V : (lineSelf.restrict zeroMap isSmoothEmbedding_lineSelf_comp_zeroMap).NbhdIndex,
      ∀ U : lineSelf.NbhdIndex, U.1 ≠ V.1 := by
  refine ⟨⟨⟨Set.Ioo (-1) 1, isOpen_Ioo⟩, ?_, by simp [ModelWithCorners.interior_eq_univ]⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨by norm_num [lineSelf, zeroMap, InteriorEmbedding.restrict],
      by norm_num [lineSelf, zeroMap, InteriorEmbedding.restrict]⟩
  · intro U hU
    have h2 : (2 : ℝ) ∈ (U.1 : Set ℝ) := U.2.1 ⟨2, rfl⟩
    rw [hU] at h2
    have := h2.2
    norm_num at this

/-- The restriction of a halation to `X'` is a halation over `X'` of the same dimension. -/
theorem isHalationOfDim_restrict : ProManifold.IsHalationOfDim (e.restrict j hj).toNbhd e.dim :=
  ⟨Y, e.restrict j hj, rfl, ⟨Iso.refl _⟩⟩

/-- The restriction of a halation does not depend on the embedding chosen to present it: if the
halations of two embeddings of `X` are isomorphic over `X`, the halations of their restrictions
to `X'` are isomorphic over `X'`. -/
theorem nonempty_iso_restrict_of_iso {Y' : SmoothManifoldCat} (e' : X.InteriorEmbedding Y')
    (χ : Under.mk e.toNbhd ≅ Under.mk e'.toNbhd)
    (hj' : IsSmoothEmbedding X'.I Y'.I ∞ (e'.toFun ∘ j)) :
    Nonempty (Under.mk (e.restrict j hj).toNbhd ≅ Under.mk (e'.restrict j hj').toNbhd) := by
  obtain ⟨U, g, hgs, hg, hφ⟩ := exists_eq_germMap e e' χ.hom.right (Under.w χ.hom)
  obtain ⟨V, h, hhs, hh, hψ⟩ := exists_eq_germMap e' e χ.inv.right (Under.w χ.inv)
  have h₁ : germMap e e' U g hgs hg ≫ germMap e' e V h hhs hh = 𝟙 e.nbhd := by
    rw [← hφ, ← hψ]
    exact congrArg CommaMorphism.right χ.hom_inv_id
  have h₂ : germMap e' e V h hhs hh ≫ germMap e e' U g hgs hg = 𝟙 e'.nbhd := by
    rw [← hφ, ← hψ]
    exact congrArg CommaMorphism.right χ.inv_hom_id
  obtain ⟨W, hW⟩ := (germMap_comp_germMap_eq_id_iff e e' U g hgs hg V h hhs hh).1 h₁
  obtain ⟨W', hW'⟩ := (germMap_comp_germMap_eq_id_iff e' e V h hhs hh U g hgs hg).1 h₂
  have hr : ∀ {Z : SmoothManifoldCat} (a : X.InteriorEmbedding Z)
      (ha : IsSmoothEmbedding X'.I Z.I ∞ (a.toFun ∘ j)) (N : a.NbhdIndex),
      Set.range (a.restrict j ha).toFun ⊆ N.1 := by
    rintro Z a ha N _ ⟨x, rfl⟩
    exact N.2.1 ⟨j x, rfl⟩
  let r := e.restrict j hj
  let r' := e'.restrict j hj'
  let Ur : r.NbhdIndex := ⟨U.1, hr e hj U, U.2.2⟩
  let Vr : r'.NbhdIndex := ⟨V.1, hr e' hj' V, V.2.2⟩
  have hgr : ∀ x, g ⟨r.toFun x, Ur.2.1 ⟨x, rfl⟩⟩ = r'.toFun x := fun x => hg (j x)
  have hhr : ∀ x, h ⟨r'.toFun x, Vr.2.1 ⟨x, rfl⟩⟩ = r.toFun x := fun x => hh (j x)
  have h₁' : germMap r r' Ur g hgs hgr ≫ germMap r' r Vr h hhs hhr = 𝟙 r.nbhd :=
    (germMap_comp_germMap_eq_id_iff r r' Ur g hgs hgr Vr h hhs hhr).2
      ⟨⟨W.1, hr e hj W, W.2.2⟩, hW⟩
  have h₂' : germMap r' r Vr h hhs hhr ≫ germMap r r' Ur g hgs hgr = 𝟙 r'.nbhd :=
    (germMap_comp_germMap_eq_id_iff r' r Vr h hhs hhr Ur g hgs hgr).2
      ⟨⟨W'.1, hr e' hj' W', W'.2.2⟩, hW'⟩
  exact ⟨Under.isoMk ⟨germMap r r' Ur g hgs hgr, germMap r' r Vr h hhs hhr, h₁', h₂'⟩
    (toNbhd_germMap r r' Ur g hgs hgr)⟩

/-- The restriction to `X'` of a halation `f` over `X` is the same halation over `X'`, up to
isomorphism over `X'`, whichever of two embeddings presenting `f` it is taken from. -/
theorem nonempty_iso_restrict_of_presentations {P : ProManifold} (f : ProManifold.of X ⟶ P)
    {Y' : SmoothManifoldCat} (e' : X.InteriorEmbedding Y')
    (φ : Under.mk f ≅ Under.mk e.toNbhd) (φ' : Under.mk f ≅ Under.mk e'.toNbhd)
    (hj' : IsSmoothEmbedding X'.I Y'.I ∞ (e'.toFun ∘ j)) :
    Nonempty (Under.mk (e.restrict j hj).toNbhd ≅ Under.mk (e'.restrict j hj').toNbhd) :=
  nonempty_iso_restrict_of_iso e j hj e' (φ.symm ≪≫ φ') hj'

end Restrict

/-! ### Targets with boundary -/

section Interior

/-- Whether a point lies in the interior may be seen in any chart. -/
theorem mem_interior_extend {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {φ ψ : OpenPartialHomeomorph M H} {x : M}
    (hφ : φ ∈ IsManifold.maximalAtlas I ∞ M) (hψ : ψ ∈ IsManifold.maximalAtlas I ∞ M)
    (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source) (hx : φ.extend I x ∈ interior (Set.range I)) :
    ψ.extend I x ∈ interior (Set.range I) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let c := I.extendCoordChange φ ψ
  have hc : ContDiffOn ℝ ∞ c c.source := ModelWithCorners.contDiffOn_extendCoordChange hφ hψ
  have hs : Function.Surjective (fderivWithin ℝ c c.source (φ.extend I x)) :=
    (ModelWithCorners.isInvertible_fderivWithin_extendCoordChange hn hφ hψ
      (by simp [hxφ, hxψ])).surjective
  have hcx : c.source ∈ 𝓝 (φ.extend I x) := by
    have hx' : φ.extend I x ∈ interior (φ.extend I).target :=
      φ.mem_interior_extend_target (I := I) (φ.map_source hxφ) hx
    simp_rw [c, ModelWithCorners.extendCoordChange, PartialEquiv.trans_source,
      PartialEquiv.symm_source, Filter.inter_mem_iff, mem_interior_iff_mem_nhds.1 hx', true_and,
      ψ.extend_source]
    exact φ.extend_preimage_mem_nhds hxφ (ψ.open_source.mem_nhds hxψ)
  rw [fderivWithin_of_mem_nhds hcx] at hs
  rw [show ψ.extend I x = c (φ.extend I x) by simp [c, hxφ, ModelWithCorners.extendCoordChange]]
  refine ((hc.differentiableOn hn).differentiableAt
    hcx).mem_interior_convex_of_surjective_fderiv hcx I.convex_range I.isClosed_range
    I.nonempty_interior (c.mapsTo.mono_right fun y hy => ?_) hs
  simp only [c, ModelWithCorners.extendCoordChange, PartialEquiv.trans_target,
    PartialEquiv.symm_target] at hy
  exact ψ.extend_target_subset_range hy.1

/-- Mathlib's immersions are linear in charts, and no chart of the half-line has a point of its
interior at the origin: so there is no `InteriorEmbedding` of the point in the half-line. -/
theorem isEmpty_interiorEmbedding_point_halfLine : IsEmpty (point.InteriorEmbedding halfLine) := by
  refine ⟨fun e => ?_⟩
  have h := e.isSmoothEmbedding.isImmersion.isImmersionAt 0
  have h₁ := mem_interior_extend (I := halfLine.I)
    (IsManifold.chart_mem_maximalAtlas (n := ∞) (I := halfLine.I) (e.toFun 0))
    h.codChart_mem_maximalAtlas (mem_chart_source _ _) h.mem_codChart_source
    (e.range_subset_interior ⟨0, rfl⟩)
  have hp : (0 : point.M) ∈ (h.domChart.extend point.I).source := by
    rw [OpenPartialHomeomorph.extend_source]
    exact h.mem_domChart_source
  have h₂ := h.writtenInCharts ((h.domChart.extend point.I).map_source hp)
  have h₃ : h.domChart.extend point.I 0 = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
  have h₄ : h.equiv ((0 : EuclideanSpace ℝ (Fin 0)), (0 : h.complement)) = 0 := map_zero h.equiv
  simp only [Function.comp_apply, (h.domChart.extend point.I).left_inv hp] at h₂
  rw [h₂, h₃, h₄] at h₁
  have h₅ : (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (Set.range (𝓡∂ 1)) := h₁
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at h₅
  simp at h₅

/-- Every interior point of a manifold `Y`, with boundary or not, is embedded in the interior of `Y`
taken as a manifold without boundary. -/
theorem exists_interiorEmbedding_point {Y : SmoothManifoldCat} {y : Y.M}
    (hy : y ∈ Y.I.interior Y.M) :
    ∃ e : point.InteriorEmbedding Y.interior, ∀ x, Y.interiorVal (e.toFun x) = y := by
  refine exists_interiorEmbedding_interior (f := fun _ : EuclideanSpace ℝ (Fin 0) => y)
    contMDiff_const ?_ (fun x a b _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) a b) ?_
  · exact .of_subsingleton _
  · rintro _ ⟨_, rfl⟩
    exact hy

/-- A halation over `X` restricts to every submanifold `X'` of `X` without boundary: a smooth
embedding `j` of `X'` in `X`, followed by the embedding of `X` in the interior of `Y`, is an
embedding in that interior taken as a manifold without boundary. -/
theorem exists_interiorEmbedding_comp {X Y : SmoothManifoldCat} (e : X.InteriorEmbedding Y)
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    [SecondCountableTopology M] {j : M → X.M} (hj : ContMDiff 𝓘(ℝ, E) X.I ∞ j)
    (hj' : IsEmbedding j) (hd : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) X.I j x)) :
    ∃ e' : InteriorEmbedding { E := E, H := E, I := 𝓘(ℝ, E), M := M } Y.interior,
      ∀ x, Y.interiorVal (e'.toFun x) = e.toFun (j x) := by
  have he := e.isSmoothEmbedding.contMDiff
  refine exists_interiorEmbedding_interior (he.comp hj) (e.isSmoothEmbedding.isEmbedding.comp hj')
    (fun x => ?_) ?_
  · change Function.Injective (mfderiv 𝓘(ℝ, E) Y.I (e.toFun ∘ j) x)
    rw [mfderiv_comp x ((he _).mdifferentiableAt (by simp)) ((hj x).mdifferentiableAt (by simp))]
    exact (injective_mfderiv e (j x)).comp (hd x)
  · rintro _ ⟨x, rfl⟩
    exact e.range_subset_interior ⟨j x, rfl⟩

/-- The embeddings of a manifold without boundary in the interior of `Y`, taken as a manifold without
boundary, are the smooth topological embeddings with injective differentials whose values are
interior points of `Y`. -/
theorem exists_interiorEmbedding_iff_isEmbedding {Y : SmoothManifoldCat} {E M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SecondCountableTopology M]
    {f : M → Y.M} :
    (∃ e : InteriorEmbedding { E := E, H := E, I := 𝓘(ℝ, E), M := M } Y.interior,
      ∀ x, Y.interiorVal (e.toFun x) = f x) ↔
    ContMDiff 𝓘(ℝ, E) Y.I ∞ f ∧ IsEmbedding f ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) Y.I f x)) ∧ Set.range f ⊆ Y.I.interior Y.M :=
  exists_interiorEmbedding_interior_iff

/-- The halation does not change: the open neighbourhoods `Z` of `X` in `Y`, and the open
neighbourhoods of `X` in the interior of `Y` taken as a manifold without boundary, give isomorphic
pro-manifolds under `X`. -/
theorem nonempty_iso_toNbhd_of_interior {X Y : SmoothManifoldCat} (f : C^∞⟮X.I, X.M; Y.I, Y.M⟯)
    (hr : Set.range f ⊆ Y.I.interior Y.M) (e : X.InteriorEmbedding Y.interior)
    (he : ∀ x, Y.interiorVal (e.toFun x) = f x) :
    Nonempty (Under.mk (toImageNbhd f hr) ≅ Under.mk e.toNbhd) :=
  nonempty_iso_toNbhd_interior hr e he

/-- An interior point of a manifold `Y`, with boundary or not, has a halation of dimension `dim Y`:
the pro-manifold of its open neighbourhoods in the interior of `Y`. -/
theorem isHalationOfDim_toImageNbhd_point {Y : SmoothManifoldCat} {y : Y.M}
    (hy : y ∈ Y.I.interior Y.M) :
    ProManifold.IsHalationOfDim (toImageNbhd (X := point) ⟨fun _ => y, contMDiff_const⟩
      (by rintro _ ⟨_, rfl⟩; exact hy)) (finrank ℝ Y.E) :=
  isHalationOfDim_toImageNbhd (E := EuclideanSpace ℝ (Fin 0)) (M := EuclideanSpace ℝ (Fin 0))
    ⟨fun _ => y, contMDiff_const⟩ (.of_subsingleton _)
    (fun _ a b _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) a b) _

end Interior

/-! ### A coorientation does not depend on the ambient manifold -/

section Shrink

variable {X Y : SmoothManifoldCat} (e : X.InteriorEmbedding Y) (U : e.NbhdIndex)

/-- The restriction to an open subset of a chart in the maximal atlas is in the maximal atlas of
the open subset. -/
theorem mem_maximalAtlas_subtypeRestr {c : OpenPartialHomeomorph Y.M Y.H}
    (hc : c ∈ IsManifold.maximalAtlas Y.I ∞ Y.M) {s : Opens Y.M} (hs : Nonempty s) :
    c.subtypeRestr hs ∈ IsManifold.maximalAtlas Y.I ∞ s := by
  intro c' hc'
  obtain ⟨x, rfl⟩ := Opens.chart_eq hs hc'
  have hx : chartAt Y.H (x : Y.M) ∈ IsManifold.maximalAtlas Y.I ∞ Y.M :=
    IsManifold.chart_mem_maximalAtlas _
  exact ⟨(contDiffGroupoid ∞ Y.I).mem_of_eqOnSource
      (closedUnderRestriction' ((contDiffGroupoid ∞ Y.I).compatible_of_mem_maximalAtlas hc hx)
        (c.isOpen_inter_preimage_symm s.2)) (c.subtypeRestr_symm_trans_subtypeRestr hs _),
    (contDiffGroupoid ∞ Y.I).mem_of_eqOnSource
      (closedUnderRestriction' ((contDiffGroupoid ∞ Y.I).compatible_of_mem_maximalAtlas hx hc)
        ((chartAt Y.H (x : Y.M)).isOpen_inter_preimage_symm s.2))
      ((chartAt Y.H (x : Y.M)).subtypeRestr_symm_trans_subtypeRestr hs _)⟩

/-- An immersion whose image lies in an open subset is an immersion into the open subset. -/
theorem isImmersionAtOfComplement_codRestrict {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : X.M → Y.M} {x : X.M}
    (h : IsImmersionAtOfComplement F X.I Y.I ∞ f x) (s : Opens Y.M) (hs : ∀ x, f x ∈ s) :
    IsImmersionAtOfComplement F X.I Y.I ∞ (fun x => (⟨f x, hs x⟩ : s)) x := by
  have hne : Nonempty s := ⟨⟨f x, hs x⟩⟩
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    (h.continuousAt.codRestrict fun x => hs x) h.equiv h.domChart (h.codChart.subtypeRestr hne)
    h.mem_domChart_source ?_ h.domChart_mem_maximalAtlas
    (mem_maximalAtlas_subtypeRestr h.codChart_mem_maximalAtlas hne) ?_
  · rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact h.mem_codChart_source
  · intro z hz
    exact h.writtenInCharts hz

/-- `X` inside a neighbourhood `Z` of its image in `Y`: the embedding `e`, read as an embedding
into the interior of the open submanifold `Z`. -/
def toOpens : X.InteriorEmbedding (Y.ofOpens U.1) where
  toFun x := ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩
  isSmoothEmbedding := by
    obtain ⟨F, _, _, hF⟩ := e.isSmoothEmbedding.isImmersion
    exact (show IsSmoothEmbedding X.I Y.I ∞
        (fun x => (⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ : (U.1 : Opens Y.M))) from
      ⟨⟨F, inferInstance, inferInstance, fun x =>
        isImmersionAtOfComplement_codRestrict (hF x) U.1 fun x => U.2.1 ⟨x, rfl⟩⟩,
      e.isSmoothEmbedding.isEmbedding.codRestrict _ _⟩)
  range_subset_interior := by
    have h : BoundarylessManifold Y.I (U.1 : Opens Y.M) := isBoundaryless_nbhdDiagram_obj e U
    intro z _
    exact h.isInteriorPoint' z

/-- The neighbourhoods of `X` in a neighbourhood `Z` of its image present the halation of `X` in
`Y`: the two halations are isomorphic over `X`. -/
theorem nonempty_iso_toNbhd_toOpens :
    Nonempty (Under.mk (toOpens e U).toNbhd ≅ Under.mk e.toNbhd) := by
  have hZ : BoundarylessManifold Y.I (U.1 : Opens Y.M) := isBoundaryless_nbhdDiagram_obj e U
  let V : (toOpens e U).NbhdIndex := ⟨⊤, fun _ _ => trivial, fun z _ => hZ.isInteriorPoint' z⟩
  let g : (V.1 : Opens (Y.ofOpens U.1).M) → Y.M := fun z => z.1.1
  have hgs : ContMDiff Y.I Y.I ∞ g :=
    (contMDiff_subtype_val (I := Y.I) (U := U.1)).comp contMDiff_subtype_val
  have hg : ∀ x, g ⟨(toOpens e U).toFun x, V.2.1 ⟨x, rfl⟩⟩ = e.toFun x := fun _ => rfl
  let h : (U.1 : Opens Y.M) → (Y.ofOpens U.1).M := id
  have hhs : ContMDiff Y.I Y.I ∞ h := contMDiff_id
  have hh : ∀ x, h ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ = (toOpens e U).toFun x := fun _ => rfl
  have h₁ : germMap (toOpens e U) e V g hgs hg ≫ germMap e (toOpens e U) U h hhs hh =
      𝟙 (toOpens e U).nbhd :=
    (germMap_comp_germMap_eq_id_iff (toOpens e U) e V g hgs hg U h hhs hh).2
      ⟨V, fun y _ => ⟨trivial, y.2, rfl⟩⟩
  have h₂ : germMap e (toOpens e U) U h hhs hh ≫ germMap (toOpens e U) e V g hgs hg =
      𝟙 e.nbhd :=
    (germMap_comp_germMap_eq_id_iff e (toOpens e U) U h hhs hh V g hgs hg).2
      ⟨U, fun y hy => ⟨hy, trivial, rfl⟩⟩
  exact ⟨Under.isoMk ⟨germMap (toOpens e U) e V g hgs hg, germMap e (toOpens e U) U h hhs hh,
    h₁, h₂⟩ (toNbhd_germMap (toOpens e U) e V g hgs hg)⟩

/-- The differential of the embedding into a neighbourhood is the differential of the embedding
into `Y`: the tangent space of an open subset at a point is that of `Y`. -/
theorem mfderiv_toOpens (x : X.M) :
    (mfderiv X.I Y.I (toOpens e U).toFun x : X.E →L[ℝ] Y.E) =
      mfderiv X.I Y.I e.toFun x := by
  have hval : MDifferentiableAt Y.I Y.I (Subtype.val : (U.1 : Opens Y.M) → Y.M)
      ((toOpens e U).toFun x) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  let := (Y.ofOpens U.1).chartedSpace
  have he' : MDifferentiableAt X.I Y.I (toOpens e U).toFun x :=
    ((e.corestrict U).2 x).mdifferentiableAt (by simp)
  have h := mfderiv_comp x hval he'
  rw [Manifold.mfderiv_opens_subtype_val] at h
  exact (h.trans (ContinuousLinearMap.id_comp _)).symm

/-- The normal space of `X` in a neighbourhood `Z` is the normal space of `X` in `Y`: the class of
a tangent vector goes to its class. -/
def normalSpaceToOpens (x : X.M) : (toOpens e U).normalSpace x ≃ₗ[ℝ] e.normalSpace x :=
  Submodule.quotEquivOfEq _ _
    (congrArg (fun A : X.E →L[ℝ] Y.E => LinearMap.range (A : X.E →ₗ[ℝ] Y.E))
      (mfderiv_toOpens e U x))

theorem normalSpaceToOpens_mk (x : X.M) (v : Y.E) :
    normalSpaceToOpens e U x (Submodule.Quotient.mk v) = Submodule.Quotient.mk v :=
  rfl

/-- A field of tangent vectors of `Y` along a continuous map into an open subset that is
continuous into the tangent bundle of `Y` is continuous into the tangent bundle of the open
subset. -/
theorem continuous_tangentBundle_mk_opens {T : Type*} [TopologicalSpace T] (s : Opens Y.M)
    {p : T → s} {w : T → Y.E} (hp : Continuous p)
    (hw : Continuous fun t => (⟨(p t : Y.M), w t⟩ : TangentBundle Y.I Y.M)) :
    Continuous fun t => (⟨p t, w t⟩ : TangentBundle Y.I s) := by
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  refine (FiberBundle.continuousAt_totalSpace Y.E _).2 ⟨hp.continuousAt, ?_⟩
  have h := ((FiberBundle.continuousAt_totalSpace Y.E _).1 (hw.continuousAt (x := t₀))).2
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  exact (DFunLike.congr_fun (Manifold.tangentCoordChange_opens s (p t) (p t₀)) (w t)).symm

/-- A coorientation of `X` in a neighbourhood `Z` is a coorientation of `X` in `Y`: the normal
spaces are the same, and a continuous frame along `X` in `Z` is one in `Y`. -/
def coorientationOfToOpens (c : (toOpens e U).Coorientation) : e.Coorientation where
  orientation x := Orientation.map (Fin e.codim) (normalSpaceToOpens e U x) (c.orientation x)
  exists_frame x₀ := by
    obtain ⟨V, hV, v, hv, hproj, hb⟩ := c.exists_frame x₀
    have hval : ContMDiff Y.I Y.I ∞ (Subtype.val : (U.1 : Opens Y.M) → Y.M) :=
      contMDiff_subtype_val
    refine ⟨V, hV, fun k x => tangentMap Y.I Y.I (Subtype.val : (U.1 : Opens Y.M) → Y.M) (v k x),
      fun k => (ContMDiff.continuous_tangentMap hval (by simp)).comp (hv k),
      fun k x => congrArg Subtype.val (hproj k x), fun x hx => ?_⟩
    obtain ⟨b, hbv, hbo⟩ := hb x hx
    refine ⟨b.map (normalSpaceToOpens e U x), fun k => ?_,
      (Basis.orientation_map b (normalSpaceToOpens e U x)).trans (congrArg _ hbo)⟩
    exact (Basis.map_apply b (normalSpaceToOpens e U x) k).trans
      ((congrArg (normalSpaceToOpens e U x) (hbv k)).trans
        (congrArg Submodule.Quotient.mk (DFunLike.congr_fun
          (Manifold.mfderiv_opens_subtype_val (I := Y.I) U.1 (v k x).proj) (v k x).2).symm))

/-- A coorientation of `X` in `Y` is a coorientation of `X` in a neighbourhood `Z`. -/
def coorientationToOpens (c : e.Coorientation) : (toOpens e U).Coorientation where
  orientation x :=
    Orientation.map (Fin e.codim) (normalSpaceToOpens e U x).symm (c.orientation x)
  exists_frame x₀ := by
    obtain ⟨V, hV, v, hv, hproj, hb⟩ := c.exists_frame x₀
    refine ⟨V, hV, fun k x => ⟨(toOpens e U).toFun x, (v k x).2⟩, fun k => ?_,
      fun _ _ => rfl, fun x hx => ?_⟩
    · refine continuous_tangentBundle_mk_opens U.1
        (e.isSmoothEmbedding.isEmbedding.continuous.subtype_mk _) ?_
      exact (hv k).congr fun x =>
        congrArg (fun p => (⟨p, (v k x).2⟩ : TangentBundle Y.I Y.M)) (hproj k x)
    · obtain ⟨b, hbv, hbo⟩ := hb x hx
      exact ⟨b.map (normalSpaceToOpens e U x).symm, fun k =>
          (Basis.map_apply b (normalSpaceToOpens e U x).symm k).trans
            (congrArg (normalSpaceToOpens e U x).symm (hbv k)),
        (Basis.orientation_map b (normalSpaceToOpens e U x).symm).trans (congrArg _ hbo)⟩

/-- A coorientation belongs to the halation and not to the manifold `Y` that presents it: the
coorientations of `X` in a neighbourhood `Z` of its image correspond one to one to the
coorientations of `X` in `Y`, and frames of the two normal spaces given by the same tangent
vectors are positive together. -/
theorem exists_equiv_coorientation_toOpens :
    ∃ φ : (toOpens e U).Coorientation ≃ e.Coorientation, ∀ (c : (toOpens e U).Coorientation)
      (x : X.M) (b : Basis (Fin e.codim) ℝ ((toOpens e U).normalSpace x))
      (b' : Basis (Fin e.codim) ℝ (e.normalSpace x)),
      (∀ k, ∃ v : Y.E, b k = Submodule.Quotient.mk v ∧ b' k = Submodule.Quotient.mk v) →
        (b.orientation = c.orientation x ↔ b'.orientation = (φ c).orientation x) := by
  refine ⟨⟨coorientationOfToOpens e U, coorientationToOpens e U, fun c => ?_, fun c => ?_⟩,
    fun c x b b' hbb' => ?_⟩
  · refine InteriorEmbedding.Coorientation.ext (funext fun x => ?_)
    exact (Orientation.map (Fin e.codim) (normalSpaceToOpens e U x)).symm_apply_apply _
  · refine InteriorEmbedding.Coorientation.ext (funext fun x => ?_)
    exact (Orientation.map (Fin e.codim) (normalSpaceToOpens e U x)).apply_symm_apply _
  · have hb' : b' = b.map (normalSpaceToOpens e U x) := Basis.eq_of_apply_eq fun k => by
      obtain ⟨v, hv, hv'⟩ := hbb' k
      exact hv'.trans ((Basis.map_apply b (normalSpaceToOpens e U x) k).trans
        (congrArg (normalSpaceToOpens e U x) hv)).symm
    have hbo' : b'.orientation =
        Orientation.map (Fin e.codim) (normalSpaceToOpens e U x) b.orientation :=
      (congrArg Basis.orientation hb').trans (Basis.orientation_map b _)
    exact ⟨fun h => hbo'.trans (congrArg _ h), fun h =>
      (Orientation.map (Fin e.codim) (normalSpaceToOpens e U x)).injective (hbo'.symm.trans h)⟩

end Shrink

/-! ### Restriction to open submanifolds -/

/-- The restriction of a halation to an open submanifold needs nothing: the composite of an
interior embedding with the inclusion of an open subset is again a smooth embedding. -/
theorem isSmoothEmbedding_comp_ofOpensIncl {X Y : SmoothManifoldCat} (e : X.InteriorEmbedding Y)
    (U : Opens X.M) :
    IsSmoothEmbedding X.I Y.I ∞ (e.toFun ∘ (Subtype.val : U → X.M)) := by
  obtain ⟨⟨F, _, _, hF⟩, hemb⟩ := e.isSmoothEmbedding
  refine ⟨⟨F, inferInstance, inferInstance, fun x => ?_⟩, hemb.comp .subtypeVal⟩
  have h := hF x.1
  have hU : Nonempty U := ⟨x⟩
  refine IsImmersionAtOfComplement.mk_of_charts h.equiv (h.domChart.subtypeRestr hU) h.codChart
    ?_ h.mem_codChart_source (mem_maximalAtlas_subtypeRestr h.domChart_mem_maximalAtlas hU)
    h.codChart_mem_maximalAtlas ?_ ?_
  · rw [h.domChart.subtypeRestr_source hU]
    exact h.mem_domChart_source
  · rw [h.domChart.subtypeRestr_source hU]
    exact fun y hy => h.source_subset_preimage_source hy
  · intro z hz
    rw [OpenPartialHomeomorph.extend_target] at hz
    have hz1 : X.I.symm z ∈ (h.domChart.subtypeRestr hU).target := hz.1
    have hz' : z ∈ (h.domChart.extend X.I).target := by
      rw [OpenPartialHomeomorph.extend_target]
      exact ⟨h.domChart.subtypeRestr_target_subset hU hz1, hz.2⟩
    have key := h.writtenInCharts hz'
    have hval : ((h.domChart.subtypeRestr hU).symm (X.I.symm z) : X.M) =
        h.domChart.symm (X.I.symm z) :=
      h.domChart.subtypeRestr_symm_apply hU hz1
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe_symm] at key ⊢
    rw [← hval] at key
    exact key

/-- A halation over `X` restricts to every open submanifold `U`: the restricted embedding is
`e` on `U`, of the same dimension. -/
theorem isHalationOfDim_restrict_ofOpensIncl {X Y : SmoothManifoldCat}
    (e : X.InteriorEmbedding Y) (U : Opens X.M) :
    ProManifold.IsHalationOfDim
        (e.restrict (ofOpensIncl X U) (isSmoothEmbedding_comp_ofOpensIncl e U)).toNbhd e.dim ∧
      Set.range (e.restrict (ofOpensIncl X U) (isSmoothEmbedding_comp_ofOpensIncl e U)).toFun =
        e.toFun '' U := by
  refine ⟨isHalationOfDim_restrict e _ _, Set.ext fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.1, x.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

/-- A coorientation belongs to the halation, whichever embedding presents it: an isomorphism over
`X` of two halations is the germ of a smooth map `g`, and the coorientations of the two embeddings
correspond one to one so that frames of the normal spaces matched by the differential of `g`, for
any such `g`, are positive together. -/
theorem exists_equiv_coorientation_of_iso {X Y Y' : SmoothManifoldCat} {e : X.InteriorEmbedding Y}
    {e' : X.InteriorEmbedding Y'} (χ : Under.mk e.toNbhd ≅ Under.mk e'.toNbhd) :
    (∃ (U : e.NbhdIndex) (g : Y.ofOpens U.1 ⟶ Y'), e.IsInducedBy e' χ.hom.right U g) ∧
    ∃ φ : e.Coorientation ≃ e'.Coorientation, ∀ (U : e.NbhdIndex) (g : Y.ofOpens U.1 ⟶ Y'),
      e.IsInducedBy e' χ.hom.right U g → ∀ (c : e.Coorientation) (x : X.M)
        (b : Basis (Fin e.codim) ℝ (e.normalSpace x))
        (b' : Basis (Fin e'.codim) ℝ (e'.normalSpace x)),
        (∀ (i : Fin e.codim) (j : Fin e'.codim), i.val = j.val →
          ∃ v : TangentSpace Y.I (e.toFun x), b i = Submodule.Quotient.mk v ∧
            b' j = Submodule.Quotient.mk
              (mfderiv Y.I Y'.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ v)) →
        (b.orientation = c.orientation x ↔ b'.orientation = (φ c).orientation x) := by
  obtain ⟨φ, hφ⟩ := InteriorEmbedding.exists_equiv_carriesCoorientation χ
  exact ⟨InteriorEmbedding.exists_isInducedBy _,
    φ, fun U g hg c => (hφ U g hg c (φ c)).2 rfl⟩

/-! ### 2-haloes presented by embeddings -/

section Halo

/-- The `x`-axis of the plane over an open subset of the line. -/
def xAxisOn (U : Opens ℝ) : (line.ofOpens U).InteriorEmbedding plane where
  toFun u := (u.1, 0)
  isSmoothEmbedding := by
    refine ⟨⟨ℝ, inferInstance, inferInstance, fun u => ?_⟩,
      (isEmbedding_prodMkLeft (0 : ℝ)).comp .subtypeVal⟩
    refine IsImmersionAtOfComplement.mk_of_charts (.refl ℝ (ℝ × ℝ)) (chartAt ℝ u)
      (chartAt (ℝ × ℝ) (u.1, (0 : ℝ))) (mem_chart_source _ u) (mem_chart_source _ _)
      (IsManifold.chart_mem_maximalAtlas u) (IsManifold.chart_mem_maximalAtlas _)
      (by simp [chartAt_self_eq]) ?_
    intro y hy
    have h := ((chartAt ℝ u).extend 𝓘(ℝ, ℝ)).right_inv hy
    simp [chartAt_self_eq] at h ⊢
    exact h
  range_subset_interior := by simp [ModelWithCorners.interior_eq_univ]

/-- The plane in itself. -/
def planeSelf : plane.InteriorEmbedding plane :=
  ⟨id, IsSmoothEmbedding.id, by simp [ModelWithCorners.interior_eq_univ]⟩

theorem codim_planeSelf : planeSelf.codim = 0 := by
  simp [InteriorEmbedding.codim, InteriorEmbedding.dim]

/-- The line in itself, cooriented in codimension `0`: a cooriented halation of dimension `1`. -/
def lineHalationOne : CoorientedHalation line 1 :=
  ⟨line, lineSelf, dim_origin, coorientationOfCodimZero lineSelf codim_lineSelf⟩

/-- The `x`-axis of the plane with the normal `(0, 1)`: a cooriented halation of dimension `2`. -/
def lineHalationTwo : CoorientedHalation line 2 :=
  ⟨plane, xAxis, dim_xAxis, xAxisCoorientation 1 one_ne_zero⟩

/-- The whole line, as a neighbourhood of the line in itself. -/
def lineTop : lineSelf.NbhdIndex :=
  ⟨⊤, by simp, by simp [ModelWithCorners.interior_eq_univ]⟩

/-- The 2-halo `ℝ ⊆ ℝ ⊆ ℝ²` over the line. -/
def lineTwoHalo : line.TwoHalo :=
  .ofLt (by simp) lineHalationOne lineHalationTwo lineTop (xAxisOn ⊤) (fun _ => rfl)

/-- The real line has a 2-halo presented by embeddings: the chain `ℝ ⊆ ℝ ⊆ ℝ²`. -/
theorem nonempty_presentedTwoHalo_line : Nonempty line.TwoHalo :=
  ⟨lineTwoHalo⟩

/-! ### A 2-halo over the point -/

section PointHalo

/-- The origin of the plane, as an embedding of the point. -/
def planeOrigin : point.InteriorEmbedding plane where
  toFun _ := (0, 0)
  isSmoothEmbedding := by
    refine ⟨⟨ℝ × ℝ, inferInstance, inferInstance, fun x => ?_⟩, IsEmbedding.of_subsingleton _⟩
    refine IsImmersionAtOfComplement.mk_of_charts
      (LinearEquiv.ofFinrankEq (EuclideanSpace ℝ (Fin 0) × (ℝ × ℝ)) (ℝ × ℝ)
        (by simp)).toContinuousLinearEquiv
      (chartAt _ x) (chartAt (ℝ × ℝ) ((0, 0) : ℝ × ℝ)) (mem_chart_source _ x)
      (mem_chart_source (ℝ × ℝ) ((0, 0) : ℝ × ℝ))
      (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas ((0, 0) : ℝ × ℝ))
      (by simp) ?_
    intro u _
    obtain rfl : u = 0 := Subsingleton.elim _ _
    simp [chartAt_self_eq, Prod.mk_zero_zero]
  range_subset_interior := by simp [ModelWithCorners.interior_eq_univ]

theorem dim_planeOrigin : planeOrigin.dim = 2 := by
  simp [InteriorEmbedding.dim]

variable {Y : SmoothManifoldCat} (e : point.InteriorEmbedding Y)

/-- Over the point a coorientation is an orientation of the normal space at the point: every
such orientation is a coorientation, a frame at one point being continuous. -/
def coorientationOfOrientation [Nonempty (Fin e.codim)]
    (o : ∀ x : point.M, Orientation ℝ (e.normalSpace x) (Fin e.codim)) : e.Coorientation where
  orientation := o
  exists_frame x₀ := by
    classical
    have hpos : 0 < e.codim := Fin.pos_iff_nonempty.2 inferInstance
    have hfin : ∀ x : point.M, Module.Finite ℝ (e.normalSpace x) := fun x =>
      Module.finite_of_finrank_pos (by rw [finrank_normalSpace]; exact hpos)
    have hb : ∀ x : point.M, ∃ b : Basis (Fin e.codim) ℝ (e.normalSpace x),
        b.orientation = o x := fun x =>
      ⟨(Module.finBasisOfFinrankEq ℝ (e.normalSpace x)
        (finrank_normalSpace e x)).adjustToOrientation (o x),
        Basis.orientation_adjustToOrientation _ _⟩
    choose b hb using hb
    have hv : ∀ (k : Fin e.codim) (x : point.M), ∃ w : Y.E,
        b x k = (Submodule.Quotient.mk (w : TangentSpace Y.I (e.toFun x)) : e.normalSpace x) :=
      fun k x => (Submodule.Quotient.mk_surjective _ (b x k)).imp fun w hw => hw.symm
    choose w hw using hv
    exact ⟨Set.univ, Filter.univ_mem, fun k x => ⟨e.toFun x, w k x⟩,
      fun _ => continuous_of_discreteTopology, fun _ _ => rfl,
      fun x _ => ⟨b x, fun k => hw k x, hb x⟩⟩

/-- The origin of the line has two different coorientations: the two orientations of the normal
line at the point. -/
theorem exists_coorientation_origin_ne : ∃ c c' : origin.Coorientation, c ≠ c' := by
  have : Nonempty (Fin origin.codim) := by rw [codim_origin]; infer_instance
  have hfin : ∀ x : point.M, Module.Finite ℝ (origin.normalSpace x) := fun x =>
    Module.finite_of_finrank_pos (by rw [finrank_normalSpace, codim_origin]; exact one_pos)
  let o : ∀ x : point.M, Orientation ℝ (origin.normalSpace x) (Fin origin.codim) := fun x =>
    (Module.finBasisOfFinrankEq ℝ (origin.normalSpace x) (finrank_normalSpace origin x)).orientation
  refine ⟨coorientationOfOrientation origin o, coorientationOfOrientation origin fun x => -o x,
    fun h => ?_⟩
  have h0 : o 0 = -o 0 := congrFun (congrArg InteriorEmbedding.Coorientation.orientation h) 0
  exact Module.Ray.ne_neg_self _ h0

/-- The whole line, as a neighbourhood of the origin. -/
def originTop : origin.NbhdIndex :=
  ⟨⊤, by simp, by simp [ModelWithCorners.interior_eq_univ]⟩

/-- A 2-halo over the point presented by embeddings: the chain `pt ⊆ ℝ ⊆ ℝ²`, the point at the
origin of the line and of the plane and the line inside the plane as the `x`-axis, with a
coorientation of the point in the line and one of the point in the plane. -/
def pointTwoHalo (c₁ : origin.Coorientation) (c₂ : planeOrigin.Coorientation) : point.TwoHalo :=
  .ofLt (by simp) ⟨line, origin, dim_origin, c₁⟩ ⟨plane, planeOrigin, dim_planeOrigin, c₂⟩
    originTop (xAxisOn ⊤) (fun _ => rfl)

/-- The point, a compact manifold of dimension `0`, has a 2-halo presented by embeddings. -/
theorem nonempty_presentedTwoHalo_point : Nonempty point.TwoHalo := by
  have : Nonempty (Fin origin.codim) := by rw [codim_origin]; infer_instance
  have : Nonempty (Fin planeOrigin.codim) := by
    rw [show planeOrigin.codim = 2 by simp [InteriorEmbedding.codim, InteriorEmbedding.dim]]
    infer_instance
  have hfin : ∀ (Y : SmoothManifoldCat) (e : point.InteriorEmbedding Y) (x : point.M),
      0 < e.codim → Module.Finite ℝ (e.normalSpace x) := fun Y e x h =>
    Module.finite_of_finrank_pos (by rw [finrank_normalSpace]; exact h)
  exact ⟨pointTwoHalo
    (coorientationOfOrientation origin fun x =>
      haveI := hfin line origin x (Fin.pos_iff_nonempty.2 inferInstance)
      (Module.finBasisOfFinrankEq ℝ (origin.normalSpace x)
        (finrank_normalSpace origin x)).orientation)
    (coorientationOfOrientation planeOrigin fun x =>
      haveI := hfin plane planeOrigin x (Fin.pos_iff_nonempty.2 inferInstance)
      (Module.finBasisOfFinrankEq ℝ (planeOrigin.normalSpace x)
        (finrank_normalSpace planeOrigin x)).orientation)⟩

/-- In a 2-halo over the point the two coorientations are data: 2-halos on the same embeddings
are equal only if their coorientations are. -/
theorem pointTwoHalo_injective {c₁ c₁' : origin.Coorientation}
    {c₂ c₂' : planeOrigin.Coorientation} (h : pointTwoHalo c₁ c₂ = pointTwoHalo c₁' c₂') :
    c₁ = c₁' ∧ c₂ = c₂' := by
  obtain ⟨h₁, h₂, -, -⟩ := TwoHalo.ofLt.inj h
  exact ⟨eq_of_heq (CoorientedHalation.mk.inj h₁).2.2, eq_of_heq (CoorientedHalation.mk.inj h₂).2.2⟩

/-- Over the point the coorientation of the halation of dimension `1` is a real datum of a
2-halo: there are two 2-halos on the same embeddings, with the same coorientation of the halation
of dimension `2`, that differ. -/
theorem exists_pointTwoHalo_ne (c₂ : planeOrigin.Coorientation) :
    ∃ c₁ c₁' : origin.Coorientation, pointTwoHalo c₁ c₂ ≠ pointTwoHalo c₁' c₂ := by
  obtain ⟨c, c', hc⟩ := exists_coorientation_origin_ne
  exact ⟨c, c', fun h => hc (pointTwoHalo_injective h).1⟩

end PointHalo

/-- The 2-halo over the plane: its halation of dimension `2` in itself. -/
def planeTwoHalo : plane.TwoHalo :=
  .ofEq (by simp)
    ⟨plane, planeSelf, dim_xAxis, coorientationOfCodimZero planeSelf codim_planeSelf⟩

theorem isEmpty_twoHalo_of_two_lt (X : SmoothManifoldCat) (h : 2 < finrank ℝ X.E) :
    IsEmpty X.TwoHalo :=
  ⟨fun t => by
    rcases t with ⟨h', -, -, -, -, -⟩ | ⟨h', -⟩
    · omega
    · omega⟩

theorem finrank_le_two_of_twoHalo {X : SmoothManifoldCat} (t : X.TwoHalo) :
    finrank ℝ X.E ≤ 2 := by
  by_contra h
  exact (isEmpty_twoHalo_of_two_lt X (by omega)).false t

theorem isEmpty_coorientedHalation_line_zero : IsEmpty (CoorientedHalation line 0) :=
  ⟨fun h => by
    have h1 := codim_add_finrank_eq_dim h.emb (0 : ℝ)
    rw [h.dim_eq] at h1
    simp at h1⟩

theorem isHalationOfDim_of_coorientedHalation {X : SmoothManifoldCat} {n : ℕ}
    (h : CoorientedHalation X n) : ProManifold.IsHalationOfDim h.emb.toNbhd n :=
  ⟨h.Y, h.emb, h.dim_eq, ⟨Iso.refl _⟩⟩

theorem exists_nbhd_hom_of_extends {X Y₁ Y₂ : SmoothManifoldCat} (e₁ : X.InteriorEmbedding Y₁)
    (e₂ : X.InteriorEmbedding Y₂) (U₁ : e₁.NbhdIndex)
    (incl : (Y₁.ofOpens U₁.1).InteriorEmbedding Y₂)
    (incl_extends : ∀ x, incl.toFun ⟨e₁.toFun x, U₁.2.1 ⟨x, rfl⟩⟩ = e₂.toFun x) :
    ∃ φ : e₁.nbhd ⟶ e₂.nbhd, e₁.toNbhd ≫ φ = e₂.toNbhd := by
  let := (Y₁.ofOpens U₁.1).chartedSpace
  have := (Y₁.ofOpens U₁.1).isManifold
  have hcont : Continuous incl.toFun := incl.isSmoothEmbedding.isEmbedding.continuous
  let W : e₂.NbhdIndex → e₁.NbhdIndex := fun V =>
    ⟨⟨Subtype.val '' (incl.toFun ⁻¹' (V.1 : Set Y₂.M)),
      U₁.1.isOpen.isOpenMap_subtype_val _ (V.1.isOpen.preimage hcont)⟩,
      fun _ ⟨x, hx⟩ => hx ▸ ⟨⟨e₁.toFun x, U₁.2.1 ⟨x, rfl⟩⟩,
        show incl.toFun _ ∈ (V.1 : Set Y₂.M) from (incl_extends x).symm ▸ V.2.1 ⟨x, rfl⟩, rfl⟩,
      by rintro _ ⟨u, -, rfl⟩; exact U₁.2.2 u.2⟩
  have memU : ∀ V (p : Y₁.M), p ∈ ((W V).1 : Set Y₁.M) → p ∈ (U₁.1 : Set Y₁.M) := by
    rintro V _ ⟨u, -, rfl⟩; exact u.2
  have memV : ∀ V (p : Y₁.M) (hp : p ∈ ((W V).1 : Set Y₁.M)),
      incl.toFun ⟨p, memU V p hp⟩ ∈ (V.1 : Set Y₂.M) := by
    rintro V _ ⟨u, hu, rfl⟩; exact hu
  have hWU : ∀ V, (W V).1 ≤ U₁.1 := fun V p hp => memU V p hp
  have hWmono : ∀ {V V' : e₂.NbhdIndex}, V ≤ V' → W V ≤ W V' := by
    rintro V V' hV _ ⟨u, hu, rfl⟩
    exact ⟨u, (show (V.1 : Set Y₂.M) ⊆ V'.1 from hV) hu, rfl⟩
  let g : ∀ V, Y₁.ofOpens (W V).1 ⟶ Y₂.ofOpens V.1 := fun V =>
    ⟨fun p => ⟨incl.toFun ⟨p.1, memU V p.1 p.2⟩, memV V p.1 p.2⟩,
      (ContMDiff.subtypeVal_comp_iff (I := Y₁.I) (I' := Y₂.I) V.1 _).mp
        (incl.isSmoothEmbedding.contMDiff.comp (contMDiff_inclusion (I := Y₁.I) (hWU V)))⟩
  refine ⟨⟨(colimit.desc (e₂.nbhd.diagram.op ⋙ coyoneda)
    { pt := e₁.nbhd.copresheaf
      ι := { app := fun V => coyoneda.map (g V.unop).op ≫
                colimit.ι (e₁.nbhd.diagram.op ⋙ coyoneda) (op (W V.unop))
             naturality := fun V V' f => ?_ } }).op⟩, ?_⟩
  · have hw := colimit.w (e₁.nbhd.diagram.op ⋙ coyoneda)
      (homOfLE (hWmono (leOfHom f.unop))).op
    refine Eq.trans ?_ ((congrArg (fun k => coyoneda.map (g V.unop).op ≫ k) hw).trans
      (Category.comp_id _).symm)
    rfl
  · apply InducedCategory.hom_ext
    apply Quiver.Hom.unop_inj
    apply colimit.hom_ext
    intro V
    have hc : e₁.corestrict (W V.unop) ≫ g V.unop = e₂.corestrict V.unop :=
      Subtype.ext (funext fun x => Subtype.ext (incl_extends x))
    erw [colimit.ι_desc_assoc, colimit.ι_desc]
    dsimp only [Quiver.Hom.unop_op]
    erw [Category.assoc, colimit.ι_desc, ← Category.assoc, ← Functor.map_comp, ← op_comp, hc]

theorem exists_nbhd_hom_of_twoHalo {X : SmoothManifoldCat} (h : finrank ℝ X.E < 2)
    (t : X.TwoHalo) :
    ∃ (h₁ : CoorientedHalation X 1) (h₂ : CoorientedHalation X 2) (U₁ : h₁.emb.NbhdIndex)
      (incl : (h₁.Y.ofOpens U₁.1).InteriorEmbedding h₂.Y)
      (hincl : ∀ x, incl.toFun ⟨h₁.emb.toFun x, U₁.2.1 ⟨x, rfl⟩⟩ = h₂.emb.toFun x),
      t = .ofLt h h₁ h₂ U₁ incl hincl ∧
        ∃ φ : h₁.emb.nbhd ⟶ h₂.emb.nbhd, h₁.emb.toNbhd ≫ φ = h₂.emb.toNbhd := by
  rcases t with ⟨-, h₁, h₂, U₁, incl, hincl⟩ | ⟨h', -⟩
  · exact ⟨h₁, h₂, U₁, incl, hincl, rfl, exists_nbhd_hom_of_extends h₁.emb h₂.emb U₁ incl hincl⟩
  · omega

theorem exists_nbhd_hom_lineTwoHalo :
    ∃ φ : lineSelf.nbhd ⟶ xAxis.nbhd, lineSelf.toNbhd ≫ φ = xAxis.toNbhd :=
  exists_nbhd_hom_of_extends lineSelf xAxis lineTop (xAxisOn ⊤) (fun _ => rfl)

theorem exists_coorientedHalation_two_of_twoHalo {X : SmoothManifoldCat} (t : X.TwoHalo) :
    ∃ h₂ : CoorientedHalation X 2, ProManifold.IsHalationOfDim h₂.emb.toNbhd 2 := by
  rcases t with ⟨-, -, h₂, -, -, -⟩ | ⟨-, h₂⟩
  · exact ⟨h₂, isHalationOfDim_of_coorientedHalation h₂⟩
  · exact ⟨h₂, isHalationOfDim_of_coorientedHalation h₂⟩

/-- A manifold without boundary in itself. -/
def selfEmbedding (X : SmoothManifoldCat) [BoundarylessManifold X.I X.M] : X.InteriorEmbedding X :=
  ⟨id, IsSmoothEmbedding.id, by simp [ModelWithCorners.interior_eq_univ]⟩

theorem codim_selfEmbedding (X : SmoothManifoldCat) [BoundarylessManifold X.I X.M] :
    (selfEmbedding X).codim = 0 := by
  simp [InteriorEmbedding.codim, InteriorEmbedding.dim]

/-- The second clause: a surface without boundary carries a 2-halo, its halation of dimension
`2` in itself, with the coorientation of codimension `0`. -/
theorem nonempty_twoHalo_of_finrank_eq_two (X : SmoothManifoldCat) [BoundarylessManifold X.I X.M]
    (h : finrank ℝ X.E = 2) : Nonempty X.TwoHalo :=
  ⟨.ofEq h ⟨X, selfEmbedding X, h, coorientationOfCodimZero _ (codim_selfEmbedding X)⟩⟩

/-- The plane, a surface, has a 2-halo. -/
theorem nonempty_twoHalo_plane : Nonempty plane.TwoHalo :=
  ⟨planeTwoHalo⟩

/-- The sphere `S²`, a compact surface. -/
abbrev sphere : SmoothManifoldCat where
  E := EuclideanSpace ℝ (Fin 2)
  H := EuclideanSpace ℝ (Fin 2)
  I := 𝓡 2
  M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

theorem compactSpace_sphere : CompactSpace sphere.M :=
  inferInstanceAs (CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

/-- The sphere `S²`, a compact surface, has a 2-halo. -/
theorem nonempty_twoHalo_sphere : Nonempty sphere.TwoHalo :=
  nonempty_twoHalo_of_finrank_eq_two sphere (by simp)

/-- Over a surface a 2-halo is given by the second clause: one cooriented halation of
dimension `2`, and no chain. -/
theorem exists_eq_ofEq_of_finrank_eq_two {X : SmoothManifoldCat} (h : finrank ℝ X.E = 2)
    (t : X.TwoHalo) : ∃ h₂ : CoorientedHalation X 2, t = .ofEq h h₂ := by
  rcases t with ⟨h', -, -, -, -, -⟩ | ⟨-, h₂⟩
  · omega
  · exact ⟨h₂, rfl⟩

/-- A nonempty surface has no cooriented halation of dimension `1`: the halation of the second
clause cannot have the dimension of the first. -/
theorem isEmpty_coorientedHalation_one_of_finrank_eq_two {X : SmoothManifoldCat} [Nonempty X.M]
    (h : finrank ℝ X.E = 2) : IsEmpty (CoorientedHalation X 1) :=
  ⟨fun h₁ => by
    have h1 := codim_add_finrank_eq_dim h₁.emb (Classical.arbitrary X.M)
    rw [h₁.dim_eq, h] at h1
    omega⟩

/-- The halation of a 2-halo over a nonempty surface has codimension `0`. -/
theorem codim_eq_zero_of_finrank_eq_two {X : SmoothManifoldCat} [Nonempty X.M]
    (h : finrank ℝ X.E = 2) (h₂ : CoorientedHalation X 2) : h₂.emb.codim = 0 := by
  have h1 := codim_add_finrank_eq_dim h₂.emb (Classical.arbitrary X.M)
  rw [h₂.dim_eq, h] at h1
  omega

/-- Hence its coorientation is the only one: over a nonempty surface the coorientation of a
2-halo is no choice. -/
theorem coorientation_eq_of_finrank_eq_two {X : SmoothManifoldCat} [Nonempty X.M]
    (h : finrank ℝ X.E = 2) (h₂ : CoorientedHalation X 2) (c : h₂.emb.Coorientation) :
    c = h₂.coorientation :=
  (subsingleton_coorientation_of_codim_eq_zero h₂.emb
    (codim_eq_zero_of_finrank_eq_two h h₂)).elim _ _

/-- Below dimension `2` the halations of a 2-halo over a nonempty manifold of dimension `1` have
codimensions `0` and `1`. -/
theorem codim_of_twoHalo_line (h₁ : CoorientedHalation line 1) (h₂ : CoorientedHalation line 2) :
    h₁.emb.codim = 0 ∧ h₂.emb.codim = 1 := by
  have e1 := codim_add_finrank_eq_dim h₁.emb (0 : ℝ)
  have e2 := codim_add_finrank_eq_dim h₂.emb (0 : ℝ)
  rw [h₁.dim_eq] at e1
  rw [h₂.dim_eq] at e2
  simp at e1 e2
  omega

end Halo

/-! ### Halations over an empty manifold -/

section Empty

variable {X : SmoothManifoldCat}

/-- An empty manifold embedded in the interior of a manifold `Y`, by the empty map. -/
def emptyEmbedding (X Y : SmoothManifoldCat) [IsEmpty X.M] : X.InteriorEmbedding Y where
  toFun := isEmptyElim
  isSmoothEmbedding := ⟨⟨Y.E, inferInstance, inferInstance, fun x => isEmptyElim x⟩,
    .of_subsingleton _⟩
  range_subset_interior := by rintro _ ⟨x, rfl⟩; exact isEmptyElim x

/-- Euclidean space of dimension `n`. -/
abbrev euclideanSpace (n : ℕ) : SmoothManifoldCat where
  E := EuclideanSpace ℝ (Fin n)
  H := EuclideanSpace ℝ (Fin n)
  I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
  M := EuclideanSpace ℝ (Fin n)

/-- Along an empty manifold any two germs of smooth maps into one manifold are equal: they agree
on the empty neighbourhood. -/
theorem subsingleton_copresheaf_obj_of_isEmpty [IsEmpty X.M] {Y : SmoothManifoldCat}
    (e : X.InteriorEmbedding Y) (Z : SmoothManifoldCat) :
    Subsingleton (e.nbhd.copresheaf.obj Z) := by
  let W : e.NbhdIndex := ⟨⊥, by rintro _ ⟨x, rfl⟩; exact isEmptyElim x, fun _ h => h.elim⟩
  refine ⟨fun s t => ?_⟩
  obtain ⟨U, f, rfl⟩ := exists_germ_eq e s
  obtain ⟨V, g, rfl⟩ := exists_germ_eq e t
  exact (germ_eq_germ_iff e f g).2 ⟨W, homOfLE (show W ≤ U from fun _ h => h.elim),
    homOfLE (show W ≤ V from fun _ h => h.elim), Subtype.ext (funext fun q => q.2.elim)⟩

/-- The pro-manifold of neighbourhoods of an empty manifold has at most one map to any
pro-manifold. -/
theorem hom_ext_of_isEmpty [IsEmpty X.M] {Y : SmoothManifoldCat} {e : X.InteriorEmbedding Y}
    {Q : ProManifold} (ψ ψ' : e.nbhd ⟶ Q) : ψ = ψ' := by
  apply InducedCategory.hom_ext
  apply Quiver.Hom.unop_inj
  ext Z s
  exact (subsingleton_copresheaf_obj_of_isEmpty e Z).elim _ _

/-- Over an empty manifold all halations are isomorphic: any two embeddings of it, into manifolds
of any dimensions, have isomorphic halations. -/
theorem nonempty_iso_toNbhd_of_isEmpty [IsEmpty X.M] {Y Y' : SmoothManifoldCat}
    (e : X.InteriorEmbedding Y) (e' : X.InteriorEmbedding Y') :
    Nonempty (Under.mk e.toNbhd ≅ Under.mk e'.toNbhd) := by
  let W : e.NbhdIndex := ⟨⊥, by rintro _ ⟨x, rfl⟩; exact isEmptyElim x, fun _ h => h.elim⟩
  let W' : e'.NbhdIndex := ⟨⊥, by rintro _ ⟨x, rfl⟩; exact isEmptyElim x, fun _ h => h.elim⟩
  obtain ⟨φ, hφ⟩ := exists_nbhd_hom_of_extends e e' W
    (@emptyEmbedding _ Y' (isEmpty_ofOpens_bot Y)) fun x => isEmptyElim x
  obtain ⟨φ', -⟩ := exists_nbhd_hom_of_extends e' e W'
    (@emptyEmbedding _ Y (isEmpty_ofOpens_bot Y')) fun x => isEmptyElim x
  exact ⟨Under.isoMk ⟨φ, φ', hom_ext_of_isEmpty _ _, hom_ext_of_isEmpty _ _⟩ hφ⟩

/-- A halation over an empty manifold has the dimension of every embedding of that manifold. -/
theorem isHalationOfDim_dim_of_isEmpty [IsEmpty X.M] {P : ProManifold} {f : ProManifold.of X ⟶ P}
    {m : ℕ} (h : ProManifold.IsHalationOfDim f m) {Y : SmoothManifoldCat}
    (e : X.InteriorEmbedding Y) : ProManifold.IsHalationOfDim f e.dim := by
  obtain ⟨Y₀, e₀, -, ⟨φ⟩⟩ := h
  obtain ⟨ψ⟩ := nonempty_iso_toNbhd_of_isEmpty e₀ e
  exact ⟨Y, e, rfl, ⟨φ ≪≫ ψ⟩⟩

/-- A halation over an empty manifold is of every dimension: the empty manifold embeds in the
Euclidean space of each dimension. -/
theorem isHalationOfDim_of_isEmpty [IsEmpty X.M] {P : ProManifold} {f : ProManifold.of X ⟶ P}
    {m : ℕ} (h : ProManifold.IsHalationOfDim f m) (n : ℕ) : ProManifold.IsHalationOfDim f n := by
  have hn := isHalationOfDim_dim_of_isEmpty h (emptyEmbedding X (euclideanSpace n))
  rwa [show (emptyEmbedding X (euclideanSpace n)).dim = n from finrank_euclideanSpace_fin] at hn

/-- The empty open subset of the line embeds in the line and in the plane. The two halations are
isomorphic, and the embeddings have dimensions `1` and `2`: for an empty manifold the dimension
of the presenting embedding is not determined by the halation. -/
theorem exists_iso_toNbhd_and_dim_ne :
    ∃ (X : SmoothManifoldCat) (e : X.InteriorEmbedding line) (e' : X.InteriorEmbedding plane),
      Nonempty (Under.mk e.toNbhd ≅ Under.mk e'.toNbhd) ∧ e.dim = 1 ∧ e'.dim = 2 := by
  have := isEmpty_ofOpens_bot line
  exact ⟨line.ofOpens ⊥, emptyEmbedding _ line, emptyEmbedding _ plane,
    nonempty_iso_toNbhd_of_isEmpty _ _, by simp [InteriorEmbedding.dim],
    by simp [InteriorEmbedding.dim]⟩

end Empty

/-! ### Manifolds and pro-manifolds -/

section Pro

theorem comp_apply_smoothManifoldCat {X Y Z : SmoothManifoldCat} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X.M) : (f ≫ g).1 x = g.1 (f.1 x) :=
  rfl

theorem not_exists_hom_line_ofOpens_bot : IsEmpty (line ⟶ line.ofOpens ⊥) :=
  ⟨fun f => (f.1 (0 : ℝ)).2⟩

theorem exists_cone_proManifold (P : ProManifold) (i j : P.Index) :
    ∃ k : P.Index, Nonempty (k ⟶ i) ∧ Nonempty (k ⟶ j) :=
  ⟨IsCofiltered.min i j, ⟨IsCofiltered.minToLeft i j⟩, ⟨IsCofiltered.minToRight i j⟩⟩

theorem constMap_id (M : SmoothManifoldCat) : constMap (𝟙 M) = 𝟙 (ProManifold.of M) := by
  apply InducedCategory.hom_ext
  apply Quiver.Hom.unop_inj
  apply colimit.hom_ext
  intro j
  erw [colimit.ι_desc]
  rfl

end Pro

/-! ### The category of manifolds -/

section Man

/-- The circle, the unit sphere of the plane. -/
abbrev circle : SmoothManifoldCat where
  E := EuclideanSpace ℝ (Fin 1)
  H := EuclideanSpace ℝ (Fin 1)
  I := 𝓡 1
  M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The closed quadrant `[0, ∞) × [0, ∞)`, a manifold with a corner. -/
abbrev quadrant : SmoothManifoldCat where
  E := EuclideanSpace ℝ (Fin 2)
  H := EuclideanQuadrant 2
  I := modelWithCornersEuclideanQuadrant 2
  M := EuclideanQuadrant 2
  t2Space := inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // ∀ i, 0 ≤ x i})
  secondCountableTopology :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // ∀ i, 0 ≤ x i})

theorem compactSpace_circle : CompactSpace circle.M :=
  inferInstanceAs (CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))

theorem not_compactSpace_plane : ¬ CompactSpace plane.M :=
  not_compactSpace_iff.mpr (inferInstanceAs (NoncompactSpace (ℝ × ℝ)))

theorem metrizableSpace_smoothManifoldCat (X : SmoothManifoldCat) : MetrizableSpace X.M :=
  haveI := X.I.locallyCompactSpace
  haveI := ChartedSpace.locallyCompactSpace X.H X.M
  Manifold.metrizableSpace X.I X.M

theorem countable_of_discreteTopology (X : SmoothManifoldCat) [DiscreteTopology X.M] :
    Countable X.M :=
  separableSpace_iff_countable.mp inferInstance

theorem isEmpty_homeomorph_of_uncountable (X : SmoothManifoldCat) (D : Type) [TopologicalSpace D]
    [DiscreteTopology D] [Uncountable D] : IsEmpty (X.M ≃ₜ D) :=
  ⟨fun h =>
    haveI : DiscreteTopology X.M := h.isEmbedding.discreteTopology
    haveI := countable_of_discreteTopology X
    not_countable (α := D) (h.symm.injective.countable)⟩

theorem finrank_eq_of_iso {X Y : SmoothManifoldCat} (e : X ≅ Y) (x : X.M) :
    finrank ℝ X.E = finrank ℝ Y.E := by
  have hf : MDifferentiable X.I Y.I e.hom.1 := e.hom.2.mdifferentiable (by simp)
  have hg : MDifferentiable Y.I X.I e.inv.1 := e.inv.2.mdifferentiable (by simp)
  have h1 : e.inv.1 ∘ e.hom.1 = id :=
    funext fun z => congrArg (fun h : X ⟶ X => h.1 z) e.hom_inv_id
  have h2 : e.hom.1 ∘ e.inv.1 = id :=
    funext fun z => congrArg (fun h : Y ⟶ Y => h.1 z) e.inv_hom_id
  have d1 : (mfderiv Y.I X.I e.inv.1 (e.hom.1 x)).comp (mfderiv X.I Y.I e.hom.1 x) =
      ContinuousLinearMap.id ℝ (TangentSpace X.I x) := by
    rw [← mfderiv_comp x (hg _) (hf x), h1, mfderiv_id]
  have d2 : (mfderiv X.I Y.I e.hom.1 (e.inv.1 (e.hom.1 x))).comp
      (mfderiv Y.I X.I e.inv.1 (e.hom.1 x)) =
      ContinuousLinearMap.id ℝ (TangentSpace Y.I (e.hom.1 x)) := by
    rw [← mfderiv_comp (e.hom.1 x) (hf _) (hg _), h2, mfderiv_id]
  refine le_antisymm ?_ ?_
  · refine LinearMap.finrank_le_finrank_of_injective
      (f := (mfderiv X.I Y.I e.hom.1 x).toLinearMap) fun u v huv => ?_
    have := congrArg (mfderiv Y.I X.I e.inv.1 (e.hom.1 x)) huv
    exact (DFunLike.congr_fun d1 u).symm.trans (this.trans (DFunLike.congr_fun d1 v))
  · refine LinearMap.finrank_le_finrank_of_injective
      (f := (mfderiv Y.I X.I e.inv.1 (e.hom.1 x)).toLinearMap) fun u v huv => ?_
    have := congrArg (mfderiv X.I Y.I e.hom.1 (e.inv.1 (e.hom.1 x))) huv
    exact (DFunLike.congr_fun d2 u).symm.trans (this.trans (DFunLike.congr_fun d2 v))

theorem exists_hom_line_iff (g : ℝ → ℝ) : (∃ f : line ⟶ line, f.1 = g) ↔ ContDiff ℝ ∞ g :=
  ⟨fun ⟨f, hf⟩ => hf ▸ f.2.contDiff, fun hg => ⟨⟨g, hg.contMDiff⟩, rfl⟩⟩

theorem not_exists_hom_line_abs : ¬ ∃ f : line ⟶ line, f.1 = fun x => |x| := fun h =>
  not_differentiableAt_abs_zero
    (((exists_hom_line_iff _).mp h).differentiable (by simp) 0)

end Man

/-! ### Pro-manifolds and their copresheaves -/

section ProChecks

/-- Two maps out of stages of a pro-manifold have the same class in its copresheaf exactly when
they agree after restriction to a common earlier stage. -/
theorem copresheaf_class_eq_iff (P : ProManifold) (T : SmoothManifoldCat) (i j : P.Index)
    (f : P.diagram.obj i ⟶ T) (g : P.diagram.obj j ⟶ T) :
    ((colimit.ι (P.diagram.op ⋙ coyoneda) (op i)).app T f : P.copresheaf.obj T) =
        (colimit.ι (P.diagram.op ⋙ coyoneda) (op j)).app T g ↔
      ∃ (k : P.Index) (a : k ⟶ i) (b : k ⟶ j), P.diagram.map a ≫ f = P.diagram.map b ≫ g := by
  have hc : IsColimit (((evaluation _ _).obj T).mapCocone
      (colimit.cocone (P.diagram.op ⋙ coyoneda))) :=
    isColimitOfPreserves _ (colimit.isColimit _)
  constructor
  · intro h
    obtain ⟨k, a, b, hk⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hc).1 h
    exact ⟨k.unop, a.unop, b.unop, hk⟩
  · rintro ⟨k, a, b, h⟩
    exact (Types.FilteredColimit.isColimit_eq_iff _ hc).2 ⟨op k, a.op, b.op, h⟩

/-- Every element of the copresheaf of a pro-manifold is the class of a map out of a stage. -/
theorem exists_copresheaf_class_eq (P : ProManifold) (T : SmoothManifoldCat)
    (s : P.copresheaf.obj T) :
    ∃ (i : P.Index) (f : P.diagram.obj i ⟶ T),
      (colimit.ι (P.diagram.op ⋙ coyoneda) (op i)).app T f = s := by
  have hc : IsColimit (((evaluation _ _).obj T).mapCocone
      (colimit.cocone (P.diagram.op ⋙ coyoneda))) :=
    isColimitOfPreserves _ (colimit.isColimit _)
  obtain ⟨i, f, hf⟩ := Types.jointly_surjective_of_isColimit hc s
  exact ⟨i.unop, f, hf⟩

/-- The copresheaf of a pro-manifold has exactly one element over the point; in particular the
empty copresheaf is not the copresheaf of a pro-manifold. -/
theorem nonempty_unique_copresheaf_obj_point (P : ProManifold) :
    Nonempty (Unique (P.copresheaf.obj point)) := by
  have hsub : ∀ (Z : SmoothManifoldCat) (f g : Z ⟶ point), f = g := fun Z f g =>
    ContMDiffMap.ext fun z => Subsingleton.elim _ _
  let i₀ : P.Index := (IsCofiltered.nonempty (C := P.Index)).some
  let f₀ : P.diagram.obj i₀ ⟶ point := ⟨fun _ => 0, contMDiff_const⟩
  refine ⟨⟨⟨(colimit.ι (P.diagram.op ⋙ coyoneda) (op i₀)).app point f₀⟩, fun s => ?_⟩⟩
  obtain ⟨j, f, rfl⟩ := exists_copresheaf_class_eq P point s
  exact (copresheaf_class_eq_iff P point j i₀ f f₀).2
    ⟨IsCofiltered.min j i₀, IsCofiltered.minToLeft j i₀, IsCofiltered.minToRight j i₀,
      hsub _ _ _⟩

/-- The map of constant pro-manifolds given by a composite is the composite of the maps. -/
theorem constMap_comp {M N P : SmoothManifoldCat} (f : M ⟶ N) (g : N ⟶ P) :
    constMap (f ≫ g) = constMap f ≫ constMap g := by
  apply InducedCategory.hom_ext
  apply Quiver.Hom.unop_inj
  apply colimit.hom_ext
  intro j
  ext T h
  exact (constMap_constGerm (f ≫ g) h).trans
    ((congrArg ((constMap f).hom.unop.app T) (constMap_constGerm g h)).trans
      (constMap_constGerm f (g ≫ h))).symm

/-- Maps between constant pro-manifolds are exactly the smooth maps, in the same direction: the
manifolds form a full subcategory of the pro-manifolds. -/
theorem constMap_bijective (M N : SmoothManifoldCat) :
    Function.Bijective (constMap : (M ⟶ N) → (ProManifold.of M ⟶ ProManifold.of N)) := by
  constructor
  · intro f f' h
    have h1 := constMap_constGerm f (𝟙 N)
    rw [h, constMap_constGerm] at h1
    exact ((Category.comp_id f).symm.trans ((constGerm_bijective M N).1 h1.symm)).trans
      (Category.comp_id f')
  · intro φ
    obtain ⟨f, hf⟩ := (constGerm_bijective M N).2 (φ.hom.unop.app N (constGerm N (𝟙 N)))
    refine ⟨f, ?_⟩
    apply InducedCategory.hom_ext
    apply Quiver.Hom.unop_inj
    apply colimit.hom_ext
    intro j
    ext T g
    have h1 : (constMap f).hom.unop.app T (constGerm N g) = constGerm M (f ≫ g) :=
      constMap_constGerm f g
    have h2 : constGerm N g = (ProManifold.of N).copresheaf.map g (constGerm N (𝟙 N)) :=
      (congrArg (constGerm N) (Category.id_comp g).symm).trans
        (NatTrans.naturality_apply
          (colimit.ι ((ProManifold.of N).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩)) g (𝟙 N))
    have e1 : φ.hom.unop.app T ((ProManifold.of N).copresheaf.map g (constGerm N (𝟙 N))) =
        (ProManifold.of M).copresheaf.map g (φ.hom.unop.app N (constGerm N (𝟙 N))) :=
      NatTrans.naturality_apply φ.hom.unop g (constGerm N (𝟙 N))
    have e2 : (ProManifold.of M).copresheaf.map g (constGerm M f) = constGerm M (f ≫ g) :=
      (NatTrans.naturality_apply
        (colimit.ι ((ProManifold.of M).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩)) g f).symm
    have h3 : φ.hom.unop.app T (constGerm N g) = constGerm M (f ≫ g) :=
      (congrArg (φ.hom.unop.app T) h2).trans
        (e1.trans ((congrArg ((ProManifold.of M).copresheaf.map g) hf.symm).trans e2))
    exact h1.trans h3.symm

/-- There is a map of pro-manifolds from the empty manifold to the point. -/
theorem nonempty_hom_ofOpens_bot_point :
    Nonempty (ProManifold.of (line.ofOpens ⊥) ⟶ ProManifold.of point) :=
  ⟨constMap ⟨fun x => x.2.elim, fun x => x.2.elim⟩⟩

/-- There is no map of pro-manifolds from the point to the empty manifold: maps of pro-manifolds
go against the maps of copresheaves. -/
theorem isEmpty_hom_point_ofOpens_bot :
    IsEmpty (ProManifold.of point ⟶ ProManifold.of (line.ofOpens ⊥)) :=
  ⟨fun φ => by
    obtain ⟨f, -⟩ := (constMap_bijective point (line.ofOpens ⊥)).2 φ
    exact (f.1 0).2⟩

/-- The whole plane, as a neighbourhood of the `x`-axis. -/
def wholePlane : xAxis.NbhdIndex :=
  ⟨⊤, fun _ _ => trivial, by simp [ModelWithCorners.interior_eq_univ]⟩

/-- The open half-plane `y < 1`, as a neighbourhood of the `x`-axis. -/
def lowerPlane : xAxis.NbhdIndex :=
  ⟨⟨{p : ℝ × ℝ | p.2 < 1}, isOpen_lt continuous_snd continuous_const⟩,
    by rintro _ ⟨x, rfl⟩; exact (zero_lt_one : (0 : ℝ) < 1),
    by simp [ModelWithCorners.interior_eq_univ]⟩

/-- A smooth function on the plane, as a smooth map from the whole plane to the line. -/
def planeFun (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) : plane.ofOpens wholePlane.1 ⟶ line :=
  ⟨fun p => φ p.1, (contMDiff_iff_contDiff.2 hφ).comp contMDiff_subtype_val⟩

/-- A smooth function on the plane that vanishes on the half-plane `y ≤ 1` and is `1` on the
half-plane `y ≥ 2`. -/
def cutoff : plane.ofOpens wholePlane.1 ⟶ line :=
  planeFun (fun p => Real.smoothTransition (p.2 - 1))
    (Real.smoothTransition.contDiff.comp (contDiff_snd.sub contDiff_const))

/-- The cut-off function is not the zero function. -/
theorem cutoff_ne_planeFun_zero : cutoff ≠ planeFun (fun _ => 0) contDiff_const := fun h => by
  have h2 := congrArg
    (fun m : plane.ofOpens wholePlane.1 ⟶ line => m.1 ⟨((0 : ℝ), (2 : ℝ)), trivial⟩) h
  have h3 : Real.smoothTransition ((2 : ℝ) - 1) = 0 := h2
  rw [Real.smoothTransition.one_of_one_le (by norm_num)] at h3
  exact one_ne_zero h3

/-- The cut-off function and the zero function have the same germ along the `x`-axis. -/
theorem germ_cutoff_eq_germ_planeFun_zero :
    germ xAxis wholePlane cutoff =
      germ xAxis wholePlane (planeFun (fun _ => 0) contDiff_const) := by
  have hle : lowerPlane ≤ wholePlane := fun _ _ => trivial
  refine (germ_eq_germ_iff xAxis _ _).2
    ⟨lowerPlane, homOfLE hle, homOfLE hle,
      ContMDiffMap.ext fun (w : (lowerPlane.1 : Opens (ℝ × ℝ))) => ?_⟩
  have hw : (w : ℝ × ℝ).2 < 1 := w.2
  show Real.smoothTransition ((w : ℝ × ℝ).2 - 1) = 0
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The constant functions `0` and `1` have different germs along the `x`-axis. -/
theorem germ_planeFun_zero_ne_germ_planeFun_one :
    germ xAxis wholePlane (planeFun (fun _ => 0) contDiff_const) ≠
      germ xAxis wholePlane (planeFun (fun _ => 1) contDiff_const) := fun h => by
  obtain ⟨W, a, b, hW⟩ := (germ_eq_germ_iff xAxis _ _).1 h
  have h0 := congrArg (fun m : plane.ofOpens W.1 ⟶ line =>
    m.1 ⟨xAxis.toFun 0, W.2.1 ⟨0, rfl⟩⟩) hW
  exact zero_ne_one (α := ℝ) h0

/-- The pro-manifold of neighbourhoods of the `x`-axis is not a manifold: its copresheaf is not
corepresentable. A corepresenting germ `g`, defined near the axis with values in `Z`, would have
a left inverse `f₀` near the axis, and then the smooth function `z ↦ χ((f₀ z).2 - ε/2)` on `Z`,
with `χ` the smooth transition, vanishes on `g` of a neighbourhood of the axis without
vanishing at `g (0, ε)`. -/
theorem not_exists_copresheaf_iso_coyoneda :
    ¬ ∃ Z : SmoothManifoldCat, Nonempty (xAxis.nbhd.copresheaf ≅ coyoneda.obj (op Z)) := by
  rintro ⟨Z, ⟨θ⟩⟩
  obtain ⟨U, g, hg⟩ := exists_germ_eq xAxis (θ.inv.app Z (𝟙 Z))
  have nat : ∀ (T : SmoothManifoldCat) (f : Z ⟶ T), θ.inv.app T f = germ xAxis U (g ≫ f) :=
    fun T f => by
      have h1 := NatTrans.naturality_apply θ.inv f (𝟙 Z)
      rw [← hg] at h1
      have h2 : (coyoneda.obj (op Z)).map f (𝟙 Z) = f := Category.id_comp f
      rw [h2] at h1
      exact h1.trans (NatTrans.naturality_apply
        (colimit.ι (xAxis.nbhd.diagram.op ⋙ coyoneda) (op U)) f g).symm
  have inj : ∀ T, Function.Injective (θ.inv.app T) := fun T a b hab => by
    have := congrArg (θ.hom.app T) hab
    simpa using this
  obtain ⟨f₀, hf₀⟩ : ∃ f₀, θ.inv.app (plane.ofOpens wholePlane.1) f₀ =
      germ xAxis wholePlane (𝟙 (plane.ofOpens wholePlane.1)) :=
    ⟨θ.hom.app _ (germ xAxis wholePlane (𝟙 (plane.ofOpens wholePlane.1))), by simp⟩
  rw [nat] at hf₀
  obtain ⟨W, a, b, hW⟩ := (germ_eq_germ_iff xAxis _ _).1 hf₀
  have hWU : W ≤ U := leOfHom a
  have hW' : ∀ w : W.1, ((f₀.1 (g.1 ⟨w, hWU w.2⟩) : (wholePlane.1 : Opens (ℝ × ℝ))) : ℝ × ℝ) = w :=
    fun w => congrArg (fun m : plane.ofOpens W.1 ⟶ plane.ofOpens wholePlane.1 =>
      ((m.1 w : (wholePlane.1 : Opens (ℝ × ℝ))) : ℝ × ℝ)) hW
  obtain ⟨ε, hε, hεW⟩ : ∃ ε > 0, ((0 : ℝ), ε) ∈ W.1 := by
    have hS : IsOpen ((fun t : ℝ => ((0 : ℝ), t)) ⁻¹' (W.1 : Set (ℝ × ℝ))) :=
      W.1.isOpen.preimage (continuous_const.prodMk continuous_id)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hS 0 (W.2.1 ⟨0, rfl⟩)
    refine ⟨δ / 2, by positivity, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  let f₁ : Z ⟶ line :=
    ⟨fun z => Real.smoothTransition (((f₀.1 z : (wholePlane.1 : Opens (ℝ × ℝ))) : ℝ × ℝ).2 - ε / 2),
      (contMDiff_iff_contDiff.2 (Real.smoothTransition.contDiff.comp
        (contDiff_snd.sub contDiff_const))).comp (contMDiff_subtype_val.comp f₀.2)⟩
  let f₂ : Z ⟶ line := ⟨fun _ => (0 : ℝ), contMDiff_const⟩
  let W₁ : xAxis.NbhdIndex :=
    ⟨W.1 ⊓ ⟨{p : ℝ × ℝ | p.2 < ε / 2}, isOpen_lt continuous_snd continuous_const⟩,
      fun p hp => ⟨W.2.1 hp, by obtain ⟨x, rfl⟩ := hp; exact half_pos hε⟩,
      fun p hp => W.2.2 hp.1⟩
  have hW₁ : W₁ ≤ U := fun p hp => hWU hp.1
  have key : germ xAxis U (g ≫ f₁) = germ xAxis U (g ≫ f₂) := by
    refine (germ_eq_germ_iff xAxis _ _).2 ⟨W₁, homOfLE hW₁, homOfLE hW₁,
      ContMDiffMap.ext fun (w : (W₁.1 : Opens (ℝ × ℝ))) => ?_⟩
    have h1 := hW' ⟨w.1, w.2.1⟩
    have h2 : (w : ℝ × ℝ).2 < ε / 2 := w.2.2
    show Real.smoothTransition (((f₀.1 (g.1 ⟨w, hWU w.2.1⟩) :
      (wholePlane.1 : Opens (ℝ × ℝ))) : ℝ × ℝ).2 - ε / 2) = 0
    rw [h1]
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hf : f₁ = f₂ := inj line (by rw [nat, nat, key])
  have h3 := congrArg (fun m : Z ⟶ line => m.1 (g.1 ⟨((0 : ℝ), ε), hWU hεW⟩)) hf
  have h4 : Real.smoothTransition (((f₀.1 (g.1 ⟨((0 : ℝ), ε), hWU hεW⟩) :
      (wholePlane.1 : Opens (ℝ × ℝ))) : ℝ × ℝ).2 - ε / 2) = 0 := h3
  rw [hW' ⟨((0 : ℝ), ε), hεW⟩] at h4
  have h5 : 0 < Real.smoothTransition (ε - ε / 2) :=
    Real.smoothTransition.pos_of_pos (by linarith)
  exact h5.ne' h4

end ProChecks

/-! ### Isotopies of framings -/

section Isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {D : ℕ}

/-- The constant isotopy of a framing. -/
def isotopyRefl (φ : DFraming I M D) : DFraming.Isotopy φ φ where
  toFun _ := φ
  continuous_toFun := φ.toFraming.continuous_toTrivialization.comp continuous_snd
  toFun_zero := rfl
  toFun_one := rfl

/-- An isotopy of framings run backwards. -/
def isotopySymm {φ ψ : DFraming I M D} (K : DFraming.Isotopy φ ψ) : DFraming.Isotopy ψ φ where
  toFun t := K.toFun (unitInterval.symm t)
  continuous_toFun := K.continuous_toFun.comp (unitInterval.continuous_symm.prodMap continuous_id)
  toFun_zero := by rw [unitInterval.symm_zero, K.toFun_one]
  toFun_one := by rw [unitInterval.symm_one, K.toFun_zero]

/-- An isotopy that does not move joins a framing to itself only. -/
theorem eq_of_isotopy_of_const {φ ψ : DFraming I M D} (K : DFraming.Isotopy φ ψ)
    (h : ∀ s t, K.toFun s = K.toFun t) : φ = ψ :=
  K.toFun_zero.symm.trans ((h 0 1).trans K.toFun_one)

/-- Along an isotopy the image of each vector moves continuously. -/
theorem continuous_isotopy_apply {φ ψ : DFraming I M D} (K : DFraming.Isotopy φ ψ)
    (p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
      (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I)) :
    Continuous fun t => (K.toFun t).toFraming.toTrivialization p :=
  K.continuous_toFun.comp (Continuous.prodMk_left p)

/-- There is an isotopy between two framings exactly when their trivializations are homotopic. -/
theorem nonempty_isotopy_iff_homotopic (φ ψ : DFraming I M D) :
    Nonempty (DFraming.Isotopy φ ψ) ↔
      (Bundle.Framing.Homotopic ℝ _ _).r φ.toFraming ψ.toFraming := by
  constructor
  · rintro ⟨K⟩
    exact ⟨fun t => (K.toFun t).toFraming, congrArg DFraming.toFraming K.toFun_zero,
      congrArg DFraming.toFraming K.toFun_one, K.continuous_toFun⟩
  · rintro ⟨K, h0, h1, hK⟩
    refine ⟨⟨fun t => ⟨φ.finrank_le, K t⟩, hK, ?_, ?_⟩⟩
    · show DFraming.mk φ.finrank_le (K 0) = φ
      rw [h0]
    · show DFraming.mk φ.finrank_le (K 1) = ψ
      rw [h1]

/-- Two isotopies, one after the other, give an isotopy. -/
theorem nonempty_isotopy_trans {φ ψ χ : DFraming I M D} (K : DFraming.Isotopy φ ψ)
    (L : DFraming.Isotopy ψ χ) : Nonempty (DFraming.Isotopy φ χ) :=
  (nonempty_isotopy_iff_homotopic φ χ).2 ((Bundle.Framing.Homotopic ℝ _ _).trans
    ((nonempty_isotopy_iff_homotopic φ ψ).1 ⟨K⟩) ((nonempty_isotopy_iff_homotopic ψ χ).1 ⟨L⟩))

end Isotopy

/-! ### Isotopies of framings of the line -/

section LineFraming

open Bundle

/-- The fibre `ℝ^(1 - 1) × ℝ` of the stabilised tangent bundle of the line. -/
abbrev LineFibre : Type :=
  EuclideanSpace ℝ (Fin (1 - finrank ℝ ℝ)) × ℝ

/-- The standard `1`-framing of the real line: the product of the identity of the trivial bundle
and of the trivialization of the tangent bundle in the chart of the line. -/
def lineFraming : DFraming 𝓘(ℝ, ℝ) ℝ 1 where
  finrank_le := by simp
  toFraming :=
    { toTrivialization :=
        (Bundle.Trivial.trivialization ℝ (EuclideanSpace ℝ (Fin (1 - finrank ℝ ℝ)))).prod
          (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) (0 : ℝ))
      baseSet_eq_univ := by
        rw [Trivialization.prod_baseSet, TangentBundle.trivializationAt_baseSet, chartAt_self_eq]
        exact Set.inter_self _
      isLinear := inferInstance }

/-- The standard framing of the line sends the tangent vector `v` at `x` to `v`. -/
theorem lineFraming_apply (x : ℝ) (w : LineFibre) :
    lineFraming.toFraming.toTrivialization ⟨x, w⟩ = (x, w) := by
  simp [lineFraming, Bundle.Trivialization.prod, Bundle.Trivialization.Prod.toFun']

/-- The standard framing of the line multiplied by the number `c ≠ 0`. -/
def scaledLineFraming (c : ℝ) (hc : c ≠ 0) : DFraming 𝓘(ℝ, ℝ) ℝ 1 where
  finrank_le := by simp
  toFraming :=
    { toTrivialization :=
        lineFraming.toFraming.toTrivialization.transFiberHomeomorph
          (Homeomorph.smulOfNeZero c hc : LineFibre ≃ₜ LineFibre)
      baseSet_eq_univ := lineFraming.toFraming.baseSet_eq_univ
      isLinear := ⟨fun b hb =>
        { map_add := fun v w => by
            have h := (lineFraming.toFraming.isLinear.linear b hb).map_add v w
            simp only [Trivialization.transFiberHomeomorph_apply, Homeomorph.smulOfNeZero_apply]
              at h ⊢
            rw [h, smul_add]
          map_smul := fun a v => by
            have h := (lineFraming.toFraming.isLinear.linear b hb).map_smul a v
            simp only [Trivialization.transFiberHomeomorph_apply, Homeomorph.smulOfNeZero_apply]
              at h ⊢
            rw [h, smul_comm] }⟩ }

/-- The multiple by `c` of the standard framing sends the tangent vector `v` at `x` to `c v`. -/
theorem scaledLineFraming_apply (c : ℝ) (hc : c ≠ 0) (x : ℝ) (w : LineFibre) :
    (scaledLineFraming c hc).toFraming.toTrivialization ⟨x, w⟩ = (x, c • w) := by
  show ((lineFraming.toFraming.toTrivialization ⟨x, w⟩).1,
    c • (lineFraming.toFraming.toTrivialization ⟨x, w⟩).2) = (x, c • w)
  rw [lineFraming_apply]

/-- Different multiples of the standard framing of the line are different framings. -/
theorem scaledLineFraming_injective {c c' : ℝ} {hc : c ≠ 0} {hc' : c' ≠ 0}
    (h : scaledLineFraming c hc = scaledLineFraming c' hc') : c = c' := by
  have h₁ := scaledLineFraming_apply c hc 0 (0, 1)
  rw [h, scaledLineFraming_apply] at h₁
  simpa using congrArg (fun q : ℝ × LineFibre => q.2.2) h₁.symm

/-- An isotopy that moves: the multiples by `1 + t` of the standard framing of the line, from
the standard framing to its double. -/
def lineIsotopy :
    DFraming.Isotopy (scaledLineFraming 1 one_ne_zero) (scaledLineFraming 2 two_ne_zero) where
  toFun t := scaledLineFraming (1 + (t : ℝ)) (by have := t.2.1; positivity)
  continuous_toFun := by
    have hp := lineFraming.toFraming.continuous_toTrivialization.comp
      (continuous_snd (X := unitInterval))
    exact (continuous_fst.comp hp).prodMk
      ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_snd.comp hp))
  toFun_zero := by simp
  toFun_one := by norm_num

/-- The isotopy from the standard framing of the line to its double passes at time `t` through
the multiple by `1 + t`, and it does move: its two ends are different framings. -/
theorem lineIsotopy_apply (t : unitInterval) (x : ℝ) (w : LineFibre) :
    (lineIsotopy.toFun t).toFraming.toTrivialization ⟨x, w⟩ = (x, (1 + (t : ℝ)) • w) :=
  scaledLineFraming_apply _ _ x w

theorem lineIsotopy_zero_ne_one : lineIsotopy.toFun 0 ≠ lineIsotopy.toFun 1 := fun h => by
  rw [lineIsotopy.toFun_zero, lineIsotopy.toFun_one] at h
  have := scaledLineFraming_injective h
  norm_num at this

/-- There is no isotopy from the standard framing of the line to its opposite: the image of the
unit tangent vector at the origin would move continuously from `1` to `-1` without passing
through `0`. -/
theorem isEmpty_isotopy_scaledLineFraming_neg_one :
    IsEmpty (DFraming.Isotopy (scaledLineFraming 1 one_ne_zero)
      (scaledLineFraming (-1) (neg_ne_zero.2 one_ne_zero))) := by
  refine ⟨fun K => ?_⟩
  let u : LineFibre := (0, 1)
  let f : unitInterval → ℝ := fun t => ((K.toFun t).toFraming.toTrivialization ⟨0, u⟩).2.2
  have hf : Continuous f :=
    continuous_snd.comp (continuous_snd.comp (continuous_isotopy_apply K ⟨0, u⟩))
  have f0 : f 0 = 1 := by
    show ((K.toFun 0).toFraming.toTrivialization ⟨0, u⟩).2.2 = 1
    rw [K.toFun_zero, scaledLineFraming_apply]
    simp [u]
  have f1 : f 1 = -1 := by
    show ((K.toFun 1).toFraming.toTrivialization ⟨0, u⟩).2.2 = -1
    rw [K.toFun_one, scaledLineFraming_apply]
    simp [u]
  obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hf (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) by
    rw [f0, f1]
    constructor <;> norm_num)
  have hb : (0 : ℝ) ∈ (K.toFun t).toFraming.toTrivialization.baseSet := by
    rw [(K.toFun t).toFraming.baseSet_eq_univ]
    exact Set.mem_univ _
  have := (K.toFun t).toFraming.isLinear
  have hι : IsEmpty (Fin (1 - finrank ℝ ℝ)) := by
    rw [finrank_self]
    exact Fin.isEmpty
  have h2 : (K.toFun t).toFraming.toTrivialization.linearEquivAt ℝ 0 hb u = 0 := by
    refine Prod.ext ?_ ht
    exact (WithLp.equiv 2 _).injective (funext fun i => isEmptyElim i)
  have h3 : u = 0 := (LinearEquiv.map_eq_zero_iff _).1 h2
  exact one_ne_zero (congrArg Prod.snd h3)

end LineFraming

/-! ### Isotopies of framings of the plane -/

section PlaneFraming

open Bundle Real

/-- The fibre `ℝ^(2 - 2) × ℝ²` of the `2`-stabilised tangent bundle of the plane. -/
abbrev PlaneFibre : Type :=
  EuclideanSpace ℝ (Fin (2 - finrank ℝ (ℝ × ℝ))) × (ℝ × ℝ)

/-- The standard `2`-framing of the plane followed by a linear automorphism of the fibre. -/
def planeFraming (L : PlaneFibre ≃L[ℝ] PlaneFibre) : DFraming 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 2 where
  finrank_le := by simp
  toFraming :=
    { toTrivialization :=
        ((Bundle.Trivial.trivialization (ℝ × ℝ)
          (EuclideanSpace ℝ (Fin (2 - finrank ℝ (ℝ × ℝ))))).prod
          (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ))
            (0 : ℝ × ℝ))).transFiberHomeomorph (L.toHomeomorph : PlaneFibre ≃ₜ PlaneFibre)
      baseSet_eq_univ := by
        show (Trivialization.prod _ _).baseSet = _
        rw [Trivialization.prod_baseSet, TangentBundle.trivializationAt_baseSet, chartAt_self_eq]
        exact Set.inter_self _
      isLinear := ⟨fun b hb =>
        { map_add := fun v w => by
            have h := ((Bundle.Trivial.trivialization (ℝ × ℝ)
              (EuclideanSpace ℝ (Fin (2 - finrank ℝ (ℝ × ℝ))))).prod
              (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) (0 : ℝ × ℝ))).linear ℝ hb
            exact (congrArg L (h.map_add v w)).trans (map_add L _ _)
          map_smul := fun a v => by
            have h := ((Bundle.Trivial.trivialization (ℝ × ℝ)
              (EuclideanSpace ℝ (Fin (2 - finrank ℝ (ℝ × ℝ))))).prod
              (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) (0 : ℝ × ℝ))).linear ℝ hb
            exact (congrArg L (h.map_smul a v)).trans (map_smul L _ _) }⟩ }

/-- A framing of the plane given by `L` sends a vector `w` at `x` to `L w` at `x`. -/
theorem planeFraming_apply (L : PlaneFibre ≃L[ℝ] PlaneFibre) (x : ℝ × ℝ) (w : PlaneFibre) :
    (planeFraming L).toFraming.toTrivialization ⟨x, w⟩ = (x, L w) := by
  simp [planeFraming, Bundle.Trivialization.prod, Bundle.Trivialization.Prod.toFun']

/-- The rotation of the plane by the angle `θ`. -/
def planeRotation (θ : ℝ) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (cos θ * p.1 - sin θ * p.2, sin θ * p.1 + cos θ * p.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' a p := by ext <;> simp <;> ring
  invFun p := (cos θ * p.1 + sin θ * p.2, -sin θ * p.1 + cos θ * p.2)
  left_inv p := by
    have h := cos_sq_add_sin_sq θ
    ext <;> simp
    · linear_combination p.1 * h
    · linear_combination p.2 * h
  right_inv p := by
    have h := cos_sq_add_sin_sq θ
    ext <;> simp
    · linear_combination p.1 * h
    · linear_combination p.2 * h

/-- The standard framing of the plane rotated by the angle `θ`. -/
def rotatedPlaneFraming (θ : ℝ) : DFraming 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 2 :=
  planeFraming ((ContinuousLinearEquiv.refl ℝ _).prodCongr
    (planeRotation θ).toContinuousLinearEquiv)

/-- The rotated framing of the plane rotates every tangent vector. -/
theorem rotatedPlaneFraming_apply (θ : ℝ) (x : ℝ × ℝ) (w : PlaneFibre) :
    (rotatedPlaneFraming θ).toFraming.toTrivialization ⟨x, w⟩ =
      (x, (w.1, (cos θ * w.2.1 - sin θ * w.2.2, sin θ * w.2.1 + cos θ * w.2.2))) := by
  rw [rotatedPlaneFraming, planeFraming_apply]
  rfl

/-- An isotopy of framings of a surface: rotating by `π t` joins the standard framing of the
plane to its opposite, which on the line is not isotopic to the standard one. -/
def planeIsotopy : DFraming.Isotopy (rotatedPlaneFraming 0) (rotatedPlaneFraming π) where
  toFun t := rotatedPlaneFraming (π * t)
  continuous_toFun := by
    have hp : Continuous fun p : unitInterval × Bundle.TotalSpace PlaneFibre
        (Bundle.Trivial (ℝ × ℝ) (EuclideanSpace ℝ (Fin (2 - finrank ℝ (ℝ × ℝ)))) ×ᵇ
          TangentSpace 𝓘(ℝ, ℝ × ℝ)) =>
        (rotatedPlaneFraming 0).toFraming.toTrivialization p.2 :=
      (rotatedPlaneFraming 0).toFraming.continuous_toTrivialization.comp continuous_snd
    have hc : Continuous fun q : unitInterval × ((ℝ × ℝ) × PlaneFibre) =>
        (q.2.1, (q.2.2.1, (cos (π * q.1) * q.2.2.2.1 - sin (π * q.1) * q.2.2.2.2,
          sin (π * q.1) * q.2.2.2.1 + cos (π * q.1) * q.2.2.2.2))) := by
      fun_prop
    refine (hc.comp (continuous_fst.prodMk hp)).congr fun p => ?_
    obtain ⟨t, x, w⟩ := p
    have h0 := rotatedPlaneFraming_apply 0 x w
    refine Eq.trans ?_ (rotatedPlaneFraming_apply (π * t) x w).symm
    simp only [Function.comp_apply]
    erw [h0]
    simp
  toFun_zero := by simp
  toFun_one := by simp

/-- The two ends of the isotopy of the plane are the standard framing and its opposite: they
differ, and no stabilisation enters, the plane having dimension `2`. -/
theorem planeIsotopy_ends (x v : ℝ × ℝ) :
    ((planeIsotopy.toFun 0).toFraming.toTrivialization ⟨x, (0, v)⟩).2.2 = v ∧
      ((planeIsotopy.toFun 1).toFraming.toTrivialization ⟨x, (0, v)⟩).2.2 = -v ∧
      2 - finrank ℝ (ℝ × ℝ) = 0 := by
  rw [planeIsotopy.toFun_zero, planeIsotopy.toFun_one]
  refine ⟨?_, ?_, by simp⟩
  · erw [rotatedPlaneFraming_apply]
    simp
  · erw [rotatedPlaneFraming_apply]
    simp
    rfl

end PlaneFraming

/-! ### Coorientations and codimension do not depend on the presentation -/

section Independence

variable {X Y Y' : SmoothManifoldCat} {P : ProManifold}

/-- For nonempty `X`, two embeddings presenting isomorphic halations over `X` have one
codimension. -/
theorem codim_eq_of_iso [Nonempty X.M] (e : X.InteriorEmbedding Y) (e' : X.InteriorEmbedding Y')
    (χ : Under.mk e.toNbhd ≅ Under.mk e'.toNbhd) : e.codim = e'.codim :=
  congrArg (· - finrank ℝ X.E) (dim_eq_of_iso e e' χ)

/-- For nonempty `X`, every presentation of a halation of dimension `n` has codimension
`n - dim X`: the codimension is that of the halation. -/
theorem codim_eq_of_isHalationOfDim [Nonempty X.M] {f : ProManifold.of X ⟶ P} {n : ℕ}
    (hf : ProManifold.IsHalationOfDim f n) (e : X.InteriorEmbedding Y)
    (φ : Under.mk f ≅ Under.mk e.toNbhd) : e.codim = n - finrank ℝ X.E :=
  congrArg (· - finrank ℝ X.E) (isHalationOfDim_unique f ⟨Y, e, rfl, ⟨φ⟩⟩ hf)

end Independence

/-! ### The halations and 2-haloes of the source are classes of presentations -/

section Presentations

variable {X : SmoothManifoldCat} {n : ℕ}

/-- The isomorphism `χ` over `X` of the pro-manifolds of two cooriented halations *carries* the
first coorientation to the second: a smooth map between neighbourhoods that induces `χ` does. -/
def CarriesAlong (h h' : CoorientedHalation X n)
    (χ : Under.mk h.emb.toNbhd ≅ Under.mk h'.emb.toNbhd) : Prop :=
  ∃ (U : h.emb.NbhdIndex) (g : h.Y.ofOpens U.1 ⟶ h'.Y), h.emb.IsInducedBy h'.emb χ.hom.right U g ∧
    h.emb.CarriesCoorientation h'.emb U g h.coorientation h'.coorientation

/-- The identity carries a coorientation to itself. -/
theorem carriesAlong_refl (h : CoorientedHalation X n) : CarriesAlong h h (Iso.refl _) :=
  ⟨h.emb.interiorNbhd, h.Y.inclusion h.emb.interiorNbhd.1, InteriorEmbedding.isInducedBy_id,
    (InteriorEmbedding.carriesCoorientation_iff_eq
      (fun x => InteriorEmbedding.isInducedBy_id.mfderiv_eq_id x) _ _).2 rfl⟩

/-- The inverse isomorphism carries the second coorientation to the first. -/
theorem CarriesAlong.symm {h h' : CoorientedHalation X n}
    {χ : Under.mk h.emb.toNbhd ≅ Under.mk h'.emb.toNbhd} (hχ : CarriesAlong h h' χ) :
    CarriesAlong h' h χ.symm := by
  obtain ⟨U, g, hI, hC⟩ := hχ
  obtain ⟨-, U', g', hI', -, h₂⟩ := InteriorEmbedding.exists_inverse_of_iso χ hI
  exact ⟨U', g', hI', hC.symm h₂⟩

/-- Isomorphisms that carry coorientations compose. -/
theorem CarriesAlong.trans {h h' h'' : CoorientedHalation X n}
    {χ : Under.mk h.emb.toNbhd ≅ Under.mk h'.emb.toNbhd}
    {χ' : Under.mk h'.emb.toNbhd ≅ Under.mk h''.emb.toNbhd} (hχ : CarriesAlong h h' χ)
    (hχ' : CarriesAlong h' h'' χ') : CarriesAlong h h'' (χ ≪≫ χ') := by
  obtain ⟨U, g, hI, hC⟩ := hχ
  obtain ⟨U', g', hI', hC'⟩ := hχ'
  obtain ⟨hg, U₀, g₀, -, h₁, h₂⟩ := InteriorEmbedding.exists_inverse_of_iso χ hI
  obtain ⟨W, m, hm, hder⟩ := hI.exists_comp hI' hg
  exact ⟨W, m, hm, hC.trans hC' hder
    (fun x => InteriorEmbedding.mfderiv_comp_mfderiv_emb g hg x) h₁ h₂⟩

/-- Two presentations *present isomorphic cooriented halations*: an isomorphism over `X` of the
two inclusions of pro-manifolds `X ⊆ X̂` carries the first coorientation to the second. -/
def PresentSame (h h' : CoorientedHalation X n) : Prop :=
  ∃ χ, CarriesAlong h h' χ

/-- Presenting isomorphic cooriented halations is an equivalence relation: the cooriented
halations over `X`, up to isomorphism, are its classes. -/
theorem presentSame_equivalence : Equivalence (PresentSame (X := X) (n := n)) :=
  ⟨fun h => ⟨_, carriesAlong_refl h⟩, fun ⟨_, h⟩ => ⟨_, h.symm⟩,
    fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.trans h'⟩⟩

/-- The number `1` in the real line, as an embedding of the point. -/
def atOne : point.InteriorEmbedding line where
  toFun _ := 1
  isSmoothEmbedding := by
    refine ⟨⟨ℝ, inferInstance, inferInstance, fun x => ?_⟩, IsEmbedding.of_subsingleton _⟩
    refine IsImmersionAtOfComplement.mk_of_charts
      (LinearEquiv.ofFinrankEq (EuclideanSpace ℝ (Fin 0) × ℝ) ℝ (by simp)).toContinuousLinearEquiv
      (chartAt _ x) ((Homeomorph.subRight (1 : ℝ)).toOpenPartialHomeomorph) (mem_chart_source _ x)
      trivial (IsManifold.chart_mem_maximalAtlas x)
      (StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ (mem_groupoid_of_pregroupoid.2
        ⟨?_, ?_⟩)) (by simp) fun u _ => ?_
    · exact (contDiff_id.sub contDiff_const).contDiffOn
    · exact (contDiff_id.add contDiff_const).contDiffOn
    · obtain rfl : u = 0 := Subsingleton.elim _ _
      simp [chartAt_self_eq, Prod.mk_zero_zero]
  range_subset_interior := by simp [ModelWithCorners.interior_eq_univ]

/-- The translation `t ↦ t + 1` of the line gives an isomorphism over the point of the halation
of the point at `0` with its halation at `1`. -/
theorem nonempty_iso_origin_atOne :
    Nonempty (Under.mk origin.toNbhd ≅ Under.mk atOne.toNbhd) := by
  let V : atOne.NbhdIndex := ⟨⊤, by simp, by simp [ModelWithCorners.interior_eq_univ]⟩
  have hg : ContMDiff line.I line.I ∞ (fun y : (originTop.1 : Opens ℝ) => (y : ℝ) + 1) :=
    (show ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => t + 1) from
      (contDiff_id.add contDiff_const).contMDiff).comp contMDiff_subtype_val
  have hh : ContMDiff line.I line.I ∞ (fun y : (V.1 : Opens ℝ) => (y : ℝ) - 1) :=
    (show ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => t - 1) from
      (contDiff_id.sub contDiff_const).contMDiff).comp contMDiff_subtype_val
  refine ⟨Under.isoMk ⟨germMap origin atOne originTop _ hg fun _ => zero_add 1,
    germMap atOne origin V _ hh fun _ => sub_self 1, ?_, ?_⟩ (toNbhd_germMap _ _ _ _ _ _)⟩
  · exact (germMap_comp_germMap_eq_id_iff _ _ _ _ _ _ _ _ _ _).2
      ⟨originTop, fun y _ => ⟨trivial, trivial, add_sub_cancel_right y 1⟩⟩
  · exact (germMap_comp_germMap_eq_id_iff _ _ _ _ _ _ _ _ _ _).2
      ⟨V, fun y _ => ⟨trivial, trivial, sub_add_cancel y 1⟩⟩

/-- Isomorphic cooriented halations with different presentations: the point at `0` and the point
at `1` of the line. -/
theorem exists_presentSame_and_ne :
    ∃ h h' : CoorientedHalation point 1, PresentSame h h' ∧ h ≠ h' := by
  obtain ⟨c, -, -⟩ := exists_coorientation_origin_ne
  obtain ⟨χ⟩ := nonempty_iso_origin_atOne
  obtain ⟨Φ, hΦ⟩ := InteriorEmbedding.exists_equiv_carriesCoorientation χ
  obtain ⟨U, g, hg⟩ := InteriorEmbedding.exists_isInducedBy (e := origin) (e' := atOne) χ.hom.right
  refine ⟨⟨line, origin, dim_origin, c⟩, ⟨line, atOne, dim_origin, Φ c⟩,
    ⟨χ, U, g, hg, (hΦ U g hg c (Φ c)).2 rfl⟩, fun h => ?_⟩
  have h₁ := congrFun (congrArg InteriorEmbedding.toFun
    (eq_of_heq (CoorientedHalation.mk.inj h).2.1)) (0 : EuclideanSpace ℝ (Fin 0))
  exact zero_ne_one (α := ℝ) h₁

/-- Two 2-haloes given by presentations *are isomorphic*: isomorphisms over `X` of their halations
carry the coorientations and commute with the inclusions `X̂₁ ⊆ X̂₂`, the maps of pro-manifolds that
the embeddings of the presentations induce. -/
def IsIsomorphicHalo : X.TwoHalo → X.TwoHalo → Prop
  | .ofLt _ h₁ h₂ U i _, .ofLt _ h₁' h₂' U' i' _ =>
    ∃ χ₁ χ₂, CarriesAlong h₁ h₁' χ₁ ∧ CarriesAlong h₂ h₂' χ₂ ∧ ∃ ψ ψ',
      h₁.emb.IsInducedBy h₂.emb ψ U i.toHom ∧ h₁'.emb.IsInducedBy h₂'.emb ψ' U' i'.toHom ∧
        ψ ≫ χ₂.hom.right = χ₁.hom.right ≫ ψ'
  | .ofEq _ h, .ofEq _ h' => PresentSame h h'
  | _, _ => False

/-- Being isomorphic is an equivalence relation on the presented 2-haloes over `X`: the 2-haloes
of the source, up to isomorphism, are its classes. -/
theorem isIsomorphicHalo_equivalence : Equivalence (IsIsomorphicHalo (X := X)) where
  refl t := by
    rcases t with ⟨-, h₁, h₂, U, i, hi⟩ | ⟨-, h⟩
    · obtain ⟨ψ, -, hψ⟩ := InteriorEmbedding.exists_hom_isInducedBy h₁.emb h₂.emb U i.toHom hi
      exact ⟨_, _, carriesAlong_refl h₁, carriesAlong_refl h₂, ψ, ψ, hψ, hψ,
        (Category.comp_id _).trans (Category.id_comp _).symm⟩
    · exact presentSame_equivalence.refl h
  symm {t t'} h := by
    rcases t with ⟨hX, h₁, h₂, U, i, hi⟩ | ⟨hX, h₂⟩ <;>
      rcases t' with ⟨hX', h₁', h₂', U', i', hi'⟩ | ⟨hX', h₂'⟩
    · obtain ⟨χ₁, χ₂, hc₁, hc₂, ψ, ψ', hψ, hψ', hw⟩ := h
      refine ⟨_, _, hc₁.symm, hc₂.symm, ψ', ψ, hψ', hψ, ?_⟩
      have e₁ : χ₁.inv.right ≫ χ₁.hom.right = 𝟙 _ := congrArg CommaMorphism.right χ₁.inv_hom_id
      have e₂ : χ₂.hom.right ≫ χ₂.inv.right = 𝟙 _ := congrArg CommaMorphism.right χ₂.hom_inv_id
      calc ψ' ≫ χ₂.inv.right = (χ₁.inv.right ≫ χ₁.hom.right) ≫ ψ' ≫ χ₂.inv.right := by
            rw [e₁]; exact (Category.id_comp _).symm
        _ = χ₁.inv.right ≫ (χ₁.hom.right ≫ ψ') ≫ χ₂.inv.right := by simp only [Category.assoc]
        _ = χ₁.inv.right ≫ ψ ≫ χ₂.hom.right ≫ χ₂.inv.right := by
            rw [← hw]; simp only [Category.assoc]
        _ = χ₁.inv.right ≫ ψ := by rw [e₂]; exact congrArg _ (Category.comp_id _)
    · exact h
    · exact h
    · exact presentSame_equivalence.symm h
  trans {t t' t''} h h' := by
    rcases t with ⟨hX, h₁, h₂, U, i, hi⟩ | ⟨hX, h₂⟩ <;>
      rcases t' with ⟨hX', h₁', h₂', U', i', hi'⟩ | ⟨hX', h₂'⟩ <;>
        rcases t'' with ⟨hX'', h₁'', h₂'', U'', i'', hi''⟩ | ⟨hX'', h₂''⟩
    · obtain ⟨χ₁, χ₂, hc₁, hc₂, ψ, ψ', hψ, hψ', hw⟩ := h
      obtain ⟨χ₁', χ₂', hc₁', hc₂', φ', φ'', hφ', hφ'', hw'⟩ := h'
      obtain rfl : ψ' = φ' := hψ'.hom_ext hφ'
      refine ⟨_, _, hc₁.trans hc₁', hc₂.trans hc₂', ψ, φ'', hψ, hφ'', ?_⟩
      change ψ ≫ χ₂.hom.right ≫ χ₂'.hom.right = (χ₁.hom.right ≫ χ₁'.hom.right) ≫ φ''
      rw [← Category.assoc, hw, Category.assoc, hw', Category.assoc]
    all_goals first | exact h.elim | exact h'.elim | exact presentSame_equivalence.trans h h'

/-- The open interval `(-1, 1)`, as a neighbourhood of the origin of the line. -/
def originNear : origin.NbhdIndex :=
  ⟨⟨Set.Ioo (-1) 1, isOpen_Ioo⟩, by rintro _ ⟨x, rfl⟩; exact ⟨neg_one_lt_zero, one_pos⟩,
    by simp [ModelWithCorners.interior_eq_univ]⟩

/-- Isomorphic 2-haloes with different presentations: over the point, the inclusion of the germ of
the line in that of the plane is given on the whole line in one and on `(-1, 1)` in the other. -/
theorem exists_isIsomorphicHalo_and_ne :
    ∃ t t' : point.TwoHalo, IsIsomorphicHalo t t' ∧ t ≠ t' := by
  obtain ⟨c₁, -, -⟩ := exists_coorientation_origin_ne
  have hcodim : planeOrigin.codim = 2 := by simp [InteriorEmbedding.codim, InteriorEmbedding.dim]
  have : Nonempty (Fin planeOrigin.codim) := by rw [hcodim]; infer_instance
  have hfin : ∀ x : point.M, Module.Finite ℝ (planeOrigin.normalSpace x) := fun x =>
    Module.finite_of_finrank_pos (by rw [finrank_normalSpace, hcodim]; exact two_pos)
  let c₂ : planeOrigin.Coorientation := coorientationOfOrientation planeOrigin fun x =>
    (Module.finBasisOfFinrankEq ℝ (planeOrigin.normalSpace x)
      (finrank_normalSpace planeOrigin x)).orientation
  refine ⟨pointTwoHalo c₁ c₂, .ofLt (by simp) ⟨line, origin, dim_origin, c₁⟩
    ⟨plane, planeOrigin, dim_planeOrigin, c₂⟩ originNear (xAxisOn _) (fun _ => rfl), ?_,
    fun h => ?_⟩
  · obtain ⟨ψ, -, hψ⟩ := InteriorEmbedding.exists_hom_isInducedBy origin planeOrigin originTop
      (xAxisOn ⊤).toHom fun _ => rfl
    exact ⟨_, _, carriesAlong_refl _, carriesAlong_refl _, ψ, ψ, hψ,
      hψ.trans (origin.germ_map_comp
        (homOfLE (show originNear ≤ originTop from fun _ _ => trivial)) _).symm,
      (Category.comp_id _).trans (Category.id_comp _).symm⟩
  · have hU : originTop = originNear := eq_of_heq (TwoHalo.ofLt.inj h).2.2.1
    have h2 : (2 : ℝ) ∈ originNear.1 := hU ▸ (trivial : (2 : ℝ) ∈ originTop.1)
    exact absurd h2.2 (by norm_num)

end Presentations

end HalationChecks

end
