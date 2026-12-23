import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.SaddleStandard
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.SaddleZoom
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.TwoOutOfSix

/-!
# The families of saddles of one slot are the directions

The first coordinates of the frames at the centres, read in a positive chart, send the families of
saddles of one part and slot to the singular simplices of directions.

## Main definitions

* `CobordismLow.Sites.singReading X`: singular simplices read as maps.
* `CobordismLow.Sites.positiveChart`, `saddleDirections`: the projection.
* `CobordismLow.Sites.saddleShrink`: the families zoomed onto their centres.
* `CobordismLow.Sites.endModel`: the model around the saddle of a zoomed family.

## Main results

* `CobordismLow.Sites.comp_saddleDirections`: families with given directions have these.
* `CobordismLow.Sites.FoldChart.direction_piece`: pieces keep the directions.
* `CobordismLow.Sites.isWeakEquivalence_leg_saddle`: when the directions are a weak equivalence,
  so is a map of given directions.
* `CobordismLow.Sites.isWeakEquivalence_saddleDirections_of_models`: once zoomed families deform
  to their models.
* `CobordismLow.Sites.isHomotopic_saddleShrink`: zooming is homotopic to the identity.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Slices (Directions)

noncomputable section

namespace CobordismLow.Sites

/-- The singular simplices of a space, read as maps. -/
def singReading (X : Type) [TopologicalSpace X] :
    DimensionOne.SimplexReading (TopCat.toSSet.obj (TopCat.of X)) X where
  read L x := (TopCat.of X).toSSetObjEquiv L x
  read_map _ _ _ _ := ContinuousMap.ext fun _ ↦ toSSet_map_apply _ _ _ _

variable {m : ℕ} {k : Fin 2 → ℕ} {a b : SimplexCategory}
  {σ : StructuredFamily (fieldStructure labelType) m k a}

namespace FoldChart

variable (C : FoldChart σ)

/-- The frame at the centre of a reindexed chart. -/
theorem centreFrame_reindex (f : b ⟶ a) (s : Canon.TopologicalSimplex b.len) :
    (C.reindex f).centreFrame s = C.centreFrame (Canon.TopologicalSimplex.map f s) :=
  (C.frameCoord_restrict _ _ ((C.reindex f).centre_mem s)).1

/-- A reindexed positive chart is positive. -/
theorem IsPositive.reindex {C : FoldChart σ} (hC : C.IsPositive) (f : b ⟶ a) :
    (C.reindex f).IsPositive := fun s ↦ by
  rw [C.centreFrame_reindex f s]
  exact hC _

/-- The first coordinates of the frames at the centres, in a positive chart. -/
def direction (hC : C.IsPositive) : C(Canon.TopologicalSimplex a.len, Directions) :=
  ⟨fun s ↦ ⟨![C.centreFrame s 0 0, C.centreFrame s 1 0], fun h ↦ by
    have h₀ : C.centreFrame s 0 0 = 0 := congrFun h 0
    have h₁ : C.centreFrame s 1 0 = 0 := congrFun h 1
    exact (hC s).ne' (by rw [frameDet, h₀, h₁]; ring)⟩,
    Continuous.subtype_mk (by
      have := C.continuous_centreFrame
      fun_prop) _⟩

/-- The directions do not depend on the positive chart, and are natural in the parameters. -/
theorem direction_reindex {hC : C.IsPositive} (f : b ⟶ a)
    {τ : StructuredFamily (fieldStructure labelType) m k b}
    (h : τ = σ.reindex some (fun _ ↦ OrderHom.id) f) (C' : FoldChart τ) (hC' : C'.IsPositive) :
    C'.direction hC' = (C.direction hC).comp (Canon.TopologicalSimplex.map f) := by
  subst h
  refine ContinuousMap.ext fun s ↦ Subtype.ext ?_
  have e : C'.centreFrame s = C.centreFrame (Canon.TopologicalSimplex.map f s) :=
    ((C.reindex f).centreFrame_eq C' (hC.reindex f) hC' s).trans (C.centreFrame_reindex f s)
  simp only [direction, ContinuousMap.coe_mk, ContinuousMap.comp_apply, e]

/-- The end grids and centres are natural in the parameters, the profiles over the span of the end
grid too, and with positive charts the frames at the centres. -/
theorem endData_reindex (hC : C.IsPositive) (f : b ⟶ a)
    {τ : StructuredFamily (fieldStructure labelType) m k b}
    (h : τ = σ.reindex some (fun _ ↦ OrderHom.id) f) (C' : FoldChart τ) (hC' : C'.IsPositive) :
    C'.endGrid = C.endGrid.comap (Canon.TopologicalSimplex.map f) ∧
      ∀ s, C'.centre s = C.centre (Canon.TopologicalSimplex.map f s) ∧
        C'.centreFrame s = C.centreFrame (Canon.TopologicalSimplex.map f s) ∧
        ∀ X ∈ Icc (C'.endGrid.lo 0 0 s) (C'.endGrid.hi 0 (Fin.last _) s),
          C'.profile (X, s) = C.profile (X, Canon.TopologicalSimplex.map f s) := by
  subst h
  have hgrid : C'.endGrid = C.endGrid.comap (Canon.TopologicalSimplex.map f) := by
    rw [endGrid, C.zoomGrid_reindex f C']
    rfl
  refine ⟨hgrid, fun s ↦ ⟨(C.zoomData_reindex f C' s).1,
    ((C.reindex f).centreFrame_eq C' (hC.reindex f) hC' s).trans (C.centreFrame_reindex f s),
    fun X hX ↦ ?_⟩⟩
  have := (C'.profile_eq (C.reindex f) (C'.lt_profile_of_mem_zoomGrid (s := s) hX)).2.2 0
  rw [iteratedDeriv_zero, iteratedDeriv_zero] at this
  exact this.symm

end FoldChart

/-- The chosen positive chart of a family of saddles. -/
def positiveChart (h : IsSaddleFamily σ) : FoldChart σ :=
  h.exists_chart.choose

/-- The chosen chart is positive. -/
theorem isPositive_positiveChart (h : IsSaddleFamily σ) : (positiveChart h).IsPositive :=
  h.exists_chart.choose_spec

variable {d : Local.Index 2} {β : Fin (Bridge.toCanonGamma.obj d.1).card}
  {θ : ∀ i, Fin ((d.2.unop i).len + 1) →o Fin 2}

/-- The directions at the centres of the families of saddles of one part and slot. -/
def saddleDirections :
    (saddlePart d β θ : SSet.{0}) ⟶ TopCat.toSSet.obj (TopCat.of Directions) where
  app L := ↾fun x ↦ ((TopCat.of Directions).toSSetObjEquiv L).symm
    ((positiveChart (x.2 : IsSaddleAt β θ _).toIsSaddleFamily).direction
      (isPositive_positiveChart _))
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun x ↦ by
    apply ((TopCat.of Directions).toSSetObjEquiv L').injective
    refine (Equiv.apply_symm_apply _ _).trans (Eq.trans ?_
      ((singReading Directions).read_map f _).symm)
    exact ((positiveChart (x.2 : IsSaddleAt β θ _).toIsSaddleFamily).direction_reindex f.unop
      (NatTrans.naturality_apply (saddlePart d β θ).ι f x) _ _).trans
        (congrArg (fun g ↦ ContinuousMap.comp g (Canon.TopologicalSimplex.map f.unop))
          (Equiv.apply_symm_apply _ _).symm)

/-- The directions read. -/
theorem read_saddleDirections {L : SimplexCategoryᵒᵖ} (x : (saddlePart d β θ : SSet.{0}).obj L) :
    (singReading Directions).read (saddleDirections.app L x) =
      (positiveChart (x.2 : IsSaddleAt β θ _).toIsSaddleFamily).direction
        (isPositive_positiveChart _) :=
  Equiv.apply_symm_apply _ _

/-- Two positive charts have the same directions. -/
theorem FoldChart.direction_eq (C C' : FoldChart σ) (hC : C.IsPositive) (hC' : C'.IsPositive) :
    C'.direction hC' = C.direction hC := by
  refine ContinuousMap.ext fun s ↦ Subtype.ext ?_
  simp only [direction, ContinuousMap.coe_mk, C.centreFrame_eq C' hC hC' s]

/-- A reading of simplices as a map into singular simplices. -/
def readingMap {S : SSet.{0}} {X : Type} [TopologicalSpace X]
    (R : DimensionOne.SimplexReading S X) : S ⟶ TopCat.toSSet.obj (TopCat.of X) where
  app L := ↾fun u ↦ ((TopCat.of X).toSSetObjEquiv L).symm (R.read u)
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun u ↦ by
    apply ((TopCat.of X).toSSetObjEquiv L').injective
    refine (Equiv.apply_symm_apply _ _).trans (Eq.trans ?_ ((singReading X).read_map f _).symm)
    exact (R.read_map f u).trans (congrArg (fun g ↦ ContinuousMap.comp g
      (Canon.TopologicalSimplex.map f.unop)) (Equiv.apply_symm_apply _ _).symm)

/-- Families of saddles with given positive charts have the directions of these. -/
theorem comp_saddleDirections {S : SSet.{0}} (R : DimensionOne.SimplexReading S Directions)
    (j : S ⟶ (saddlePart d β θ : SSet.{0}))
    (C : ∀ (L : SimplexCategoryᵒᵖ) (u : S.obj L),
      FoldChart ((j.app L u).1 : StructuredFamily (fieldStructure labelType) _ _ L.unop))
    (hC : ∀ L u, (C L u).IsPositive) (hdir : ∀ L u, (C L u).direction (hC L u) = R.read u) :
    j ≫ saddleDirections = readingMap R :=
  SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun u ↦ by
    apply ((TopCat.of Directions).toSSetObjEquiv L).injective
    refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
    exact (read_saddleDirections (j.app L u)).trans
      (((C L u).direction_eq _ (hC L u) _).trans (hdir L u))

/-- A piece which is a family of saddles has the directions of the family. -/
theorem FoldChart.direction_piece {m' : ℕ} {k' : Fin 2 → ℕ} (C : FoldChart σ) (hC : C.IsPositive)
    {τ : StructuredFamily (fieldStructure labelType) m' k' a} {i : ℕ}
    (hτ : Stage.IsPiece i σ τ (ContinuousMap.id _)) (h : IsSaddleFamily τ) :
    (positiveChart h).direction (isPositive_positiveChart h) = C.direction hC := by
  have hτ₀ : Stage.IsPiece 0 σ τ (ContinuousMap.id _) :=
    ⟨hτ.mem_total, hτ.eventually, hτ.value_eq, fun _ hj ↦ absurd hj (Nat.not_lt_zero _), hτ.span⟩
  have hmem : ∀ s, ((C.centrePoint s).1, s) ∈ τ.family.total := fun s ↦ by
    obtain ⟨e, he, hns⟩ := h.hasCritical s
    have hc : (e, s) ∈ CobordismLow.DimensionTwo.criticalPoints σ.family 1 :=
      ⟨hτ₀.mem_total _ he, fun hsur ↦ hns (hτ₀.verticalTangent_eq he ▸ hsur)⟩
    rwa [← show e = (C.centrePoint s).1 from congrArg Prod.fst (C.eq_centrePoint hc)]
  have hframe : ∀ s, (C.restrict hτ₀ hmem).centreFrame s = C.centreFrame s := fun s ↦
    (C.frameCoord_restrict _ _ ((C.restrict hτ₀ hmem).centre_mem s)).1
  have hpos : (C.restrict hτ₀ hmem).IsPositive := fun s ↦ (hframe s).symm ▸ hC s
  refine ((C.restrict hτ₀ hmem).direction_eq _ hpos _).trans
    (ContinuousMap.ext fun s ↦ Subtype.ext ?_)
  simp only [direction, ContinuousMap.coe_mk, hframe s]

/-- When the directions of the families of saddles of one part and slot are a weak equivalence, so
is a map whose values are images of families with given directions. -/
theorem isWeakEquivalence_leg_saddle {S : SSet.{0}} {d₀ : Local.Index 2}
    (R : DimensionOne.SimplexReading S Directions)
    (hR : Canon.IsWeakEquivalence (readingMap R))
    (hr : Canon.IsWeakEquivalence (saddleDirections (d := d) (β := β) (θ := θ)))
    (x : S ⟶ (CobordismLow.Opens.fieldBord labelType).obj d₀)
    (C : ∀ (L : SimplexCategoryᵒᵖ) (u : S.obj L), FoldChart (familyOf x u))
    (hC : ∀ L u, (C L u).IsPositive) (hdir : ∀ L u, (C L u).direction (hC L u) = R.read u)
    (t : d₀ ⟶ d) (j : S ⟶ (saddlePart d β θ : SSet.{0}))
    (hj : j ≫ (saddlePart d β θ).ι = x ≫ (CobordismLow.Opens.fieldBord labelType).map t) :
    Canon.IsWeakEquivalence j := by
  have h : j ≫ saddleDirections = readingMap R := by
    refine comp_saddleDirections R j
      (fun L u ↦ positiveChart ((j.app L u).2 : IsSaddleAt β θ _).toIsSaddleFamily)
      (fun L u ↦ isPositive_positiveChart _) fun L u ↦ ?_
    have e : ((j.app L u).1 : _) =
        ((CobordismLow.Opens.fieldBord labelType).map t).app L (x.app L u) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hj L) u :)
    have hp : Stage.IsPiece 0 (familyOf x u)
        ((j.app L u).1 : StructuredFamily (fieldStructure labelType) _ _ L.unop)
        (ContinuousMap.id _) := e ▸ Stage.isPiece_map 0 t (L := L) (x.app L u)
    exact ((C L u).direction_piece (hC L u) hp _).trans (hdir L u)
  exact (Canon.IsWeakEquivalence.comp_iff_left hr).1 (h ▸ hR)

/-! ### Zooming -/

/-- The positive chart of a simplex of families of saddles. -/
def partChart {L : SimplexCategoryᵒᵖ} (x : (saddlePart d β θ : SSet.{0}).obj L) :
    FoldChart (familyOf (saddlePart d β θ).ι x) :=
  positiveChart (x.2 : IsSaddleAt β θ _).toIsSaddleFamily

/-- The zoom deforms the families of saddles of one part and slot among themselves. -/
def saddleShrinkSweep : Sweep (saddlePart d β θ : SSet.{0}) (saddlePart d β θ : SSet.{0}) :=
  (saddleZoom (τ := (saddlePart d β θ).ι) (fun _ x ↦ partChart x)).lift _
    fun _ x _ w ↦ saddleZoom_mem (fun _ x ↦ partChart x) x x.2 w

/-- The families of saddles zoomed onto their centres. -/
def saddleShrink : (saddlePart d β θ : SSet.{0}) ⟶ (saddlePart d β θ : SSet.{0}) :=
  saddleShrinkSweep.finish

/-- Zooming is homotopic to the identity. -/
theorem isHomotopic_saddleShrink :
    Canon.IsHomotopic (𝟙 (saddlePart d β θ : SSet.{0})) saddleShrink :=
  saddleShrinkSweep.isHomotopic_finish fun _ x ↦
    Subtype.ext (saddleZoom_zero (fun _ x ↦ partChart x) x)

/-! ### The directions are an inverse -/

/-- The singular simplices read as maps give the identity. -/
theorem readingMap_singReading (X : Type) [TopologicalSpace X] :
    readingMap (singReading X) = 𝟙 _ :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Equiv.symm_apply_apply _ _

/-- The directions are a weak equivalence when a map back has given directions and undoes them up
to homotopy. -/
theorem isWeakEquivalence_saddleDirections_of
    (g : TopCat.toSSet.obj (TopCat.of Directions) ⟶ (saddlePart d β θ : SSet.{0}))
    (hg : g ≫ saddleDirections = readingMap (singReading Directions))
    (h : Canon.IsHomotopic (𝟙 (saddlePart d β θ : SSet.{0})) (saddleDirections ≫ g)) :
    Canon.IsWeakEquivalence (saddleDirections (d := d) (β := β) (θ := θ)) :=
  Canon.IsWeakEquivalence.of_comp_comp
    (f := saddleDirections (d := d) (β := β) (θ := θ)) (g := g)
    (h := saddleDirections (d := d) (β := β) (θ := θ))
    ((Canon.IsWeakEquivalence.id (saddlePart d β θ : SSet.{0})).congr_isHomotopic h)
    (by rw [hg, readingMap_singReading]; exact Canon.IsWeakEquivalence.id _)

/-! ### The models at the centres -/

/-- The model at the centres of a positive chart: the end grid, the profile and the frames at the
centres. -/
def FoldChart.endModel (C : FoldChart σ) (hC : C.IsPositive)
    {η : ∀ i, Fin (k i + 1) →o Fin 2}
    (hslot : ∀ s i, slot (σ.family.intervals i) ((C.centrePoint s).1.2 i) s = η i) :
    SaddleModel (Canon.TopologicalSimplex a.len) η where
  grid := C.endGrid
  profile := C.profile
  centre := ⟨C.centre, C.continuous_centre⟩
  frame := ⟨C.centreFrame, C.continuous_centreFrame⟩
  isSaddleGrid := C.isSaddleGrid_zoomGrid hslot
  det_pos := hC

/-- The models at the centres are natural in the parameters. -/
theorem FoldChart.agreesAlong_endModel (C : FoldChart σ) (hC : C.IsPositive) (f : b ⟶ a)
    {τ : StructuredFamily (fieldStructure labelType) m k b}
    (h : τ = σ.reindex some (fun _ ↦ OrderHom.id) f) (C' : FoldChart τ) (hC' : C'.IsPositive)
    {η : ∀ i, Fin (k i + 1) →o Fin 2}
    (hslot : ∀ s i, slot (σ.family.intervals i) ((C.centrePoint s).1.2 i) s = η i)
    (hslot' : ∀ s i, slot (τ.family.intervals i) ((C'.centrePoint s).1.2 i) s = η i) :
    (C'.endModel hC' hslot').AgreesAlong (C.endModel hC hslot)
      (Canon.TopologicalSimplex.map f) := by
  obtain ⟨hgrid, hdata⟩ := C.endData_reindex hC f h C' hC'
  refine ⟨fun r j s ↦ ?_, fun r j s ↦ ?_, fun s ↦ (hdata s).1, fun s ↦ (hdata s).2.1,
    fun s X hX ↦ (hdata s).2.2 X (Ioo_subset_Icc_self hX)⟩
  · show C'.endGrid.lo r j s = _
    rw [hgrid]
    rfl
  · show C'.endGrid.hi r j s = _
    rw [hgrid]
    rfl

/-- The model at the centres of a simplex of families of saddles of one part and slot. -/
def endModel {L : SimplexCategoryᵒᵖ} (x : (saddlePart d β θ : SSet.{0}).obj L) :
    SaddleModel (Canon.TopologicalSimplex L.unop.len) θ :=
  (partChart x).endModel (isPositive_positiveChart _)
    ((x.2 : IsSaddleAt β θ _).slot_centrePoint _)

/-- The models at the centres agree on faces. -/
theorem agreesAlong_endModel ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L')
    (x : (saddlePart d β θ : SSet.{0}).obj L) :
    (endModel ((saddlePart d β θ : SSet.{0}).map f x)).AgreesAlong (endModel x)
      (Canon.TopologicalSimplex.map f.unop) :=
  (partChart x).agreesAlong_endModel _ f.unop
    (NatTrans.naturality_apply (saddlePart d β θ).ι f x) _ _ _ _

/-- A standard saddle has a positive chart with the directions it is read at. -/
theorem exists_chart_standardSaddle {S : SSet.{0}}
    (R : DimensionOne.SimplexReading S Directions)
    (hθ : ∀ i, θ i 0 = 0 ∧ θ i (Fin.last _) = 1) {L : SimplexCategoryᵒᵖ} (u : S.obj L) :
    ∃ (C : FoldChart (((standardSaddle d β R hθ).app L u).1 :
        StructuredFamily (fieldStructure labelType) _ _ L.unop)) (hC : C.IsPositive),
      C.direction hC = R.read u := by
  rw [standardSaddle_app d β R hθ u]
  let S₀ := standardSaddleModel θ hθ
  let C : FoldChart (S₀.labelled β (R.read u) (a := L.unop)) :=
    (S₀.isSaddleGrid.isSaddlePatch β).chart (S₀.isFoldModel β).isPlaced
      (fun _ ↦ S₀.continuous_tag.continuousOn) (R.read u)
  have hframe : ∀ s, C.centreFrame s = rotatedFrames.frame (R.read u s) := fun s ↦
    (S₀.isSaddleGrid.isSaddlePatch β).frameCoord_chart (S₀.isFoldModel β).isPlaced
      (fun _ ↦ S₀.continuous_tag.continuousOn) (R.read u) (C.centre_mem s)
  have hC : C.IsPositive := fun s ↦ (hframe s).symm ▸ frameDet_rotatedFrames_pos _
  refine ⟨C, hC, ContinuousMap.ext fun s ↦ Subtype.ext ?_⟩
  simp only [FoldChart.direction, ContinuousMap.coe_mk, hframe s]
  exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- The standard saddles have the directions they are read at. -/
theorem standardSaddle_saddleDirections {S : SSet.{0}}
    (R : DimensionOne.SimplexReading S Directions)
    (hθ : ∀ i, θ i 0 = 0 ∧ θ i (Fin.last _) = 1) :
    standardSaddle d β R hθ ≫ saddleDirections = readingMap R :=
  comp_saddleDirections R _ (fun _ u ↦ (exists_chart_standardSaddle R hθ u).choose)
    (fun _ u ↦ (exists_chart_standardSaddle R hθ u).choose_spec.choose)
    fun _ u ↦ (exists_chart_standardSaddle R hθ u).choose_spec.choose_spec

/-- **The directions are a weak equivalence** once zoomed families deform to their models. -/
theorem isWeakEquivalence_saddleDirections_of_models
    (hθ : ∀ i, θ i 0 = 0 ∧ θ i (Fin.last _) = 1)
    (h : Canon.IsHomotopic (saddleShrink (d := d) (β := β) (θ := θ))
      (saddleMap d β (fun _ x ↦ endModel x) agreesAlong_endModel)) :
    Canon.IsWeakEquivalence (saddleDirections (d := d) (β := β) (θ := θ)) := by
  refine isWeakEquivalence_saddleDirections_of (standardSaddle d β (singReading Directions) hθ)
    (standardSaddle_saddleDirections _ hθ) ((isHomotopic_saddleShrink.trans h).trans
      (isHomotopic_standardSaddle d β hθ (fun _ x ↦ endModel x) agreesAlong_endModel _
        (fun _ _ ↦ rfl) (singReading Directions) saddleDirections fun L x s j ↦ ?_))
  rw [read_saddleDirections]
  fin_cases j <;> rfl

/-- The simplices of a space read on topological simplices are a weak equivalence. -/
theorem isWeakEquivalence_readingMap_stdReading (X : Type) [TopologicalSpace X] :
    Canon.IsWeakEquivalence (readingMap (stdReading X)) := by
  have e : readingMap (stdReading X) = extSing.toSing X :=
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun u ↦ rfl
  rw [e]
  exact (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_toSing X)

end CobordismLow.Sites
