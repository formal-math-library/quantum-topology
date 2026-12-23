import Canon.InfinityCat.Elements
import Canon.AlgebraicTopology.Quasicategory.Operad.Approximation
import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CatElements.ClassifiedUnique
import Canon.Lemmas.InfinityCat.CatElements.EdgeTransport
import Canon.Lemmas.InfinityCat.CatElements.FibreEquivalence
import Canon.Lemmas.InfinityCat.CatElements.TransportLifts
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopicDiagrams
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.LocalizationBridge
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.PresentableFibrationCriterion
import Canon.Lemmas.InfinityCat.RetractionLocalization
import Canon.Lemmas.InfinityCat.TensorExchange
import Canon.Lemmas.FurtherTheory.InfinityCat.CofreeFibre
import Canon.Lemmas.FurtherTheory.InfinityCat.KanValues
import Canon.Lemmas.FurtherTheory.InfinityCat.RelativeNerveUnstraightening
import Canon.Lemmas.FurtherNotions.InfinityCat.StraighteningElements
import Canon.Models.FurtherTheory.InfinityCat.ArrowCategory
import Canon.Models.FurtherTheory.InfinityCat.GrothendieckConstruction
import Canon.Models.FurtherTheory.InfinityCat.OrderedPairs
import Canon.Models.FurtherTheory.InfinityCat.UniversalFibration
import Canon.Models.FurtherNotions.InfinityCat.ElementSpace

/-!
# Tests for simplicial sets of elements

* Two stages that precede each other are equal.
* The objects of elements are the pairs of a vertex and an object of the value there.  The arrows
  are the triples of an edge, an object over its start and an arrow from the transport of that
  object in the value at the end.
* The natural transformations from `ι : j ↦ {i ≤ j}` to a diagram are elements over it.  For a
  strict diagram of ordered sets there are no others; over the triangle of paths there is an
  element, but no strict transformation.
* The ordered set `{i ≤ j}` is the localisation of the stages at `j` at the arrows that keep the
  start.  The functor `ι` is no resolution of itself, an arrow is no resolution of a point, and a
  point is no resolution of an arrow.  Every resolution of `ι` is a simplicial functor.  For a
  diagram of infinity-categories the strict transformations from it are, up to equivalence, natural
  transformations from `ι`.
* The comparison map from a value to its fibre is injective in every degree.  If the value is the
  nerve of a category, it is bijective in every degree.
* The elements of a diagram of points are its shape.
* For the constant diagram at the nerve of the ordered set `0 < 1` there is an edge from the
  element `0` to the element `1` and none from `1` to `0`: the fibre is the value and not its
  opposite.
* Over the triangle of paths there is an element; over the long path an edge of elements ends
  beyond the transported start.
* For a diagram of infinity-categories the projection is a coCartesian fibration and the
  comparison maps are equivalences onto the fibres, though not always isomorphisms.  There the
  arrows of an element between stages with the same start are equivalences: the transports along
  two paths agree up to homotopy.  So the diagrams of an element are, up to equivalence, diagrams on
  the ordered sets `{i ≤ j}`, and up to equivalence the transports respect these.
* For a diagram of infinity-categories the functors from an ordered set to the elements are, up to
  equivalence, the pairs of a functor to the shape and a natural transformation from
  `ι : j ↦ {i ≤ j}` to the values along it.  Over a functor to the shape they form the space of
  these transformations.
* The projection is a left fibration exactly for a diagram of spaces.
* The stages of an edge are not ordered by inclusion of paths: the stage from the beginning has
  the larger path and comes first.
* For a functor from a category to infinity-categories the elements of its diagram are
  equivalent over the nerve to the relative nerve of the functor.  For a functor to ordinary
  categories they are its Grothendieck construction.
* The elements of the functor that takes an object to the category over it are the arrows, with
  their targets.  For an ordered set, where this functor is `ι`, they are the pairs `i ≤ j`, with
  `j`.
* The functor that this fibration associates to an edge is, through those equivalences, the
  functor that the diagram assigns to the edge.
* The comparison map from a value to its fibre is bijective on objects and on arrows.  Over an edge
  `a` the arrows from `x` to `y` are the arrows from `a x` to `y` in the value at the end, and the
  coCartesian ones are the equivalences among these.
* Every coCartesian fibration over an infinity-category is equivalent to the elements of a diagram.
  Two diagrams have equivalent elements exactly if they are naturally equivalent.  Taking elements
  is an equivalence from functors to infinity-categories to coCartesian fibrations, natural in the
  shape.
* The elements of the inclusion of a small full subcategory of infinity-categories are the universal
  coCartesian fibration over it.  The elements of any diagram are a pull-back of such a fibration.
  Passing to opposites gives the universal Cartesian fibration, with the same fibres.
* The elements of a restricted diagram are the pull-back of the elements of the diagram.  The
  simplicial category in which a diagram is written may be changed along a simplicial functor.
-/

namespace InfinityCat.ElementsSanity

universe v u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite
  CartesianMonoidalCategory SSet

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {F : EnrichedFunctor SSet.{v} C SSet.{v}}

/-- The first vertex of the thickening of an edge. -/
abbrev j₀ : SimplicialThickening (ULift.{v} (Fin 2)) := ⟨⟨0⟩⟩

/-- The last vertex of the thickening of an edge. -/
abbrev j₁ : SimplicialThickening (ULift.{v} (Fin 2)) := ⟨⟨1⟩⟩

/-- The stage that starts at its end. -/
def trivialStage {J : Type v} [LinearOrder J] (j : SimplicialThickening J) : Stage j :=
  ⟨j, 𝟙 j⟩

/-- The path of an edge. -/
def step : (j₀ : SimplicialThickening (ULift.{v} (Fin 2))) ⟶ j₁ :=
  CoherentNerve.edgePath _ _ (Fin.zero_le (1 : Fin 2))

/-- The stage at the end of an edge that starts at its beginning. -/
def firstStage : Stage (j₁ : SimplicialThickening (ULift.{v} (Fin 2))) :=
  ⟨j₀, step⟩

/-- The stage from the beginning precedes the one from the end. -/
theorem firstStage_le : (firstStage.{v}) ≤ trivialStage j₁ :=
  ⟨Fin.zero_le (1 : Fin 2), fun t ht h => by
    have h' : t.down = 1 := le_antisymm (Fin.le_last _) h
    exact ULift.ext t ⟨1⟩ h'⟩

/-- The order of stages is not inclusion of paths: of the two stages at the end of an edge the
one from the beginning has the strictly larger path and precedes the other, which does not
precede it. -/
theorem firstStage_lt :
    (trivialStage j₁).path.I ⊂ (firstStage.{v}).path.I ∧
      (firstStage.{v}) ≤ trivialStage j₁ ∧ ¬ trivialStage j₁ ≤ (firstStage.{v}) := by
  refine ⟨Set.ssubset_iff_of_subset (fun t ht => ?_) |>.2 ⟨⟨0⟩, Or.inl rfl, ?_⟩,
    firstStage_le, fun h => absurd h.1 ?_⟩
  · exact Or.inr (le_antisymm ((trivialStage j₁).path.le_right t ht)
      ((trivialStage j₁).path.left_le t ht))
  · exact fun h => absurd ((trivialStage j₁).path.left_le _ h) (show ¬ (1 : Fin 2) ≤ 0 by decide)
  · exact (show ¬ (1 : Fin 2) ≤ 0 by decide)

/-- Two stages that precede each other are equal: the paths are compared, not only the starting
vertices. -/
theorem stage_antisymm {J : Type v} [LinearOrder J] {j : SimplicialThickening J} {a b : Stage j}
    (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  obtain ⟨⟨r⟩, S⟩ := a
  obtain ⟨⟨r'⟩, S'⟩ := b
  obtain rfl : r = r' := le_antisymm hab.1 hba.1
  exact congrArg (Sigma.mk _) (SimplicialThickening.hom_ext _ _ _ _ fun t =>
    ⟨fun ht => hab.2 t ht (S.left_le t ht), fun ht => hba.2 t ht (S'.left_le t ht)⟩)

/-- A vertex on a path from a vertex to itself is that vertex. -/
theorem eq_of_mem_path {J : Type v} [LinearOrder J] {i : SimplicialThickening J} (P : i ⟶ i)
    {t : J} (ht : t ∈ P.I) : t = i.as :=
  le_antisymm (P.le_right t ht) (P.left_le t ht)

/-- At a least vertex there is one stage. -/
theorem stage_eq_of_isLeast {J : Type v} [LinearOrder J] {j : SimplicialThickening J}
    (hj : ∀ t, j.as ≤ t) (a : Stage j) : a = trivialStage j :=
  stage_antisymm
    ⟨a.path.left_le _ a.path.right, fun t ht _ =>
      (le_antisymm (a.path.le_right t ht) (hj t) : t = j.as) ▸ (trivialStage j).path.right⟩
    ⟨hj _, fun _ ht _ => eq_of_mem_path _ ht ▸ a.path.right⟩

/-- A map of linear orders carries the stage that starts at its end to such a stage. -/
theorem functor_trivialStage {J L : Type v} [LinearOrder J] [LinearOrder L] (f : J →o L)
    (j : SimplicialThickening J) :
    (Stage.functor f j).obj (trivialStage j) = trivialStage ⟨f j.as⟩ :=
  Sigma.ext rfl (heq_of_eq (SimplicialThickening.hom_ext _ _ _ _ fun t => by
    change t ∈ f '' {j.as} ↔ t ∈ ({f j.as} : Set L)
    rw [Set.image_singleton]))

/-- There is at most one arrow between two paths. -/
theorem path_hom_eq {J : Type v} [LinearOrder J] {i j : SimplicialThickening J} {P Q : i ⟶ j}
    (f f' : P ⟶ Q) : f = f' :=
  InducedCategory.hom_ext (Subsingleton.elim _ _)

/-- There is one path from the start of an edge to its end. -/
theorem path_eq_step (P : (j₀ : SimplicialThickening (ULift.{v} (Fin 2))) ⟶ j₁) : P = step :=
  SimplicialThickening.hom_ext _ _ _ _ fun t => by
    obtain ⟨t⟩ := t
    fin_cases t
    · exact iff_of_true P.left step.left
    · exact iff_of_true P.right step.right

/-- A stage at the end of an edge is determined by its start. -/
theorem stage_end_ext {a b : Stage (j₁ : SimplicialThickening (ULift.{v} (Fin 2)))}
    (h : a.start.as = b.start.as) : a = b := by
  obtain ⟨⟨⟨r⟩⟩, P⟩ := a
  obtain ⟨r', P'⟩ := b
  obtain rfl : ⟨⟨r⟩⟩ = r' := congrArg SimplicialThickening.mk h
  refine congrArg (Sigma.mk _) ?_
  fin_cases r
  · exact (path_eq_step P).trans (path_eq_step P').symm
  · exact SimplicialThickening.hom_ext _ _ _ _ fun t =>
      ⟨fun ht => (eq_of_mem_path P ht).symm ▸ P'.left,
        fun ht => (eq_of_mem_path P' ht).symm ▸ P.left⟩

/-! ### Objects and arrows of elements -/

/-- A map to the loops at a vertex of a thickening is constant at the identity. -/
theorem loops_hom_eq {J : Type v} [LinearOrder J] {A : SSet.{v}} (i : SimplicialThickening J)
    (g : A ⟶ (i ⟶[SSet] i)) : g = toUnit A ≫ eId SSet i := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun a => ?_)
  refine CategoryTheory.Functor.ext (fun k => ?_) fun _ _ _ => path_hom_eq _ _
  exact SimplicialThickening.hom_ext _ _ _ _ fun t =>
    ⟨fun ht => eq_of_mem_path _ ht, by rintro rfl; exact SimplicialThickening.Path.left _⟩

/-- The loops at a vertex of a thickening act on the value at it as the identity. -/
theorem map_loops {J : Type v} [LinearOrder J]
    (σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) C) (i : SimplicialThickening J) :
    σ.map i i ≫ F.map (σ.obj i) (σ.obj i) = toUnit _ ≫ eId SSet (F.obj (σ.obj i)) := by
  rw [← Category.id_comp (σ.map i i ≫ _), loops_hom_eq i (𝟙 (i ⟶[SSet] i)), Category.assoc,
    EnrichedFunctor.map_id_assoc, EnrichedFunctor.map_id]

/-- Two maps that agree at a vertex are equal if all simplices of the source are degeneracies of
that vertex. -/
theorem ext_of_point {X Y : SSet.{v}} (x : X _⦋0⦌)
    (hx : ∀ (d : SimplexCategoryᵒᵖ) (s : X.obj d), s = X.map (d.unop.const ⦋0⦌ 0).op x)
    {f g : X ⟶ Y} (h : f.app _ x = g.app _ x) : f = g := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_)
  rw [hx d s, NatTrans.naturality_apply, NatTrans.naturality_apply, h]

/-- The constant map at a vertex takes it on vertices. -/
theorem const_zero {X Y : SSet.{v}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  have h : (⦋0⦌ : SimplexCategory).const ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  simp [SSet.const, h]

/-- The object of an element at a vertex of its simplex. -/
noncomputable def objectAt {J : Type v} [LinearOrder J]
    {σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) C} (c : ElementCone F σ)
    (j : SimplicialThickening J) : (F.obj (σ.obj j)) _⦋0⦌ :=
  (c.diagram j).app (op ⦋0⦌) (ComposableArrows.mk₀ (trivialStage j))

section Transformations

variable {J : Type v} [LinearOrder J]
  {σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) C}

/-- The transport of an object along a path. -/
noncomputable def transportAlong (F : EnrichedFunctor SSet.{v} C SSet.{v})
    (σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) C) {i j : SimplicialThickening J}
    (P : i ⟶ j) (x : (F.obj (σ.obj i)) _⦋0⦌) : (F.obj (σ.obj j)) _⦋0⦌ :=
  (evalMap (F.obj (σ.obj i)) (F.obj (σ.obj j))).app (op ⦋0⦌)
    (x, (σ.map i j ≫ F.map _ _).app (op ⦋0⦌) (ComposableArrows.mk₀ P))

/-- At a stage an element is the transport of its object at the start along the path. -/
theorem diagram_stage (c : ElementCone F σ) {j : SimplicialThickening J} (a : Stage j) :
    (c.diagram j).app (op ⦋0⦌) (ComposableArrows.mk₀ a) =
      transportAlong F σ a.path (objectAt c a.start) := by
  refine Eq.trans (congrArg ((c.diagram j).app _) (ComposableArrows.ext₀ ?_))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (c.diagram_act a.start j) (op ⦋0⦌))
      (show (nerve (Stage a.start) ⊗ (a.start ⟶[SSet] j) : SSet.{v}).obj (op ⦋0⦌) from
        (ComposableArrows.mk₀ (trivialStage a.start), ComposableArrows.mk₀ a.path)))
  exact congrArg (Sigma.mk a.start) (Category.id_comp a.path).symm

variable (F) in
/-- The strict natural transformations from `ι : j ↦ {i ≤ j}` to the values of `F` along `σ`. -/
abbrev Transformation (σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) C) : Type v :=
  {τ : ∀ j : SimplicialThickening J, nerve (Set.Iic j.as) ⟶ F.obj (σ.obj j) //
    ∀ i j : SimplicialThickening J,
      belowAct i j ≫ τ j = (τ i ⊗ₘ (σ.map i j ≫ F.map (σ.obj i) (σ.obj j))) ≫
        evalMap (F.obj (σ.obj i)) (F.obj (σ.obj j))}

/-- **The stages at `j` resolve the ordered set `{i ≤ j}`**: the map to the start is the
localisation of infinity-categories at the arrows between stages with the same start. -/
theorem isLocalization_startBelow (j : SimplicialThickening J) :
    IsLocalization (nerveMap (Stage.startBelow j))
      {e | (e.obj 0).start = (e.obj 1).start} := by
  refine isLocalization_of_isLocalizationAt_mem (isLocalizationAt_of_retraction _
    (nerveMap (Stage.direct j)) rfl (fun e he => ?_) (nerveHomotopy (Stage.ofDirect j))
    (ι₀_nerveHomotopy _) (ι₁_nerveHomotopy _) fun a => ?_)
  · obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have : IsIso ((Stage.startBelow j).map f) :=
      ⟨homOfLE (show b.start.as ≤ a.start.as from (he : a.start = b.start) ▸ le_rfl),
        Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    have h := isInvertibleEdge_nerve_mk₁ ((Stage.startBelow j).map f)
    rwa [← nerveMap_app_mk₁] at h
  · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
    rw [component_nerveHomotopy]
    rfl

/-- A strict transformation from `ι` is an element: the object over `i ≤ j` is the same for all
paths from `i` to `j`. -/
noncomputable def ofTransformation (τ : Transformation F σ) : ElementCone F σ :=
  ⟨fun j => nerveMap (Stage.startBelow j) ≫ τ.1 j, fun i j =>
    (congrArg ((nerveMap (Stage.startBelow i) ⊗ₘ 𝟙 _) ≫ ·) (τ.2 i j)).trans
      ((tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans (by rw [Category.id_comp]))⟩

/-- Different transformations are different elements. -/
theorem ofTransformation_injective :
    Function.Injective (ofTransformation : Transformation F σ → ElementCone F σ) :=
  fun _ _ h => Subtype.ext (funext fun j =>
    congrArg (fun c : ElementCone F σ => nerveMap (Stage.direct j) ≫ c.diagram j) h)

/-- A simplicial set whose simplices are determined by their vertices, such as the nerve of an
ordered set. -/
def IsVertexDetermined (X : SSet.{v}) : Prop :=
  ∀ (n : ℕ) (x y : X _⦋n⦌),
    (∀ i : Fin (n + 1), X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x =
      X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op y) → x = y

/-- Maps to such a simplicial set are determined by their values on vertices. -/
theorem IsVertexDetermined.hom_ext {X Y : SSet.{v}} (hY : IsVertexDetermined Y) {f g : X ⟶ Y}
    (h : ∀ x : X _⦋0⦌, f.app _ x = g.app _ x) : f = g := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_)
  obtain ⟨⟨n⟩⟩ := d
  exact hY n _ _ fun i => (NatTrans.naturality_apply f _ s).symm.trans
    ((h _).trans (NatTrans.naturality_apply g _ s))

/-- For a strict diagram an element depends on a stage through its start alone. -/
theorem diagram_eq_of_start_eq (hσ : ∀ {i j : SimplicialThickening J} (P Q : i ⟶ j)
      (x : (F.obj (σ.obj i)) _⦋0⦌), transportAlong F σ P x = transportAlong F σ Q x)
    (c : ElementCone F σ) {j : SimplicialThickening J} {x y : nerve (Stage j) _⦋0⦌}
    (h : ((x : ComposableArrows (Stage j) 0).obj 0).start.as =
      ((y : ComposableArrows (Stage j) 0).obj 0).start.as) :
    (c.diagram j).app (op ⦋0⦌) x = (c.diagram j).app (op ⦋0⦌) y := by
  have hx : ∀ z : ComposableArrows (Stage j) 0, (c.diagram j).app (op ⦋0⦌) z =
      transportAlong F σ (z.obj 0).path (objectAt c (z.obj 0).start) := fun z =>
    (congrArg ((c.diagram j).app (op ⦋0⦌)) (show z = ComposableArrows.mk₀ (z.obj 0) from
      ComposableArrows.ext₀ rfl)).trans (diagram_stage c (z.obj 0))
  refine (hx x).trans (Eq.trans ?_ (hx y).symm)
  generalize (x : ComposableArrows (Stage j) 0).obj 0 = a at h
  generalize (y : ComposableArrows (Stage j) 0).obj 0 = b at h
  obtain ⟨⟨r⟩, P⟩ := a
  obtain ⟨⟨r'⟩, Q⟩ := b
  obtain rfl : r = r' := h
  exact hσ P Q _

/-- For a strict diagram of ordered sets the elements are the natural transformations from
`ι : j ↦ {i ≤ j}` to the diagram. -/
theorem ofTransformation_bijective (hF : ∀ j, IsVertexDetermined (F.obj (σ.obj j)))
    (hσ : ∀ {i j : SimplicialThickening J} (P Q : i ⟶ j) (x : (F.obj (σ.obj i)) _⦋0⦌),
      transportAlong F σ P x = transportAlong F σ Q x) :
    Function.Bijective (ofTransformation : Transformation F σ → ElementCone F σ) := by
  refine ⟨ofTransformation_injective, fun c => ⟨⟨fun j => nerveMap (Stage.direct j) ≫ c.diagram j,
    fun i j => ?_⟩, Subtype.ext (funext fun j => (hF j).hom_ext fun x =>
      diagram_eq_of_start_eq hσ c rfl)⟩⟩
  refine Eq.trans ((hF j).hom_ext fun x => ?_)
    ((congrArg ((nerveMap (Stage.direct i) ⊗ₘ 𝟙 _) ≫ ·) (c.diagram_act i j)).trans
      ((tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans (by rw [Category.id_comp])))
  exact diagram_eq_of_start_eq hσ c rfl

end Transformations

/-- At a least vertex the diagram of an element is constant at its object there. -/
theorem diagram_eq_const {J : Type v} [LinearOrder J]
    {σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) C} (c : ElementCone F σ)
    {j : SimplicialThickening J} (hj : ∀ t, j.as ≤ t) :
    c.diagram j = SSet.const (objectAt c j) :=
  ext_of_point (X := nerve (Stage j)) (ComposableArrows.mk₀ (trivialStage j))
    (fun _ _ => CategoryTheory.Functor.ext (fun _ => stage_eq_of_isLeast hj _) fun _ _ _ =>
      Subsingleton.elim _ _) (const_zero (X := nerve (Stage j)) _ _).symm

/-- The elements over a vertex are the objects of the value there. -/
theorem objectAt_bijective
    {σ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C} :
    Function.Bijective fun c : ElementCone F σ => objectAt c ⟨⟨0⟩⟩ := by
  refine ⟨fun c c' h => Subtype.ext (funext fun j => ?_), fun x => ⟨⟨fun j => match j with
    | ⟨⟨0⟩⟩ => SSet.const x, fun i j => match i, j with
    | ⟨⟨0⟩⟩, ⟨⟨0⟩⟩ => by rw [map_loops]; rfl⟩, const_zero (X := nerve (Stage _)) x _⟩⟩
  match j with
  | ⟨⟨0⟩⟩ =>
    exact (diagram_eq_const c fun t => Fin.zero_le t.down).trans
      ((congrArg SSet.const h).trans (diagram_eq_const c' fun t => Fin.zero_le t.down).symm)

/-- The two stages at the end of an edge, as an edge of their nerve. -/
def stageEdge : nerve (Stage (j₁ : SimplicialThickening (ULift.{v} (Fin 2)))) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE firstStage_le)

/-- Every simplex of stages at the end of an edge comes from the edge of the two stages. -/
theorem map_stageEdge {d : SimplexCategoryᵒᵖ}
    (s : (nerve (Stage (j₁ : SimplicialThickening (ULift.{v} (Fin 2))))).obj d) :
    (nerve _).map (ElementCone.indexMap (n := ⦋1⦌) (m := d)
      ((nerveMap Stage.startMap).app d s)).op stageEdge = s := by
  have h : ∀ r : Fin 2, ((stageEdge.{v} : ComposableArrows _ 1).obj r).start.as = ⟨r⟩ := fun r => by
    fin_cases r <;> rfl
  exact CategoryTheory.Functor.ext (fun _ => stage_end_ext (h _)) fun _ _ _ => Subsingleton.elim _ _

variable {σ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C}

/-- The transport of an object over the start of an edge to its end. -/
noncomputable abbrev transport (F : EnrichedFunctor SSet.{v} C SSet.{v})
    (σ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C)
    (x : (F.obj (σ.obj j₀)) _⦋0⦌) : (F.obj (σ.obj j₁)) _⦋0⦌ :=
  transportAlong F σ step x

/-- An object over the start of an edge with an arrow from its transport. -/
abbrev Arrow (F : EnrichedFunctor SSet.{v} C SSet.{v})
    (σ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C) : Type v :=
  {q : (F.obj (σ.obj j₀)) _⦋0⦌ × (F.obj (σ.obj j₁)) _⦋1⦌ //
    (F.obj (σ.obj j₁)).δ 1 q.2 = transport F σ q.1}

/-- The object of an element at the start of an edge, with the arrow from its transport. -/
noncomputable def arrowOf (c : ElementCone F σ) : Arrow F σ := by
  refine ⟨(objectAt c j₀, (c.diagram j₁).app (op ⦋1⦌) stageEdge), ?_⟩
  refine (δ_naturality_apply (c.diagram j₁) (n := 0) 1 _).symm.trans (Eq.trans ?_
    (ConcreteCategory.congr_hom (NatTrans.congr_app (c.diagram_act j₀ j₁) (op ⦋0⦌))
      (show (nerve (Stage j₀) ⊗ (j₀ ⟶[SSet] j₁) : SSet.{v}).obj (op ⦋0⦌) from
        (ComposableArrows.mk₀ (trivialStage j₀), ComposableArrows.mk₀ step))))
  exact congrArg ((c.diagram j₁).app _) (ComposableArrows.ext₀ (stage_end_ext rfl))

/-- The arrow of an element ends at its object over the end. -/
theorem target_arrowOf (c : ElementCone F σ) :
    (F.obj (σ.obj j₁)).δ 0 (arrowOf c).1.2 = objectAt c j₁ :=
  (δ_naturality_apply (c.diagram j₁) (n := 0) 0 _).symm.trans
    (congrArg ((c.diagram j₁).app _) (ComposableArrows.ext₀ rfl))

/-- An element over an edge gives an arrow in the value at the end, from the transport of the
object at the beginning to the object at the end. -/
theorem exists_transport_edge (c : ElementCone F σ) :
    ∃ e : (F.obj (σ.obj j₁)) _⦋1⦌, (F.obj (σ.obj j₁)).δ 1 e = transport F σ (objectAt c j₀) ∧
      (F.obj (σ.obj j₁)).δ 0 e = objectAt c j₁ :=
  ⟨(arrowOf c).1.2, (arrowOf c).2, target_arrowOf c⟩

/-- The element over an edge that an arrow from a transported object is. -/
noncomputable def ofArrow (q : Arrow F σ) : ElementCone F σ where
  val j := match j with
    | ⟨⟨0⟩⟩ => SSet.const q.1.1
    | ⟨⟨1⟩⟩ => nerveMap Stage.startMap ≫ ElementCone.simplexDiagram q.1.2
  property i j := match i, j with
    | ⟨⟨0⟩⟩, ⟨⟨0⟩⟩ => by rw [map_loops]; rfl
    | ⟨⟨1⟩⟩, ⟨⟨1⟩⟩ => by rw [map_loops]; rfl
    | ⟨⟨1⟩⟩, ⟨⟨0⟩⟩ => NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s =>
        absurd (((s.2 : ComposableArrows _ _).obj 0).left_le _
          ((s.2 : ComposableArrows _ _).obj 0).right) (show ¬ (1 : Fin 2) ≤ 0 by decide))
    | ⟨⟨0⟩⟩, ⟨⟨1⟩⟩ => by
      refine ext_of_point (ComposableArrows.mk₀ (trivialStage j₀), ComposableArrows.mk₀ step)
        (fun d s => Prod.ext ?_ ?_) (Eq.trans ?_ (q.2.trans ?_))
      · exact CategoryTheory.Functor.ext
          (fun _ => stage_eq_of_isLeast (fun t => Fin.zero_le t.down) _)
          fun _ _ _ => Subsingleton.elim _ _
      · exact CategoryTheory.Functor.ext (fun _ => path_eq_step _) fun _ _ _ => path_hom_eq _ _
      · refine congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ => (F.obj (σ.obj j₁)).map g.op q.1.2) ?_
        refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_))
        fin_cases k
        rfl
      · exact congrArg (transport F σ)
          (const_zero (X := nerve (Stage j₀)) _ (ComposableArrows.mk₀ (trivialStage j₀))).symm

/-- The elements over an edge are the objects over its start with an arrow from their
transport. -/
theorem arrowOf_bijective : Function.Bijective (arrowOf (F := F) (σ := σ)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨ofArrow, fun c => Subtype.ext (funext fun j => ?_),
    fun q => Subtype.ext (Prod.ext ?_ ?_)⟩
  · match j with
    | ⟨⟨0⟩⟩ => exact (diagram_eq_const c fun t => Fin.zero_le t.down).symm
    | ⟨⟨1⟩⟩ =>
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_)
      exact (NatTrans.naturality_apply (c.diagram j₁) _ stageEdge).symm.trans
        (congrArg ((c.diagram j₁).app d) (map_stageEdge s))
  · exact const_zero (X := nerve (Stage j₀)) _ _
  · refine (congrArg (fun g : ⦋1⦌ ⟶ ⦋1⦌ => (F.obj (σ.obj j₁)).map g.op q.1.2) ?_).trans
      (Functor.map_id_apply _ _ _)
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => by fin_cases k <;> rfl))

/-- An element restricted along an equality has the same diagrams. -/
theorem cast_diagram {J : Type v} [LinearOrder J]
    {σ σ' : EnrichedFunctor SSet.{v} (SimplicialThickening J) C} (h : σ = σ')
    (c : ElementCone F σ') (j : SimplicialThickening J) :
    HEq ((h ▸ c : ElementCone F σ).diagram j) (c.diagram j) := by
  subst h
  rfl

variable (F) {K : SSet.{v}} (p : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C)

/-- The diagrams of a face or degeneracy of an element are those of the element, restricted
along the map of stages. -/
theorem map_diagram {d d' : SimplexCategoryᵒᵖ} (g : d ⟶ d') (z : (elements F p).obj d)
    (j : SimplicialThickening (ULift.{v} (Fin (d'.unop.len + 1)))) :
    HEq (((elements F p).map g z).2.diagram j)
      (nerveMap (Stage.functor g.unop.toOrderHom.uliftMap j) ≫
        z.2.diagram ⟨g.unop.toOrderHom.uliftMap j.as⟩) :=
  cast_diagram (C := C) (F := F) (σ := p.app d' ⟨K.map g z.1⟩)
    (σ' := (SimplicialNerve C).map g (p.app d ⟨z.1⟩)) (NatTrans.naturality_apply p g ⟨z.1⟩)
    (z.2.map g.unop.toOrderHom.uliftMap) j

/-- A vertex of a face of an element is the vertex of the element. -/
theorem objectAt_map {d d' : SimplexCategoryᵒᵖ} (g : d ⟶ d') (z : (elements F p).obj d)
    (j : SimplicialThickening (ULift.{v} (Fin (d'.unop.len + 1)))) :
    HEq (objectAt ((elements F p).map g z).2 j)
      (objectAt z.2 ⟨g.unop.toOrderHom.uliftMap j.as⟩) := by
  have h : ∀ {X Y Y' : SSet.{v}} (_ : Y = Y') {f : X ⟶ Y} {f' : X ⟶ Y'} (_ : HEq f f')
      (x : X _⦋0⦌), HEq (f.app _ x) (f'.app _ x) := by
    rintro X Y _ rfl f _ ⟨⟩ x
    rfl
  refine (h ?_ (map_diagram F p g z j) _).trans (heq_of_eq ?_)
  · exact congrArg (fun s : EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin (d'.unop.len + 1)))) C => F.obj (s.obj j))
        (NatTrans.naturality_apply p g ⟨z.1⟩)
  · exact congrArg ((z.2.diagram _).app (op ⦋0⦌)) (ComposableArrows.ext₀ (functor_trivialStage _ j))

/-- **The objects of elements** are the pairs of a vertex and an object of the value there. -/
theorem vertices_bijective : Function.Bijective fun w : (elements F p) _⦋0⦌ =>
    (⟨w.1, objectAt w.2 ⟨⟨0⟩⟩⟩ : Σ k : K _⦋0⦌, (elements.value F p k) _⦋0⦌) :=
  (Equiv.sigmaCongrRight fun _ => Equiv.ofBijective _ objectAt_bijective).bijective

/-- **The arrows of elements** are the triples of an edge, an object over its start and an arrow
from the transport of that object in the value at the end. -/
theorem edges_bijective : Function.Bijective fun z : (elements F p) _⦋1⦌ =>
    (⟨z.1, arrowOf z.2⟩ : Σ a : K _⦋1⦌, Arrow F (p.app (op ⦋1⦌) ⟨a⟩)) :=
  (Equiv.sigmaCongrRight fun _ => Equiv.ofBijective _ arrowOf_bijective).bijective

/-- An arrow of elements starts at the object over the start of its edge. -/
theorem edge_source (z : (elements F p) _⦋1⦌) :
    HEq (objectAt ((elements F p).δ 1 z).2 ⟨⟨0⟩⟩) (arrowOf z.2).1.1 :=
  objectAt_map F p (SimplexCategory.δ 1).op z ⟨⟨0⟩⟩

/-- An arrow of elements ends at the end of its arrow in the value. -/
theorem edge_target (z : (elements F p) _⦋1⦌) :
    HEq (objectAt ((elements F p).δ 0 z).2 ⟨⟨0⟩⟩) ((F.obj _).δ 0 (arrowOf z.2).1.2) :=
  (objectAt_map F p (SimplexCategory.δ 0).op z ⟨⟨0⟩⟩).trans (heq_of_eq (target_arrowOf z.2).symm)

/-- The chain of stages at the last vertex with all intermediate vertices. -/
def fullChain (n : ℕ) :
    ComposableArrows (Stage (⟨⟨Fin.last n⟩⟩ : SimplicialThickening (ULift.{v} (Fin (n + 1))))) n :=
  Monotone.functor
    (f := fun i : Fin (n + 1) =>
      (⟨⟨⟨i⟩⟩, { I := Set.Ici ⟨i⟩
                 left := Set.self_mem_Ici
                 right := Fin.le_last i
                 left_le := fun _ h => h
                 le_right := fun k _ => Fin.le_last k.down }⟩ :
        Stage (⟨⟨Fin.last n⟩⟩ : SimplicialThickening (ULift.{v} (Fin (n + 1))))))
    fun _ _ h => ⟨h, fun _ _ h' => h'⟩

/-- The comparison map from a value to the fibre loses nothing, in any degree. -/
theorem fibreInclusion_injective (k : K _⦋0⦌) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((elements.fibreInclusion F p k).app d) := by
  intro x y h
  have h2 : HEq (ElementCone.ofValue (F := F) _ x) (ElementCone.ofValue (F := F) _ y) :=
    (eqRec_heq _ _).symm.trans ((Sigma.mk.inj_iff.1 (congrArg Subtype.val h)).2.trans
      (eqRec_heq _ _))
  have h3 : (elements.value F p k).map (𝟙 d) x = (elements.value F p k).map (𝟙 d) y :=
    congrArg (fun c => (c.diagram ⟨⟨Fin.last d.unop.len⟩⟩).app d (fullChain.{v} d.unop.len))
      (eq_of_heq h2)
  rwa [Functor.map_id_apply, Functor.map_id_apply] at h3

/-- The comparison map lies over its vertex. -/
theorem fibreInclusion_proj (k : K _⦋0⦌) :
    elements.fibreInclusion F p k ≫ (fibre (elements.proj F p) k).ι ≫ elements.proj F p =
      SSet.const k := by
  ext d x
  change K.map (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op k = K.map (d.unop.const _ 0).op k
  rfl

/-- **If the value at a vertex is a category, the fibre over the vertex is that category**: the
comparison map is bijective in every degree. -/
theorem fibreInclusion_bijective (k : K _⦋0⦌) {D : Type v} [SmallCategory D]
    (i : elements.value F p k ≅ nerve D) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((elements.fibreInclusion F p k).app d) :=
  ⟨fibreInclusion_injective F p k d,
    FurtherTheory.InfinityCat.fibreInclusion_surjective F p k i d⟩

/-- **The elements of a diagram of points are its shape.** -/
theorem proj_bijective [∀ (c : C) (d : SimplexCategoryᵒᵖ), Unique ((F.obj c).obj d)]
    (d : SimplexCategoryᵒᵖ) : Function.Bijective ((elements.proj F p).app d) := by
  have h : ∀ (c : C) {A : SSet.{v}} (f g : A ⟶ F.obj c), f = g := fun c _ f g =>
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ =>
      Subsingleton.elim (α := (F.obj c).obj d) _ _
  refine ⟨?_, fun b => ⟨⟨b, fun j =>
    { app := fun d => ↾fun _ => (default : (F.obj _).obj d)
      naturality := fun _ d _ => ConcreteCategory.hom_ext _ _ fun _ =>
        Subsingleton.elim (α := (F.obj _).obj d) _ _ }, fun _ _ => h _ _ _⟩, rfl⟩⟩
  rintro ⟨b, c⟩ ⟨b', c'⟩ (rfl : b = b')
  exact congrArg (Sigma.mk b) (Subtype.ext (funext fun j => h _ _ _))

section Constant

/-- The nerve of the ordered set `0 < 1`. -/
abbrev arrow : SSet.{0} := nerve (Fin 2)

/-- The diagram on a point that is constant at `arrow`. -/
noncomputable def atArrow :
    SSet.uliftFunctor.{1, 0}.obj (Δ[0] : SSet.{0}) ⟶ SimplicialNerve SSet.{0} :=
  SSet.const (CoherentNerve.ofOrderFunctor ((Functor.const (ULift.{0} (Fin 1))).obj arrow))

/-- The simplicial sets, as values of the identity functor. -/
noncomputable def idFunctor : EnrichedFunctor SSet.{0} SSet.{0} SSet.{0} :=
  EnrichedFunctor.id SSet SSet

/-- The object of `arrow` that a vertex of elements of the constant diagram is. -/
noncomputable def objectOf (w : (elements idFunctor atArrow) _⦋0⦌) : arrow _⦋0⦌ :=
  (w.2.diagram ⟨⟨0⟩⟩).app _ (ComposableArrows.mk₀ (trivialStage _))

/-- The vertex of the point. -/
def pt : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- The element that is constant at an object of `arrow`. -/
noncomputable def elementAt (i : Fin 2) : (elements idFunctor atArrow) _⦋0⦌ :=
  ((elements.fibreInclusion idFunctor atArrow pt).app (op ⦋0⦌) (ComposableArrows.mk₀ i)).1

theorem objectOf_elementAt (i : Fin 2) : objectOf (elementAt i) = ComposableArrows.mk₀ i := by
  have h := cast_diagram
    (NatTrans.naturality_apply atArrow (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 ≫ 𝟙 _).op ⟨pt⟩)
    (ElementCone.ofValue (F := idFunctor) _ (d := op ⦋0⦌) (ComposableArrows.mk₀ i)) ⟨⟨0⟩⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (eq_of_heq h) (op ⦋0⦌)) _).trans ?_
  exact ComposableArrows.ext₀ rfl

/-- The transport along an edge of the constant diagram is the identity. -/
theorem transport_id (b : (Δ[0] : SSet.{0}) _⦋1⦌)
    (σ : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin 2))) SSet.{0})
    (hσ : σ = atArrow.app _ ⟨b⟩) (x : (idFunctor.obj (σ.obj j₀)) _⦋0⦌) :
    HEq ((evalMap (idFunctor.obj (σ.obj j₀)) (idFunctor.obj (σ.obj j₁))).app (op ⦋0⦌)
      (x, (σ.map j₀ j₁ ≫ idFunctor.map _ _).app (op ⦋0⦌) (ComposableArrows.mk₀ step))) x := by
  subst hσ
  let v := CoherentNerve.ofOrderFunctor ((Functor.const (ULift.{0} (Fin 1))).obj arrow)
  let f := SimplicialThickening.functor
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap
  have h : f.map j₀ j₁ ≫ v.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩ = toUnit _ ≫ eId SSet (v.obj ⟨⟨0⟩⟩) :=
    (congrArg (· ≫ _) (ElementCone.point_hom_eq (f.map j₀ j₁))).trans
      ((Category.assoc _ _ _).trans (congrArg (toUnit _ ≫ ·) (v.map_id ⟨⟨0⟩⟩)))
  have h' : ((atArrow.app (op ⦋1⦌) ⟨b⟩).map j₀ j₁ ≫ idFunctor.map _ _) =
      toUnit _ ≫ eId SSet arrow := (Category.comp_id _).trans h
  refine heq_of_eq ((congrArg (fun m : (j₀ ⟶[SSet] j₁) ⟶ sHom arrow arrow =>
    (evalMap arrow arrow).app (op ⦋0⦌) (show (arrow ⊗ sHom arrow arrow : SSet.{0}).obj (op ⦋0⦌) from
      (x, m.app (op ⦋0⦌) (ComposableArrows.mk₀ step)))) h').trans ?_)
  rfl

/-- An edge of elements of the constant diagram goes along an edge of `arrow`. -/
theorem exists_arrow (z : (elements idFunctor atArrow) _⦋1⦌) :
    ∃ e : arrow _⦋1⦌, arrow.δ 1 e = objectOf ((elements idFunctor atArrow).δ 1 z) ∧
      arrow.δ 0 e = objectOf ((elements idFunctor atArrow).δ 0 z) :=
  ⟨(arrowOf z.2).1.2, (arrowOf z.2).2.trans ((eq_of_heq (transport_id z.1 _ rfl _)).trans
    (eq_of_heq (edge_source idFunctor atArrow z)).symm),
    (eq_of_heq (edge_target idFunctor atArrow z)).symm⟩

/-- There is an edge from the element `0` to the element `1`. -/
theorem exists_edge_zero_one :
    ∃ z : (elements idFunctor atArrow) _⦋1⦌,
      (elements idFunctor atArrow).δ 1 z = elementAt 0 ∧
        (elements idFunctor atArrow).δ 0 z = elementAt 1 := by
  let f : ComposableArrows (Fin 2) 1 := ComposableArrows.mk₁ (homOfLE (Fin.zero_le (1 : Fin 2)))
  refine ⟨((elements.fibreInclusion idFunctor atArrow pt).app (op ⦋1⦌) f).1, ?_, ?_⟩
  · exact congrArg Subtype.val ((δ_naturality_apply
      (elements.fibreInclusion idFunctor atArrow pt) (n := 0) 1 f).symm.trans
      (congrArg ((elements.fibreInclusion idFunctor atArrow pt).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl :
          (arrow.δ 1 f : ComposableArrows (Fin 2) 0) = ComposableArrows.mk₀ 0)))
  · exact congrArg Subtype.val ((δ_naturality_apply
      (elements.fibreInclusion idFunctor atArrow pt) (n := 0) 0 f).symm.trans
      (congrArg ((elements.fibreInclusion idFunctor atArrow pt).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl :
          (arrow.δ 0 f : ComposableArrows (Fin 2) 0) = ComposableArrows.mk₀ 1)))

/-- There is no edge from the element `1` to the element `0`. -/
theorem not_exists_edge_one_zero :
    ¬ ∃ z : (elements idFunctor atArrow) _⦋1⦌,
      (elements idFunctor atArrow).δ 1 z = elementAt 1 ∧
        (elements idFunctor atArrow).δ 0 z = elementAt 0 := by
  rintro ⟨z, h₁, h₀⟩
  obtain ⟨e, he₁, he₀⟩ := exists_arrow z
  rw [h₁, objectOf_elementAt] at he₁
  rw [h₀, objectOf_elementAt] at he₀
  obtain ⟨x, y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hx : x = 1 := congrArg ComposableArrows.left he₁
  have hy : y = 0 := congrArg ComposableArrows.left he₀
  subst hx hy
  exact absurd (leOfHom φ) (by decide)

end Constant

/-! ### Paths in a triangle -/

section Paths

/-- The simplicial thickening of `0 < 1 < 2`. -/
abbrev Path3 : Type := SimplicialThickening (ULift.{0} (Fin 3))

/-- The paths from the first vertex, as a simplicial functor: a path transports by composition. -/
noncomputable def pathsFrom : EnrichedFunctor SSet.{0} Path3 SSet.{0} where
  obj j := (⟨⟨0⟩⟩ : Path3) ⟶[SSet] j
  map i j := MonoidalClosed.curry (eComp SSet (⟨⟨0⟩⟩ : Path3) i j)
  map_id i := by
    let X : SSet.{0} := (⟨⟨0⟩⟩ : Path3) ⟶[SSet] i
    have h := MonoidalClosed.uncurry_natural_left (A := X) (eId SSet i)
      (MonoidalClosed.curry (eComp SSet (⟨⟨0⟩⟩ : Path3) i i))
    have h' : X ◁ eId SSet i ≫ eComp SSet (⟨⟨0⟩⟩ : Path3) i i = (ρ_ X).hom := by
      rw [← cancel_epi (ρ_ X).inv, Iso.inv_hom_id]
      exact e_comp_id SSet (⟨⟨0⟩⟩ : Path3) i
    exact MonoidalClosed.uncurry_injective (h.trans ((congrArg (X ◁ eId SSet i ≫ ·)
      (MonoidalClosed.uncurry_curry _)).trans (h'.trans (by rfl))))
  map_comp i j k := by
    refine MonoidalClosed.uncurry_injective ?_
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    obtain ⟨(a : ComposableArrows _ _), (b : ComposableArrows _ _), (c : ComposableArrows _ _)⟩ := x
    exact CategoryTheory.Functor.ext (fun l => SimplicialThickening.hom_ext _ _ _ _ fun t =>
      (or_assoc).symm) fun _ _ _ => path_hom_eq _ _

/-- The map from a standard simplex to the coherent nerve at a simplex. -/
noncomputable def classifying {n : SimplexCategory} {C : Type u} [Category.{v} C]
    [SimplicialCategory C] (s : (SimplicialNerve C).obj (op n)) :
    SSet.uliftFunctor.{u, v}.obj (SSet.stdSimplex.{v}.obj n) ⟶ SimplicialNerve C where
  app _ := ↾fun g => (SimplicialNerve C).map (stdSimplex.objEquiv g.down).op s
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun g =>
    Functor.map_comp_apply (SimplicialNerve C) (stdSimplex.objEquiv g.down).op f s

/-- The nondegenerate top simplex. -/
def top (n : ℕ) : (Δ[n] : SSet.{v}) _⦋n⦌ := stdSimplex.objEquiv.symm (𝟙 _)

/-- The classifying map takes the top simplex to its simplex. -/
theorem classifying_top {n : ℕ} {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (s : (SimplicialNerve C) _⦋n⦌) : (classifying s).app (op ⦋n⦌) ⟨top n⟩ = s := by
  change (SimplicialNerve C).map
    (stdSimplex.objEquiv (stdSimplex.objEquiv.{v}.symm (𝟙 ⦋n⦌))).op s = s
  rw [Equiv.apply_symm_apply, op_id, Functor.map_id_apply]

/-- The path through all vertices up to a given one. -/
def initialPath (r : Path3) : (⟨⟨0⟩⟩ : Path3) ⟶ r where
  I := Set.Iic r.as
  left := Fin.zero_le r.as.down
  right := le_refl r.as
  left_le k _ := Fin.zero_le k.down
  le_right _ h := h

/-- A stage gives a path from the first vertex: all vertices up to its start, then its path. -/
def stagePath (j : Path3) : Stage j ⥤ ((⟨⟨0⟩⟩ : Path3) ⟶ j) where
  obj a := initialPath a.start ≫ a.path
  map {a b} h := ⟨⟨⟨fun t ht => by
    rcases le_total t b.start.as with hb | hb
    · exact Or.inl hb
    · rcases ht with ht | ht
      · exact Or.inl (le_trans ht (leOfHom h).1)
      · exact Or.inr ((leOfHom h).2 t ht hb)⟩⟩⟩
  map_id _ := path_hom_eq _ _
  map_comp _ _ := path_hom_eq _ _

/-- The universal element of the paths from the first vertex of the triangle. -/
noncomputable def universalElement :
    ElementCone pathsFrom (EnrichedFunctor.id SSet Path3) :=
  ⟨fun j => nerveMap (stagePath j), fun i j => by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    obtain ⟨(a : ComposableArrows _ _), (b : ComposableArrows _ _)⟩ := x
    exact CategoryTheory.Functor.ext (fun l => SimplicialThickening.hom_ext _ _ _ _ fun t =>
      (or_assoc).symm) fun _ _ _ => path_hom_eq _ _⟩

/-- Over the triangle of paths there is an element: its diagram at the last vertex has an arrow
from the direct path to the composite, the direction of the homotopy. -/
theorem exists_elements_triangle :
    ∃ z : (elements pathsFrom (classifying (n := ⦋2⦌) (EnrichedFunctor.id SSet Path3))) _⦋2⦌,
      z.1 = top 2 :=
  ⟨⟨top 2, (classifying_top (n := 2) (EnrichedFunctor.id SSet Path3)).symm ▸ universalElement⟩,
    rfl⟩

/-- The path through all three vertices. -/
def longPath : (⟨⟨0⟩⟩ : Path3) ⟶ ⟨⟨2⟩⟩ where
  I := Set.univ
  left := trivial
  right := trivial
  left_le k _ := Fin.zero_le k.down
  le_right k _ := Fin.le_last k.down

/-- An element is a coherent transformation and need not be strict.  In the triangle the two paths
from the first to the last vertex act in the same way on `ι : j ↦ {i ≤ j}`, which is therefore no
resolution of itself; over the triangle of paths, where they transport the first object differently,
there is the universal element but no strict transformation. -/
theorem not_isResolution_below :
    ¬ IsResolution (J := ULift.{0} (Fin 3)) (fun j => nerve (Set.Iic j.as)) belowAct ∧
      Nonempty (ElementCone pathsFrom (EnrichedFunctor.id SSet Path3)) ∧
      IsEmpty (Transformation pathsFrom (EnrichedFunctor.id SSet Path3)) := by
  refine ⟨?_, ⟨universalElement⟩, ⟨fun τ => ?_⟩⟩
  · rintro ⟨-, -, -, h⟩
    let x : (nerve (Set.Iic (⟨0⟩ : ULift.{0} (Fin 3)))) _⦋0⦌ :=
      ComposableArrows.mk₀ ⟨⟨0⟩, Set.self_mem_Iic⟩
    let P : (⟨⟨0⟩⟩ : Path3) ⟶ ⟨⟨2⟩⟩ :=
      ((Stage.direct (⟨⟨2⟩⟩ : Path3)).obj ⟨⟨0⟩, Fin.zero_le 2⟩).path
    obtain ⟨g, -, hg⟩ := h ⟨⟨0⟩⟩ ⟨⟨0⟩⟩ ⟨⟨2⟩⟩ (op ⦋0⦌) x (ComposableArrows.mk₀ P) x
      (ComposableArrows.mk₀ longPath) le_rfl (ComposableArrows.ext₀ rfl)
    have h₁ : (⟨1⟩ : ULift.{0} (Fin 3)) ∈ P.I :=
      cast (congrArg (fun y : ComposableArrows ((⟨⟨0⟩⟩ : Path3) ⟶ ⟨⟨2⟩⟩) 0 =>
        (⟨1⟩ : ULift.{0} (Fin 3)) ∈ y.left.I) hg) (Or.inr trivial)
    rcases h₁ with h₁ | h₁
    · exact absurd (congrArg ULift.down h₁) (show ¬ (1 : Fin 3) = 0 by decide)
    · exact absurd (congrArg ULift.down h₁) (show ¬ (1 : Fin 3) = 2 by decide)
  · let z (k : Fin 3) : Set.Iic (⟨k⟩ : ULift.{0} (Fin 3)) := ⟨⟨0⟩, Fin.zero_le k⟩
    let v : (⟨⟨0⟩⟩ : Path3) ⟶ ⟨⟨0⟩⟩ :=
      ((τ.1 ⟨⟨0⟩⟩).app (op ⦋0⦌) (ComposableArrows.mk₀ (z 0)) : ComposableArrows _ 0).left
    let w : (⟨⟨0⟩⟩ : Path3) ⟶ ⟨⟨2⟩⟩ :=
      ((τ.1 ⟨⟨2⟩⟩).app (op ⦋0⦌) (ComposableArrows.mk₀ (z 2)) : ComposableArrows _ 0).left
    have h (P : (⟨⟨0⟩⟩ : Path3) ⟶ ⟨⟨2⟩⟩) : w = v ≫ P := by
      let x : (nerve (Set.Iic (⟨0⟩ : ULift.{0} (Fin 3))) ⊗ ((⟨⟨0⟩⟩ : Path3) ⟶[SSet] ⟨⟨2⟩⟩) :
          SSet.{0}).obj (op ⦋0⦌) := (ComposableArrows.mk₀ (z 0), ComposableArrows.mk₀ P)
      have hx : ComposableArrows.mk₀ (z 2) =
          (belowAct (⟨⟨0⟩⟩ : Path3) ⟨⟨2⟩⟩).app (op ⦋0⦌) x := ComposableArrows.ext₀ rfl
      exact congrArg (fun y : ComposableArrows ((⟨⟨0⟩⟩ : Path3) ⟶ ⟨⟨2⟩⟩) 0 => y.left)
        ((congrArg ((τ.1 ⟨⟨2⟩⟩).app (op ⦋0⦌)) hx).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (τ.2 ⟨⟨0⟩⟩ ⟨⟨2⟩⟩) (op ⦋0⦌)) x))
    have h₁ : (⟨1⟩ : ULift.{0} (Fin 3)) ∈ w.I := h longPath ▸ Or.inr trivial
    rw [h ((Stage.direct (⟨⟨2⟩⟩ : Path3)).obj (z 2)).path] at h₁
    rcases h₁ with h₁ | h₁ | h₁
    · exact absurd (v.le_right _ h₁) (show ¬ (1 : Fin 3) ≤ 0 by decide)
    · exact absurd (congrArg ULift.down h₁) (show ¬ (1 : Fin 3) = 0 by decide)
    · exact absurd (congrArg ULift.down h₁) (show ¬ (1 : Fin 3) = 2 by decide)

/-- Over a vertex, where `ι` is a point, an element is an object of the value and not an arrow.  The
arrow `0 < 1` contracts to the point but is no resolution of it, as a resolution has only the arrows
that the order and the mapping objects make. -/
theorem not_isResolution_arrow :
    ¬ IsResolution (J := ULift.{0} (Fin 1)) (fun _ => nerve (Fin 2)) (fun _ _ => fst _ _) ∧
      ∀ σ : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin 1))) SSet.{0},
        Function.Bijective fun c : ElementCone idFunctor σ => objectAt c ⟨⟨0⟩⟩ := by
  refine ⟨?_, fun _ => objectAt_bijective⟩
  rintro ⟨-, -, ⟨π, -, hs⟩, -⟩
  obtain ⟨s, h, -, h₀, h₁, hh⟩ := hs ⟨⟨0⟩⟩
  have key (x : (nerve (Fin 2)) _⦋0⦌) : s.app _ ((π ⟨⟨0⟩⟩).app _ x) = x := by
    obtain ⟨i, y, f, hf⟩ := hh x
    have hf' : SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h) = (nerve (Fin 2)).σ 0 y := hf
    have e₁ := δ_one_component h x
    have e₀ := δ_zero_component h x
    rw [hf', h₀] at e₁
    rw [hf', h₁] at e₀
    exact e₁.symm.trans ((SSet.δ_comp_σ_succ_apply (i := 0) y).trans
      ((SSet.δ_comp_σ_self_apply (i := 0) y).symm.trans e₀))
  have hπ (x y : (nerve (Fin 2)) _⦋0⦌) : (π ⟨⟨0⟩⟩).app (op ⦋0⦌) x = (π ⟨⟨0⟩⟩).app (op ⦋0⦌) y :=
    ComposableArrows.ext₀ (Subsingleton.elim _ _)
  have h₂ : (ComposableArrows.mk₀ 0 : ComposableArrows (Fin 2) 0) = ComposableArrows.mk₀ 1 :=
    (key _).symm.trans ((congrArg (s.app _) (hπ _ _)).trans (key _))
  exact absurd (congrArg (fun x : ComposableArrows (Fin 2) 0 => x.obj 0) h₂)
    (show ¬ (0 : Fin 2) = 1 by decide)

/-- Over an edge `ι` ends in the arrow `0 < 1`, so an edge of elements of a constant diagram may go
along an arrow of the value.  The constant functor at a point, whose transformations have the same
object at both ends, is therefore no resolution of `ι`, although the mapping objects act freely. -/
theorem not_isResolution_point :
    ¬ IsResolution (J := ULift.{0} (Fin 2)) (fun _ => 𝟙_ SSet.{0}) (fun _ _ => toUnit _) ∧
      ∃ z : (elements idFunctor atArrow) _⦋1⦌,
        (elements idFunctor atArrow).δ 1 z = elementAt 0 ∧
          (elements idFunctor atArrow).δ 0 z = elementAt 1 := by
  refine ⟨?_, exists_edge_zero_one⟩
  rintro ⟨-, -, ⟨π, -, hs⟩, -⟩
  obtain ⟨s, -, hs, -⟩ := hs j₁
  have key (k : Set.Iic (⟨1⟩ : ULift.{0} (Fin 2))) :
      (ComposableArrows.mk₀ k : ComposableArrows _ 0) =
        (π j₁).app (op ⦋0⦌) (s.app (op ⦋0⦌) (ComposableArrows.mk₀ k)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) _).symm
  have h := (key ⟨⟨0⟩, Fin.zero_le (1 : Fin 2)⟩).trans (key ⟨⟨1⟩, Set.self_mem_Iic⟩).symm
  exact absurd (congrArg (fun x : ComposableArrows (Set.Iic (⟨1⟩ : ULift.{0} (Fin 2))) 0 =>
    (x.obj 0).1.down) h) (show ¬ (0 : Fin 2) = 1 by decide)

/-- The edge of the coherent nerve of paths along the long path. -/
noncomputable def longEdge : (SimplicialNerve Path3) _⦋1⦌ :=
  (CoherentNerve.ofNerve Path3).app (op ⦋1⦌) (ComposableArrows.mk₁ longPath)

/-- The element underlying an edge of elements over the long edge. -/
noncomputable def overLongEdge (z : (elements pathsFrom (classifying longEdge)) _⦋1⦌)
    (hz : z.1 = top 1) :
    ElementCone pathsFrom
      (show EnrichedFunctor SSet (SimplicialThickening (ULift.{0} (Fin 2))) Path3 from longEdge) :=
  cast (congrArg (ElementCone pathsFrom)
    ((congrArg (fun b => (classifying longEdge).app _ ⟨b⟩) hz).trans
      (classifying_top longEdge))) z.2

/-- Over an edge whose transport is not an identity, an edge of elements goes from the
transported object to its end: over the long path it ends at a path through `1`. -/
theorem edge_above_long_path (z : (elements pathsFrom (classifying longEdge)) _⦋1⦌)
    (hz : z.1 = top 1) :
    (⟨1⟩ : ULift.{0} (Fin 3)) ∈
      (objectAt (overLongEdge z hz) j₁ : ComposableArrows ((⟨⟨0⟩⟩ : Path3) ⟶ ⟨⟨2⟩⟩) 0).left.I := by
  obtain ⟨e, h₁, h₀⟩ := exists_transport_edge (overLongEdge z hz)
  rw [← h₀]
  obtain ⟨P, Q, φ, rfl⟩ := ComposableArrows.mk₁_surjective (e : ComposableArrows _ 1)
  have hP := congrArg (fun w : ComposableArrows ((⟨⟨0⟩⟩ : Path3) ⟶ ⟨⟨2⟩⟩) 0 =>
    (⟨1⟩ : ULift.{0} (Fin 3)) ∈ w.left.I) h₁
  have h1P : (⟨1⟩ : ULift.{0} (Fin 3)) ∈ P.I := cast hP.symm (Or.inr trivial)
  exact φ.1.1.1 h1P

end Paths

/-! ### Diagrams of infinity-categories -/

/-- In an element of a diagram of infinity-categories the arrow between two stages with the same
start is an equivalence: the images of an object along two paths are equivalent, and only the
arrows that change the start carry information. -/
theorem isInvertibleEdge_diagram {J : Type v} [LinearOrder J]
    {σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) CatObj.{v}}
    (c : ElementCone CatObj.forget σ) {r j : SimplicialThickening J} {P Q : r ⟶ j} (f : P ⟶ Q) :
    (σ.obj j).carrier.IsInvertibleEdge ((c.diagram j).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (homOfLE (⟨le_rfl, fun _ ht _ => f.1.1.1 ht⟩ :
        @LE.le (Stage j) _ ⟨r, P⟩ ⟨r, Q⟩)))) := by
  let v := (nerve (Stage r)).σ 0 (ComposableArrows.mk₀ (trivialStage r))
  let w : (r ⟶[SSet] j) _⦋1⦌ := ComposableArrows.mk₁ f
  have hv : (σ.obj r).carrier.IsInvertibleEdge ((c.diagram r).app (op ⦋1⦌) v) := by
    have h : (c.diagram r).app (op ⦋1⦌) v = (σ.obj r).carrier.σ 0 (objectAt c r) :=
      σ_naturality_apply (c.diagram r) (n := 0) 0 _
    rw [h]
    exact ⟨(Edge.InvStruct.invStructId (objectAt c r)).ofEq rfl⟩
  have h : (c.diagram j).app (op ⦋1⦌) ((Stage.act r j).app (op ⦋1⦌) (v, w)) =
      CatObj.act ((σ.map r j).app (op ⦋1⦌) w) ((c.diagram r).app (op ⦋1⦌) v) :=
    congrArg (fun φ : (nerve (Stage r) ⊗ (r ⟶[SSet] j) : SSet.{v}) ⟶ CatObj.forget.obj (σ.obj j) =>
      φ.app (op ⦋1⦌) (show (nerve (Stage r) ⊗ (r ⟶[SSet] j) : SSet.{v}).obj (op ⦋1⦌) from (v, w)))
      (c.diagram_act r j)
  refine cast (congrArg (σ.obj j).carrier.IsInvertibleEdge (h.symm.trans
    (congrArg ((c.diagram j).app (op ⦋1⦌)) ?_))) (CatObj.isInvertibleEdge_act _ hv)
  refine CategoryTheory.Functor.ext (fun k => ?_) fun _ _ _ => Subsingleton.elim _ _
  fin_cases k <;> exact congrArg (Sigma.mk r) (Category.id_comp _)

/-- In an element of a diagram of infinity-categories two families of stages with the same starts
have equivalent diagrams. -/
theorem areNaturallyEquivalent_diagram {J : Type v} [LinearOrder J]
    {σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) CatObj.{v}}
    (c : ElementCone CatObj.forget σ) {j : SimplicialThickening J} {D : Type v} [SmallCategory D]
    {G G' : D ⥤ Stage j} (α : G ⟶ G') (h : ∀ d, (G.obj d).start = (G'.obj d).start) :
    AreNaturallyEquivalent (nerveMap G ≫ c.diagram j) (nerveMap G' ≫ c.diagram j) := by
  refine ⟨nerveHomotopy α ≫ c.diagram j, by rw [ι₀_nerveHomotopy_assoc],
    by rw [ι₁_nerveHomotopy_assoc], fun d => ?_⟩
  have : Quasicategory (CatObj.forget.obj (σ.obj j)) := (σ.obj j).property
  obtain ⟨d, rfl⟩ := nerveEquiv.symm.surjective d
  refine (isInvertibleEdge_iff_edge _).2 ?_
  have key : ∀ {a a' : Stage j} (f : a ⟶ a') (_ : a.start = a'.start),
      (σ.obj j).carrier.IsInvertibleEdge ((c.diagram j).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
    rintro ⟨r, P⟩ ⟨_, Q⟩ f rfl
    exact isInvertibleEdge_diagram c (P := P) (Q := Q)
      ⟨⟨⟨fun t ht => (leOfHom f).2 t ht (P.left_le t ht)⟩⟩⟩
  have h' := key (α.app d) (h d)
  rw [← component_nerveHomotopy α d] at h'
  exact h'

/-- **An element of a diagram of infinity-categories is a natural transformation from
`ι : j ↦ {i ≤ j}` up to equivalence**: its diagrams are equivalent to diagrams on the ordered sets
`{i ≤ j}`, and these are compatible with the transports up to equivalence. -/
theorem exists_diagrams_below {J : Type v} [LinearOrder J]
    {σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) CatObj.{v}}
    (c : ElementCone CatObj.forget σ) :
    ∃ τ : ∀ j : SimplicialThickening J, nerve (Set.Iic j.as) ⟶ CatObj.forget.obj (σ.obj j),
      (∀ j, AreNaturallyEquivalent (nerveMap (Stage.startBelow j) ≫ τ j) (c.diagram j)) ∧
      ∀ i j, AreNaturallyEquivalent (belowAct i j ≫ τ j)
        ((τ i ⊗ₘ (σ.map i j ≫ CatObj.forget.map (σ.obj i) (σ.obj j))) ≫
          evalMap (CatObj.forget.obj (σ.obj i)) (CatObj.forget.obj (σ.obj j))) := by
  refine ⟨fun j => nerveMap (Stage.direct j) ≫ c.diagram j, fun j => ?_, fun i j => ?_⟩
  · exact areNaturallyEquivalent_diagram c (Stage.ofDirect j) fun _ => rfl
  · let α : belowExtend i j ⋙ Stage.direct j ⟶
        (Stage.direct i).prod (𝟭 (i ⟶ j)) ⋙ Stage.extend i j :=
      { app := fun x => homOfLE ⟨le_rfl, by
          rintro _ (rfl | rfl) _
          exacts [Or.inl (Or.inl rfl), Or.inr x.2.right]⟩ }
    refine cast (congrArg₂ AreNaturallyEquivalent rfl ?_)
      ((areNaturallyEquivalent_diagram c α fun _ => rfl).comp_left
        (nerveProdMap (Set.Iic i.as) (i ⟶ j)))
    exact (congrArg ((nerveMap (Stage.direct i) ⊗ₘ 𝟙 _) ≫ ·) (c.diagram_act i j)).trans
      ((tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans (by rw [Category.id_comp]))

/-- A resolution of `ι : j ↦ {i ≤ j}` is a simplicial functor: its simplicial sets are the values of
one, and its action is the transport of that functor. -/
theorem exists_functor_of_isResolution {J : Type v} [LinearOrder J]
    {Q : SimplicialThickening J → SSet.{v}}
    {act : ∀ i j : SimplicialThickening J, Q i ⊗ (i ⟶[SSet] j) ⟶ Q j} (hQ : IsResolution Q act) :
    ∃ (G : EnrichedFunctor SSet.{v} (SimplicialThickening J) SSet.{v}) (e : ∀ j, G.obj j ≅ Q j),
      ∀ i j, act i j = ((e i).inv ⊗ₘ G.map i j) ≫ evalMap (G.obj i) (G.obj j) ≫ (e j).hom := by
  let G : EnrichedFunctor SSet.{v} (SimplicialThickening J) SSet.{v} :=
    { obj := Q
      map := fun i j => MonoidalClosed.curry (act i j)
      map_id := fun j => by
        have h := MonoidalClosed.uncurry_natural_left (A := Q j) (eId SSet j)
          (MonoidalClosed.curry (act j j))
        exact MonoidalClosed.uncurry_injective (h.trans ((congrArg (Q j ◁ eId SSet j ≫ ·)
          (MonoidalClosed.uncurry_curry _)).trans ((hQ.1 j).trans (by rfl))))
      map_comp := fun i j k => by
        refine MonoidalClosed.uncurry_injective ?_
        refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
        obtain ⟨a, b, c⟩ := x
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hQ.2.1 i j k) d)
          (show ((Q i ⊗ (i ⟶[SSet] j)) ⊗ (j ⟶[SSet] k) : SSet.{v}).obj d from ((a, b), c))).symm }
  exact ⟨G, fun j => Iso.refl _, fun i j => (MonoidalClosed.uncurry_curry (act i j)).symm.trans rfl⟩

/-- For a diagram of infinity-categories a strict natural transformation from a resolution of
`ι : j ↦ {i ≤ j}` is, up to equivalence, a natural transformation from `ι`. -/
theorem exists_transformation_of_isResolution {J : Type v} [LinearOrder J]
    {Q : SimplicialThickening J → SSet.{v}}
    {act : ∀ i j : SimplicialThickening J, Q i ⊗ (i ⟶[SSet] j) ⟶ Q j} (hQ : IsResolution Q act)
    {σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) CatObj.{v}}
    (c : ∀ j, Q j ⟶ CatObj.forget.obj (σ.obj j))
    (hc : ∀ i j, act i j ≫ c j =
      (c i ⊗ₘ (σ.map i j ≫ CatObj.forget.map (σ.obj i) (σ.obj j))) ≫
        evalMap (CatObj.forget.obj (σ.obj i)) (CatObj.forget.obj (σ.obj j))) :
    ∃ (π : ∀ j, Q j ⟶ nerve (Set.Iic j.as))
      (τ : ∀ j, nerve (Set.Iic j.as) ⟶ CatObj.forget.obj (σ.obj j)),
      (∀ i j, act i j ≫ π j = π i ▷ _ ≫ belowAct i j) ∧
      (∀ j, AreNaturallyEquivalent (π j ≫ τ j) (c j)) ∧
      ∀ i j, AreNaturallyEquivalent (belowAct i j ≫ τ j)
        ((τ i ⊗ₘ (σ.map i j ≫ CatObj.forget.map (σ.obj i) (σ.obj j))) ≫
          evalMap (CatObj.forget.obj (σ.obj i)) (CatObj.forget.obj (σ.obj j))) := by
  obtain ⟨-, -, ⟨π, hπ, hs⟩, -⟩ := hQ
  choose s h hsπ h₀ h₁ hh using hs
  have key (j : SimplicialThickening J) : AreNaturallyEquivalent (π j ≫ s j ≫ c j) (c j) := by
    refine ⟨h j ≫ c j, by rw [reassoc_of% h₀], by rw [reassoc_of% h₁], fun x => ?_⟩
    have : Quasicategory (CatObj.forget.obj (σ.obj j)) := (σ.obj j).property
    refine (isInvertibleEdge_iff_edge _).2 ?_
    obtain ⟨i, y, f, hf⟩ := hh j x
    have hv : (σ.obj i).carrier.IsInvertibleEdge ((c i).app (op ⦋1⦌) ((Q i).σ 0 y)) := by
      have e : (c i).app (op ⦋1⦌) ((Q i).σ 0 y) = (σ.obj i).carrier.σ 0 ((c i).app _ y) :=
        σ_naturality_apply (c i) (n := 0) 0 _
      rw [e]
      exact ⟨(Edge.InvStruct.invStructId ((c i).app _ y)).ofEq rfl⟩
    have e : SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h j ≫ c j) =
        CatObj.act ((σ.map i j).app (op ⦋1⦌) f) ((c i).app (op ⦋1⦌) ((Q i).σ 0 y)) := by
      have e₁ : SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h j ≫ c j) =
          (c j).app (op ⦋1⦌) (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h j)) := rfl
      rw [e₁, hf]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hc i j) (op ⦋1⦌))
        (show (Q i ⊗ (i ⟶[SSet] j) : SSet.{v}).obj (op ⦋1⦌) from ((Q i).σ 0 y, f))
    exact cast (congrArg (σ.obj j).carrier.IsInvertibleEdge e.symm)
      (CatObj.isInvertibleEdge_act _ hv)
  refine ⟨π, fun j => s j ≫ c j, hπ, key, fun i j => ?_⟩
  refine cast (congrArg₂ AreNaturallyEquivalent ?_ ?_) ((key j).comp_left (s i ▷ _ ≫ act i j))
  · simp only [Category.assoc]
    rw [reassoc_of% (hπ i j), ← comp_whiskerRight_assoc, hsπ, id_whiskerRight, Category.id_comp]
  · rw [Category.assoc, hc]
    exact (congrArg (· ≫ _) (tensorHom_id (s i) _).symm).trans
      ((tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans (by rw [Category.id_comp]))

/-- For a diagram of infinity-categories the projection of the elements is a coCartesian
fibration. -/
theorem isCoCartesianFibration_proj {K : SSet.{v}}
    (p : SSet.uliftFunctor.{v + 1, v}.obj K ⟶ CatInfty.{v}) :
    IsCoCartesianFibration (elements.proj CatObj.forget p) :=
  isCoCartesianFibration_catElementsProj p

/-- **The simplices of elements are the source's pairs.**  Up to equivalence over the base, a map
from the nerve of an ordered set `I` to the elements, such as a simplex for `I = [n]`, is a map `v`
to the shape with a morphism from `ι : j ↦ {i ≤ j}` to the diagram along `v`, in the homotopy
category of the infinity-category of functors from `I` to infinity-categories. -/
theorem exists_elementTransformations {K : SSet.{0}}
    (p : SSet.uliftFunctor.{1, 0}.obj K ⟶ CatInfty.{0}) {I : Type} [PartialOrder I]
    (v : nerve I ⟶ K) :
    ∃ Φ : {a : nerve I ⟶ elements CatObj.forget p // a ≫ elements.proj CatObj.forget p = v} →
        (Truncated.HomotopyCategory.mk (V := (truncation 2).obj
              (sHom (SSet.uliftFunctor.{1, 0}.obj (nerve I)) CatInfty.{0}))
            (MapEdge.mapVertex
              (strictDiagram (FurtherTheory.ArrowCategory.overDiagram I))) ⟶
          Truncated.HomotopyCategory.mk
            (MapEdge.mapVertex (SSet.uliftFunctor.{1, 0}.map v ≫ p))),
      Function.Surjective Φ ∧
        ∀ a b, Φ a = Φ b ↔ AreNaturallyEquivalentOver (elements.proj CatObj.forget p) a.1 b.1 :=
  FurtherNotions.exists_elementTransformations p v

/-- **The spaces of simplices are the source's spaces of pairs.**  The space of maps over `v` from
the nerve of an ordered set `I` to the elements, such as the space of simplices over `v` for
`I = [n]`, is the mapping space from `ι : j ↦ {i ≤ j}` to the diagram along `v`. -/
theorem exists_elementSpace {K : SSet.{0}} (p : SSet.uliftFunctor.{1, 0}.obj K ⟶ CatInfty.{0})
    {I : Type} [PartialOrder I] (v : nerve I ⟶ K) :
    ∃ f : SSet.uliftFunctor.{1, 0}.obj
          (Straightening.mapMarked v ∅ (elements.proj CatObj.forget p) : SSet.{0}) ⟶
        SSet.mapSpace (sHom (SSet.uliftFunctor.{1, 0}.obj (nerve I)) CatInfty.{0})
          (MapEdge.mapVertex (strictDiagram (FurtherTheory.ArrowCategory.overDiagram I)))
          (MapEdge.mapVertex (SSet.uliftFunctor.{1, 0}.map v ≫ p)),
      InfinityFoundations.IsHomotopyEquivalence f :=
  FurtherNotions.exists_elementSpace p v

/-- **The functors from an ordered set to the elements come from natural transformations.**  Over
a functor `v` to the shape they are the diagonals of the natural transformations from
`ι : j ↦ {i ≤ j}` to the values along `v`. -/
theorem exists_transformation {K : SSet.{v}} [Quasicategory K]
    (p : SSet.uliftFunctor.{v + 1, v}.obj K ⟶ CatInfty.{v}) {I : Type v} [PartialOrder I]
    (a : nerve I ⟶ elements CatObj.forget p) :
    ∃ g, FurtherTheory.OrderedPair.IsTransformation (elements.proj CatObj.forget p)
        (a ≫ elements.proj CatObj.forget p) g ∧
      nerveMap (FurtherTheory.OrderedPair.diagonal I) ≫ g = a :=
  FurtherTheory.OrderedPair.exists_isTransformation (isCoCartesianFibration_proj p) a

/-- Two natural transformations from `ι : j ↦ {i ≤ j}` are equivalent exactly if the functors to
the elements are, which are their diagonals. -/
theorem transformations_equivalent_iff {K : SSet.{v}} [Quasicategory K]
    (p : SSet.uliftFunctor.{v + 1, v}.obj K ⟶ CatInfty.{v}) {I : Type v} [PartialOrder I]
    {w : nerve I ⟶ K} {g g' : nerve (FurtherTheory.OrderedPair I) ⟶ elements CatObj.forget p}
    (hg : FurtherTheory.OrderedPair.IsTransformation (elements.proj CatObj.forget p) w g)
    (hg' : FurtherTheory.OrderedPair.IsTransformation (elements.proj CatObj.forget p) w g') :
    AreNaturallyEquivalentOver (elements.proj CatObj.forget p) g g' ↔
      AreNaturallyEquivalentOver (elements.proj CatObj.forget p)
        (nerveMap (FurtherTheory.OrderedPair.diagonal I) ≫ g)
        (nerveMap (FurtherTheory.OrderedPair.diagonal I) ≫ g') :=
  hg.areNaturallyEquivalentOver_iff (isCoCartesianFibration_proj p) hg'

/-- For a diagram of infinity-categories the comparison map is an equivalence from the value to
the fibre. -/
theorem isEquivalence_fibreInclusion_value {K : SSet.{v}}
    (p : SSet.uliftFunctor.{v + 1, v}.obj K ⟶ CatInfty.{v}) (k : K _⦋0⦌) :
    IsEquivalence (elements.fibreInclusion CatObj.forget p k) :=
  isEquivalence_fibreInclusion p k

/-- The diagram on a point at an infinity-category. -/
noncomputable def atCat (X : SSet.{0}) [Quasicategory X] :
    SSet.uliftFunctor.{1, 0}.obj (Δ[0] : SSet.{0}) ⟶ CatInfty.{0} :=
  SSet.const ((CoherentNerve.ofNerve CatObj.{0}).app _ (nerveEquiv.symm ⟨X, inferInstance⟩))

/-- **The fibre is equivalent to the value, but not always isomorphic to it**, not even when the
value is a space: an element over a degenerate triangle may tell the path through the middle vertex
from the direct one. -/
theorem exists_not_surjective_fibreInclusion :
    ∃ p : SSet.uliftFunctor.{1, 0}.obj (Δ[0] : SSet.{0}) ⟶ CatInfty.{0},
      KanComplex (elements.value CatObj.forget p pt) ∧
        IsEquivalence (elements.fibreInclusion CatObj.forget p pt) ∧
        ¬ Function.Surjective ((elements.fibreInclusion CatObj.forget p pt).app (op ⦋2⦌)) :=
  have h : KanComplex (TangleGeneral.cofree Bool) := TangleGeneral.kanComplex_cofree
  ⟨atCat (TangleGeneral.cofree Bool), h, isEquivalence_fibreInclusion _ _,
    FurtherTheory.InfinityCat.not_fibreInclusion_surjective _ _ (Iso.refl _)⟩

/-- **The elements form a left fibration exactly for a diagram of spaces.** -/
theorem leftFibrations_proj_iff {K : SSet.{v}}
    (p : SSet.uliftFunctor.{v + 1, v}.obj K ⟶ CatInfty.{v}) :
    SSet.leftFibrations (elements.proj CatObj.forget p) ↔
      ∀ k, KanComplex (elements.value CatObj.forget p k) :=
  ⟨FurtherTheory.InfinityCat.kanComplex_value p,
    FurtherTheory.InfinityCat.leftFibrations_elementsProj p⟩

/-- The coCartesian fibration of elements classifies the diagram it comes from: a functor
associated to an edge of the shape agrees, through the comparison maps at its two ends, with the
functor that the diagram assigns to that edge. -/
theorem associatedFunctor_eq_diagram {K : SSet.{v}}
    (p : SSet.uliftFunctor.{v + 1, v}.obj K ⟶ CatInfty.{v}) {s t : K _⦋0⦌} (a : Edge s t)
    (G : (fibre (elements.proj CatObj.forget p) s : SSet.{v}) ⟶
      fibre (elements.proj CatObj.forget p) t)
    (hG : IsAssociatedFunctor (elements.proj CatObj.forget p) a G) :
    AreNaturallyEquivalent (elements.fibreInclusion CatObj.forget p s ≫ G)
      ((CatInfty.functor ((Edge.mk (X := SSet.uliftFunctor.{v + 1, v}.obj K) (ULift.up a.edge)
        (congrArg ULift.up a.src_eq) (congrArg ULift.up a.tgt_eq)).map p)).hom ≫
        elements.fibreInclusion CatObj.forget p t) :=
  areNaturallyEquivalent_fibreInclusion_comp_associated p a G hG

/-- The elements of the diagram of a functor from a category to infinity-categories are
equivalent over the nerve to the relative nerve of the functor, which is the source's
unstraightening of such a diagram. -/
theorem exists_equivalenceOver_relativeNerve {I : Type} [SmallCategory I] (G : I ⥤ CatObj.{0}) :
    ∃ f : elements CatObj.forget (strictDiagram G) ⟶
        Export.relativeNerve (FurtherTheory.InfinityCat.values G),
      IsEquivalenceOver (elements.proj CatObj.forget (strictDiagram G))
        (Export.relativeNerve.proj (FurtherTheory.InfinityCat.values G)) f :=
  (FurtherTheory.InfinityCat.exists_isClassifyingEquivalence_relativeNerve G).imp fun _ h => h.2

/-- **The Grothendieck construction.** The elements of a functor to ordinary categories are, over
the nerve, the Grothendieck construction of the functor. -/
theorem exists_equivalenceOver_grothendieck {I : Type} [SmallCategory I] (G : I ⥤ Cat.{0, 0}) :
    ∃ f : elements CatObj.forget (strictDiagram (FurtherTheory.GrothendieckConstruction.nerves G)) ⟶
        nerve (Grothendieck G),
      IsEquivalenceOver (elements.proj CatObj.forget
          (strictDiagram (FurtherTheory.GrothendieckConstruction.nerves G)))
        (nerveMap (Grothendieck.forget G)) f :=
  (FurtherTheory.GrothendieckConstruction.exists_isClassifyingEquivalence G).imp fun _ h => h.2

/-- **The category of arrows.** The elements of the functor that takes an object of a category to
the category over it are the arrows, over their targets. -/
theorem exists_equivalenceOver_arrows {I : Type} [SmallCategory I] :
    ∃ f : elements CatObj.forget
          (strictDiagram (FurtherTheory.GrothendieckConstruction.nerves (Over.mapFunctor I))) ⟶
        nerve (CategoryTheory.Arrow I),
      IsEquivalenceOver (elements.proj CatObj.forget
          (strictDiagram (FurtherTheory.GrothendieckConstruction.nerves (Over.mapFunctor I))))
        (nerveMap CategoryTheory.Arrow.rightFunc) f :=
  FurtherTheory.ArrowCategory.exists_isClassifyingEquivalence.imp fun _ h => h.2

/-- The pairs `i ≤ j` of an ordered set are a coCartesian fibration over `j`.  They are the elements
of `ι`, which takes `j` to the ordered set of all `i ≤ j`. -/
theorem exists_equivalenceOver_orderedPairs {I : Type} [PartialOrder I] :
    IsCoCartesianFibration (nerveMap (FurtherTheory.OrderedPair.second I)) ∧
      ∃ f : elements CatObj.forget
            (strictDiagram (FurtherTheory.GrothendieckConstruction.nerves (Over.mapFunctor I))) ⟶
          nerve (FurtherTheory.OrderedPair I),
        IsEquivalenceOver (elements.proj CatObj.forget
            (strictDiagram (FurtherTheory.GrothendieckConstruction.nerves (Over.mapFunctor I))))
          (nerveMap (FurtherTheory.OrderedPair.second I)) f :=
  ⟨FurtherTheory.OrderedPair.isCoCartesianFibration_second,
    FurtherTheory.ArrowCategory.exists_isEquivalenceOver_pairs I⟩

/-! ### The value at a vertex and the fibre over it -/

section Comparison

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  (F : EnrichedFunctor SSet.{v} C SSet.{v}) {K : SSet.{v}}
  (p : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C) (k : K _⦋0⦌)

/-- The value of an element of the fibre on a chain of stages. -/
theorem diagram_fibreInclusion {d d' : SimplexCategoryᵒᵖ} (x : (elements.value F p k).obj d)
    (j : SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) (c : (nerve (Stage j)).obj d') :
    HEq ((((elements.fibreInclusion F p k).app d x).1.2.diagram j).app d' c)
      ((elements.value F p k).map (ElementCone.indexMap (n := d.unop) (m := d')
        ((nerveMap Stage.startMap).app d' c)).op x) := by
  have hσ := NatTrans.naturality_apply p (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op ⟨k⟩
  have app_heq {X Y Y' : SSet.{v}} (h : Y = Y') {f : X ⟶ Y} {f' : X ⟶ Y'} (hf : HEq f f')
      {d : SimplexCategoryᵒᵖ} (x : X.obj d) : HEq (f.app d x) (f'.app d x) := by
    subst h
    rw [eq_of_heq hf]
  refine app_heq ?_ (cast_diagram (F := F) hσ (ElementCone.ofValue (F := F) _ (d := d) x) j) c
  exact congrArg (fun s : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) C => F.obj (s.obj j)) hσ

/-- The object of the element that an object of the value is, is that object. -/
theorem objectAt_fibreInclusion (x : (elements.value F p k) _⦋0⦌) :
    HEq (objectAt ((elements.fibreInclusion F p k).app (op ⦋0⦌) x).1.2 ⟨⟨0⟩⟩) x := by
  refine (diagram_fibreInclusion F p k x ⟨⟨0⟩⟩ _).trans (heq_of_eq ?_)
  refine Eq.trans ?_ (Functor.map_id_apply (elements.value F p k) _ x)
  exact congrArg (fun g : ⦋0⦌ ⟶ ⦋0⦌ => (elements.value F p k).map g.op x) (Subsingleton.elim _ _)

/-- A vertex of the fibre over `k` lies over `k`. -/
theorem fibre_vertex_base (w : (fibre (elements.proj F p) k : SSet.{v}) _⦋0⦌) : w.1.1 = k := by
  obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 w.2
  have h : g = 𝟙 _ := Subsingleton.elim _ _
  subst h
  exact hg.symm.trans (Functor.map_id_apply K _ k)

/-- **The objects of the fibre over `k` are the objects of the value at `k`.** -/
theorem fibreInclusion_bijective_zero :
    Function.Bijective ((elements.fibreInclusion F p k).app (op ⦋0⦌)) := by
  refine ⟨fibreInclusion_injective F p k _, fun w => ?_⟩
  have hw := fibre_vertex_base F p k w
  have hv : (elements.value F p w.1.1) _⦋0⦌ = (elements.value F p k) _⦋0⦌ := by rw [hw]
  refine ⟨cast hv (objectAt w.1.2 ⟨⟨0⟩⟩), Subtype.ext ((vertices_bijective F p).1 ?_)⟩
  refine Sigma.ext ((fibre_vertex_base F p k _).trans hw.symm) ?_
  exact (objectAt_fibreInclusion F p k _).trans (cast_heq hv _)

/-- Over a vertex where the value is a point there is one vertex of elements. -/
theorem over_point_iff (h : elements.value F p k = Δ[0]) (x : (elements.value F p k) _⦋0⦌)
    (w : (elements F p) _⦋0⦌) :
    (elements.proj F p).app _ w = k ↔ w = ((elements.fibreInclusion F p k).app _ x).1 := by
  constructor
  · intro hw
    obtain ⟨y, hy⟩ := (fibreInclusion_bijective_zero F p k).2
      ⟨w, (Subcomplex.mem_ofSimplex_obj_iff _ _).2
        ⟨𝟙 _, (Functor.map_id_apply K _ k).trans hw.symm⟩⟩
    have hs : Subsingleton ((elements.value F p k) _⦋0⦌) := by
      rw [h]
      exact ⟨fun a b => stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)⟩
    rw [Subsingleton.elim x y, hy]
  · rintro rfl
    exact fibre_vertex_base F p k _

/-- Over a degenerate edge objects are transported to themselves. -/
theorem transport_degenerate
    {σ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C}
    (s : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C)
    (hσ : σ = (SimplicialThickening.functor
      ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0 ≫ 𝟙 _ : ⦋1⦌ ⟶ ⦋0⦌).toOrderHom.uliftMap).comp SSet s)
    (x : (F.obj (σ.obj j₀)) _⦋0⦌) : HEq (transport F σ x) x := by
  subst hσ
  let f := SimplicialThickening.functor
    ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0 ≫ 𝟙 _ : ⦋1⦌ ⟶ ⦋0⦌).toOrderHom.uliftMap
  have h : f.map j₀ j₁ ≫ s.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩ ≫ F.map (s.obj ⟨⟨0⟩⟩) (s.obj ⟨⟨0⟩⟩) =
      toUnit _ ≫ eId SSet (F.obj (s.obj ⟨⟨0⟩⟩)) :=
    (congrArg (· ≫ _) (ElementCone.point_hom_eq (f.map j₀ j₁))).trans
      ((Category.assoc _ _ _).trans (congrArg (toUnit _ ≫ ·)
        ((reassoc_of% (s.map_id ⟨⟨0⟩⟩)) _ |>.trans (F.map_id _))))
  refine heq_of_eq ((congrArg (fun m : (j₀ ⟶[SSet] j₁) ⟶ sHom (F.obj (s.obj ⟨⟨0⟩⟩))
      (F.obj (s.obj ⟨⟨0⟩⟩)) => (evalMap (F.obj (s.obj ⟨⟨0⟩⟩)) (F.obj (s.obj ⟨⟨0⟩⟩))).app (op ⦋0⦌)
        (show (F.obj (s.obj ⟨⟨0⟩⟩) ⊗ sHom (F.obj (s.obj ⟨⟨0⟩⟩)) (F.obj (s.obj ⟨⟨0⟩⟩)) :
          SSet.{v}).obj (op ⦋0⦌) from (x, m.app (op ⦋0⦌) (ComposableArrows.mk₀ step)))) h).trans ?_)
  rfl

/-- Arrows over equal edges are equal if their two parts are. -/
theorem arrow_heq {σ σ' : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C}
    (h : σ = σ') {q : Arrow F σ} {q' : Arrow F σ'} (h₀ : HEq q.1.1 q'.1.1)
    (h₁ : HEq q.1.2 q'.1.2) : HEq q q' := by
  subst h
  exact heq_of_eq (Subtype.ext (Prod.ext (eq_of_heq h₀) (eq_of_heq h₁)))

/-- An arrow over a degenerate edge starts at its object. -/
theorem arrow_source {σ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C}
    (s : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C)
    (hσ : σ = (SimplicialThickening.functor
      ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0 ≫ 𝟙 _ : ⦋1⦌ ⟶ ⦋0⦌).toOrderHom.uliftMap).comp SSet s)
    (q : Arrow F σ) : HEq q.1.1 ((F.obj (σ.obj j₁)).δ 1 q.1.2) :=
  (transport_degenerate F s hσ q.1.1).symm.trans (heq_of_eq q.2.symm)

/-- The arrow of the element that an arrow of the value is, is that arrow. -/
theorem arrowOf_fibreInclusion (x : (elements.value F p k) _⦋1⦌) :
    HEq (arrowOf ((elements.fibreInclusion F p k).app (op ⦋1⦌) x).1.2).1.2 x := by
  refine (diagram_fibreInclusion F p k x j₁ stageEdge).trans (heq_of_eq ?_)
  refine Eq.trans ?_ (Functor.map_id_apply (elements.value F p k) _ x)
  refine congrArg (fun g : ⦋1⦌ ⟶ ⦋1⦌ => (elements.value F p k).map g.op x) ?_
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => by fin_cases k <;> rfl))

/-- **The arrows of the fibre over `k` are the arrows of the value at `k`.** -/
theorem fibreInclusion_bijective_one :
    Function.Bijective ((elements.fibreInclusion F p k).app (op ⦋1⦌)) := by
  refine ⟨fibreInclusion_injective F p k _, fun w => ?_⟩
  have base (w : (fibre (elements.proj F p) k : SSet.{v}) _⦋1⦌) :
      w.1.1 = K.map ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0 ≫ 𝟙 _).op k := by
    obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 w.2
    exact hg.symm.trans (congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => K.map g.op k) (Subsingleton.elim _ _))
  have hσ (w : (fibre (elements.proj F p) k : SSet.{v}) _⦋1⦌) :
      p.app (op ⦋1⦌) ⟨w.1.1⟩ = (SimplicialNerve C).map
        ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0 ≫ 𝟙 _).op (p.app _ ⟨k⟩) :=
    (congrArg (fun b => p.app (op ⦋1⦌) ⟨b⟩) (base w)).trans (NatTrans.naturality_apply p _ ⟨k⟩)
  have δ_heq {X Y : SSet.{v}} (h : X = Y) {e : X _⦋1⦌} {e' : Y _⦋1⦌} (he : HEq e e') :
      HEq (X.δ 1 e) (Y.δ 1 e') := by
    subst h
    rw [eq_of_heq he]
  let valueOf (s : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C) :=
    F.obj (s.obj j₁)
  have hX : (valueOf (p.app (op ⦋1⦌) ⟨w.1.1⟩)) _⦋1⦌ = (elements.value F p k) _⦋1⦌ :=
    congrArg (fun s => (valueOf s) _⦋1⦌) (hσ w)
  let x : (elements.value F p k) _⦋1⦌ := cast hX (arrowOf w.1.2).1.2
  let y := (elements.fibreInclusion F p k).app (op ⦋1⦌) x
  have h₁ : HEq (arrowOf y.1.2).1.2 (arrowOf w.1.2).1.2 :=
    (arrowOf_fibreInclusion F p k x).trans (cast_heq hX _)
  refine ⟨x, Subtype.ext ((edges_bijective F p).1 (Sigma.ext ((base y).trans (base w).symm)
    (arrow_heq F ((hσ y).trans (hσ w).symm) ?_ h₁)))⟩
  exact (arrow_source F _ (hσ y) _).trans ((δ_heq (congrArg valueOf ((hσ y).trans (hσ w).symm))
    h₁).trans (arrow_source F _ (hσ w) _).symm)

/-- The elements of a restricted diagram are the pull-back of the elements of the diagram, by a map
that is the identity on the values. -/
theorem exists_isPullback_restriction {L : SSet.{v}} (q : L ⟶ K) :
    ∃ f : elements F (SSet.uliftFunctor.{u, v}.map q ≫ p) ⟶ elements F p,
      IsPullback f (elements.proj F (SSet.uliftFunctor.{u, v}.map q ≫ p)) (elements.proj F p) q ∧
      ∀ (l : L _⦋0⦌) (d : SimplexCategoryᵒᵖ) (x : (elements.value F p (q.app _ l)).obj d),
        f.app d ((elements.fibreInclusion F (SSet.uliftFunctor.{u, v}.map q ≫ p) l).app d x).1 =
          ((elements.fibreInclusion F p (q.app _ l)).app d x).1 := by
  refine ⟨elementsPull F q p, isPullback_elementsPull F q p, fun l d x =>
    elements.Simplex.ext F p ?_ ((eqRec_heq _ _).trans (eqRec_heq _ _).symm)⟩
  exact NatTrans.naturality_apply q (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op l

/-- **Change of the simplicial category.** The elements of a diagram in `C`, with values restricted
along `π : C ⥤ D`, are the elements of the image of the diagram in `D`. -/
theorem exists_iso_map {D : Type u} [Category.{v} D] [SimplicialCategory D]
    (π : EnrichedFunctor SSet.{v} C D) (G : EnrichedFunctor SSet.{v} D SSet.{v}) :
    ∃ e : elements (π.comp SSet G) p ≅ elements G (p ≫ SimplicialNerve.map π),
      e.hom ≫ elements.proj G (p ≫ SimplicialNerve.map π) = elements.proj (π.comp SSet G) p := by
  refine ⟨NatIso.ofComponents (fun _ => Iso.refl _) fun {d d'} g =>
    ConcreteCategory.hom_ext _ _ fun x => ?_, rfl⟩
  refine elements.Simplex.ext G (p ≫ SimplicialNerve.map π) (d := d')
    (x := (elements (π.comp SSet G) p).map g x)
    (y := (elements G (p ≫ SimplicialNerve.map π)).map g x) rfl ?_
  refine (eqRec_heq _ _).trans (HEq.symm ?_)
  exact eqRec_heq (φ := ElementCone G)
    (NatTrans.naturality_apply (p ≫ SimplicialNerve.map π) g ⟨x.1⟩).symm _

end Comparison

section Categories

variable {K : SSet.{v}} (p : SSet.uliftFunctor.{v + 1, v}.obj K ⟶ CatInfty.{v}) (a : K _⦋1⦌)

/-- The functor that a diagram of infinity-categories assigns to an edge. -/
noncomputable def functorAt : elements.value CatObj.forget p (K.δ 1 a) ⟶
    elements.value CatObj.forget p (K.δ 0 a) :=
  (CatInfty.functor ((Edge.mk (X := SSet.uliftFunctor.{v + 1, v}.obj K)
    (x₀ := ULift.up (K.δ 1 a)) (x₁ := ULift.up (K.δ 0 a)) (ULift.up a) rfl rfl).map p)).hom

/-- The arrow of an edge of elements starts at the image of its object under the functor of the
edge. -/
theorem sigma_transport (x : (elements.value CatObj.forget p (K.δ 1 a)) _⦋0⦌)
    (x' : (CatObj.forget.obj ((simplexValue p a).obj j₀)) _⦋0⦌)
    (h : (⟨(simplexValue p a).obj j₀, x'⟩ : Σ X : CatObj.{v}, X.carrier.obj (op ⦋0⦌)) =
      ⟨vertexValue p (K.δ 1 a), x⟩) :
    (⟨(simplexValue p a).obj j₁, transport CatObj.forget (simplexValue p a) x'⟩ :
      Σ X : CatObj.{v}, X.carrier.obj (op ⦋0⦌)) =
      ⟨vertexValue p (K.δ 0 a), (functorAt p a).app _ x⟩ := by
  refine Eq.trans ?_ (sigma_functor_app p a x).symm
  unfold edgeAct
  refine Eq.trans ?_ (CatObj.act_congr rfl (h.trans (CatObj.mk_castPt _ _).symm))
  rfl

/-- The value at the end of an edge, over the edge and over its end. -/
theorem value_end {b : K _⦋1⦌} (h : b = a) :
    (simplexValue p b).obj j₁ = vertexValue p (K.δ 0 a) := by
  subst h
  rw [vertexValue, SimplicialObject.δ, simplexValue_map]
  rfl

/-- The value at the start of an edge, over the edge and over its start. -/
theorem value_start {b : K _⦋1⦌} (h : b = a) :
    (simplexValue p b).obj j₀ = vertexValue p (K.δ 1 a) := by
  subst h
  rw [vertexValue, SimplicialObject.δ, simplexValue_map]
  rfl

/-- The arrow of an edge of elements over `a`, in the value at the end of `a`. -/
noncomputable def arrowOver (z : (elements CatObj.forget p) _⦋1⦌) (hz : z.1 = a) :
    (elements.value CatObj.forget p (K.δ 0 a)) _⦋1⦌ :=
  CatObj.castPt (value_end p a hz) (arrowOf z.2).1.2

/-- An edge of elements that starts at the image of an object has that object at its start. -/
theorem sigma_source {z : (elements CatObj.forget p) _⦋1⦌} (hz : z.1 = a)
    {x : (elements.value CatObj.forget p (K.δ 1 a)) _⦋0⦌}
    (h : (elements CatObj.forget p).δ 1 z =
      ((elements.fibreInclusion CatObj.forget p (K.δ 1 a)).app _ x).1) :
    (⟨(simplexValue p z.1).obj j₀, (arrowOf z.2).1.1⟩ :
      Σ X : CatObj.{v}, X.carrier.obj (op ⦋0⦌)) = ⟨vertexValue p (K.δ 1 a), x⟩ := by
  refine Sigma.ext (value_start p a hz) ((edge_source CatObj.forget p z).symm.trans ?_)
  rw [h]
  exact objectAt_fibreInclusion CatObj.forget p _ x

/-- An edge of elements that ends at the image of an object has that object at its end. -/
theorem sigma_target {z : (elements CatObj.forget p) _⦋1⦌} (hz : z.1 = a)
    {y : (elements.value CatObj.forget p (K.δ 0 a)) _⦋0⦌}
    (h : (elements CatObj.forget p).δ 0 z =
      ((elements.fibreInclusion CatObj.forget p (K.δ 0 a)).app _ y).1) :
    (elements.value CatObj.forget p (K.δ 0 a)).δ 0 (arrowOver p a z hz) = y := by
  refine CatObj.eq_of_sigma_eq ((CatObj.map_congr (SimplexCategory.δ (0 : Fin 2)).op
    (CatObj.mk_castPt (value_end p a hz) _)).trans ?_)
  refine Sigma.ext (value_end p a hz) ((edge_target CatObj.forget p z).symm.trans ?_)
  rw [h]
  exact objectAt_fibreInclusion CatObj.forget p _ y

/-- The arrow of an edge of elements starts at the image of the object at its start. -/
theorem source_arrowOver {z : (elements CatObj.forget p) _⦋1⦌} (hz : z.1 = a)
    {x : (elements.value CatObj.forget p (K.δ 1 a)) _⦋0⦌}
    (h : (elements CatObj.forget p).δ 1 z =
      ((elements.fibreInclusion CatObj.forget p (K.δ 1 a)).app _ x).1) :
    (elements.value CatObj.forget p (K.δ 0 a)).δ 1 (arrowOver p a z hz) =
      (functorAt p a).app _ x := by
  refine CatObj.eq_of_sigma_eq ((CatObj.map_congr (SimplexCategory.δ (1 : Fin 2)).op
    (CatObj.mk_castPt (value_end p a hz) _)).trans ?_)
  subst hz
  exact (congrArg (Sigma.mk (β := fun X : CatObj.{v} => X.carrier.obj (op ⦋0⦌))
    ((simplexValue p z.1).obj j₁)) (arrowOf z.2).2).trans
      (sigma_transport p z.1 x _ (sigma_source p z.1 rfl h))

/-- An edge of elements over `a` is coCartesian exactly if its arrow is an equivalence. -/
theorem isCoCartesianEdge_iff_arrowOver {z : (elements CatObj.forget p) _⦋1⦌} (hz : z.1 = a) :
    IsCoCartesianEdge (elements.proj CatObj.forget p) z ↔
      (elements.value CatObj.forget p (K.δ 0 a)).IsInvertibleEdge (arrowOver p a z hz) := by
  have h := CatObj.mk_castPt (value_end p a hz) (arrowOf z.2).1.2
  exact (isCoCartesianEdge_iff_isTransportEdge p).trans
    ⟨CatObj.isInvertibleEdge_congr h.symm, CatObj.isInvertibleEdge_congr h⟩

/-- The arrows of elements over `a`, from an object over its start to an object over its end. -/
def arrowsOver (x : (elements.value CatObj.forget p (K.δ 1 a)) _⦋0⦌)
    (y : (elements.value CatObj.forget p (K.δ 0 a)) _⦋0⦌) : Set ((elements CatObj.forget p) _⦋1⦌) :=
  {z | (elements.proj CatObj.forget p).app _ z = a ∧
    (elements CatObj.forget p).δ 1 z = ((elements.fibreInclusion CatObj.forget p _).app _ x).1 ∧
    (elements CatObj.forget p).δ 0 z = ((elements.fibreInclusion CatObj.forget p _).app _ y).1}

/-- The arrows from `a x` to `y`, in the value at the end of `a`. -/
def arrowsAtEnd (x : (elements.value CatObj.forget p (K.δ 1 a)) _⦋0⦌)
    (y : (elements.value CatObj.forget p (K.δ 0 a)) _⦋0⦌) :
    Set ((elements.value CatObj.forget p (K.δ 0 a)) _⦋1⦌) :=
  {e | (elements.value CatObj.forget p (K.δ 0 a)).δ 1 e = (functorAt p a).app _ x ∧
    (elements.value CatObj.forget p (K.δ 0 a)).δ 0 e = y}

/-- **Arrows of elements.** Over an edge `a` the arrows from an object `x` of the value at the start
to an object `y` of the value at the end are the arrows from `a x` to `y`, and the coCartesian ones
among them are the equivalences. -/
theorem exists_arrows_equiv (x : (elements.value CatObj.forget p (K.δ 1 a)) _⦋0⦌)
    (y : (elements.value CatObj.forget p (K.δ 0 a)) _⦋0⦌) :
    ∃ φ : arrowsOver p a x y ≃ arrowsAtEnd p a x y,
      ∀ z, IsCoCartesianEdge (elements.proj CatObj.forget p) z.1 ↔
        (elements.value CatObj.forget p (K.δ 0 a)).IsInvertibleEdge (φ z).1 := by
  let f (z : arrowsOver p a x y) : arrowsAtEnd p a x y :=
    ⟨arrowOver p a z.1 z.2.1, source_arrowOver p a z.2.1 z.2.2.1, sigma_target p a z.2.1 z.2.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨z, hz, h₁, h₀⟩ ⟨z', hz', h₁', h₀'⟩ h
      have h : arrowOver p a z hz = arrowOver p a z' hz' := congrArg Subtype.val h
      refine Subtype.ext ((edges_bijective CatObj.forget p).1 (Sigma.ext (hz.trans hz'.symm)
        (arrow_heq CatObj.forget (congrArg (simplexValue p) (hz.trans hz'.symm)) ?_ ?_)))
      · exact (Sigma.mk.inj_iff.1
          ((sigma_source p a hz h₁).trans (sigma_source p a hz' h₁').symm)).2
      · exact (Sigma.mk.inj_iff.1 ((CatObj.mk_castPt (value_end p a hz) _).symm.trans
          ((congrArg (Sigma.mk (β := fun X : CatObj.{v} => X.carrier.obj (op ⦋1⦌)) _) h).trans
            (CatObj.mk_castPt (value_end p a hz') _)))).2
    · rintro ⟨e, h₁, h₀⟩
      let x' : ((simplexValue p a).obj j₀).carrier _⦋0⦌ :=
        CatObj.castPt (value_start p a rfl).symm x
      let e' : ((simplexValue p a).obj j₁).carrier _⦋1⦌ :=
        CatObj.castPt (value_end p a rfl).symm e
      have hx : (⟨_, x'⟩ : Σ X : CatObj.{v}, X.carrier.obj (op ⦋0⦌)) =
        ⟨vertexValue p (K.δ 1 a), x⟩ := CatObj.mk_castPt _ x
      have he : (⟨_, e'⟩ : Σ X : CatObj.{v}, X.carrier.obj (op ⦋1⦌)) =
        ⟨vertexValue p (K.δ 0 a), e⟩ := CatObj.mk_castPt _ e
      have hq : ((simplexValue p a).obj j₁).carrier.δ 1 e' =
          transport CatObj.forget (simplexValue p a) x' :=
        CatObj.eq_of_sigma_eq ((CatObj.map_congr (SimplexCategory.δ (1 : Fin 2)).op he).trans
          ((congrArg (Sigma.mk (β := fun X : CatObj.{v} => X.carrier.obj (op ⦋0⦌)) _) h₁).trans
            (sigma_transport p a x x' hx).symm))
      obtain ⟨c, hc⟩ := arrowOf_bijective.2
        (⟨(x', e'), hq⟩ : Arrow CatObj.forget (simplexValue p a))
      let z : (elements CatObj.forget p) _⦋1⦌ := ⟨a, c⟩
      have hz₁ : (arrowOf z.2).1.1 = x' := congrArg (fun q => q.1.1) hc
      have hz₂ : (arrowOf z.2).1.2 = e' := congrArg (fun q => q.1.2) hc
      refine ⟨⟨z, rfl, (vertices_bijective CatObj.forget p).1 (Sigma.ext ?_ ?_),
        (vertices_bijective CatObj.forget p).1 (Sigma.ext ?_ ?_)⟩, Subtype.ext ?_⟩
      · exact (fibre_vertex_base CatObj.forget p _ _).symm
      · refine (edge_source CatObj.forget p z).trans ((heq_of_eq hz₁).trans ?_)
        exact (Sigma.mk.inj_iff.1 hx).2.trans (objectAt_fibreInclusion CatObj.forget p _ x).symm
      · exact (fibre_vertex_base CatObj.forget p _ _).symm
      · refine (edge_target CatObj.forget p z).trans ?_
        rw [hz₂]
        have h := (CatObj.map_congr (SimplexCategory.δ (0 : Fin 2)).op he).trans
          (congrArg (Sigma.mk (β := fun X : CatObj.{v} => X.carrier.obj (op ⦋0⦌)) _) h₀)
        exact (Sigma.mk.inj_iff.1 h).2.trans (objectAt_fibreInclusion CatObj.forget p _ y).symm
      · refine CatObj.eq_of_sigma_eq ((CatObj.mk_castPt (value_end p a rfl) _).trans ?_)
        exact (congrArg
          (Sigma.mk (β := fun X : CatObj.{v} => X.carrier.obj (op ⦋1⦌)) _) hz₂).trans he
  exact ⟨Equiv.ofBijective f hf, fun z => isCoCartesianEdge_iff_arrowOver p a z.2.1⟩

/-- **Two diagrams are naturally equivalent exactly if their elements are equivalent.** -/
theorem areNaturallyEquivalent_iff_exists_isEquivalenceOver [Quasicategory K]
    {p' : SSet.uliftFunctor.{v + 1, v}.obj K ⟶ CatInfty.{v}} :
    AreNaturallyEquivalent p p' ↔ ∃ f : elements CatObj.forget p' ⟶ elements CatObj.forget p,
      IsEquivalenceOver (elements.proj CatObj.forget p') (elements.proj CatObj.forget p) f := by
  refine ⟨exists_isEquivalenceOver_catElements_of_areNaturallyEquivalent, fun ⟨f, hf⟩ => ?_⟩
  have hp := isCoCartesianFibration_proj p
  have := hp.1
  have hr := CatTransfer.isEquivalenceOver_refl (elements.proj CatObj.forget p)
  have h : IsClassifyingEquivalence p (elements.proj CatObj.forget p) (𝟙 _) := ⟨hp, hr⟩
  have h' : IsClassifyingEquivalence p' (elements.proj CatObj.forget p) f := ⟨hp, hf⟩
  obtain ⟨H, h₀, h₁, hH⟩ := exists_transformation_of_isClassifyingEquivalence h h' (𝟙 _)
    (Category.id_comp _) fun _ ha => ha
  refine ⟨H, h₀, h₁, fun ⟨k⟩ => ?_⟩
  let c : Edge (p.app _ ⟨k⟩) (p'.app _ ⟨k⟩) := Edge.mk _
    ((δ_one_component H ⟨k⟩).trans (congrArg (fun f => f.app _ ⟨k⟩) h₀))
    ((δ_zero_component H ⟨k⟩).trans (congrArg (fun f => f.app _ ⟨k⟩) h₁))
  exact isInvertibleEdge_of_edge_eq (f := c) rfl (isInvertibleEdge_of_areNaturallyEquivalentOver
    h h' hr k c (hH k c rfl))

/-- **Straightening.** Every coCartesian fibration over an infinity-category is equivalent to the
elements of a diagram. -/
theorem exists_diagram [Quasicategory K] {X : SSet.{v}} {q : X ⟶ K}
    (hq : IsCoCartesianFibration q) :
    ∃ (p : SSet.uliftFunctor.{v + 1, v}.obj K ⟶ CatInfty.{v}) (f : elements CatObj.forget p ⟶ X),
      IsEquivalenceOver (elements.proj CatObj.forget p) q f :=
  (exists_isClassifyingEquivalence hq).imp fun _ h => h.imp fun _ h => h.2

/-- **Unstraightening.** The functors from `S` to infinity-categories and the coCartesian fibrations
over `S` form equivalent infinity-categories, naturally in `S`.  Over an infinity-category `S` the
equivalence takes a diagram to its elements. -/
theorem exists_unstraightening :
    ∃ e : ∀ S : SSet.{v}, (ihom (SSet.uliftFunctor.{v + 1, v}.obj S)).obj CatInfty.{v} ⟶
        InfinityFoundations.coCartesianFibrationCategory S,
      (∀ S : SSet.{v}, IsEquivalence (e S)) ∧
      (∀ (S T : SSet.{v}) (f : T ⟶ S),
        AreEquivalentFunctors
          ((MonoidalClosed.pre (SSet.uliftFunctor.{v + 1, v}.map f)).app CatInfty.{v} ≫ e T)
          (e S ≫ InfinityFoundations.coCartesianFibrationPullback f)) ∧
      ∀ (S : SSet.{v}) [Quasicategory S] (p : SSet.uliftFunctor.{v + 1, v}.obj S ⟶ CatInfty.{v}),
        ∃ g : elements CatObj.forget p ⟶ (InfinityFoundations.coCartesianFibrationCategory.toOver
            ((e S).app _ (SSet.unitHomEquiv _ (MonoidalClosed.curry' p)))).left,
          IsEquivalenceOver (elements.proj CatObj.forget p)
            (InfinityFoundations.coCartesianFibrationCategory.toOver
              ((e S).app _ (SSet.unitHomEquiv _ (MonoidalClosed.curry' p)))).hom g :=
  FurtherNotions.exists_straightening_elements

/-- The vertex that a member of a small family is in the infinity-category that they span. -/
noncomputable def vertexOf {S : Type v} (X : S → CatObj.{v}) (s : S) :
    (SimplicialNerve (FurtherTheory.SmallFamily X)) _⦋0⦌ :=
  (CoherentNerve.ofNerve (FurtherTheory.SmallFamily X)).app _ (nerveEquiv.symm ⟨s⟩)

/-- **The universal coCartesian fibration.** Over the infinity-category that a small family of
infinity-categories spans, the elements are a coCartesian fibration.  The fibre over a member of the
family is that member. -/
theorem isCoCartesianFibration_universal {S : Type v} (X : S → CatObj.{v}) :
    IsCoCartesianFibration (elements.proj CatObj.forget (FurtherTheory.SmallFamily.diagram X)) ∧
      ∀ s, elements.value CatObj.forget (FurtherTheory.SmallFamily.diagram X) (vertexOf X s) =
          (X s).carrier ∧
        IsEquivalence (elements.fibreInclusion CatObj.forget (FurtherTheory.SmallFamily.diagram X)
          (vertexOf X s)) :=
  ⟨isCoCartesianFibration_proj _, fun _ => ⟨rfl, isEquivalence_fibreInclusion _ _⟩⟩

/-- The fibre of the opposite map is the opposite of the fibre. -/
theorem fibre_op {X S : SSet.{v}} (p : X ⟶ S) (k : S _⦋0⦌) :
    fibre (opFunctor.map p) (opObjEquiv.symm k) = (fibre p k).op := by
  ext d x
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).trans (Iff.trans ?_
    (Subcomplex.mem_ofSimplex_obj_iff k (p.app d (opObjEquiv x))).symm)
  refine ⟨fun ⟨f, hf⟩ => ⟨_, hf⟩, fun ⟨f, hf⟩ => ⟨f, congrArg opObjEquiv.symm (Eq.trans ?_ hf)⟩⟩
  exact congrArg (fun g : d.unop ⟶ ⦋0⦌ => S.map g.op k) (Subsingleton.elim _ _)

/-- The opposite of a coCartesian fibration is a Cartesian fibration. -/
theorem isCartesianFibration_op {X S : SSet.{v}} {p : X ⟶ S} (hp : IsCoCartesianFibration p) :
    IsCartesianFibration (opFunctor.map p) :=
  have := hp.1
  have := SSet.JoyalHorn.innerFibration_op (F := p)
  isCartesianFibration_of_isCoCartesianFibration_op (hp.of_isPullback
    (.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.hom.naturality p).symm⟩))

/-- The opposites of a family of infinity-categories. -/
noncomputable def opposites {S : Type v} (X : S → CatObj.{v}) (s : S) : CatObj.{v} :=
  ⟨(X s).carrier.op, SSet.JoyalHorn.quasicategory_op⟩

/-- The opposite of the elements over the opposites of a small family. -/
noncomputable abbrev universalCartesian {S : Type v} (X : S → CatObj.{v}) :=
  opFunctor.map (elements.proj CatObj.forget (FurtherTheory.SmallFamily.diagram (opposites X)))

/-- **The universal Cartesian fibration**, by passing to opposites.  It is the opposite of the
elements over the opposites.  The opposite of the comparison map is the canonical equivalence from
an infinity-category `X s` of the family to the fibre over it. -/
theorem isCartesianFibration_universal {S : Type v} (X : S → CatObj.{v}) :
    IsCartesianFibration (universalCartesian X) ∧
      ∀ s, ∃ f : (X s).carrier ⟶
          fibre (universalCartesian X) (opObjEquiv.symm (vertexOf (opposites X) s)),
        IsEquivalence f ∧ f ≫ (fibre (universalCartesian X) _).ι =
          opFunctorCompOpFunctorIso.inv.app (X s).carrier ≫ opFunctor.map
            (elements.fibreInclusion CatObj.forget (FurtherTheory.SmallFamily.diagram (opposites X))
              (vertexOf (opposites X) s) ≫ (fibre _ _).ι) := by
  refine ⟨isCartesianFibration_op (isCoCartesianFibration_proj _), fun s => ?_⟩
  let p := FurtherTheory.SmallFamily.diagram (opposites X)
  let k := vertexOf (opposites X) s
  obtain ⟨e, he⟩ : ∃ e : opFunctor.obj (fibre (elements.proj CatObj.forget p) k : SSet.{v}) ≅
      (fibre (universalCartesian X) (opObjEquiv.symm k) : SSet.{v}),
      e.hom ≫ (fibre (universalCartesian X) _).ι =
        opFunctor.map (fibre (elements.proj CatObj.forget p) k).ι := by
    rw [universalCartesian, fibre_op]
    exact ⟨Iso.refl _, rfl⟩
  have hf := (isEquivalence_fibreInclusion p k).op
  have := hf.2.1
  exact ⟨opFunctorCompOpFunctorIso.inv.app _ ≫ opFunctor.map
      (elements.fibreInclusion CatObj.forget p k) ≫ e.hom,
    (isEquivalence_of_isIso _).comp (hf.comp (isEquivalence_of_isIso _)),
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) he).trans (opFunctor.map_comp _ _).symm)))⟩

/-- The elements of any diagram are the pull-back of a universal coCartesian fibration. -/
theorem exists_isPullback_universal :
    ∃ (X : K _⦋0⦌ → CatObj.{v}) (q : K ⟶ SimplicialNerve (FurtherTheory.SmallFamily X))
      (f : elements CatObj.forget p ⟶
        elements CatObj.forget (FurtherTheory.SmallFamily.diagram X)),
      IsPullback f (elements.proj CatObj.forget p)
        (elements.proj CatObj.forget (FurtherTheory.SmallFamily.diagram X)) q := by
  obtain ⟨X, q, rfl⟩ := FurtherTheory.SmallFamily.exists_map_comp_diagram p
  obtain ⟨f, hf, -⟩ := exists_isPullback_restriction CatObj.forget
    (FurtherTheory.SmallFamily.diagram X) q
  exact ⟨X, q, f, hf⟩

end Categories

section Paths

/-- A path from the first vertex of the triangle to the last, in the value at the end of the long
edge. -/
def pathAtEnd (P : (⟨⟨0⟩⟩ : Path3) ⟶ ⟨⟨2⟩⟩) :
    (elements.value pathsFrom (classifying longEdge) ((Δ[1] : SSet.{0}).δ 0 (top 1))) _⦋0⦌ :=
  (ComposableArrows.mk₀ P : ComposableArrows ((⟨⟨0⟩⟩ : Path3) ⟶ ⟨⟨2⟩⟩) 0)

/-- Equal elements over equal functors have equal objects. -/
theorem objectAt_heq {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {F : EnrichedFunctor SSet.{v} C SSet.{v}} {J : Type v} [LinearOrder J]
    {σ σ' : EnrichedFunctor SSet.{v} (SimplicialThickening J) C} (h : σ = σ') {c : ElementCone F σ}
    {c' : ElementCone F σ'} (hc : HEq c c') (j : SimplicialThickening J) :
    HEq (objectAt c j) (objectAt c' j) := by
  subst h
  rw [eq_of_heq hc]

/-- An edge of elements over the long path ends at a path exactly if that path goes through `1`:
the arrow in the value goes from the long path to the end. -/
theorem exists_edge_to_path_iff (P : (⟨⟨0⟩⟩ : Path3) ⟶ ⟨⟨2⟩⟩) :
    (∃ z : (elements pathsFrom (classifying longEdge)) _⦋1⦌, z.1 = top 1 ∧
      (elements pathsFrom (classifying longEdge)).δ 0 z =
        ((elements.fibreInclusion pathsFrom (classifying longEdge) _).app _ (pathAtEnd P)).1) ↔
      (⟨1⟩ : ULift.{0} (Fin 3)) ∈ P.I := by
  have key (z : (elements pathsFrom (classifying longEdge)) _⦋1⦌) (hz : z.1 = top 1) :
      HEq (objectAt ((elements pathsFrom (classifying longEdge)).δ 0 z).2 ⟨⟨0⟩⟩)
        (objectAt (overLongEdge z hz) j₁) :=
    (objectAt_map pathsFrom (classifying longEdge) (SimplexCategory.δ 0).op z ⟨⟨0⟩⟩).trans
      (objectAt_heq ((congrArg (fun b => (classifying longEdge).app _ ⟨b⟩) hz).trans
        (classifying_top longEdge)) (cast_heq _ _).symm j₁)
  constructor
  · rintro ⟨z, hz, h⟩
    have h₂ : HEq (objectAt (overLongEdge z hz) j₁) (pathAtEnd P) := (key z hz).symm.trans (by
      rw [h]
      exact objectAt_fibreInclusion pathsFrom (classifying longEdge) _ (pathAtEnd P))
    have h₃ : (objectAt (overLongEdge z hz) j₁ : ComposableArrows ((⟨⟨0⟩⟩ : Path3) ⟶ ⟨⟨2⟩⟩) 0) =
      ComposableArrows.mk₀ P := eq_of_heq h₂
    have h₁ := edge_above_long_path z hz
    rwa [h₃] at h₁
  · intro hP
    have hP : P = longPath := SimplicialThickening.hom_ext _ _ _ _ fun t => by
      obtain ⟨t⟩ := t
      fin_cases t
      · exact iff_of_true P.left trivial
      · exact iff_of_true hP trivial
      · exact iff_of_true P.right trivial
    subst hP
    let e : ComposableArrows ((⟨⟨0⟩⟩ : Path3) ⟶ ⟨⟨2⟩⟩) 1 := ComposableArrows.mk₁ (𝟙 longPath)
    let i : ComposableArrows ((⟨⟨0⟩⟩ : Path3) ⟶ ⟨⟨0⟩⟩) 0 := ComposableArrows.mk₀ (𝟙 _)
    obtain ⟨c, hc⟩ := (arrowOf_bijective (F := pathsFrom) (σ := longEdge)).2
      ⟨(i, e), ComposableArrows.ext₀ (SimplicialThickening.hom_ext _ _ _ _ fun t =>
        iff_of_true trivial (Or.inr trivial))⟩
    have hσ := congrArg (ElementCone pathsFrom) (classifying_top longEdge).symm
    let z : (elements pathsFrom (classifying longEdge)) _⦋1⦌ := ⟨top 1, cast hσ c⟩
    have hz : overLongEdge z rfl = c := eq_of_heq ((cast_heq _ _).trans (cast_heq hσ c))
    refine ⟨z, rfl, (vertices_bijective pathsFrom (classifying longEdge)).1 (Sigma.ext ?_ ?_)⟩
    · exact (fibre_vertex_base pathsFrom (classifying longEdge) _ _).symm
    · refine (key z rfl).trans (HEq.trans ?_ (objectAt_fibreInclusion pathsFrom
        (classifying longEdge) _ (pathAtEnd longPath)).symm)
      rw [hz, ← target_arrowOf c, hc]
      exact heq_of_eq (ComposableArrows.ext₀ rfl)

/-- The first vertex of the triangle. -/
abbrev firstVertex : (Δ[2] : SSet.{0}) _⦋0⦌ :=
  (Δ[2] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op (top 2)

/-- The trivial path, in the value at the first vertex of the triangle. -/
def idAtFirst : (elements.value pathsFrom
    (classifying (n := ⦋2⦌) (EnrichedFunctor.id SSet Path3)) firstVertex) _⦋0⦌ :=
  (ComposableArrows.mk₀ (𝟙 _) : ComposableArrows ((⟨⟨0⟩⟩ : Path3) ⟶ ⟨⟨0⟩⟩) 0)

/-- Over the triangle of paths there is an element that starts at the trivial path. -/
theorem exists_triangle_at_id :
    ∃ z : (elements pathsFrom (classifying (n := ⦋2⦌) (EnrichedFunctor.id SSet Path3))) _⦋2⦌,
      z.1 = top 2 ∧
        (elements pathsFrom (classifying (n := ⦋2⦌) (EnrichedFunctor.id SSet Path3))).map
            (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op z =
          ((elements.fibreInclusion pathsFrom (classifying (n := ⦋2⦌)
            (EnrichedFunctor.id SSet Path3)) firstVertex).app _ idAtFirst).1 := by
  let p := classifying (n := ⦋2⦌) (EnrichedFunctor.id SSet Path3)
  have hσ := congrArg (ElementCone pathsFrom)
    (classifying_top (n := 2) (EnrichedFunctor.id SSet Path3)).symm
  refine ⟨⟨top 2, cast hσ universalElement⟩, rfl, (vertices_bijective pathsFrom p).1
    (Sigma.ext ?_ ?_)⟩
  · exact (fibre_vertex_base pathsFrom p _ _).symm
  · refine (objectAt_map pathsFrom p (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op _ ⟨⟨0⟩⟩).trans
      ((objectAt_heq (classifying_top (n := 2) (EnrichedFunctor.id SSet Path3))
        (cast_heq hσ universalElement) _).trans
          (HEq.trans (heq_of_eq ?_) (objectAt_fibreInclusion pathsFrom p _ idAtFirst).symm))
    have h (P Q : (⟨⟨0⟩⟩ : Path3) ⟶ ⟨⟨0⟩⟩) : P = Q := SimplicialThickening.hom_ext _ _ _ _ fun t =>
      ⟨fun ht => (eq_of_mem_path P ht).symm ▸ Q.left, fun ht => (eq_of_mem_path Q ht).symm ▸ P.left⟩
    exact ComposableArrows.ext₀ (h _ _)

end Paths

end InfinityCat.ElementsSanity
