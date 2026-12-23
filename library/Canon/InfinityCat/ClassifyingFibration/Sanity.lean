import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.Presheaves
import Canon.InfinityCat.ClassifyingFibration
import Canon.InfinityCat.CoherentNerve
import Canon.InfinityCat.Elements.Sanity
import Canon.InfinityCat.EquivalentOver.Sanity
import Canon.InfinityCat.PresentableFibration
import Canon.Lemmas.FurtherTheory.InfinityCat.KanValues
import Canon.Lemmas.FoundationalLemmas.UnitAndTensor.TwoCocycles
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.CatElements.ClassifiedUnique
import Canon.Lemmas.InfinityCat.CatElements.EdgeTransport
import Canon.Lemmas.InfinityCat.CatElements.FibreEquivalence
import Canon.Lemmas.InfinityCat.CatElements.TransportLifts
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CatTransfer.SectionSpace
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.Point
import Canon.Lemmas.InfinityCat.SectionEvaluations
import Canon.Lemmas.InfinityCat.TruthValues
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.Quasicategory.ChainColimit
import Mathlib.CategoryTheory.Groupoid.Discrete
import Canon.Lemmas.InfinityCat.EquivalenceOverFibration

/-!
# Tests for fibrations classified by diagrams

The space of the vertex of a Kan complex is that complex and the map of the edge of a map is that
map.  The edges between two spaces are exactly the maps, degenerate edges are identities, three
edges bound a triangle exactly when the map of the long one is homotopic to the composite of the
two others, and an edge is invertible exactly when its map is a homotopy equivalence.  The
comparison maps from the values lie over their vertices and lose nothing.  The constant diagram at
the ordered set `0 < 1` has its nerve for unstraightening, with the arrow from `0` to `1` and none
backwards, and this nerve is classified by it, while the point is not, nor does the constant
diagram at a point classify this nerve.  The space of two isomorphic points is classified by its
constant diagram, which classifies the point as well, and two separate points do not classify one.
Over an edge of the base there is a coCartesian edge from an object to its image; for the inclusion
of `1` in `0 < 1` no edge over it ends at `0`, so transport is covariant, and the one object of a
point has one vertex over it.
Over any base the unstraightening of a diagram is a coCartesian fibration classified by it, and
over an infinity-category every coCartesian fibration is classified by a diagram, which is unique
up to natural equivalence.
Higher arrows of the values are kept: the constant diagram at `K(ℤ/2, 2)` has a non-contractible
unstraightening, though the homotopy category of this value is a point.  As a diagram of spaces it
has elements that are not contractible, although there is one component.
Over any base the elements of a diagram of spaces form a left fibration that it classifies, with
fibres equivalent to the values and transport by the maps of the edges; for the map from the empty
space to a point this is no right fibration.  Over an infinity-category every left fibration is
classified by a diagram of spaces, which is unique up to natural equivalence.
A vertex of the section space is a section, and a family lies in it exactly when it lies over the
base: the identity has one section in every degree and the sections of a product projection are
all maps to the factor.  Evaluation restricts a family to the vertex, with values in the fibre, so
that the section of an automorphism has the values of its inverse, and the evaluations are the only
natural maps from section spaces to the total spaces.
-/

namespace InfinityCat.ClassifyingFibrationSanity

universe v u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite
  CartesianMonoidalCategory SSet

/-! ### Spaces -/

/-- The simplicial category of Kan complexes. -/
abbrev KanObj : Type (u + 1) :=
  ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u})

/-- The vertex of the infinity-category of spaces given by a Kan complex. -/
noncomputable def spaceVertex (X : KanObj.{u}) : infinityCategoryOfSpaces.{u} _⦋0⦌ :=
  (CoherentNerve.ofNerve KanObj.{u}).app _ (nerveEquiv.symm X)

/-- The space of the vertex of a Kan complex is that Kan complex. -/
theorem space_spaceVertex (X : KanObj.{u}) : Spaces.space (spaceVertex X) = X.obj := rfl

/-- The space agrees with the Kan complex of a vertex used for discrete objects. -/
theorem space_eq_simplexSpace (x : infinityCategoryOfSpaces.{u} _⦋0⦌) :
    Spaces.space x = simplexSpace x 0 := rfl

/-- The edge of the infinity-category of spaces given by a map of Kan complexes. -/
noncomputable def spaceEdge {X Y : KanObj.{u}} (f : X ⟶ Y) :
    Edge (spaceVertex X) (spaceVertex Y) :=
  Edge.mk ((CoherentNerve.ofNerve KanObj.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    ((SSet.δ_naturality_apply (CoherentNerve.ofNerve KanObj.{u}) (n := 0) 1
      (ComposableArrows.mk₁ f)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)))
    ((SSet.δ_naturality_apply (CoherentNerve.ofNerve KanObj.{u}) (n := 0) 0
      (ComposableArrows.mk₁ f)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)))

/-- The map of the edge of a map of Kan complexes is that map. -/
theorem map_spaceEdge {X Y : KanObj.{u}} (f : X ⟶ Y) : Spaces.map (spaceEdge f) = f.hom := by
  have k := CoherentNerve.underlying_ofOrderFunctor_map_edgePath (C := KanObj.{u})
    (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ f)
    (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))
  exact (Category.id_comp _).trans
    ((Category.comp_id _).trans (congrArg (fun g => g.hom) k))

/-! ### Values over their vertices -/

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

/-- An element restricted along an equality has the same diagrams. -/
theorem cast_diagram {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {F : EnrichedFunctor SSet.{v} C SSet.{v}} {J : Type v} [LinearOrder J]
    {σ σ' : EnrichedFunctor SSet.{v} (SimplicialThickening J) C} (h : σ = σ')
    (c : ElementCone F σ') (j : SimplicialThickening J) :
    HEq ((h ▸ c : ElementCone F σ).diagram j) (c.diagram j) := by
  subst h
  rfl

/-- The comparison map from a value loses nothing, in any degree. -/
theorem elements_inclusion_injective {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (F : EnrichedFunctor SSet.{v} C SSet.{v}) {K : SSet.{v}}
    (p : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C) (k : K _⦋0⦌)
    (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((elements.fibreInclusion F p k ≫ Subcomplex.ι _).app d) := by
  intro x y h
  have h2 : HEq (ElementCone.ofValue (F := F) _ x) (ElementCone.ofValue (F := F) _ y) :=
    (eqRec_heq _ _).symm.trans ((Sigma.mk.inj_iff.1 h).2.trans (eqRec_heq _ _))
  have h3 : (elements.value F p k).map (𝟙 d) x = (elements.value F p k).map (𝟙 d) y :=
    congrArg (fun c => (c.diagram ⟨⟨Fin.last d.unop.len⟩⟩).app d (fullChain.{v} d.unop.len))
      (eq_of_heq h2)
  rwa [Functor.map_id_apply, Functor.map_id_apply] at h3

variable {K : SSet.{u}}

/-- The comparison map from a value of a diagram of infinity-categories loses nothing. -/
theorem catElements_inclusion_injective (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})
    (k : K _⦋0⦌) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((catElements.inclusion p k).app d) :=
  elements_inclusion_injective CatObj.forget p k d

/-- The comparison map from a value of a diagram of infinity-categories lies over its vertex. -/
theorem catElements_inclusion_proj (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})
    (k : K _⦋0⦌) : catElements.inclusion p k ≫ catElements.proj p = SSet.const k := by
  ext d x
  change K.map (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op k = K.map (d.unop.const _ 0).op k
  rfl

/-- The comparison map from a value of a diagram of spaces loses nothing. -/
theorem spaceElements_inclusion_injective
    (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ infinityCategoryOfSpaces.{u}) (k : K _⦋0⦌)
    (d : SimplexCategoryᵒᵖ) : Function.Injective ((spaceElements.inclusion p k).app d) :=
  elements_inclusion_injective kanForget p k d

/-- The comparison map from a value of a diagram of spaces lies over its vertex. -/
theorem spaceElements_inclusion_proj
    (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ infinityCategoryOfSpaces.{u}) (k : K _⦋0⦌) :
    spaceElements.inclusion p k ≫ spaceElements.proj p = SSet.const k := by
  ext d x
  change K.map (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op k = K.map (d.unop.const _ 0).op k
  rfl

/-! ### Constant diagrams on a point -/

section Point

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  (F : EnrichedFunctor SSet.{v} C SSet.{v}) (c₀ : (SimplicialNerve C) _⦋0⦌)

/-- The diagram on a point at a vertex. -/
noncomputable def constDiagram :
    SSet.uliftFunctor.{u, v}.obj (Δ[0] : SSet.{v}) ⟶ SimplicialNerve C :=
  SSet.const c₀

/-- The vertex of the point. -/
def pt : (Δ[0] : SSet.{v}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- A point has one simplex in each degree. -/
theorem point_subsingleton (d : SimplexCategoryᵒᵖ) : Subsingleton ((Δ[0] : SSet.{v}).obj d) :=
  ⟨fun _ _ => stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩

/-- The stage that starts at its end. -/
def trivialStage {J : Type v} [LinearOrder J] (j : SimplicialThickening J) : Stage j :=
  ⟨j, 𝟙 j⟩

/-- In the unstraightening of a constant diagram the diagram at a stage depends only on the
starting vertex of the stage. -/
theorem diagram_stage {n : ℕ} (b : (Δ[0] : SSet.{v}) _⦋n⦌)
    (σ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C)
    (hσ : σ = (constDiagram c₀).app _ ⟨b⟩) (c : ElementCone F σ)
    (j : SimplicialThickening (ULift.{v} (Fin (n + 1)))) (a : Stage j) :
    HEq ((c.diagram j).app (op ⦋0⦌) (ComposableArrows.mk₀ a))
      ((c.diagram a.start).app (op ⦋0⦌) (ComposableArrows.mk₀ (trivialStage a.start))) := by
  subst hσ
  let v : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C := c₀
  let f := SimplicialThickening.functor
    (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).toOrderHom.uliftMap
  have h : f.map a.start j ≫ v.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩ = toUnit _ ≫ eId SSet (v.obj ⟨⟨0⟩⟩) :=
    (congrArg (· ≫ _) (ElementCone.point_hom_eq (f.map a.start j))).trans
      ((Category.assoc _ _ _).trans (congrArg (toUnit _ ≫ ·) (v.map_id ⟨⟨0⟩⟩)))
  have h' : ((constDiagram c₀).app (op ⦋n⦌) ⟨b⟩).map a.start j ≫ F.map _ _ =
      toUnit _ ≫ eId SSet (F.obj (v.obj ⟨⟨0⟩⟩)) :=
    (congrArg (· ≫ F.map _ _) h).trans ((Category.assoc _ _ _).trans
      (congrArg (toUnit _ ≫ ·) (F.map_id _)))
  have key := ConcreteCategory.congr_hom (NatTrans.congr_app (c.diagram_act a.start j) (op ⦋0⦌))
    (show (nerve (Stage a.start) ⊗ (a.start ⟶[SSet] j) : SSet.{v}).obj (op ⦋0⦌) from
      (ComposableArrows.mk₀ (trivialStage a.start), ComposableArrows.mk₀ a.path))
  refine heq_of_eq (Eq.trans ?_ (key.trans ?_))
  · exact congrArg ((c.diagram j).app _) (ComposableArrows.ext₀
      (congrArg (Sigma.mk a.start) (Category.id_comp a.path).symm))
  · exact congrArg (fun m => (evalMap (F.obj (v.obj ⟨⟨0⟩⟩)) (F.obj (v.obj ⟨⟨0⟩⟩))).app (op ⦋0⦌)
      (show (F.obj (v.obj ⟨⟨0⟩⟩) ⊗ sHom (F.obj (v.obj ⟨⟨0⟩⟩)) (F.obj (v.obj ⟨⟨0⟩⟩)) :
          SSet.{v}).obj (op ⦋0⦌) from
        ((c.diagram a.start).app (op ⦋0⦌) (ComposableArrows.mk₀ (trivialStage a.start)),
          m.app (op ⦋0⦌) (ComposableArrows.mk₀ a.path)))) h'

/-- A simplicial set whose simplices are determined by their vertices. -/
def IsVertexDetermined (X : SSet.{v}) : Prop :=
  ∀ (n : ℕ) (x y : X _⦋n⦌),
    (∀ i : Fin (n + 1), X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x =
      X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op y) → x = y

/-- The nerve of a thin category, a preorder say, is determined by its vertices. -/
theorem isVertexDetermined_nerve (P : Type v) [Category.{v} P] [Quiver.IsThin P] :
    IsVertexDetermined (nerve P) :=
  fun _ _ _ h => CategoryTheory.Functor.ext
    (fun i => congrArg (fun z : ComposableArrows P 0 => z.obj 0) (h i))
    fun _ _ _ => Subsingleton.elim _ _

/-- The comparison map of a constant diagram on a point at a value determined by its vertices
is bijective in every degree. -/
theorem inclusion_bijective (hF : IsVertexDetermined (elements.value F (constDiagram c₀) pt))
    (n : ℕ) :
    Function.Bijective
      ((elements.fibreInclusion F (constDiagram c₀) pt ≫ Subcomplex.ι _).app (op ⦋n⦌)) := by
  refine ⟨elements_inclusion_injective F _ _ _, fun z => ?_⟩
  obtain ⟨b, c⟩ := z
  let x : (elements.value F (constDiagram c₀) pt) _⦋n⦌ :=
    (c.diagram ⟨⟨Fin.last n⟩⟩).app (op ⦋n⦌) (fullChain.{v} n)
  refine ⟨x, elements.Simplex.ext F _ ((point_subsingleton _).elim _ _) ?_⟩
  refine (eqRec_heq _ _).trans (ElementCone.hext ?_ fun j => heq_of_eq ?_)
  · exact congrArg (fun e => (constDiagram c₀).app (op ⦋n⦌) ⟨e⟩) ((point_subsingleton _).elim
      ((Δ[0] : SSet.{v}).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 ≫ 𝟙 _).op pt) b) ▸
      (NatTrans.naturality_apply (constDiagram c₀) (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 ≫ 𝟙 _).op
        ⟨pt⟩).symm
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  obtain ⟨⟨m⟩⟩ := d
  refine hF m _ _ fun i => ?_
  let a : Stage j := (show ComposableArrows (Stage j) m from y).obj i
  have hr := fun r : Stage (⟨⟨Fin.last n⟩⟩ : SimplicialThickening (ULift.{v} (Fin (n + 1)))) =>
    diagram_stage F c₀ b _ rfl c _ r
  refine (NatTrans.naturality_apply _ _ _).symm.trans (Eq.trans ?_
    (NatTrans.naturality_apply (c.diagram j) _ _))
  refine Eq.trans ?_ ((eq_of_heq ((hr ((fullChain.{v} n).obj a.start.as.down)).trans
    (diagram_stage F c₀ b _ rfl c j a).symm)).trans
      (congrArg ((c.diagram j).app _) (ComposableArrows.ext₀ rfl)))
  refine (Eq.trans ?_ (NatTrans.naturality_apply (c.diagram ⟨⟨Fin.last n⟩⟩)
    (SimplexCategory.const ⦋0⦌ ⦋n⦌ a.start.as.down).op (fullChain.{v} n)).symm).trans
      (congrArg ((c.diagram _).app _) (ComposableArrows.ext₀ rfl))
  exact congrArg (fun g => (elements.value F (constDiagram c₀) pt).map g x)
    (congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))))

/-- So that comparison map is an isomorphism. -/
theorem isIso_inclusion (hF : IsVertexDetermined (elements.value F (constDiagram c₀) pt)) :
    IsIso (elements.fibreInclusion F (constDiagram c₀) pt ≫ Subcomplex.ι _) :=
  (NatTrans.isIso_iff_isIso_app _).2 fun d => by
    obtain ⟨⟨n⟩⟩ := d
    exact (isIso_iff_bijective _).2 (inclusion_bijective F c₀ hF n)

end Point

/-! ### Classified fibrations -/

/-- Every inner fibration over a point is a coCartesian fibration. -/
theorem isCoCartesianFibration_point {X : SSet.{u}} (q : X ⟶ (Δ[0] : SSet.{u}))
    [InnerFibration q] : IsCoCartesianFibration q := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 0
  exact ⟨inferInstance, fun x f _ => ⟨X.σ 0 x, δ_comp_σ_succ_apply 0 x,
    stdSimplex.objEquiv.injective (Subsingleton.elim _ _), isCoCartesianEdge_σ inferInstance x⟩⟩

/-- A map over the base with an inverse that is one strictly is an equivalence over the base. -/
theorem isEquivalenceOver_of_isIso {X Y S : SSet.{u}} (q : X ⟶ S) (q' : Y ⟶ S) [InnerFibration q]
    [InnerFibration q'] (e : X ⟶ Y) [IsIso e] (h : e ≫ q' = q) : IsEquivalenceOver q q' e :=
  ⟨h, inv e, by rw [← h, IsIso.inv_hom_id_assoc],
    by rw [IsIso.hom_inv_id]; exact EquivalentOverSanity.areNaturallyEquivalentOver_refl q (𝟙 X),
    by rw [IsIso.inv_hom_id]; exact EquivalentOverSanity.areNaturallyEquivalentOver_refl q' (𝟙 Y)⟩

/-- The projection of the unstraightening is a coCartesian fibration, over any base. -/
theorem isCoCartesianFibration_proj {K : SSet.{u}}
    (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) :
    IsCoCartesianFibration (catElements.proj p) :=
  isCoCartesianFibration_catElementsProj p

/-- The unstraightening of a diagram is a coCartesian fibration that it classifies. -/
theorem isClassifyingEquivalence_id {K : SSet.{u}}
    (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) :
    IsClassifyingEquivalence p (catElements.proj p) (𝟙 (catElements p)) :=
  have := (isCoCartesianFibration_proj p).1
  ⟨isCoCartesianFibration_proj p, isEquivalenceOver_of_isIso _ _ _ (Category.id_comp _)⟩

/-- Over an infinity-category an equivalence over the base is enough: a map that is equivalent to
the unstraightening is a coCartesian fibration by itself. -/
theorem isClassifyingEquivalence_iff_isEquivalenceOver {K X : SSet.{u}} [Quasicategory K]
    {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {q : X ⟶ K} {e : catElements p ⟶ X} :
    IsClassifyingEquivalence p q e ↔ IsEquivalenceOver (catElements.proj p) q e :=
  ⟨fun h => h.2, fun h => ⟨h.isCoCartesianFibration (isCoCartesianFibration_proj p), h⟩⟩

/-- Every coCartesian fibration over an infinity-category is classified by a diagram. -/
theorem exists_diagram_isClassifyingEquivalence {K X : SSet.{u}} [Quasicategory K] {q : X ⟶ K}
    (hq : IsCoCartesianFibration q) :
    ∃ (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) (e : catElements p ⟶ X),
      IsClassifyingEquivalence p q e :=
  exists_isClassifyingEquivalence hq

/-- Two diagrams that classify the same fibration are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isClassifyingEquivalence {K X : SSet.{u}} [Quasicategory K]
    {p p' : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {q : X ⟶ K}
    {e : catElements p ⟶ X} {e' : catElements p' ⟶ X} (h : IsClassifyingEquivalence p q e)
    (h' : IsClassifyingEquivalence p' q e') : AreNaturallyEquivalent p p' := by
  have := h.1.1
  obtain ⟨H, h₀, h₁, hH⟩ := exists_transformation_of_isClassifyingEquivalence h h' (𝟙 X)
    (Category.id_comp _) fun _ ha => ha
  refine ⟨H, h₀, h₁, fun ⟨k⟩ => ?_⟩
  let c : Edge (p.app _ ⟨k⟩) (p'.app _ ⟨k⟩) := Edge.mk _
    ((δ_one_component H ⟨k⟩).trans (congrArg (fun f => f.app _ ⟨k⟩) h₀))
    ((δ_zero_component H ⟨k⟩).trans (congrArg (fun f => f.app _ ⟨k⟩) h₁))
  exact isInvertibleEdge_of_edge_eq (f := c) rfl (isInvertibleEdge_of_areNaturallyEquivalentOver
    h h' (isEquivalenceOver_of_isIso q q (𝟙 X) (Category.id_comp q)) k c (hH k c rfl))

/-- The comparison map of a value factors through an equivalence onto the fibre over its
vertex. -/
theorem exists_isEquivalence_inclusion_fibre {K : SSet.{u}}
    (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) (k : K _⦋0⦌) :
    ∃ φ : (CatInfty.obj (p.app _ ⟨k⟩)).obj ⟶ (fibre (catElements.proj p) k : SSet.{u}),
      φ ≫ (fibre (catElements.proj p) k).ι = catElements.inclusion p k ∧ IsEquivalence φ :=
  ⟨elements.fibreInclusion CatObj.forget p k, rfl, isEquivalence_fibreInclusion p k⟩

/-- The infinity-category of the ordered set `0 < 1`. -/
def arrowObj : SSet.QCat.{0} :=
  ⟨nerve (Fin 2), inferInstanceAs (Quasicategory (nerve (Fin 2)))⟩

/-- The constant diagram at the nerve of `0 < 1`. -/
noncomputable def atArrow :
    SSet.uliftFunctor.{1, 0}.obj (Δ[0] : SSet.{0}) ⟶ CatInfty.{0} :=
  SSet.const ((CoherentNerve.ofNerve CatObj.{0}).app _ (nerveEquiv.symm (arrowObj : CatObj.{0})))

/-- The value of the constant diagram is the nerve of `0 < 1`. -/
theorem obj_atArrow : (CatInfty.obj (atArrow.app _ ⟨pt⟩)).obj = nerve (Fin 2) := rfl

/-- The unstraightening of the constant diagram at the nerve of `0 < 1` is that nerve: its edges
go from `0` to `1` and not backwards. -/
theorem isIso_inclusion_atArrow : IsIso (catElements.inclusion atArrow pt) :=
  isIso_inclusion CatObj.forget _ (isVertexDetermined_nerve (Fin 2))

/-- The element of the unstraightening at an object of `0 < 1`. -/
noncomputable def elementAt (i : Fin 2) : (catElements atArrow) _⦋0⦌ :=
  (catElements.inclusion atArrow pt).app _ (ComposableArrows.mk₀ i)

/-- An edge goes from `0` to `1` and none from `1` to `0`: the fibre is the value and not its
opposite. -/
theorem edge_atArrow :
    (∃ z, (catElements atArrow).δ 1 z = elementAt 0 ∧ (catElements atArrow).δ 0 z = elementAt 1) ∧
      ¬ ∃ z, (catElements atArrow).δ 1 z = elementAt 1 ∧
        (catElements atArrow).δ 0 z = elementAt 0 := by
  refine ⟨⟨(catElements.inclusion atArrow pt).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (homOfLE (Fin.zero_le (1 : Fin 2)))),
    (δ_naturality_apply (catElements.inclusion atArrow pt) (n := 0) 1 _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl)),
    (δ_naturality_apply (catElements.inclusion atArrow pt) (n := 0) 0 _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))⟩, ?_⟩
  rintro ⟨z, h₁, h₀⟩
  obtain ⟨f, rfl⟩ := (inclusion_bijective CatObj.forget
    ((CoherentNerve.ofNerve CatObj.{0}).app _ (nerveEquiv.symm (arrowObj : CatObj.{0})))
    (isVertexDetermined_nerve (Fin 2)) 1).2 z
  obtain ⟨x, y, φ, rfl⟩ := ComposableArrows.mk₁_surjective f
  have hx : x = 1 := congrArg (fun w : ComposableArrows (Fin 2) 0 => w.obj 0)
    ((catElements_inclusion_injective atArrow pt _)
      ((δ_naturality_apply (catElements.inclusion atArrow pt) (n := 0) 1 _).trans h₁))
  have hy : y = 0 := congrArg (fun w : ComposableArrows (Fin 2) 0 => w.obj 0)
    ((catElements_inclusion_injective atArrow pt _)
      ((δ_naturality_apply (catElements.inclusion atArrow pt) (n := 0) 0 _).trans h₀))
  subst hx hy
  exact absurd (leOfHom φ) (by decide)

/-- An edge of the unstraightening joins two different objects of one value, by an arrow that is
not invertible: whole values are assembled and not their cores. -/
theorem exists_edge_between_distinct_atArrow :
    ∃ z, (catElements atArrow).δ (n := 0) 1 z ≠ (catElements atArrow).δ 0 z := by
  obtain ⟨z, h₁, h₀⟩ := edge_atArrow.1
  refine ⟨z, fun h => absurd (congrArg (fun w : ComposableArrows (Fin 2) 0 => w.obj 0)
    (catElements_inclusion_injective atArrow pt _ (h₁.symm.trans (h.trans h₀)))) (by decide)⟩

/-- An isomorphism of infinity-categories is an equivalence over the point. -/
theorem isEquivalenceOver_point_of_isIso {X Y : SSet.{u}} [Quasicategory Y]
    (p : X ⟶ (Δ[0] : SSet.{u})) (q : Y ⟶ (Δ[0] : SSet.{u})) (i : Y ⟶ X) (hi : IsIso i) :
    IsCoCartesianFibration q ∧ IsEquivalenceOver p q (inv i) := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 0
  have : InnerFibration q :=
    (quasicategory_iff_of_isTerminal q stdSimplex.isTerminalObj₀).1 inferInstance
  have hp : p = inv i ≫ q := stdSimplex.isTerminalObj₀.hom_ext _ _
  have : InnerFibration p := ⟨by
    rw [hp]
    exact (innerFibrations.cancel_left_of_respectsIso _ _).2 InnerFibration.mem⟩
  exact ⟨isCoCartesianFibration_point q, isEquivalenceOver_of_isIso p q (inv i) hp.symm⟩

/-- The constant diagram at the nerve of `0 < 1` classifies that nerve over the point. -/
theorem exists_isClassifyingEquivalence_atArrow :
    ∃ e : catElements atArrow ⟶ nerve (Fin 2),
      IsClassifyingEquivalence atArrow (stdSimplex.isTerminalObj₀.from (nerve (Fin 2))) e := by
  have : Quasicategory (CatInfty.obj (atArrow.app _ ⟨pt⟩)).obj :=
    (CatInfty.obj (atArrow.app _ ⟨pt⟩)).property
  exact ⟨@inv _ _ _ _ (catElements.inclusion atArrow pt) isIso_inclusion_atArrow,
    isEquivalenceOver_point_of_isIso (catElements.proj atArrow) _
      (catElements.inclusion atArrow pt) isIso_inclusion_atArrow⟩

/-- The infinity-category of one point. -/
def pointObj : SSet.QCat.{0} :=
  ⟨nerve (Fin 1), inferInstanceAs (Quasicategory (nerve (Fin 1)))⟩

/-- The constant diagram at a point. -/
noncomputable def atPoint :
    SSet.uliftFunctor.{1, 0}.obj (Δ[0] : SSet.{0}) ⟶ CatInfty.{0} :=
  SSet.const ((CoherentNerve.ofNerve CatObj.{0}).app _ (nerveEquiv.symm (pointObj : CatObj.{0})))

/-- The constant diagram at a point does not classify the nerve of `0 < 1`, although that nerve
retracts to a point. -/
theorem not_isClassifyingEquivalence_atPoint (e : catElements atPoint ⟶ nerve (Fin 2)) :
    ¬ IsClassifyingEquivalence atPoint (stdSimplex.isTerminalObj₀.from (nerve (Fin 2))) e := by
  rintro ⟨-, -, g, -, -, h⟩
  obtain ⟨h, h₀, h₁, hh⟩ := EquivalentOverSanity.areNaturallyEquivalent_of_over h
  have hsub : Subsingleton ((catElements atPoint) _⦋0⦌) := ⟨fun a b => by
    have hb := inclusion_bijective CatObj.forget
      ((CoherentNerve.ofNerve CatObj.{0}).app _ (nerveEquiv.symm (pointObj : CatObj.{0})))
      (isVertexDetermined_nerve (Fin 1)) 0
    obtain ⟨a, rfl⟩ := hb.2 a
    obtain ⟨b, rfl⟩ := hb.2 b
    exact congrArg _ (ComposableArrows.ext₀ (Subsingleton.elim (α := Fin 1) _ _))⟩
  have hs : ∀ w : (nerve (Fin 2)) _⦋0⦌,
      (((g ≫ e).app _ w : ComposableArrows (Fin 2) 0)).obj 0 = w.obj 0 := fun w => by
    obtain ⟨x, y, φ, he⟩ := ComposableArrows.mk₁_surjective
      (yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ h))
    have hsrc := δ_one_component h w
    have htgt := δ_zero_component h w
    rw [he] at hsrc htgt
    have : IsIso φ := (EquivalenceSanity.isInvertibleEdge_nerve_iff _).1
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (f' := nerve.edgeMk φ) he (hh w))
    have hx := congrArg (fun z : ComposableArrows (Fin 2) 0 => z.obj 0)
      (hsrc.trans (congrArg (fun m : nerve (Fin 2) ⟶ nerve (Fin 2) => m.app _ w) h₀))
    have hy := congrArg (fun z : ComposableArrows (Fin 2) 0 => z.obj 0)
      (htgt.trans (congrArg (fun m : nerve (Fin 2) ⟶ nerve (Fin 2) => m.app _ w) h₁))
    exact hx.symm.trans ((le_antisymm (leOfHom φ) (leOfHom (inv φ))).trans hy)
  have h01 : g.app (op ⦋0⦌) (ComposableArrows.mk₀ (0 : Fin 2)) =
      g.app (op ⦋0⦌) (ComposableArrows.mk₀ (1 : Fin 2)) := hsub.elim _ _
  refine absurd ((hs (ComposableArrows.mk₀ 0)).symm.trans
    ((congrArg (fun z => ((e.app _ z : ComposableArrows (Fin 2) 0)).obj 0) h01).trans
      (hs (ComposableArrows.mk₀ 1)))) (by decide)

/-- The constant diagram at the nerve of `0 < 1` does not classify the point over itself, though
the projection lies over the point and has a section. -/
theorem not_isClassifyingEquivalence_point :
    ¬ IsClassifyingEquivalence atArrow (𝟙 (Δ[0] : SSet.{0})) (catElements.proj atArrow) := by
  rintro ⟨-, -, g, -, h, -⟩
  obtain ⟨h, h₀, h₁, hh⟩ := EquivalentOverSanity.areNaturallyEquivalent_of_over h
  have hi : IsIso (catElements.inclusion atArrow pt) := isIso_inclusion_atArrow
  have hs : ∀ b, (catElements.proj atArrow ≫ g).app _ (elementAt b) = elementAt b := fun b => by
    let z := yonedaEquiv (lift (SSet.const (elementAt b)) (𝟙 Δ[1]) ≫ h)
    obtain ⟨f, hf⟩ := (inclusion_bijective CatObj.forget
      ((CoherentNerve.ofNerve CatObj.{0}).app _ (nerveEquiv.symm (arrowObj : CatObj.{0})))
      (isVertexDetermined_nerve (Fin 2)) 1).2 z
    obtain ⟨x, y, φ, rfl⟩ := ComposableArrows.mk₁_surjective f
    have hz : (@inv _ _ _ _ (catElements.inclusion atArrow pt) hi).app (op ⦋1⦌) z =
        ComposableArrows.mk₁ φ :=
      (congrArg _ hf.symm).trans (ConcreteCategory.congr_hom (NatTrans.congr_app
        (@IsIso.hom_inv_id _ _ _ _ (catElements.inclusion atArrow pt) hi) (op ⦋1⦌)) _)
    have : IsIso φ := (EquivalenceSanity.isInvertibleEdge_nerve_iff _).1
      (isInvertibleEdge_of_edge_eq (f' := nerve.edgeMk φ)
        (f := (Edge.mk' z).map (@inv _ _ _ _ (catElements.inclusion atArrow pt) hi)) hz
        ((hh (elementAt b)).map (@inv _ _ _ _ (catElements.inclusion atArrow pt) hi)))
    obtain rfl : x = y := le_antisymm (leOfHom φ) (leOfHom (inv φ))
    have hsrc := (δ_naturality_apply (catElements.inclusion atArrow pt) (n := 0) 1
      (ComposableArrows.mk₁ φ)).trans ((congrArg _ hf).trans ((δ_one_component h _).trans
        (congrArg (fun m : catElements atArrow ⟶ catElements atArrow => m.app _ (elementAt b)) h₀)))
    have htgt := (δ_naturality_apply (catElements.inclusion atArrow pt) (n := 0) 0
      (ComposableArrows.mk₁ φ)).trans ((congrArg _ hf).trans ((δ_zero_component h _).trans
        (congrArg (fun m : catElements atArrow ⟶ catElements atArrow => m.app _ (elementAt b)) h₁)))
    exact htgt.symm.trans ((congrArg _ (show (nerve (Fin 2)).δ 0 (ComposableArrows.mk₁ φ) =
      (nerve (Fin 2)).δ 1 (ComposableArrows.mk₁ φ) from ComposableArrows.ext₀ rfl)).trans hsrc)
  have h01 : elementAt 0 = elementAt 1 := (hs 0).symm.trans
    ((congrArg (g.app (op ⦋0⦌)) ((point_subsingleton _).elim _ _)).trans (hs 1))
  exact absurd (congrArg (fun w : ComposableArrows (Fin 2) 0 => w.obj 0)
    (catElements_inclusion_injective atArrow pt _ h01)) (by decide)

/-! ### Higher arrows of the values -/

/-- The fibre of a map to a point is everything. -/
theorem isIso_fibre_pt_ι {X : SSet.{u}} (q : X ⟶ (Δ[0] : SSet.{u})) : IsIso (fibre q pt).ι :=
  have htop : Subcomplex.range (𝟙 X) ≤ fibre q pt :=
    range_le_fibre _ pt _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  ⟨Subcomplex.lift _ htop, by
    rw [← cancel_mono (fibre q pt).ι, Category.assoc, Subcomplex.lift_ι, Category.comp_id,
      Category.id_comp], Subcomplex.lift_ι _ htop⟩

/-- Over a point the comparison map from the value is an equivalence with the whole
unstraightening. -/
theorem isEquivalence_inclusion_pt
    (p : SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u}) ⟶ CatInfty.{u}) :
    IsEquivalence (catElements.inclusion p pt) := by
  obtain ⟨φ, hφ, he⟩ := exists_isEquivalence_inclusion_fibre p pt
  have := isIso_fibre_pt_ι (catElements.proj p)
  obtain ⟨_, h₂, -⟩ := id he
  rw [← hφ]
  exact he.comp (isEquivalence_of_isIso _)

/-- The space `K(ℤ/2, 2)`, whose homotopy category is a point, as an infinity-category. -/
noncomputable def cocycleObj : SSet.QCat.{0} :=
  ⟨FoundationalLemmas.TwoCocycles.Underlying, @quasicategory_fibre _ _ _
    FoundationalLemmas.TwoCocycles.isSymmetricMonoidal_proj.isCoCartesianFibration.1 _⟩

/-- The constant diagram at this space. -/
noncomputable def atCocycles :
    SSet.uliftFunctor.{1, 0}.obj (Δ[0] : SSet.{0}) ⟶ CatInfty.{0} :=
  SSet.const ((CoherentNerve.ofNerve CatObj.{0}).app _ (nerveEquiv.symm (cocycleObj : CatObj.{0})))

/-- The unstraightening keeps the higher arrows of the values: that of the constant diagram at
`K(ℤ/2, 2)` is not contractible, though the homotopy category of this value is a point. -/
theorem not_areNaturallyEquivalent_const_id_atCocycles (z : (catElements atCocycles) _⦋0⦌) :
    ¬ AreNaturallyEquivalent (SSet.const z) (𝟙 (catElements atCocycles)) := by
  intro h
  obtain ⟨h₁, _, g, hg, -⟩ := isEquivalence_inclusion_pt atCocycles
  refine FoundationalLemmas.TwoCocycles.not_areNaturallyEquivalent_const_id (g.app _ z) ?_
  have h' := (h.comp_left (catElements.inclusion atCocycles pt)).comp_right g
  rw [comp_const, const_comp, Category.comp_id] at h'
  exact h'.trans hg.symm

/-! ### Transport along an edge of the base -/

/-- Over a vertex with a one-object value there is exactly one vertex of the unstraightening. -/
theorem existsUnique_vertex_over {K : SSet.{u}}
    (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) (k : K _⦋0⦌)
    (x₀ : (CatInfty.obj (p.app _ ⟨k⟩)).obj _⦋0⦌) (h : ∀ x, x = x₀) :
    ∃! z : (catElements p) _⦋0⦌, (catElements.proj p).app _ z = k := by
  have hproj : (catElements.proj p).app _ ((catElements.inclusion p k).app _ x₀) = k :=
    (ConcreteCategory.congr_hom (congr_app (catElements_inclusion_proj p k) _) x₀).trans
      ((congrArg (fun φ => K.map (Quiver.Hom.op φ) k)
        (Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _))).trans
          (Functor.map_id_apply K _ k))
  refine ⟨_, hproj, fun z hz => ?_⟩
  let j₀ : Idx.{u} (op ⦋0⦌) := ⟨(0 : Fin 1)⟩
  let a : (StageChains j₀).obj (op ⦋0⦌) := ComposableArrows.mk₀ (trivialStage _)
  refine catElements_ext (hz.trans hproj.symm) fun d j v => ?_
  obtain rfl : j = j₀ := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
  have hv : v = (StageChains j₀).map (SimplexCategory.const d.unop ⦋0⦌ 0).op a := by
    refine StageChains.ext (fun l => ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _))
      fun l => Set.ext fun t => ?_
    obtain rfl : t = j₀ := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
    exact iff_of_true (v.obj l).path.right rfl
  rw [hv, catValue_map, catValue_map]
  refine CatObj.map_congr _ ?_
  have key : ∀ (w : (catElements p) _⦋0⦌), (catElements.proj p).app _ w = k →
      (⟨_, catValue w j₀ a⟩ : Σ X : CatObj.{u}, X.carrier _⦋0⦌) = ⟨vertexValue p k, x₀⟩ := by
    rintro ⟨b, c⟩ hb
    obtain rfl : b = k := hb
    exact congrArg (Sigma.mk _) (h _)
  exact (key z hz).trans (key _ hproj).symm

/-- Along every edge the unstraightening has a coCartesian edge from an object to its image under
the functor of that edge. -/
theorem exists_coCartesianEdge_transport {K : SSet.{u}}
    (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) (σ : K _⦋1⦌)
    (x : (vertexValue p (K.δ 1 σ)).carrier _⦋0⦌) :
    ∃ z, (catElements.proj p).app _ z = σ ∧ IsCoCartesianEdge (catElements.proj p) z ∧
      (catElements p).δ 1 z = (catElements.inclusion p (K.δ 1 σ)).app _ x ∧
      (catElements p).δ 0 z = (catElements.inclusion p (K.δ 0 σ)).app _
        ((CatInfty.functor ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj K)
          (x₀ := ULift.up (K.δ 1 σ)) (x₁ := ULift.up (K.δ 0 σ)) (ULift.up σ) rfl rfl).map p)).hom.app
            _ x) := by
  refine ⟨yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ edgeTransport p σ), ?_,
    (isCoCartesianTransformation_edgeTransport p σ).2 x, ?_, ?_⟩
  · exact (congrArg (fun φ => K.map φ σ)
      (congrArg Quiver.Hom.op ((stdSimplex.objEquiv.{u}).apply_symm_apply (𝟙 ⦋1⦌)))).trans
        (Functor.map_id_apply K _ σ)
  · rw [δ_one_component, ι₀_edgeTransport]
    rfl
  · rw [δ_zero_component, ι₁_edgeTransport]
    rfl

/-- The vertex `1` of `0 < 1`, as a map of infinity-categories. -/
def pick : @Quiver.Hom CatObj.{0} _ pointObj arrowObj :=
  nerveMap ((Functor.const (Fin 1)).obj (1 : Fin 2))

/-- The diagram on `0 → 1` at `pick`. -/
noncomputable def pickTarget :
    SSet.uliftFunctor.{1, 0}.obj (nerve (Fin 2) : SSet.{0}) ⟶ CatInfty.{0} :=
  ({ app := fun _ => ↾fun x => x.down ⋙ @ComposableArrows.mk₁ CatObj.{0} _ pointObj arrowObj pick
     naturality := fun _ _ g => by ext x; rfl } :
    SSet.uliftFunctor.{1, 0}.obj (nerve (Fin 2) : SSet.{0}) ⟶ nerve CatObj.{0}) ≫
      CoherentNerve.ofNerve CatObj.{0}

/-- The arrow of the base. -/
def baseEdge : (nerve (Fin 2) : SSet.{0}) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (Fin.zero_le (1 : Fin 2)))

/-- The element at the end. -/
noncomputable def endElement (i : Fin 2) : (catElements pickTarget) _⦋0⦌ :=
  (catElements.inclusion pickTarget ((nerve (Fin 2)).δ 0 baseEdge)).app _
    (ComposableArrows.mk₀ (C := Fin 2) i)

/-- The element at the start. -/
noncomputable def startElement : (catElements pickTarget) _⦋0⦌ :=
  (catElements.inclusion pickTarget ((nerve (Fin 2)).δ 1 baseEdge)).app _
    (ComposableArrows.mk₀ (C := Fin 1) 0)

/-- Over the arrow an edge goes from the one object at its start to `1`, the image of that object:
transport is covariant. -/
theorem exists_edge_pickTarget :
    ∃ z, (catElements.proj pickTarget).app _ z = baseEdge ∧
      IsCoCartesianEdge (catElements.proj pickTarget) z ∧
      (catElements pickTarget).δ 1 z = startElement ∧
      (catElements pickTarget).δ 0 z = endElement 1 :=
  exists_coCartesianEdge_transport pickTarget baseEdge (ComposableArrows.mk₀ (C := Fin 1) 0)

/-- The one object at the start is the only vertex over the start. -/
theorem existsUnique_vertex_start :
    ∃! z, (catElements.proj pickTarget).app (op ⦋0⦌) z = (nerve (Fin 2)).δ 1 baseEdge :=
  existsUnique_vertex_over pickTarget _ (ComposableArrows.mk₀ (C := Fin 1) 0)
    fun _ => ComposableArrows.ext₀ (Subsingleton.elim (α := Fin 1) _ _)

/-- No edge over the arrow ends at `0`, which is not beyond the image `1`: the fibres are the
values and not their opposites, and transport runs forwards. -/
theorem not_exists_edge_pickTarget :
    ¬ ∃ z, (catElements.proj pickTarget).app _ z = baseEdge ∧
      (catElements pickTarget).δ 0 z = endElement 0 := by
  rintro ⟨⟨b, c⟩, hb, h₀⟩
  obtain rfl : b = baseEdge := hb
  obtain ⟨e, e₁, e₀⟩ := ElementsSanity.exists_transport_edge c
  obtain ⟨x, y, φ, rfl⟩ := ComposableArrows.mk₁_surjective (e : ComposableArrows (Fin 2) 1)
  have hx : x = 1 := congrArg (fun w : ComposableArrows (Fin 2) 0 => w.obj 0) e₁
  have hy : y = 0 := by
    let j₀ : Idx.{0} (op ⦋0⦌) := ⟨(0 : Fin 1)⟩
    let a : (StageChains j₀).obj (op ⦋0⦌) := ComposableArrows.mk₀ (trivialStage _)
    have h := (catValue_push (SimplexCategory.δ (0 : Fin 2)).op
      (⟨baseEdge, c⟩ : (catElements pickTarget) _⦋1⦌) j₀ a).symm.trans
        ((catValue_congr (show (catElements pickTarget).map (SimplexCategory.δ (0 : Fin 2)).op
          ⟨baseEdge, c⟩ = endElement 0 from h₀) rfl).trans
          (sigma_catValue_fibreInclusion pickTarget _ _ j₀ a))
    have h' := congrArg (fun w : ComposableArrows (Fin 2) 0 => w.obj 0) e₀
    refine Eq.trans h' ?_
    refine Eq.trans ?_ (congrArg (fun w : ComposableArrows (Fin 2) 0 => w.obj 0)
      (eq_of_heq (Sigma.mk.inj_iff.1 h).2 :))
    refine congrArg (fun w => ((c.diagram ElementsSanity.j₁).app (op ⦋0⦌) w :
      ComposableArrows (Fin 2) 0).obj 0) (ComposableArrows.ext₀ ?_)
    exact Sigma.ext rfl (heq_of_eq (SimplicialThickening.hom_ext _ _ _ _ fun t => by
      change t ∈ ({⟨1⟩} : Set (Idx.{0} (op ⦋1⦌))) ↔
        t ∈ idxMap (SimplexCategory.δ (0 : Fin 2)).op '' ({⟨0⟩} : Set (Idx.{0} (op ⦋0⦌)))
      rw [Set.image_singleton]
      rfl))
  subst hx hy
  exact absurd (leOfHom φ) (by decide)

/-- The diagram at the inclusion of `1` classifies its unstraightening, and no edge over the arrow
ends at `0`. -/
theorem isClassifyingEquivalence_pickTarget :
    IsClassifyingEquivalence pickTarget (catElements.proj pickTarget) (𝟙 _) ∧
      ¬ ∃ z, (catElements.proj pickTarget).app _ z = baseEdge ∧
        (catElements pickTarget).δ 0 z = endElement 0 :=
  ⟨isClassifyingEquivalence_id pickTarget, not_exists_edge_pickTarget⟩

/-- A coCartesian fibration with such a diagram is not Cartesian: `0` has no lift. -/
theorem not_isCartesianFibration_pickTarget :
    ¬ IsCartesianFibration (catElements.proj pickTarget) := fun h => by
  obtain ⟨z, h₀, hz, -⟩ := h.2 (endElement 0) baseEdge
    ((ConcreteCategory.congr_hom (congr_app (catElements_inclusion_proj pickTarget _) (op ⦋0⦌))
      (ComposableArrows.mk₀ (C := Fin 2) 0)).trans
        ((congrArg (fun φ => (nerve (Fin 2)).map (Quiver.Hom.op φ) _)
          (Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _))).trans
            (Functor.map_id_apply _ _ _))).symm
  exact not_exists_edge_pickTarget ⟨z, hz, h₀⟩

/-- Over a point with a point for value the comparison map is an isomorphism, in every degree. -/
theorem isIso_inclusion_atPoint : IsIso (catElements.inclusion atPoint pt) :=
  isIso_inclusion CatObj.forget _ (isVertexDetermined_nerve (Fin 1))

/-- Over a point with a point for value there is exactly one vertex. -/
theorem existsUnique_vertex_atPoint :
    ∃! z, (catElements.proj atPoint).app (op ⦋0⦌) z = pt :=
  existsUnique_vertex_over atPoint pt (ComposableArrows.mk₀ (C := Fin 1) 0)
    fun _ => ComposableArrows.ext₀ (Subsingleton.elim (α := Fin 1) _ _)

/-- Two points, isomorphic in one way, as a space. -/
noncomputable def twoPoints : KanObj.{0} :=
  ⟨nerve (Codiscrete Bool), HigherCat.kanComplex_nerve_codiscrete Bool⟩

/-- The constant diagram of spaces at two isomorphic points. -/
noncomputable def atTwoPoints :
    SSet.uliftFunctor.{1, 0}.obj (Δ[0] : SSet.{0}) ⟶ infinityCategoryOfSpaces.{0} :=
  SSet.const (spaceVertex twoPoints)

/-- A constant diagram at a space classifies it over the point as a left fibration: here the
space of two isomorphic points. -/
theorem exists_isClassifyingEquivalenceOfSpaces_atTwoPoints :
    ∃ e : spaceElements atTwoPoints ⟶ nerve (Codiscrete Bool),
      IsClassifyingEquivalenceOfSpaces atTwoPoints
        (stdSimplex.isTerminalObj₀.from (nerve (Codiscrete Bool))) e := by
  have hi : IsIso (spaceElements.inclusion atTwoPoints pt) :=
    isIso_inclusion kanForget _ (isVertexDetermined_nerve (Codiscrete Bool))
  have hk : SSet.KanComplex (Spaces.space (atTwoPoints.app _ ⟨pt⟩)) :=
    HigherCat.kanComplex_nerve_codiscrete Bool
  have hcat := isEquivalenceOver_point_of_isIso (spaceElements.proj atTwoPoints)
    (stdSimplex.isTerminalObj₀.from (Spaces.space (atTwoPoints.app _ ⟨pt⟩)))
    (spaceElements.inclusion atTwoPoints pt) hi
  exact ⟨@inv _ _ _ _ (spaceElements.inclusion atTwoPoints pt) hi,
    @InfinityFoundations.leftFibrations_toPoint _ (HigherCat.kanComplex_nerve_codiscrete Bool),
    hcat.2⟩

/-- Two separate points as a space. -/
noncomputable def separatePoints : KanObj.{0} :=
  ⟨nerve (Discrete Bool), HigherCat.kanComplex_nerve_of_groupoid (Discrete Bool)⟩

/-- The constant diagram of spaces at two separate points. -/
noncomputable def atSeparatePoints :
    SSet.uliftFunctor.{1, 0}.obj (Δ[0] : SSet.{0}) ⟶ infinityCategoryOfSpaces.{0} :=
  SSet.const (spaceVertex separatePoints)

/-- The constant diagram at two separate points does not classify the point over itself, though
its projection lies over the point and has a section. -/
theorem not_isClassifyingEquivalenceOfSpaces_atSeparatePoints :
    ¬ IsClassifyingEquivalenceOfSpaces atSeparatePoints (𝟙 (Δ[0] : SSet.{0}))
      (spaceElements.proj atSeparatePoints) := by
  rintro ⟨-, -, g, -, h, -⟩
  obtain ⟨h, h₀, h₁, hh⟩ := EquivalentOverSanity.areNaturallyEquivalent_of_over h
  let i (b : Bool) : (spaceElements atSeparatePoints) _⦋0⦌ :=
    (spaceElements.inclusion atSeparatePoints pt).app _ (ComposableArrows.mk₀ (Discrete.mk b))
  have hs : ∀ b, (spaceElements.proj atSeparatePoints ≫ g).app _ (i b) = i b := fun b => by
    let z := yonedaEquiv (lift (SSet.const (i b)) (𝟙 Δ[1]) ≫ h)
    obtain ⟨f, hf⟩ := (inclusion_bijective kanForget (spaceVertex separatePoints)
      (isVertexDetermined_nerve (Discrete Bool)) 1).2 z
    obtain ⟨x, y, φ, rfl⟩ := ComposableArrows.mk₁_surjective f
    obtain rfl : x = y := Discrete.ext (Discrete.eq_of_hom φ)
    have hsrc := (δ_naturality_apply (spaceElements.inclusion atSeparatePoints pt) (n := 0) 1
      (ComposableArrows.mk₁ φ)).trans ((congrArg _ hf).trans ((δ_one_component h (i b)).trans
        (congrArg (fun m : spaceElements atSeparatePoints ⟶ spaceElements atSeparatePoints =>
          m.app _ (i b)) h₀)))
    have htgt := (δ_naturality_apply (spaceElements.inclusion atSeparatePoints pt) (n := 0) 0
      (ComposableArrows.mk₁ φ)).trans ((congrArg _ hf).trans ((δ_zero_component h (i b)).trans
        (congrArg (fun m : spaceElements atSeparatePoints ⟶ spaceElements atSeparatePoints =>
          m.app _ (i b)) h₁)))
    exact htgt.symm.trans ((congrArg _ (show (nerve (Discrete Bool)).δ 0 (ComposableArrows.mk₁ φ) =
      (nerve (Discrete Bool)).δ 1 (ComposableArrows.mk₁ φ) from ComposableArrows.ext₀ rfl)).trans
        hsrc)
  have h01 : i false = i true := (hs false).symm.trans
    ((congrArg (g.app (op ⦋0⦌)) ((point_subsingleton _).elim _ _)).trans (hs true))
  exact Bool.false_ne_true (congrArg (fun w : ComposableArrows (Discrete Bool) 0 => (w.obj 0).as)
    (spaceElements_inclusion_injective atSeparatePoints pt _ h01))

/-! ### Spaces among infinity-categories -/

/-- Every simplex of maps into a Kan complex is in the core. -/
theorem range_id_le_core (X Y : SSet.{u}) [KanComplex Y] :
    Subcomplex.range (𝟙 (sHom X Y)) ≤ core (sHom X Y) := by
  have : KanComplex (sHom X Y) := inferInstanceAs (KanComplex ((ihom X).obj Y))
  exact fun _ _ _ _ => isInvertibleEdge_of_kanComplex _

/-- Kan complexes as infinity-categories, as a simplicial functor. -/
noncomputable def asCat : EnrichedFunctor SSet.{u} KanObj.{u} CatObj.{u} where
  obj X := ⟨X.obj, have : KanComplex X.obj := X.property; inferInstance⟩
  map X Y := have : KanComplex Y.obj := Y.property
    Subcomplex.lift (𝟙 (sHom X.obj Y.obj)) (range_id_le_core X.obj Y.obj)
  map_id X := by
    apply (SSet.unitHomEquiv _).injective
    rfl
  map_comp X Y Z := rfl

section Spaces

variable {K : SSet.{u}} (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ infinityCategoryOfSpaces.{u})

/-- A diagram of spaces, read as one of infinity-categories. -/
noncomputable def toCat : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u} :=
  p ≫ CoherentNerve.mapOfEnriched asCat

/-- The elements of a diagram of spaces are those of the same diagram of infinity-categories. -/
noncomputable def toCatIso : spaceElements p ≅ catElements (toCat p) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {d d'} g => by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine elements.Simplex.ext CatObj.forget (toCat p) rfl ?_
    refine (eqRec_heq _ _).trans (HEq.symm ?_)
    unfold catElements elements
    exact eqRec_heq _ _

/-- That identification lies over the base. -/
theorem toCatIso_hom_proj : (toCatIso p).hom ≫ catElements.proj (toCat p) = spaceElements.proj p :=
  rfl

/-- That identification carries values to values. -/
theorem inclusion_toCatIso_hom (k : K _⦋0⦌) :
    spaceElements.inclusion p k ≫ (toCatIso p).hom = catElements.inclusion (toCat p) k := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine elements.Simplex.ext CatObj.forget (toCat p) rfl ?_
  refine (eqRec_heq _ _).trans (HEq.symm ?_)
  exact eqRec_heq _ _

/-- The elements of a diagram of spaces form a left fibration over the base: from every horn
`Λ[n + 1, i]`, `i < n + 1`, the lift exists, since transport lands in a Kan complex. -/
theorem leftFibrations_spaceElements_proj : SSet.leftFibrations (spaceElements.proj p) := by
  have hq := isCoCartesianFibration_catElementsProj (toCat p)
  have he : ∀ c, IsCoCartesianEdge (catElements.proj (toCat p)) c := fun c => by
    refine isCoCartesianEdge_of_isTransportEdge _ ?_
    let σ : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) KanObj.{u} :=
      p.app _ ⟨c.1⟩
    have : KanComplex ((simplexValue (toCat p) c.1).obj edgeEnd).carrier :=
      (σ.obj edgeEnd).property
    let a : ((simplexValue (toCat p) c.1).obj edgeEnd).carrier _⦋1⦌ :=
      catValue c edgeEnd.as transportStep
    exact (isInvertibleEdge_of_kanComplex (Edge.mk' a)).nonempty_invStruct
  rw [← toCatIso_hom_proj]
  intro A B i hi
  obtain ⟨j, hj⟩ := hi
  rename_i n
  refine ⟨fun {s₀ τ} sq => CommSq.HasLift.mk' (Classical.choice ?_)⟩
  let q := catElements.proj (toCat p)
  have w : (s₀ ≫ (toCatIso p).hom) ≫ q = _ := (Category.assoc _ _ _).trans sq.w
  suffices h : ∃ l : Δ[n + 1] ⟶ catElements (toCat p),
      Λ[n + 1, j].ι ≫ l = s₀ ≫ (toCatIso p).hom ∧ l ≫ q = τ by
    obtain ⟨l, h₁, h₂⟩ := h
    exact ⟨⟨l ≫ (toCatIso p).inv, by rw [← Category.assoc, h₁, Category.assoc,
      Iso.hom_inv_id, Category.comp_id], by rw [Category.assoc, Iso.inv_hom_id_assoc, h₂]⟩⟩
  generalize s₀ ≫ (toCatIso p).hom = t₀ at w ⊢
  by_cases h0 : j = 0
  · subst h0
    rcases n with _ | n
    · obtain ⟨e, he₁, hf, -⟩ := hq.2 (t₀.app _ (horn.face 0 1 (by decide)))
        (SSet.yonedaEquiv τ) (by
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (0 : Fin 2) 1 (by decide),
            Category.assoc, ← w, SSet.yonedaEquiv_comp, horn.yonedaEquiv_ι]
          rfl)
      refine ⟨SSet.yonedaEquiv.symm e, horn.hom_ext _ _ fun i hi => ?_, ?_⟩
      · obtain rfl : i = 1 := by fin_cases i <;> simp_all
        rw [← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, ← Category.assoc, horn.ι_ι,
          stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, he₁, horn.yonedaEquiv_ι]
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hf]
    · exact he _ n t₀ τ w rfl
  · have := hq.1
    rcases n with _ | n
    · exact absurd (show j = 0 by fin_cases j <;> simp_all) h0
    · have := mem_innerFibrations q _
        (innerHornInclusions.intro j (Fin.pos_of_ne_zero h0) hj)
      have sq' : CommSq t₀ Λ[n + 1 + 1, j].ι q τ := ⟨w⟩
      exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩

/-- Over any base the elements of a diagram of spaces are classified by it. -/
theorem isClassifyingEquivalenceOfSpaces_id :
    IsClassifyingEquivalenceOfSpaces p (spaceElements.proj p) (𝟙 (spaceElements p)) :=
  have h := leftFibrations_spaceElements_proj p
  have := SSet.leftFibrations.innerFibration h
  ⟨h, isEquivalenceOver_of_isIso _ _ _ (Category.id_comp _)⟩

/-- The space at a vertex is equivalent to the fibre of the elements over that vertex, by the
comparison map. -/
theorem exists_isEquivalence_spaceInclusion_fibre (k : K _⦋0⦌) :
    ∃ φ : Spaces.space (p.app _ ⟨k⟩) ⟶ (fibre (spaceElements.proj p) k : SSet.{u}),
      φ ≫ (fibre (spaceElements.proj p) k).ι = spaceElements.inclusion p k ∧ IsEquivalence φ := by
  obtain ⟨φ, hφ, heq⟩ := exists_isEquivalence_inclusion_fibre (toCat p) k
  have hle : Subcomplex.range ((fibre (catElements.proj (toCat p)) k).ι ≫ (toCatIso p).inv) ≤
      fibre (spaceElements.proj p) k := by
    refine range_le_fibre _ k _ ?_
    rw [Category.assoc, ← toCatIso_hom_proj, Iso.inv_hom_id_assoc, fibre_ι_comp]
  have hle' : Subcomplex.range ((fibre (spaceElements.proj p) k).ι ≫ (toCatIso p).hom) ≤
      fibre (catElements.proj (toCat p)) k := by
    refine range_le_fibre _ k _ ?_
    rw [Category.assoc, toCatIso_hom_proj, fibre_ι_comp]
  let f := Subcomplex.lift _ hle
  let g := Subcomplex.lift _ hle'
  have : IsIso f := ⟨g, by
      rw [← cancel_mono (fibre (catElements.proj (toCat p)) k).ι, Category.assoc,
        Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, Category.id_comp],
    by
      rw [← cancel_mono (fibre (spaceElements.proj p) k).ι, Category.assoc,
        Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Category.id_comp]⟩
  obtain ⟨_, _, -⟩ := id heq
  refine ⟨φ ≫ f, ?_, heq.comp (isEquivalence_of_isIso f)⟩
  refine (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (Subcomplex.lift_ι _ hle)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (toCatIso p).inv) hφ).trans ?_)))
  exact (congrArg (· ≫ (toCatIso p).inv) (inclusion_toCatIso_hom p k).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (toCatIso p).hom_inv_id).trans
      (Category.comp_id _)))

/-- The functor of an edge read in infinity-categories is its map of spaces. -/
theorem functor_asCat {x y : infinityCategoryOfSpaces.{u} _⦋0⦌} (e : Edge x y) :
    (CatInfty.functor (e.map (CoherentNerve.mapOfEnriched asCat.{u}))).hom = Spaces.map e := by
  obtain ⟨s, rfl, rfl⟩ := e
  refine Eq.trans
    (b := (CatInfty.mapOf ((CoherentNerve.mapOfEnriched asCat.{u}).app _ s)).hom) ?_
    (Eq.trans (b := Spaces.mapOf s) ?_ ?_)
  · exact congrArg InducedCategory.Hom.hom ((Category.id_comp _).trans (Category.comp_id _))
  · let σ : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) KanObj.{u} := s
    have hw : ∀ w : 𝟙_ SSet.{u} ⟶ sHom (σ.obj ⟨⟨0⟩⟩) (σ.obj ⟨⟨1⟩⟩),
        (eHomEquiv SSet.{u}).symm (w ≫ asCat.map _ _) = ((eHomEquiv SSet.{u}).symm w).hom := by
      intro w
      obtain ⟨f, rfl⟩ := (eHomEquiv SSet.{u}).surjective w
      rw [Equiv.symm_apply_apply]
      apply (eHomEquiv SSet.{u} (C := CatObj.{u}) (X := asCat.obj _) (Y := asCat.obj _)).injective
      refine (Equiv.apply_symm_apply _ _).trans ?_
      apply (SSet.unitHomEquiv _).injective
      exact Subtype.ext rfl
    exact hw (eHomEquiv SSet.{u} (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩
        (Fin.zero_le (1 : Fin 2))) ≫ σ.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩)
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Over an edge of the base the elements have an edge from each point to its image under the map
of spaces of that edge. -/
theorem exists_edge_spaceTransport (σ : K _⦋1⦌) (x : (Spaces.space (p.app _ ⟨K.δ 1 σ⟩)) _⦋0⦌) :
    ∃ z, (spaceElements.proj p).app _ z = σ ∧
      (spaceElements p).δ 1 z = (spaceElements.inclusion p (K.δ 1 σ)).app _ x ∧
      (spaceElements p).δ 0 z = (spaceElements.inclusion p (K.δ 0 σ)).app _
        ((Spaces.map ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj K)
          (x₀ := ULift.up (K.δ 1 σ)) (x₁ := ULift.up (K.δ 0 σ)) (ULift.up σ) rfl rfl).map p)).app
            _ x) := by
  obtain ⟨z, hz, -, h₁, h₀⟩ := exists_coCartesianEdge_transport (toCat p) σ x
  have hi : ∀ (k : K _⦋0⦌) (y : (Spaces.space (p.app _ ⟨k⟩)) _⦋0⦌),
      (toCatIso p).inv.app (op ⦋0⦌) ((catElements.inclusion (toCat p) k).app _ y) =
        (spaceElements.inclusion p k).app _ y := fun k y => by
    rw [← inclusion_toCatIso_hom]
    rfl
  refine ⟨(toCatIso p).inv.app _ z, ?_, ?_, ?_⟩
  · exact hz
  · exact ((δ_naturality_apply (toCatIso p).inv 1 z).symm.trans (congrArg _ h₁)).trans (hi _ _)
  · refine (δ_naturality_apply (toCatIso p).inv 0 z).symm.trans ((congrArg _ h₀).trans ?_)
    refine Eq.trans (hi _ _) (congrArg _ ?_)
    let e := (Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj K)
      (x₀ := ULift.up (K.δ 1 σ)) (x₁ := ULift.up (K.δ 0 σ)) (ULift.up σ) rfl rfl).map p
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (functor_asCat e) (op ⦋0⦌)) x

end Spaces

/-! ### Edges of the infinity-category of spaces -/

/-- The map of an edge agrees with the map of Kan complexes used for discrete objects. -/
theorem map_eq_edgeMap (s : infinityCategoryOfSpaces.{u} _⦋1⦌) :
    Spaces.map (Edge.mk' s) = infinityCategoryOfSpaces.edgeMap s := by
  refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
  have h : CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)) =
      SSet.edgePath.{u} := by
    ext ⟨t⟩
    fin_cases t <;> simp [CoherentNerve.edgePath, SSet.edgePath]
  let σ : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) KanObj.{u} := s
  exact congrArg InducedCategory.Hom.hom ((CoherentNerve.underlying_map σ _).trans
    (congrArg (fun p => (homEquiv' _ _).symm ((σ.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
      (nerveEquiv.symm p))) h))

/-- Every vertex of the infinity-category of spaces is that of a Kan complex. -/
theorem exists_spaceVertex_eq (x : infinityCategoryOfSpaces.{u} _⦋0⦌) :
    ∃ X : KanObj.{u}, spaceVertex X = x := by
  let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) KanObj.{u} := x
  refine ⟨S.obj ⟨⟨0⟩⟩, (EnrichedFunctor.ext _ (fun i => ?_) fun i j => ?_ :
    S = CoherentNerve.ofOrderFunctor _).symm⟩
  · obtain ⟨⟨i⟩⟩ := i
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  · obtain ⟨⟨i⟩⟩ := i
    obtain ⟨⟨j⟩⟩ := j
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine (Category.comp_id _).trans ?_
    ext d σ
    refine (CoherentNerve.map_app_eq_constSimplex S
      (𝟙 (SimplicialThickening.mk (⟨0⟩ : ULift.{u} (Fin 1)))) (fun p => ?_) d σ).trans
      (congrArg (fun f => CoherentNerve.constSimplex f d)
        ((CoherentNerve.underlying S).map_id _))
    ext t
    obtain rfl : t = ⟨0⟩ := Subsingleton.elim _ _
    exact iff_of_true (SimplicialThickening.Path.left p) (by simp [SimplicialThickening.id_I])

/-- Every edge between two spaces is the edge of its map. -/
theorem spaceEdge_map {X Y : KanObj.{u}} (e : Edge (spaceVertex X) (spaceVertex Y)) :
    spaceEdge (ObjectProperty.homMk (Spaces.map e)) = e := by
  obtain ⟨X', Y', f, hf⟩ : ∃ (X' Y' : KanObj.{u}) (f : X' ⟶ Y'),
      e.edge = (CoherentNerve.ofNerve KanObj.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ e.edge⟩
  let value (x : infinityCategoryOfSpaces.{u} _⦋0⦌) : KanObj.{u} :=
    (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) KanObj.{u}
      from x).obj ⟨⟨0⟩⟩
  obtain rfl : X' = X := (congrArg (fun s => value (infinityCategoryOfSpaces.{u}.δ 1 s))
    hf).symm.trans (congrArg value e.src_eq)
  obtain rfl : Y' = Y := (congrArg (fun s => value (infinityCategoryOfSpaces.{u}.δ 0 s))
    hf).symm.trans (congrArg value e.tgt_eq)
  obtain rfl : e = spaceEdge f := Edge.ext hf
  exact congrArg spaceEdge (ObjectProperty.hom_ext _ (map_spaceEdge f))

/-- The edges from one space to another are exactly the maps, each once: an edge is a map and not
a homotopy class of maps. -/
theorem map_bijective (x y : infinityCategoryOfSpaces.{u} _⦋0⦌) :
    Function.Bijective (Spaces.map : Edge x y → (Spaces.space x ⟶ Spaces.space y)) := by
  obtain ⟨X, rfl⟩ := exists_spaceVertex_eq x
  obtain ⟨Y, rfl⟩ := exists_spaceVertex_eq y
  exact ⟨Function.LeftInverse.injective
      (g := fun f : X.obj ⟶ Y.obj => spaceEdge (ObjectProperty.homMk f)) spaceEdge_map,
    fun f => ⟨_, map_spaceEdge (ObjectProperty.homMk f)⟩⟩

/-- The map of a degenerate edge is the identity. -/
theorem map_edgeId (x : infinityCategoryOfSpaces.{u} _⦋0⦌) :
    Spaces.map (Edge.id x) = 𝟙 (Spaces.space x) := by
  rw [← functor_asCat, Edge.map_id]
  exact CatTransfer.functor_edgeId _

/-- Two maps of Kan complexes are the ends of an edge of the simplicial set of maps exactly when
they are homotopic. -/
theorem exists_edge_iff {X Y : KanObj.{u}} (f g : X ⟶ Y) :
    (∃ e : (sHom X Y) _⦋1⦌, (sHom X Y).δ 1 e = homEquiv' X Y f ∧
      (sHom X Y).δ 0 e = homEquiv' X Y g) ↔ AreNaturallyEquivalent f.hom g.hom := by
  have : KanComplex Y.obj := Y.property
  have : KanComplex (sHom X.obj Y.obj) := inferInstanceAs (KanComplex ((ihom X.obj).obj Y.obj))
  have hv : ∀ k : X ⟶ Y, homEquiv' X Y k = MapEdge.mapVertex k.hom := fun k => by
    apply Functor.functorHom_ext
    intro d p
    rfl
  refine ⟨fun ⟨e, h₁, h₀⟩ => ?_, fun ⟨h, h₀, h₁, _⟩ => ?_⟩
  · let ε : Edge (X := sHom X.obj Y.obj) (MapEdge.mapVertex f.hom) (MapEdge.mapVertex g.hom) :=
      Edge.mk e (h₁.trans (hv f)) (h₀.trans (hv g))
    have := (SSet.isInvertibleEdge_iff_isIso_homMk ε).1
      ((isInvertibleEdge_iff_edge ε).1 (isInvertibleEdge_of_kanComplex ε))
    exact areNaturallyEquivalent_of_iso (asIso (Truncated.HomotopyCategory.homMk ε.toTruncated))
  · let ε := MapEdge.mapEdge h h₀ h₁
    exact ⟨ε.edge, ε.src_eq.trans (hv f).symm, ε.tgt_eq.trans (hv g).symm⟩

/-- The edges of two maps and of their composite bound a triangle. -/
theorem nonempty_compStruct_spaceEdge {X Y Z : KanObj.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty (Edge.CompStruct (spaceEdge f) (spaceEdge g) (spaceEdge (f ≫ g))) := by
  have h := fun i => SSet.δ_naturality_apply (CoherentNerve.ofNerve KanObj.{u}) (n := 1) i
    (ComposableArrows.mk₂ f g)
  exact ⟨Edge.CompStruct.mk ((CoherentNerve.ofNerve KanObj.{u}).app _ (ComposableArrows.mk₂ f g))
    ((h 2).symm.trans (congrArg _ (nerve.δ₂_mk₂_eq f g)))
    ((h 0).symm.trans (congrArg _ (nerve.δ₀_mk₂_eq f g)))
    ((h 1).symm.trans (congrArg _ (nerve.δ₁_mk₂_eq f g)))⟩

/-- Three edges bound a triangle exactly when the map of the long one is homotopic to the composite
of the maps of the two others. -/
theorem nonempty_compStruct_iff {x y z : infinityCategoryOfSpaces.{u} _⦋0⦌} (a : Edge x y)
    (b : Edge y z) (c : Edge x z) : Nonempty (Edge.CompStruct a b c) ↔
      AreNaturallyEquivalent (Spaces.map c) (Spaces.map a ≫ Spaces.map b) := by
  constructor
  · rintro ⟨s⟩
    have h := CatTransfer.areNaturallyEquivalent_functor_compStruct
      (s.map (CoherentNerve.mapOfEnriched asCat.{u}))
    rwa [functor_asCat, functor_asCat, functor_asCat] at h
  · obtain ⟨X, rfl⟩ := exists_spaceVertex_eq x
    obtain ⟨Y, rfl⟩ := exists_spaceVertex_eq y
    obtain ⟨Z, rfl⟩ := exists_spaceVertex_eq z
    obtain ⟨f, rfl⟩ : ∃ f : X ⟶ Y, spaceEdge f = a := ⟨_, spaceEdge_map a⟩
    obtain ⟨g, rfl⟩ : ∃ g : Y ⟶ Z, spaceEdge g = b := ⟨_, spaceEdge_map b⟩
    obtain ⟨h, rfl⟩ : ∃ h : X ⟶ Z, spaceEdge h = c := ⟨_, spaceEdge_map c⟩
    rw [map_spaceEdge, map_spaceEdge, map_spaceEdge]
    intro k
    have := quasicategory_infinityCategoryOfSpaces.{u}
    obtain ⟨S, h₀, h₁, h₂⟩ := (CoherentNerve.exists_two_simplex_iff h (f ≫ g)).2
      ((exists_edge_iff h (f ≫ g)).2 k)
    have s : Edge.CompStruct (spaceEdge (f ≫ g)) (spaceEdge (𝟙 Z)) (spaceEdge h) :=
      Edge.CompStruct.mk S h₂ h₀ h₁
    have hid : spaceEdge (𝟙 Z) = Edge.id _ :=
      (map_bijective _ _).1 ((map_spaceEdge (𝟙 Z)).trans (map_edgeId (spaceVertex Z)).symm)
    rw [hid] at s
    obtain ⟨t⟩ := nonempty_compStruct_spaceEdge f g
    refine (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_
    refine (Truncated.HomotopyCategory.homMk_comp_homMk t.toTruncated).trans ?_
    refine Eq.trans ?_ (Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated)
    exact ((congrArg _ (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).symm

/-- An edge of the infinity-category of spaces is invertible exactly when its map is a homotopy
equivalence. -/
theorem isInvertibleEdge_iff {x y : infinityCategoryOfSpaces.{u} _⦋0⦌} (e : Edge x y) :
    IsInvertibleEdge e ↔ IsEquivalence (Spaces.map e) := by
  refine ⟨fun h => ?_, fun ⟨_, _, G, h, h'⟩ => ?_⟩
  · have := CatTransfer.isEquivalence_functor (h.map (CoherentNerve.mapOfEnriched asCat.{u}))
    rwa [functor_asCat] at this
  · obtain ⟨g, rfl⟩ := (map_bijective y x).2 G
    exact ⟨g, g, (nonempty_compStruct_iff _ _ _).2 ((map_edgeId x).symm ▸ h),
      (nonempty_compStruct_iff _ _ _).2 ((map_edgeId y).symm ▸ h'.symm)⟩

/-- The exchange of two separate points. -/
noncomputable def exchange : separatePoints ⟶ separatePoints :=
  ObjectProperty.homMk (nerveMap (Discrete.functor fun b => Discrete.mk !b))

/-- The edge of the exchange of two separate points is a loop that does not bound with the
degenerate edge: its map moves the points. -/
theorem isEmpty_compStruct_exchange : IsEmpty (Edge.CompStruct (spaceEdge exchange)
    (Edge.id (spaceVertex separatePoints)) (Edge.id (spaceVertex separatePoints))) := by
  refine ⟨fun s => ?_⟩
  obtain ⟨h, h₀, h₁, -⟩ := (nonempty_compStruct_iff _ _ _).1 ⟨s⟩
  rw [map_edgeId] at h₀ h₁
  rw [map_spaceEdge] at h₁
  let x : (Spaces.space (spaceVertex separatePoints)) _⦋0⦌ :=
    ComposableArrows.mk₀ (Discrete.mk true)
  obtain ⟨a, b, φ, hφ⟩ := ComposableArrows.mk₁_surjective (C := Discrete Bool)
    (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h))
  have ha := (δ_one_component h x).trans (congrArg (fun m => m.app _ x) h₀)
  have hb := (δ_zero_component h x).trans (congrArg (fun m => m.app _ x) h₁)
  rw [hφ] at ha hb
  have ha' : a.as = true :=
    congrArg (fun w : ComposableArrows (Discrete Bool) 0 => (w.obj 0).as) ha
  have hb' : b.as = false :=
    congrArg (fun w : ComposableArrows (Discrete Bool) 0 => (w.obj 0).as) hb
  exact Bool.false_ne_true (hb'.symm.trans ((Discrete.eq_of_hom φ).symm.trans ha'))

/-! ### Left fibrations and diagrams of spaces -/

/-- A simplicial functor to infinity-categories with Kan complexes for values, as one to Kan
complexes. -/
noncomputable def ofCat {J : Type u} [LinearOrder J]
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening J) CatObj.{u})
    (h : ∀ j, KanComplex (S.obj j).carrier) :
    EnrichedFunctor SSet.{u} (SimplicialThickening J) KanObj.{u} where
  obj j := ⟨(S.obj j).carrier, h j⟩
  map i j := S.map i j ≫ (CatObj.mappingSpace (S.obj i) (S.obj j)).ι
  map_id j := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (S.map_id j)).trans
    ((SSet.unitHomEquiv _).injective rfl))
  map_comp i j k :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (S.map_comp i j k)).trans rfl)

/-- Simplices of the infinity-category of spaces are determined by the infinity-categories that
they are. -/
theorem asCat_injective (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((CoherentNerve.mapOfEnriched asCat.{u}).app m) := by
  have key (S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (m.unop.len + 1))))
      KanObj.{u}) : ∀ T hT, (CoherentNerve.mapOfEnriched asCat).app m S = T → S = ofCat T hT := by
    rintro _ _ rfl
    rfl
  exact fun S S' h => (key S _ (fun j => (EnrichedFunctor.obj S j).property) rfl).trans
    (key S' _ _ h.symm).symm

/-- The infinity-category of spaces is a full part of that of infinity-categories: a map whose
values at the vertices are Kan complexes comes from exactly one map to it. -/
theorem existsUnique_comp_asCat {T : SSet.{u + 1}} (f : T ⟶ CatInfty.{u})
    (h : ∀ t : T _⦋0⦌, KanComplex (CatInfty.obj (f.app _ t)).obj) :
    ∃! g : T ⟶ infinityCategoryOfSpaces.{u}, g ≫ CoherentNerve.mapOfEnriched asCat = f := by
  have hv (m) (t : T.obj m) (j) : KanComplex (EnrichedFunctor.obj (show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin (m.unop.len + 1)))) CatObj.{u} from f.app m t)
        j).carrier := by
    have := h (T.map (SimplexCategory.const ⦋0⦌ m.unop j.as.down).op t)
    rwa [NatTrans.naturality_apply] at this
  refine ⟨{ app m := ↾fun t => ofCat _ (hv m t), naturality m m' θ := ?_ }, rfl, fun g hg => ?_⟩
  · ext t
    exact asCat_injective m' ((NatTrans.naturality_apply f θ t).trans (NatTrans.naturality_apply
      (CoherentNerve.mapOfEnriched asCat) θ (ofCat _ (hv m t))).symm)
  · ext m t
    exact asCat_injective m (congrArg (fun k => k.app m t) hg)

/-- An equivalence over the base stays one after an isomorphism over it. -/
theorem isEquivalenceOver_iso_comp {X Y Z S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S}
    [InnerFibration p] (i : X ≅ Y) (hi : i.hom ≫ q = p) {e : Y ⟶ Z}
    (h : IsEquivalenceOver q r e) : IsEquivalenceOver p r (i.hom ≫ e) := by
  obtain ⟨he, g, hg, h₁, h₂⟩ := h
  have hi' : i.inv ≫ p = q := by rw [← hi, Iso.inv_hom_id_assoc]
  refine ⟨by rw [Category.assoc, he, hi], g ≫ i.inv, by rw [Category.assoc, hi', hg], ?_,
    by simpa using h₂⟩
  simpa using CatTransfer.areNaturallyEquivalentOver_comp_left i.hom
    (CatTransfer.areNaturallyEquivalentOver_comp_right (r := p) i.inv hi' h₁)

section Straightening

variable {X : SSet.{u}} {q : X ⟶ K}

/-- A left fibration is classified by a diagram of spaces exactly when it is classified by the same
diagram of infinity-categories. -/
theorem isClassifyingEquivalenceOfSpaces_iff
    {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ infinityCategoryOfSpaces.{u}}
    (hq : SSet.leftFibrations q) (e : catElements (toCat p) ⟶ X) :
    IsClassifyingEquivalenceOfSpaces p q ((toCatIso p).hom ≫ e) ↔
      IsClassifyingEquivalence (toCat p) q e := by
  have := (leftFibrations_spaceElements_proj p).innerFibration
  have := (isCoCartesianFibration_proj (toCat p)).1
  refine ⟨fun h => ⟨hq.isCoCartesianFibration, ?_⟩,
    fun h => ⟨hq, isEquivalenceOver_iso_comp (toCatIso p) (toCatIso_hom_proj p) h.2⟩⟩
  have h' := isEquivalenceOver_iso_comp (p := catElements.proj (toCat p)) (toCatIso p).symm
    (by rw [← toCatIso_hom_proj]; exact Iso.inv_hom_id_assoc _ _) h.2
  rwa [Iso.symm_hom, Iso.inv_hom_id_assoc] at h'

/-- Every left fibration over an infinity-category is classified by a diagram of spaces. -/
theorem exists_diagram_isClassifyingEquivalenceOfSpaces [Quasicategory K]
    (hq : SSet.leftFibrations q) :
    ∃ (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ infinityCategoryOfSpaces.{u})
      (e : spaceElements p ⟶ X), IsClassifyingEquivalenceOfSpaces p q e := by
  obtain ⟨P, e, h⟩ := exists_diagram_isClassifyingEquivalence hq.isCoCartesianFibration
  obtain ⟨-, he, g, hg, h₁, -⟩ := id h
  have hP := isCoCartesianFibration_proj P
  have hl := FurtherTheory.InfinityCat.leftFibrations_of_isCoCartesianEdge hP fun c =>
    CatTransfer.isCoCartesianEdge_of_app hP hg he
      (CatTransfer.areNaturallyEquivalentOver_symm hP h₁) (hq.isCoCartesianEdge _)
  obtain ⟨p, rfl, -⟩ := existsUnique_comp_asCat P fun ⟨k⟩ =>
    FurtherTheory.InfinityCat.kanComplex_value P hl k
  exact ⟨p, _, (isClassifyingEquivalenceOfSpaces_iff hq e).2 h⟩

/-- Two diagrams of spaces that classify the same left fibration are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isClassifyingEquivalenceOfSpaces [Quasicategory K]
    {p p' : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ infinityCategoryOfSpaces.{u}}
    {e : spaceElements p ⟶ X} {e' : spaceElements p' ⟶ X}
    (h : IsClassifyingEquivalenceOfSpaces p q e) (h' : IsClassifyingEquivalenceOfSpaces p' q e') :
    AreNaturallyEquivalent p p' := by
  have hk (r : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ infinityCategoryOfSpaces.{u}) (k) :
      KanComplex (CatInfty.obj ((toCat r).app (op ⦋0⦌) k)).obj := by
    obtain ⟨Y, hY⟩ := exists_spaceVertex_eq (r.app _ k)
    change KanComplex (Spaces.space (r.app _ k))
    exact hY ▸ Y.property
  obtain ⟨H, h₀, h₁, hH⟩ := areNaturallyEquivalent_of_isClassifyingEquivalence
    ((isClassifyingEquivalenceOfSpaces_iff h.1 ((toCatIso p).inv ≫ e)).1
      (by rwa [Iso.hom_inv_id_assoc]))
    ((isClassifyingEquivalenceOfSpaces_iff h.1 ((toCatIso p').inv ≫ e')).1
      (by rwa [Iso.hom_inv_id_assoc]))
  obtain ⟨G, rfl, -⟩ := existsUnique_comp_asCat H fun w => by
    rcases cylinder_vertex_cases w with hw | hw <;> rw [hw, ← NatTrans.comp_app_apply]
    · exact h₀ ▸ hk p _
    · exact h₁ ▸ hk p' _
  refine ⟨G, (existsUnique_comp_asCat _ (hk p)).unique h₀ rfl,
    (existsUnique_comp_asCat _ (hk p')).unique h₁ rfl, fun k => (isInvertibleEdge_iff _).2 ?_⟩
  rw [← functor_asCat]
  exact CatTransfer.isEquivalence_functor (isInvertibleEdge_of_edge_eq
    (SSet.yonedaEquiv_comp (_ ≫ G) (CoherentNerve.mapOfEnriched asCat)) (hH k))

end Straightening

/-- The constant diagram at two isomorphic points also classifies the point over itself, by a map
that is no isomorphism. -/
theorem isClassifyingEquivalenceOfSpaces_point :
    IsClassifyingEquivalenceOfSpaces atTwoPoints (𝟙 (Δ[0] : SSet.{0}))
      (spaceElements.proj atTwoPoints) ∧ ¬ IsIso (spaceElements.proj atTwoPoints) := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{0} 0
  have := (leftFibrations_spaceElements_proj atTwoPoints).innerFibration
  let i : nerve (Codiscrete Bool) ⟶ spaceElements atTwoPoints :=
    spaceElements.inclusion atTwoPoints pt
  have : IsIso i := isIso_inclusion kanForget _ (isVertexDetermined_nerve (Codiscrete Bool))
  let x (b : Bool) : (nerve (Codiscrete Bool)) _⦋0⦌ := ComposableArrows.mk₀ ⟨b⟩
  have hx : AreNaturallyEquivalent (𝟙 (nerve (Codiscrete Bool))) (SSet.const (x true)) :=
    EquivalenceSanity.areNaturallyEquivalent_nerveMap (F := 𝟭 (Codiscrete Bool))
      (G := (Functor.const _).obj ⟨true⟩) Codiscrete.natIso
  replace hx := (hx.comp_left (inv i)).comp_right i
  rw [Category.comp_id, IsIso.inv_hom_id, comp_const, const_comp] at hx
  refine ⟨⟨fun _ _ _ _ => inferInstance, IsEquivalence.isEquivalenceOver
    ⟨quasicategory_of_innerFibration (spaceElements.proj atTwoPoints), inferInstance,
      SSet.const (i.app _ (x true)), by rwa [comp_const], ?_⟩ (isCoCartesianFibration_point _)
    (isCoCartesianFibration_point _) (Category.comp_id _)⟩, fun h => ?_⟩
  · rw [const_comp, stdSimplex.isTerminalObj₀.hom_ext (SSet.const _) (𝟙 _)]
    exact EquivalenceSanity.areNaturallyEquivalent_refl _
  · have hb : x false = x true := ((isIso_iff_bijective ((i ≫ spaceElements.proj atTwoPoints).app
      (op ⦋0⦌))).1 inferInstance).1 ((point_subsingleton _).elim _ _)
    exact Bool.false_ne_true
      (congrArg (fun w : ComposableArrows (Codiscrete Bool) 0 => (w.obj 0).as) hb)

/-! ### Transport of points runs forwards -/

/-- The empty space. -/
noncomputable def emptySpace : KanObj.{0} :=
  ⟨nerve (Discrete PEmpty.{1}), HigherCat.kanComplex_nerve_of_groupoid (Discrete PEmpty.{1})⟩

/-- One point as a space. -/
noncomputable def onePoint : KanObj.{0} :=
  ⟨nerve (Discrete PUnit.{1}), HigherCat.kanComplex_nerve_of_groupoid (Discrete PUnit.{1})⟩

/-- The map from the empty space to the point. -/
noncomputable def fromEmptyMap : emptySpace ⟶ onePoint :=
  ObjectProperty.homMk (nerveMap (Discrete.functor (fun x : PEmpty.{1} => x.elim)))

/-- The diagram on `0 → 1` at that map. -/
noncomputable def fromEmpty :
    SSet.uliftFunctor.{1, 0}.obj (nerve (Fin 2) : SSet.{0}) ⟶ infinityCategoryOfSpaces.{0} :=
  ({ app := fun _ => ↾fun x => x.down ⋙ ComposableArrows.mk₁ fromEmptyMap
     naturality := fun _ _ g => by ext x; rfl } :
    SSet.uliftFunctor.{1, 0}.obj (nerve (Fin 2) : SSet.{0}) ⟶ nerve KanObj.{0}) ≫
      CoherentNerve.ofNerve KanObj.{0}

/-- The element at the end. -/
noncomputable def fullElement : (spaceElements fromEmpty) _⦋0⦌ :=
  (spaceElements.inclusion fromEmpty ((nerve (Fin 2)).δ 0 baseEdge)).app _
    (ComposableArrows.mk₀ (C := Discrete PUnit.{1}) ⟨⟨⟩⟩)

/-- No element lies over the start, where the space is empty. -/
theorem not_exists_vertex_over_start (z : (spaceElements fromEmpty) _⦋0⦌) :
    (spaceElements.proj fromEmpty).app _ z ≠ (nerve (Fin 2)).δ 1 baseEdge := by
  obtain ⟨b, c⟩ := z
  rintro (rfl : b = _)
  exact ((show ComposableArrows (Discrete PEmpty.{1}) 0 from
    (c.diagram ⟨⟨0⟩⟩).app (op ⦋0⦌) (ComposableArrows.mk₀ (trivialStage _))).obj 0).as.elim

/-- Over the arrow nothing ends at the point: transport of points runs forwards only. -/
theorem not_exists_edge_fromEmpty :
    ¬ ∃ z, (spaceElements.proj fromEmpty).app _ z = baseEdge ∧
      (spaceElements fromEmpty).δ 0 z = fullElement := by
  rintro ⟨z, hz, -⟩
  exact not_exists_vertex_over_start ((spaceElements fromEmpty).δ 1 z)
    ((δ_naturality_apply (spaceElements.proj fromEmpty) 1 z).trans (congrArg _ hz))

/-- A map to the base with the lifts of a right fibration has an edge into every point over the
end of an edge. -/
theorem exists_edge_into {X S : SSet.{u}} (q : X ⟶ S)
    (h : HasLiftingProperty (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).ι q) (x : X _⦋0⦌)
    (a : S _⦋1⦌) (hx : q.app _ x = S.δ 0 a) :
    ∃ z, q.app _ z = a ∧ X.δ 0 z = x := by
  have sq : CommSq (SSet.const x : (Λ[1, 1] : SSet.{u}) ⟶ X) (Λ[1, 1]).ι q
      (yonedaEquiv.symm a) := by
    refine ⟨horn.hom_ext _ _ fun j hj => ?_⟩
    obtain rfl : j = 0 := by fin_cases j <;> simp_all
    rw [← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
    refine Eq.trans ?_ ((congrArg yonedaEquiv ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ yonedaEquiv.symm a) (horn.ι_ι (1 : Fin 2) 0 (by decide))))).trans
        ((stdSimplex.yonedaEquiv_δ_comp _ _).trans
          (congrArg _ (Equiv.apply_symm_apply _ a)))).symm
    exact (congrArg (q.app (op ⦋0⦌)) (const_app_vertex x _)).trans hx
  refine ⟨yonedaEquiv sq.lift, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (1 : Fin 2) 0 (by decide), Category.assoc,
      sq.fac_left, SSet.yonedaEquiv_comp, horn.yonedaEquiv_ι]
    exact const_app_vertex _ _

/-- The projection from the elements of this diagram is no right fibration. -/
theorem not_hasLiftingProperty_fromEmpty :
    ¬ HasLiftingProperty (Λ[1, 1] : (Δ[1] : SSet.{0}).Subcomplex).ι
      (spaceElements.proj fromEmpty) := fun h =>
  not_exists_edge_fromEmpty (exists_edge_into _ h fullElement baseEdge
    ((ConcreteCategory.congr_hom (congr_app (spaceElements_inclusion_proj fromEmpty _) (op ⦋0⦌))
      (ComposableArrows.mk₀ (C := Discrete PUnit.{1}) ⟨⟨⟩⟩)).trans
        ((congrArg (fun φ => (nerve (Fin 2)).map (Quiver.Hom.op φ) _)
          (Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _))).trans
            (Functor.map_id_apply _ _ _))))

/-- This diagram classifies the projection of its elements, a left fibration over `0 → 1` into
which no edge over the arrow can be lifted from its end. -/
theorem isClassifyingEquivalenceOfSpaces_fromEmpty :
    IsClassifyingEquivalenceOfSpaces fromEmpty (spaceElements.proj fromEmpty)
      (𝟙 (spaceElements fromEmpty)) :=
  isClassifyingEquivalenceOfSpaces_id fromEmpty

/-! ### Higher homotopy of a space -/

/-- The space `K(ℤ/2, 2)`. -/
noncomputable def cocycleSpace : KanObj.{0} :=
  ⟨FoundationalLemmas.TwoCocycles.space 1, DerivedGeometry.kanComplex_simplicialAddCommGrp _⟩

/-- A map out of this space with an inverse up to homotopy is not constant up to homotopy. -/
theorem not_areNaturallyEquivalent_const_of_isEquivalence {Y : SSet.{0}}
    {e : cocycleSpace.obj ⟶ Y} (he : IsEquivalence e) (y : Y _⦋0⦌) :
    ¬ AreNaturallyEquivalent (SSet.const y) e := fun h => by
  obtain ⟨h₁, _, g, hg, -⟩ := he
  let i : cocycleSpace.obj ≅ FoundationalLemmas.TwoCocycles.Underlying :=
    FoundationalLemmas.TwoCocycles.fibreIso 1
  have h' := ((h.comp_right g).trans hg.symm).comp_left i.inv |>.comp_right i.hom
  rw [const_comp, comp_const, const_comp, Category.comp_id, i.inv_hom_id] at h'
  exact FoundationalLemmas.TwoCocycles.not_areNaturallyEquivalent_const_id _ h'

/-- The constant diagram of spaces at `K(ℤ/2, 2)`. -/
noncomputable def atCocycleSpace :
    SSet.uliftFunctor.{1, 0}.obj (Δ[0] : SSet.{0}) ⟶ infinityCategoryOfSpaces.{0} :=
  SSet.const (spaceVertex cocycleSpace)

/-- The fibre over the point of its elements is not contractible: the whole value is kept, and not
only its set of components. -/
theorem not_areNaturallyEquivalent_const_id_fibre
    (z : (fibre (spaceElements.proj atCocycleSpace) pt : SSet.{0}) _⦋0⦌) :
    ¬ AreNaturallyEquivalent (SSet.const z)
      (𝟙 (fibre (spaceElements.proj atCocycleSpace) pt : SSet.{0})) := fun h => by
  obtain ⟨φ, -, hφ⟩ := exists_isEquivalence_spaceInclusion_fibre atCocycleSpace pt
  have h' := h.comp_left φ
  rw [comp_const, Category.comp_id] at h'
  exact not_areNaturallyEquivalent_const_of_isEquivalence hφ z h'

/-- Over a point the comparison map from the value is an equivalence with all elements. -/
theorem isEquivalence_spaceInclusion_pt
    (p : SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u}) ⟶ infinityCategoryOfSpaces.{u}) :
    IsEquivalence (spaceElements.inclusion p pt) := by
  obtain ⟨φ, hφ, he⟩ := exists_isEquivalence_spaceInclusion_fibre p pt
  have := isIso_fibre_pt_ι (spaceElements.proj p)
  obtain ⟨_, h₂, -⟩ := id he
  rw [← hφ]
  exact he.comp (isEquivalence_of_isIso _)

/-- The comparison map from `K(ℤ/2, 2)` is not constant up to homotopy. -/
theorem not_areNaturallyEquivalent_const_inclusion (z : (spaceElements atCocycleSpace) _⦋0⦌) :
    ¬ AreNaturallyEquivalent (SSet.const z) (spaceElements.inclusion atCocycleSpace pt) :=
  not_areNaturallyEquivalent_const_of_isEquivalence (isEquivalence_spaceInclusion_pt _) z

/-- The elements of the constant diagram at `K(ℤ/2, 2)` are not contractible. -/
theorem not_areNaturallyEquivalent_const_id_spaceElements
    (z : (spaceElements atCocycleSpace) _⦋0⦌) :
    ¬ AreNaturallyEquivalent (SSet.const z) (𝟙 (spaceElements atCocycleSpace)) := fun h => by
  have h' := h.comp_left (spaceElements.inclusion atCocycleSpace pt)
  rw [comp_const, Category.comp_id] at h'
  exact not_areNaturallyEquivalent_const_inclusion z h'

/-! ### Sections -/

variable {X : SSet.{u}} (q : X ⟶ K)

/-- A map from `K` is a vertex of the section space exactly when it is a section. -/
theorem mapVertex_mem_sectionSpace_iff (s : K ⟶ X) :
    homVertexEquiv K X s ∈ (sectionSpace q).obj (op ⦋0⦌) ↔ s ≫ q = 𝟙 K := by
  change homVertexEquiv K K (s ≫ q) ∈ (Subcomplex.ofSimplex _).obj _ ↔ _
  rw [Subcomplex.mem_ofSimplex_obj_iff]
  refine ⟨fun ⟨f, hf⟩ => ?_, fun h => ⟨𝟙 _, by rw [h]; exact Functor.map_id_apply _ _ _⟩⟩
  rw [Subsingleton.elim f (𝟙 _), op_id, Functor.map_id_apply] at hf
  exact (homVertexEquiv K K).injective hf.symm

/-- Evaluation at a vertex takes the value of a section. -/
theorem eval_section (s : K ⟶ X) (h : homVertexEquiv K X s ∈ (sectionSpace q).obj (op ⦋0⦌))
    (k : K _⦋0⦌) : (sectionSpace.eval q k).app (op ⦋0⦌) ⟨homVertexEquiv K X s, h⟩ = s.app _ k := by
  have e := homVertexEquiv_symm_app_eq_lift_comp_uncurry (𝟙 ((ihom K).obj X))
    (homVertexEquiv K X s)
  replace e : s = lift (𝟙 K) (SSet.const (homVertexEquiv K X s)) ≫ MonoidalClosed.uncurry (𝟙 _) :=
    ((homVertexEquiv K X).symm_apply_apply s).symm.trans e
  refine Eq.trans ?_ (congrArg (fun m : K ⟶ X => m.app (op ⦋0⦌) k) e).symm
  change (MonoidalClosed.uncurry (sectionSpace q).ι).app (op ⦋0⦌) _ = _
  rw [show MonoidalClosed.uncurry (sectionSpace q).ι =
    K ◁ (sectionSpace q).ι ≫ MonoidalClosed.uncurry (𝟙 _) from by
      rw [← MonoidalClosed.uncurry_natural_left, Category.comp_id]]
  refine congrArg ((MonoidalClosed.uncurry (𝟙 ((ihom K).obj X)) :
    K ⊗ (ihom K).obj X ⟶ X).app (op ⦋0⦌)) (Prod.ext ?_ ?_)
  · exact const_app_vertex (X := (sectionSpace q : SSet.{u})) k ⟨homVertexEquiv K X s, h⟩
  · exact (const_app_vertex (X := K) (homVertexEquiv K X s) k).symm

/-- The values at a vertex `k` lie over `k`. -/
theorem eval_comp (k : K _⦋0⦌) : sectionSpace.eval q k ≫ q = SSet.const k := by
  rw [sectionSpace.eval, Category.assoc, ← MonoidalClosed.uncurry_natural_right,
    CatTransfer.sectionSpace_ι_comp, MonoidalClosed.uncurry_curry, lift_fst]

/-- Evaluation at a vertex `k` takes its values in the fibre over `k`. -/
theorem range_eval_le_fibre (k : K _⦋0⦌) :
    Subcomplex.range (sectionSpace.eval q k) ≤ fibre q k :=
  range_le_fibre q k _ (eval_comp q k)

/-- The one section of an automorphism of `K` is its inverse: its value at `k` is the vertex that is
sent to `k`. -/
theorem eval_automorphism (a : K ≅ K) (k : K _⦋0⦌) :
    sectionSpace.eval a.hom k = SSet.const (a.inv.app _ k) := by
  rw [← const_comp, ← eval_comp a.hom k, Category.assoc, a.hom_inv_id, Category.comp_id]

variable {T : SSet.{u}}

/-- A family of maps from `K` lies in the section space exactly when it lies over the projection to
`K`, in every degree and for every parameter. -/
theorem family_factors_sectionSpace_iff (H : K ⊗ T ⟶ X) :
    Subcomplex.range (MonoidalClosed.curry H) ≤ sectionSpace q ↔ H ≫ q = fst K T := by
  have hnat : MonoidalClosed.curry (H ≫ q) = MonoidalClosed.curry H ≫ (ihom K).map q :=
    MonoidalClosed.curry_natural_right _ _
  refine ⟨fun h => ?_, ?_⟩
  · refine MonoidalClosed.curry_injective ?_
    rw [hnat, ← Subcomplex.lift_ι (MonoidalClosed.curry H) h, Category.assoc,
      CatTransfer.sectionSpace_ι_comp, ← MonoidalClosed.curry_natural_left, whiskerLeft_fst]
  · rintro h d _ ⟨t, rfl⟩
    refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨d.unop.const ⦋0⦌ 0, ?_⟩
    have e : MonoidalClosed.curry H ≫ (ihom K).map q =
        SSet.const (homVertexEquiv K K (𝟙 K)) := by
      rw [← hnat, h, CatTransfer.curry_fst_eq_const]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app e d) t).symm

/-- The identity has one section in every degree: the constant family at the identity. -/
theorem sectionSpace_id_unique (d : SimplexCategoryᵒᵖ) :
    Nonempty ((sectionSpace (𝟙 K) : SSet.{u}).obj d) ∧
      Subsingleton ((sectionSpace (𝟙 K) : SSet.{u}).obj d) := by
  have hm : ∀ x, x ∈ (sectionSpace (𝟙 K)).obj d ↔
      x = ((ihom K).obj K).map (d.unop.const ⦋0⦌ 0).op (homVertexEquiv K K (𝟙 K)) := fun x => by
    change ((ihom K).map (𝟙 K)).app d x ∈ (Subcomplex.ofSimplex _).obj d ↔ _
    rw [CategoryTheory.Functor.map_id]
    refine (Subcomplex.mem_ofSimplex_obj_iff _ _).trans ⟨fun ⟨f, hf⟩ => ?_, fun h => ⟨_, h.symm⟩⟩
    rw [Subsingleton.elim f (d.unop.const ⦋0⦌ 0)] at hf
    exact hf.symm
  exact ⟨⟨⟨_, (hm _).2 rfl⟩⟩, ⟨fun a b => Subtype.ext (((hm _).1 a.2).trans ((hm _).1 b.2).symm)⟩⟩

/-- The sections of a product projection `K ⊗ F ⟶ K` are all maps from `K` to `F`: taking the
second component is an isomorphism. -/
theorem sectionSpace_fst_isIso (F : SSet.{u}) :
    IsIso ((sectionSpace (fst K F)).ι ≫ (ihom K).map (snd K F)) := by
  let g : (ihom K).obj F ⟶ (ihom K).obj (K ⊗ F) :=
    MonoidalClosed.curry (lift (fst _ _) (MonoidalClosed.uncurry (𝟙 ((ihom K).obj F))))
  have hg : Subcomplex.range g ≤ sectionSpace (fst K F) :=
    (family_factors_sectionSpace_iff _ _).2 (lift_fst _ _)
  refine ⟨Subcomplex.lift g hg, ?_, ?_⟩
  · rw [← cancel_mono (sectionSpace (fst K F)).ι, Category.assoc, Subcomplex.lift_ι,
      Category.id_comp]
    refine MonoidalClosed.uncurry_injective (hom_ext _ _ ?_ ?_)
    · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, Category.assoc,
        lift_fst, whiskerLeft_fst, ← MonoidalClosed.uncurry_natural_right,
        CatTransfer.sectionSpace_ι_comp, MonoidalClosed.uncurry_curry]
    · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, Category.assoc,
        lift_snd, ← MonoidalClosed.uncurry_natural_left, Category.comp_id,
        MonoidalClosed.uncurry_natural_right]
  · rw [← Category.assoc, Subcomplex.lift_ι, ← MonoidalClosed.curry_natural_right, lift_snd,
      MonoidalClosed.curry_uncurry]

/-- Evaluation at a vertex of a family of sections is the restriction of that family to the
vertex. -/
theorem eval_family (H : K ⊗ T ⟶ X) (h : Subcomplex.range (MonoidalClosed.curry H) ≤ sectionSpace q)
    (k : K _⦋0⦌) :
    Subcomplex.lift (MonoidalClosed.curry H) h ≫ sectionSpace.eval q k =
      lift (SSet.const k) (𝟙 T) ≫ H :=
  sectionSpace.ofFamily_eval H ((family_factors_sectionSpace_iff q H).1 h) k

/-- Evaluation at a vertex is natural for maps over `K`, and nothing else is: a map from the section
space of every `q : X ⟶ K` to `X` that is natural in `q` is the evaluation at exactly one vertex of
`K`. -/
theorem natural_iff_exists_eq_eval
    (τ : ∀ (X : SSet.{u}) (q : X ⟶ K), (sectionSpace q : SSet.{u}) ⟶ X) :
    (∀ {X Y : SSet.{u}} {q : X ⟶ K} {q' : Y ⟶ K} (f : X ⟶ Y) (hf : f ≫ q' = q),
      sectionSpace.map f hf ≫ τ Y q' = τ X q ≫ f) ↔
      ∃! k : K _⦋0⦌, ∀ (X : SSet.{u}) (q : X ⟶ K), τ X q = sectionSpace.eval q k :=
  ⟨sectionSpace.existsUnique_eq_eval τ, fun ⟨k, hk, _⟩ _ _ _ _ f hf => by
    rw [hk, hk, sectionSpace.map_eval f hf]⟩

end InfinityCat.ClassifyingFibrationSanity
