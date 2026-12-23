import Canon.DerivedGeometry.HomotopyClasses
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ClassesDetect
import Canon.Lemmas.InfinityCat.CoherentTriangle
import Canon.Lemmas.InfinityCat.Limits.DiscreteLimit
import Canon.Lemmas.InfinityCat.SpacesHomotopyProduct

/-!
# Products of spaces in the homotopy category

Maps of Kan complexes have equal classes in the homotopy category of the infinity-category of
spaces exactly when they are homotopic.  So a functor to spaces takes an object to a contractible
space, or two maps to a product decomposition, exactly when it takes it to a terminal object, or
them to a product, of the homotopy category.

## Main results

* `DerivedGeometry.homotopyHom_edgeOfHom_eq_iff`: equal classes are homotopies.
* `DerivedGeometry.takesToPoint_iff_isHomotopyProduct`: points.
* `DerivedGeometry.takesToProduct_iff_isHomotopyProduct`: binary products.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat InfinityCat.DiscreteDiagram

noncomputable section

namespace DerivedGeometry

open SpacesProduct (edgeOfHom exists_edgeOfHom_eq homotopyHom_edgeOfHom_comp exists_vertexOf_eq)

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

section Kan

variable {X Y Z : InfinityCat.Kan.{u}}

/-- The map of the edge of a map is the map. -/
theorem edgeMap_edgeOfHom (f : X ⟶ Y) :
    SSet.infinityCategoryOfSpaces.edgeMap (edgeOfHom f).edge = f.hom := by
  have h := CoherentNerve.underlying_ofOrderFunctor_map_edgePath
    (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ f) (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩
    (show (0 : Fin 2) ≤ 1 from Fin.zero_le _)
  rw [CoherentNerve.underlying_map] at h
  unfold SSet.infinityCategoryOfSpaces.edgeMap
  exact congrArg InducedCategory.Hom.hom h

/-- Homotopic maps have equal classes in the homotopy category. -/
theorem homotopyHom_edgeOfHom_eq_of_homotopy {f f' : X ⟶ Y} (H : SSet.Homotopy f.hom f'.hom) :
    homotopyHom (edgeOfHom f) = homotopyHom (edgeOfHom f') := by
  let e : (sHom X Y) _⦋1⦌ := mapEdge H.h
  have he : (sHom X Y).δ 0 e = homEquiv' X Y (f' ≫ 𝟙 Y) := by
    rw [Category.comp_id]
    exact (δ_zero_mapEdge H.h).trans (congrArg _ H.h₁)
  have h₁ : (homEquiv' X Y).symm ((sHom X Y).δ 1 e) = f :=
    (Equiv.symm_apply_eq _).2 ((δ_one_mapEdge H.h).trans (congrArg _ H.h₀))
  have t : SSet.Edge.CompStruct (edgeOfHom f') (edgeOfHom (𝟙 Y)) (edgeOfHom f) := by
    refine SSet.Edge.CompStruct.mk (CoherentNerve.triangle f' (𝟙 Y) e he)
      (CoherentNerve.δ_two_triangle f' (𝟙 Y) e he) (CoherentNerve.δ_zero_triangle f' (𝟙 Y) e he) ?_
    refine (CoherentNerve.δ_one_triangle f' (𝟙 Y) e he).trans ?_
    rw [h₁]
    rfl
  refine (Truncated.HomotopyCategory.homMk_comp_homMk t.toTruncated).symm.trans ?_
  exact (homotopyHom_edgeOfHom_comp f' (𝟙 Y)).trans
    (congrArg (fun g => homotopyHom (edgeOfHom g)) (Category.comp_id f'))

/-- Maps of Kan complexes have equal classes exactly when they are homotopic. -/
theorem homotopyHom_edgeOfHom_eq_iff (f f' : X ⟶ Y) :
    homotopyHom (edgeOfHom f) = homotopyHom (edgeOfHom f') ↔
      Nonempty (SSet.Homotopy f.hom f'.hom) := by
  refine ⟨fun h => ?_, fun ⟨H⟩ => homotopyHom_edgeOfHom_eq_of_homotopy H⟩
  have := Y.property
  let hP := isConstantOnEdges_homotopyClassesFunctor X.obj
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (edgeOfHom f) (edgeOfHom (𝟙 Y))
    (edgeOfHom f')).2 ((homotopyHom_edgeOfHom_comp f (𝟙 Y)).trans (by rwa [Category.comp_id]))
  have key : ∀ {A B : InfinityCat.Kan.{u}} (g : A ⟶ B),
      nerve.homEquiv ((edgeOfHom g).map (invariantMap hP)) ≍
        (homotopyClassesFunctor X.obj).map g := fun {A B} g => by
    refine HEq.trans (congr_arg_heq (fun z : ComposableArrows (Type u) 1 => z.map' 0 1)
      (FunctorNerve.edge_eq_mk₁ ((edgeOfHom g).map (invariantMap hP))).symm) ?_
    refine congr_arg_heq (homotopyClassesFunctor X.obj).map (?_ : _ = g)
    exact CoherentNerve.underlying_ofOrderFunctor_map_edgePath
      (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ g) (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩
      (show (0 : Fin 2) ≤ 1 from Fin.zero_le _)
  have hc := nerve.homEquiv_comp (s.map (invariantMap hP))
  rw [eq_of_heq (key f), eq_of_heq (key (𝟙 Y)), eq_of_heq (key f'),
    CategoryTheory.Functor.map_id] at hc
  have hc' : classMap X.obj f.hom (classOf X.obj (𝟙 X.obj)) =
      classMap X.obj f'.hom (classOf X.obj (𝟙 X.obj)) :=
    ConcreteCategory.congr_hom ((Category.comp_id _).symm.trans hc) (classOf X.obj (𝟙 X.obj))
  simp only [classMap_classOf, Category.id_comp] at hc'
  exact nonempty_homotopy_of_classOf_eq hc'

/-- Two maps out of a Kan complex form a product in the homotopy category exactly when the map to
the product is a homotopy equivalence. -/
theorem isHomotopyProduct_iff_isHomotopyEquivalence (f : Z ⟶ X) (g : Z ⟶ Y) :
    (∀ W : InfinityCat.Kan.{u}, Function.Bijective
      fun v : homotopyObj (CoherentNerve.vertexOf W) ⟶ homotopyObj (CoherentNerve.vertexOf Z) =>
        (v ≫ homotopyHom (edgeOfHom f), v ≫ homotopyHom (edgeOfHom g))) ↔
      InfinityCat.IsHomotopyEquivalence (lift f.hom g.hom) := by
  let T : InfinityCat.Kan.{u} := SpacesProduct.tensor X Y
  have hid : SSet.Homotopy (𝟙 Z.obj) (𝟙 Z.obj) := SSet.RelativeMorphism.Homotopy.refl _
  refine ⟨fun h => ?_, fun ⟨r, ⟨H₁⟩, ⟨H₂⟩⟩ W => ⟨fun v v' hv => ?_, fun p => ?_⟩⟩
  · obtain ⟨v, hv⟩ := (h T).2 (homotopyHom (edgeOfHom (SpacesProduct.projFst X Y)),
      homotopyHom (edgeOfHom (SpacesProduct.projSnd X Y)))
    obtain ⟨v, rfl⟩ := TwoCells.exists_homMk_eq v
    obtain ⟨r, rfl⟩ := exists_edgeOfHom_eq v
    simp only [Prod.mk.injEq, homotopyHom_edgeOfHom_comp] at hv
    obtain ⟨Hf⟩ := (homotopyHom_edgeOfHom_eq_iff _ _).1 hv.1
    obtain ⟨Hg⟩ := (homotopyHom_edgeOfHom_eq_iff _ _).1 hv.2
    let l : Z ⟶ T := ObjectProperty.homMk (lift f.hom g.hom)
    have hl : homotopyHom (edgeOfHom (l ≫ r)) = homotopyHom (edgeOfHom (𝟙 Z)) := by
      refine (h Z).1 (Prod.ext ?_ ?_) <;>
        dsimp only <;>
        rw [homotopyHom_edgeOfHom_comp, homotopyHom_edgeOfHom_comp, Category.assoc,
          ← homotopyHom_edgeOfHom_comp l]
      · rw [hv.1, homotopyHom_edgeOfHom_comp]
        exact congrArg (fun q => homotopyHom (edgeOfHom q))
          (ObjectProperty.hom_ext _ ((lift_fst _ _).trans (Category.id_comp _).symm))
      · rw [hv.2, homotopyHom_edgeOfHom_comp]
        exact congrArg (fun q => homotopyHom (edgeOfHom q))
          (ObjectProperty.hom_ext _ ((lift_snd _ _).trans (Category.id_comp _).symm))
    refine ⟨r.hom, (homotopyHom_edgeOfHom_eq_iff _ _).1 hl,
      ⟨{ h := lift Hf.h Hg.h, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩⟩
    · exact (comp_lift _ Hf.h Hg.h).trans
        ((congrArg₂ lift Hf.h₀ Hg.h₀).trans (comp_lift r.hom f.hom g.hom).symm)
    · exact (comp_lift _ Hf.h Hg.h).trans ((congrArg₂ lift Hf.h₁ Hg.h₁).trans lift_fst_snd)
    · ext ⟨⟨n⟩⟩ ⟨⟨x, hx⟩, _⟩ <;> exact hx.elim
  · let r' : T ⟶ Z := ObjectProperty.homMk r
    let l : Z ⟶ T := ObjectProperty.homMk (lift f.hom g.hom)
    obtain ⟨v, rfl⟩ := TwoCells.exists_homMk_eq v
    obtain ⟨v', rfl⟩ := TwoCells.exists_homMk_eq v'
    obtain ⟨a, rfl⟩ := exists_edgeOfHom_eq v
    obtain ⟨a', rfl⟩ := exists_edgeOfHom_eq v'
    simp only [Prod.mk.injEq, homotopyHom_edgeOfHom_comp] at hv
    obtain ⟨Hf⟩ := (homotopyHom_edgeOfHom_eq_iff _ _).1 hv.1
    obtain ⟨Hg⟩ := (homotopyHom_edgeOfHom_eq_iff _ _).1 hv.2
    have hl : homotopyHom (edgeOfHom (a ≫ l)) = homotopyHom (edgeOfHom (a' ≫ l)) :=
      (homotopyHom_edgeOfHom_eq_iff _ _).2 ⟨{
        h := lift Hf.h Hg.h
        h₀ := (comp_lift _ Hf.h Hg.h).trans
          ((congrArg₂ lift Hf.h₀ Hg.h₀).trans (comp_lift a.hom f.hom g.hom).symm)
        h₁ := (comp_lift _ Hf.h Hg.h).trans
          ((congrArg₂ lift Hf.h₁ Hg.h₁).trans (comp_lift a'.hom f.hom g.hom).symm)
        rel := by ext ⟨⟨n⟩⟩ ⟨⟨x, hx⟩, _⟩ <;> exact hx.elim }⟩
    have hr : homotopyHom (edgeOfHom (l ≫ r')) = homotopyHom (edgeOfHom (𝟙 Z)) :=
      (homotopyHom_edgeOfHom_eq_iff _ _).2 ⟨H₁⟩
    calc homotopyHom (edgeOfHom a)
        = homotopyHom (edgeOfHom a) ≫ homotopyHom (edgeOfHom (l ≫ r')) := by
          rw [hr, homotopyHom_edgeOfHom_comp, Category.comp_id]
      _ = homotopyHom (edgeOfHom (a ≫ l)) ≫ homotopyHom (edgeOfHom r') := by
          rw [homotopyHom_edgeOfHom_comp, homotopyHom_edgeOfHom_comp, Category.assoc]
      _ = homotopyHom (edgeOfHom (a' ≫ l)) ≫ homotopyHom (edgeOfHom r') := by rw [hl]
      _ = homotopyHom (edgeOfHom a') ≫ homotopyHom (edgeOfHom (l ≫ r')) := by
          rw [homotopyHom_edgeOfHom_comp, homotopyHom_edgeOfHom_comp, Category.assoc]
      _ = homotopyHom (edgeOfHom a') := by
          rw [hr, homotopyHom_edgeOfHom_comp, Category.comp_id]
  · obtain ⟨p₁, p₂⟩ := p
    obtain ⟨p₁, rfl⟩ := TwoCells.exists_homMk_eq p₁
    obtain ⟨p₂, rfl⟩ := TwoCells.exists_homMk_eq p₂
    obtain ⟨a, rfl⟩ := exists_edgeOfHom_eq p₁
    obtain ⟨b, rfl⟩ := exists_edgeOfHom_eq p₂
    let r' : T ⟶ Z := ObjectProperty.homMk r
    let l : W ⟶ T := ObjectProperty.homMk (lift a.hom b.hom)
    refine ⟨homotopyHom (edgeOfHom (l ≫ r')), Prod.ext ?_ ?_⟩ <;>
      dsimp only <;>
      rw [homotopyHom_edgeOfHom_comp, Category.assoc, ← homotopyHom_edgeOfHom_comp]
    · have : homotopyHom (edgeOfHom (r' ≫ f)) =
          homotopyHom (edgeOfHom (SpacesProduct.projFst X Y)) :=
        (homotopyHom_edgeOfHom_eq_iff _ _).2 ⟨{
          h := H₂.h ≫ fst _ _
          h₀ := ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fst _ _) H₂.h₀)).trans
            ((Category.assoc _ _ _).trans (congrArg (r ≫ ·) (lift_fst f.hom g.hom)))
          h₁ := ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fst _ _) H₂.h₁)).trans
            (Category.id_comp _)
          rel := by ext ⟨⟨n⟩⟩ ⟨⟨x, hx⟩, _⟩; exact hx.elim }⟩
      rw [this, homotopyHom_edgeOfHom_comp]
      exact congrArg (fun q => homotopyHom (edgeOfHom q))
        (ObjectProperty.hom_ext _ (lift_fst a.hom b.hom))
    · have : homotopyHom (edgeOfHom (r' ≫ g)) =
          homotopyHom (edgeOfHom (SpacesProduct.projSnd X Y)) :=
        (homotopyHom_edgeOfHom_eq_iff _ _).2 ⟨{
          h := H₂.h ≫ snd _ _
          h₀ := ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd _ _) H₂.h₀)).trans
            ((Category.assoc _ _ _).trans (congrArg (r ≫ ·) (lift_snd f.hom g.hom)))
          h₁ := ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd _ _) H₂.h₁)).trans
            (Category.id_comp _)
          rel := by ext ⟨⟨n⟩⟩ ⟨⟨x, hx⟩, _⟩; exact hx.elim }⟩
      rw [this, homotopyHom_edgeOfHom_comp]
      exact congrArg (fun q => homotopyHom (edgeOfHom q))
        (ObjectProperty.hom_ext _ (lift_snd a.hom b.hom))

end Kan

section values

variable {C : Type} [Category.{u} C] (p : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{u})

/-- The vertex of the Kan complex at an object is the value there. -/
theorem vertexOf_kanObj (a : C) :
    CoherentNerve.vertexOf (kanObj p (op a)) = p.app _ (opVertex a) :=
  (KanNerveConstColimit.eq_vertexOf _).symm

/-- A morphism of the index, as an edge between the vertices of its ends. -/
def opEdgeAt {a b : C} (f : a ⟶ b) : SSet.Edge (opVertex b) (opVertex a) :=
  SSet.Edge.mk (opEdge f) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)

/-- The edge at a morphism is the edge of the map of spaces. -/
theorem edge_map_opEdgeAt {a b : C} (f : a ⟶ b) :
    ((opEdgeAt f).map p).edge =
      (edgeOfHom (ObjectProperty.homMk (spaceMap p f) : kanObj p (op b) ⟶ kanObj p (op a))).edge := by
  obtain ⟨m, hm⟩ := exists_edgeOfHom_eq
    (((opEdgeAt f).map p).ofEq (vertexOf_kanObj p b).symm (vertexOf_kanObj p a).symm)
  refine (congrArg SSet.Edge.edge hm).symm.trans ?_
  refine congrArg (fun q : kanObj p (op b) ⟶ kanObj p (op a) => (edgeOfHom q).edge)
    (ObjectProperty.hom_ext _ ?_)
  refine eq_of_heq ((heq_of_eq (edgeMap_edgeOfHom m).symm).trans ?_)
  refine HEq.trans ?_ (heq_eqToHom_comp (spaceAt_source p f) (spaceAt_target p f) _).symm
  exact congr_arg_heq _ (congrArg SSet.Edge.edge hm :)

/-- The targets of a pair. -/
def pairTarget (a b : C) (s : ULift.{u + 1} Bool) : (opIndex C) _⦋0⦌ :=
  match s.down with
  | false => opVertex a
  | true => opVertex b

/-- A pair of morphisms, as a family of edges. -/
def pairEdge {a b c : C} (i : a ⟶ c) (j : b ⟶ c) (s : ULift.{u + 1} Bool) :
    SSet.Edge (opVertex c) (pairTarget a b s) :=
  match s with
  | ⟨false⟩ => opEdgeAt i
  | ⟨true⟩ => opEdgeAt j

/-- **A functor to spaces takes two morphisms to a product decomposition exactly when their edges
go to a product in the homotopy category.** -/
theorem takesToProduct_iff_isHomotopyProduct {a b c : C} (i : a ⟶ c) (j : b ⟶ c) :
    TakesToProduct p i j ↔ IsHomotopyProduct fun s => (pairEdge i j s).map p := by
  rw [TakesToProduct]
  refine (isHomotopyProduct_iff_isHomotopyEquivalence
    (ObjectProperty.homMk (spaceMap p i) : kanObj p (op c) ⟶ kanObj p (op a))
    (ObjectProperty.homMk (spaceMap p j) : kanObj p (op c) ⟶ kanObj p (op b))).symm.trans ?_
  let tgt : ULift.{u + 1} Bool → SSet.infinityCategoryOfSpaces.{u} _⦋0⦌ := fun s =>
    match s.down with
    | false => CoherentNerve.vertexOf (kanObj p (op a))
    | true => CoherentNerve.vertexOf (kanObj p (op b))
  let E : ∀ s, SSet.Edge (CoherentNerve.vertexOf (kanObj p (op c))) (tgt s) := fun s =>
    match s with
    | ⟨false⟩ => edgeOfHom (ObjectProperty.homMk (spaceMap p i))
    | ⟨true⟩ => edgeOfHom (ObjectProperty.homMk (spaceMap p j))
  have hE : IsHomotopyProduct (fun s => (pairEdge i j s).map p) ↔ IsHomotopyProduct E := by
    constructor <;> intro h
    · exact h.congr (vertexOf_kanObj p c)
        (by rintro ⟨_ | _⟩ <;> exact vertexOf_kanObj p _)
        (by rintro ⟨_ | _⟩ <;> exact (edge_map_opEdgeAt p _).symm)
    · exact h.congr (vertexOf_kanObj p c).symm
        (by rintro ⟨_ | _⟩ <;> exact (vertexOf_kanObj p _).symm)
        (by rintro ⟨_ | _⟩ <;> exact edge_map_opEdgeAt p _)
  refine Iff.trans ⟨fun h w => ?_, fun h W => ?_⟩ hE.symm
  · obtain ⟨W, rfl⟩ := exists_vertexOf_eq w
    refine ⟨fun v v' hv => (h W).1 (Prod.ext (congrFun hv ⟨false⟩) (congrFun hv ⟨true⟩)),
      fun m => ?_⟩
    obtain ⟨v, hv⟩ := (h W).2 (m ⟨false⟩, m ⟨true⟩)
    refine ⟨v, funext fun s => ?_⟩
    obtain ⟨_ | _⟩ := s
    exacts [congrArg Prod.fst hv, congrArg Prod.snd hv]
  · refine ⟨fun v v' hv => (h _).1 (funext fun s => ?_), fun m => ?_⟩
    · obtain ⟨_ | _⟩ := s
      exacts [congrArg Prod.fst hv, congrArg Prod.snd hv]
    · obtain ⟨v, hv⟩ := (h _).2 fun s => match s with
        | ⟨false⟩ => m.1
        | ⟨true⟩ => m.2
      exact ⟨v, Prod.ext (congrFun hv ⟨false⟩) (congrFun hv ⟨true⟩)⟩

/-- **A functor to spaces takes an object to a contractible space exactly when it takes it to a
terminal object of the homotopy category.** -/
theorem takesToPoint_iff_isHomotopyProduct (a : C) :
    TakesToPoint p a ↔ IsHomotopyProduct (x := p.app _ (opVertex a))
      (a := fun s : PEmpty.{u + 2} => PEmpty.elim s) (fun s => PEmpty.elim s) := by
  rw [← vertexOf_kanObj]
  obtain ⟨term⟩ := SpacesProduct.nonempty_isTerminal_point.{u}
  let K := kanObj p (op a)
  constructor
  · rintro ⟨r, ⟨H₁⟩, -⟩ w
    obtain ⟨W, rfl⟩ := exists_vertexOf_eq w
    refine ⟨fun v v' _ => ?_, fun m => ?_⟩
    · obtain ⟨v, rfl⟩ := TwoCells.exists_homMk_eq v
      obtain ⟨v', rfl⟩ := TwoCells.exists_homMk_eq v'
      obtain ⟨f, rfl⟩ := exists_edgeOfHom_eq v
      obtain ⟨f', rfl⟩ := exists_edgeOfHom_eq v'
      let ρ : K ⟶ K := ObjectProperty.homMk (toUnit _ ≫ r)
      have hρ : homotopyHom (edgeOfHom ρ) = homotopyHom (edgeOfHom (𝟙 K)) :=
        (homotopyHom_edgeOfHom_eq_iff _ _).2 ⟨H₁⟩
      calc homotopyHom (edgeOfHom f)
          = homotopyHom (edgeOfHom f) ≫ homotopyHom (edgeOfHom ρ) := by
            rw [hρ, homotopyHom_edgeOfHom_comp, Category.comp_id]
        _ = homotopyHom (edgeOfHom f') ≫ homotopyHom (edgeOfHom ρ) := by
            rw [homotopyHom_edgeOfHom_comp, homotopyHom_edgeOfHom_comp]
            refine congrArg (fun q => homotopyHom (edgeOfHom q)) (ObjectProperty.hom_ext _ ?_)
            exact ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ r) (toUnit_unique _ _))).trans (Category.assoc _ _ _)
        _ = homotopyHom (edgeOfHom f') := by
            rw [hρ, homotopyHom_edgeOfHom_comp, Category.comp_id]
    · exact ⟨homotopyHom (edgeOfHom (ObjectProperty.homMk (toUnit _ ≫ r) : W ⟶ K)),
        funext fun s => s.elim⟩
  · intro h
    obtain ⟨v, -⟩ := (h (CoherentNerve.vertexOf SpacesProduct.pointKan.{u})).2 fun s => s.elim
    obtain ⟨v, rfl⟩ := TwoCells.exists_homMk_eq v
    obtain ⟨q, rfl⟩ := exists_edgeOfHom_eq v
    refine ⟨stdSimplex.isTerminalObj₀.from _ ≫ q.hom, (homotopyHom_edgeOfHom_eq_iff
      (ObjectProperty.homMk (toUnit K.obj ≫ stdSimplex.isTerminalObj₀.from _ ≫ q.hom) : K ⟶ K)
      (𝟙 K)).1 ((h _).1 (funext fun s => s.elim)), ⟨{ h := fst _ _, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩⟩
    · exact toUnit_unique _ _
    · exact toUnit_unique _ _
    · ext ⟨⟨n⟩⟩ ⟨⟨x, hx⟩, _⟩; exact hx.elim

end values

end DerivedGeometry

end
