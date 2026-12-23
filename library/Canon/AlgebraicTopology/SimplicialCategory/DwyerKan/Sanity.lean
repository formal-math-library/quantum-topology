import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan
import Canon.Lemmas.HigherCat.NerveNotDiscrete
import Canon.Lemmas.SimplicialCategory.HornRigidification
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.CategoryTheory.Monoidal.Discrete

universe w v u

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory SSet

namespace DwyerKanSanity

/-- The empty simplicial set. -/
def emptySSet : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{1}

/-- The empty simplicial set is a Kan complex: a horn has a vertex, so no horn maps into it. -/
instance : KanComplex emptySSet := by
  refine KanComplex.iff.2 (fun n i f _ => ?_)
  exact PEmpty.elim ((f (i.succAbove 0) (Fin.succAbove_ne i 0)).app _
    (stdSimplex.const n 0 (op ⦋0⦌)))

/-- The empty `V`-category (no objects). -/
instance emptyEnriched (V : Type v) [Category.{w} V] [MonoidalCategory V] :
    EnrichedCategory V PEmpty.{u + 1} where
  Hom a := a.elim
  id a := a.elim
  comp a := a.elim
  id_comp a := a.elim
  comp_id a := a.elim
  assoc a := a.elim

/-- The empty category. -/
instance emptyCategory : Category.{0} PEmpty.{1} where
  Hom a := a.elim
  id a := a.elim
  comp {a} := a.elim
  id_comp {a} := a.elim
  comp_id {a} := a.elim
  assoc {a} := a.elim

/-- The empty simplicial category. -/
instance emptySimplicialCategory : SimplicialCategory PEmpty.{1} where
  toEnrichedCategory := emptyEnriched SSet.{0}
  homEquiv {a} := a.elim
  homEquiv_id a := a.elim
  homEquiv_comp {a} := a.elim

/-- The rigidification `C[∅]`: the empty simplicial category. -/
def emptyRigidification : Rigidification emptySSet where
  carrier := PEmpty.{1}
  unit := { app _ := ↾fun x => PEmpty.elim x, naturality _ _ _ := by ext x; exact PEmpty.elim x }
  desc _ := ⟨fun a => a.elim, fun a => a.elim, fun a => a.elim, fun a => a.elim⟩
  fac _ _ σ := PEmpty.elim σ
  uniq _ _ _ := EnrichedFunctor.ext _ (fun a => a.elim) (fun a => a.elim)

/-- The simplicial functor from the empty simplicial category to `sSet`. -/
def fromEmpty : EnrichedFunctor SSet.{0} PEmpty.{1} SSet.{0} where
  obj a := a.elim
  map a := a.elim
  map_id a := a.elim
  map_comp a := a.elim

/-- The discrete simplicial category on `Bool`: `Map(a, b)` is the point if `a = b`, else empty. -/
instance discreteBool : EnrichedCategory SSet.{0} Bool where
  Hom a b := (Functor.const SimplexCategoryᵒᵖ).obj (PLift (a = b))
  id _ := { app _ := ↾fun _ => ⟨rfl⟩ }
  comp _ _ _ := { app _ := ↾fun p => ⟨p.1.down.trans p.2.down⟩ }
  id_comp _ _ := by ext; exact Subsingleton.elim (α := PLift _) _ _
  comp_id _ _ := by ext; exact Subsingleton.elim (α := PLift _) _ _
  assoc _ _ _ _ := by ext; exact Subsingleton.elim (α := PLift _) _ _

/-- The simplicial category with one object whose mapping space is the point. -/
instance pointSimplicial : EnrichedCategory SSet.{0} PUnit.{1} where
  Hom _ _ := 𝟙_ SSet
  id _ := 𝟙 _
  comp _ _ _ := (λ_ _).hom
  id_comp _ _ := CartesianMonoidalCategory.toUnit_unique _ _
  comp_id _ _ := CartesianMonoidalCategory.toUnit_unique _ _
  assoc _ _ _ _ := CartesianMonoidalCategory.toUnit_unique _ _

/-- The simplicial functor collapsing the discrete simplicial category on `Bool` to the point. -/
def boolToPoint : EnrichedFunctor SSet.{0} Bool PUnit.{1} where
  obj _ := PUnit.unit
  map _ _ := CartesianMonoidalCategory.toUnit _
  map_id _ := CartesianMonoidalCategory.toUnit_unique _ _
  map_comp _ _ _ := CartesianMonoidalCategory.toUnit_unique _ _

/-- An object of a simplicial category, viewed as an object of its homotopy category. -/
def ho {C : Type u} [EnrichedCategory SSet.{v} C] (X : C) : HomotopyCategory C := X

/-- An object of a `V`-category, viewed in its change of base along the identity. -/
def te (V : Type v) [Category.{v} V] [MonoidalCategory V] {C : Type u} [EnrichedCategory V C]
    (X : C) : TransportEnrichment (𝟭 V) C := X

/-- The morphism of `π₀ C` given by the component of a vertex of a mapping space. -/
def homMk {C : Type u} [EnrichedCategory SSet.{v} C] {X Y : C} (f : (X ⟶[SSet.{v}] Y) _⦋0⦌) :
    ho X ⟶ ho Y :=
  π₀.mk f

/-- The class in `π₀ sSet` of a map of simplicial sets. -/
def toπ₀SSet {X Y : SSet.{0}} (f : X ⟶ Y) : ho X ⟶ ho Y :=
  homMk (homEquiv' X Y f)

/-- The `1`-simplex of `sHom Δ[0] Δ[1]` whose `m`-simplices are all maps `⦋m⦌ → ⦋1⦌`: the
straight-line homotopy from the vertex `0` to the vertex `1`. -/
def vertexPath : (sHom (Δ[0] : SSet.{0}) Δ[1]) _⦋1⦌ where
  app _ a := ↾fun _ => stdSimplex.objEquiv.symm a.unop
  naturality _ _ := rfl

/-- A homotopy `f ≃ g` precomposed with `e` is a homotopy `e ≫ f ≃ e ≫ g`. -/
noncomputable def homotopyPrecomp {X' X Y : SSet.{u}} (e : X' ⟶ X) {f g : X ⟶ Y}
    (H : Homotopy f g) : Homotopy (e ≫ f) (e ≫ g) :=
  RelativeMorphism.Homotopy.precomp H (RelativeMorphism.botEquiv.symm e)
    (Subcomplex.isInitialBot.hom_ext _ _)

/-- Isomorphisms of simplicial sets are weak equivalences. -/
theorem isWeakEquivalence_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    IsWeakEquivalence f := by
  intro K _
  refine ⟨fun g => ⟨inv f ≫ g, ?_⟩, fun h h' hh => ?_⟩
  · rw [IsIso.hom_inv_id_assoc]
    exact Relation.EqvGen.refl _
  · have key : ∀ a b : X ⟶ K, Relation.EqvGen (fun a b : X ⟶ K => Nonempty (Homotopy a b)) a b →
        Relation.EqvGen (fun a b : Y ⟶ K => Nonempty (Homotopy a b)) (inv f ≫ a) (inv f ≫ b) := by
      intro a b hab
      induction hab with
      | rel a b hab => exact .rel _ _ ⟨homotopyPrecomp (inv f) hab.some⟩
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    simpa only [IsIso.inv_hom_id_assoc] using key _ _ hh

/-- A simplicial functor equal to the identity acts as the identity on mapping spaces. -/
theorem map_eqToHom_of_eq_id {C : Type u} [EnrichedCategory SSet.{u} C]
    (F : EnrichedFunctor SSet.{u} C C) (hF : F = EnrichedFunctor.id SSet.{u} C) (a b : C) (h) :
    F.map a b ≫ eqToHom h = 𝟙 _ := by
  subst hF; exact Category.comp_id _

/-- A simplicial functor commutes with the transport of mapping spaces along equalities. -/
theorem eqToHom_map {C D : Type u} [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
    (F : EnrichedFunctor SSet.{u} C D) {a a' b b' : C} (ha : a = a') (hb : b = b') (h h') :
    eqToHom h ≫ F.map a' b' = F.map a b ≫ eqToHom h' := by
  subst ha hb; simp

/-- A simplicial functor with a two-sided inverse is a Dwyer–Kan equivalence. -/
theorem isDwyerKanEquivalence_of_inverse {C D : Type u} [EnrichedCategory SSet.{u} C]
    [EnrichedCategory SSet.{u} D] (F : EnrichedFunctor SSet.{u} C D)
    (G : EnrichedFunctor SSet.{u} D C) (hFG : F.comp SSet.{u} G = EnrichedFunctor.id SSet.{u} C)
    (hGF : G.comp SSet.{u} F = EnrichedFunctor.id SSet.{u} D) : F.IsDwyerKanEquivalence where
  essSurj := ⟨fun y => ⟨G.obj y, ⟨eqToIso (X := ho (F.obj (G.obj y))) (Y := ho y)
    (congrArg (fun H : EnrichedFunctor SSet.{u} D D => H.obj y) hGF)⟩⟩⟩
  isWeakEquivalence x y := by
    have hx : G.obj (F.obj x) = x := congrArg (fun H : EnrichedFunctor SSet.{u} C C => H.obj x) hFG
    have hy : G.obj (F.obj y) = y := congrArg (fun H : EnrichedFunctor SSet.{u} C C => H.obj y) hFG
    have h₁ : (G.obj (F.obj x) ⟶[SSet.{u}] G.obj (F.obj y)) = (x ⟶[SSet.{u}] y) := by rw [hx, hy]
    have h₂ : (F.obj (G.obj (F.obj x)) ⟶[SSet.{u}] F.obj (G.obj (F.obj y))) =
        (F.obj x ⟶[SSet.{u}] F.obj y) := by rw [hx, hy]
    have : IsIso (F.map x y) := ⟨G.map _ _ ≫ eqToHom h₁,
      map_eqToHom_of_eq_id _ hFG x y h₁, by
        rw [Category.assoc, eqToHom_map F hx hy h₁ h₂, ← Category.assoc]
        exact map_eqToHom_of_eq_id _ hGF _ _ h₂⟩
    exact isWeakEquivalence_of_isIso _

/-- `C[𝟙] ∘ C[𝟙] = 𝟙` between any two rigidifications of the same simplicial set. -/
theorem rigidification_map_id_comp {X : SSet.{u}} (R S : Rigidification X) :
    (Rigidification.map (𝟙 X) R S).comp SSet.{u} (Rigidification.map (𝟙 X) S R) =
      EnrichedFunctor.id SSet.{u} R.carrier :=
  (R.uniq R.unit _ fun n σ => by
    change EnrichedFunctor.comp SSet.{u} (EnrichedFunctor.comp SSet.{u} (R.unit.app n σ)
      (R.desc (𝟙 X ≫ S.unit))) (Rigidification.map (𝟙 X) S R) = _
    rw [R.fac]
    exact S.fac _ n σ).trans
  (R.uniq R.unit _ fun _ _ => rfl).symm

/-- For `V = Type`, the morphisms of `Cat_V` between two `Type`-enriched categories are exactly the
ordinary functors between the associated categories. -/
theorem enrichedCatType_hom_equiv_functor (C D : Type u) [EnrichedCategory (Type v) C]
    [EnrichedCategory (Type v) D] :
    Nonempty ((EnrichedCat.of (Type v) C ⟶ EnrichedCat.of (Type v) D) ≃
      (letI := categoryOfEnrichedCategoryType C; letI := categoryOfEnrichedCategoryType D;
        C ⥤ D)) :=
  ⟨enrichedFunctorTypeEquivFunctor⟩

/-- Composition in `Cat_V` is composition of `V`-functors, first `F` then `G`, on objects and on
mapping objects. -/
theorem enrichedCat_comp_map (V : Type v) [Category.{v} V] [MonoidalCategory V]
    {A B C : EnrichedCat.{v, v, u} V} (F : A ⟶ B) (G : B ⟶ C) (X Y : A) :
    (F ≫ G).obj X = G.obj (F.obj X) ∧
      (F ≫ G).map X Y = F.map X Y ≫ G.map (F.obj X) (F.obj Y) :=
  ⟨rfl, rfl⟩

/-- Degenerate: the empty `V`-category is initial in `Cat_V`. -/
theorem catV_empty_initial (V : Type v) [Category.{w} V] [MonoidalCategory V] :
    Nonempty (Limits.IsInitial (EnrichedCat.of V PEmpty.{u + 1})) :=
  ⟨Limits.IsInitial.ofUniqueHom
    (fun D => (⟨fun x => x.elim, fun x => x.elim, fun x => x.elim, fun x => x.elim⟩ :
      EnrichedFunctor V PEmpty D))
    (fun _ _ => EnrichedFunctor.ext (h_obj := fun x => x.elim) (h_map := fun x => x.elim))⟩

/-- The elements of a group `G`, as the objects of its category of differences. -/
def Difference (G : Type) : Type := G

/-- The category of differences of a group `G`, enriched over the discrete monoidal category on
`G`: the mapping object from `x` to `y` is the element `x⁻¹ * y`. -/
instance differenceEnriched (G : Type) [Group G] :
    EnrichedCategory (Discrete G) (Difference G) where
  Hom := fun (x y : G) => Discrete.mk (x⁻¹ * y)
  id := fun (x : G) => eqToHom (congrArg Discrete.mk (inv_mul_cancel x).symm)
  comp := fun (x y z : G) => eqToHom (congrArg Discrete.mk
    (show x⁻¹ * y * (y⁻¹ * z) = x⁻¹ * z by rw [mul_assoc, mul_inv_cancel_left]))
  id_comp _ _ := Subsingleton.elim _ _
  comp_id _ _ := Subsingleton.elim _ _
  assoc _ _ _ _ := Subsingleton.elim _ _

/-- The direction of the mapping objects of `G_* C`, on the category of differences of a group
`G` pushed along a homomorphism `φ : G →* N`: the mapping object from `x` to `y` is
`φ (x⁻¹ * y)`. -/
theorem changeOfBase_difference_hom {G N : Type} [Group G] [Monoid N] (φ : G →* N) (x y : G) :
    EnrichedCategory.Hom (V := Discrete N)
        (C := (EnrichedCat.changeOfBase (Discrete.monoidalFunctor φ)).obj
          (EnrichedCat.of (Discrete G) (Difference G))) x y =
      Discrete.mk (φ (x⁻¹ * y)) :=
  rfl

/-- Change of base along the lax monoidal `π₀ : sSet ⥤ Set` sends a simplicial category to its
homotopy category `π₀ C` (Groth, §1.2). -/
theorem changeOfBase_π₀_obj (C : Type u) [EnrichedCategory SSet.{v} C] :
    (EnrichedCat.changeOfBase SSet.π₀Functor.{v}).obj (EnrichedCat.of SSet.{v} C) =
      EnrichedCat.of (Type v) (HomotopyCategory C) :=
  rfl

/-- Change of base along the identity keeps the identities of a `V`-category (the unit of the
identity's lax structure is trivial). -/
theorem changeOfBase_id_eId (V : Type v) [Category.{v} V] [MonoidalCategory V]
    (C : Type u) [EnrichedCategory V C] (X : C) :
    eId V (te V X) = eId V X :=
  (TransportEnrichment.eId_eq (𝟭 V) (te V X)).trans (Category.id_comp _)

section ChangeOfBase

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {W : Type v} [Category.{w} W] [MonoidalCategory W]

/-- On a `V`-functor `H`, `G_* H` keeps the object map and applies `G` to the mapping maps. -/
theorem changeOfBase_map_obj_map (G : V ⥤ W) [G.LaxMonoidal] {C D : EnrichedCat.{w, v, u} V}
    (H : C ⟶ D) (x y : C) :
    ((EnrichedCat.changeOfBase G).map H).obj x = H.obj x ∧
      ((EnrichedCat.changeOfBase G).map H).map x y = G.map (H.map x y) :=
  ⟨rfl, rfl⟩

/-- Change of base along the identity of `V` is the identity on the mapping maps of a `V`-functor.
-/
theorem changeOfBase_id_map_map {C D : EnrichedCat.{w, v, u} V} (H : C ⟶ D) (x y : C) :
    ((EnrichedCat.changeOfBase (𝟭 V)).map H).map x y = H.map x y :=
  (changeOfBase_map_obj_map (𝟭 V) H x y).2.trans (Functor.id_map _)

/-- The mapping maps of `G_* (H ≫ K)` are the composites of those of `G_* H` and `G_* K`: `G`
preserves composition. -/
theorem changeOfBase_map_comp_map (G : V ⥤ W) [G.LaxMonoidal] {A B C : EnrichedCat.{w, v, u} V}
    (H : A ⟶ B) (K : B ⟶ C) (x y : A) :
    ((EnrichedCat.changeOfBase G).map (H ≫ K)).map x y =
      ((EnrichedCat.changeOfBase G).map H).map x y ≫
        ((EnrichedCat.changeOfBase G).map K).map (H.obj x) (H.obj y) :=
  G.map_comp _ _

/-- Degenerate: change of base of the empty `V`-category is initial in `Cat_W`. -/
theorem changeOfBase_empty_initial (G : V ⥤ W) [G.LaxMonoidal] :
    Nonempty (Limits.IsInitial
      ((EnrichedCat.changeOfBase.{w, v, u} G).obj (EnrichedCat.of V PEmpty.{u + 1}))) :=
  ⟨Limits.IsInitial.ofUniqueHom
    (fun D => (⟨fun x => PEmpty.elim x, fun x => PEmpty.elim x, fun x => PEmpty.elim x,
      fun x => PEmpty.elim x⟩ : EnrichedFunctor W (TransportEnrichment G PEmpty.{u + 1}) D))
    (fun _ _ => EnrichedFunctor.ext (h_obj := fun x => PEmpty.elim x)
      (h_map := fun x => PEmpty.elim x))⟩

end ChangeOfBase

/-- `π₀ sSet` is the naive homotopy category; the two vertices `Δ[0] ⟶ Δ[1]`, distinct
maps of simplicial sets, are homotopic, so equal in `π₀ sSet`. -/
theorem homotopyCategory_sSet_vertices_eq :
    toπ₀SSet (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) =
      toπ₀SSet (stdSimplex.δ (0 : Fin 2)) := by
  unfold toπ₀SSet homMk
  refine π₀.sound (Edge.mk vertexPath ?_ ?_) <;>
  · apply Functor.functorHom_ext
    intro Y f
    ext t
    change ULift.up _ = ULift.up _
    congr 1
    exact congrArg (· ≫ SimplexCategory.δ _) (Subsingleton.elim _ _)

/-- Composition in `π₀ C` is induced by composition of vertices in the mapping spaces. -/
theorem homotopyCategory_comp_mk (C : Type u) [EnrichedCategory SSet.{v} C]
    {X Y Z : C} (f : (X ⟶[SSet.{v}] Y) _⦋0⦌) (g : (Y ⟶[SSet.{v}] Z) _⦋0⦌) :
    homMk f ≫ homMk g = homMk ((eComp SSet.{v} X Y Z).app _ (f, g)) :=
  rfl

/-- Degenerate: the homotopy category of the empty simplicial category is empty. -/
theorem homotopyCategory_empty : IsEmpty (HomotopyCategory PEmpty.{1}) :=
  ⟨fun a => PEmpty.elim a⟩

/-- Identities are weak equivalences of simplicial sets. -/
theorem isWeakEquivalence_id (X : SSet.{u}) : IsWeakEquivalence (𝟙 X) := by
  intro K _
  refine ⟨fun g => ⟨g, ?_⟩, fun h h' hh => ?_⟩
  · rw [Category.id_comp]
    exact Relation.EqvGen.refl _
  · simpa only [Category.id_comp] using hh

/-- `∅ → Δ[0]` is not a weak equivalence: the empty Kan complex receives a map from `∅` but none
from `Δ[0]`. -/
theorem not_isWeakEquivalence_empty (f : emptySSet ⟶ Δ[0]) : ¬ IsWeakEquivalence f := by
  intro h
  obtain ⟨k, -⟩ := (h emptySSet).1 (𝟙 _)
  exact PEmpty.elim (k.app _ (stdSimplex.const 0 0 (op ⦋0⦌)))

/-- The identity simplicial functor of `sSet` is a Dwyer–Kan equivalence. -/
theorem isDwyerKanEquivalence_id :
    (EnrichedFunctor.id SSet.{0} SSet.{0}).IsDwyerKanEquivalence where
  essSurj := ⟨fun Y => ⟨Y, ⟨Iso.refl _⟩⟩⟩
  isWeakEquivalence _ _ := isWeakEquivalence_id _

/-- The inclusion of the empty simplicial category into `sSet` is not a Dwyer–Kan equivalence:
every mapping-space condition holds vacuously, but `π₀` is not essentially surjective. -/
theorem not_isDwyerKanEquivalence_fromEmpty : ¬ fromEmpty.IsDwyerKanEquivalence := by
  intro h
  have := h.essSurj
  obtain ⟨a, -⟩ := Functor.EssSurj.mem_essImage fromEmpty.homotopyCategoryMap
    (ho (Δ[0] : SSet.{0}))
  exact a.elim

/-- Collapsing the discrete simplicial category on two objects to the point is not a Dwyer–Kan
equivalence: `π₀` is essentially surjective, but the empty `Map(true, false)` maps to the point. -/
theorem not_isDwyerKanEquivalence_boolToPoint : ¬ boolToPoint.IsDwyerKanEquivalence := by
  intro h
  obtain ⟨k, -⟩ := (h.isWeakEquivalence true false emptySSet).1
    { app _ := ↾fun x => nomatch x.down }
  exact PEmpty.elim (k.app (op ⦋0⦌) ⟨⟩)

/-- Identities are categorical equivalences: `C[𝟙]` is the identity of `C[X]`. -/
theorem isWeakCategoricalEquivalence_id (X : SSet.{u}) : IsWeakCategoricalEquivalence (𝟙 X) :=
  isDwyerKanEquivalence_of_inverse _ (Rigidification.map (𝟙 X) _ _)
    (rigidification_map_id_comp _ _) (rigidification_map_id_comp _ _)

/-- `∅ → Δ[0]` is not a categorical equivalence: `C[∅]` has no object, since it maps to the empty
simplicial category, and `C[Δ⁰]` has one, so `π₀ C[f]` is not essentially surjective. -/
theorem not_isWeakCategoricalEquivalence_empty (f : emptySSet ⟶ Δ[0]) :
    ¬ IsWeakCategoricalEquivalence f := by
  intro h
  have := h.essSurj
  obtain ⟨a, -⟩ := Functor.EssSurj.mem_essImage
    (Rigidification.map f (rigidification emptySSet) (rigidification Δ[0])).homotopyCategoryMap
    (ho ((rigidification (Δ[0] : SSet.{0})).obj (stdSimplex.obj₀Equiv.symm 0)))
  exact PEmpty.elim
    ((Rigidification.map (𝟙 emptySSet) (rigidification emptySSet) emptyRigidification).obj a)

end DwyerKanSanity

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory

namespace HT.Witnesses.AlgebraicTopology.SimplicialCategory.DwyerKan

/-- The codiscrete simplicial category on `α` (a type synonym carrying the enrichment). -/
def Codiscrete (α : Type) : Type := α

/-- Every mapping space of the codiscrete simplicial category is the point `𝟙_ SSet`. -/
instance codiscreteEnriched (α : Type) : EnrichedCategory SSet.{0} (Codiscrete α) where
  Hom _ _ := 𝟙_ SSet
  id _ := 𝟙 _
  comp _ _ _ := (λ_ _).hom
  id_comp _ _ := CartesianMonoidalCategory.toUnit_unique _ _
  comp_id _ _ := CartesianMonoidalCategory.toUnit_unique _ _
  assoc _ _ _ _ := CartesianMonoidalCategory.toUnit_unique _ _

/-- The simplicial functor `Codiscrete α → Codiscrete β` induced by a function `f : α → β`; it is
the identity of the point on every mapping space. -/
def codiscreteMap {α β : Type} (f : α → β) :
    EnrichedFunctor SSet.{0} (Codiscrete α) (Codiscrete β) where
  obj := f
  map _ _ := 𝟙 (𝟙_ SSet)
  map_id _ := CartesianMonoidalCategory.toUnit_unique _ _
  map_comp _ _ _ := CartesianMonoidalCategory.toUnit_unique _ _

/-- The homotopy category of a codiscrete simplicial category is codiscrete: any two parallel
morphisms agree, `π₀` of the point being a point. -/
theorem homotopyCategory_codiscrete_hom_subsingleton {α : Type}
    (a b : HomotopyCategory (Codiscrete α)) : Subsingleton (a ⟶ b) :=
  ⟨fun x y => by
    induction x using SSet.π₀.rec
    induction y using SSet.π₀.rec
    rfl⟩

/-- In the homotopy category of a codiscrete simplicial category any two objects are isomorphic. -/
def homotopyCategoryCodiscreteIso {α : Type} (a b : HomotopyCategory (Codiscrete α)) : a ≅ b where
  hom := SSet.π₀.mk (X := 𝟙_ SSet.{0}) PUnit.unit
  inv := SSet.π₀.mk (X := 𝟙_ SSet.{0}) PUnit.unit
  hom_inv_id := (homotopyCategory_codiscrete_hom_subsingleton _ _).elim _ _
  inv_hom_id := (homotopyCategory_codiscrete_hom_subsingleton _ _).elim _ _

/-- Identities are weak equivalences of simplicial sets. -/
theorem isWeakEquivalence_id (X : SSet.{0}) : SSet.IsWeakEquivalence (𝟙 X) := by
  intro K _
  refine ⟨fun g => ⟨g, ?_⟩, fun h h' hh => ?_⟩
  · rw [Category.id_comp]
    exact Relation.EqvGen.refl _
  · simpa only [Category.id_comp] using hh

/-- The inclusion `Bool → ℕ` (`false ↦ 0`, `true ↦ 1`) of the codiscrete simplicial category on two
objects into the codiscrete simplicial category on `ℕ` is a Dwyer–Kan equivalence: `π₀` is an
equivalence of contractible groupoids (essentially surjective although `2, 3, …` are not in the
image), and every map of mapping spaces is the identity of the point. -/
theorem boolToNat_isDwyerKanEquivalence :
    (codiscreteMap (α := Bool) (β := ℕ) Bool.toNat).IsDwyerKanEquivalence where
  essSurj := ⟨fun y => ⟨(false : Bool), ⟨homotopyCategoryCodiscreteIso _ y⟩⟩⟩
  isWeakEquivalence _ _ := isWeakEquivalence_id _

end HT.Witnesses.AlgebraicTopology.SimplicialCategory.DwyerKan

section
open CategoryTheory MonoidalCategory Simplicial Opposite SSet

namespace DwyerKanSanity

/-- A homotopy `f ≃ g` postcomposed with `k` is a homotopy `f ≫ k ≃ g ≫ k`. -/
noncomputable def homotopyPostcomp {X Y Y' : SSet.{u}} {f g : X ⟶ Y} (H : Homotopy f g)
    (k : Y ⟶ Y') : Homotopy (f ≫ k) (g ≫ k) :=
  RelativeMorphism.Homotopy.postcomp H (RelativeMorphism.botEquiv.symm k)
    (Subcomplex.isInitialBot.hom_ext _ _)

/-- Precomposition with `e` carries the equivalence relation generated by homotopy along. -/
theorem eqvGen_homotopy_precomp {X' X K : SSet.{u}} (e : X' ⟶ X) {a b : X ⟶ K}
    (h : Relation.EqvGen (fun a b : X ⟶ K ↦ Nonempty (Homotopy a b)) a b) :
    Relation.EqvGen (fun a b : X' ⟶ K ↦ Nonempty (Homotopy a b)) (e ≫ a) (e ≫ b) := by
  induction h with
  | rel a b hab => exact .rel _ _ ⟨homotopyPrecomp e hab.some⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- `min : Δ[1] ⊗ Δ[1] ⟶ Δ[1]`, vertex by vertex: the contraction of `Δ[1]` onto the vertex `0`. -/
def stdSimplexOneMin : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun x => stdSimplex.objMk
    ⟨fun i => min (stdSimplex.asOrderHom x.1 i) (stdSimplex.asOrderHom x.2 i),
      fun _ _ hij => min_le_min ((stdSimplex.asOrderHom x.1).monotone hij)
        ((stdSimplex.asOrderHom x.2).monotone hij)⟩
  naturality _ _ _ := rfl

/-- Weak equivalences of simplicial sets compose (the Kan-complex test, class by class). -/
theorem isWeakEquivalence_comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsWeakEquivalence f) (hg : IsWeakEquivalence g) : IsWeakEquivalence (f ≫ g) := by
  intro K _
  refine ⟨fun a => ?_, fun k k' hk => ?_⟩
  · obtain ⟨h, hh⟩ := (hf K).1 a
    obtain ⟨k, hk⟩ := (hg K).1 h
    refine ⟨k, ?_⟩
    rw [Category.assoc]
    exact .trans _ _ _ (eqvGen_homotopy_precomp f hk) hh
  · rw [Category.assoc, Category.assoc] at hk
    exact (hg K).2 _ _ ((hf K).2 _ _ hk)

/-- Dwyer–Kan equivalences compose. -/
theorem isDwyerKanEquivalence_comp {C D E : Type u} [EnrichedCategory SSet.{u} C]
    [EnrichedCategory SSet.{u} D] [EnrichedCategory SSet.{u} E] {F : EnrichedFunctor SSet.{u} C D}
    {G : EnrichedFunctor SSet.{u} D E} (hF : F.IsDwyerKanEquivalence)
    (hG : G.IsDwyerKanEquivalence) : (F.comp SSet.{u} G).IsDwyerKanEquivalence :=
  { essSurj := ⟨fun z => by
      have := hF.essSurj
      have := hG.essSurj
      obtain ⟨y, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage G.homotopyCategoryMap z
      obtain ⟨x, ⟨e'⟩⟩ := Functor.EssSurj.mem_essImage F.homotopyCategoryMap y
      exact ⟨x, ⟨G.homotopyCategoryMap.mapIso e' ≪≫ e⟩⟩⟩
    isWeakEquivalence := fun x y =>
      isWeakEquivalence_comp (hF.isWeakEquivalence x y) (hG.isWeakEquivalence _ _) }

/-- `C[g] ∘ C[f] = C[g ∘ f]`, in any rigidifications `R`, `S`, `T`. -/
theorem rigidification_map_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (R : Rigidification X) (S : Rigidification Y) (T : Rigidification Z) :
    (Rigidification.map f R S).comp SSet.{u} (Rigidification.map g S T) =
      Rigidification.map (f ≫ g) R T :=
  R.uniq _ _ fun n σ => by
    change EnrichedFunctor.comp SSet.{u} (EnrichedFunctor.comp SSet.{u} (R.unit.app n σ)
      (R.desc (f ≫ S.unit))) (Rigidification.map g S T) = _
    rw [R.fac]
    exact S.fac _ n (f.app n σ)

/-- Clause (ii)'s Kan-complex test at a homotopy equivalence: a map `f` with a homotopy inverse
`g` (`f ≫ g ≃ 𝟙`, `g ≫ f ≃ 𝟙`) is a weak equivalence; `g ≫ -` inverts `f ≫ -` on classes.
Catalogue: ht-def-dwyer-kan-equivalence. -/
theorem isWeakEquivalence_of_homotopyEquiv {X Y : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ X)
    (H : Homotopy (f ≫ g) (𝟙 X)) (H' : Homotopy (g ≫ f) (𝟙 Y)) : IsWeakEquivalence f := by
  intro K _
  have e : ∀ {Z : SSet.{u}} (s : Z ⟶ Z) (k : Z ⟶ K), Homotopy s (𝟙 Z) →
      Relation.EqvGen (fun a b : Z ⟶ K ↦ Nonempty (Homotopy a b)) (s ≫ k) k := by
    intro Z s k Hs
    have Hk := homotopyPostcomp Hs k
    rw [Category.id_comp] at Hk
    exact .rel _ _ ⟨Hk⟩
  refine ⟨fun a => ⟨g ≫ a, ?_⟩, fun h h' hh => ?_⟩
  · rw [← Category.assoc]
    exact e _ a H
  · have hg := eqvGen_homotopy_precomp g hh
    rw [← Category.assoc, ← Category.assoc] at hg
    exact .trans _ _ _ (.symm _ _ (e _ h H')) (.trans _ _ _ hg (e _ h' H'))

/-- Clause (ii)'s Kan-complex test at a map that is no isomorphism: the collapse `Δ[1] ⟶ Δ[0]` is
a weak equivalence, `Δ[1]` contracting onto its vertex `0` by `min`.
Catalogue: ht-def-dwyer-kan-equivalence. -/
theorem isWeakEquivalence_stdSimplex_one (p : (Δ[1] : SSet.{0}) ⟶ Δ[0]) :
    SSet.IsWeakEquivalence p := by
  have h₀ : ∀ (a : Fin 2) (b : Fin 1), min a 0 = (SimplexCategory.δ (1 : Fin 2)).toOrderHom b := by
    decide
  have h₁ : ∀ a : Fin 2, min a 1 = a := by decide
  refine isWeakEquivalence_of_homotopyEquiv p (stdSimplex.δ (1 : Fin 2)) ?_ ?_
  · exact
      { h := stdSimplexOneMin
        h₀ := by
          ext ⟨m⟩ x
          induction m using SimplexCategory.rec with | _ d => ?_
          exact SSet.stdSimplex.ext _ _ fun i => h₀ _ _
        h₁ := by
          ext ⟨m⟩ x
          induction m using SimplexCategory.rec with | _ d => ?_
          exact SSet.stdSimplex.ext _ _ fun i => h₁ _
        rel := by
          ext m ⟨⟨x, hx⟩, _⟩ : 5
          exact False.elim hx }
  · exact RelativeMorphism.Homotopy.ofEq
      (congrArg RelativeMorphism.botEquiv.symm (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- The choice of rigidifications does not matter: `f` is a categorical equivalence iff `C[f]`
is a Dwyer–Kan equivalence in one pair `R`, `S`.
Catalogue: ht-def-categorical-equivalence. -/
theorem isWeakCategoricalEquivalence_iff {X Y : SSet.{u}} (f : X ⟶ Y) (R : Rigidification X)
    (S : Rigidification Y) :
    IsWeakCategoricalEquivalence f ↔ (Rigidification.map f R S).IsDwyerKanEquivalence := by
  have key : ∀ (R R' : Rigidification X) (S S' : Rigidification Y),
      (Rigidification.map f R S).IsDwyerKanEquivalence →
        (Rigidification.map f R' S').IsDwyerKanEquivalence := by
    intro R R' S S' h
    have e : Rigidification.map f R' S' = (Rigidification.map (𝟙 X) R' R).comp SSet.{u}
        ((Rigidification.map f R S).comp SSet.{u} (Rigidification.map (𝟙 Y) S S')) := by
      rw [rigidification_map_comp, rigidification_map_comp, Category.comp_id, Category.id_comp]
    rw [e]
    exact isDwyerKanEquivalence_comp
      (isDwyerKanEquivalence_of_inverse _ _ (rigidification_map_id_comp R' R)
        (rigidification_map_id_comp R R'))
      (isDwyerKanEquivalence_comp h
        (isDwyerKanEquivalence_of_inverse _ _ (rigidification_map_id_comp S S')
          (rigidification_map_id_comp S' S)))
  exact ⟨key _ _ _ _, key _ _ _ _⟩

/-- In `π₀ sSet` there is no morphism from `Δ[0]` to the empty simplicial set: a vertex of the
mapping space would send the vertex of `Δ[0]` to a point of the empty set.
Catalogue: ht-def-homotopy-category-of-a-simplicial-category. -/
theorem homotopyCategory_sSet_isEmpty_hom :
    IsEmpty (ho (Δ[0] : SSet.{0}) ⟶ ho ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{1})) :=
  ⟨fun f => by
    induction f using SSet.π₀.rec with
    | mk x => exact PEmpty.elim (x.app (op ⦋0⦌) (𝟙 _) (stdSimplex.const 0 0 (op ⦋0⦌)))⟩

/-- There is a simplicial category whose homotopy category has two distinct parallel morphisms:
one object, mapping space the constant simplicial set on `Bool`, composition `xor`.
Catalogue: ht-def-homotopy-category-of-a-simplicial-category. -/
theorem homotopyCategory_exists_hom_ne :
    ∃ (C : Type) (_ : EnrichedCategory SSet.{0} C) (x y : C) (f g : ho x ⟶ ho y), f ≠ g := by
  let E : EnrichedCategory SSet.{0} PUnit.{1} :=
    { Hom _ _ := (Functor.const SimplexCategoryᵒᵖ).obj Bool
      id _ := { app _ := ↾fun _ => false }
      comp _ _ _ := { app _ := ↾fun p => xor p.1 p.2 }
      id_comp _ _ := by ext n x; exact Bool.false_xor x
      comp_id _ _ := by ext n x; exact Bool.xor_false x
      assoc _ _ _ _ := by ext n x; exact Bool.xor_assoc _ _ _ }
  refine ⟨PUnit.{1}, E, PUnit.unit, PUnit.unit,
    SSet.π₀.mk (X := (Functor.const SimplexCategoryᵒᵖ).obj Bool) false,
    SSet.π₀.mk (X := (Functor.const SimplexCategoryᵒᵖ).obj Bool) true, fun h => ?_⟩
  have := congrArg (SSet.π₀.lift (X := (Functor.const SimplexCategoryᵒᵖ).obj Bool) id
    (fun _ _ e => e.src_eq.symm.trans e.tgt_eq)) h
  exact Bool.noConfusion this

end DwyerKanSanity
end

section
open CategoryTheory MonoidalCategory Simplicial Opposite SSet

namespace DwyerKanSanity

/-- The constant map at the vertex `1` of `Δ[1]`, the unit of `min`. -/
def stdSimplexOneTop : 𝟙_ SSet.{0} ⟶ Δ[1] where
  app m := ↾fun _ => stdSimplex.const 1 1 m
  naturality _ _ _ := rfl

/-- A one-element type, carrying the simplicial category `minSimplicial`. -/
def MinCat : Type := PUnit

/-- The simplicial category with one object whose mapping space is `Δ[1]`, composed by `min`,
with the vertex `1` as identity. -/
instance minSimplicial : EnrichedCategory SSet.{0} MinCat where
  Hom _ _ := Δ[1]
  id _ := stdSimplexOneTop
  comp _ _ _ := stdSimplexOneMin
  id_comp _ _ := by
    ext ⟨m⟩ x
    induction m using SimplexCategory.rec with | _ d => ?_
    exact SSet.stdSimplex.ext _ _ fun i => min_eq_right (Fin.le_last _)
  comp_id _ _ := by
    ext ⟨m⟩ x
    induction m using SimplexCategory.rec with | _ d => ?_
    exact SSet.stdSimplex.ext _ _ fun i => min_eq_left (Fin.le_last _)
  assoc _ _ _ _ := by
    ext ⟨m⟩ x
    induction m using SimplexCategory.rec with | _ d => ?_
    exact SSet.stdSimplex.ext _ _ fun i => min_assoc _ _ _

/-- The simplicial functor collapsing `MinCat` onto the one-object simplicial category whose
mapping space is the point. -/
def minCollapse : EnrichedFunctor SSet.{0} MinCat PUnit.{1} where
  obj _ := PUnit.unit
  map _ _ := CartesianMonoidalCategory.toUnit _
  map_id _ := CartesianMonoidalCategory.toUnit_unique _ _
  map_comp _ _ _ := CartesianMonoidalCategory.toUnit_unique _ _

/-- The collapse of `Δ[1]` onto the monoidal unit of `sSet` is a weak equivalence. -/
theorem isWeakEquivalence_toUnit_stdSimplex_one :
    IsWeakEquivalence (CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{0})) := by
  let e : (Δ[0] : SSet.{0}) ≅ 𝟙_ SSet :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  have h : CartesianMonoidalCategory.toUnit (Δ[1] : SSet.{0}) =
      stdSimplex.isTerminalObj₀.from _ ≫ e.hom := CartesianMonoidalCategory.toUnit_unique _ _
  rw [h]
  exact isWeakEquivalence_comp (isWeakEquivalence_stdSimplex_one _) (isWeakEquivalence_of_isIso _)

/-- A Dwyer–Kan equivalence between simplicial categories with different mapping spaces: the
collapse of the one-object simplicial category with mapping space `Δ[1]` onto the point. Clause
(ii) holds because `Δ[1] ⟶ 𝟙_` is a weak equivalence. -/
theorem minCollapse_isDwyerKanEquivalence : minCollapse.IsDwyerKanEquivalence where
  essSurj := ⟨fun _ => ⟨(PUnit.unit : MinCat), ⟨Iso.refl _⟩⟩⟩
  isWeakEquivalence _ _ := isWeakEquivalence_toUnit_stdSimplex_one

/-- The map `Δ[1] ⟶ 𝟙_` of mapping spaces induced by `minCollapse` is not an isomorphism: it
sends the two vertices of `Δ[1]` to one point. -/
theorem not_isIso_minCollapse_map (x y : MinCat) : ¬ IsIso (minCollapse.map x y) := by
  intro h
  have key : ∀ a : (Δ[1] : SSet.{0}) _⦋0⦌,
      (inv (minCollapse.map x y)).app _ ((minCollapse.map x y).app _ a) = a := fun a =>
    congrArg (fun g : (Δ[1] : SSet.{0}) ⟶ Δ[1] => g.app (op ⦋0⦌) a)
      (IsIso.hom_inv_id (minCollapse.map x y))
  have h01 : stdSimplex.const 1 0 (op ⦋0⦌) =
      (stdSimplex.const 1 1 (op ⦋0⦌) : (Δ[1] : SSet.{0}) _⦋0⦌) :=
    (key _).symm.trans ((congrArg ((inv (minCollapse.map x y)).app (op ⦋0⦌))
      (Subsingleton.elim (α := PUnit) _ _)).trans (key _))
  exact absurd (congrArg stdSimplex.obj₀Equiv h01) (by decide)

/-- Being a Dwyer–Kan equivalence does not force isomorphisms of mapping spaces: some Dwyer–Kan
equivalence has a map of mapping spaces that is not an isomorphism.
Catalogue: ht-def-dwyer-kan-equivalence. -/
theorem exists_isDwyerKanEquivalence_not_isIso :
    ∃ (C D : Type) (_ : EnrichedCategory SSet.{0} C) (_ : EnrichedCategory SSet.{0} D)
      (F : EnrichedFunctor SSet.{0} C D), F.IsDwyerKanEquivalence ∧ ∃ x y, ¬ IsIso (F.map x y) :=
  ⟨MinCat, PUnit, minSimplicial, pointSimplicial, minCollapse, minCollapse_isDwyerKanEquivalence,
    PUnit.unit, PUnit.unit, not_isIso_minCollapse_map _ _⟩

/-- The lax monoidal structure of `π₀` sends the components of `x` and of `y` to the component of
the vertex `(x, y)` of the product. -/
theorem π₀Functor_μ_mk {X Y : SSet.{u}} (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    Functor.LaxMonoidal.μ π₀Functor X Y (π₀.mk x, π₀.mk y) = π₀.mk (X := X ⊗ Y) (x, y) :=
  rfl

/-- The first projection takes the product of two components back to the first. -/
theorem mapπ₀_fst_π₀Functor_μ {X Y : SSet.{u}} (a : π₀ X) (b : π₀ Y) :
    mapπ₀ (CartesianMonoidalCategory.fst X Y) (Functor.LaxMonoidal.μ π₀Functor X Y (a, b)) = a := by
  induction a using π₀.rec; induction b using π₀.rec; rfl

/-- The second projection takes the product of two components back to the second. -/
theorem mapπ₀_snd_π₀Functor_μ {X Y : SSet.{u}} (a : π₀ X) (b : π₀ Y) :
    mapπ₀ (CartesianMonoidalCategory.snd X Y) (Functor.LaxMonoidal.μ π₀Functor X Y (a, b)) = b := by
  induction a using π₀.rec; induction b using π₀.rec; rfl

/-- `π₀` preserves binary products: its lax monoidal structure map is a bijection from
`π₀ X × π₀ Y` onto `π₀ (X ⊗ Y)`. -/
theorem π₀Functor_μ_bijective (X Y : SSet.{u}) :
    Function.Bijective (Functor.LaxMonoidal.μ π₀Functor X Y) := by
  refine ⟨fun ⟨a, b⟩ ⟨a', b'⟩ h => Prod.ext ?_ ?_, fun c => ?_⟩
  · exact (mapπ₀_fst_π₀Functor_μ a b).symm.trans
      ((congrArg (mapπ₀ (CartesianMonoidalCategory.fst X Y)) h).trans (mapπ₀_fst_π₀Functor_μ a' b'))
  · exact (mapπ₀_snd_π₀Functor_μ a b).symm.trans
      ((congrArg (mapπ₀ (CartesianMonoidalCategory.snd X Y)) h).trans (mapπ₀_snd_π₀Functor_μ a' b'))
  · induction c using π₀.rec with
    | mk z => exact ⟨(π₀.mk (z : X _⦋0⦌ × Y _⦋0⦌).1, π₀.mk (z : X _⦋0⦌ × Y _⦋0⦌).2), rfl⟩

/-- `Δ[1]` has exactly one path component. -/
theorem subsingleton_π₀_stdSimplex_one : Subsingleton (π₀ (Δ[1] : SSet.{0})) := by
  have h : ∀ v : (Δ[1] : SSet.{0}) _⦋0⦌, π₀.mk v = π₀.mk (stdSimplex.const 1 0 (op ⦋0⦌)) := by
    intro v
    rw [← stdSimplex.obj₀Equiv.symm_apply_apply v]
    generalize stdSimplex.obj₀Equiv v = i
    fin_cases i
    · rfl
    · exact (π₀.sound (Edge.mk (stdSimplex.edge 1 0 1 (by decide))
        (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
        (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl))).symm
  refine ⟨fun a b => ?_⟩
  induction a using π₀.rec with | mk v => ?_
  induction b using π₀.rec with | mk w => ?_
  exact (h v).trans (h w).symm

/-- A map `Δ[0] ⟶ Δ[1]` is one of the two vertices. -/
theorem eq_δ_of_hom_stdSimplex_zero_one (f : (Δ[0] : SSet.{0}) ⟶ Δ[1]) :
    f = stdSimplex.δ (1 : Fin 2) ∨ f = stdSimplex.δ (0 : Fin 2) := by
  have hf : f = SSet.const (yonedaEquiv f) := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [hf, stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const,
    ← stdSimplex.obj₀Equiv.symm_apply_apply (yonedaEquiv f)]
  generalize stdSimplex.obj₀Equiv (yonedaEquiv f) = i
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- In `π₀ sSet` all morphisms from `Δ[0]` to `Δ[1]` agree: the vertices of the mapping space are
the two vertices of `Δ[1]`, and they lie in one path component. The category of simplicial sets
itself has two such maps.
Catalogue: ht-def-homotopy-category-of-a-simplicial-category. -/
theorem homotopyCategory_sSet_hom_subsingleton :
    Subsingleton (ho (Δ[0] : SSet.{0}) ⟶ ho (Δ[1] : SSet.{0})) := by
  have h : ∀ f : (Δ[0] : SSet.{0}) ⟶ Δ[1],
      toπ₀SSet f = toπ₀SSet (stdSimplex.δ (0 : Fin 2)) := by
    intro f
    rcases eq_δ_of_hom_stdSimplex_zero_one f with rfl | rfl
    · exact homotopyCategory_sSet_vertices_eq
    · rfl
  refine ⟨fun a b => ?_⟩
  induction a using π₀.rec with | mk x => ?_
  induction b using π₀.rec with | mk y => ?_
  obtain ⟨f, rfl⟩ := (homEquiv' (Δ[0] : SSet.{0}) Δ[1]).surjective x
  obtain ⟨g, rfl⟩ := (homEquiv' (Δ[0] : SSet.{0}) Δ[1]).surjective y
  exact (h f).trans (h g).symm

/-- `π₀ F` acts as `F` on objects. -/
theorem homotopyCategoryMap_obj {C D : Type u} [EnrichedCategory SSet.{v} C]
    [EnrichedCategory SSet.{v} D] (F : EnrichedFunctor SSet.{v} C D) (X : C) :
    F.homotopyCategoryMap.obj (ho X) = ho (F.obj X) :=
  rfl

/-- `π₀ F` sends the class of a vertex `f` of `Map(X, Y)` to the class of its image under `F`. -/
theorem homotopyCategoryMap_map_homMk {C D : Type u} [EnrichedCategory SSet.{v} C]
    [EnrichedCategory SSet.{v} D] (F : EnrichedFunctor SSet.{v} C D) {X Y : C}
    (f : (X ⟶[SSet.{v}] Y) _⦋0⦌) :
    F.homotopyCategoryMap.map (homMk f) = homMk ((F.map X Y).app _ f) :=
  rfl

/-- `π₀` of the collapse `minCollapse` is faithful: the two vertices of the mapping space `Δ[1]`
are one morphism of the homotopy category, although the collapse identifies them. -/
theorem minCollapse_homotopyCategoryMap_faithful : minCollapse.homotopyCategoryMap.Faithful :=
  ⟨fun {_ _} f g _ => subsingleton_π₀_stdSimplex_one.elim f g⟩

/-- `π₀` of the collapse of the discrete simplicial category on `Bool` is not full: the empty
mapping space from `true` to `false` has no component to hit the identity of the point. -/
theorem not_full_boolToPoint_homotopyCategoryMap : ¬ boolToPoint.homotopyCategoryMap.Full := by
  intro h
  obtain ⟨f, -⟩ := h.map_surjective (X := ho true) (Y := ho false) (𝟙 (ho PUnit.unit))
  induction f using π₀.rec with
  | mk x => exact Bool.noConfusion x.down

end DwyerKanSanity
end

section
open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory SSet

namespace DwyerKanSanity

/-- The two objects `false` and `true` of the simplicial category `arrowSimplicial X`. -/
def ArrowCat (_ : SSet.{0}) : Type := Bool

/-- The mapping spaces of `arrowSimplicial X`: `X` from `false` to `true`, nothing back, and
the point from an object to itself. -/
def arrowHom (X : SSet.{0}) (a b : Bool) : SSet.{0} :=
  match a, b with
  | false, true => X
  | true, false => emptySSet
  | false, false => 𝟙_ SSet
  | true, true => 𝟙_ SSet

/-- The compositions of `arrowSimplicial X`: unit maps, or maps out of or into the point. -/
def arrowComp (X : SSet.{0}) (a b c : Bool) : arrowHom X a b ⊗ arrowHom X b c ⟶ arrowHom X a c :=
  match a, b, c with
  | false, false, false => (λ_ _).hom
  | false, false, true => (λ_ _).hom
  | false, true, false => CartesianMonoidalCategory.toUnit _
  | false, true, true => (ρ_ _).hom
  | true, false, false => (ρ_ _).hom
  | true, false, true => CartesianMonoidalCategory.toUnit _
  | true, true, false => (λ_ _).hom
  | true, true, true => (λ_ _).hom

/-- The simplicial category with two objects and one non-trivial mapping space `X`, from `false`
to `true`. -/
instance arrowSimplicial (X : SSet.{0}) : EnrichedCategory SSet.{0} (ArrowCat X) where
  Hom a b := arrowHom X a b
  id a := match a with
    | false => 𝟙 _
    | true => 𝟙 _
  comp a b c := arrowComp X a b c
  id_comp a b := by
    cases a <;> cases b <;> ext k x <;> rfl
  comp_id a b := by
    cases a <;> cases b <;> ext k x <;> rfl
  assoc a b c d := by
    cases a <;> cases b <;> cases c <;> cases d <;> ext k x <;>
      first
        | rfl
        | (exact PEmpty.elim x.2.1)
        | (exact PEmpty.elim x.1)

/-- The simplicial functor between the two-object simplicial categories induced by a map of
their mapping spaces: the identity on objects, and `f` from `false` to `true`. -/
def arrowMap {X Y : SSet.{0}} (f : X ⟶ Y) : EnrichedFunctor SSet.{0} (ArrowCat X) (ArrowCat Y) where
  obj a := a
  map a b := match a, b with
    | false, true => f
    | true, false => 𝟙 _
    | false, false => 𝟙 _
    | true, true => 𝟙 _
  map_id a := by cases a <;> rfl
  map_comp a b c := by
    cases a <;> cases b <;> cases c <;> ext k x <;> rfl

/-- On the mapping space from `false` to `true`, `arrowMap f` is `f`. -/
theorem arrowMap_map_false_true {X Y : SSet.{0}} (f : X ⟶ Y) :
    (arrowMap f).map (false : ArrowCat X) (true : ArrowCat X) = f :=
  rfl

/-- `π₀` of `arrowMap f` is essentially surjective, whatever `f` is: it is the identity on
objects. -/
theorem arrowMap_homotopyCategoryMap_essSurj {X Y : SSet.{0}} (f : X ⟶ Y) :
    (arrowMap f).homotopyCategoryMap.EssSurj :=
  ⟨fun b => ⟨(b : ArrowCat X), ⟨Iso.refl _⟩⟩⟩

/-- If `f` is a bijection on path components, then `π₀` of `arrowMap f` is fully faithful:
every map of mapping spaces of `arrowMap f` is `f` or an identity. -/
theorem arrowMap_homotopyCategoryMap_map_bijective {X Y : SSet.{0}} (f : X ⟶ Y)
    (hf : Function.Bijective (mapπ₀ f)) (a b : HomotopyCategory (ArrowCat X)) :
    Function.Bijective ((arrowMap f).homotopyCategoryMap.map : (a ⟶ b) → _) := by
  have key : ∀ a b : ArrowCat X, Function.Bijective (mapπ₀ ((arrowMap f).map a b)) := by
    intro a b
    cases a <;> cases b
    · exact ⟨fun p q h => by induction p using π₀.rec; induction q using π₀.rec; exact h,
        fun p => ⟨p, by induction p using π₀.rec; rfl⟩⟩
    · exact hf
    · exact ⟨fun p q h => by induction p using π₀.rec; induction q using π₀.rec; exact h,
        fun p => ⟨p, by induction p using π₀.rec; rfl⟩⟩
    · exact ⟨fun p q h => by induction p using π₀.rec; induction q using π₀.rec; exact h,
        fun p => ⟨p, by induction p using π₀.rec; rfl⟩⟩
  exact key a b

/-- A weak equivalence in the sense of this library's homotopy colimits induces bijections on
homotopy classes of maps into Kan complexes. -/
theorem higherCat_isWeakEquivalence_of_isWeakEquivalence {X Y : SSet.{u}} {f : X ⟶ Y}
    (h : IsWeakEquivalence f) : HigherCat.IsWeakEquivalence f := by
  intro K _
  obtain ⟨h₁, h₂⟩ := h K
  constructor
  · intro c c' hc
    induction c using Quot.inductionOn with | _ a => ?_
    induction c' using Quot.inductionOn with | _ b => ?_
    exact Quot.eq.2 (h₂ a b (Quot.eq.1 hc))
  · intro c
    induction c using Quot.inductionOn with | _ g => ?_
    obtain ⟨k, hk⟩ := h₁ g
    exact ⟨HigherCat.HomotopyClass.mk k, Quot.eq.2 hk⟩

/-- The nerve of a group has exactly one path component. -/
theorem mapπ₀_toUnit_nerve_singleObj_bijective (G : Type) [Group G] :
    Function.Bijective
      (mapπ₀ (CartesianMonoidalCategory.toUnit (nerve (SingleObj G) : SSet.{0}))) := by
  refine ⟨fun c c' _ => ?_, fun c => ?_⟩
  · obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    obtain ⟨y, rfl⟩ := π₀.mk_surjective c'
    exact congrArg π₀.mk (nerveEquiv.injective (Subsingleton.elim _ _))
  · obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    exact ⟨π₀.mk (nerveEquiv.symm (SingleObj.star G)), rfl⟩

/-- The collapse of the nerve of a non-trivial group onto the point is not a weak
equivalence, although it is a bijection on path components. -/
theorem not_isWeakEquivalence_toUnit_nerve_singleObj (G : Type) [Group G] [Nontrivial G] :
    ¬ IsWeakEquivalence (CartesianMonoidalCategory.toUnit (nerve (SingleObj G) : SSet.{0})) :=
  fun h =>
    have : IsIso (HigherCat.discreteHomEquiv.symm fun _ => PUnit.unit :
        𝟙_ SSet.{0} ⟶ HigherCat.discrete.obj PUnit) :=
      ⟨⟨CartesianMonoidalCategory.toUnit _, CartesianMonoidalCategory.toUnit_unique _ _, by
        ext k x; rfl⟩⟩
    HigherCat.not_isWeakEquivalence_nerve_singleObj_to_discrete G (S := PUnit)
      (CartesianMonoidalCategory.toUnit _ ≫ HigherCat.discreteHomEquiv.symm fun _ => PUnit.unit)
      ((higherCat_isWeakEquivalence_of_isWeakEquivalence h).comp
        (HigherCat.isWeakEquivalence_of_isIso _))

/-- A simplicial functor that is an equivalence on homotopy categories and is not a Dwyer–Kan
equivalence: for a non-trivial group `G`, collapse the mapping space `BG` of the two-object
simplicial category `arrowSimplicial BG` to the point. On `π₀` the functor is essentially
surjective and fully faithful, since `BG` is connected, but `BG ⟶ ∗` is not a weak equivalence.
So clause (ii) asks for more than an equivalence of homotopy categories. -/
theorem arrowMap_toUnit_nerve_singleObj (G : Type) [Group G] [Nontrivial G] :
    (arrowMap (CartesianMonoidalCategory.toUnit
        (nerve (SingleObj G) : SSet.{0}))).homotopyCategoryMap.IsEquivalence ∧
      ¬ (arrowMap (CartesianMonoidalCategory.toUnit
        (nerve (SingleObj G) : SSet.{0}))).IsDwyerKanEquivalence := by
  refine ⟨?_, fun h => not_isWeakEquivalence_toUnit_nerve_singleObj G
    (h.isWeakEquivalence false true)⟩
  have hb := arrowMap_homotopyCategoryMap_map_bijective _
    (mapπ₀_toUnit_nerve_singleObj_bijective G)
  exact { faithful := ⟨fun {a b} _ _ h => (hb a b).1 h⟩
          full := ⟨fun {a b} g => (hb a b).2 g⟩
          essSurj := arrowMap_homotopyCategoryMap_essSurj _ }

/-- An equivalence of homotopy categories need not be a Dwyer–Kan equivalence: some simplicial
functor is essentially surjective and fully faithful on `π₀` while a map of its mapping spaces is
not a weak equivalence. -/
theorem exists_homotopyCategoryMap_isEquivalence_not_isDwyerKanEquivalence :
    ∃ (C D : Type) (_ : EnrichedCategory SSet.{0} C) (_ : EnrichedCategory SSet.{0} D)
      (F : EnrichedFunctor SSet.{0} C D),
      F.homotopyCategoryMap.IsEquivalence ∧ ¬ F.IsDwyerKanEquivalence :=
  ⟨_, _, _, _, _, arrowMap_toUnit_nerve_singleObj (Multiplicative ℤ)⟩

end DwyerKanSanity
end

section
open CategoryTheory MonoidalCategory Simplicial Opposite SSet

namespace DwyerKanSanity

/-- The definition in its form without a chosen rigidification: `f` is a categorical equivalence
exactly when `C[f]` is a Dwyer–Kan equivalence for every pair of rigidifications of its source
and target. -/
theorem isWeakCategoricalEquivalence_iff_forall {X Y : SSet.{u}} (f : X ⟶ Y) :
    IsWeakCategoricalEquivalence f ↔ ∀ (R : Rigidification X) (S : Rigidification Y),
      (Rigidification.map f R S).IsDwyerKanEquivalence :=
  ⟨fun h R S => (isWeakCategoricalEquivalence_iff f R S).1 h, fun h => h _ _⟩

/-- Isomorphisms of simplicial sets are categorical equivalences: `C[f⁻¹]` inverts `C[f]`. -/
theorem isWeakCategoricalEquivalence_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    IsWeakCategoricalEquivalence f := by
  have hid : ∀ {Z : SSet.{u}} (R : Rigidification Z),
      Rigidification.map (𝟙 Z) R R = EnrichedFunctor.id SSet.{u} R.carrier := fun R => by
    rw [← rigidification_map_id_comp R R, rigidification_map_comp, Category.comp_id]
  refine isDwyerKanEquivalence_of_inverse _ (Rigidification.map (inv f) _ _) ?_ ?_
  · rw [rigidification_map_comp, IsIso.hom_inv_id, hid]
  · rw [rigidification_map_comp, IsIso.inv_hom_id, hid]

/-- Categorical equivalences compose, as `C[f ≫ g] = C[g] ∘ C[f]`. -/
theorem isWeakCategoricalEquivalence_comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsWeakCategoricalEquivalence f) (hg : IsWeakCategoricalEquivalence g) :
    IsWeakCategoricalEquivalence (f ≫ g) := by
  have h := isDwyerKanEquivalence_comp hf hg
  rwa [rigidification_map_comp] at h

/-- No map `Δ[0] ⟶ Δ[1]` is a categorical equivalence: in `C[Δ¹]`, the thickening of `[1]`,
there is no morphism from the vertex `1` to the vertex `0`, so the two vertices are not
isomorphic in the homotopy category, while `C[Δ⁰]` has a single object. -/
theorem not_isWeakCategoricalEquivalence_stdSimplex_zero_one (f : (Δ[0] : SSet.{0}) ⟶ Δ[1]) :
    ¬ IsWeakCategoricalEquivalence f := by
  intro h
  have hdk := (isWeakCategoricalEquivalence_iff f (stdSimplexRigidification 0)
    (stdSimplexRigidification 1)).1 h
  have := hdk.essSurj
  let F := (Rigidification.map f (stdSimplexRigidification 0)
    (stdSimplexRigidification 1)).homotopyCategoryMap
  obtain ⟨a, ⟨e₀⟩⟩ := Functor.EssSurj.mem_essImage F
    (ho (SimplicialThickening.mk (ULift.up 0) : (stdSimplexRigidification.{0} 1).carrier))
  obtain ⟨b, ⟨e₁⟩⟩ := Functor.EssSurj.mem_essImage F
    (ho (SimplicialThickening.mk (ULift.up 1) : (stdSimplexRigidification.{0} 1).carrier))
  have hab : a = b := by
    obtain ⟨⟨a⟩⟩ := a
    obtain ⟨⟨b⟩⟩ := b
    rw [Subsingleton.elim (α := Fin 1) a b]
  subst hab
  have g := (e₁.symm ≪≫ e₀).hom
  induction g using SSet.π₀.rec with
  | mk x =>
    have p : SimplicialThickening.Path (ULift.up.{0} (1 : Fin 2)) (ULift.up (0 : Fin 2)) :=
      (show ComposableArrows (SimplicialThickening.Path (ULift.up.{0} (1 : Fin 2))
        (ULift.up (0 : Fin 2))) 0 from x).obj 0
    exact absurd (show (1 : Fin 2) ≤ 0 from p.le) (by decide)

/-- The collapse `Δ[1] ⟶ Δ[0]` is not a categorical equivalence, although it is a weak homotopy
equivalence (`isWeakEquivalence_stdSimplex_one`): `C[Δ¹]`, the thickening of `[1]`, has no
morphism from the vertex `1` to the vertex `0`, and this empty mapping space is sent to a
mapping space of `C[Δ⁰]`, which has a point. -/
theorem not_isWeakCategoricalEquivalence_stdSimplex_one_zero (p : (Δ[1] : SSet.{0}) ⟶ Δ[0]) :
    ¬ IsWeakCategoricalEquivalence p := by
  intro h
  have hdk := (isWeakCategoricalEquivalence_iff p (stdSimplexRigidification 1)
    (stdSimplexRigidification 0)).1 h
  let F := Rigidification.map p (stdSimplexRigidification 1) (stdSimplexRigidification 0)
  let a : (stdSimplexRigidification.{0} 1).carrier := SimplicialThickening.mk (ULift.up 1)
  let b : (stdSimplexRigidification.{0} 1).carrier := SimplicialThickening.mk (ULift.up 0)
  have hw := hdk.isWeakEquivalence a b
  obtain ⟨k, -⟩ := (hw emptySSet).1
    { app := fun n => ↾fun x => absurd
        (show (1 : Fin 2) ≤ 0 from ((show ComposableArrows (SimplicialThickening.Path
          (ULift.up.{0} (1 : Fin 2)) (ULift.up (0 : Fin 2))) n.unop.len from x).obj 0).le)
        (by decide)
      naturality := fun n m f => by
        ext x
        exact absurd
          (show (1 : Fin 2) ≤ 0 from ((show ComposableArrows (SimplicialThickening.Path
            (ULift.up.{0} (1 : Fin 2)) (ULift.up (0 : Fin 2))) n.unop.len from x).obj 0).le)
          (by decide) }
  let q : SimplicialThickening.Path (F.obj a).as (F.obj b).as :=
    { I := {(F.obj a).as, (F.obj b).as}
      left := Or.inl rfl
      right := Or.inr rfl
      left_le := fun c _ => le_of_eq (Subsingleton.elim (α := ULift (Fin 1)) _ _)
      le_right := fun c _ => le_of_eq (Subsingleton.elim (α := ULift (Fin 1)) _ _) }
  exact PEmpty.elim (k.app (op ⦋0⦌) (show ComposableArrows
    (SimplicialThickening.Path (F.obj a).as (F.obj b).as) 0 from ComposableArrows.mk₀ q))

end DwyerKanSanity
end

section
open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory SSet

namespace DwyerKanSanity

/-- The direction of the mapping objects of `G_* C`. Change of base along `π₀ : sSet ⥤ Set` of the
simplicial category with two objects `false`, `true` whose one non-trivial mapping space is the
point `Δ[0]`, from `false` to `true`, has a morphism from `false` to `true` and none from `true`
to `false`. -/
theorem changeOfBase_π₀_arrowCat_hom :
    Nonempty (EnrichedCategory.Hom (V := Type)
        (C := (EnrichedCat.changeOfBase SSet.π₀Functor.{0}).obj
          (EnrichedCat.of SSet.{0} (ArrowCat Δ[0]))) false true) ∧
      IsEmpty (EnrichedCategory.Hom (V := Type)
        (C := (EnrichedCat.changeOfBase SSet.π₀Functor.{0}).obj
          (EnrichedCat.of SSet.{0} (ArrowCat Δ[0]))) true false) :=
  ⟨⟨π₀.mk (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0)⟩,
    ⟨fun a => by induction a using π₀.rec with | _ x => exact PEmpty.elim x⟩⟩

end DwyerKanSanity
end

section
open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory SSet

namespace DwyerKanSanity

/-- The rigidification of the inner horn `Λ[2, 1]`: the simplicial category `[2]` with discrete
mapping spaces. -/
def hornRigidification : Rigidification (Λ[2, 1] : SSet.{0}) where
  carrier := HornRigid.Carrier
  unit := HornRigid.unit
  desc φ := HornRigid.desc φ
  fac φ n σ := HornRigid.unit_comp_desc φ n σ
  uniq φ F hF := HornRigid.desc_unique φ F hF

/-- A map between simplicial sets with at most one simplex in each degree, whose source has a
simplex wherever its target has one, is an isomorphism, hence a weak equivalence. -/
theorem isWeakEquivalence_of_subsingleton {A B : SSet.{u}} (f : A ⟶ B)
    (hA : ∀ n, Subsingleton (A.obj n)) (hB : ∀ n, Subsingleton (B.obj n))
    (hne : ∀ n, Nonempty (B.obj n) → Nonempty (A.obj n)) : IsWeakEquivalence f := by
  have : IsIso f := ⟨⟨{ app := fun n => ↾fun y => Classical.choice (hne n ⟨y⟩)
                        naturality := fun n m ψ => by
                          ext y
                          exact (hA m).elim _ _ },
    by ext n x; exact (hA n).elim _ _, by ext n y; exact (hB n).elim _ _⟩⟩
  exact isWeakEquivalence_of_isIso f

/-- A map `f` out of a simplicial set with at most one simplex in each degree is a weak
equivalence as soon as its target contracts onto its image: `𝟙 ≃ g ≫ f` for some `g`. -/
theorem isWeakEquivalence_of_contraction {A B : SSet.{u}} (f : A ⟶ B) (g : B ⟶ A)
    (hA : ∀ n, Subsingleton (A.obj n)) (H : Homotopy (𝟙 B) (g ≫ f)) : IsWeakEquivalence f := by
  have hfg : f ≫ g = 𝟙 A := by
    ext n x
    exact (hA n).elim _ _
  intro K _
  have e : ∀ k : B ⟶ K,
      Relation.EqvGen (fun a b : B ⟶ K ↦ Nonempty (Homotopy a b)) k (g ≫ f ≫ k) := fun k => by
    have Hk := homotopyPostcomp H k
    rw [Category.id_comp, Category.assoc] at Hk
    exact .rel _ _ ⟨Hk⟩
  refine ⟨fun a => ⟨g ≫ a, ?_⟩, fun h h' hh => ?_⟩
  · rw [← Category.assoc, hfg, Category.id_comp]
    exact .refl _
  · exact .trans _ _ _ (e h) (.trans _ _ _ (eqvGen_homotopy_precomp g hh) (.symm _ _ (e h')))
/-- The path `{0, 1, 2}` from `0` to `2` in `[2]`: the largest one. -/
def fullPath : (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{0} (Fin 3))) ⟶ ⟨⟨2⟩⟩ :=
  (⟨Set.univ, trivial, trivial, fun c _ => ULift.down_le.1 (Fin.zero_le c.down),
    fun c _ => ULift.down_le.1 (Fin.le_last c.down)⟩ :
    SimplicialThickening.Path (ULift.up.{0} (0 : Fin 3)) (ULift.up (2 : Fin 3)))

/-- The contraction of the mapping space from `0` to `2` of the thickening of `[2]` onto its
vertex `{0, 1, 2}`: a simplex of paths is kept where the parameter is `0` and replaced by the
largest path where it is `1`. -/
def thickTwoContraction :
    (sHom (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{0} (Fin 3))) ⟨⟨2⟩⟩ : SSet.{0}) ⊗ Δ[1] ⟶
      sHom (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{0} (Fin 3))) ⟨⟨2⟩⟩ where
  app n := ↾fun x =>
    (show ComposableArrows ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{0} (Fin 3))) ⟶ ⟨⟨2⟩⟩)
        n.unop.len from
      { obj := fun i => if stdSimplex.asOrderHom x.2 i = 0 then
          (show ComposableArrows ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{0} (Fin 3))) ⟶ ⟨⟨2⟩⟩)
            n.unop.len from x.1).obj i else fullPath
        map := fun {i j} φ => ⟨⟨⟨by
          by_cases hj : stdSimplex.asOrderHom x.2 j = 0
          · have hi : stdSimplex.asOrderHom x.2 i = 0 :=
              le_antisymm (hj ▸ (stdSimplex.asOrderHom x.2).monotone (leOfHom φ)) (Fin.zero_le _)
            rw [if_pos hi, if_pos hj]
            exact ((show ComposableArrows
              ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{0} (Fin 3))) ⟶ ⟨⟨2⟩⟩)
              n.unop.len from x.1).map φ).1.1.1
          · rw [if_neg hj]
            exact fun _ _ => trivial⟩⟩⟩
        map_id := fun _ => InducedCategory.hom_ext (Subsingleton.elim _ _)
        map_comp := fun _ _ => InducedCategory.hom_ext (Subsingleton.elim _ _) })
  naturality n m ψ := by
    ext x
    exact CategoryTheory.Functor.ext (fun _ => rfl)
      fun _ _ _ => InducedCategory.hom_ext (Subsingleton.elim _ _)
/-- Between two elements `a`, `b` of `[2]` with `b ≤ a + 1` there is at most one path. -/
theorem thickTwo_path_subsingleton (a b : ULift.{0} (Fin 3)) (hab : (b.down : ℕ) ≤ a.down + 1) :
    Subsingleton (SimplicialThickening.Path a b) := by
  have key : ∀ (p : SimplicialThickening.Path a b) (c : ULift.{0} (Fin 3)),
      c ∈ p.I ↔ c = a ∨ c = b := by
    intro p c
    refine ⟨fun hc => ?_, ?_⟩
    · have h1 : a.down ≤ c.down := ULift.down_le.2 (p.left_le c hc)
      have h2 : c.down ≤ b.down := ULift.down_le.2 (p.le_right c hc)
      rcases Nat.lt_or_ge (c.down : ℕ) (b.down : ℕ) with h | h
      · left; apply ULift.ext; ext; omega
      · right; apply ULift.ext; ext; omega
    · rintro (rfl | rfl)
      exacts [p.left, p.right]
  exact ⟨fun p q => SimplicialThickening.Path.ext (Set.ext fun c => by rw [key p, key q])⟩

/-- A map from a simplicial set with at most one simplex in each degree to the mapping space
from `i` to `j` of the thickening of `[2]`, for `j ≤ i + 1`, is a weak equivalence as soon as
the source has a simplex in each degree when `i ≤ j`: both are then a point, or both empty. -/
theorem isWeakEquivalence_thickTwo_of_le_succ (i j : Fin 3) {A : SSet.{0}}
    (f : A ⟶ sHom (⟨⟨i⟩⟩ : SimplicialThickening (ULift.{0} (Fin 3))) ⟨⟨j⟩⟩)
    (hij : (j : ℕ) ≤ i + 1) (hA : ∀ n, Subsingleton (A.obj n))
    (hne : i ≤ j → ∀ n, Nonempty (A.obj n)) : IsWeakEquivalence f := by
  have := thickTwo_path_subsingleton ⟨i⟩ ⟨j⟩ hij
  refine isWeakEquivalence_of_subsingleton f hA (fun n => ⟨fun _ _ => CategoryTheory.Functor.ext
    (fun _ => Subsingleton.elim (α := SimplicialThickening.Path (ULift.up.{0} i) ⟨j⟩) _ _)
    fun _ _ _ => InducedCategory.hom_ext (Subsingleton.elim _ _)⟩) fun n ⟨s⟩ => hne
      (ULift.down_le.2 (SimplicialThickening.Path.le (J := ULift.{0} (Fin 3))
        ((show ComposableArrows ((⟨⟨i⟩⟩ : SimplicialThickening (ULift.{0} (Fin 3))) ⟶ ⟨⟨j⟩⟩)
          n.unop.len from s).obj 0))) n

/-- The simplicial functor `C[Λ²₁] ⟶ C[Δ²]` induced by the inclusion of the inner horn, from the
discrete simplicial category `[2]` to the thickening of `[2]`. -/
noncomputable abbrev hornFunctor : EnrichedFunctor SSet.{0} HornRigid.Carrier.{0}
    (SimplicialThickening (ULift.{0} (Fin 3))) :=
  Rigidification.map (horn.{0} 2 1).ι hornRigidification (stdSimplexRigidification 2)

/-- `C[Λ²₁] ⟶ C[Δ²]` is the identity on objects. -/
theorem hornFunctor_obj (i : Fin 3) : hornFunctor.obj (HornRigid.Carrier.of i) = ⟨⟨i⟩⟩ := by
  fin_cases i <;> rfl
open FreeRigid in
/-- `C[Λ²₁] ⟶ C[Δ²]` sends the point of the mapping space from `0` to `2` to the path
`{0, 1, 2}`: the point is the composite of the points from `0` to `1` and from `1` to `2`, and
the composite of a path from `0` to `1` with one from `1` to `2` passes through `1`. -/
theorem hornFunctor_map_zero_two (n : SimplexCategoryᵒᵖ) (x : ULift.{0} (PLift ((0 : Fin 3) ≤ 2)))
    (i : Fin (n.unop.len + 1)) :
    (show ComposableArrows ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{0} (Fin 3))) ⟶ ⟨⟨2⟩⟩)
      n.unop.len from (hornFunctor.map (HornRigid.Carrier.of 0) (HornRigid.Carrier.of 2)).app n
        x).obj i = fullPath := by
  have hc : (hornFunctor.map (HornRigid.Carrier.of 0) (HornRigid.Carrier.of 2)).app n x =
      levMap hornFunctor n (HornRigid.homMk n (show (0 : Fin 3) ≤ 1 by decide)) ≫
        levMap hornFunctor n (HornRigid.homMk n (show (1 : Fin 3) ≤ 2 by decide)) := by
    rw [← levMap_comp]
    exact congrArg (levMap hornFunctor n (a := HornRigid.Carrier.of 0)
      (b := HornRigid.Carrier.of 2)) ((HornRigid.hom_subsingleton n _ _).elim _ _)
  rw [hc]
  refine SimplicialThickening.Path.ext (Set.ext fun c => iff_of_true ?_ trivial)
  obtain ⟨c⟩ := c
  fin_cases c
  · exact SimplicialThickening.Path.left _
  · exact Or.inl (SimplicialThickening.Path.right _)
  · exact SimplicialThickening.Path.right _
/-- On the mapping space from `0` to `2`, `C[Λ²₁] ⟶ C[Δ²]` is a weak equivalence from a point to
a simplicial set that contracts onto the image of the point. -/
theorem isWeakEquivalence_hornFunctor_map_zero_two :
    IsWeakEquivalence (hornFunctor.map (HornRigid.Carrier.of 0) (HornRigid.Carrier.of 2)) := by
  let g : sHom (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{0} (Fin 3))) ⟨⟨2⟩⟩ ⟶
      (HornRigid.Carrier.of.{0} 0 ⟶[SSet.{0}] HornRigid.Carrier.of 2) :=
    { app := fun _ => ↾fun _ => (⟨⟨by decide⟩⟩ : ULift.{0} (PLift ((0 : Fin 3) ≤ 2)))
      naturality := fun _ _ _ => rfl }
  refine isWeakEquivalence_of_contraction _ g (fun n => HornRigid.hom_subsingleton n _ _) ?_
  exact
    { h := thickTwoContraction
      h₀ := by
        ext ⟨m⟩ x
        induction m using SimplexCategory.rec with | _ d => ?_
        exact CategoryTheory.Functor.ext (fun _ => rfl)
          fun _ _ _ => InducedCategory.hom_ext (Subsingleton.elim _ _)
      h₁ := by
        ext ⟨m⟩ x
        induction m using SimplexCategory.rec with | _ d => ?_
        exact CategoryTheory.Functor.ext
          (fun i => (hornFunctor_map_zero_two (op ⦋d⦌) ⟨⟨by decide⟩⟩ i).symm)
          fun _ _ _ => InducedCategory.hom_ext (Subsingleton.elim _ _)
      rel := by
        ext m ⟨⟨x, hx⟩, _⟩ : 5
        exact False.elim hx }

/-- `C[Λ²₁] ⟶ C[Δ²]` is a Dwyer–Kan equivalence: it is bijective on objects, and on mapping
spaces it is a map between points, between empty simplicial sets, or the inclusion of a point
in the contractible mapping space from `0` to `2`. -/
theorem isDwyerKanEquivalence_hornFunctor : hornFunctor.IsDwyerKanEquivalence where
  essSurj := ⟨fun y => ⟨ho (HornRigid.Carrier.of
    (show SimplicialThickening (ULift.{0} (Fin 3)) from y).as.down), ⟨eqToIso (hornFunctor_obj _)⟩⟩⟩
  isWeakEquivalence a b := by
    have key : ∀ i j : Fin 3, IsWeakEquivalence
        (hornFunctor.map (HornRigid.Carrier.of i) (HornRigid.Carrier.of j)) := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        first
        | exact isWeakEquivalence_hornFunctor_map_zero_two
        | exact isWeakEquivalence_thickTwo_of_le_succ _ _ _ (by decide)
            (fun n => HornRigid.hom_subsingleton n _ _) (fun h n => ⟨⟨⟨h⟩⟩⟩)
    exact key a.idx b.idx

/-- The inclusion of the inner horn `Λ[2, 1] ⟶ Δ[2]` is a categorical equivalence. -/
theorem isWeakCategoricalEquivalence_horn_ι :
    IsWeakCategoricalEquivalence (horn.{0} 2 1).ι :=
  (isWeakCategoricalEquivalence_iff _ hornRigidification (stdSimplexRigidification 2)).2
    isDwyerKanEquivalence_hornFunctor
/-- The inclusion `Λ[2, 1] ⟶ Δ[2]` is not an isomorphism: the `2`-simplex of `Δ[2]` does not lie
in the horn. -/
theorem not_isIso_horn_ι : ¬ IsIso (horn.{0} 2 1).ι := fun h => by
  have hy := congrArg (fun f : (Δ[2] : SSet.{0}) ⟶ Δ[2] =>
    f.app (op ⦋2⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))) (IsIso.inv_hom_id (horn.{0} 2 1).ι)
  exact objEquiv_symm_notMem_horn_of_isIso (1 : Fin 3) (𝟙 ⦋2⦌)
    (hy ▸ ((inv (horn.{0} 2 1).ι).app (op ⦋2⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))).property)

/-- On the mapping space from `0` to `2`, `C[Λ²₁] ⟶ C[Δ²]` is not an isomorphism: the path
`{0, 2}`, a vertex of the target, is not in its image. -/
theorem not_isIso_hornFunctor_map_zero_two :
    ¬ IsIso (hornFunctor.map (HornRigid.Carrier.of 0) (HornRigid.Carrier.of 2)) := fun h => by
  let p : (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{0} (Fin 3))) ⟶ ⟨⟨2⟩⟩ :=
    (⟨{⟨0⟩, ⟨2⟩}, Or.inl rfl, Or.inr rfl,
      fun c _ => ULift.down_le.1 (Fin.zero_le c.down),
      fun c _ => ULift.down_le.1 (Fin.le_last c.down)⟩ :
      SimplicialThickening.Path (ULift.up.{0} (0 : Fin 3)) (ULift.up (2 : Fin 3)))
  let y : (sHom (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{0} (Fin 3))) ⟨⟨2⟩⟩ : SSet.{0}).obj (op ⦋0⦌) :=
    (Functor.const (Fin 1)).obj p
  have hy := congrArg (fun f : sHom (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{0} (Fin 3))) ⟨⟨2⟩⟩ ⟶
      sHom (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{0} (Fin 3))) ⟨⟨2⟩⟩ => f.app (op ⦋0⦌) y)
    (IsIso.inv_hom_id (hornFunctor.map (HornRigid.Carrier.of 0) (HornRigid.Carrier.of 2)))
  have h1 := hornFunctor_map_zero_two (op ⦋0⦌)
    ((inv (hornFunctor.map (HornRigid.Carrier.of 0) (HornRigid.Carrier.of 2))).app (op ⦋0⦌) y) 0
  have h2 : p = fullPath := (congrArg (fun s : ComposableArrows
    ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{0} (Fin 3))) ⟶ ⟨⟨2⟩⟩) 0 => s.obj 0) hy).symm.trans h1
  have h3 : (⟨1⟩ : ULift.{0} (Fin 3)) ∈ SimplicialThickening.Path.I p := by
    rw [h2]
    exact trivial
  rcases h3 with h3 | h3
  · exact absurd (congrArg (fun c : ULift.{0} (Fin 3) => c.down) h3) (by decide)
  · exact absurd (congrArg (fun c : ULift.{0} (Fin 3) => c.down) h3) (by decide)

/-- A categorical equivalence need not be an isomorphism, and its rigidification need not be an
isomorphism on mapping spaces: the inclusion of the inner horn `Λ[2, 1]` in `Δ[2]` is a
categorical equivalence, and `C[Λ²₁] ⟶ C[Δ²]` maps the point from `0` to `2` into the interval
of paths from `0` to `2`. -/
theorem exists_isWeakCategoricalEquivalence_not_isIso_map :
    ∃ (X Y : SSet.{0}) (f : X ⟶ Y) (R : Rigidification X) (S : Rigidification Y)
      (a b : R.carrier), IsWeakCategoricalEquivalence f ∧ ¬ IsIso f ∧
        ¬ IsIso ((Rigidification.map f R S).map a b) :=
  ⟨_, _, (horn.{0} 2 1).ι, hornRigidification, stdSimplexRigidification 2,
    HornRigid.Carrier.of 0, HornRigid.Carrier.of 2, isWeakCategoricalEquivalence_horn_ι,
    not_isIso_horn_ι, not_isIso_hornFunctor_map_zero_two⟩

end DwyerKanSanity
end
