import Canon.InfinityCat.CatInfty
import Canon.InfinityCat.SimplicialSubcategory
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Tests of simplicial subcategories

A simplicial category is a simplicial subcategory of itself, the ∞-categories with the cores of
their complexes of maps are one of simplicial sets, and so is a single object with its identity
alone; a family of members without the identity, or without a composite, is none.
-/

namespace InfinityCat

namespace SimplicialSubcategoryTests

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

variable (C : Type u) [Category.{v} C] [SimplicialCategory C]

/-- A simplicial category as a simplicial subcategory of itself. -/
def everything : SimplicialSubcategory C C where
  obj := id
  hom _ _ := ⊤
  id_mem _ := trivial
  comp_mem _ _ := trivial

/-- In the whole of `C` every map is a map of the subcategory, and each of them once. -/
theorem everything_maps_bijective (x y : C) :
    Function.Bijective
      (fun f : @Quiver.Hom (everything C).Obj _ x y => (f.1 : x ⟶ y)) :=
  ⟨fun _ _ h => Subtype.ext h, fun f => ⟨⟨f, trivial⟩, rfl⟩⟩

/-- The full subcategory on a set of objects. -/
def fullOn (s : Set C) : SimplicialSubcategory C s where
  obj := Subtype.val
  hom _ _ := ⊤
  id_mem _ := trivial
  comp_mem _ _ := trivial

/-- A set of objects gives the usual full subcategory: exactly these objects, each once, and
all maps and higher simplices between them. -/
theorem fullOn_spec (s : Set C) :
    Set.range (fullOn C s).obj = s ∧ Function.Injective (fullOn C s).obj ∧
      ∀ x y : (fullOn C s).Obj, IsIso ((fullOn C s).inclusion.map x y) :=
  ⟨Subtype.range_val, Subtype.val_injective,
    fun x y => (Subcomplex.topIso (sHom x.1 y.1)).isIso_hom⟩

variable {C} {O : Type u} (P : SimplicialSubcategory C O)

/-- The maps are the maps whose vertices are members. -/
theorem exists_map_iff (x y : O) (g : P.obj x ⟶ P.obj y) :
    (∃ f : @Quiver.Hom P.Obj _ x y, f.1 = g) ↔
      homEquiv' _ _ g ∈ (P.hom x y).obj (op ⦋0⦌) :=
  ⟨fun ⟨f, h⟩ => h ▸ f.2, fun h => ⟨⟨g, h⟩, rfl⟩⟩

/-- Identities and composites are those of `C`. -/
theorem val_id_comp {x y z : P.Obj} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).1 = f.1 ≫ g.1 ∧ (𝟙 x : x ⟶ x).1 = 𝟙 (P.obj x) :=
  ⟨rfl, rfl⟩

/-- The functor to `C` is injective on mapping objects. -/
theorem mono_inclusion_map (x y : P.Obj) : Mono (P.inclusion.map x y) :=
  inferInstanceAs (Mono (P.hom x y).ι)

/-- The ∞-categories with the cores of their complexes of maps, in all simplicial sets. -/
noncomputable def catSubcategory : SimplicialSubcategory SSet.{u} CatObj.{u} where
  obj X := X.carrier
  hom X Y := CatObj.mappingSpace X Y
  id_mem _ := CatObj.homEquiv'_mem_core _
  comp_mem {X Y Z _ a b} ha hb :=
    CatObj.range_tensorHom_comp_le_core X.carrier Y.carrier Z.carrier _ ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩

/-- The subcategory of ∞-categories has the mapping spaces of `Cat_∞`. -/
theorem catSubcategory_sHom (X Y : CatObj.{u}) :
    sHom (C := (catSubcategory.{u}).Obj) X Y = sHom (C := CatObj.{u}) X Y :=
  rfl

/-- One simplicial set with its identity as only map. -/
noncomputable def identityOnly (A : SSet.{u}) (O : Type u) : SimplicialSubcategory SSet.{u} O where
  obj _ := A
  hom _ _ := fullSubcomplex (sHom A A) {homEquiv' A A (𝟙 A)}
  id_mem _ := (vertex_mem_fullSubcomplex_iff _).2 rfl
  comp_mem {_ _ _ d a b} ha hb v := by
    have h := NatTrans.naturality_apply (sHomComp A A A) v.op
      (show (sHom A A ⊗ sHom A A : SSet.{u}).obj d from (a, b))
    refine h.symm.trans ?_
    change (sHomComp A A A).app (op ⦋0⦌) ((sHom A A).map v.op a, (sHom A A).map v.op b) = _
    rw [Set.mem_singleton_iff.1 (ha v), Set.mem_singleton_iff.1 (hb v),
      ← CoherentNerve.homEquiv'_comp, Category.comp_id]

/-- A subcategory may omit maps between its objects. -/
theorem exists_omitting_map :
    ∃ (P : SimplicialSubcategory SSet.{0} PUnit.{1}) (f : P.obj ⟨⟩ ⟶ P.obj ⟨⟩),
      homEquiv' _ _ f ∉ (P.hom ⟨⟩ ⟨⟩).obj (op ⦋0⦌) := by
  refine ⟨identityOnly (nerve (Fin 2)) _, SSet.const (nerveEquiv.symm 0), fun h => ?_⟩
  have h' : (SSet.const (nerveEquiv.symm 0) : nerve (Fin 2) ⟶ nerve (Fin 2)) = 𝟙 _ :=
    (homEquiv' _ _).injective ((vertex_mem_fullSubcomplex_iff _).1 h)
  exact absurd (nerveEquiv.symm.injective
    (congrArg (fun g : nerve (Fin 2) ⟶ nerve (Fin 2) =>
      g.app (op ⦋0⦌) (nerveEquiv.symm 1)) h')) (by decide)

/-- Two objects may lie over one object. -/
theorem exists_repeated_object :
    ∃ P : SimplicialSubcategory SSet.{0} Bool, P.obj false = P.obj true :=
  ⟨identityOnly (Δ[0] : SSet.{0}) Bool, rfl⟩

/-- Members without the identity are no subcategory. -/
theorem not_exists_hom_bot (x : O) : P.hom x x ≠ ⊥ := fun h => by
  have := P.id_mem x
  rw [h] at this
  exact this

/-- Vertices that are not closed under composition are no subcategory: an endomap that is a
member has its square as a member. -/
theorem sq_mem {x : O} (f : P.obj x ⟶ P.obj x)
    (hf : homEquiv' _ _ f ∈ (P.hom x x).obj (op ⦋0⦌)) :
    homEquiv' _ _ (f ≫ f) ∈ (P.hom x x).obj (op ⦋0⦌) := by
  rw [CoherentNerve.homEquiv'_comp]
  exact P.comp_mem hf hf

/-- Composing with a map that is a member carries members of every dimension to members. -/
theorem eHomWhiskerLeft_mem {x y z : O} (g : P.obj y ⟶ P.obj z)
    (hg : homEquiv' _ _ g ∈ (P.hom y z).obj (op ⦋0⦌)) {d : SimplexCategoryᵒᵖ}
    {a : (sHom (P.obj x) (P.obj y)).obj d} (ha : a ∈ (P.hom x y).obj d) :
    (eHomWhiskerLeft SSet (P.obj x) g).app d a ∈ (P.hom x z).obj d := by
  have h := NatTrans.naturality_apply (eHomEquiv SSet g) (d.unop.const ⦋0⦌ 0).op PUnit.unit
  have h' : (eHomEquiv SSet g).app d PUnit.unit ∈ (P.hom y z).obj d := by
    refine Eq.mpr (congrArg (· ∈ (P.hom y z).obj d) h) ?_
    exact (P.hom y z).map _ hg
  exact P.comp_mem ha h'

end SimplicialSubcategoryTests

end InfinityCat
