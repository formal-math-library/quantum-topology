import Canon.InfinityCat.PrL
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory

/-!
# The infinity-category of infinity-categories

Infinity-categories of one universe are the objects of a simplicial category: the mapping object
from `C` to `D` is the core of the infinity-category of maps from `C` to `D`.  Its homotopy
coherent nerve is the infinity-category of infinity-categories.  For the universe `w + 1` and
smallness relative to `w` it is the infinity-category of large infinity-categories.

## Main definitions

* `InfinityCat.CatInfty`: the infinity-category of infinity-categories.
* `InfinityCat.CatInfty.obj`: the infinity-category that a vertex of `CatInfty` is.
* `InfinityCat.CatInfty.functor`: the functor that an edge of `CatInfty` is.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

namespace InfinityCat

/-- The objects of the simplicial category of infinity-categories: the quasicategories of the
universe `u`.  It is not an abbreviation of `SSet.QCat`, whose simplicial structure has all the
simplices of the infinity-categories of maps. -/
def CatObj : Type (u + 1) :=
  SSet.QCat.{u}

namespace CatObj

/-- The quasicategory that an object is. -/
abbrev toQCat (X : CatObj.{u}) : SSet.QCat.{u} :=
  X

/-- The underlying simplicial set of an object. -/
abbrev carrier (X : CatObj.{u}) : SSet.{u} :=
  X.toQCat.obj

instance (X : CatObj.{u}) : X.carrier.Quasicategory :=
  X.toQCat.property

variable (X Y Z : CatObj.{u})

/-- The mapping space of two infinity-categories: the core of the infinity-category of maps. -/
noncomputable def mappingSpace : (sHom X.carrier Y.carrier).Subcomplex :=
  core (sHom X.carrier Y.carrier)

variable {X Y Z}

/-- Every map is a vertex of the core of the infinity-category of maps. -/
theorem homEquiv'_mem_core {A B : SSet.{u}} (f : A ⟶ B) :
    homEquiv' A B f ∈ (core (sHom A B)).obj (op ⦋0⦌) := fun e => by
  have he : e = SimplexCategory.σ 0 := Subsingleton.elim _ _
  subst he
  exact isInvertibleEdge_of_edge_eq (f := Edge.id _) rfl (isInvertibleEdge_id _)

/-- Composition of maps carries cores to the core. -/
theorem range_tensorHom_comp_le_core (A B C : SSet.{u}) :
    Subcomplex.range (((core (sHom A B)).ι ⊗ₘ (core (sHom B C)).ι) ≫ sHomComp A B C) ≤
      core (sHom A C) := by
  rintro Δ _ ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩ e
  refine isInvertibleEdge_of_edge_eq ?_ ((IsInvertibleEdge.of_prod
    (e := Edge.mk' (X := (sHom A B ⊗ sHom B C : SSet.{u}))
      ((sHom A B).map e.op a, (sHom B C).map e.op b))
    (isInvertibleEdge_of_edge_eq rfl (ha e))
    (isInvertibleEdge_of_edge_eq rfl (hb e))).map (sHomComp A B C))
  exact (NatTrans.naturality_apply (sHomComp A B C) e.op
    (show (sHom A B ⊗ sHom B C : SSet.{u}).obj Δ from (a, b)))

/-- Maps of infinity-categories. -/
noncomputable instance : Category.{u} CatObj.{u} where
  Hom X Y := X.carrier ⟶ Y.carrier
  id X := 𝟙 X.carrier
  comp f g := f ≫ g

/-- The identity vertex of a mapping space. -/
noncomputable def mappingId (X : CatObj.{u}) :
    𝟙_ SSet.{u} ⟶ (mappingSpace X X : SSet.{u}) :=
  (SSet.unitHomEquiv _).symm ⟨homEquiv' X.carrier X.carrier (𝟙 _), homEquiv'_mem_core _⟩

/-- The composition of mapping spaces. -/
noncomputable def mappingComp (X Y Z : CatObj.{u}) :
    ((mappingSpace X Y : SSet.{u}) ⊗ (mappingSpace Y Z : SSet.{u})) ⟶
      (mappingSpace X Z : SSet.{u}) :=
  Subcomplex.lift (((mappingSpace X Y).ι ⊗ₘ (mappingSpace Y Z).ι) ≫
    sHomComp X.carrier Y.carrier Z.carrier) (range_tensorHom_comp_le_core _ _ _)

/-- The mapping spaces make infinity-categories a simplicial category whose underlying category
is that of maps. -/
noncomputable instance : SimplicialCategory CatObj.{u} where
  Hom X Y := (mappingSpace X Y : SSet.{u})
  id := mappingId
  comp := mappingComp
  id_comp X Y := by
    rw [← cancel_mono (mappingSpace X Y).ι]
    have h := EnrichedCategory.id_comp (V := SSet.{u}) X.carrier Y.carrier
    ext Δ s
    exact ConcreteCategory.congr_hom (congr_app h Δ) s.1
  comp_id X Y := by
    rw [← cancel_mono (mappingSpace X Y).ι]
    have h := EnrichedCategory.comp_id (V := SSet.{u}) X.carrier Y.carrier
    ext Δ s
    exact ConcreteCategory.congr_hom (congr_app h Δ) s.1
  assoc W X Y Z := by
    rw [← cancel_mono (mappingSpace W Z).ι]
    have h := EnrichedCategory.assoc (V := SSet.{u}) W.carrier X.carrier Y.carrier Z.carrier
    ext Δ ⟨a, b, c⟩
    exact ConcreteCategory.congr_hom (congr_app h Δ)
      (show (sHom W.carrier X.carrier ⊗
        (sHom X.carrier Y.carrier ⊗ sHom Y.carrier Z.carrier) : SSet.{u}).obj Δ from
          (a.1, b.1, c.1))
  homEquiv {X Y} :=
    ({ toFun := fun f => ⟨homEquiv' _ _ f, homEquiv'_mem_core _⟩
       invFun := fun v => (homEquiv' _ _).symm v.1
       left_inv := fun f => (homEquiv' _ _).symm_apply_apply f
       right_inv := fun v => Subtype.ext ((homEquiv' _ _).apply_symm_apply v.1) } :
      (X.carrier ⟶ Y.carrier) ≃ (mappingSpace X Y : SSet.{u}) _⦋0⦌).trans
        (SSet.unitHomEquiv _).symm
  homEquiv_id _ := rfl
  homEquiv_comp {X Y Z} f g := by
    apply (SSet.unitHomEquiv _).injective
    exact Subtype.ext (CoherentNerve.homEquiv'_comp (C := SSet.{u}) f g)

end CatObj

/-- The infinity-category of infinity-categories of the universe `u`: the homotopy coherent
nerve of the simplicial category whose objects are the quasicategories of that universe and
whose mapping object from `C` to `D` is the core of the infinity-category of maps from `C` to
`D`, the largest Kan complex contained in it (`InfinityCat.CatInfty.eq_nerve_isGreatest`).  When
small means belonging to a universe `w`, `CatInfty.{w + 1}` is the infinity-category of large
infinity-categories.

See more: lurie-htt p.162
Convention: quasicategories in SSet.{u}, u any universe; a core is the simplices with invertible edges, the largest Kan complex in a quasicategory by Joyal's theorem. -/
noncomputable def CatInfty : SSet.{u + 1} :=
  SimplicialNerve CatObj.{u}

namespace CatInfty

/-- The infinity-category that a vertex of `CatInfty` is. Every infinity-category is that of exactly
one vertex (`InfinityCat.CatInfty.bijective_obj`).

See more: lurie-htt p.162 -/
noncomputable def obj (v : CatInfty.{u} _⦋0⦌) : SSet.QCat.{u} :=
  (EnrichedFunctor.obj v ⟨⟨0⟩⟩ : CatObj.{u}).toQCat

/-- The map underlying a `1`-simplex of `CatInfty`. -/
noncomputable def mapOf (s : CatInfty.{u} _⦋1⦌) :
    obj (CatInfty.{u}.δ 1 s) ⟶ obj (CatInfty.{u}.δ 0 s) :=
  ObjectProperty.homMk ((CoherentNerve.underlying s).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))))

/-- The functor that an edge of `CatInfty` is. Every functor is that of exactly one edge
(`InfinityCat.CatInfty.bijective_functor`), and three edges bound a triangle exactly if the functor
of the long one is naturally equivalent to the composite of the others
(`InfinityCat.CatInfty.nonempty_compStruct_iff`).

See more: lurie-htt p.162 -/
noncomputable def functor {x y : CatInfty.{u} _⦋0⦌} (e : Edge x y) : obj x ⟶ obj y :=
  eqToHom (congrArg obj e.src_eq.symm) ≫ mapOf e.edge ≫ eqToHom (congrArg obj e.tgt_eq)

end CatInfty

end InfinityCat
