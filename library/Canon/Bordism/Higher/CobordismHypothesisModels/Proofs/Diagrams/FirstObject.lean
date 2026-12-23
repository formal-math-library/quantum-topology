import Canon.Lemmas.CobordismGeneral.Localisation.DiagramFunctor
import Canon.Lemmas.CobordismGeneral.Models.FirstVertex.Elements
import Canon.Lemmas.InfinityCat.DerivedRectification.SmallHomNerve

/-!
# First vertices of chains of a category

The first object of a chain is a functor on the category of simplices of a nerve, and its nerve
is the first vertex map.  Over a product with the nerve of a small category the first vertex map
factors through the first vertices of the chain and the category of simplices of the other
factor.

## Main results

* `CobordismGeneral.FirstVertex.nerveMap_firstObject`,
  `CobordismGeneral.FirstVertex.nerveMapOfSmallHom_firstObject`.
* `CobordismGeneral.FirstVertex.firstVertex_tensor`.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace CobordismGeneral.FirstVertex

variable (A : Type u) [Category.{v} A]

/-- The first object of a chain, as a functor on the simplices of the nerve. -/
def firstObject : (nerve A).Elements ⥤ A where
  obj x := ComposableArrows.left (x.2 : ComposableArrows A _)
  map {x y} f := (x.2 : ComposableArrows A x.1.unop.len).map
      (homOfLE (Fin.zero_le (f.1.unop.toOrderHom 0))) ≫
    eqToHom (congrArg (fun c : ComposableArrows A y.1.unop.len => c.obj 0) f.2)
  map_id x := by
    exact (Category.comp_id _).trans ((x.2 : ComposableArrows A x.1.unop.len).map_id 0)
  map_comp := by
    rintro ⟨Δ, σ⟩ ⟨Δ', τ⟩ ⟨Δ'', ρ⟩ ⟨(θ : Δ ⟶ Δ'), h⟩ ⟨(η : Δ' ⟶ Δ''), h'⟩
    change (nerve A).map θ σ = τ at h
    change (nerve A).map η τ = ρ at h'
    subst h h'
    refine Eq.trans ?_ ((congrArg₂ (· ≫ ·) (Category.comp_id _) (Category.comp_id _)).trans
      (Functor.map_comp σ _ _).symm).symm
    exact (Category.comp_id _)

variable {A}

/-- Between two simplices reached from a first one, the functor of first objects is given by the
arrows of the first simplex between their first vertices. -/
theorem firstObject_map_eq {x y z : (nerve A).Elements} (f : x ⟶ y) (g : y ⟶ z) (k : x ⟶ z)
    (hk : k = f ≫ g) (hle : f.1.unop.toOrderHom 0 ≤ k.1.unop.toOrderHom 0) :
    (x.2 : ComposableArrows A x.1.unop.len).map (homOfLE hle) =
      eqToHom (congrArg (fun c : ComposableArrows A y.1.unop.len => c.obj 0) f.2) ≫
        (firstObject A).map g ≫
        eqToHom (congrArg (fun c : ComposableArrows A z.1.unop.len => c.obj 0) k.2).symm := by
  subst hk
  obtain ⟨Δ, σ⟩ := x
  obtain ⟨Δ', τ⟩ := y
  obtain ⟨Δ'', ρ⟩ := z
  obtain ⟨(θ : Δ ⟶ Δ'), h⟩ := f
  obtain ⟨(η : Δ' ⟶ Δ''), h'⟩ := g
  change (nerve A).map θ σ = τ at h
  change (nerve A).map η τ = ρ at h'
  subst h h'
  exact ((Category.id_comp _).trans ((Category.comp_id _).trans (Category.comp_id _))).symm

/-- The first vertex map of the nerve of a category takes first objects along a chain. -/
theorem comp_firstObject {l : SimplexCategoryᵒᵖ}
    (c : ComposableArrows (nerve A).Elements l.unop.len) :
    c ⋙ firstObject A = ((firstVertex (nerve A)).app l c : ComposableArrows A l.unop.len) := by
  refine Eq.symm (CategoryTheory.Functor.ext (fun i => ?_) fun i j h => ?_)
  · exact congrArg (fun d : ComposableArrows A _ => d.obj 0)
      (c.map (homOfLE (Fin.zero_le i))).2
  · exact firstObject_map_eq (c.map (homOfLE (Fin.zero_le i))) (c.map h)
      (c.map (homOfLE (Fin.zero_le j)))
      ((congrArg c.map (Subsingleton.elim _ _)).trans (c.map_comp _ _)) _

/-- The first vertex map of the nerve of a category is the nerve of the first object. -/
theorem nerveMap_firstObject {B : Type u} [Category.{0} B] :
    nerveMap (firstObject B) = firstVertex (nerve B) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun c => comp_firstObject c

open InfinityCat.DerivedRectification (nerveMapOfSmallHom) in
/-- The first vertex map of the nerve of a large category is the nerve of the first object. -/
theorem nerveMapOfSmallHom_firstObject {B : Type (u + 1)} [Category.{u} B] :
    nerveMapOfSmallHom.{u, u + 1} (firstObject B) = firstVertex (nerve B) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun c => comp_firstObject c

variable {J : Type} [SmallCategory J] (Y : SSet.{u + 1})

/-- The first vertex of the chain and the other simplex, for a product with a nerve. -/
def tensorElements :
    nerve (Localisation.bigNerve.{u} J ⊗ Y).Elements ⟶
      Localisation.bigNerve.{u} J ⊗ nerve Y.Elements :=
  lift (elementsMap (fst _ _) ≫ firstVertex _) (elementsMap (snd _ _))

/-- The first vertex map of a product with a nerve, in two steps. -/
theorem firstVertex_tensor :
    tensorElements (J := J) Y ≫ _ ◁ firstVertex Y =
      firstVertex (Localisation.bigNerve.{u} J ⊗ Y) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [tensorElements, Category.assoc, whiskerLeft_fst, lift_fst, firstVertex_naturality]
  · rw [tensorElements, Category.assoc, whiskerLeft_snd, lift_snd_assoc, firstVertex_naturality]

end CobordismGeneral.FirstVertex
