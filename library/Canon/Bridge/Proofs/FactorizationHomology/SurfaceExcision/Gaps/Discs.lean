/-
The disc-like subsets of an interval that contain both end points, as configurations of gaps.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Gaps.Bars
import Canon.FactorizationHomology.IntervalAlgebra
import Canon.Lemmas.FactorizationHomology.Interval

/-!
# Disc-like subsets as configurations of gaps

A disc-like open subset of `[-1, 1]` that contains both end points is the complement of its gaps,
so these subsets and the configurations of gaps are isomorphic ordered sets, compatibly with the
count of gaps.

## Main results

* `FactorizationHomology.Bridge.GapData.discsIso`
* `FactorizationHomology.Bridge.GapData.discsIso_gaps`
-/

open CategoryTheory Opposite Set
open scoped Simplicial

universe u v w

namespace FactorizationHomology.Bridge.GapData

/-- The complements of the gaps, as a functor. -/
def toDiscFunctor : GapData ⥤ EndsDisc.{u} where
  obj := toDisc
  map f := ObjectProperty.homMk ⟨⟨outside_mono (leOfHom f)⟩⟩

/-- The gaps, as a functor. -/
noncomputable def dataFunctor : EndsDisc.{u} ⥤ GapData where
  obj := EndsDisc.data
  map f := homOfLE (EndsDisc.data_mono f.hom.down.down)

theorem toDiscFunctor_dataFunctor : toDiscFunctor.{u} ⋙ dataFunctor = 𝟭 GapData :=
  CategoryTheory.Functor.ext data_toDisc fun _ _ _ ↦ Subsingleton.elim _ _

theorem dataFunctor_toDiscFunctor : dataFunctor ⋙ toDiscFunctor = 𝟭 EndsDisc.{u} :=
  CategoryTheory.Functor.ext toDisc_data fun _ _ _ ↦ Subsingleton.elim _ _

/-- The objects of the opposite simplex category, in the universe of the bases. -/
def simplexFamily : SimplexCategoryᵒᵖ ⥤ (InfinityCat.DeltaN.{u + 1} 1)ᵒᵖ where
  obj X := op (InfinityCat.DeltaN.of fun _ ↦ X.unop)
  map f := Quiver.Hom.op (X := InfinityCat.DeltaN.of fun _ ↦ _)
    (Y := InfinityCat.DeltaN.of fun _ ↦ _) fun _ ↦ f.unop

/-- The one member of the families in the base. -/
def familyMember : (InfinityCat.DeltaN.{u + 1} 1)ᵒᵖ ⥤ SimplexCategoryᵒᵖ where
  obj X := op (X.unop.shape 0)
  map f := (f.unop 0).op

theorem simplexFamily_familyMember : simplexFamily.{u} ⋙ familyMember = 𝟭 SimplexCategoryᵒᵖ :=
  rfl

theorem familyMember_simplexFamily :
    familyMember ⋙ simplexFamily = 𝟭 (InfinityCat.DeltaN.{u + 1} 1)ᵒᵖ := by
  refine CategoryTheory.Functor.hext (fun X ↦ congrArg op (ULift.ext _ _
    (funext fun i ↦ congrArg X.unop.shape (Subsingleton.elim (α := Fin 1) 0 i)))) fun X Y f ↦ ?_
  obtain ⟨⟨I⟩⟩ := X
  obtain ⟨⟨J⟩⟩ := Y
  obtain ⟨a, rfl⟩ : ∃ a, I = fun _ ↦ a :=
    ⟨I 0, funext fun i ↦ congrArg I (Subsingleton.elim (α := Fin 1) i 0)⟩
  obtain ⟨b, rfl⟩ : ∃ b, J = fun _ ↦ b :=
    ⟨J 0, funext fun i ↦ congrArg J (Subsingleton.elim (α := Fin 1) i 0)⟩
  refine heq_of_eq (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  rfl

theorem dataFunctor_gaps :
    dataFunctor ⋙ gaps ⋙ simplexFamily = IntervalOp.Disc.gaps.{u} :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ f ↦ heq_of_eq (Quiver.Hom.unop_inj
    (funext fun _ ↦ SimplexCategory.Hom.ext _ _ (EndsDisc.index_data f.hom.down.down _)))

/-- An isomorphism of a small category with a category in a larger universe, on nerves. -/
def nerveIsoOfInverse {A : Type} [SmallCategory A] {B : Type v} [Category.{w} B] (F : A ⥤ B)
    (G : B ⥤ A) (hFG : F ⋙ G = 𝟭 A) (hGF : G ⋙ F = 𝟭 B) :
    SSet.uliftFunctor.{max v w, 0}.obj (nerve A) ≅ nerve B :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ x.down ⋙ F
      invFun := fun y ↦ ⟨y ⋙ G⟩
      left_inv := fun x ↦ ULift.ext _ _ (congrArg (x.down ⋙ ·) hFG)
      right_inv := fun y ↦ congrArg (y ⋙ ·) hGF })
    fun _ ↦ rfl

/-- The configurations of gaps are the subsets with both ends, on nerves. -/
noncomputable def discsIso :
    SSet.uliftFunctor.{u + 1, 0}.obj (nerve GapData) ≅ nerve EndsDisc.{u} :=
  nerveIsoOfInverse toDiscFunctor dataFunctor toDiscFunctor_dataFunctor dataFunctor_toDiscFunctor

/-- The opposite simplex category is the base of the algebras, on nerves. -/
noncomputable def simplicesIso :
    SSet.uliftFunctor.{u + 1, 0}.obj (nerve SimplexCategoryᵒᵖ) ≅ InfinityCat.NDelta.{u + 1} 1 :=
  nerveIsoOfInverse simplexFamily familyMember simplexFamily_familyMember
    familyMember_simplexFamily

/-- The two counts of gaps agree. -/
theorem discsIso_gaps :
    discsIso.hom ≫ IntervalOp.Disc.gapsMap.{u} =
      SSet.uliftFunctor.{u + 1, 0}.map (nerveMap gaps) ≫ simplicesIso.hom := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  change x.down ⋙ toDiscFunctor ⋙ IntervalOp.Disc.gaps = x.down ⋙ gaps ⋙ simplexFamily
  rw [← dataFunctor_gaps, ← CategoryTheory.Functor.assoc toDiscFunctor, toDiscFunctor_dataFunctor,
    CategoryTheory.Functor.id_comp]

end FactorizationHomology.Bridge.GapData
