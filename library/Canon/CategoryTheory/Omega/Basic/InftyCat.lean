import Canon.HigherCat.CompositionFunctor
import Canon.Lemmas.ComplementaryLemmas.InftyCat.HomSpaceTruncation
import Canon.Lemmas.ComplementaryLemmas.InftyCat.SuspensionEquivalence
import Canon.Lemmas.ComplementaryLemmas.InftyCat.SuspensionSegal
import Canon.Lemmas.ComplementaryLemmas.InftyCat.SuspensionTruncation

/-!
# The category of ∞-categories

The ∞-categories of the library, towers of n-fold Segal spaces, form a category with the families of
maps between the stages as morphisms. Its morphism ∞-categories and suspensions are constructed
here stage by stage.

## Main definitions

* `ComplementaryLemmas.InftyCat`: the category of small ∞-categories.
* `ComplementaryLemmas.InftyCat.weakEquivalences`: the levelwise weak equivalences.
* `ComplementaryLemmas.InftyCat.mor`: the ∞-category of morphisms between two objects.
* `ComplementaryLemmas.Bipointed`, `ComplementaryLemmas.Bipointed.mor`: ∞-categories with two chosen objects, and
  the functor that takes their ∞-categories of morphisms.
* `ComplementaryLemmas.InftyCat.susp`: the categorical suspension.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace ComplementaryLemmas

/-- A small ∞-category that need not be univalent, as an object of a category. -/
def InftyCat : Type (u + 1) := InftyCatTower.{u}

namespace InftyCat

/-- A functor of ∞-categories: maps between the stages that agree with the comparison maps. -/
def Hom (C D : InftyCat.{u}) : Type u :=
  {F : ∀ n, C.stage n ⟶ D.stage n //
    ∀ n, C.step n ≫ (truncation n 1).map (F (n + 1)) = F n ≫ D.step n}

/-- The functor on underlying n-categories. -/
def Hom.app {C D : InftyCat.{u}} (F : Hom C D) (n : ℕ) : C.stage n ⟶ D.stage n := F.1 n

/-- The functors on underlying n-categories are restrictions of each other. -/
theorem Hom.comm {C D : InftyCat.{u}} (F : Hom C D) (n : ℕ) :
    C.step n ≫ (truncation n 1).map (F.app (n + 1)) = F.app n ≫ D.step n := F.2 n

@[ext]
theorem Hom.ext {C D : InftyCat.{u}} {F G : Hom C D} (h : F.app = G.app) : F = G := Subtype.ext h

instance : Category InftyCat.{u} where
  Hom := Hom
  id _ := ⟨fun _ => 𝟙 _, fun _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩
  comp F G := ⟨fun n => F.app n ≫ G.app n, fun n => by
    rw [Functor.map_comp, ← Category.assoc, F.comm, Category.assoc, G.comm, Category.assoc]⟩

/-- The functors that are weak equivalences at every level of every stage. -/
def weakEquivalences : MorphismProperty InftyCat.{u} := fun _ _ F =>
  ∀ n, levelwiseWeakEquivalences n (F.app n)

/-- The space of objects. -/
abbrev objects (C : InftyCat.{u}) : SSet.{u} := (C.stage 0).obj (op (zeroIndex 0))

/-- An object, seen in every stage. -/
def pt (C : InftyCat.{u}) (x : C.objects _⦋0⦌) : (n : ℕ) → (C.stage n).Obj
  | 0 => x
  | n + 1 => ofTruncationPt (objMap (C.step n) (C.pt x n))

/-- The comparison maps respect the objects. -/
theorem objMap_step_pt (C : InftyCat.{u}) (x : C.objects _⦋0⦌) (n : ℕ) :
    objMap (C.step n) (C.pt x n) = truncationPt (C.pt x (n + 1)) :=
  (truncationPt_ofTruncationPt _).symm

/-- All levels of all stages are Kan complexes. -/
theorem kanComplex_stage_obj (C : InftyCat.{u}) :
    ∀ (n : ℕ) (k : (Fin n → SimplexCategory)ᵒᵖ), SSet.KanComplex ((C.stage n).obj k)
  | 0, k => by
    have := C.kanComplex_stage_zero
    rwa [Subsingleton.elim (zeroIndex 0) k.unop] at this
  | n + 1, k => (C.isNFoldSegal (n + 1)).1.kanComplex_obj 0 k.unop

/-- The ∞-category of morphisms `Mor_C(x, y)`: its stage `n` is the space of arrows from `x` to `y`
in stage `n + 1` of `C`. -/
noncomputable def mor (C : InftyCat.{u}) (x y : C.objects _⦋0⦌) : InftyCat.{u} where
  stage n := (C.stage (n + 1)).homSpace (C.pt x (n + 1)) (C.pt y (n + 1))
  isNFoldSegal n := (C.isNFoldSegal (n + 1)).homSpace _ _
  kanComplex_stage_zero := kanComplex_homSpace_obj (C.kanComplex_stage_obj 1) _ _ _
  step n := homSpaceToTruncation (C.step (n + 1)) (C.objMap_step_pt x (n + 1))
    (C.objMap_step_pt y (n + 1))
  isWeakEquivalence_step n _ := isWeakEquivalence_homSpaceToTruncation
    (C.isWeakEquivalence_step (n + 1)) (C.kanComplex_stage_obj _) (C.kanComplex_stage_obj _) _ _ _

variable {C D E : InftyCat.{u}}

/-- A functor on objects. -/
def Hom.obj (F : C ⟶ D) (x : C.objects _⦋0⦌) : D.objects _⦋0⦌ := objMap (F.app 0) x

theorem objMap_ofTruncationPt {m : ℕ} {Z Z' : NUpleSimplicialSpace.{u} (m + 1)} (ψ : Z ⟶ Z')
    (x : ((truncation m 1).obj Z).Obj) :
    objMap ψ (ofTruncationPt x) = ofTruncationPt (objMap ((truncation m 1).map ψ) x) :=
  congrArg (fun f => f.app (op ⦋0⦌) x)
    (ψ.naturality (eqToHom (appendZeroFunctor_obj_zeroIndex m).symm).op)

/-- A functor respects the objects in every stage. -/
theorem Hom.objMap_app_pt (F : C ⟶ D) {x : C.objects _⦋0⦌} {x' : D.objects _⦋0⦌}
    (hx : F.obj x = x') : ∀ n, objMap (F.app n) (C.pt x n) = D.pt x' n
  | 0 => hx
  | n + 1 => (objMap_ofTruncationPt _ _).trans (congrArg ofTruncationPt
      ((congrArg (fun f => objMap f (C.pt x n)) (F.comm n)).trans
        (congrArg (objMap (D.step n)) (F.objMap_app_pt hx n))))

/-- A functor on ∞-categories of morphisms. -/
noncomputable def morMap (F : C ⟶ D) {x y : C.objects _⦋0⦌} {x' y' : D.objects _⦋0⦌}
    (hx : F.obj x = x') (hy : F.obj y = y') : C.mor x y ⟶ D.mor x' y' :=
  ⟨fun n => homSpaceMapOfEq (F.app (n + 1)) (F.objMap_app_pt hx (n + 1))
    (F.objMap_app_pt hy (n + 1)), fun n => homSpaceToTruncation_comp (F.comm (n + 1))
      (C.objMap_step_pt x (n + 1)) (C.objMap_step_pt y (n + 1)) (F.objMap_app_pt hx (n + 1))
      (F.objMap_app_pt hy (n + 1)) (F.objMap_app_pt hx (n + 2)) (F.objMap_app_pt hy (n + 2))
      (D.objMap_step_pt x' (n + 1)) (D.objMap_step_pt y' (n + 1))⟩

/-- A space, as an ∞-category all of whose morphisms are invertible: every stage is constant. -/
def ofSpace (K : SSet.{u}) [SSet.KanComplex K] : InftyCat.{u} where
  stage _ := (Functor.const _).obj K
  isNFoldSegal _ := isNFoldSegal_const K
  kanComplex_stage_zero := ‹_›
  step _ := 𝟙 _
  isWeakEquivalence_step _ _ := isWeakEquivalence_id K

/-- The stages of the suspension. -/
def suspStage (A : InftyCat.{u}) : (n : ℕ) → NUpleSimplicialSpace.{u} n
  | 0 => (truncation 0 1).obj (suspension.obj (A.stage 0))
  | n + 1 => suspension.obj (A.stage n)

/-- The categorical suspension `S(A)`: two objects `0` and `1`, with `A` the morphisms from `0` to
`1` and no other morphisms but the identities. -/
def susp (A : InftyCat.{u}) : InftyCat.{u} where
  stage := A.suspStage
  isNFoldSegal
    | 0 => ⟨fun i => i.elim0, fun i => i.elim0⟩
    | n + 1 => isNFoldSegal_suspension_obj _ (A.kanComplex_stage_obj n) (A.isNFoldSegal n)
  kanComplex_stage_zero := (isNFoldSegal_suspension_obj _ (A.kanComplex_stage_obj 0)
    (A.isNFoldSegal 0)).1.kanComplex_obj 0 _
  step
    | 0 => 𝟙 _
    | n + 1 => suspension.map (A.step n) ≫ (truncationSuspension n).hom.app (A.stage (n + 1))
  isWeakEquivalence_step
    | 0, _ => isWeakEquivalence_id _
    | n + 1, k => (levelwiseWeakEquivalences_suspension_map
        (fun k => A.isWeakEquivalence_step n k.unop) (op k)).comp (isWeakEquivalence_of_isIso
          (((truncationSuspension n).hom.app (A.stage (n + 1))).app (op k)))

end InftyCat

/-- An ∞-category with two chosen objects, an ∞-category under `∂D¹`. -/
def Bipointed : Type (u + 1) := Σ C : InftyCat.{u}, C.objects _⦋0⦌ × C.objects _⦋0⦌

namespace Bipointed

/-- The ∞-category. -/
def cat (A : Bipointed.{u}) : InftyCat.{u} := A.1

/-- The first object. -/
def left (A : Bipointed.{u}) : A.cat.objects _⦋0⦌ := A.2.1

/-- The second object. -/
def right (A : Bipointed.{u}) : A.cat.objects _⦋0⦌ := A.2.2

/-- A functor that respects the chosen objects. -/
def Hom (A B : Bipointed.{u}) : Type u :=
  {F : A.cat ⟶ B.cat // F.obj A.left = B.left ∧ F.obj A.right = B.right}

section

variable {A B : Bipointed.{u}} (F : Hom A B)

/-- The functor. -/
def Hom.functor : A.cat ⟶ B.cat := F.1

/-- It respects the first object. -/
theorem Hom.obj_left : F.functor.obj A.left = B.left := F.2.1

/-- It respects the second object. -/
theorem Hom.obj_right : F.functor.obj A.right = B.right := F.2.2

end

instance : Category Bipointed.{u} where
  Hom := Hom
  id A := ⟨𝟙 A.cat, rfl, rfl⟩
  comp F G := ⟨F.functor ≫ G.functor, (congrArg G.functor.obj F.obj_left).trans G.obj_left,
    (congrArg G.functor.obj F.obj_right).trans G.obj_right⟩

/-- The functors that are weak equivalences at every level of every stage. -/
def weakEquivalences : MorphismProperty Bipointed.{u} := fun _ _ F =>
  InftyCat.weakEquivalences F.functor

/-- The functor `Mor` that takes `(C; x, y)` to the ∞-category of morphisms from `x` to `y`. -/
noncomputable def mor : Bipointed.{u} ⥤ InftyCat.{u} where
  obj A := A.cat.mor A.left A.right
  map F := InftyCat.morMap F.functor F.obj_left F.obj_right
  map_id _ := InftyCat.Hom.ext (funext fun _ => homSpaceMapOfEq_id _ _ rfl rfl)
  map_comp F G := InftyCat.Hom.ext (funext fun n => homSpaceMapOfEq_comp _ _
    (F.functor.objMap_app_pt F.obj_left (n + 1)) (F.functor.objMap_app_pt F.obj_right (n + 1))
    (G.functor.objMap_app_pt G.obj_left (n + 1)) (G.functor.objMap_app_pt G.obj_right (n + 1))
    ((F ≫ G).functor.objMap_app_pt (F ≫ G).obj_left (n + 1))
    ((F ≫ G).functor.objMap_app_pt (F ≫ G).obj_right (n + 1)))

end Bipointed

end ComplementaryLemmas
