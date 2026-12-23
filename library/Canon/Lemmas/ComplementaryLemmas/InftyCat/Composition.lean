import Canon.CategoryTheory.Omega.Basic.InftyCat
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.SegalSpace
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Composition of morphisms of an ∞-category

Morphisms `f : x ⟶ y` and `g : y ⟶ z` of an ∞-category have a composite, witnessed by a triangle
whose first two sides are `f` and `g` up to a path.

## Main results

* `ComplementaryLemmas.isWeakEquivalence_compEdges`: in an (n+1)-fold Segal space composition witnesses are
  pairs of composable arrows.
* `ComplementaryLemmas.InftyCat.exists_compSpace`: every pair of composable morphisms has a witness.
* `ComplementaryLemmas.InftyCat.nonempty_mor`: composites exist.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

namespace ComplementaryLemmas

/-- In an (n+1)-fold Segal space the two short sides of composition witnesses are levelwise an
equivalence to pairs of composable arrows. -/
theorem isWeakEquivalence_compEdges {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsNFoldSegal X) (x y z : X.Obj) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((X.compEdges x y z).app k) := by
  have hS := hX.1.isSegalSpace_curry_comp_evaluation k.unop
  have := hS.1 0
  have := hS.1 1
  have := hS.1 2
  let e := (X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌)
  have key : IsWeakEquivalence
      (lift (compSpace.first (X.curry ⋙ (evaluation _ _).obj k) (e x) (e y) (e z))
        (compSpace.second (X.curry ⋙ (evaluation _ _).obj k) (e x) (e y) (e z))) :=
    isWeakEquivalence_lift_hoPullback_map_δ (X.curry ⋙ (evaluation _ _).obj k)
      (FurtherTheory.FusionLoops.HigherCat.IsSegalSpace.isHomotopyPullback_δ
        hS).isWeakEquivalence_lift _ _ _ _
  exact key

namespace InftyCat

variable (C : InftyCat.{u}) {x y z : C.objects _⦋0⦌}

/-- Two composable morphisms are, up to paths, the short sides of a composition witness. -/
theorem exists_compSpace (f : (C.mor x y).objects _⦋0⦌) (g : (C.mor y z).objects _⦋0⦌) :
    ∃ w : ((C.stage 1).compSpace (C.pt x 1) (C.pt y 1) (C.pt z 1)).Obj,
      SSet.π₀.mk (X := (C.mor x y).objects) (objMap ((C.stage 1).compFirst _ _ _) w) =
          SSet.π₀.mk f ∧
        SSet.π₀.mk (X := (C.mor y z).objects) (objMap ((C.stage 1).compSecond _ _ _) w) =
          SSet.π₀.mk g := by
  have h := isWeakEquivalence_compEdges (C.isNFoldSegal 1) (C.pt x 1) (C.pt y 1) (C.pt z 1)
    (op (zeroIndex 0))
  obtain ⟨c, hc⟩ := h.bijective_mapπ₀.2
    (SSet.π₀.mk (X := (C.mor x y).objects ⊗ (C.mor y z).objects) (f, g))
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective c
  exact ⟨w, congrArg (SSet.mapπ₀ (fst _ _)) hc, congrArg (SSet.mapπ₀ (snd _ _)) hc⟩

/-- **Composites exist**: morphisms from `x` to `y` and from `y` to `z` give one from `x` to `z`. -/
theorem nonempty_mor (f : (C.mor x y).objects _⦋0⦌) (g : (C.mor y z).objects _⦋0⦌) :
    Nonempty ((C.mor x z).objects _⦋0⦌) :=
  have ⟨w, _⟩ := C.exists_compSpace f g
  ⟨objMap ((C.stage 1).compComposite _ _ _) w⟩

end InftyCat

end ComplementaryLemmas
