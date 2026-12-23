import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.Rows
import Canon.Lemmas.HigherCat.HoPullbackSegal
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple

/-!
# The vertices of an n-uple Segal space

The vertices in a direction of an n-uple Segal space form one.

## Main results

* `HigherFusion.isNUpleSegal_rowDiagram`
* `HigherFusion.isNUpleSegal_hoPullbackFunctor`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

variable {n : ℕ}

/-- In its direction a line runs through all entries. -/
theorem sliceFunctor_eval_self (i : Fin n) (k : Fin n → SimplexCategory) :
    sliceFunctor i k ⋙ Pi.eval _ i = 𝟭 _ := by
  rw [sliceFunctor, Functor.pi'_eval, if_pos rfl]

theorem sliceFunctor_eval_of_ne {i l : Fin n} (h : i ≠ l) (k : Fin n → SimplexCategory) :
    sliceFunctor l k ⋙ Pi.eval _ i = (Functor.const _).obj (k i) := by
  rw [sliceFunctor, Functor.pi'_eval, if_neg h]

/-- The rows of a line in their direction are constant. -/
theorem sliceFunctor_rowIndex_self (i : Fin n) (k : Fin n → SimplexCategory) :
    sliceFunctor i k ⋙ rowIndex i = (Functor.const _).obj ((rowIndex i).obj k) := by
  refine Functor.pi_ext _ _ fun m => ?_
  rw [Functor.assoc, rowIndex, Functor.pi'_eval]
  by_cases hm : m = i
  · rw [if_pos hm]; subst hm
    exact (congrArg (fun x => (Functor.const SimplexCategory).obj x)
      (rowIndex_obj_self m k).symm :)
  · rw [if_neg hm, sliceFunctor, Functor.pi'_eval, if_neg hm]
    exact (congrArg (fun x => (Functor.const SimplexCategory).obj x)
      (rowIndex_obj_of_ne i hm k).symm :)

/-- The rows of a line in another direction form a line. -/
theorem sliceFunctor_rowIndex_of_ne {i l : Fin n} (h : i ≠ l) (k : Fin n → SimplexCategory) :
    sliceFunctor l k ⋙ rowIndex i = sliceFunctor l ((rowIndex i).obj k) := by
  refine Functor.pi_ext _ _ fun m => ?_
  rw [Functor.assoc, rowIndex, Functor.pi'_eval]
  conv_rhs => rw [sliceFunctor, Functor.pi'_eval]
  by_cases hm : m = i
  · rw [if_pos hm, if_neg (hm ▸ h)]; subst hm
    exact (congrArg (fun x => (Functor.const SimplexCategory).obj x)
      (rowIndex_obj_self m k).symm :)
  · rw [if_neg hm, sliceFunctor, Functor.pi'_eval]
    split_ifs
    · rfl
    · exact (congrArg (fun x => (Functor.const SimplexCategory).obj x)
        (rowIndex_obj_of_ne i hm k).symm :)

variable {X : NUpleSimplicialSpace.{u} n}

/-- The vertices in a direction of an n-uple Segal space form one. -/
theorem isNUpleSegal_rowDiagram (i : Fin n) (hX : IsNUpleSegal X) :
    IsNUpleSegal (monadRowDiagram i X) := by
  intro l k
  have key : (monadRowDiagram i X).slice l k =
      Functor.prod' (sliceFunctor l k ⋙ Pi.eval _ i).op ((sliceFunctor l k ⋙ rowIndex i).op ⋙ X) ⋙
        Functor.uncurry.obj vertexPower := rfl
  by_cases h : i = l
  · subst h
    rw [key, sliceFunctor_eval_self, sliceFunctor_rowIndex_self]
    have := IsNUpleSegal.kanComplex_obj hX i ((rowIndex i).obj k)
    convert isSegalSpace_vertexPower_flip_obj (X.obj (op ((rowIndex i).obj k))) using 1
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
    simp
  · rw [key, sliceFunctor_eval_of_ne h, sliceFunctor_rowIndex_of_ne h]
    convert isSegalSpace_comp_vertexPower_obj (hX l ((rowIndex i).obj k)) (op (k i)) using 1
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
    simp
    rfl

/-- Levelwise homotopy fibre products of n-uple Segal spaces are n-uple Segal spaces. -/
theorem isNUpleSegal_hoPullbackFunctor {A C E : NUpleSimplicialSpace.{u} n} (f : A ⟶ C)
    (g : E ⟶ C) (hA : IsNUpleSegal A) (hC : IsNUpleSegal C) (hE : IsNUpleSegal E) :
    IsNUpleSegal (hoPullbackFunctor f g) := fun i k =>
  isSegalSpace_hoPullbackFunctor (Functor.whiskerLeft (sliceFunctor i k).op f)
    (Functor.whiskerLeft (sliceFunctor i k).op g) (hA i k) (hC i k) (hE i k)

end HigherFusion
