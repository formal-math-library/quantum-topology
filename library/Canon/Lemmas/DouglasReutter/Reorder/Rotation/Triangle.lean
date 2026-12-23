/-
The 1-morphism of a triangle whose last vertex becomes the first.
-/
import Canon.Lemmas.DouglasReutter.Reorder.Rotation.Square
import Mathlib.CategoryTheory.Simple

/-!
# Moving the last vertex of a triangle to the front

The two bends are equivalences of categories, linear on 2-morphisms, so the relation `RotIso` is
a bijection between the isomorphism classes of 1-morphisms `A □ X ⟶ Y` and `Y# □ A ⟶ X#`.  It
matches simple ones with simple ones and, by sphericality, keeps dimensions.

## Main results

* `DouglasReutter.Reorder.exists_rotIso`, `exists_rotIso_left`: partners exist.
* `DouglasReutter.Reorder.nonempty_iso_iff_of_rotIso`: they are unique up to isomorphism.
* `DouglasReutter.Reorder.simple_iff_of_rotIso`, `dim_eq_of_rotIso`.
-/

namespace DouglasReutter.Reorder

open CategoryTheory Bicategory SemistrictMonoidal Word

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (S : Pivotal P) {A X Y : B}

/-- The bend on the right of 1-morphisms `Y# □ A ⟶ X#`, as a functor to the 1-morphisms between
the words of the bent triangle. -/
noncomputable abbrev rotSourceFunctor (A X Y : B) :
    (M.tensorObj (S.dualObj Y) A ⟶ S.dualObj X) ⥤
      (M.tensorList [S.dualObj Y, A, X] ⟶ M.tensorUnit) :=
  bendRFunctor S [S.dualObj Y, A] X ⋙
    homCast (M.tensorList_append [S.dualObj Y, A] [X]).symm rfl

/-- The bend on the left of 1-morphisms `A □ X ⟶ Y`. -/
noncomputable abbrev rotTargetFunctor (A X Y : B) :
    (M.tensorObj A X ⟶ Y) ⥤ (M.tensorList [S.dualObj Y, A, X] ⟶ M.tensorUnit) :=
  bendLFunctor S [A, X] Y

/-- The bend on the right is an equivalence. -/
theorem isEquivalence_rotSourceFunctor : (rotSourceFunctor S A X Y).IsEquivalence := by
  have h₁ : (bendRFunctor S [S.dualObj Y, A] X).IsEquivalence :=
    S.isEquivalence_bendDual (M.tensorList [S.dualObj Y, A]) X
  have key : ∀ {a a' b : B} (e : a = a'), (homCast e (rfl : b = b)).IsEquivalence := by
    intro a a' b e
    subst e
    exact inferInstanceAs (𝟭 _).IsEquivalence
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ (bendRFunctor S [S.dualObj Y, A] X) _ h₁
    (key (M.tensorList_append [S.dualObj Y, A] [X]).symm)

/-- The bend on the left is an equivalence. -/
theorem isEquivalence_rotTargetFunctor : (rotTargetFunctor S A X Y).IsEquivalence :=
  S.isEquivalence_bendLeft (M.tensorList [A, X]) Y

/-- The word of the bend on the right is the value of the functor. -/
theorem eval_bendR_tri (g : M.tensorObj (S.dualObj Y) A ⟶ S.dualObj X) :
    (bendR S (tri g)).eval = (rotSourceFunctor S A X Y).obj g :=
  eq_of_heq ((eval_bendR_heq S (tri g)).trans
    ((comp_heq_comp rfl rfl rfl (M.tensorRight_obj_congr rfl rfl rfl (eval_tri_heq g))
      HEq.rfl).trans (homCast_obj _ _ _).symm))

/-- The word of the bend on the left is the value of the functor. -/
theorem eval_bendL_tri (f : M.tensorObj A X ⟶ Y) :
    (bendL S (tri f)).eval = (rotTargetFunctor S A X Y).obj f :=
  eq_of_heq ((eval_bendL_heq S (tri f)).trans
    (comp_heq_comp rfl rfl rfl (M.tensorLeft_obj_congr rfl rfl rfl (eval_tri_heq f)) HEq.rfl))

/-- An isomorphism of bends, as one between the values of the functors. -/
noncomputable def RotIso.toFunctorIso {f : M.tensorObj A X ⟶ Y}
    {g : M.tensorObj (S.dualObj Y) A ⟶ S.dualObj X} (c : RotIso S f g) :
    (rotSourceFunctor S A X Y).obj g ≅ (rotTargetFunctor S A X Y).obj f :=
  eqToIso (eval_bendR_tri S g).symm ≪≫ c ≪≫ eqToIso (eval_bendL_tri S f)

/-- Every 1-morphism of a triangle has a partner for the rotated order. -/
theorem exists_rotIso (f : M.tensorObj A X ⟶ Y) :
    ∃ g : M.tensorObj (S.dualObj Y) A ⟶ S.dualObj X, Nonempty (RotIso S f g) := by
  have := isEquivalence_rotSourceFunctor S (A := A) (X := X) (Y := Y)
  exact ⟨_, ⟨eqToIso (eval_bendR_tri S _) ≪≫
    (rotSourceFunctor S A X Y).objObjPreimageIso ((rotTargetFunctor S A X Y).obj f) ≪≫
      eqToIso (eval_bendL_tri S f).symm⟩⟩

/-- Every 1-morphism of a rotated triangle is the partner of one. -/
theorem exists_rotIso_left (g : M.tensorObj (S.dualObj Y) A ⟶ S.dualObj X) :
    ∃ f : M.tensorObj A X ⟶ Y, Nonempty (RotIso S f g) := by
  have := isEquivalence_rotTargetFunctor S (A := A) (X := X) (Y := Y)
  exact ⟨_, ⟨eqToIso (eval_bendR_tri S g) ≪≫
    ((rotTargetFunctor S A X Y).objObjPreimageIso ((rotSourceFunctor S A X Y).obj g)).symm ≪≫
      eqToIso (eval_bendL_tri S _).symm⟩⟩

/-- Partners of isomorphic 1-morphisms are isomorphic, and conversely. -/
theorem nonempty_iso_iff_of_rotIso {f f' : M.tensorObj A X ⟶ Y}
    {g g' : M.tensorObj (S.dualObj Y) A ⟶ S.dualObj X} (c : RotIso S f g)
    (c' : RotIso S f' g') : Nonempty (f ≅ f') ↔ Nonempty (g ≅ g') := by
  have := isEquivalence_rotSourceFunctor S (A := A) (X := X) (Y := Y)
  have := isEquivalence_rotTargetFunctor S (A := A) (X := X) (Y := Y)
  constructor
  · rintro ⟨e⟩
    exact ⟨(rotSourceFunctor S A X Y).preimageIso (c.toFunctorIso S ≪≫
      (rotTargetFunctor S A X Y).mapIso e ≪≫ (c'.toFunctorIso S).symm)⟩
  · rintro ⟨e⟩
    exact ⟨(rotTargetFunctor S A X Y).preimageIso ((c.toFunctorIso S).symm ≪≫
      (rotSourceFunctor S A X Y).mapIso e ≪≫ c'.toFunctorIso S)⟩

variable [∀ a b : B, Preadditive (a ⟶ b)] {f : M.tensorObj A X ⟶ Y}
  {g : M.tensorObj (S.dualObj Y) A ⟶ S.dualObj X}

/-- Partners are simple together. -/
theorem simple_iff_of_rotIso (c : RotIso S f g) : Simple f ↔ Simple g := by
  have := isEquivalence_rotSourceFunctor S (A := A) (X := X) (Y := Y)
  have := isEquivalence_rotTargetFunctor S (A := A) (X := X) (Y := Y)
  rw [← simple_obj_iff (rotTargetFunctor S A X Y), ← simple_obj_iff (rotSourceFunctor S A X Y)]
  exact ⟨fun _ => Simple.of_iso (c.toFunctorIso S), fun _ => Simple.of_iso (c.toFunctorIso S).symm⟩

variable {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] (h : M.IsPrefusion k)
variable [IsAlgClosed k]

/-- Partners have the same dimension, by sphericality. -/
theorem dim_eq_of_rotIso (hS : S.IsSpherical) (c : RotIso S f g) : h.dim S g = h.dim S f := by
  have hg : S.backTrace (𝟙 g) = P.rightTrace (𝟙 (bendR S (tri g)).eval) := by
    rw [← show bendRCell S (𝟙 (tri g).eval : Cell (tri g) (tri g)) = 𝟙 _ from
      (congrArg (fun z => Cell.post z (dualFold S X)) (Cell.tens_id _ _ _)).trans
        (Cell.post_id _ _), ← backTrace_eq_rightTrace_bendR]
    exact backTrace_congr S rfl rfl (eval_tri_heq g).symm
      (id_cell_heq rfl rfl (eval_tri_heq g)).symm
  have hf : S.backTrace (𝟙 f) = P.rightTrace (𝟙 (bendL S (tri f)).eval) := by
    rw [← show bendLCell S (𝟙 (tri f).eval : Cell (tri f) (tri f)) = 𝟙 _ from
      (congrArg (fun z => Cell.post z (dualFold S Y)) (tensL_id _ _)).trans (Cell.post_id _ _),
      ← frontTrace_eq_rightTrace_bendL, hS.frontTrace_eq_backTrace]
    exact backTrace_congr S rfl rfl (eval_tri_heq f).symm
      (id_cell_heq rfl rfl (eval_tri_heq f)).symm
  refine congrArg h.endUnitEquiv (hg.trans (Eq.trans ?_ hf.symm))
  rw [← c.hom_inv_id, P.toPlanarPivotal.rightTrace_comp_comm, c.inv_hom_id]

end DouglasReutter.Reorder
