import Canon.CategoryTheory.Functor.FreeDiagram
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Order.Fin.Basic

universe v₁ v₂ u₁ u₂

open CategoryTheory Limits Opposite

namespace CategoryTheory

section General

variable (I : Type u₁) [Category.{v₁} I] (M : Type u₂) [Category.{v₂} M]

/-- `U` is faithful: a map of `I`-diagrams is determined by its components.
Catalogue: ht-con-the-forgetful-functor-u-and-its-right-adjoint-g. -/
theorem forgetToDiscrete_faithful : (forgetToDiscrete I M).Faithful := by
  constructor
  intro X Y f g h
  ext i
  exact congrArg (fun α => NatTrans.app α ⟨i⟩) h

/-- `U` reflects isomorphisms: a map of `I`-diagrams that is an isomorphism at every object is
an isomorphism of diagrams.
Catalogue: ht-con-the-forgetful-functor-u-and-its-right-adjoint-g. -/
theorem forgetToDiscrete_reflectsIsomorphisms : (forgetToDiscrete I M).ReflectsIsomorphisms := by
  constructor
  intro X Y f hf
  have : ∀ i : I, IsIso (f.app i) := fun i =>
    inferInstanceAs (IsIso (((forgetToDiscrete I M).map f).app ⟨i⟩))
  exact NatIso.isIso_of_isIso_app f

/-- On the summand at the spot `i`, the transpose under `F ⊣ U` of a family `g : A → U X` is the
transpose of `g_i` under Mathlib's `F_i ⊣ ev_i`.
Catalogue: ht-con-adjunction-f-u-between-m-ob-i-and-m-i. -/
theorem freeDiagramAdjunction_ι_homEquiv_symm
    [∀ a b : I, HasCoproductsOfShape (a ⟶ b) M] [HasCoproductsOfShape I M]
    (A : Discrete I ⥤ M) (X : I ⥤ M) (g : A ⟶ (forgetToDiscrete I M).obj X) (i : I) :
    Limits.Sigma.ι (fun j : I => (evaluationLeftAdjoint M j).obj (A.obj ⟨j⟩)) i ≫
        ((freeDiagramAdjunction I M).homEquiv A X).symm g =
      ((evaluationAdjunctionRight M i).homEquiv (A.obj ⟨i⟩) X).symm (g.app ⟨i⟩) := by
  rw [freeDiagramAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact Limits.Sigma.ι_desc _ i

/-- On the factor at the spot `i`, the transpose under `U ⊣ CF` of a family `f : U X → W` is the
transpose of `f_i` under Mathlib's `ev_i ⊣ CF_i`.
Catalogue: ht-con-total-co-free-functor-cf-m-ob-i-m-i-and-the-quillen-pair-u-c. -/
theorem cofreeDiagramAdjunction_homEquiv_π
    [∀ a b : I, HasProductsOfShape (a ⟶ b) M] [HasProductsOfShape I M]
    (X : I ⥤ M) (W : Discrete I ⥤ M) (f : (forgetToDiscrete I M).obj X ⟶ W) (i : I) :
    (cofreeDiagramAdjunction I M).homEquiv X W f ≫
        Limits.Pi.π (fun j : I => (evaluationRightAdjoint M j).obj (W.obj ⟨j⟩)) i =
      (evaluationAdjunctionLeft M i).homEquiv X (W.obj ⟨i⟩) (f.app ⟨i⟩) := by
  rw [cofreeDiagramAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact Limits.Pi.lift_π _ i

end General

section Arrow

/-- On the arrow `0 → 1`, the free diagram on the family inhabited at `0` and empty at `1` is
inhabited at `1`: the value at `0` is pushed forward along `0 → 1`.
Catalogue: ht-con-free-diagram-f-i-a-generated-by-a-at-spot-i. -/
theorem freeDiagram_arrow_obj_one_nonempty :
    Nonempty (((freeDiagram (Fin 2) Type).obj
      (Discrete.functor fun i : Fin 2 => (i ⟶ 0))).obj 1) :=
  ⟨(Limits.Sigma.ι (fun j : Fin 2 => (evaluationLeftAdjoint Type j).obj
      ((Discrete.functor fun i : Fin 2 => (i ⟶ 0)).obj ⟨j⟩)) 0).app 1
    (Limits.Sigma.ι (fun _ : (0 : Fin 2) ⟶ 1 => ((0 : Fin 2) ⟶ 0)) (homOfLE (by decide))
      (𝟙 (0 : Fin 2)))⟩

/-- On the arrow `0 → 1`, the free diagram on the family empty at `0` and inhabited at `1` is
empty at `0`: nothing is pulled back against `0 → 1`.
Catalogue: ht-con-free-diagram-f-i-a-generated-by-a-at-spot-i. -/
theorem freeDiagram_arrow_obj_zero_isEmpty :
    IsEmpty (((freeDiagram (Fin 2) Type).obj
      ((forgetToDiscrete (Fin 2) Type).obj (coyoneda.obj (op (1 : Fin 2))))).obj 0) :=
  ⟨fun x => absurd (leOfHom (((freeDiagramAdjunction (Fin 2) Type).counit.app
    (coyoneda.obj (op (1 : Fin 2)))).app 0 x : (1 : Fin 2) ⟶ 0)) (by decide)⟩

/-- On the arrow `0 → 1`, the co-free diagram on the family empty at `0` and inhabited at `1` is
inhabited at `1`: the value at `1` needs only the arrows out of `1`.
Catalogue: ht-con-total-co-free-functor-cf-m-ob-i-m-i-and-the-quillen-pair-u-c. -/
theorem cofreeDiagram_arrow_obj_one_nonempty :
    Nonempty (((cofreeDiagram (Fin 2) Type).obj
      ((forgetToDiscrete (Fin 2) Type).obj (coyoneda.obj (op (1 : Fin 2))))).obj 1) :=
  ⟨((cofreeDiagramAdjunction (Fin 2) Type).unit.app (coyoneda.obj (op (1 : Fin 2)))).app 1
    (𝟙 (1 : Fin 2))⟩

/-- On the arrow `0 → 1`, the co-free diagram on the family inhabited at `0` and empty at `1` is
empty at `0`: its value at `0` has a factor `W_1` for the arrow `0 → 1`.
Catalogue: ht-con-total-co-free-functor-cf-m-ob-i-m-i-and-the-quillen-pair-u-c. -/
theorem cofreeDiagram_arrow_obj_zero_isEmpty :
    IsEmpty (((cofreeDiagram (Fin 2) Type).obj
      (Discrete.functor fun i : Fin 2 => (i ⟶ 0))).obj 0) :=
  ⟨fun x => absurd (leOfHom (((Limits.Pi.π (fun j : Fin 2 => (evaluationRightAdjoint Type j).obj
      ((Discrete.functor fun i : Fin 2 => (i ⟶ 0)).obj ⟨j⟩)) 1).app 0 ≫
    Limits.Pi.π (fun _ : (0 : Fin 2) ⟶ 1 => ((1 : Fin 2) ⟶ 0)) (homOfLE (by decide))) x :
      (1 : Fin 2) ⟶ 0)) (by decide)⟩

end Arrow

end CategoryTheory
