/-
The central functor of a braided category over itself on ind-objects given by filtered diagrams.
-/
import Canon.Lemmas.CategoryTheory.IndDiagram.Center
import Canon.Lemmas.PrTensor.RegularFunctorLaws

/-!
# The regular central functor on filtered diagrams

A braided category `C` is central over itself by the functor `(X, Y) ↦ X ⊗ Y` to its Drinfeld
centre. Applied to diagrams it is the same functor of the braided category of diagrams.

* `CategoryTheory.IndDiagram.regularIso`, `CategoryTheory.IndDiagram.isMonoidal_regularIso`.
-/

universe v u

namespace CategoryTheory.IndDiagram

open MonoidalCategory Functor.LaxMonoidal PrTensorLemmas

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

theorem uncurry_regularFunctor_map {p q : C × C} (f : p ⟶ q) :
    (Functor.uncurry.obj (centralCurry (regularFunctor C))).map f = f.1 ▷ p.2 ≫ q.1 ◁ f.2 :=
  (uncurry_centralCurry_map _ f).trans (tensorHom_def f.1 f.2)

/-- Both functors send a pair of diagrams to the diagram of the tensor products. -/
noncomputable def regularIsoApp (p : IndDiagram C × IndDiagram C) :
    (centralFunctor (regularFunctor C)).obj p ≅ (regularFunctor (IndDiagram C)).obj p where
  hom := Center.Hom.mk (level (X := mapObj₂ (centralCurry (regularFunctor C)) p.1 p.2)
      (Y := p.1 ⊗ p.2) (fun i => i) (fun _ => 𝟙 _) fun u => ⟨u, (Category.comp_id _).trans
        ((uncurry_regularFunctor_map C _).trans (Category.id_comp _).symm)⟩)
    fun U => hom_ext fun i => congrArg Point.mk
      (show 𝟙 _ ▷ _ ≫ (((regularFunctor C).obj (p.1.F.obj i.1.1, p.2.F.obj i.1.2)).2.β
        (U.F.obj i.2)).hom = (((regularFunctor C).obj (p.1.F.obj i.1.1, p.2.F.obj i.1.2)).2.β
          (U.F.obj i.2)).hom ≫ _ ◁ 𝟙 _ by simp)
  inv := Center.Hom.mk (level (X := p.1 ⊗ p.2)
      (Y := mapObj₂ (centralCurry (regularFunctor C)) p.1 p.2) (fun i => i) (fun _ => 𝟙 _)
      fun u => ⟨u, (Category.comp_id _).trans
        ((uncurry_regularFunctor_map C _).symm.trans (Category.id_comp _).symm)⟩)
    fun U => hom_ext fun i => congrArg Point.mk
      (show 𝟙 _ ▷ _ ≫ (((regularFunctor C).obj (p.1.F.obj i.1.1, p.2.F.obj i.1.2)).2.β
        (U.F.obj i.2)).hom = (((regularFunctor C).obj (p.1.F.obj i.1.1, p.2.F.obj i.1.2)).2.β
          (U.F.obj i.2)).hom ≫ _ ◁ 𝟙 _ by simp)
  hom_inv_id := Center.ext _ _ (hom_ext fun _ => congrArg Point.mk (Category.id_comp _))
  inv_hom_id := Center.ext _ _ (hom_ext fun _ => congrArg Point.mk (Category.id_comp _))

theorem rep_regularIsoApp (p : IndDiagram C × IndDiagram C) (i : p.1.J) (j : p.2.J) :
    Rep (X := mapObj₂ (centralCurry (regularFunctor C)) p.1 p.2) (Y := p.1 ⊗ p.2) (j := (i, j))
      (k := (i, j)) (regularIsoApp C p).hom.f (𝟙 (p.1.F.obj i ⊗ p.2.F.obj j)) :=
  rfl

/-- The central functor of a braided category over itself, applied to diagrams, is the central
functor of the category of diagrams over itself. -/
noncomputable def regularIso :
    centralFunctor (regularFunctor C) ≅ regularFunctor (IndDiagram C) :=
  NatIso.ofComponents (regularIsoApp C) fun {p q} s => Center.ext _ _ (hom_ext fun i => by
    obtain ⟨_, f, hf⟩ := exists_rep s.1 i.1
    obtain ⟨_, g, hg⟩ := exists_rep s.2 i.2
    exact ((rep_uncurry_centralCurry_map _ hf hg).comp (rep_regularIsoApp C q _ _)).eq
      ((rep_regularIsoApp C p _ _).comp (rep_tensorHom hf hg))
      ((Category.comp_id _).trans (Category.id_comp _).symm))

theorem rep_tensorμ (p q : IndDiagram C × IndDiagram C) (i : p.1.J) (j : p.2.J) (k : q.1.J)
    (l : q.2.J) :
    Rep (X := (p.1 ⊗ p.2) ⊗ q.1 ⊗ q.2) (Y := (p.1 ⊗ q.1) ⊗ p.2 ⊗ q.2) (j := ((i, j), (k, l)))
      (k := ((i, k), (j, l))) (@tensorμ _ _ _ (reverseBraiding _) p.1 p.2 q.1 q.2)
      (@tensorμ _ _ _ (reverseBraiding _) (p.1.F.obj i) (p.2.F.obj j) (q.1.F.obj k)
        (q.2.F.obj l)) :=
  rfl

attribute [local instance] regularFunctorMonoidal in
/-- The isomorphism of the two central functors is monoidal. -/
instance isMonoidal_regularIso : NatTrans.IsMonoidal (regularIso C).hom where
  unit := Center.ext _ _ (hom_ext fun _ =>
    ((rep_centralUnit (regularFunctor C)).comp (rep_regularIsoApp C (𝟙_ _) _ _)).eq
      (.congr (regularFunctor_ε_f (IndDiagram C)) rfl)
      ((Category.comp_id _).trans (regularFunctor_ε_f C)))
  tensor p q := Center.ext _ _ (hom_ext fun i =>
    ((rep_centralTensorator (regularFunctor C) p q i.1.1 i.1.2 i.2.1 i.2.2).comp
      (rep_regularIsoApp C (p ⊗ q) _ _)).eq
        ((rep_tensorHom (rep_regularIsoApp C p _ _) (rep_regularIsoApp C q _ _)).comp
          (.congr (regularFunctor_μ_f (IndDiagram C) p q) (rep_tensorμ C p q _ _ _ _)))
        ((Category.comp_id _).trans ((regularFunctor_μ_f C _ _).trans
          ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm)))

end CategoryTheory.IndDiagram
