import Canon.RepresentationTheory.GeometricLanglands.HeckeEigen.Induction
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# Bimodules over two monoidal categories

Two kinds of category `D` on which a monoidal category `A` acts on the left and a monoidal category
`R` on the right, so that the actions commute.

* `D` is monoidal and the actions are `p a ⊗ N` and `N ⊗ q r`, for monoidal functors `p` and `q`.
* `D` consists of the functors `N : I ⥤ V` on a thin category, with values in a monoidal category.
  An object `r` acts by `N ↦ T r ⋙ N`, for functors `T r` from `I` to itself that compose like the
  objects `r` and lie over a functor `p : I ⥤ J`.  A functor `A : J ⥤ V` acts by `(p ⋙ A) ⊗ N`.

Examples: sheaves on a discrete space `X × Bun`, with the modifications of a bundle at a point of
`X` and the sheaves on `X`.

## Main definitions

* `ComplementaryLemmas.HeckeFusion.tensorBimodule`: the first kind.
* `ComplementaryLemmas.HeckeFusion.reindexBimodule`: the second kind.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalRightAction MonoidalLeftAction

namespace ComplementaryLemmas.HeckeFusion

attribute [local instance] endofunctorMonoidalCategory

section Tensor

variable {A R D : Type*} [Category A] [MonoidalCategory A] [Category R] [MonoidalCategory R]
  [Category D] [MonoidalCategory D]

/-- The right action of `R` on `D` by `N ⊗ q r`, for a monoidal functor `q`. -/
abbrev tensorAction (q : R ⥤ D) [q.Monoidal] : MonoidalRightAction R D :=
  actionOfMonoidalFunctorToEndofunctor (q ⋙ tensoringRight D)

/-- The actions `p a ⊗ N` and `N ⊗ q r` commute. -/
abbrev tensorBimodule (p : A ⥤ D) [p.Monoidal] (q : R ⥤ D) [q.Monoidal] :
    letI := tensorAction q
    letI := MonoidalLeftAction.ofMonoidalFunctor D p
    BimoduleAction A R D :=
  letI := tensorAction q
  letI := MonoidalLeftAction.ofMonoidalFunctor D p
  { middleAssoc := fun a N r => α_ (p.obj a) N (q.obj r)
    middleAssoc_naturality_left := fun f N r => associator_naturality_left (p.map f) N (q.obj r)
    middleAssoc_naturality_mid := fun a _ _ g r =>
      associator_naturality_middle (p.obj a) g (q.obj r)
    middleAssoc_naturality_right := fun a N _ _ f =>
      associator_naturality_right (p.obj a) N (q.map f)
    pentagon_left := fun a a' N r => by
      change (α_ _ _ _).hom ≫ Functor.OplaxMonoidal.δ p a a' ▷ (N ⊗ q.obj r) ≫ (α_ _ _ _).hom =
        (Functor.OplaxMonoidal.δ p a a' ▷ N ≫ (α_ _ _ _).hom) ▷ q.obj r ≫ (α_ _ _ _).hom ≫
          p.obj a ◁ (α_ (p.obj a') N (q.obj r)).hom
      simp
    pentagon_right := fun a N r r' => by
      change (α_ _ _ _).hom ≫ p.obj a ◁ (N ◁ Functor.OplaxMonoidal.δ q r r' ≫ (α_ _ _ _).inv) =
        ((p.obj a ⊗ N) ◁ Functor.OplaxMonoidal.δ q r r' ≫ (α_ _ _ _).inv) ≫
          (α_ (p.obj a) N (q.obj r)).hom ▷ q.obj r' ≫ (α_ _ _ _).hom
      simp
    triangle_left := fun N r => by
      change (α_ _ _ _).hom ≫ Functor.OplaxMonoidal.η p ▷ (N ⊗ q.obj r) ≫ (λ_ _).hom =
        (Functor.OplaxMonoidal.η p ▷ N ≫ (λ_ N).hom) ▷ q.obj r
      simp
    triangle_right := fun a N => by
      change (α_ _ _ _).hom ≫ p.obj a ◁ (N ◁ Functor.OplaxMonoidal.η q ≫ (ρ_ N).hom) =
        (p.obj a ⊗ N) ◁ Functor.OplaxMonoidal.η q ≫ (ρ_ _).hom
      simp }

end Tensor

section Reindexing

variable {R I J V : Type*} [Category R] [MonoidalCategory R] [Category I] [Quiver.IsThin I]
  [Category V]

/-- Parallel maps of a thin category have the same image. -/
theorem map_eq_map (N : I ⥤ V) {i j : I} (f g : i ⟶ j) : N.map f = N.map g :=
  congrArg N.map (Subsingleton.elim f g)

/-- Reindexing along the functors `T r` is monoidal in `r` when they compose like the objects
`r`. -/
abbrev reindexMonoidal (T : R ⥤ I ⥤ I) (e : T.obj (𝟙_ R) ≅ 𝟭 I)
    (m : ∀ r s, T.obj (r ⊗ s) ≅ T.obj s ⋙ T.obj r) :
    (T ⋙ Functor.whiskeringLeft I I V).CoreMonoidal where
  εIso := NatIso.ofComponents (fun N => Functor.isoWhiskerRight e.symm N) fun f => by
    ext i
    simp
  μIso r s := NatIso.ofComponents (fun N => Functor.isoWhiskerRight (m r s).symm N) fun f => by
    ext i
    simp
  μIso_hom_natural_left f r := by
    ext N i
    simpa [← Functor.map_comp] using map_eq_map N _ _
  μIso_hom_natural_right r f := by
    ext N i
    simpa [← Functor.map_comp] using map_eq_map N _ _
  associativity r s t := by
    ext N i
    simpa [← Functor.map_comp] using map_eq_map N _ _
  left_unitality r := by
    ext N i
    simpa [← Functor.map_comp] using (N.map_id _).symm.trans (map_eq_map N _ _)
  right_unitality r := by
    ext N i
    simpa [← Functor.map_comp] using (N.map_id _).symm.trans (map_eq_map N _ _)

/-- The right action of `R` on the functors `I ⥤ V` by reindexing along the functors `T r`. -/
abbrev reindexAction (T : R ⥤ I ⥤ I) (e : T.obj (𝟙_ R) ≅ 𝟭 I)
    (m : ∀ r s, T.obj (r ⊗ s) ≅ T.obj s ⋙ T.obj r) : MonoidalRightAction R (I ⥤ V) :=
  letI := (reindexMonoidal (V := V) T e m).toMonoidal
  actionOfMonoidalFunctorToEndofunctor (T ⋙ Functor.whiskeringLeft I I V)

variable [Category J] [Quiver.IsThin J] [MonoidalCategory V]

/-- Reindexing along a functor over `J` leaves a tensor factor that comes from `J` unchanged. -/
abbrev reindexMiddle (T : R ⥤ I ⥤ I) (p : I ⥤ J) (h : ∀ r, T.obj r ⋙ p ≅ p) (A : J ⥤ V)
    (N : I ⥤ V) (r : R) : T.obj r ⋙ ((p ⋙ A) ⊗ N) ≅ (p ⋙ A) ⊗ (T.obj r ⋙ N) :=
  NatIso.ofComponents
    (fun i => whiskerRightIso (A.mapIso ((h r).app i)) (N.obj ((T.obj r).obj i))) fun {i j} f => by
      change (A.map (p.map ((T.obj r).map f)) ⊗ₘ N.map ((T.obj r).map f)) ≫
          A.map ((h r).hom.app j) ▷ N.obj ((T.obj r).obj j) =
        A.map ((h r).hom.app i) ▷ N.obj ((T.obj r).obj i) ≫
          (A.map (p.map f) ⊗ₘ N.map ((T.obj r).map f))
      rw [MonoidalCategory.tensorHom_def', MonoidalCategory.tensorHom_def, Category.assoc,
        ← comp_whiskerRight, ← A.map_comp, ← comp_whiskerRight_assoc, ← A.map_comp,
        whisker_exchange]
      exact congrArg (fun u => u ▷ _ ≫ _) (map_eq_map A _ _)

/-- The action by reindexing over `J` commutes with the action of the functors `J ⥤ V`. -/
abbrev reindexBimodule (T : R ⥤ I ⥤ I) (e : T.obj (𝟙_ R) ≅ 𝟭 I)
    (m : ∀ r s, T.obj (r ⊗ s) ≅ T.obj s ⋙ T.obj r) (p : I ⥤ J) (h : ∀ r, T.obj r ⋙ p ≅ p) :
    letI := reindexAction (V := V) T e m
    letI := MonoidalLeftAction.ofMonoidalFunctor (I ⥤ V) ((Functor.whiskeringLeft I J V).obj p)
    BimoduleAction (J ⥤ V) R (I ⥤ V) :=
  letI := reindexAction (V := V) T e m
  letI := MonoidalLeftAction.ofMonoidalFunctor (I ⥤ V) ((Functor.whiskeringLeft I J V).obj p)
  { middleAssoc := fun A N r => reindexMiddle T p h A N r
    middleAssoc_naturality_left := fun {A A'} f N r => NatTrans.ext (funext fun i => by
      change f.app (p.obj ((T.obj r).obj i)) ▷ N.obj ((T.obj r).obj i) ≫
          A'.map ((h r).hom.app i) ▷ N.obj ((T.obj r).obj i) =
        A.map ((h r).hom.app i) ▷ N.obj ((T.obj r).obj i) ≫
          f.app (p.obj i) ▷ N.obj ((T.obj r).obj i)
      rw [← comp_whiskerRight, ← comp_whiskerRight]
      exact congrArg (· ▷ _) (f.naturality ((h r).hom.app i)).symm)
    middleAssoc_naturality_mid := fun A {N N'} g r => NatTrans.ext (funext fun i => by
      change A.obj (p.obj ((T.obj r).obj i)) ◁ g.app ((T.obj r).obj i) ≫
          A.map ((h r).hom.app i) ▷ N'.obj ((T.obj r).obj i) =
        A.map ((h r).hom.app i) ▷ N.obj ((T.obj r).obj i) ≫
          A.obj (p.obj i) ◁ g.app ((T.obj r).obj i)
      exact whisker_exchange _ _)
    middleAssoc_naturality_right := fun A N {r r'} f => NatTrans.ext (funext fun i => by
      change (A.map (p.map ((T.map f).app i)) ⊗ₘ N.map ((T.map f).app i)) ≫
          A.map ((h r').hom.app i) ▷ N.obj ((T.obj r').obj i) =
        A.map ((h r).hom.app i) ▷ N.obj ((T.obj r).obj i) ≫
          A.obj (p.obj i) ◁ N.map ((T.map f).app i)
      rw [MonoidalCategory.tensorHom_def', Category.assoc, ← comp_whiskerRight, ← A.map_comp,
        whisker_exchange]
      exact congrArg (fun u => u ▷ _ ≫ _) (map_eq_map A _ _))
    pentagon_left := fun A A' N r => NatTrans.ext (funext fun i => by
      change (A.map ((h r).hom.app i) ⊗ₘ A'.map ((h r).hom.app i)) ▷ N.obj ((T.obj r).obj i) ≫
          𝟙 (A.obj (p.obj i) ⊗ A'.obj (p.obj i)) ▷ N.obj ((T.obj r).obj i) ≫ (α_ _ _ _).hom =
        (𝟙 (A.obj (p.obj ((T.obj r).obj i)) ⊗ A'.obj (p.obj ((T.obj r).obj i))) ▷ _ ≫
          (α_ _ _ _).hom) ≫ A.map ((h r).hom.app i) ▷ (_ ⊗ _) ≫
            A.obj (p.obj i) ◁ A'.map ((h r).hom.app i) ▷ N.obj ((T.obj r).obj i)
      simp [MonoidalCategory.tensorHom_def])
    pentagon_right := fun A N r r' => NatTrans.ext (funext fun i => by
      change A.map ((h (r ⊗ r')).hom.app i) ▷ N.obj ((T.obj (r ⊗ r')).obj i) ≫
          A.obj (p.obj i) ◁ N.map ((m r r').hom.app i) =
        (A.map (p.map ((m r r').hom.app i)) ⊗ₘ N.map ((m r r').hom.app i)) ≫
          A.map ((h r).hom.app ((T.obj r').obj i)) ▷ N.obj ((T.obj r).obj ((T.obj r').obj i)) ≫
            A.map ((h r').hom.app i) ▷ N.obj ((T.obj r).obj ((T.obj r').obj i))
      have key (X : V) : A.map ((h (r ⊗ r')).hom.app i) ▷ X =
          A.map (p.map ((m r r').hom.app i)) ▷ X ≫
            A.map ((h r).hom.app ((T.obj r').obj i)) ▷ X ≫ A.map ((h r').hom.app i) ▷ X := by
        rw [← comp_whiskerRight, ← comp_whiskerRight]
        exact congrArg (· ▷ X) ((map_eq_map A _ (_ ≫ _ ≫ _)).trans
          ((A.map_comp _ _).trans (congrArg (_ ≫ ·) (A.map_comp _ _))))
      rw [MonoidalCategory.tensorHom_def', Category.assoc, ← whisker_exchange, key]
      rfl)
    triangle_left := fun N r => NatTrans.ext (funext fun i => by
      change 𝟙 (𝟙_ V) ▷ N.obj ((T.obj r).obj i) ≫ 𝟙 (𝟙_ V) ▷ _ ≫ (λ_ _).hom =
        𝟙 (𝟙_ V) ▷ _ ≫ (λ_ (N.obj ((T.obj r).obj i))).hom
      simp)
    triangle_right := fun A N => NatTrans.ext (funext fun i => by
      change A.map ((h (𝟙_ R)).hom.app i) ▷ N.obj ((T.obj (𝟙_ R)).obj i) ≫
          A.obj (p.obj i) ◁ N.map (e.hom.app i) =
        (A.map (p.map (e.hom.app i)) ⊗ₘ N.map (e.hom.app i))
      rw [MonoidalCategory.tensorHom_def]
      exact congrArg (fun u => u ▷ _ ≫ _) (map_eq_map A _ _)) }

end Reindexing

end ComplementaryLemmas.HeckeFusion
