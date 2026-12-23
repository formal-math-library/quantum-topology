/-
Comparisons along paths in a restricted functor and after a morphism.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reading.ComapElements
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ElementPairs

/-!
# Images of comparisons along paths

Comparisons along paths are kept from a restricted functor to the functor and along a morphism of
objects.

* `DiskFunctor.Elements.pathCompare_comap`: comparisons along paths of a restriction.
* `postHom`, `pathCompare_postHom`: comparisons followed by a morphism.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.Elements

universe w vC uC vC' uC'

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {C' : Type uC'} [Category.{vC'} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {hC' : ContinuousComp C'} {P : C → Prop} {P' : C' → Prop}
  {G : DiskFunctor.{w, w + 1} hC' P'} {Φ : C ⥤ C'}
  {hΦ : ∀ X Y : C, Continuous fun f : X ⟶ Y => Φ.map f} {hP : ∀ X, P X → P' (Φ.obj X)}

variable {U : (G.comap (hC := hC) Φ hΦ hP).Elements}

/-- Comparisons along paths are carried along. -/
theorem pathCompare_comap {X : {X : C // P X}} {a b : (G.comap (hC := hC) Φ hΦ hP).obj X}
    (n : U ⟶ ⟨X, a⟩) (n' : U ⟶ ⟨X, b⟩) [IsIso (Hom.fibre (Y := ⟨X, a⟩) n)]
    [IsIso (Hom.fibre (Y := ⟨X, b⟩) n')]
    (γ : Path (Hom.base (Y := ⟨X, a⟩) n) (Hom.base (Y := ⟨X, b⟩) n')) :
    (pathCompare n n' γ).hom =
      (pathCompare (W := comapElement U) (X := comapObj Φ hP X) (a := a) (b := b) (comapHom n)
        (comapHom n') (γ.map (hΦ _ _))).hom := by
  refine (pathCompare_eq (W := comapElement U) (X := comapObj Φ hP X) (a := a) (b := b)
    (n := comapHom n) (n' := comapHom n') (γ.map (hΦ _ _)) ?_).symm
  exact ((congrArg (_ ≫ ·) (comapHom_lift (pathCompare n n' γ).hom).symm).trans
    (comapHom_comp (move n γ) _).symm).trans (congrArg comapHom (move_comp_lift_pathCompare γ))

end FactorizationHomology.Bridge.DiskFunctor.Elements

namespace FactorizationHomology.Bridge.DiskFunctor.Elements

universe v u vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P}
  {X Y : {X : C // P X}}

/-- The morphism of an object over a morphism to its image. -/
def postHom (f : X.1 ⟶ Y.1) (a : F.obj X) :
    (⟨X, a⟩ : F.Elements) ⟶ ⟨Y, (F.app f).obj a⟩ :=
  ⟨f, 𝟙 _⟩

instance isIso_postHom (f : X.1 ⟶ Y.1) (a : F.obj X) : IsIso (Hom.fibre (postHom f a)) :=
  inferInstanceAs (IsIso (𝟙 ((F.app f).obj a)))

/-- It is natural. -/
@[reassoc]
theorem lift_postHom (f : X.1 ⟶ Y.1) {a b : F.obj X} (φ : a ⟶ b) :
    lift φ ≫ postHom f b = postHom f a ≫ lift ((F.app f).map φ) := by
  refine (lift_comp φ _).trans (Eq.trans ?_ (comp_lift _ _).symm)
  exact congrArg (Hom.mk (X := (⟨X, a⟩ : F.Elements)) (Y := ⟨Y, (F.app f).obj b⟩) f)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- A comparison followed by a morphism is the image of the comparison. -/
theorem pathCompare_postHom {W : F.Elements} {a b : F.obj X} {n : W ⟶ ⟨X, a⟩} {n' : W ⟶ ⟨X, b⟩}
    [IsIso (Hom.fibre (Y := ⟨X, a⟩) n)] [IsIso (Hom.fibre (Y := ⟨X, b⟩) n')]
    (γ : Path (Hom.base (Y := ⟨X, a⟩) n) (Hom.base (Y := ⟨X, b⟩) n')) (f : X.1 ⟶ Y.1)
    (δ : Path (Hom.base (n ≫ postHom f a))
      (Hom.base (Y := ⟨Y, (F.app f).obj b⟩) (n' ≫ postHom f b)))
    (ht : ∀ t, δ t = γ t ≫ f) :
    (pathCompare (n ≫ postHom f a) (n' ≫ postHom f b) δ).hom =
      (F.app f).map (pathCompare n n' γ).hom := by
  refine pathCompare_eq δ ?_
  rw [show move (n ≫ postHom f a) δ = move n γ ≫ postHom f a from
    (move_ext rfl δ (pathPostcomp hC γ _ rfl rfl)
      (fun t => (ht t).trans (pathPostcomp_apply hC _ _ _ _ t).symm)).trans (move_comp n _ γ).symm,
    Category.assoc, ← lift_postHom, ← Category.assoc, move_comp_lift_pathCompare]

end FactorizationHomology.Bridge.DiskFunctor.Elements

end
