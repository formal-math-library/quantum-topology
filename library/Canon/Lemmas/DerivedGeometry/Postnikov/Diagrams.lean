import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveModel
import Canon.Lemmas.DerivedGeometry.Postnikov.Comparison
import Canon.Lemmas.DerivedGeometry.Postnikov.Functorial
import Canon.Lemmas.InfinityCat.FunctorFamily

/-!
# Postnikov cones as families over semifree algebras

The Postnikov cone and the cones of its square-zero squares are functors of a semifree algebra.
So they give families of diagrams of animated algebras over the nerve of semifree algebras under a
given one, whose members are the cones along which descent is asked.

## Main definitions and results

* `DerivedGeometry.StrictSemifree`: semifree algebras and maps of algebras.
* `DerivedGeometry.towerCones`, `DerivedGeometry.squareCones`: the functors.
* `DerivedGeometry.coneFamily`, `DerivedGeometry.coneFamily_at`: the family of a functor of cones.
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

variable (k) in
/-- Semifree algebras and maps of algebras, as a category. -/
abbrev StrictSemifree : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun A : CommDGAlgCat.{u} k => IsSemifree A

/-- A semifree algebra is connective. -/
theorem StrictSemifree.deg_eq_bot (S : StrictSemifree k) :
    ∀ i < 0, S.obj.obj.deg i = ⊥ := fun i hi =>
  (Submodule.eq_bot_iff _).2 fun a ha => eq_zero_of_isSemifree_of_neg S.property i hi a ha

/-- Equal maps of algebras have equal values. -/
theorem apply_eq_of_eq {A A' : CommDGAlgCat.{u} k} {f g : A ⟶ A'} (h : f = g) (x : A.obj.carrier) :
    f.hom.toAlgHom x = g.hom.toAlgHom x :=
  congrArg (fun F : A ⟶ A' => F.hom.toAlgHom x) h

/-- A map of cones over a map of diagrams, as a map of their shapes with the apex. -/
def coneNat {J : Type} [SmallCategory J] {D D' : J ⥤ CommDGAlgCat.{u} k} {c : Cone D}
    {c' : Cone D'} (η : D ⟶ D') (a : c.pt ⟶ c'.pt)
    (h : ∀ j, c.π.app j ≫ η.app j = a ≫ c'.π.app j) : coneFunctor c ⟶ coneFunctor c' where
  app
    | WithInitial.star => a
    | WithInitial.of j => η.app j
  naturality x y f := by
    match x, y, f with
    | WithInitial.star, WithInitial.star, _ =>
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    | WithInitial.star, WithInitial.of j, _ => exact h j
    | WithInitial.of _, WithInitial.of _, f => exact η.naturality _

/-- The cones of the Postnikov towers, as a functor. -/
def towerCones : StrictSemifree k ⥤ (WithInitial ℕᵒᵖ ⥤ CommDGAlgCat.{u} k) where
  obj S := coneFunctor (postnikovCone S.deg_eq_bot)
  map {S S'} f := coneNat
    (NatTrans.ofOpSequence (fun n => postnikovNat S.deg_eq_bot S'.deg_eq_bot f.hom n) fun n => by
      simp only [Functor.ofOpSequence_map_homOfLE_succ]
      exact (postnikovNat_step _ _ _ n).symm)
    f.hom fun j => postnikovMap_postnikovNat _ _ f.hom j.unop
  map_id S := by
    refine NatTrans.ext (funext fun x => ?_)
    match x with
    | WithInitial.star => rfl
    | WithInitial.of j => exact postnikovNat_id _ j.unop
  map_comp {S S' S''} f g := by
    refine NatTrans.ext (funext fun x => ?_)
    match x with
    | WithInitial.star => rfl
    | WithInitial.of j => exact postnikovNat_comp _ _ f.hom _ g.hom j.unop

/-- The maps of the square of step `n` given by a map of algebras. -/
def squareNat (n : ℕ) {S S' : StrictSemifree k} (f : S ⟶ S') :
    cospan (postnikovSquareZero S.deg_eq_bot n).toBase
        (postnikovSquareZero S.deg_eq_bot n).bottom ⟶
      cospan (postnikovSquareZero S'.deg_eq_bot n).toBase
        (postnikovSquareZero S'.deg_eq_bot n).bottom where
  app
    | WalkingCospan.left => SquareZeroIdeals.coverNat _
        (map_mem_postnikovSquareZero_ker _ S'.deg_eq_bot f.hom n)
    | WalkingCospan.right => DGQuotient.quotientNat _ _ _
        (map_mem_postnikovSquareZero_ann _ S'.deg_eq_bot f.hom n)
    | WalkingCospan.one => SquareZeroIdeals.baseNat _
        (map_mem_postnikovSquareZero_ker _ S'.deg_eq_bot f.hom n)
        (map_mem_postnikovSquareZero_ann _ S'.deg_eq_bot f.hom n)
  naturality x y g := by
    cases g with
    | id => simp
    | term j =>
      cases j
      · exact SquareZeroIdeals.toBase_baseNat _
          (map_mem_postnikovSquareZero_ker _ S'.deg_eq_bot f.hom n)
          (map_mem_postnikovSquareZero_ann _ S'.deg_eq_bot f.hom n)
      · exact SquareZeroIdeals.bottom_baseNat _
          (map_mem_postnikovSquareZero_ker _ S'.deg_eq_bot f.hom n)
          (map_mem_postnikovSquareZero_ann _ S'.deg_eq_bot f.hom n)

/-- The cones of the squares of step `n`, as a functor. -/
def squareCones (n : ℕ) : StrictSemifree k ⥤ (WithInitial WalkingCospan ⥤ CommDGAlgCat.{u} k) where
  obj S := coneFunctor (postnikovSquareZero S.deg_eq_bot n).squareCone
  map {S S'} f := coneNat (squareNat n f)
    (postnikovNat S.deg_eq_bot S'.deg_eq_bot f.hom (n + 1)) fun j => by
      match j with
      | WalkingCospan.left =>
        exact SquareZeroIdeals.incl_coverNat _
          (map_mem_postnikovSquareZero_ker _ S'.deg_eq_bot f.hom n)
      | WalkingCospan.right =>
        exact DGQuotient.commQuotientMap_quotientNat _ _ _
          (map_mem_postnikovSquareZero_ann _ S'.deg_eq_bot f.hom n)
      | WalkingCospan.one =>
        exact (Category.assoc _ _ _).trans ((congrArg
          ((postnikovSquareZero S.deg_eq_bot n).incl ≫ ·) (SquareZeroIdeals.toBase_baseNat _
            (map_mem_postnikovSquareZero_ker _ S'.deg_eq_bot f.hom n)
            (map_mem_postnikovSquareZero_ann _ S'.deg_eq_bot f.hom n))).trans
          (SquareZeroIdeals.incl_coverNat_assoc _
            (map_mem_postnikovSquareZero_ker _ S'.deg_eq_bot f.hom n) _))
  map_id S := by
    refine NatTrans.ext (funext fun x => ?_)
    match x with
    | WithInitial.star => exact postnikovNat_id _ _
    | WithInitial.of WalkingCospan.left =>
      exact hom_ext_apply fun c => by
        refine (postnikovSquareZero S.deg_eq_bot n).cover_ext ?_ ?_ <;>
          exact apply_eq_of_eq (postnikovNat_id _ _) _
    | WithInitial.of WalkingCospan.right =>
      exact DGQuotient.hom_ext (hom_ext_apply fun x => congrArg
        (DGQuotient.commQuotientMap _).hom.toAlgHom
        (apply_eq_of_eq (postnikovNat_id _ _) x))
    | WithInitial.of WalkingCospan.one =>
      refine DGQuotient.hom_ext (hom_ext_apply fun c => congrArg
        (postnikovSquareZero S.deg_eq_bot n).toBase.hom.toAlgHom ?_)
      refine (postnikovSquareZero S.deg_eq_bot n).cover_ext ?_ ?_ <;>
        exact apply_eq_of_eq (postnikovNat_id _ _) _
  map_comp {S S' S''} f g := by
    refine NatTrans.ext (funext fun x => ?_)
    match x with
    | WithInitial.star => exact postnikovNat_comp _ _ f.hom _ g.hom _
    | WithInitial.of WalkingCospan.left =>
      exact hom_ext_apply fun c => by
        refine (postnikovSquareZero S''.deg_eq_bot n).cover_ext ?_ ?_ <;>
          exact apply_eq_of_eq (postnikovNat_comp _ _ f.hom _ g.hom _) _
    | WithInitial.of WalkingCospan.right =>
      exact DGQuotient.hom_ext (hom_ext_apply fun x => congrArg
        (DGQuotient.commQuotientMap _).hom.toAlgHom
        (apply_eq_of_eq (postnikovNat_comp _ _ f.hom _ g.hom _) x))
    | WithInitial.of WalkingCospan.one =>
      refine DGQuotient.hom_ext (hom_ext_apply fun c => congrArg
        (postnikovSquareZero S''.deg_eq_bot n).toBase.hom.toAlgHom ?_)
      refine (postnikovSquareZero S''.deg_eq_bot n).cover_ext ?_ ?_ <;>
        exact apply_eq_of_eq (postnikovNat_comp _ _ f.hom _ g.hom _) _

variable [Algebra ℚ k]

/-- The semifree resolution, as a functor to the simplicial category of semifree algebras. -/
def resolveFunctor : CommDGAlgCat.{u} k ⥤ (semifreeAlgebras k).Obj where
  obj := resolvedAlgebra
  map f := homOfMap (X := resolvedAlgebra _) (Y := resolvedAlgebra _) (resolutionMap f)
  map_id A := (congrArg (homOfMap (X := resolvedAlgebra _) (Y := resolvedAlgebra _))
    (resolutionMap_id A)).trans homOfMap_id
  map_comp f g := (congrArg (homOfMap (X := resolvedAlgebra _) (Y := resolvedAlgebra _))
    (resolutionMap_comp f g)).trans
      (homOfMap_comp (X := resolvedAlgebra _) (Y := resolvedAlgebra _) (Z := resolvedAlgebra _)
        _ _)

variable {J : Type} [SmallCategory J] {S₀ : StrictSemifree k}

/-- The index of the parameters of a family of cones. -/
abbrev semifreeIndex (S₀ : StrictSemifree k) : SSet.{u + 1} :=
  nerve (AsSmall.{u + 1} (Under S₀))

/-- The family of diagrams of animated algebras of a functor of cones. -/
def coneFamily (F : Under S₀ ⥤ (WithInitial J ⥤ CommDGAlgCat.{u} k)) :
    nerve (AsSmall.{u + 1} (WithInitial J)) ⊗ semifreeIndex S₀ ⟶ animatedAlgebras k :=
  CoherentNerve.nerveFamily (C := (semifreeAlgebras k).Obj) (AsSmall.down ⋙ F.flip ⋙
    (Functor.whiskeringLeft _ _ _).obj AsSmall.down ⋙
      (Functor.whiskeringRight _ _ _).obj (resolveFunctor (k := k))) ≫ toAnimated k

/-- A member of the family is the resolved diagram. -/
theorem coneFamily_at (F : Under S₀ ⥤ (WithInitial J ⥤ CommDGAlgCat.{u} k)) (S : Under S₀) :
    lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj S) :
      (semifreeIndex S₀) _⦋0⦌)) ≫ coneFamily F = resolvedDiagram (F.obj S) := by
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ toAnimated k) (CoherentNerve.nerveFamily_at _ (AsSmall.up.obj S))).trans ?_)
  rfl

end DerivedGeometry

end
