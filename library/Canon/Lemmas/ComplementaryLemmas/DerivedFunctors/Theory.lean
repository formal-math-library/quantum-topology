import Canon.AlgebraicGeometry.Perfectoid.Diamond.SixFunctor.SheafTheory
import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Counits
import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.ProperMaps

/-!
# Derived categories of functors, as a sheaf theory

Let `Φ` send presheaves of categories to small categories, such that open subsheaves become full
subcategories closed under targets. Then the derived categories of functors from `Φ X` to vector
spaces form a sheaf theory.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry.Perfectoid
  AlgebraicGeometry.Perfectoid.PerfdData

universe w u v w' w''

noncomputable section

namespace ComplementaryLemmas.DerivedFunctors

variable (k : Type w) [Field k] [∀ X : Cat.{w, w}, HasDerivedCategory.{w''} (X ⥤ ModuleCat.{w} k)]

variable {C : Type u} [Category.{v} C] (P : PerfdData.{u, v, w'} C)
  (sm : CohomologicalSmoothness C) (Φ : (Cᵒᵖ ⥤ Cat.{v, v}) ⥤ Cat.{w, w})

/-- The functor of a composite is the composite of the functors. -/
def compIso {X Y Z : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (e : f ≫ g = h) :
    (Φ.map f).toFunctor ⋙ (Φ.map g).toFunctor ≅ (Φ.map h).toFunctor :=
  eqToIso (by subst e; exact (congrArg Cat.Hom.toFunctor (Φ.map_comp f g)).symm)

/-- The functor from the category of an open subsheaf. -/
abbrev inclusion {F : Cᵒᵖ ⥤ Type v} (U : Subfunctor F) :
    Φ.obj (U.toFunctor ⋙ typeToCat) ⥤ Φ.obj (F ⋙ typeToCat) :=
  (Φ.map (Functor.whiskerRight U.ι typeToCat)).toFunctor

variable (hΦ : ∀ {F : Cᵒᵖ ⥤ Type v} (U : Subfunctor F), P.IsOpenSubfunctor U →
    ((inclusion Φ U).Full ∧ (inclusion Φ U).Faithful) ∧
      PreservesFiniteLimits ((inclusion Φ U).lan : (_ ⥤ ModuleCat.{w} k) ⥤ _))

/-- The extension by zero from an open subsheaf. -/
def openExtension {F : Cᵒᵖ ⥤ Type v} (U : Subfunctor F) (hU : P.IsOpenSubfunctor U) :
    Sheaves k (Φ.obj (U.toFunctor ⋙ typeToCat)) ⥤ Sheaves k (Φ.obj (F ⋙ typeToCat)) :=
  have := (hΦ U hU).2
  lowerShriek k (inclusion Φ U)

/-- The extension by zero is left adjoint to restriction. -/
def openExtensionAdj {F : Cᵒᵖ ⥤ Type v} (U : Subfunctor F) (hU : P.IsOpenSubfunctor U) :
    openExtension k P Φ hΦ U hU ⊣ restrict k (inclusion Φ U) :=
  have := (hΦ U hU).2
  lowerShriekAdj k (inclusion Φ U)

/-- The counit of the extension by zero from `U'` becomes invertible on a smaller open `U`. -/
lemma isIso_restrict_openExtension {F : Cᵒᵖ ⥤ Type v}
    {U U' : ObjectProperty.FullSubcategory (P.IsOpenSubfunctor (F := F))} (f : U ⟶ U')
    (A : Sheaves k (Φ.obj (F ⋙ typeToCat))) :
    IsIso ((restrict k (inclusion Φ U.obj)).map
      ((openExtensionAdj k P Φ hΦ U'.obj U'.property).counit.app A)) :=
  have := (hΦ U'.obj U'.property).2
  have := (hΦ U'.obj U'.property).1.1
  have := (hΦ U'.obj U'.property).1.2
  isIso_restrict_counit k
    (Φ.map (Functor.whiskerRight (Subfunctor.homOfLe (leOfHom f.hom)) typeToCat)).toFunctor
    (inclusion Φ U'.obj) (inclusion Φ U.obj)
    (compIso Φ (Functor.whiskerRight (Subfunctor.homOfLe (leOfHom f.hom)) typeToCat)
      (Functor.whiskerRight U'.obj.ι typeToCat) _ rfl) A

/-- The sheaf theory of derived categories of functors on the categories `Φ X`, with the restriction
as exceptional pullback. -/
def theory (hs : ∀ {W : Cᵒᵖ ⥤ Type v} {Y : Cᵒᵖ ⥤ Cat.{v, v}} (p : W ⋙ typeToCat ⟶ Y)
    (O : Subfunctor W) (hO : P.IsOpenSubfunctor O),
    P.IsSmoothChart sm (Functor.whiskerRight O.ι typeToCat ≫ p) →
    (∀ (T : C) (t : Y.obj (op T)),
      P.IsProper (Y.fiberProj (Functor.whiskerRight p Cat.objects) t)) →
    Nonempty (openExtension k P Φ hΦ O hO ⋙ lowerStar k (Φ.map p).toFunctor ⊣
      restrict k (Φ.map (Functor.whiskerRight O.ι typeToCat ≫ p)).toFunctor)) :
    P.SheafTheory sm fun X => Sheaves k (Φ.obj X) where
  pullback f := restrict k (Φ.map f).toFunctor
  pullbackId X := restrictId k _ (Cat.Hom.toNatIso (eqToIso (Φ.map_id X)))
  pullbackComp f g := restrictComp k _ _ _ (compIso Φ f g _ rfl)
  pushforward f := lowerStar k (Φ.map f).toFunctor
  adj f := lowerStarAdj k (Φ.map f).toFunctor
  extZero := openExtension k P Φ hΦ
  extZeroAdj := openExtensionAdj k P Φ hΦ
  supported F := counits _ (isIso_restrict_openExtension k P Φ hΦ (F := F))
  supportedIso _ := Iso.refl _
  supported_map h := NatTrans.ext (funext fun A =>
    (congrArg (_ ≫ ·) (Category.id_comp _)).trans
      ((counitsMap_comp _ (isIso_restrict_openExtension k P Φ hΦ) h A).trans
        (Category.id_comp _).symm))
  shriek g _ := restrict k (Φ.map g).toFunctor
  shriekComp h g g'' e _ _ _ := restrictComp k _ _ _ (compIso Φ h g g'' e)
  nonempty_adj_shriek := hs

variable {sm}

/-- The sheaf theory of derived categories of representations of the groupoids of points over `c`,
an object without proper covers and with finitely many maps to every object of the site. -/
def pointTheory (k : Type v) [Field k]
    [∀ X : Cat.{v, v}, HasDerivedCategory.{w''} (X ⥤ ModuleCat.{v} k)] {c : C}
    (hfin : ∀ T, Finite (c ⟶ T)) (hc : ∀ R ∈ P.vTopology c, R (𝟙 c)) :
    P.SheafTheory sm fun X => Sheaves k ((points c).obj X) :=
  theory k P sm (points c) (fun U _ => ⟨⟨full_points_ι c U, faithful_points_map c _⟩,
    preservesFiniteLimits_points_ι c k U⟩) fun p O _ _ hp =>
      have := faithful_points_map c p
      have := preservesFiniteLimits_points_ι c k O
      ⟨compactSupportAdj k ((points c).map p).toFunctor
        (fun y => finite_fibre_of_isProper p y hfin hc (hp c y.of)) _ _ (compIso _ _ p _ rfl)⟩

end ComplementaryLemmas.DerivedFunctors
