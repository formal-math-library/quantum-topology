import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Over

/-!
# Extension by zero is exact

Let `G : C ⥤ Over X` be a representably flat and continuous functor from a site to the localisation
of a site at an object `X`, for example the functor from the étale schemes over `X` to all schemes
over `X`. The restriction of sheaves from the second site to the first one has a left adjoint, the
extension by zero. If the second site has enough points, then the left adjoint is exact. For the
restriction of a skyscraper sheaf is a product of skyscraper sheaves.

## Main results

* `CategoryTheory.GrothendieckTopology.Point.injective_restriction_skyscraper`: the restriction of
  an injective skyscraper sheaf is injective.
* `CategoryTheory.GrothendieckTopology.preservesMonomorphisms_leftAdjoint`: the left adjoint of the
  restriction preserves monomorphisms.
-/

universe w v v' v'' u u' u''

open CategoryTheory Limits Opposite

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} (Φ : Point.{w} K)

/-- The projections of a skyscraper sheaf are compatible with restriction. -/
theorem skyscraperSheaf_map_π {A : Type u''} [Category.{v''} A] [HasProducts.{w} A] {M : A}
    {V V' : D} (f : V' ⟶ V) (v : Φ.fiber.obj V') :
    (Φ.skyscraperSheafFunctor.obj M).obj.map f.op ≫ Pi.π (fun _ ↦ M) v =
      Pi.π (fun _ ↦ M) (Φ.fiber.map f v) :=
  (Pi.map'_comp_π (f := fun _ ↦ M) (g := fun _ ↦ M) _ (fun _ ↦ 𝟙 M) v).trans (Category.comp_id _)

variable [LocallySmall.{w} D] [EssentiallySmall.{w} C] {X : D} (G : C ⥤ Over X)
  [RepresentablyFlat G] [G.IsContinuous J (K.over X)]

variable (J) in
/-- A point of the second site and an element of its fibre at `X` give a point of the first site. -/
def localComap (t : Φ.fiber.obj X) : Point.{w} J :=
  have : InitiallySmall.{w} (G ⋙ (Φ.over t).fiber).Elements := initiallySmall_of_essentiallySmall _
  (Φ.over t).comap G (Functor.isContinuous_iff_coverPreserving.1 inferInstance)

variable {A : Type u''} [Category.{v''} A] [HasProducts.{w} A] [HasColimitsOfSize.{w, w} A]
  [AB5OfSize.{w, w} A] [HasFiniteLimits A]

variable (J) in
/-- The restriction of an injective skyscraper sheaf is injective. -/
theorem injective_restriction_skyscraper {M : A} [Injective M] :
    Injective ((G.sheafPushforwardContinuous A J (K.over X)).obj ((K.overPullback A X).obj
      (Φ.skyscraperSheafFunctor.obj M))) where
  factors {P Q} φ i _ := by
    let Ψ (t : Φ.fiber.obj X) := Φ.localComap J G t
    let N := (G.sheafPushforwardContinuous A J (K.over X)).obj ((K.overPullback A X).obj
      (Φ.skyscraperSheafFunctor.obj M))
    have hN {U V : C} (f : U ⟶ V) (x : Φ.fiber.obj (G.obj U).left) :
        N.obj.map f.op ≫ Pi.π (fun _ ↦ M) x = Pi.π (fun _ ↦ M) (Φ.fiber.map (G.map f).left x) :=
      skyscraperSheaf_map_π Φ (G.map f).left x
    let ψ (t : Φ.fiber.obj X) : (Ψ t).sheafFiber.obj P ⟶ M :=
      (Ψ t).presheafFiberDesc (fun U x ↦ φ.hom.app (op U) ≫ Pi.π (fun _ ↦ M) x.1) fun U V f x ↦
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (φ.hom.naturality f.op)).trans
          ((Category.assoc _ _ _).trans (congrArg (φ.hom.app _ ≫ ·) (hN f x.1))))
    let χ (t : Φ.fiber.obj X) : (Ψ t).sheafFiber.obj Q ⟶ M :=
      Injective.factorThru (ψ t) ((Ψ t).sheafFiber.map i)
    have hχ (t : Φ.fiber.obj X) : (Ψ t).sheafFiber.map i ≫ χ t = ψ t :=
      Injective.comp_factorThru _ _
    let ξ {U : C} (x : Φ.fiber.obj (G.obj U).left) (t : Φ.fiber.obj X)
        (h : Φ.fiber.map (G.obj U).hom x = t) : Q.obj.obj (op U) ⟶ M :=
      (Ψ t).toPresheafFiber U ⟨x, h⟩ Q.obj ≫ χ t
    have hξ {U V : C} (f : U ⟶ V) (x : Φ.fiber.obj (G.obj U).left) (t t' : Φ.fiber.obj X)
        (h : Φ.fiber.map (G.obj U).hom x = t)
        (h' : Φ.fiber.map (G.obj V).hom (Φ.fiber.map (G.map f).left x) = t') :
        Q.obj.map f.op ≫ ξ x t h = ξ (Φ.fiber.map (G.map f).left x) t' h' := by
      obtain rfl : t = t' := h.symm.trans ((congr(Φ.fiber.map $(Over.w (G.map f)) x)).symm.trans
        (congr($(Φ.fiber.map_comp (G.map f).left (G.obj V).hom) x).trans h'))
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ χ t)
        ((Ψ t).toPresheafFiber_w f ⟨x, h⟩ Q.obj))
    let ζ (U : Cᵒᵖ) : Q.obj.obj U ⟶ N.obj.obj U := Pi.lift fun x ↦ ξ x _ rfl
    have hζ (U : Cᵒᵖ) (x : Φ.fiber.obj (G.obj U.unop).left) :
        ζ U ≫ Pi.π (fun _ ↦ M) x = ξ x _ rfl := Pi.lift_π _ _
    refine ⟨⟨{
      app U := ζ U
      naturality U V f := Pi.hom_ext _ _ fun x ↦ ?_ }⟩, ?_⟩
    · refine (Category.assoc _ _ _).trans ((congrArg (Q.obj.map f ≫ ·) (hζ V x)).trans ?_)
      refine (hξ f.unop x _ _ rfl rfl).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact ((congrArg (ζ U ≫ ·) (hN f.unop x)).trans (hζ U _)).symm
    · ext U : 3
      refine Pi.hom_ext _ _ fun x ↦ ?_
      refine (Category.assoc _ _ _).trans ((congrArg (i.hom.app U ≫ ·) (hζ U x)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ χ _)
        ((Ψ _).toPresheafFiber_naturality i.hom _ _).symm).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hχ _)).trans ?_)
      exact (Ψ _).toPresheafFiber_presheafFiberDesc _ _ _ _

end CategoryTheory.GrothendieckTopology.Point

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] [EssentiallySmall.{w} C] {D : Type u'} [Category.{v'} D]
  [LocallySmall.{w} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D} {X : D}
  {G : C ⥤ Over X} [RepresentablyFlat G] [G.IsContinuous J (K.over X)]

variable {R : Type w} [Ring R] [K.HasSheafCompose (CategoryTheory.forget (ModuleCat.{w} R))]

/-- If the second site has enough points, then a left adjoint of the restriction of sheaves of
modules from it to the first site preserves monomorphisms. -/
theorem preservesMonomorphisms_leftAdjoint {P : ObjectProperty (Point.{w} K)}
    (hP : P.IsConservativeFamilyOfPoints)
    {L : Sheaf J (ModuleCat.{w} R) ⥤ Sheaf K (ModuleCat.{w} R)}
    (adj : L ⊣ K.overPullback (ModuleCat.{w} R) X ⋙
      G.sheafPushforwardContinuous (ModuleCat.{w} R) J (K.over X)) : L.PreservesMonomorphisms where
  preserves {F F'} i _ := by
    have h := hP.jointlyReflectMonomorphisms (ModuleCat.{w} R)
    rw [h.mono_iff]
    intro Φ
    have : (Φ.obj.skyscraperSheafFunctor (A := ModuleCat.{w} R) ⋙
        K.overPullback (ModuleCat.{w} R) X ⋙
          G.sheafPushforwardContinuous (ModuleCat.{w} R) J (K.over X)).PreservesInjectiveObjects :=
      ⟨fun _ ↦ Φ.obj.injective_restriction_skyscraper J G⟩
    have := Functor.preservesMonomorphisms_of_adjunction_of_preservesInjectiveObjects
      (adj.comp (Φ.obj.skyscraperSheafAdjunction (A := ModuleCat.{w} R)))
    exact (L ⋙ Φ.obj.sheafFiber).map_mono i

end CategoryTheory.GrothendieckTopology
