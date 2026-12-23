import Canon.AlgebraicTopology.Quasicategory.CommMon
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
import Mathlib.CategoryTheory.Category.ULift

/-!
# Products in the nerve of a category

The functors from a simplicial set `K` to the nerve of a category `D` are the nerve of the functors
from the homotopy category of `K` to `D`. So a product of `D` stays a product in the homotopy
category of the functors from any `K` to the nerve of `D`.

## Main results

* `ComplementaryLemmas.NerveProducts.isProductCone_of_isLimit`: products of `D` are product cones.
-/

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial SSet

noncomputable section

namespace ComplementaryLemmas.NerveProducts

section Functors

variable (K : SSet.{u})

/-- The product with `K` in the homotopy category is left adjoint to the functors from `K` to a
nerve. -/
def adjunctionFunctors : hoFunctor ⋙ tensorLeft (hoFunctor.obj K) ⊣ nerveFunctor ⋙ ihom K :=
  ((ihom.adjunction K).comp nerveAdjunction).ofNatIsoLeft <| NatIso.ofComponents
    (fun A => (Functor.Monoidal.μIso hoFunctor K A).symm) fun g =>
      ((Iso.comp_inv_eq _).2 (((Category.assoc _ _ _).trans
        ((Iso.inv_comp_eq _).2 (Functor.LaxMonoidal.μ_natural_right hoFunctor K g))).symm))

/-- The functors from `K` to the nerve of a category are the nerve of the functors from the homotopy
category of `K`. -/
def functorsIso : nerveFunctor ⋙ ihom K ≅ ihom (hoFunctor.obj K) ⋙ nerveFunctor :=
  (adjunctionFunctors K).rightAdjointUniq
    (nerveAdjunction.comp (ihom.adjunction (hoFunctor.obj K)))

/-- Evaluation, read in the homotopy category. -/
theorem counit_adjunctionFunctors (D : Cat.{u, u}) : (adjunctionFunctors K).counit.app D =
    Functor.LaxMonoidal.μ hoFunctor K _ ≫ hoFunctor.map ((ihom.ev K).app (nerveFunctor.obj D)) ≫
      nerveAdjunction.counit.app D := by
  simp only [adjunctionFunctors, Adjunction.ofNatIsoLeft_counit, Adjunction.comp_counit_app,
    NatTrans.comp_app, Functor.whiskerLeft_app, NatIso.ofComponents_inv_app, Iso.symm_inv,
    Functor.comp_obj]
  rfl

/-- Constant functors correspond to constant functors. -/
theorem const_comp_functorsIso (D : Cat.{u, u}) :
    curry (snd K (nerveFunctor.obj D)) ≫ (functorsIso K).hom.app D =
      nerveFunctor.map (curry (snd (hoFunctor.obj K) D)) := by
  apply ((nerveAdjunction.comp (ihom.adjunction (hoFunctor.obj K))).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, functorsIso]
  refine (congrArg (_ ≫ ·) (Adjunction.homEquiv_symm_rightAdjointUniq_hom_app
    (adjunctionFunctors K) (nerveAdjunction.comp (ihom.adjunction (hoFunctor.obj K))) D)).trans ?_
  rw [counit_adjunctionFunctors]
  have h1 : hoFunctor.obj K ◁ hoFunctor.map (curry (snd K (nerveFunctor.obj D))) ≫
      Functor.LaxMonoidal.μ hoFunctor K _ ≫ hoFunctor.map ((ihom.ev K).app (nerveFunctor.obj D)) =
        snd (hoFunctor.obj K) (hoFunctor.obj (nerveFunctor.obj D)) := by
    rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp, ← uncurry_eq, uncurry_curry,
      Functor.Monoidal.μ_snd]
  have h2 : hoFunctor.map (nerveFunctor.map (curry (snd (hoFunctor.obj K) D))) ≫
      nerveAdjunction.counit.app ((ihom (hoFunctor.obj K)).obj D) =
        nerveAdjunction.counit.app D ≫ curry (snd (hoFunctor.obj K) D) :=
    nerveAdjunction.counit.naturality _
  calc _ = snd (hoFunctor.obj K) (hoFunctor.obj (nerveFunctor.obj D)) ≫
        nerveAdjunction.counit.app D := by rw [← h1]; simp only [Category.assoc]; rfl
    _ = hoFunctor.obj K ◁ (nerveAdjunction.counit.app D ≫ curry (snd (hoFunctor.obj K) D)) ≫
        (ihom.ev (hoFunctor.obj K)).app D := by
      rw [← uncurry_eq, uncurry_natural_left, uncurry_curry]
      exact (whiskerLeft_snd _ _).symm
    _ = _ := by
      rw [← h2, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      exact ((Adjunction.homEquiv_counit (nerveAdjunction.comp (ihom.adjunction (hoFunctor.obj K)))
        (nerveFunctor.obj D) D (nerveFunctor.map (curry (snd (hoFunctor.obj K) D)))).trans
          (congrArg (_ ≫ ·) (Adjunction.comp_counit_app _ _ _))).symm

end Functors

/-- **Products in the nerve of a category.** A limit cone over a discrete diagram stays a limit in
the homotopy category of the functors from any simplicial set. -/
theorem isProductCone_of_isLimit (D : Type u) [Category.{u} D] {ι : Type}
    {F : Discrete ι ⥤ hoFunctor.obj (nerve D)} (c : Cone F) (hc : IsLimit c) : IsProductCone c := by
  intro K
  let G := hoFunctor.map (curry (snd K (nerveFunctor.obj (Cat.of D))))
  let e : hoFunctor.obj ((ihom K).obj (nerveFunctor.obj (Cat.of D))) ≅
      (ihom (hoFunctor.obj K)).obj (Cat.of D) :=
    hoFunctor.mapIso ((functorsIso K).app (Cat.of D)) ≪≫ asIso (nerveAdjunction.counit.app _)
  have h : G ≫ e.hom = nerveAdjunction.counit.app (Cat.of D) ≫
      curry (snd (hoFunctor.obj K) (Cat.of D)) := by
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((hoFunctor.map_comp _ _).symm.trans
      (congrArg hoFunctor.map (const_comp_functorsIso K (Cat.of D)))))).trans ?_
    exact nerveAdjunction.counit.naturality _
  have : e.hom.toFunctor.IsEquivalence := (Cat.equivOfIso e).isEquivalence_functor
  have : (nerveAdjunction.counit.app (Cat.of D)).toFunctor.IsEquivalence :=
    (Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of D)))).isEquivalence_functor
  have h' : G.toFunctor ⋙ e.hom.toFunctor = (nerveAdjunction.counit.app (Cat.of D)).toFunctor ⋙
      (curry (snd (hoFunctor.obj K) (Cat.of D))).toFunctor := congrArg Cat.Hom.toFunctor h
  have h1 : PreservesLimitsOfShape (Discrete ι) (nerveAdjunction.counit.app (Cat.of D)).toFunctor :=
    inferInstance
  have h2 : ReflectsLimitsOfShape (Discrete ι) e.hom.toFunctor := inferInstance
  have hl : IsLimit ((G.toFunctor ⋙ e.hom.toFunctor).mapCone c) := by
    rw [h']
    exact evaluationJointlyReflectsLimits _ fun k =>
      ((h1.preservesLimit (K := F)).preserves hc).some
  exact (h2.reflectsLimit (K := F ⋙ G.toFunctor)).reflects
    (hl.ofIsoLimit (Functor.mapConeMapCone c).symm)

/-- Product cones may be read through an isomorphism of simplicial sets. -/
theorem isProductCone_of_isIso {X Y : SSet.{u}} (φ : X ⟶ Y) [IsIso φ] {ι : Type}
    {F : Discrete ι ⥤ hoFunctor.obj X} {c : Cone F}
    (hc : IsProductCone ((hoFunctor.map φ).toFunctor.mapCone c)) : IsProductCone c := by
  intro K
  let Φ := (hoFunctor.map ((ihom K).map φ)).toFunctor
  have : Φ.IsEquivalence :=
    (Cat.equivOfIso (hoFunctor.mapIso ((ihom K).mapIso (asIso φ)))).isEquivalence_functor
  have key : (hoFunctor.map φ).toFunctor ⋙ (hoFunctor.map (curry (snd K Y))).toFunctor =
      (hoFunctor.map (curry (snd K X))).toFunctor ⋙ Φ := by
    refine congrArg Cat.Hom.toFunctor (((hoFunctor.map_comp _ _).symm.trans
      (congrArg hoFunctor.map ?_)).trans (hoFunctor.map_comp _ _))
    rw [← curry_natural_left, whiskerLeft_snd, curry_natural_right]
  have h : IsLimit (((hoFunctor.map φ).toFunctor ⋙
    (hoFunctor.map (curry (snd K Y))).toFunctor).mapCone c) :=
      (hc K).some.ofIsoLimit (Functor.mapConeMapCone c)
  rw [key] at h
  exact ⟨isLimitOfReflects Φ (h.ofIsoLimit (Functor.mapConeMapCone c).symm)⟩

/-- Product cones are limits in the homotopy category. -/
theorem nonempty_isLimit_of_isProductCone {X : SSet.{u}} {ι : Type}
    {F : Discrete ι ⥤ hoFunctor.obj X} {c : Cone F} (hc : IsProductCone c) :
    Nonempty (IsLimit c) := by
  have : IsIso (curry (snd (𝟙_ SSet.{u}) X)) := by
    refine ⟨⟨(λ_ _).inv ≫ (ihom.ev _).app X, ?_, uncurry_injective ?_⟩⟩
    · rw [leftUnitor_inv_naturality_assoc, whiskerLeft_curry_ihom_ev_app, ← leftUnitor_hom,
        Iso.inv_hom_id]
    · rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev, whiskerLeft_snd,
        ← leftUnitor_hom, Iso.hom_inv_id_assoc]
  have : (hoFunctor.map (curry (snd (𝟙_ SSet.{u}) X))).toFunctor.IsEquivalence :=
    (Cat.equivOfIso (asIso (hoFunctor.map (curry (snd (𝟙_ SSet.{u}) X))))).isEquivalence_functor
  exact ⟨isLimitOfReflects _ (hc (𝟙_ _)).some⟩

section Nerve

variable {C : Type u} [Category.{v} C]

/-- The nerve of a category is the nerve of a small category. -/
def nerveIsoAsSmall : nerve C ≅ nerve (AsSmall.{0} C) where
  hom := { app := fun _ => ↾fun X => (X ⋙ AsSmall.up : ComposableArrows (AsSmall.{0} C) _) }
  inv := { app := fun _ => ↾fun X => (X ⋙ AsSmall.down : ComposableArrows C _) }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- **Products in the nerve of a category** are the limits in its homotopy category. -/
theorem isProductCone_nerve_iff {ι : Type} {F : Discrete ι ⥤ hoFunctor.obj (nerve C)}
    {c : Cone F} : IsProductCone c ↔ Nonempty (IsLimit c) :=
  have : (hoFunctor.map (nerveIsoAsSmall (C := C)).hom).toFunctor.IsEquivalence :=
    (Cat.equivOfIso (hoFunctor.mapIso nerveIsoAsSmall)).isEquivalence_functor
  ⟨nonempty_isLimit_of_isProductCone, fun ⟨hc⟩ => isProductCone_of_isIso nerveIsoAsSmall.hom
    (isProductCone_of_isLimit (AsSmall.{0} C) _ (isLimitOfPreserves _ hc))⟩

end Nerve

end ComplementaryLemmas.NerveProducts
