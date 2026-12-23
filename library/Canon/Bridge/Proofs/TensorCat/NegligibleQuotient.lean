/-
The quotient by negligible morphisms in the two parts of the library.
-/
import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.TensorCat.QuotientLift
import Canon.Other.Proofs.Category.NegligibleQuotient.Subcategory
import Canon.Other.Proofs.Lemmas.Category.NegligibleQuotient.Functor
import Canon.Other.Proofs.Lemmas.Category.Ribbon.FunctorTrace
import Canon.TensorCat.QuotientBraided

/-!
# Quotients by negligible morphisms in the two parts of the library

Let `T` be a spherical braided category with a ribbon structure `θ` whose trace is the trace of
the pivotal structure, and let `Φ : T ⥤ T'` be a linear ribbon equivalence with a ribbon category
of the other part of the library.  A morphism is negligible in `T` exactly when its image is negligible in
`T'`, so `Φ` descends to a linear ribbon equivalence of the quotient of `T` by its negligible
tensor ideal with `Canon.NegligibleQuotient T'`.

## Main results

* `TensorCat.map_eq_zero_iff_mem_negligible`: negligibility is preserved and reflected.
* `TensorCat.exists_equivalence_negligibleQuotient`: the equivalence of the quotients.
* `TensorCat.exists_equivalence_of_isQuotientSubcategory`: a quotient subcategory on all objects of
  `T'` is equivalent to the quotient of `T`.
-/

universe w v u v' u' v'' u''

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {k : Type w} [Field k]
  {T : Type u} [Category.{v} T] [Preadditive T] [Linear k T] [MonoidalCategory T]
  [MonoidalPreadditive T] [MonoidalLinear k T] [BraidedCategory T] [RightRigidCategory T]
  [PivotalCategoryB T] [CategoryTheory.IsSpherical T]
  {θ : 𝟭 T ≅ 𝟭 T} (hθ : IsRibbon θ)
  (htr : ∀ {X : T} (f : X ⟶ X), ribbonTrace θ f = PivotalCategoryB.leftTrace f)
  {T' : Type u'} [Category.{v'} T'] [Preadditive T'] [Linear k T'] [MonoidalCategory T']
  [MonoidalPreadditive T'] [MonoidalLinear k T'] [BraidedCategory T'] [RightRigidCategory T']
  [Canon.RibbonCategory T'] (Φ : T ⥤ T') [Φ.Braided] [Φ.Additive] [Φ.Linear k] [Φ.IsEquivalence]
  (hΦ : ∀ X : T, Φ.map (θ.hom.app X) = (Canon.RibbonCategory.twist (Φ.obj X)).hom)

open Functor.LaxMonoidal Functor.OplaxMonoidal

include hθ htr hΦ in
omit [MonoidalPreadditive T'] [MonoidalLinear k T'] [Φ.Linear k] [Linear k T'] in
/-- A ribbon equivalence preserves and reflects negligible morphisms. -/
theorem isNegligible_map_iff_mem_negligible {X Y : T} (f : X ⟶ Y) :
    Canon.IsNegligible (Φ.map f) ↔ f ∈ (TensorIdeal.negligible k T).hom X Y := by
  let _ := toOtherRibbonCategory θ hθ
  have hF : Canon.IsRibbonFunctor Φ := ⟨Functor.LaxBraided.braided, hΦ⟩
  have key : ∀ g : Y ⟶ X, Canon.catTrace (Φ.map g ≫ Φ.map f) = 0 ↔
      PivotalCategoryB.leftTrace (f ≫ g) = 0 := fun g => by
    rw [← Φ.map_comp, ← hF.map_catTrace, catTrace_toOtherRibbonCategory hθ, ribbonTrace_comm, htr]
    constructor
    · intro h
      apply Φ.map_injective
      rw [Φ.map_zero, ← cancel_mono (η Φ), ← cancel_epi (ε Φ), h, Limits.zero_comp,
        Limits.comp_zero]
    · intro h
      rw [h, Φ.map_zero, Limits.zero_comp, Limits.comp_zero]
  rw [TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero]
  refine ⟨fun h g => (key g).1 (h _), fun h g => ?_⟩
  obtain ⟨g, rfl⟩ := Φ.map_surjective g
  exact (key g).2 (h g)

include hθ htr hΦ in
omit [MonoidalLinear k T'] [Φ.Linear k] [Linear k T'] in
/-- The class of the image of a morphism vanishes exactly when the morphism is negligible. -/
theorem map_eq_zero_iff_mem_negligible {X Y : T} (f : X ⟶ Y) :
    (Canon.NegligibleQuotient.functor T').map (Φ.map f) = 0 ↔
      f ∈ (TensorIdeal.negligible k T).hom X Y := by
  rw [← isNegligible_map_iff_mem_negligible hθ htr Φ hΦ f,
    ← (Canon.NegligibleQuotient.functor T').map_zero, Canon.NegligibleQuotient.map_eq_map_iff,
    sub_zero]

include hθ htr hΦ in
/-- A linear ribbon equivalence descends to the quotients by negligible morphisms. -/
theorem exists_equivalence_negligibleQuotient :
    ∃ (Ψ : (TensorIdeal.negligible k T).Quotient ⥤ Canon.NegligibleQuotient T') (_ : Ψ.Braided),
      Ψ.IsEquivalence ∧ Ψ.Additive ∧ Ψ.Linear k ∧
      ∀ X, Ψ.map ((TensorIdeal.Quotient.natIsoId (TensorIdeal.negligible k T) θ).hom.app X) =
        (Canon.RibbonCategory.twist (Ψ.obj X)).hom := by
  let P := Canon.NegligibleQuotient.functor T'
  let _ : P.Braided :=
    { (Canon.NegligibleQuotient.functorMonoidal : P.Monoidal) with
      braided := Canon.NegligibleQuotient.isRibbonFunctor_functor.map_braiding }
  have : P.Linear k := Canon.NegligibleQuotient.functor_linear k
  have h0 : ∀ {X Y : T} (f : X ⟶ Y), f ∈ (TensorIdeal.negligible k T).hom X Y →
      (Φ ⋙ P).map f = 0 := fun f hf => (map_eq_zero_iff_mem_negligible hθ htr Φ hΦ f).2 hf
  refine ⟨TensorIdeal.lift _ (Φ ⋙ P) h0, TensorIdeal.liftBraided _ (Φ ⋙ P) h0, ?_,
    inferInstance, inferInstance, fun X => congrArg P.map (hΦ X.as)⟩
  exact TensorIdeal.lift_isEquivalence _ (Φ ⋙ P) h0
    (fun f hf => (map_eq_zero_iff_mem_negligible hθ htr Φ hΦ f).1 hf)
    (fun g => by
      obtain ⟨g, rfl⟩ := P.map_surjective g
      obtain ⟨f, rfl⟩ := Φ.map_surjective g
      exact ⟨f, rfl⟩)
    (fun Y => ⟨Φ.objPreimage Y.as, ⟨P.mapIso (Φ.objObjPreimageIso Y.as)⟩⟩)

include hθ htr hΦ in
/-- The quotient subcategory of `T'` on all objects is equivalent to the quotient of `T`. -/
theorem exists_equivalence_of_isQuotientSubcategory {P : ObjectProperty T'} (hP : ∀ X, P X)
    {C : Type u''} [Category.{v''} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [Canon.RibbonCategory C]
    (hC : Canon.IsQuotientSubcategory k P C) :
    ∃ (F : C ⥤ (TensorIdeal.negligible k T).Quotient) (_ : F.Braided),
      F.IsEquivalence ∧ F.Additive ∧ F.Linear k ∧
      ∀ X, F.map (Canon.RibbonCategory.twist X).hom =
        (TensorIdeal.Quotient.natIsoId (TensorIdeal.negligible k T) θ).hom.app (F.obj X) := by
  obtain ⟨F₀, hM, hrib, hadd, hlin, hfull, hfaith, himg⟩ := hC
  obtain ⟨Ψ, hΨb, hΨe, hΨa, hΨl, hΨt⟩ := exists_equivalence_negligibleQuotient (k := k) hθ htr Φ hΦ
  have : F₀.EssSurj := ⟨fun Y => (himg Y).2 ⟨Y.as, hP _, ⟨Iso.refl _⟩⟩⟩
  have : F₀.IsEquivalence := {}
  let _ : F₀.Braided := { hM with braided := hrib.map_braiding }
  let e := Ψ.asEquivalence
  let _ : e.functor.Braided := hΨb
  have : e.functor.Additive := hΨa
  have : e.functor.Linear k := hΨl
  let _ : e.inverse.Braided := inverseBraided e
  refine ⟨F₀ ⋙ e.inverse, inferInstance, inferInstance, inferInstance, inferInstance, fun X => ?_⟩
  apply e.functor.map_injective
  have h2 := hΨt (e.inverse.obj (F₀.obj X))
  have h3 := Canon.RibbonCategory.twist_naturality (e.counitIso.hom.app (F₀.obj X))
  refine Eq.trans ?_ h2.symm
  refine (cancel_mono (e.counitIso.app (F₀.obj X)).hom).1 ?_
  refine Eq.trans ?_ h3
  rw [Functor.comp_map, hrib.map_twist]
  exact e.counitIso.hom.naturality _

end TensorCat
