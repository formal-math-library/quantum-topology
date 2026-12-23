import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeAdjoint
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.MonoidalProductOfSymmetric
import Canon.Lemmas.InfinityCat.Operators.DualPairAdjunction

/-!
# Free objects for the values of an integral transform

Let `T₀` be a family `(b, K) ↦ hB b ⊗ K` with values in an infinity-category equivalent to that
of a symmetric monoidal `E`.  At an object `m` with `hB m` dualisable the functor
`K ↦ R (T₀ (m, K))` has, for every right adjoint `R` of a functor `L`, the left adjoint
`c ↦ (hB m)^∨ ⊗ L c`; its units are the free objects (Ben-Zvi, Francis and Nadler, *Integral
transforms and Drinfeld centers*, proof of Theorem 4.14).

## Main results

* `InfinityCat.exists_leftAdjoint_familyValue_of_isDualPair`: the left adjoint and its formula.
* `InfinityCat.exists_leftAdjoint_familyValue`: the left adjoint.
* `InfinityCat.exists_isUniversalArrow_familyValue`: the free objects.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {E : SymmetricMonoidalInfinityCategory.{u}}
  {T : (underlying E.proj : SSet.{u}) ⊗ (underlying E.proj : SSet.{u}) ⟶ underlying E.proj}

/-- **The left adjoint of a value of a family of tensor products**: after the equivalence with
the underlying infinity-category it is the tensor product with a given dual after `L`. -/
theorem exists_leftAdjoint_familyValue_of_isDualPair (hT : E.IsTensorProduct T)
    [IsIso (associativeUnderlying E.proj)]
    [hE₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})]
    {V W : SSet.QCat.{u}} {X : SSet.{u}}
    {S : V.obj ⟶ (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})}
    (hS : IsEquivalence S)
    {T₀ : X ⊗ (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) ⟶ V.obj}
    {s : X ⟶ (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})}
    (hval : AreEquivalentMaps (T₀ ≫ S)
      (s ▷ _ ≫ (associativeUnderlying E.proj ⊗ₘ associativeUnderlying E.proj) ≫ T ≫
        inv (associativeUnderlying E.proj)))
    (m : X _⦋0⦌) (a' : (underlying E.proj : SSet.{u}) _⦋0⦌)
    (ha : IsDualPair (homotopyIndex E.proj)
      (Truncated.HomotopyCategory.mk ((associativeUnderlying E.proj).app _ (s.app _ m)).1)
      (Truncated.HomotopyCategory.mk a'.1))
    {L : W ⟶ V} {R : V ⟶ W} (adj : Adjunction L R) :
    ∃ F : W ⟶ (⟨_, hE₀⟩ : SSet.QCat.{u}), Nonempty (Adjunction F
      (ObjectProperty.homMk (lift (SSet.const m) (𝟙 _) ≫ T₀ ≫ R.hom) :
        (⟨_, hE₀⟩ : SSet.QCat.{u}) ⟶ W)) ∧
      AreNaturallyEquivalent (F.hom ≫ associativeUnderlying E.proj)
        (L.hom ≫ S ≫ associativeUnderlying E.proj ≫ lift (SSet.const a') (𝟙 _) ≫ T) := by
  have := E.isSymmetricMonoidal
  have : Quasicategory (underlying E.proj : SSet.{u}) := E.underlyingQCat.property
  have := V.property
  let U : SSet.QCat.{u} := ⟨_, hE₀⟩
  let e := associativeUnderlying E.proj
  let a := e.app _ (s.app _ m)
  obtain ⟨_⟩ := Operators.nonempty_exactPairing_of_isDualPair
    (Operators.isOperatorCategory_homotopyIndex E) (Operators.objColour a) (Operators.objColour a')
    ha
  obtain ⟨adjT⟩ := Operators.exists_adjunction_of_exactPairing hT a' a
  let ΦC : U ⟶ E.underlyingQCat := ObjectProperty.homMk e
  let ΦD : V ⟶ E.underlyingQCat := ObjectProperty.homMk (S ≫ e)
  have hΦC : IsEquivalence ΦC.hom := isEquivalence_of_isIso e
  have hΦD : IsEquivalence ΦD.hom := hS.comp hΦC
  let Tm : U ⟶ V := ObjectProperty.homMk (lift (SSet.const m) (𝟙 _) ≫ T₀)
  have hsq : AreNaturallyEquivalent (Tm.hom ≫ ΦD.hom)
      (ΦC.hom ≫ lift (SSet.const a) (𝟙 _) ≫ T) := by
    refine areNaturallyEquivalent_of_areEquivalentMaps ?_
    refine (AreEquivalentMaps.of_eq (by simp [Tm, ΦD]; rfl)).trans
      (((hval.precomp (lift (SSet.const m) (𝟙 _))).postcomp e).trans (.of_eq ?_))
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, lift_whiskerRight_assoc,
      lift_map_assoc, ΦC, ObjectProperty.homMk_hom, e, a]
    rw [comp_lift_assoc, const_comp, comp_const, Category.comp_id, Category.id_comp]
    rfl
  obtain ⟨Lm, ⟨adjm⟩, hLm⟩ := exists_leftAdjoint_square Tm adjT hΦC hΦD hsq
  obtain ⟨adj'⟩ := Adjunction.nonempty_comp adj adjm
  refine ⟨L ≫ Lm, ⟨?_⟩, AreNaturallyEquivalent.comp_left hLm L.hom⟩
  have e' : Tm ≫ R = (ObjectProperty.homMk (lift (SSet.const m) (𝟙 _) ≫ T₀ ≫ R.hom) : U ⟶ W) :=
    ObjectProperty.hom_ext _ (Category.assoc _ _ _)
  exact e' ▸ adj'

/-- **The left adjoint of a value of a family of tensor products.** -/
theorem exists_leftAdjoint_familyValue (hT : E.IsTensorProduct T)
    [IsIso (associativeUnderlying E.proj)]
    [hE₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})]
    {V W : SSet.QCat.{u}} {X : SSet.{u}}
    {S : V.obj ⟶ (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})}
    (hS : IsEquivalence S)
    {T₀ : X ⊗ (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) ⟶ V.obj}
    {s : X ⟶ (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})}
    (hval : AreEquivalentMaps (T₀ ≫ S)
      (s ▷ _ ≫ (associativeUnderlying E.proj ⊗ₘ associativeUnderlying E.proj) ≫ T ≫
        inv (associativeUnderlying E.proj)))
    (m : X _⦋0⦌) (hm : IsDualisable E.proj ((associativeUnderlying E.proj).app _ (s.app _ m)))
    {L : W ⟶ V} {R : V ⟶ W} (adj : Adjunction L R) :
    ∃ F : W ⟶ (⟨_, hE₀⟩ : SSet.QCat.{u}), Nonempty (Adjunction F
      (ObjectProperty.homMk (lift (SSet.const m) (𝟙 _) ≫ T₀ ≫ R.hom) :
        (⟨_, hE₀⟩ : SSet.QCat.{u}) ⟶ W)) := by
  obtain ⟨a', ha⟩ := hm
  obtain ⟨F, hF, -⟩ := exists_leftAdjoint_familyValue_of_isDualPair hT hS hval m a' ha adj
  exact ⟨F, hF⟩

/-- **Free objects for a value of a family of tensor products.** -/
theorem exists_isUniversalArrow_familyValue (hT : E.IsTensorProduct T)
    [IsIso (associativeUnderlying E.proj)]
    [hE₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})]
    {V W : SSet.QCat.{u}} {X : SSet.{u}}
    {S : V.obj ⟶ (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})}
    (hS : IsEquivalence S)
    {T₀ : X ⊗ (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) ⟶ V.obj}
    {s : X ⟶ (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})}
    (hval : AreEquivalentMaps (T₀ ≫ S)
      (s ▷ _ ≫ (associativeUnderlying E.proj ⊗ₘ associativeUnderlying E.proj) ≫ T ≫
        inv (associativeUnderlying E.proj)))
    (m : X _⦋0⦌) (hm : IsDualisable E.proj ((associativeUnderlying E.proj).app _ (s.app _ m)))
    {L : W ⟶ V} {R : V ⟶ W} (adj : Adjunction L R) (z : W.obj _⦋0⦌) :
    ∃ (K : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌)
      (e : Edge z ((lift (SSet.const m) (𝟙 _) ≫ T₀ ≫ R.hom).app _ K)),
      IsUniversalArrow (lift (SSet.const m) (𝟙 _) ≫ T₀ ≫ R.hom) e := by
  obtain ⟨F, ⟨adjF⟩⟩ := exists_leftAdjoint_familyValue hT hS hval m hm adj
  obtain ⟨e, -, he⟩ := adjF.isUnitTransformation.2.2 z
  exact ⟨F.hom.app _ z, e, he⟩

end InfinityCat
