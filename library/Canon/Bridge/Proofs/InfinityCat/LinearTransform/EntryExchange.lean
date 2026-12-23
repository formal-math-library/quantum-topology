import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeCounit
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ModuleAction
import Canon.Lemmas.CategoryTheory.Adjunction.ExchangeEquivalence
import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.InfinityCat.Operators.StrictSquareBaseChange

/-!
# Exchange maps on entries from base change in a commutative square

A commutative square `A ⟶ B ⟶ E`, `A ⟶ C ⟶ E` of symmetric monoidal functors with base change has
invertible exchange maps on the entries of the monoidal functors out of `A`, as the criterion for
integral transforms asks.

## Main results

* `CategoryTheory.Adjunction.isIso_exchangeMap_eqToHom`
* `InfinityCat.isIso_exchangeMap_entryColours_of_isExchangeEquivalence`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

/-- Exchange maps of a square with identities as components, along equalities of functors. -/
theorem CategoryTheory.Adjunction.isIso_exchangeMap_eqToHom {A₁ A B C T : Type*} [Category A₁]
    [Category A] [Category B] [Category C] [Category T] {π : A₁ ⥤ A} [π.IsEquivalence] {f : A ⥤ B}
    {g : A ⥤ C} {p : B ⥤ T} {q : C ⥤ T} {f₁ : A₁ ⥤ B} {g₁ : A₁ ⥤ C} (hf : π ⋙ f = f₁)
    (hg : π ⋙ g = g₁) (h : f₁ ⋙ p = g₁ ⋙ q) (t : f ⋙ p ⟶ g ⋙ q)
    (ht : ∀ x, ∃ hx, t.app x = eqToHom hx) {g₁' : C ⥤ A₁} (adj₁ : g₁ ⊣ g₁') {g' : C ⥤ A}
    (adjg : g ⊣ g') {p' : T ⥤ B} (adjp : p ⊣ p') (w : C)
    [IsIso (Adjunction.exchangeMap adjg adjp t w)] :
    IsIso (Adjunction.exchangeMap adj₁ adjp (eqToHom h) w) := by
  refine Adjunction.isIso_exchangeMap_of_domain_equivalence adjg adjp t adj₁ (eqToIso hg.symm)
    (eqToIso hf.symm) _ (fun a => ?_) w
  obtain ⟨hx, ht⟩ := ht (π.obj a)
  subst hf hg
  simp [eqToHom_app, ht]

namespace InfinityCat

open SymmetricMonoidalInfinityCategory Operators

variable {A B C E : SymmetricMonoidalInfinityCategory.{u}}
  {af : A.total ⟶ B.total} {ag : A.total ⟶ C.total} {bf : B.total ⟶ E.total}
  {cf : C.total ⟶ E.total} (haf : IsSymmetricMonoidalFunctor A B af)
  (hag : IsSymmetricMonoidalFunctor A C ag) (hbf : IsSymmetricMonoidalFunctor B E bf)
  (hcf : IsSymmetricMonoidalFunctor C E cf)
  {fA : associativeMonoidalTotal A.proj ⟶ associativeMonoidalTotal B.proj}
  {gA : associativeMonoidalTotal A.proj ⟶ associativeMonoidalTotal C.proj}

/-- **Exchange maps on entries from base change** in a commutative square of symmetric monoidal
functors. -/
theorem isIso_exchangeMap_entryColours_of_isExchangeEquivalence
    (hfp : fA ≫ associativeMonoidal B.proj = associativeMonoidal A.proj)
    (hgp : gA ≫ associativeMonoidal C.proj = associativeMonoidal A.proj)
    (hfA : fA ≫ Limits.pullback.fst B.proj (NDelta.cut 1) =
      Limits.pullback.fst A.proj (NDelta.cut 1) ≫ af)
    (hgA : gA ≫ Limits.pullback.fst C.proj (NDelta.cut 1) =
      Limits.pullback.fst A.proj (NDelta.cut 1) ≫ ag)
    (hsq : ag ≫ cf = af ≫ bf)
    {Gf : underlyingQCat B ⟶ underlyingQCat A} (adjf : Adjunction (underlyingFunctor haf) Gf)
    {Gc : underlyingQCat E ⟶ underlyingQCat C} (adjc : Adjunction (underlyingFunctor hcf) Gc)
    (hbc : IsExchangeEquivalence adjf adjc (underlyingFunctor hag) (underlyingFunctor hbf)
      (fst _ Δ[1] ≫ (underlyingFunctor hag ≫ underlyingFunctor hcf).hom))
    {g'} (adjg : entryColours hfp ⊣ g') {p'} (adjp : colourMap hcf ⊣ p')
    (h : entryColours hgp ⋙ colourMap hcf = entryColours hfp ⋙ colourMap hbf) (x) :
    IsIso (CategoryTheory.Adjunction.exchangeMap adjg adjp (eqToHom h) x) := by
  have := A.isSymmetricMonoidal
  obtain ⟨e, -, he⟩ := exists_strictColourSquare haf hag hbf hcf hsq
  have hu := underlyingFunctor_square haf hag hbf hcf hsq
  have := isLeftAdjoint_colourFunctor haf adjf
  let adjC := CategoryTheory.Adjunction.ofIsLeftAdjoint (colourFunctor
    (isOperatorCategory_homotopyIndex A) (isOperatorCategory_homotopyIndex B) (ofSymMon haf))
  have := isIso_exchangeMap haf hag hbf hcf _ (ι₀_fst_assoc _ _)
    ((ι₁_fst_assoc _ _).trans (congrArg (·.hom) hu)) adjf adjc hbc adjC adjp e.hom
    (fun k => by
      obtain ⟨h, hh⟩ := he (colourAt A k)
      rw [hh, HoCat.component_fst_eqToHom hu, eqToHom_map]
      rfl) x
  have : (assocColours A).IsEquivalence := isEquivalence_assocColours _
  exact CategoryTheory.Adjunction.isIso_exchangeMap_eqToHom
    (assocColours_comp_colourFunctor hag hgp hgA) (assocColours_comp_colourFunctor haf hfp hfA) h
    e.hom he adjg adjC adjp x

end InfinityCat
