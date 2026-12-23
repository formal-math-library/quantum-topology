import Canon.Lemmas.Algebra.Homology.DerivedCategory.InjectiveTarget
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SumTarget
import Canon.Lemmas.EtaleDuality.Engine.PreservesCoproducts

/-!
# Cohomology and direct sums

Let `L ⊣ R` be an adjunction of bounded below derived categories of locally noetherian categories,
such as inverse image and derived direct image. If `L` takes noetherian objects to complexes whose
morphisms to direct sums are morphisms to finite partial sums, then the cohomology of `R` commutes
with direct sums of objects. So a natural transformation between functors like `R` is an isomorphism
for a direct sum if it is one for all summands.

## Main results

* `DerivedCategory.Plus.preservesCoproducts_homology`: the cohomology of `R`.
* `DerivedCategory.Plus.isIso_app_sigma`: natural transformations.
-/

universe w

open CategoryTheory Limits Pretriangulated StatementNotions.EtaleCohomology

namespace DerivedCategory

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

set_option backward.isDefEq.respectTransparency false in
/-- Every morphism to the cohomology of a complex comes, after an epimorphism, from a morphism of
complexes. -/
theorem exists_epi_homologyMap_single (Z : DerivedCategory A) (n : ℤ) {T : A}
    (f : T ⟶ (homologyFunctor A n).obj Z) :
    ∃ (T' : A) (p : T' ⟶ T) (φ : (singleFunctor A n).obj T' ⟶ Z)
      (_ : Epi p), (homologyFunctor A n).map φ =
        (singleFunctorCompHomologyFunctorIso A n).hom.app T' ≫ p ≫ f := by
  let K := Q.objPreimage Z
  let e : Q.obj K ≅ Z := Q.objObjPreimageIso Z
  let b : K.homology n ≅ (homologyFunctor A n).obj Z :=
    ((homologyFunctorFactors A n).app K).symm ≪≫ (homologyFunctor A n).mapIso e
  let z := pullback.snd (f ≫ b.inv) (K.homologyπ n)
  let c : (HomologicalComplex.single A (ComplexShape.up ℤ) n).obj _ ⟶ K :=
    HomologicalComplex.mkHomFromSingle (z ≫ K.iCycles n) fun j _ ↦ by simp
  have hc : HomologicalComplex.homologyMap c n =
      (HomologicalComplex.singleObjHomologySelfIso _ n _).hom ≫ pullback.fst _ _ ≫ f ≫ b.inv := by
    have h₁ : HomologicalComplex.cyclesMap c n =
        (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) n _).hom ≫ z := by
      rw [← cancel_mono (K.iCycles n)]
      simp [c, HomologicalComplex.singleObjCyclesSelfIso_hom]
    rw [← cancel_epi (HomologicalComplex.homologyπ _ n), HomologicalComplex.homologyπ_naturality,
      h₁, Category.assoc, ← pullback.condition,
      HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom_assoc]
  refine ⟨_, pullback.fst (f ≫ b.inv) (K.homologyπ n),
    (((SingleFunctors.evaluation _ _ n).mapIso (singleFunctorsPostcompQIso A)).hom.app _) ≫
      Q.map c ≫ e.hom, inferInstance, ?_⟩
  have h₂ := (homologyFunctorFactors A n).hom.naturality c
  have h₃ : (homologyFunctorFactors A n).hom.app _ ≫ HomologicalComplex.homologyMap c n ≫ b.hom =
      (homologyFunctor A n).map (Q.map c) ≫ (homologyFunctor A n).map e.hom := by
    refine ((reassoc_of% h₂) _).symm.trans (congrArg (_ ≫ ·) ?_)
    exact (homologyFunctorFactors A n).hom_inv_id_app_assoc K _
  rw [hc] at h₃
  simp only [singleFunctorCompHomologyFunctorIso, Functor.map_comp, Iso.trans_hom,
    NatTrans.comp_app, Category.assoc, ← h₃, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (_ ≫ ·) (Category.id_comp _).symm

namespace Plus

/-- Every morphism to the cohomology of a complex comes, after an epimorphism, from a morphism of
complexes. -/
theorem exists_epi_homologyMap_single (K : Plus A) (n : ℤ) {T : A}
    (f : T ⟶ (homologyFunctor A n).obj K) :
    ∃ (T' : A) (p : T' ⟶ T) (φ : (singleFunctor A n).obj T' ⟶ K) (_ : Epi p),
      (homologyFunctor A n).map φ = (singleCompHomologyIso A n).hom.app T' ≫ p ≫ f := by
  obtain ⟨T', p, φ, hp, h⟩ := DerivedCategory.exists_epi_homologyMap_single (ι.obj K) n f
  exact ⟨T', p, ι.preimage φ, hp, (congrArg (DerivedCategory.homologyFunctor A n).map
    (ι.map_preimage (X := (singleFunctor A n).obj T') φ)).trans h⟩

variable {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
  [IsGrothendieckAbelian.{w} A] [IsGrothendieckAbelian.{w} B] {L : Plus A ⥤ Plus B}
  {R : Plus B ⥤ Plus A} [R.Additive]

/-- Let `L ⊣ R` be an adjunction of bounded below derived categories, such that the morphisms from
the values of `L` at noetherian objects to direct sums are morphisms to finite partial sums. Then
the cohomology of `R` commutes with direct sums of objects. -/
theorem preservesCoproducts_homology (adj : L ⊣ R)
    (h : (isNoetherianObject (C := A)).IsSeparating) (hL : ∀ (T : A) (n : ℤ), isNoetherianObject T →
      mapsToFiniteSums.{w} B (L.obj ((singleFunctor A n).obj T))) (J : Type w) (m n : ℤ) :
    PreservesColimitsOfShape (Discrete J) (singleFunctor B m ⋙ R ⋙ homologyFunctor A n) := by
  classical
  refine EtaleDuality.preservesCoproducts_of_finset h h fun Y T hT f ↦ ?_
  have : IsNoetherianObject T := ⟨hT⟩
  obtain ⟨T₁, p, φ, _, hφ⟩ := exists_epi_homologyMap_single _ n f
  obtain ⟨T', q, hT', hq⟩ := exists_isNoetherianObject_epi h p
  obtain ⟨s, hs⟩ := hL T' n hT'.prop Y m
    ((adj.homEquiv _ _).symm ((singleFunctor A n).map q ≫ φ))
  refine ⟨T', q ≫ p, s, hq, ?_⟩
  rw [← adj.homEquiv_naturality_right_symm] at hs
  have h₁ := congrArg (homologyFunctor A n).map ((adj.homEquiv _ _).symm.injective hs)
  have h₂ : (homologyFunctor A n).map ((singleFunctor A n).map q) ≫ _ = _ ≫ q :=
    (singleCompHomologyIso A n).hom.naturality q
  rw [Functor.map_comp, Functor.map_comp, hφ, reassoc_of% h₂] at h₁
  rw [← cancel_epi ((singleCompHomologyIso A n).hom.app T')]
  simpa using h₁

omit [IsGrothendieckAbelian.{w} A] [R.Additive] in
/-- A natural transformation between functors whose cohomology commutes with direct sums of objects
is an isomorphism for a direct sum if it is one for all summands. -/
theorem isIso_app_sigma {R' : Plus B ⥤ Plus A} (α : R ⟶ R') {J : Type w} {m : ℤ}
    (h : ∀ n, PreservesColimitsOfShape (Discrete J) (singleFunctor B m ⋙ R ⋙ homologyFunctor A n))
    (h' : ∀ n, PreservesColimitsOfShape (Discrete J)
      (singleFunctor B m ⋙ R' ⋙ homologyFunctor A n)) {Y : J → B}
    (hY : ∀ j, IsIso (α.app ((singleFunctor B m).obj (Y j)))) :
    IsIso (α.app ((singleFunctor B m).obj (∐ Y))) := by
  refine (Plus.isIso_iff _).2 fun n ↦ ?_
  let β := (singleFunctor B m).whiskerLeft (Functor.whiskerRight α (homologyFunctor A n))
  have (j : Discrete J) : IsIso (((Discrete.functor Y).whiskerLeft β).app j) :=
    have := hY j.as
    inferInstanceAs (IsIso ((homologyFunctor A n).map (α.app ((singleFunctor B m).obj (Y j.as)))))
  have := NatIso.isIso_of_isIso_app ((Discrete.functor Y).whiskerLeft β)
  exact isIso_app_coconePt_of_preservesColimit _ β _ (colimit.isColimit (Discrete.functor Y))

end Plus

end DerivedCategory
