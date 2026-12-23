import Canon.Bridge.Proofs.FactorizationHomology.Properties.Assembly
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalenceStrict
import Canon.HomologyTheories.Proofs.Parametrised.Restriction
import Canon.InfinityCat.SpectrumModules.Proofs
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Binary

/-!
# Existence of topological chiral homology

Every algebra over the little `n`-cubes in a good symmetric monoidal infinity-category has
topological chiral homology as a functor, equal to the algebra on the unions of cubes.
Presentably symmetric monoidal infinity-categories are good, so this holds for the algebras in
spectra.

See more: Lurie, *Higher algebra*, Theorem 5.5.2.5; *On the classification of topological field
theories*, Section 4.1.

## Main results

* `FactorizationHomology.exists_isChiralHomologyFunctor`
* `InfinityCat.SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.isGood`
* `FactorizationHomology.exists_isChiralHomologyFunctor_spectra`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.Rectification

namespace InfinityCat

/-- A presentably symmetric monoidal infinity-category is good. -/
theorem SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.isGood
    {C : SymmetricMonoidalInfinityCategory.{u + 1}}
    (h : C.IsPresentablySymmetricMonoidal.{u}) : IsGood C.proj := by
  obtain ⟨⟨_, hU⟩, hT⟩ := h
  refine (FoundationalLemmas.isSiftedComplete_iff_forall_isTensorProduct C).2 fun K hK hs => ?_
  have hcol := hasColimitsOfShape_of_isCocomplete hU.1 hK
  exact ⟨hcol, fun T hTT =>
    (FoundationalLemmas.preservesColimitsOfShape_tensor_iff_of_isSifted hs hcol hcol hcol T).2
      ⟨fun y => (preservesSmallColimits_iff _).1 ((hT T hTT).1 y) K hK,
        fun x => (preservesSmallColimits_iff _).1 ((hT T hTT).2 x) K hK⟩⟩

end InfinityCat

namespace FactorizationHomology

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- Natural equivalence over the base keeps the colimit cocones on the cubes over a framed
manifold. -/
theorem isColimitCocone_of_areNaturallyEquivalentOver (hq : InfinityCat.IsSymmetricMonoidal q)
    {F F' : FrOp.{u + 1} n ⟶ V} (hF : IsSymMonFunctor (FrOp.proj n) q F)
    (e : AreNaturallyEquivalentOver q F F') (G : FramedManifold n)
    (h : ∃ (h : (IsChiralHomology.cubesOver.{u + 1} G : SSet.{u + 1}) ⊗ Δ[1] ⟶
        (underlying q : SSet.{u + 1})) (x : (underlying q : SSet.{u + 1}) _⦋0⦌),
      h ≫ (underlying q).ι =
          IsChiralHomology.cubesCocone G ≫ (underlying (FrOp.proj n)).ι ≫ F ∧
        x.1 = F.app _ (FrOp.vertex (FrFam.single (Sum.inr G))) ∧ IsColimitCocone h x) :
    ∃ (h : (IsChiralHomology.cubesOver.{u + 1} G : SSet.{u + 1}) ⊗ Δ[1] ⟶
        (underlying q : SSet.{u + 1})) (x : (underlying q : SSet.{u + 1}) _⦋0⦌),
      h ≫ (underlying q).ι =
          IsChiralHomology.cubesCocone G ≫ (underlying (FrOp.proj n)).ι ≫ F' ∧
        x.1 = F'.app _ (FrOp.vertex (FrFam.single (Sum.inr G))) ∧ IsColimitCocone h x := by
  have hin := hq.isCoCartesianFibration.1
  have hF' := HomologyTheories.isSymMonFunctor_of_areNaturallyEquivalentOver hin hF e
  obtain ⟨Fl, hl⟩ := SSet.exists_hom_of_rlp (rlp_elementsToTotal hq.isCoCartesianFibration) F
  obtain ⟨Fl', hl'⟩ := SSet.exists_hom_of_rlp (rlp_elementsToTotal hq.isCoCartesianFibration) F'
  refine (CubeCollage.isColimitCocone_cubesCocone_iff_sectionOfLift hq hF' hl' G).2 ?_
  have : SSet.Quasicategory ((FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj
      (Canon.SegalGamma.mk 1)) := (symmetricMonoidal hq).isQuasicategory _
  have : SSet.InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hin
  have : SSet.Quasicategory V :=
    SSet.quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  have he : AreNaturallyEquivalentOver q
      ((CubeCollage.upToFrOp n ≫ Fl) ≫ elementsToTotal q)
      ((CubeCollage.upToFrOp n ≫ Fl') ≫ elementsToTotal q) := by
    rw [Category.assoc, Category.assoc, hl, hl']
    exact e.precomp_of_quasicategory (CubeCollage.upToFrOp n)
  exact (Canon.RelativeExtension.isColimitCylinder_sliceCocone_iff_of_isEquivalentTo
    (c := Canon.SegalGamma.mk 1) ((isEquivalentTo_sectionOfLift_iff hq _ _).2 he) _).1
      ((CubeCollage.isColimitCocone_cubesCocone_iff_sectionOfLift hq hF hl G).1 h)

/-- **Topological chiral homology exists.**  Every algebra over the little cubes in a good
symmetric monoidal infinity-category has topological chiral homology as a functor, the
restriction to framed manifolds and their embeddings of a symmetric monoidal map of families. -/
theorem exists_isChiralHomologyFunctor (hq : IsGood q)
    {𝔸 : (cubeFamilies.{u + 1} n : SSet.{u + 1}) ⟶ V}
    (h𝔸 : IsSymMonFunctor (cubeFamilies.proj n) q 𝔸) :
    ∃ F : FrOp.{u + 1} n ⟶ V, IsSymMonFunctor (FrOp.proj n) q F ∧
      ∃ F₁ : (underlying (FrOp.proj.{u + 1} n) : SSet.{u + 1}) ⟶ (underlying q : SSet.{u + 1}),
        F₁ ≫ (underlying q).ι = (underlying (FrOp.proj n)).ι ≫ F ∧
          IsChiralHomologyFunctor q 𝔸 F₁ := by
  have hm := hq.isSymmetricMonoidal
  have hin := hm.isCoCartesianFibration.1
  have : SSet.InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hin
  have : SSet.Quasicategory V :=
    SSet.quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  obtain ⟨F, hF, hA⟩ := CubeCollage.exists_isChiralHomologyFunctor hq h𝔸
  obtain ⟨-, hF, -, hG⟩ := isSymMonFunctor_and_isChiralHomologyFunctor_iff.1 hF
  obtain ⟨F', e, rfl⟩ := AreNaturallyEquivalentOver.exists_extension hA
  have hF' := HomologyTheories.isSymMonFunctor_of_areNaturallyEquivalentOver hin hF e
  obtain ⟨-, F₁, hF₁, h⟩ := isSymMonFunctor_and_isChiralHomologyFunctor_iff.2 ⟨hm, hF', h𝔸,
    fun G => isColimitCocone_of_areNaturallyEquivalentOver hm hF e G (hG G)⟩
  exact ⟨F', hF', F₁, hF₁, h⟩

/-- Spectra: the infinity-category of spectra has a presentably symmetric monoidal structure, with
the sphere as unit, in which every algebra over the little cubes has topological chiral homology as
a functor. -/
theorem exists_isChiralHomologyFunctor_spectra :
    ∃ (D : SymmetricMonoidalInfinityCategory.{u + 1})
      (e : (underlying D.proj : SSet.{u + 1}) ⟶ InfinityFoundations.spectra.{u})
      (L : _ ⟶ InfinityFoundations.spectra.{u}) (x : (underlying D.proj : SSet.{u + 1}) _⦋0⦌),
      IsEquivalence e ∧ D.IsPresentablySymmetricMonoidal.{u} ∧
        IsLeftAdjoint L InfinityFoundations.omegaInfinity.{u} ∧ D.IsUnitObject x ∧
        SSet.VertexIso _ (e.app (op ⦋0⦌) x) (L.app (op ⦋0⦌) SSet.kanComplexNerve.point.{u}) ∧
        ∀ (n : ℕ) (𝔸 : (cubeFamilies.{u + 1} n : SSet.{u + 1}) ⟶ D.total),
          IsSymMonFunctor (cubeFamilies.proj n) D.proj 𝔸 →
            ∃ F, IsChiralHomologyFunctor D.proj 𝔸 F := by
  obtain ⟨_, _, ⟨L, hL⟩, h⟩ := stablePresentableCategories_spectrumModules_proved.{u}
  obtain ⟨D, e, x, he, hD, hx, hex⟩ := (h L hL).2.2.1
  refine ⟨D, e, L, x, he, hD, hL, hx, hex, fun n 𝔸 h𝔸 => ?_⟩
  obtain ⟨-, -, F, -, hF⟩ := exists_isChiralHomologyFunctor hD.isGood h𝔸
  exact ⟨F, hF⟩

end FactorizationHomology
