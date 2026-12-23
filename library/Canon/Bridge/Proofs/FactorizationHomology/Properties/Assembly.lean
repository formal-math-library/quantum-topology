import Canon.Lemmas.FactorizationHomology.ChiralFunctorUnderlying
import Canon.Bridge.Proofs.FactorizationHomology.Agree.OpensSections
import Canon.Bridge.Proofs.FactorizationHomology.CubeCollage.Forget
import Canon.Bridge.Proofs.FactorizationHomology.CubeCollage.Sifted
import Canon.Bridge.Proofs.FactorizationHomology.CubeCollage.ToFunctor
import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.CubeSide
import Canon.Bridge.Proofs.FactorizationHomology.Properties.EquivalentCylinders
import Canon.Bridge.Proofs.FactorizationHomology.Properties.FunctorMonoidal
import Canon.Bridge.Proofs.FactorizationHomology.Properties.Restriction
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve

/-!
# Topological chiral homology as a functor

A map on the families of cubes of the collage that sends the projections to coCartesian edges
extends to topological chiral homology of framed manifolds with values in a good symmetric
monoidal infinity-category.

## Main results

* `FactorizationHomology.CubeCollage.exists_isChiralHomologyFunctor_of_map`
* `FactorizationHomology.CubeCollage.exists_isChiralHomologyFunctor`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat
open InfinityCat.Rectification
open Canon (SegalGamma NerveSection coherentEdge)
open Canon.coherentNerve Canon.RelativeExtension

universe u

noncomputable section

namespace FactorizationHomology.CubeCollage

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- The edge of a projection of families of cubes, among the families of cubes. -/
def projEdge (n : ℕ) {k m : ℕ} {e : Fin m → Fin k} (he : Function.Injective e) :
    (cubesPart n : SSet.{0}) _⦋1⦌ :=
  ⟨coherentEdge (homVertex (partProjHom (cubesObj n k) he)), fun i => by
    fin_cases i
    · exact isCubes_cubesObj k
    · exact isCubes_cubesObj m⟩

/-- A map on the families of cubes of the collage that sends projections to coCartesian edges
extends to topological chiral homology. -/
theorem exists_isChiralHomologyFunctor_of_map
    (hq : IsGood q)
    (g₀ : SSet.uliftFunctor.{u + 1, 0}.obj (cubesPart n : SSet.{0}) ⟶ V)
    (hg₀ : g₀ ≫ q = SSet.uliftFunctor.map ((cubesPart n).ι ≫ (toGamma n).toNerve) ≫ segalNerve)
    (hp : ∀ {k m : ℕ} {e : Fin m → Fin k} (he : Function.Injective e),
      IsCoCartesianEdge q (g₀.app _ (upSimplex (projEdge n he)))) :
    ∃ F : FrOp.{u + 1} n ⟶ V,
      (IsSymMonFunctor (FrOp.proj n) q F ∧
        ∃ F₁ : (underlying (FrOp.proj.{u + 1} n) : SSet.{u + 1}) ⟶ (underlying q : SSet.{u + 1}),
          F₁ ≫ (underlying q).ι = (underlying (FrOp.proj n)).ι ≫ F ∧
            IsChiralHomologyFunctor q ((cubeFamilies n).ι ≫ F) F₁) ∧
      AreNaturallyEquivalentOver q
        (SSet.uliftFunctor.map (cubesPart n).ι ≫ upToFrOp n ≫ F) g₀ := by
  have hsm := hq.isSymmetricMonoidal
  have hQ := (symmetricMonoidal hsm).isQuasicategory
  have := hsm.isCoCartesianFibration.1
  have : SSet.Quasicategory NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (CategoryTheory.nerve FinPtd.{u + 1}))
  have : SSet.Quasicategory V := SSet.quasicategory_of_innerFibration q
  obtain ⟨l, hl, Φ, hl₀, hΦ, hc⟩ := exists_extension_of_map hq g₀ hg₀
    isSifted_activeSlice isWeakEquivalence_terminal_activeSlice
  obtain ⟨g, hg, hgs, hgF, hedge⟩ := exists_functor_of_section hsm Φ.toNerveSection
  let F : FrOp.{u + 1} n ⟶ V := upOfFrOp n ≫ g ≫ elementsToTotal q
  have hpΦ : ∀ {k m : ℕ} {e : Fin m → Fin k} (he : Function.Injective e),
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.toNerveSection.app (m := op ⦋1⦌)
        (coherentEdge (homVertex (partProjHom (cubesObj n k) he))))) := fun he => by
    have h := (isEquivalenceEdge_sectionOfLift_iff hsm hl (projEdge n he)).2 (by
      rw [hl₀]
      exact hp he)
    rw [← hΦ] at h
    exact h
  obtain ⟨hF, hFc⟩ := isSymMonFunctor_of_isEquivalentTo hsm hc hpΦ hg hgs hgF
  have hfwd : AreNaturallyEquivalentOver q (upToFrOp n ≫ F) (g ≫ elementsToTotal q) :=
    (areNaturallyEquivalentOver_upToFrOp hsm hg fun _ hv =>
      hedge _ (isEquivalenceEdge_forgetEdge hQ hc hv)).symm_of_nerve
  have hσ : (sectionOfLift (toGamma n).toNerve (upToFrOp n ≫ upOfFrOp n ≫ g)
      (Canon.lift_comp_base hF (Category.assoc _ _ _) upToFrOp_proj)).IsEquivalentTo
        Φ.toNerveSection.app := by
    refine NerveSection.IsEquivalentTo.trans (fun i => hQ i) ?_ hgs
    refine (isEquivalentTo_sectionOfLift_iff hsm _ hg).2 ?_
    exact (congrArg (AreNaturallyEquivalentOver q · (g ≫ elementsToTotal q))
      ((Category.assoc _ _ _).trans (congrArg (upToFrOp n ≫ ·) (Category.assoc _ _ _)))).mpr hfwd
  refine ⟨F, isSymMonFunctor_and_isChiralHomologyFunctor_iff.2 ⟨hsm, hF, hFc, fun G =>
    (isColimitCocone_cubesCocone_iff_sectionOfLift hsm hF (Category.assoc _ _ _) G).2 ?_⟩, ?_⟩
  · have : SSet.Quasicategory ((FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj (SegalGamma.mk 1)) :=
      hQ (SegalGamma.mk 1)
    exact (isColimitCylinder_sliceCocone_iff_of_isEquivalentTo (c := SegalGamma.mk 1) hσ _).2
      ((PartialSection.ofSection_of_toNerveSection Φ).symm ▸
        hc (FrFam.single (Sum.inr G)) _ _)
  exact (hfwd.precomp_of_quasicategory (SSet.uliftFunctor.map (cubesPart n).ι)).trans_of_nerve
    (areNaturallyEquivalentOver_cubesPart hsm hl hl₀ hΦ hgs)

/-- An algebra over the little cubes extends, up to natural equivalence over the base, to
topological chiral homology of framed manifolds. -/
theorem exists_isChiralHomologyFunctor
    (hq : IsGood q) {𝔸 : (cubeFamilies.{u + 1} n : SSet.{u + 1}) ⟶ V}
    (h𝔸 : IsSymMonFunctor (cubeFamilies.proj n) q 𝔸) :
    ∃ F : FrOp.{u + 1} n ⟶ V,
      (IsSymMonFunctor (FrOp.proj n) q F ∧
        ∃ F₁ : (underlying (FrOp.proj.{u + 1} n) : SSet.{u + 1}) ⟶ (underlying q : SSet.{u + 1}),
          F₁ ≫ (underlying q).ι = (underlying (FrOp.proj n)).ι ≫ F ∧
            IsChiralHomologyFunctor q ((cubeFamilies n).ι ≫ F) F₁) ∧
      AreNaturallyEquivalentOver q ((cubeFamilies n).ι ≫ F) 𝔸 := by
  obtain ⟨F, hF, hr⟩ := exists_isChiralHomologyFunctor_of_map hq
    (cubesToFamilies n ≫ 𝔸) (cubesToFamilies_comp_algebra h𝔸.1)
    (fun he => isCoCartesianEdge_cubesToFamilies_partProj h𝔸 he (projEdge n he) rfl)
  exact ⟨F, hF, areNaturallyEquivalentOver_cubeFamilies
    hq.isSymmetricMonoidal.isCoCartesianFibration (isSymMonFunctor_and_isChiralHomologyFunctor_iff.1 hF).2.2.1 h𝔸 hr⟩

end FactorizationHomology.CubeCollage
