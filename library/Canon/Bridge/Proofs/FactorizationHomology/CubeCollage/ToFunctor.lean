import Canon.Bridge.Proofs.FactorizationHomology.CubeCollage.Extension
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.Transfer
import Canon.Bridge.Proofs.InfinityCat.Rectification.SectionEdges
import Canon.Bridge.Proofs.InfinityCat.Rectification.SectionMap
import Canon.FactorizationHomology.ChiralHomology
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.EquivalenceRestriction

/-!
# The functor on framed manifolds given by an extension

A map on the families of cubes of the collage lifts to a section there; its
extension is a section over all families of pieces, and so, up to equivalence, a map from the
framed manifolds with little cubes to the symmetric monoidal infinity-category, over pointed
finite sets, which sends an edge to a coCartesian one exactly when the section inverts it.

## Main definitions

* `FactorizationHomology.CubeCollage.cubesToFamilies`

## Main results

* `FactorizationHomology.CubeCollage.exists_extension_of_map`
* `FactorizationHomology.CubeCollage.exists_functor_of_section`
* `FactorizationHomology.CubeCollage.areNaturallyEquivalentOver_cubesPart`
-/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite

universe u w

noncomputable section

namespace FactorizationHomology.CubeCollage

open InfinityCat InfinityCat.Rectification
open Canon (SegalGamma NerveSection)

variable {n : ℕ}

/-- The families of cubes of the collage are families of unions of cubes. -/
def cubesToFamilies (n : ℕ) :
    SSet.uliftFunctor.{w, 0}.obj (cubesPart n : SSet.{0}) ⟶ (cubeFamilies.{w} n : SSet.{w}) :=
  Subfunctor.lift (SSet.uliftFunctor.map (cubesPart n).ι ≫ upToFrOp.{w} n) (by
    rintro d _ ⟨S, rfl⟩ i j d' e t
    let σ : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (d.unop.len + 1))))
        (CubeCollage n) := S.down.1
    exact (homAt ((σ.map i j).app d' e) t).2.1 (S.down.2 i.as.down) (S.down.2 j.as.down))

theorem cubesToFamilies_ι : cubesToFamilies.{w} n ≫ (cubeFamilies.{w} n).ι =
    SSet.uliftFunctor.map (cubesPart n).ι ≫ upToFrOp n :=
  rfl

theorem cubesToFamilies_proj : cubesToFamilies.{w} n ≫ cubeFamilies.proj n =
    SSet.uliftFunctor.map ((cubesPart n).ι ≫ (toGamma n).toNerve) ≫ segalNerve :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ FrOp.proj n) cubesToFamilies_ι).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) upToFrOp_proj).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ segalNerve) (Functor.map_comp _ _ _).symm)))))

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- A map of the families of cubes over pointed finite sets into a good symmetric monoidal
infinity-category lifts to a section which extends to all families of pieces with colimit
cocones, given that the active cubes over every family are sifted and weakly contractible. -/
theorem exists_extension_of_map (hq : IsGood q)
    (g₀ : SSet.uliftFunctor.{u + 1, 0}.obj (cubesPart n : SSet.{0}) ⟶ V)
    (hg₀ : g₀ ≫ q = SSet.uliftFunctor.map ((cubesPart n).ι ≫ (toGamma n).toNerve) ≫ segalNerve)
    (hsift : ∀ X : FrFam.{0} n,
      SSet.IsSifted_o (SSet.uliftFunctor.{u, 0}.obj (activeSlice X : SSet.{0})))
    (hcontr : ∀ X : FrFam.{0} n,
      Canon.IsWeakEquivalence (terminal.from (activeSlice X : SSet.{0}))) :
    ∃ (l : SSet.uliftFunctor.{u + 1, 0}.obj (cubesPart n : SSet.{0}) ⟶ elements q)
      (hl : l ≫ elementsBase q =
        SSet.uliftFunctor.map ((cubesPart n).ι ≫ (toGamma n).toNerve) ≫ segalNerve)
      (Φ : Canon.RelativeExtension.PartialSection
        (Canon.RelativeExtension.upMap.{u + 1} (toGamma n).toNerve)
        (symmetricMonoidal hq.isSymmetricMonoidal).diagram fun {_} _ => True),
      l ≫ elementsToTotal q = g₀ ∧
      Φ.toNerveSection.pullback (cubesPart n).ι = sectionOfLift _ l hl ∧
      ∀ (X : FrFam.{0} n) c
        (h : Canon.RelativeExtension.vertexObj
          (Canon.RelativeExtension.upMap.{u + 1} (toGamma n).toNerve) (familyPoint X) ⟶ c),
        SSet.IsColimitCylinder
          (Canon.RelativeExtension.sliceCocone _ (P := IsCubesPoint) Φ (familyPoint X) h)
          (Canon.RelativeExtension.vertexValue _ Φ (familyPoint X) h) := by
  obtain ⟨l, hl⟩ := exists_liftTotal hq.isSymmetricMonoidal g₀
  have hb : l ≫ elementsBase q =
      SSet.uliftFunctor.map ((cubesPart n).ι ≫ (toGamma n).toNerve) ≫ segalNerve :=
    (lift_elementsBase hl).trans hg₀
  obtain ⟨Φ, hΦ, hcol⟩ := exists_extension hq.isGood_straighten (sectionOfLift _ l hb) hsift hcontr
  exact ⟨l, hb, Φ, hl, hΦ, hcol⟩

/-- An algebra over the little cubes lies over pointed finite sets as the cubes of the collage
do. -/
theorem cubesToFamilies_comp_algebra {V : SSet.{w}} {q : V ⟶ NFin.{w}}
    {𝔸 : (cubeFamilies.{w} n : SSet.{w}) ⟶ V} (h𝔸 : 𝔸 ≫ q = cubeFamilies.proj n) :
    (cubesToFamilies n ≫ 𝔸) ≫ q =
      SSet.uliftFunctor.map ((cubesPart n).ι ≫ (toGamma n).toNerve) ≫ segalNerve :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h𝔸).trans cubesToFamilies_proj)

/-- A section over the collage comes, up to equivalence, from a lift, whose restriction to the
families of pieces is a map over pointed finite sets that sends an edge to a coCartesian edge
exactly when the section inverts it. -/
theorem exists_functor_of_section (hq : IsSymmetricMonoidal q)
    (s : NerveSection (toGamma n).toNerve (symmetricMonoidal hq).diagram) :
    ∃ (g : SSet.uliftFunctor.{u + 1, 0}.obj (nerve n) ⟶ elements q)
      (hg : g ≫ elementsBase q = SSet.uliftFunctor.map (toGamma n).toNerve ≫ segalNerve),
      (sectionOfLift _ g hg).IsEquivalentTo s.app ∧
      (upOfFrOp n ≫ g ≫ elementsToTotal q) ≫ q = FrOp.proj.{u + 1} n ∧
      ∀ e : (nerve n) _⦋1⦌, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) e)) →
        IsCoCartesianEdge q ((g ≫ elementsToTotal q).app _ (upSimplex e)) := by
  obtain ⟨g, hg, hgs⟩ := exists_lift_isEquivalentTo hq (toGamma n).toNerve s
  refine ⟨g, hg, hgs, ?_, fun e he => ?_⟩
  · have h : g ≫ elementsToTotal q ≫ q = upToFrOp n ≫ FrOp.proj n := by
      exact (congrArg (g ≫ ·) (elementsToTotal_comp (I := FinPtd.{u + 1}) (p := q))).trans
        (hg.trans upToFrOp_proj.symm)
    exact (Category.assoc _ _ _).trans ((congrArg (upOfFrOp n ≫ ·)
      ((Category.assoc _ _ _).trans h)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ FrOp.proj n) upOfFrOp_upToFrOp).trans (Category.id_comp _))))
  · refine (isEquivalenceEdge_sectionOfLift_iff hq hg e).1 ?_
    exact NerveSection.IsEquivalentTo.isEquivalenceEdge_app
      (fun i => (symmetricMonoidal hq).isQuasicategory i) hgs e he

/-- The map of a section that restricts to that of a map on the families of cubes is equivalent to
this map there. -/
theorem areNaturallyEquivalentOver_cubesPart (hq : IsSymmetricMonoidal q)
    {g₀ : SSet.uliftFunctor.{u + 1, 0}.obj (cubesPart n : SSet.{0}) ⟶ V}
    {l : SSet.uliftFunctor.{u + 1, 0}.obj (cubesPart n : SSet.{0}) ⟶ elements q}
    (hl : l ≫ elementsBase q =
      SSet.uliftFunctor.map ((cubesPart n).ι ≫ (toGamma n).toNerve) ≫ segalNerve)
    (hl₀ : l ≫ elementsToTotal q = g₀)
    {s : NerveSection (toGamma n).toNerve (symmetricMonoidal hq).diagram}
    (hs : s.pullback (cubesPart n).ι = sectionOfLift _ l hl)
    {g : SSet.uliftFunctor.{u + 1, 0}.obj (nerve n) ⟶ elements q}
    {hg : g ≫ elementsBase q = SSet.uliftFunctor.map (toGamma n).toNerve ≫ segalNerve}
    (hgs : (sectionOfLift _ g hg).IsEquivalentTo s.app) :
    AreNaturallyEquivalentOver q
      (SSet.uliftFunctor.map (cubesPart n).ι ≫ g ≫ elementsToTotal q) g₀ := by
  have hg' : (SSet.uliftFunctor.map (cubesPart n).ι ≫ g) ≫ elementsBase q =
      SSet.uliftFunctor.map ((cubesPart n).ι ≫ (toGamma n).toNerve) ≫ segalNerve := by
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hg).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ segalNerve) (Functor.map_comp _ _ _).symm)))
  rw [← hl₀, ← Category.assoc]
  refine (isEquivalentTo_sectionOfLift_iff hq hg' hl).1 ?_
  rw [← hs]
  exact NerveSection.IsEquivalentTo.pullback hgs (cubesPart n).ι

end FactorizationHomology.CubeCollage
