import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.DeltaExistence
import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.ChainFactorization.DefectTriple.Proofs.Additivity.CubesAndDiscs
import Canon.ChainFactorization.DefectTriple.Proofs.Additivity.GridUniqueness
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver

/-!
# Algebras over little cubes are determined by their values on grids

Two algebras over the little cubes of positive dimension with values in a symmetric monoidal
infinity-category which are naturally equivalent on grids of cubes are naturally equivalent.
Both come from algebras over little discs through the families of cubes and balls; on small
grids these agree with the algebras on cubes, so they are equivalent.

## Main results

* `InfinityCat.IsCoCartesianFibration.areNaturallyEquivalentOver_of_precomp`
* `FactorizationHomology.areNaturallyEquivalentOver_of_toCubeFamilies`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite
open InfinityCat InfinityCat.Rectification
open Canon (NerveSection DiscAlgebra LittleDiscs SegalGamma SmallGrid GridDiscs)

universe u

noncomputable section

namespace InfinityCat

/-- Along an equivalence, maps over the base which become naturally equivalent over it are
naturally equivalent over it. -/
theorem IsCoCartesianFibration.areNaturallyEquivalentOver_of_precomp {P Q X : SSet.{u}}
    {q : X ⟶ NFin.{u}} (hq : IsCoCartesianFibration q) {j : P ⟶ Q} (hj : IsEquivalence j)
    {g g' : Q ⟶ X} (hg : g ≫ q = g' ≫ q)
    (h : AreNaturallyEquivalentOver q (j ≫ g) (j ≫ g')) :
    AreNaturallyEquivalentOver q g g' := by
  have : Quasicategory NFin.{u} :=
    inferInstanceAs (Quasicategory (CategoryTheory.nerve FinPtd.{u}))
  have := hq.1
  have : Quasicategory X := quasicategory_of_innerFibration q
  obtain ⟨k, η, ε, -, -, ε₀, ε₁, -, hε, -⟩ := hj.exists_adjointInverse
  have hc : ∀ {f : Q ⟶ X} (v : Q _⦋0⦌),
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ ε ≫ f)) := by
    intro f v
    refine isCoCartesianEdge_of_isInvertibleEdge hq.1
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ ε ≫ f))) ?_
    refine (congrArg X.IsInvertibleEdge ?_).mp
      ((isInvertibleEdge_iff_edge _).1 ((hε v).map f))
    exact ((congrArg SSet.yonedaEquiv (Category.assoc (lift (SSet.const v) (𝟙 Δ[1])) ε f)).symm.trans
      (SSet.yonedaEquiv_comp _ _)).symm
  have e := hq.areNaturallyEquivalentOver_of_transformations
    (G := ε ≫ g) (G' := ε ≫ g') ((Category.assoc _ _ _).trans
      ((congrArg (ε ≫ ·) hg.symm).trans (Category.assoc _ _ _).symm)) hc hc
    (by
      rw [reassoc_of% ε₀, reassoc_of% ε₀]
      exact h.precomp_of_quasicategory k)
  rwa [reassoc_of% ε₁, reassoc_of% ε₁] at e

end InfinityCat

namespace FactorizationHomology.Iterated

variable {n : ℕ} {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- Little discs are equivalent to the families of cubes and balls. -/
theorem isEquivalence_discsToPart : IsEquivalence (discsToPart n) :=
  isEquivalence_of_isHomEquivalence isHomEquivalence_discsToPart fun z ↦ by
    obtain ⟨a, e, he⟩ := isEssentiallySurjective_discsToPart (n := n) z
    obtain ⟨e', he'⟩ := NerveSection.exists_inverse_edge he
    exact ⟨a, e', he'.elim fun I ↦ ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩⟩

/-- An algebra over the little cubes is, up to natural equivalence over the base, the restriction
of a lift on the families of cubes and balls, whose section inverts the projections of cubes. -/
theorem exists_ballsLift (hq : IsSymmetricMonoidal q)
    {A : (cubeFamilies.{u} n : SSet.{u}) ⟶ V}
    (hA : IsSymMonFunctor (cubeFamilies.proj n) q A) :
    ∃ (g : SSet.uliftFunctor.{u, 0}.obj (ballsPart n : SSet.{0}) ⟶ elements q)
      (hg : g ≫ elementsBase q = SSet.uliftFunctor.map (partToGamma n) ≫ segalNerve),
      AreNaturallyEquivalentOver q
        (SSet.uliftFunctor.map (cubesToPart n) ≫ g ≫ elementsToTotal q)
        (CubeCollage.cubesToFamilies n ≫ A) ∧
      ∀ {k m : ℕ} {e : Fin m → Fin k} (he : Function.Injective e),
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((sectionOfLift (partToGamma n) g hg).app
          (m := op ⦋1⦌) ((cubesToPart n).app _ (CubeCollage.projEdge n he)))) := by
  have hF : ∀ c, Quasicategory ((Rectification.symmetricMonoidal hq).diagram.obj c) :=
    fun c ↦ (Rectification.symmetricMonoidal hq).isQuasicategory c
  obtain ⟨l, hl⟩ := exists_liftTotal hq (CubeCollage.cubesToFamilies n ≫ A)
  let b := cubesToPart n ≫ partToGamma n
  have hb : l ≫ elementsBase q = SSet.uliftFunctor.map b ≫ segalNerve := by
    rw [lift_elementsBase hl, CubeCollage.cubesToFamilies_comp_algebra hA.1,
      show b = _ from cubesToPart_partToGamma]
  obtain ⟨G, hG⟩ := NerveSection.exists_isEquivalentTo_pullback (partToGamma n)
    (F := (Rectification.symmetricMonoidal hq).diagram)
    isHomEquivalence_cubesToPart isEssentiallySurjective_cubesToPart (sectionOfLift b l hb)
  obtain ⟨g, hg, hgG⟩ := exists_lift_isEquivalentTo hq (partToGamma n) G
  have hb' : (SSet.uliftFunctor.map (cubesToPart n) ≫ g) ≫ elementsBase q =
      SSet.uliftFunctor.map b ≫ segalNerve := by
    rw [Category.assoc, hg, Functor.map_comp, Category.assoc]
    rfl
  have e : AreNaturallyEquivalentOver q
      ((SSet.uliftFunctor.map (cubesToPart n) ≫ g) ≫ elementsToTotal q)
      (l ≫ elementsToTotal q) := by
    refine (isEquivalentTo_sectionOfLift_iff hq hb' hb).1 ?_
    exact (hG.trans hF ((hgG.symm hF).pullback (cubesToPart n))).symm hF
  rw [Category.assoc, hl] at e
  refine ⟨g, hg, e, fun he ↦ ?_⟩
  refine (isEquivalenceEdge_sectionOfLift_iff hq hg _).2 ?_
  exact ((e.isCoCartesianEdge_app_iff hq.isCoCartesianFibration _).2
    (CubeCollage.isCoCartesianEdge_cubesToFamilies_partProj hA he (CubeCollage.projEdge n he) rfl))

/-- The restriction to little discs of such a lift is an algebra over little discs. -/
theorem exists_discAlgebra_of_ballsLift (hq : IsSymmetricMonoidal q)
    {g : SSet.uliftFunctor.{u, 0}.obj (ballsPart n : SSet.{0}) ⟶ elements q}
    (hg : g ≫ elementsBase q = SSet.uliftFunctor.map (partToGamma n) ≫ segalNerve)
    (hp : ∀ {k m : ℕ} {e : Fin m → Fin k} (he : Function.Injective e),
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((sectionOfLift (partToGamma n) g hg).app
        (m := op ⦋1⦌) ((cubesToPart n).app _ (CubeCollage.projEdge n he))))) :
    ∃ D : DiscAlgebra n (Rectification.symmetricMonoidal hq),
      ∀ {m} (x : (LittleDiscs.nerve n).obj m),
        D.toSection.app x ≍ (sectionOfLift (partToGamma n) g hg).app ((discsToPart n).app m x) := by
  let S := Rectification.symmetricMonoidal hq
  let G : NerveSection (partToGamma n) S.diagram := sectionOfLift (partToGamma n) g hg
  obtain ⟨t, ht, htedge⟩ := NerveSection.exists_heq_of_eq discsToPart_partToGamma
    (G.pullback (discsToPart n))
  exact ⟨⟨t, fun x hx ↦ htedge x (isEquivalenceEdge_discsToPart_of_isInert G
    (fun c ↦ S.isQuasicategory c)
    (fun _ h ↦ isEquivalenceEdge_sectionOfLift_of_isEquivalenceEdge hq hg h) hp x hx)⟩,
    fun x ↦ ht x⟩

/-- Algebras over little discs of lifts that agree on the cubes of small grids agree on small
grids. -/
theorem isEquivalentTo_smallGrid_of_smallCubes (hq : IsSymmetricMonoidal q) (hn : 0 < n)
    {g g' : SSet.uliftFunctor.{u, 0}.obj (ballsPart n : SSet.{0}) ⟶ elements q}
    (hg : g ≫ elementsBase q = SSet.uliftFunctor.map (partToGamma n) ≫ segalNerve)
    (hg' : g' ≫ elementsBase q = SSet.uliftFunctor.map (partToGamma n) ≫ segalNerve)
    {D D' : DiscAlgebra n (Rectification.symmetricMonoidal hq)}
    (hD : ∀ {m} (x : (LittleDiscs.nerve n).obj m),
      D.toSection.app x ≍ (sectionOfLift (partToGamma n) g hg).app ((discsToPart n).app m x))
    (hD' : ∀ {m} (x : (LittleDiscs.nerve n).obj m),
      D'.toSection.app x ≍ (sectionOfLift (partToGamma n) g' hg').app ((discsToPart n).app m x))
    (h : AreNaturallyEquivalentOver q
      (SSet.uliftFunctor.map (smallCubes hn) ≫ g ≫ elementsToTotal q)
      (SSet.uliftFunctor.map (smallCubes hn) ≫ g' ≫ elementsToTotal q)) :
    ((D.toSection.pullback (GridDiscs.toLittleDiscs n).ofNerve).pullback
        (nerveMap (SmallGrid.toGrid n))).IsEquivalentTo
      ((D'.toSection.pullback (GridDiscs.toLittleDiscs n).ofNerve).pullback
        (nerveMap (SmallGrid.toGrid n))).app := by
  let S := Rectification.symmetricMonoidal hq
  have hF : ∀ c, Quasicategory (S.diagram.obj c) := fun c ↦ S.isQuasicategory c
  let bc := nerveMap (SmallGrid.toBase n) ≫ nerveMap (cutGamma n)
  have hc : smallCubes hn ≫ partToGamma n = bc :=
    (toPart_partToGamma _ _).trans (congrArg nerveMap (smallCubesFunctor_familyGamma hn))
  have hψ : (nerveMap (SmallGrid.toGrid n) ≫ (GridDiscs.toLittleDiscs n).ofNerve) ≫
      discsToPart n ≫ partToGamma n =
        nerveMap (SmallGrid.toBase n) ≫ nerveMap (SegalGamma.ofSimplices n) :=
    (congrArg ((nerveMap (SmallGrid.toGrid n) ≫ (GridDiscs.toLittleDiscs n).ofNerve) ≫ ·)
      (discsToPart_partToGamma (n := n))).trans rfl
  have lifts : ∀ {k : SSet.uliftFunctor.{u, 0}.obj (ballsPart n : SSet.{0}) ⟶ elements q}
      (_ : k ≫ elementsBase q = SSet.uliftFunctor.map (partToGamma n) ≫ segalNerve),
      (SSet.uliftFunctor.map (smallCubes hn) ≫ k) ≫ elementsBase q =
        SSet.uliftFunctor.map bc ≫ segalNerve := fun hk ↦ by
    rw [Category.assoc, hk, ← hc, Functor.map_comp, Category.assoc]
    rfl
  let sc : NerveSection bc S.diagram := sectionOfLift bc _ (lifts hg)
  let sc' : NerveSection bc S.diagram := sectionOfLift bc _ (lifts hg')
  have hsc : sc.IsEquivalentTo sc'.app :=
    (isEquivalentTo_sectionOfLift_iff hq (lifts hg) (lifts hg')).2
      (by rw [Category.assoc, Category.assoc]; exact h)
  have balls : ∀ (k : SSet.uliftFunctor.{u, 0}.obj (ballsPart n : SSet.{0}) ⟶ elements q)
      (hk : k ≫ elementsBase q = SSet.uliftFunctor.map (partToGamma n) ≫ segalNerve),
      ∃ sb : NerveSection (nerveMap (SmallGrid.toBase n) ≫ nerveMap (SegalGamma.ofSimplices n))
          S.diagram,
        (∀ {m} (x : (CategoryTheory.nerve (SmallGrid n)).obj m),
          sb.app x ≍ (sectionOfLift (partToGamma n) k hk).app ((smallBalls n).app m x)) ∧
        sb.IsEquivalentTo ((sectionOfLift bc _ (lifts hk)).reindex (cutGammaIso n).inv).app := by
    intro k hk
    let G : NerveSection (partToGamma n) S.diagram := sectionOfLift (partToGamma n) k hk
    obtain ⟨sb, hsb, -⟩ := NerveSection.exists_heq_of_eq hψ ((G.pullback (discsToPart n)).pullback
      (nerveMap (SmallGrid.toGrid n) ≫ (GridDiscs.toLittleDiscs n).ofNerve))
    exact ⟨sb, fun x ↦ hsb x, isEquivalentTo_reindex_inv
      (isEquivalentTo_smallCubes hn hF G
        (fun _ hx ↦ isEquivalenceEdge_sectionOfLift_of_isEquivalenceEdge hq hk hx) sb _
        (fun x ↦ hsb x) fun x ↦ sectionOfLift_heq (smallCubes hn) hc hk (lifts hk) x)⟩
  obtain ⟨sb, hsb, hs⟩ := balls g hg
  obtain ⟨sb', hsb', hs'⟩ := balls g' hg'
  have hr := hs.trans hF ((hsc.reindex (b := nerveMap (SmallGrid.toBase n))
    (cutGammaIso n).inv).trans hF (hs'.symm hF))
  exact NerveSection.IsEquivalentTo.congr (h := hr) rfl
    (fun x ↦ (hsb x).trans (hD _).symm) fun x ↦ (hsb' x).trans (hD' _).symm

/-- Lifts on families of cubes and balls whose algebras over little discs are equivalent are
naturally equivalent over the base. -/
theorem areNaturallyEquivalentOver_of_discAlgebra (hq : IsSymmetricMonoidal q)
    {g g' : SSet.uliftFunctor.{u, 0}.obj (ballsPart n : SSet.{0}) ⟶ elements q}
    (hg : g ≫ elementsBase q = SSet.uliftFunctor.map (partToGamma n) ≫ segalNerve)
    (hg' : g' ≫ elementsBase q = SSet.uliftFunctor.map (partToGamma n) ≫ segalNerve)
    {D D' : DiscAlgebra n (Rectification.symmetricMonoidal hq)}
    (hD : ∀ {m} (x : (LittleDiscs.nerve n).obj m),
      D.toSection.app x ≍ (sectionOfLift (partToGamma n) g hg).app ((discsToPart n).app m x))
    (hD' : ∀ {m} (x : (LittleDiscs.nerve n).obj m),
      D'.toSection.app x ≍ (sectionOfLift (partToGamma n) g' hg').app ((discsToPart n).app m x))
    (h : D.toSection.IsEquivalentTo D'.toSection.app) :
    AreNaturallyEquivalentOver q (g ≫ elementsToTotal q) (g' ≫ elementsToTotal q) := by
  have lifts : ∀ {k : SSet.uliftFunctor.{u, 0}.obj (ballsPart n : SSet.{0}) ⟶ elements q}
      (_ : k ≫ elementsBase q = SSet.uliftFunctor.map (partToGamma n) ≫ segalNerve),
      (SSet.uliftFunctor.map (discsToPart n) ≫ k) ≫ elementsBase q =
        SSet.uliftFunctor.map (discsToPart n ≫ partToGamma n) ≫ segalNerve := fun hk ↦ by
    rw [Category.assoc, hk, Functor.map_comp, Category.assoc]
    rfl
  have e := (isEquivalentTo_sectionOfLift_iff hq (lifts hg) (lifts hg')).1
    (NerveSection.IsEquivalentTo.congr (h := h) discsToPart_partToGamma.symm
      (fun x ↦ (hD x).trans (sectionOfLift_heq (discsToPart n) rfl hg (lifts hg) x).symm)
      fun x ↦ (hD' x).trans (sectionOfLift_heq (discsToPart n) rfl hg' (lifts hg') x).symm)
  rw [Category.assoc, Category.assoc] at e
  refine hq.isCoCartesianFibration.areNaturallyEquivalentOver_of_precomp
    (CatTransfer.isEquivalence_uliftMap isEquivalence_discsToPart) ?_ e
  exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·)
    (elementsToTotal_comp (I := FinPtd.{u}) (p := q))).trans (hg.trans (hg'.symm.trans
      ((congrArg (g' ≫ ·) (elementsToTotal_comp (I := FinPtd.{u}) (p := q))).symm.trans
        (Category.assoc _ _ _).symm))))

end FactorizationHomology.Iterated

namespace FactorizationHomology

open Iterated

variable {n : ℕ} {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- **Algebras over little cubes which agree on grids of cubes are equivalent.** -/
theorem areNaturallyEquivalentOver_of_toCubeFamilies (hn : 1 ≤ n) (hq : IsSymmetricMonoidal q)
    {A A' : (cubeFamilies.{u} n : SSet.{u}) ⟶ V}
    (hA : IsSymMonFunctor (cubeFamilies.proj n) q A)
    (hA' : IsSymMonFunctor (cubeFamilies.proj n) q A')
    (h : AreNaturallyEquivalentOver q (CubeGrid.toCubeFamilies n ≫ A)
      (CubeGrid.toCubeFamilies n ≫ A')) :
    AreNaturallyEquivalentOver q A A' := by
  have : SSet.Quasicategory NFin.{u} :=
    inferInstanceAs (SSet.Quasicategory (CategoryTheory.nerve FinPtd.{u}))
  have := hq.isCoCartesianFibration.1
  have : SSet.Quasicategory V := SSet.quasicategory_of_innerFibration q
  have hn₀ : 0 < n := hn
  obtain ⟨g, hg, hgA, hp⟩ := exists_ballsLift hq hA
  obtain ⟨g', hg', hgA', hp'⟩ := exists_ballsLift hq hA'
  obtain ⟨D, hD⟩ := exists_discAlgebra_of_ballsLift hq hg hp
  obtain ⟨D', hD'⟩ := exists_discAlgebra_of_ballsLift hq hg' hp'
  have hbox : AreNaturallyEquivalentOver q (boxCubes n ≫ A) (boxCubes n ≫ A') := by
    have e := h.precomp_of_quasicategory (boxMap n)
    rwa [← Category.assoc, ← Category.assoc] at e
  let φ := nerveMap (smallToBox hn₀) ≫ boxPart n
  have hφ : SSet.uliftFunctor.map φ ≫ CubeCollage.cubesToFamilies n =
      SSet.uliftFunctor.map (nerveMap (smallToBox hn₀)) ≫ boxCubes n := by
    rw [Functor.map_comp, Category.assoc, boxPart_cubesToFamilies]
  have hφc : φ ≫ cubesToPart n = smallCubes hn₀ := SSet.hom_ext fun m ↦
    ConcreteCategory.hom_ext _ _ fun x ↦ smallToBox_boxPart hn₀ x
  have small : ∀ {k : SSet.uliftFunctor.{u, 0}.obj (ballsPart n : SSet.{0}) ⟶ elements q}
      {B : (cubeFamilies.{u} n : SSet.{u}) ⟶ V},
      AreNaturallyEquivalentOver q
        (SSet.uliftFunctor.map (cubesToPart n) ≫ k ≫ elementsToTotal q)
        (CubeCollage.cubesToFamilies n ≫ B) →
      AreNaturallyEquivalentOver q
        (SSet.uliftFunctor.map (smallCubes hn₀) ≫ k ≫ elementsToTotal q)
        (SSet.uliftFunctor.map (nerveMap (smallToBox hn₀)) ≫ boxCubes n ≫ B) := fun {k B} hk ↦
    (congrArg₂ (AreNaturallyEquivalentOver q)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ k ≫ elementsToTotal q)
        ((Functor.map_comp _ _ _).symm.trans (congrArg (fun f ↦ SSet.uliftFunctor.map f) hφc))))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ B) hφ).trans
        (Category.assoc _ _ _)))).mp (hk.precomp_of_quasicategory (SSet.uliftFunctor.map φ))
  have hsmall := (small hgA).trans_of_nerve
    ((hbox.precomp_of_quasicategory _).trans_of_nerve (small hgA').symm_of_nerve)
  have hDD := DiscAlgebra.isEquivalentTo_of_smallGrid hn
    (isEquivalentTo_smallGrid_of_smallCubes hq hn₀ hg hg' hD hD' hsmall)
  exact CubeCollage.areNaturallyEquivalentOver_cubeFamilies hq.isCoCartesianFibration hA hA'
    (hgA.symm_of_nerve.trans_of_nerve
      (((areNaturallyEquivalentOver_of_discAlgebra hq hg hg' hD hD' hDD).precomp_of_quasicategory
        _).trans_of_nerve hgA'))

end FactorizationHomology
