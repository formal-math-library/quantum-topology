import Canon.InfinityCat.EnvelopingAlgebra.Commutative
import Canon.InfinityCat.EnvelopingAlgebra.Trace
import Canon.Lemmas.FoundationalLemmas.RegularBimodule.Invariance
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.CutAxis
import Canon.Lemmas.InfinityCat.ModuleCategory.CentreFunctor
import Canon.Lemmas.InfinityCat.ModuleCategory.TrivialBase
import Canon.Lemmas.InfinityCat.ModuleCategory.UnitFunctor
import Canon.Lemmas.InfinityCat.Witnesses.MonoidTrace.Commutative
import Canon.Lemmas.SatakeTheory.Tori.StrictStructure
import Canon.Models.FurtherNotions.EnvelopingAlgebra.LinearPowerSets
import Canon.Models.FurtherNotions.EnvelopingAlgebra.MonoidIntervals
import Canon.Models.FurtherNotions.EnvelopingAlgebra.Noncommutative
import Canon.Models.FurtherNotions.EnvelopingAlgebra.PowerSetBimodule
import Canon.Models.FurtherNotions.InfinityCat.PowerSets.EmptyFamilies
import Mathlib.Data.ZMod.Basic
import Canon.InfinityCat.CommutativeModules.Sanity
import Canon.Lemmas.InfinityCat.ModuleCategory.AssociatedEnds
import Canon.Lemmas.InfinityCat.ModuleCategory.TrivialCentre
import Canon.Lemmas.Supplements.AlgebrasUnder.LinearAlgebras
import Canon.Lemmas.Supplements.AlgebrasUnder.Presentable
import Canon.Models.FurtherNotions.EnvelopingAlgebra.CommutativePowerSets
import Canon.Lemmas.Supplements.AlgebrasUnder.InvertibleObjects
import Canon.Lemmas.Supplements.AlgebrasUnder.UnitFunctor
import Canon.Lemmas.Supplements.InvertibleObjects.AlgebraOver

/-!
# Tests for the centre of a monoidal presentable infinity-category

Every associative algebra in `Pr^L`, or among the presentable infinity-categories that are linear
over a base, is a bimodule over itself in one way only, up to equivalence.  It has a centre, unique
up to equivalence, with the identity among its objects.  The centre of the base is the base, and
over the unit linearity is no condition.

A monoid is an algebra among the sets, which have their subsets as presentable infinity-categories.
The linear endofunctors of the subsets are the ordinary centre of the monoid of subsets.  For the
permutations of three points multiplication from the left alone will not do, and neither will the
algebra in place of `A ⊗ A^op`.

An algebra over a base is a presentably symmetric monoidal infinity-category with a symmetric
monoidal functor from the base that preserves small colimits.  The subsets of a commutative monoid
are one over those of another, by the images under a homomorphism.
-/

namespace FurtherTheory.CommEnvelopingAlgebraSanity

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open InfinityCat MonoidBar MonoidTrace FurtherNotions.PowerSetBimodule
open scoped Pointwise

noncomputable section

/-! ### Algebras among presentable infinity-categories -/

section Centre

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {U : V ⟶ PrLTensor.{w, u}}
  {A A' : assNerve.{u + 1} ⟶ V} {T T' M M' Z Z' : SSet.{u}}
  {p : T ⟶ NDelta.{u} 1} {r : M ⟶ T} {p' : T' ⟶ NDelta.{u} 1} {r' : M' ⟶ T'}
  {F : Z ⟶ (ihom M).obj M} {F' : Z' ⟶ (ihom M').obj M'}

/-- The functor to `Pr^L` is lax symmetric monoidal. -/
theorem isOperadMap (hU : IsLinearPresentable q U) : IsOperadMap q PrLTensor.proj U := by
  obtain h | ⟨B, h⟩ := hU <;> cases h
  · exact ⟨Category.id_comp _, fun _ => id⟩
  · exact isOperadMap_forgetLinear B

/-- **Every algebra is a bimodule** over itself. -/
theorem exists_isSelfBimodule [IsSymmetricMonoidal q] (hU : IsOperadMap q PrLTensor.proj U)
    (hA : IsOperadMap (assProj ≫ nfinInv) q A) :
    ∃ (T M : SSet.{u}) (p : T ⟶ NDelta.{u} 1) (r : M ⟶ T), IsSelfBimodule q U A p r :=
  let ⟨T, M, _, p, r, _, h, _⟩ := exists_isHochschildCentre hU hA
  ⟨T, M, p, r, h⟩

/-- **The bimodule is unique**: the others are the equivalent left-tensored infinity-categories. -/
theorem isSelfBimodule_iff (h : IsSelfBimodule q U A p r) :
    IsSelfBimodule q U A p' r' ↔ IsLeftTensored p' r' ∧
      ∃ (m : M ⟶ M') (t : T ⟶ T'), IsEquivalenceOver (r ≫ p) (r' ≫ p') m ∧
        IsEquivalenceOver p p' t ∧ AreNaturallyEquivalentOver p' (m ≫ r') (r ≫ t) := by
  refine ⟨fun h' => ⟨let ⟨_, _, hr'⟩ := h'.exists_bimodule; hr'.1, h.exists_isEquivalenceOver h'⟩,
    fun ⟨hr', h'⟩ => ?_⟩
  have := quasicategory_nDelta_one.{u}
  obtain ⟨N, hN, hr⟩ := h.exists_bimodule
  exact { h with exists_bimodule := ⟨N, hN, hr',
    (hr.2.iff_exists_isEquivalenceOver (isCoCartesianFibration_catElementsProj _)).2 h'⟩ }

/-- **Equivalent algebras are the same bimodule.** -/
theorem isSelfBimodule_of_areNaturallyEquivalentOver (h : IsSelfBimodule q U A p r)
    (hA' : IsOperadMap (assProj ≫ nfinInv) q A') (hA : AreNaturallyEquivalentOver q A' A) :
    IsSelfBimodule q U A' p r := by
  have hq := h.isSymmetricMonoidal
  have : InnerFibration q := hq.isCoCartesianFibration.1
  obtain ⟨N, hN, hr⟩ := h.exists_bimodule
  have hs := (onIntervals hA').2.1.trans (onIntervals h.isAlgebra).2.1.symm
  obtain ⟨H, h₀, h₁, hH, hinv⟩ := (SatakeTheory.Tori.areNaturallyEquivalentOver_of_fst
    ((onIntervals_comp_fst hA').symm ▸ (onIntervals_comp_fst h.isAlgebra).symm ▸
      CatTransfer.areNaturallyEquivalentOver_comp_left (AssociativeCut.simplexMap ≫ cutNerve)
        hA) hs).exists_invertibleTransformation
  exact { h with isAlgebra := hA', exists_bimodule := ⟨N,
    FoundationalLemmas.RegularBimodule.isRegularBimodule_of_invertible_algebra q hN H h₀ h₁
      (hH.trans ((congrArg (fst _ _ ≫ ·) (onIntervals hA').2.1).trans (Category.comp_id _))) hinv,
    hr⟩ }

/-- The infinity-category that an associative algebra is. -/
abbrev categoryOf (U : V ⟶ PrLTensor.{w, u}) (A : assNerve.{u + 1} ⟶ V) : SSet.{u} :=
  (CatInfty.obj (opValue.app _ ((A ≫ U).app _ ((AssociativeCut.simplexMap ≫ cutNerve).app _
    (NDelta.corolla 1))))).obj

/-- **The pairs act on the algebra**: the infinity-category on which `A ⊗ A^op` acts is that of
`A`, which is presentable, and the action preserves colimits in each variable. -/
theorem exists_isEquivalence_underlying (h : IsSelfBimodule q U A p r) :
    IsPresentablyLeftTensored.{w} p r ∧
      ∃ e : categoryOf U A ⟶ tensoredUnderlying p r, IsEquivalence e := by
  have hq := h.isSymmetricMonoidal
  have := isDeltaMonoidal_of_isPullback_cut (IsPullback.of_hasPullback q (NDelta.cut.{u + 1} 1)) hq
  obtain ⟨N, hN, hr⟩ := h.exists_bimodule
  refine ⟨hr.isPresentablyLeftTensored hq.isCoCartesianFibration h.isOperadMap N.2, ?_⟩
  obtain ⟨-, μ, -, hμ, -⟩ := hr.exists_action
  obtain ⟨e, ⟨I⟩, h₁, h₀⟩ :=
    FoundationalLemmas.RegularBimodule.exists_invertible_underlying q hN
  let e' : Edge (((onIntervals h.isAlgebra).1 ≫ pullback.fst q (NDelta.cut.{u + 1} 1)).app _
      (NDelta.corolla 1)) ((pullback.fst q (NDelta.cut.{u + 1} 1)).app _
        (leftModuleUnderlying _ N.1)) := ⟨e, h₁, h₀⟩
  have he : IsInvertibleEdge e' := isInvertibleEdge_of_edge_eq (f := Edge.mk' e) rfl
    ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  exact (congrArg (fun φ : NDelta.{u + 1} 1 ⟶ V =>
    ∃ e : (CatInfty.obj (opValue.app _ (U.app _ (φ.app _ (NDelta.corolla 1))))).obj ⟶
      tensoredUnderlying p r, IsEquivalence e) (onIntervals_comp_fst h.isAlgebra)).mp
        ⟨_, (CatTransfer.isEquivalence_functor ((he.map U).map opValue)).comp hμ⟩

/-- **Every algebra has a centre.** -/
theorem exists_centre [IsSymmetricMonoidal q] (hU : IsLinearPresentable q U)
    (hA : IsOperadMap (assProj ≫ nfinInv) q A) :
    ∃ (T M Z : SSet.{u}) (p : T ⟶ NDelta.{u} 1) (r : M ⟶ T) (F : Z ⟶ (ihom M).obj M),
      IsHochschildCentre q U A p r F :=
  let ⟨T, M, Z, p, r, F, h⟩ := exists_isHochschildCentre (isOperadMap hU) hA
  ⟨T, M, Z, p, r, F, h, hU⟩

/-- **It is unique** up to equivalence. -/
theorem exists_isEquivalence (h : IsHochschildCentre q U A p r F)
    (h' : IsHochschildCentre q U A p' r' F') : ∃ z : Z ⟶ Z', IsEquivalence z :=
  h.through.exists_isEquivalence h'.through

/-- An equivalent infinity-category will do for the linear endofunctors. -/
theorem through_comp (h : IsHochschildCentre.Through q U A p r F) {e : Z' ⟶ Z}
    (he : IsEquivalence e) : IsHochschildCentre.Through q U A p r (e ≫ F) :=
  let ⟨hM, i, hi, hF⟩ := h
  ⟨hM, e ≫ i, he.comp hi, by rw [Category.assoc, hF]⟩

/-- An equivalent infinity-category is the centre too. -/
theorem isHochschildCentre_comp (h : IsHochschildCentre q U A p r F) {e : Z' ⟶ Z}
    (he : IsEquivalence e) : IsHochschildCentre q U A p r (e ≫ F) :=
  ⟨through_comp h.through he, h.isLinearPresentable⟩

/-- Every form of the bimodule will do. -/
theorem exists_isHochschildCentre_iff (hU : IsLinearPresentable q U) :
    (∃ (Z : SSet.{u}) (F : Z ⟶ _), IsHochschildCentre q U A p r F) ↔ IsSelfBimodule q U A p r :=
  ⟨fun ⟨_, _, h⟩ => h.through.1, fun h =>
    have := h.isSymmetricMonoidal
    let ⟨_, hN, hr⟩ := h.exists_bimodule
    ⟨_, _, isHochschildCentre_ι h.isOperadMap h.isAlgebra hN hr, hU⟩⟩

/-- **Equivalent algebras have the same centre.** -/
theorem isHochschildCentre_of_areNaturallyEquivalentOver (h : IsHochschildCentre q U A p r F)
    (hA' : IsOperadMap (assProj ≫ nfinInv) q A') (hA : AreNaturallyEquivalentOver q A' A) :
    IsHochschildCentre q U A' p r F :=
  ⟨⟨isSelfBimodule_of_areNaturallyEquivalentOver h.through.1 hA' hA, h.through.2⟩,
    h.isLinearPresentable⟩

/-- **The identity lies in the centre**, up to equivalence. -/
theorem exists_identity (h : IsHochschildCentre q U A p r F) :
    ∃ (z : Z _⦋0⦌) (e : Edge (F.app _ z) (homVertexEquiv M M (𝟙 M))), IsInvertibleEdge e := by
  obtain ⟨⟨-, ⟨_, -⟩, -⟩, -⟩ := exists_isEquivalence_underlying h.through.1
  obtain ⟨e, ⟨_, _, g, -, hg⟩, rfl⟩ := h.through.2
  have hi : (isLinearFunctor_id p r).underlying = 𝟙 _ :=
    (cancel_mono (tensoredUnderlying p r).ι).1 rfl
  let i : (cocontinuousLinearFunctors.{w} p r r : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv M M (𝟙 M), (vertex_mem_linearFunctors_iff _).2 (by
      rw [Equiv.symm_apply_apply]
      exact isLinearFunctor_id p r), (vertex_mem_fullSubcomplex_iff _).2 (by
        change ∃ h : IsLinearFunctor p r r ((homVertexEquiv M M).symm _), _
        rw [Equiv.symm_apply_apply]
        exact ⟨isLinearFunctor_id p r, hi ▸ (isEquivalence_of_isIso (𝟙 _)).preservesSmallColimits⟩)⟩
  obtain ⟨a, ha⟩ := hg.exists_edge i
  exact ⟨g.app _ i, a.map (Subcomplex.ι _), ha.map _⟩

end Centre

/-! ### Algebras among linear presentable infinity-categories -/

section Linear

variable {B : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌}
  {H : (commutativeAlgebras (commutativeModulesOver.proj PrLTensor.proj B)) _⦋0⦌}
  {A : assNerve.{u + 1} ⟶ commutativeModulesOver PrLTensor.proj.{w, u} B}
  {C : SSet.{u}} {qC : C ⟶ NFin.{u}} {f : catElements (PrLTensor.algebraDiagram B) ⟶ C}

/-- **The functor is symmetric monoidal**: it lies over the pointed finite sets and keeps
coCartesian edges. -/
theorem isCoCartesianEdge_of_isAlgebraOver (h : IsAlgebraOver B H qC f) :
    f ≫ qC = catElements.proj _ ∧ IsCoCartesianFibration qC ∧
      ∀ e, IsCoCartesianEdge (catElements.proj _) e → IsCoCartesianEdge qC (f.app _ e) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨G, -, -, -, hG, h⟩ := h
  have hP := isCoCartesianFibration_catElementsProj (mapDiagram (forgetLinear B) G)
  obtain ⟨hf, h⟩ := h.isAssociatedMap hP (isPullback_firstPart hG)
  exact ⟨hf, h.isCoCartesianFibration hP, fun e he => h.isCoCartesianEdge_app hP (hf ▸ he)⟩

/-- **The functor leads to `H`**: its target is the symmetric monoidal infinity-category that the
algebra `H` is. -/
theorem exists_isClassifyingEquivalence (h : IsAlgebraOver B H qC f) :
    ∃ c, IsClassifyingEquivalence (PrLTensor.diagram (algebraSection _ H ≫ forgetLinear B)) qC
      c := by
  obtain ⟨G, -, -, hH, hG, h⟩ := h
  rw [← hH]
  exact (exists_isClassifyingEquivalence_diagram (h.isAssociatedMap
    (isCoCartesianFibration_catElementsProj _) (isPullback_firstPart hG)).2).2

/-- Every algebra over `B` defines its underlying associative algebra. -/
theorem definesAlgebra (h : IsAlgebraOver B H qC f) :
    DefinesAlgebra B qC f (underlyingAssociative _ H) :=
  definesAlgebra_underlyingAssociative h

/-- The diagram of infinity-categories on `N(Δᵒᵖ)` that an associative algebra is. -/
abbrev diagramOfAlgebra (A : assNerve.{u + 1} ⟶ commutativeModulesOver PrLTensor.proj.{w, u} B) :
    SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1) ⟶ CatInfty.{u} :=
  liftedNerveMap (DeltaN.changeUniverse 1) ≫ (AssociativeCut.simplexMap ≫ cutNerve ≫ A) ≫
    forgetLinear B ≫ PrLTensor.inclusion ≫ CatInftyTimes.product

/-- **The algebra that `C` defines** is the monoidal infinity-category underlying `C`. -/
theorem exists_isClassifyingEquivalence_associativeMonoidal (h : DefinesAlgebra B qC f A) :
    ∃ c, IsClassifyingEquivalence (diagramOfAlgebra A) (associativeMonoidal qC) c := by
  obtain ⟨H, hH, hA⟩ := h
  obtain ⟨c, hc⟩ := exists_isClassifyingEquivalence hH
  have hq := IsPullback.of_hasPullback qC (NDelta.cut.{u} 1)
  obtain ⟨c', -, hc'⟩ := hc.2.exists_baseChange (isCoCartesianFibration_catElementsProj _) hc.1
    (isPullback_elementsPull CatObj.forget (NDelta.cut.{u} 1) _) hq
  have : Quasicategory CatInfty.{u} := Straightening.quasicategory_catInfty
  have := quasicategory_nDelta_one.{u}
  have hA' := hA.areNaturallyEquivalent.comp_left (AssociativeCut.simplexMap ≫ cutNerve)
  rw [Category.assoc, Category.assoc, cutNerve_comp_underlyingAssociative] at hA'
  obtain ⟨a, ha⟩ := exists_isEquivalenceOver_catElements_of_areNaturallyEquivalent
    (((hA'.comp_right (forgetLinear B ≫ PrLTensor.inclusion ≫
      CatInftyTimes.product)).comp_left (liftedNerveMap (DeltaN.changeUniverse 1))).symm)
  exact ⟨a ≫ c', hc.1.of_isPullback hq, ha.comp hc' (isCoCartesianFibration_catElementsProj _)⟩

/-- **In `Pr^L` the algebra is `C`** as a commutative algebra, without its commutativity. -/
theorem exists_commutativeAlgebra (h : DefinesAlgebra B qC f A) :
    ∃ (H₀ : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌) (c : _),
      IsClassifyingEquivalence (PrLTensor.algebraDiagram H₀) qC c ∧ AreNaturallyEquivalentOver
        PrLTensor.proj (A ≫ forgetLinear B) (underlyingAssociative PrLTensor.proj H₀) := by
  obtain ⟨H, hH, hA⟩ := h
  have hs := isOperadMap_algebraSection _ H
  have hF := isOperadMap_forgetLinear B
  obtain ⟨H₀, h₀⟩ := exists_algebraSection_eq (q := PrLTensor.proj.{w, u})
    (O := algebraSection _ H ≫ forgetLinear B)
    ⟨by rw [Category.assoc, hF.1, hs.1], fun e he => hF.2 _ (hs.2 e he)⟩
  obtain ⟨c, hc⟩ := exists_isClassifyingEquivalence hH
  refine ⟨H₀, ?_⟩
  rw [PrLTensor.algebraDiagram, underlyingAssociative, h₀]
  have := PrLTensor.innerFibration_proj.{w, u}
  exact ⟨c, hc, CatTransfer.areNaturallyEquivalentOver_comp_right (forgetLinear B) hF.1 hA⟩

/-- **A commutative algebra has `n` compatible products for every `n`**: what `C` defines is an
algebra over `Δⁿ`, which on each of the `n` axes is the associative algebra. -/
theorem exists_isDeltaAlg (h : DefinesAlgebra B qC f A) (n : ℕ) :
    ∃ a : NDelta.{u + 1} n ⟶
        pullback (commutativeModulesOver.proj PrLTensor.proj B) (NDelta.cut.{u + 1} n),
      IsDeltaAlg (𝟙 _) (pullback.snd _ _) a ∧ ∀ k,
        AreNaturallyEquivalentOver (commutativeModulesOver.proj PrLTensor.proj B)
          (AssociativeCut.simplexMap ≫ cutNerve ≫ A)
          (NDelta.incl k ≫ a ≫ pullback.fst _ _) := by
  obtain ⟨H, -, hA⟩ := h
  have hH := isOperadMap_algebraSection _ H
  have hA' := CatTransfer.areNaturallyEquivalentOver_comp_left
    (AssociativeCut.simplexMap ≫ cutNerve) hA
  rw [Category.assoc, Category.assoc, cutNerve_comp_underlyingAssociative] at hA'
  let a : NDelta.{u + 1} n ⟶
      pullback (commutativeModulesOver.proj PrLTensor.proj B) (NDelta.cut.{u + 1} n) :=
    pullback.lift (NDelta.cut n ≫ algebraSection _ H) (𝟙 _)
      (by rw [Category.assoc, hH.1, Category.comp_id, Category.id_comp])
  have ha : a ≫ pullback.fst _ _ = NDelta.cut n ≫ algebraSection _ H := pullback.lift_fst _ _ _
  refine ⟨a, ⟨pullback.lift_snd _ _ _, fun e _ he =>
    IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_⟩, fun k => ?_⟩
  · rw [← NatTrans.comp_app_apply, ha]
    exact (hH.2 ((NDelta.cut n).app _ e)
      ⟨DeltaN.existsUnique_cut_map_eq_some_of_isInert he, isCoCartesianEdge_id _⟩).2
  · rwa [ha, ← Category.assoc (NDelta.incl k), NDelta.incl_comp_cut]

variable (H) in
/-- **Every commutative algebra over `B` has a functor** from `B`. -/
theorem exists_functor : ∃ (C : SSet.{u}) (qC : C ⟶ NFin.{u})
    (f : catElements (PrLTensor.algebraDiagram B) ⟶ C), IsAlgebraOver B H qC f :=
  exists_isAlgebraOver H

/-- **The functor is unique** up to an equivalence of its targets. -/
theorem isAlgebraOver_iff {C' : SSet.{u}} {qC' : C' ⟶ NFin.{u}}
    {f' : catElements (PrLTensor.algebraDiagram B) ⟶ C'} (h : IsAlgebraOver B H qC f) :
    IsAlgebraOver B H qC' f' ↔
      ∃ c, IsEquivalenceOver qC qC' c ∧ AreNaturallyEquivalentOver qC' f' (f ≫ c) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  refine ⟨h.exists_isEquivalenceOver, fun ⟨c, hc, hf⟩ => ?_⟩
  have hq := hc.isCoCartesianFibration (isCoCartesianEdge_of_isAlgebraOver h).2.1
  obtain ⟨G, hG, hO, hH, hφ, h⟩ := h
  exact ⟨G, hG, hO, hH, hφ, h.comp (isCoCartesianFibration_catElementsProj _) hq hc hf⟩

/-- An equivalent algebra will do. -/
theorem definesAlgebra_of_areNaturallyEquivalentOver
    [IsSymmetricMonoidal (commutativeModulesOver.proj PrLTensor.proj.{w, u} B)]
    {A' : assNerve.{u + 1} ⟶ commutativeModulesOver PrLTensor.proj.{w, u} B}
    (h : DefinesAlgebra B qC f A)
    (hA : AreNaturallyEquivalentOver (commutativeModulesOver.proj PrLTensor.proj B) A' A) :
    DefinesAlgebra B qC f A' :=
  let ⟨H, hH, h⟩ := h
  ⟨H, hH, CatTransfer.areNaturallyEquivalentOver_trans IsSymmetricMonoidal.isCoCartesianFibration
    hA h⟩

variable [IsSymmetricMonoidal PrLTensor.proj.{w, u}]

variable (B) in
/-- The algebra `B` is the unit of `Pr^L`: it carries all maps of pointed sets to coCartesian
edges. -/
abbrev IsUnit : Prop :=
  ∀ e, IsCoCartesianEdge PrLTensor.proj ((algebraSection PrLTensor.proj B).app (op ⦋1⦌) e)

/-- `Pr^L` has a unit. -/
theorem exists_unit : ∃ B : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌, IsUnit B := by
  obtain ⟨O, hO, h⟩ := exists_isTrivial PrLTensor.proj.{w, u}
  obtain ⟨B, rfl⟩ := exists_algebraSection_eq (q := PrLTensor.proj.{w, u}) (O := O) ⟨hO, fun e he =>
    ⟨(congrArg (fun φ : NFin.{u + 1} ⟶ NFin.{u + 1} => NFin.IsInertEdge (φ.app _ e)) hO).mpr he.1,
      h e⟩⟩
  exact ⟨B, h⟩

variable [IsSymmetricMonoidal (commutativeModulesOver.proj PrLTensor.proj.{w, u} B)]

/-- **The centre of the base is the base.**  The base `B` is an algebra over itself, whose centre
consists of the objects of `B`. -/
theorem exists_centre_base {D : SSet.{u}} {q : D ⟶ NFin.{u}}
    {c : catElements (PrLTensor.algebraDiagram B) ⟶ D}
    (h : IsClassifyingEquivalence (PrLTensor.algebraDiagram B) q c) :
    ∃ H, IsAlgebraOver B H q c ∧ ∃ F : (underlying q : SSet.{u}) ⟶ _,
      IsHochschildCentre (commutativeModulesOver.proj PrLTensor.proj B) (forgetLinear B)
        (underlyingAssociative _ H) (associativeMonoidal q)
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal q) (𝟙 _)) F :=
  exists_base h

/-- **Over the unit of `Pr^L`** every symmetric monoidal presentable infinity-category `C` defines
an associative algebra, and it is the one that `C` is in `Pr^L` when its commutativity is
forgotten. -/
theorem exists_definesAlgebra_iff (hB : IsUnit B) (a : assNerve.{u + 1} ⟶ PrLTensor.{w, u}) :
    (∃ (f : _ ⟶ C) (A : _), DefinesAlgebra B qC f A ∧
      AreNaturallyEquivalentOver PrLTensor.proj a (A ≫ forgetLinear B)) ↔
    ∃ (H₀ : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌) (c : _),
      IsClassifyingEquivalence (PrLTensor.algebraDiagram H₀) qC c ∧
        AreNaturallyEquivalentOver PrLTensor.proj a (underlyingAssociative PrLTensor.proj H₀) := by
  have hp : IsCoCartesianFibration PrLTensor.proj.{w, u} :=
    IsSymmetricMonoidal.isCoCartesianFibration
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  constructor
  · rintro ⟨f, A, h, ha⟩
    obtain ⟨H₀, c, hc, hA⟩ := exists_commutativeAlgebra h
    exact ⟨H₀, c, hc, CatTransfer.areNaturallyEquivalentOver_trans hp ha hA⟩
  · rintro ⟨H₀, c, hc, ha⟩
    obtain ⟨f, H, h, hs⟩ := exists_isAlgebraOver_of_isTrivial hB hc
    exact ⟨f, _, definesAlgebra h, CatTransfer.areNaturallyEquivalentOver_trans hp ha
      (CatTransfer.areNaturallyEquivalentOver_comp_left AssociativeCut.forgetMap hs)⟩

/-- **Over the unit of `Pr^L`** linearity is no condition: an algebra over the unit and the
underlying algebra in `Pr^L` have the same centre. -/
theorem isHochschildCentre_iff_of_isUnit (h : IsUnit B)
    (hA : IsOperadMap (assProj ≫ nfinInv) (commutativeModulesOver.proj PrLTensor.proj B) A)
    {T M Z : SSet.{u}} {p : T ⟶ NDelta.{u} 1} {r : M ⟶ T} {F : Z ⟶ (ihom M).obj M} :
    IsHochschildCentre (commutativeModulesOver.proj PrLTensor.proj B) (forgetLinear B) A p r F ↔
      IsHochschildCentre PrLTensor.proj (𝟙 _) (A ≫ forgetLinear B) p r F :=
  isHochschildCentre_iff_of_isTrivial h hA

end Linear

/-! ### The subsets of a monoid -/

section Subsets

open FurtherNotions.OrderedEndofunctors

attribute [local instance] MulAction.prodOfSMulCommClass TypeProd.isSymmetricMonoidal_proj

variable {M P X : Type} [Monoid M] [Monoid P] [MulAction P X]

/-- The functor `F` makes `Z` the linear endofunctors of the subsets of the monoid `M`, where the
subsets of `P`, acting on those of `X`, are `M` as a bimodule over itself. -/
abbrev IsCentre (M P X : Type) [Monoid M] [Monoid P] [MulAction P X] {Z : SSet.{0}}
    (F : Z ⟶ (ihom (Total (Set P) (Set X))).obj (Total (Set P) (Set X))) : Prop :=
  IsHochschildCentre.Through TypeProd.proj PowerSets.map (monoidAlgebra M) (orderedBarProj (Set P))
    (OrderedAction.proj (Set P) (Set X)) F

variable (M) in
/-- The monoid on the intervals. -/
theorem onIntervals_monoidAlgebra : onIntervals (isOperadMap_monoidAlgebra M) = algebra M :=
  (eq_onIntervals _ (FurtherNotions.monoidAlg_comp_fst M)).symm

/-- A monoid acts on itself from the two sides in one way only. -/
theorem isSelfBimodule_iff_isBimodule : IsSelfBimodule TypeProd.proj PowerSets.map (monoidAlgebra M)
    (orderedBarProj (Set P)) (OrderedAction.proj (Set P) (Set X)) ↔ IsBimodule M P X := by
  have h (N) := congrArg (IsRegularBimodule TypeProd.proj · N) (onIntervals_monoidAlgebra M)
  exact ⟨fun ⟨_, _, _, N, hN, hr⟩ => ⟨N, (h N).mp hN, hr⟩, fun ⟨N, hN, hr⟩ => ⟨inferInstance,
    PowerSets.isOperadMap_map, isOperadMap_monoidAlgebra M, N, (h N).mpr hN, hr⟩⟩

variable (M) in
/-- **The pairs act on the subsets of a monoid** by multiplication from the two sides. -/
theorem isSelfBimodule_monoidAlgebra : IsSelfBimodule TypeProd.proj PowerSets.map (monoidAlgebra M)
    (orderedBarProj (Set (M × Mᵐᵒᵖ))) (OrderedAction.proj (Set (M × Mᵐᵒᵖ)) (Set M)) :=
  isSelfBimodule_iff_isBimodule.2 (isBimodule M)

variable (M) in
/-- **The centre of the subsets of a monoid** is the ordinary centre: the subsets `Z` with
`S * Z = Z * S` for all subsets `S`, as the functors `S ↦ S * Z`. -/
theorem isCentre_center :
    IsCentre M (M × Mᵐᵒᵖ) M ((centralNerveIso M).inv ≫ toFunctors _ _) := by
  have := isIso_lift (G := Set (M × Mᵐᵒᵖ)) (X := Set M)
  exact ⟨isSelfBimodule_monoidAlgebra M, _, isEquivalence_of_isIso
    ((centralNerveIso M).inv ≫ Subcomplex.lift _ range_toFunctors_le),
      by rw [Category.assoc, Subcomplex.lift_ι]⟩

/-- **The action matters.**  The infinity-category `A ⊗ A^op` that acts on an algebra from the two
sides also acts in other ways, as the pairs do on the subsets of `S₃` by multiplication from the
left alone. -/
theorem exists_other_action :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (U : V ⟶ PrLTensor.{0, 0})
      (A : assNerve.{1} ⟶ V) (T M M' : SSet.{0}) (p : T ⟶ NDelta.{0} 1) (r : M ⟶ T) (r' : M' ⟶ T),
      IsSelfBimodule q U A p r ∧ IsLeftTensored p r' ∧ ¬ IsSelfBimodule q U A p r' := by
  have h := isSelfBimodule_monoidAlgebra S₃
  let := MulAction.compHom S₃ (MonoidHom.fst S₃ S₃ᵐᵒᵖ)
  exact ⟨_, _, _, _, _, _, _, _, _, _, h, OrderedAction.isLeftTensored _ _,
    fun h => not_isBimodule_left (isSelfBimodule_iff_isBimodule.1 h)⟩

/-- **The algebra does not do** in place of `A ⊗ A^op`.  It is a left module over itself, but not
the bimodule, as for the subsets of `S₃`. -/
theorem exists_left_module :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (_ : IsSymmetricMonoidal q)
      (_ : IsDeltaMonoidal 1 (associativeMonoidal q))
      (U : V ⟶ PrLTensor.{0, 0}) (_ : IsOperadMap q PrLTensor.proj U)
      (A : assNerve.{1} ⟶ V) (hA : IsOperadMap (assProj ≫ nfinInv) q A)
      (N : NDelta.{1} 1 ⟶ (selfTensored (associativeMonoidal q) : SSet.{1}))
      (T M : SSet.{0}) (p : T ⟶ NDelta.{0} 1) (r : M ⟶ T),
      IsLeftModuleObject (associativeMonoidal q) (onIntervals hA).1 N ∧
        IsModuleCategory (moduleDiagram q U N) p r ∧ ¬ IsSelfBimodule q U A p r :=
  ⟨_, TypeProd.proj, inferInstance, FoundationalLemmas.MonoidAction.isDeltaMonoidal_prodTypes,
    PowerSets.map, PowerSets.isOperadMap_map, _, isOperadMap_monoidAlgebra S₃,
    FoundationalLemmas.MonoidAction.actionModule S₃ S₃, _, _, _, _,
    (congrArg Subtype.val (onIntervals_monoidAlgebra S₃)).symm ▸
      FoundationalLemmas.MonoidAction.isLeftModuleObject_actionModule S₃ S₃,
    PowerSets.isModuleCategory S₃ S₃,
    fun h => not_isBimodule_self (isSelfBimodule_iff_isBimodule.1 h)⟩

/-- **The functor to `Pr^L` matters.**  It has to be lax symmetric monoidal.  One that forgets all
algebras is not, though it may still make left-tensored infinity-categories of their bimodules. -/
theorem exists_not_isOperadMap :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (_ : IsSymmetricMonoidal q) (U : V ⟶ PrLTensor.{0, 0})
      (A : assNerve.{1} ⟶ V) (hA : IsOperadMap (assProj ≫ nfinInv) q A) (N : _)
      (T M : SSet.{0}) (p : T ⟶ NDelta.{0} 1) (r : M ⟶ T),
      IsRegularBimodule q (onIntervals hA) N ∧ IsModuleCategory (moduleDiagram q U N.1) p r ∧
        ¬ IsSelfBimodule q U A p r :=
  ⟨_, TypeProd.proj, inferInstance, PowerSets.emptyMap, _, isOperadMap_monoidAlgebra PUnit, _, _, _,
    _, _, (congrArg (IsRegularBimodule TypeProd.proj · _) (onIntervals_monoidAlgebra PUnit)).mpr
      (FoundationalLemmas.MonoidAction.isRegularBimodule_actionModule PUnit),
    PowerSets.isModuleCategory_emptyMap _ _,
    fun h => PowerSets.not_isOperadMap_emptyMap h.isOperadMap⟩

/-- **The centre is not the whole algebra**, as not all subsets of `S₃` are central. -/
theorem exists_centre_ne_algebra :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (U : V ⟶ PrLTensor.{0, 0})
      (A : assNerve.{1} ⟶ V) (T M Z : SSet.{0})
      (p : T ⟶ NDelta.{0} 1) (r : M ⟶ T) (F : Z ⟶ (ihom M).obj M),
      IsHochschildCentre.Through q U A p r F ∧
        ¬ ∃ e : Z ⟶ tensoredUnderlying p r, IsEquivalence e := by
  refine ⟨_, _, _, _, _, _, _, _, _, _, isCentre_center S₃, fun ⟨e, he⟩ => ?_⟩
  let j := OrderedAction.elementIso (Set (S₃ × S₃ᵐᵒᵖ)) (Set S₃)
  have := he.2.1
  obtain ⟨τ⟩ := FurtherNotions.CommutativePowerSets.nonempty_equiv he (isEquivalence_of_isIso j.hom)
  obtain ⟨S, hS⟩ := Finite.surjective_of_injective
    (Subtype.val_injective.comp τ.symm.injective) {Equiv.swap 0 1}
  have hS' : {Equiv.swap 0 1} ∈ Submonoid.center (Set S₃) := hS ▸ (τ.symm S).2
  have h := Submonoid.mem_center_iff.1 hS' {Equiv.swap 1 2}
  rw [Set.singleton_mul_singleton, Set.singleton_mul_singleton] at h
  exact absurd (Set.singleton_injective h) (by decide)

/-- **Linearity matters.**  The functors over the infinity-category that acts are not the centre, as
for the subsets of a point, where one of them sends all subsets to the whole. -/
theorem exists_not_linear :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (U : V ⟶ PrLTensor.{0, 0})
      (A : assNerve.{1} ⟶ V) (T M Z : SSet.{0})
      (p : T ⟶ NDelta.{0} 1) (r : M ⟶ T) (F : Z ⟶ (ihom M).obj M),
      IsHochschildCentre.Through q U A p r F ∧ ¬ IsHochschildCentre.Through q U A p r
        (fibre ((ihom M).map r) (homVertexEquiv M T r)).ι := by
  refine ⟨_, _, _, _, _, _, _, _, _, _, isCentre_center PUnit, fun h => ?_⟩
  let F := OrderedAction.actFunctor (Set (PUnit.{1} × PUnit.{1}ᵐᵒᵖ)) (Set PUnit.{1})
  let g : OrderedElements F ⥤ OrderedElements F := OrderedElements.lift F (OrderedElements.π F)
    (fun x => (x.val.1, Set.univ)) fun f => ⟨f.2.1, Set.subset_univ _⟩
  obtain ⟨-, e, -, he⟩ := h
  have hg : homVertexEquiv _ _ (nerveMap g) ∈ (fibre ((ihom _).map (OrderedAction.proj _ _))
      (homVertexEquiv _ _ (OrderedAction.proj _ _))).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 rfl
  have h₀ : homVertexEquiv _ _ (nerveMap g) ∈
    (linearEndofunctors (Set (PUnit.{1} × PUnit.{1}ᵐᵒᵖ)) (Set PUnit.{1})).obj (op ⦋0⦌) := by
    have h' := congrArg (fun φ => φ.app (op ⦋0⦌) ⟨_, hg⟩) he
    exact h' ▸ (e.app (op ⦋0⦌) ⟨_, hg⟩).2
  obtain ⟨f, hf⟩ := exists_eq_toFunctor h₀
  have h₁ := f.2.2 ∅ ∅
  rw [Set.empty_smul, Set.empty_smul] at h₁
  have h₂ := congrArg (fun φ : nerve (OrderedElements F) ⟶ nerve (OrderedElements F) =>
    (nerveEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm
      (⟨OrderedAction.level.{0} 0, (fun i => i.elim0, ∅)⟩ : OrderedElements F)))).val.2) hf
  exact Set.empty_ne_univ (h₁.symm.trans h₂.symm)

/-- The empty set is central, and it is not the unit. -/
abbrev zero : {Z : Set PUnit.{1} // Z ∈ Submonoid.center (Set PUnit.{1})} :=
  ⟨∅, Submonoid.mem_center_iff.2 fun g => by rw [Set.mul_empty, Set.empty_mul]⟩

/-- **All endofunctors are there.**  A part of the centre is not the centre, as for the subsets of a
point. -/
theorem exists_part :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (U : V ⟶ PrLTensor.{0, 0})
      (A : assNerve.{1} ⟶ V) (T M Z Z' : SSet.{0})
      (p : T ⟶ NDelta.{0} 1) (r : M ⟶ T) (F : Z ⟶ (ihom M).obj M) (e : Z' ⟶ Z),
      IsHochschildCentre.Through q U A p r F ∧ ¬ IsHochschildCentre.Through q U A p r (e ≫ F) := by
  refine ⟨_, _, _, _, _, _, _, nerve PUnit.{1}, _, _, _,
    nerveMap ((Functor.const _).obj zero), isCentre_center PUnit, fun h => ?_⟩
  obtain ⟨z, hz⟩ := h.exists_isEquivalence (isCentre_center PUnit)
  obtain ⟨τ⟩ := FurtherNotions.CommutativePowerSets.nonempty_equiv hz (isEquivalence_of_isIso (𝟙 _))
  exact Set.one_nonempty.ne_empty (congrArg Subtype.val
    (τ.symm.injective (Subsingleton.elim (τ.symm ⟨1, one_mem _⟩) (τ.symm zero))))

/-- **The functor matters**, not only its source.  For the subsets of a point, a functor that has
the identity as its only value is not the centre. -/
theorem exists_other_functor :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (U : V ⟶ PrLTensor.{0, 0})
      (A : assNerve.{1} ⟶ V) (T M Z : SSet.{0})
      (p : T ⟶ NDelta.{0} 1) (r : M ⟶ T) (F F' : Z ⟶ (ihom M).obj M),
      IsHochschildCentre.Through q U A p r F ∧ ¬ IsHochschildCentre.Through q U A p r F' := by
  let one : {Z : Set PUnit.{1} // Z ∈ Submonoid.center (Set PUnit.{1})} := ⟨1, one_mem _⟩
  refine ⟨_, _, _, _, _, _, _, _, _, _, nerveMap ((Functor.const _).obj one) ≫
    (centralNerveIso PUnit).inv ≫ toFunctors _ _, isCentre_center PUnit, fun h => ?_⟩
  obtain ⟨-, e, ⟨_, _, G, hG, -⟩, he⟩ := h
  have h₀ (v) : v = G.app (op ⦋0⦌) (e.app (op ⦋0⦌) v) :=
    congrArg (fun φ => φ.app (op ⦋0⦌) v) (Relations.eq_of_areNaturallyEquivalent hG)
  have h₁ : e.app (op ⦋0⦌) (nerveEquiv.symm one) = e.app (op ⦋0⦌) (nerveEquiv.symm zero) :=
    Subtype.ext ((congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm one)) he).trans
      (congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm zero)) he).symm)
  exact Set.one_nonempty.ne_empty (congrArg Subtype.val (nerveEquiv.symm.injective
    ((h₀ _).trans ((congrArg _ h₁).trans (h₀ _).symm))))

/-- **The centre is an infinity-category**, not only a space.  For the subsets of a point, the zero
functor has a transformation to the identity that is not invertible. -/
theorem exists_edge_not_invertible :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (U : V ⟶ PrLTensor.{0, 0})
      (A : assNerve.{1} ⟶ V) (T M Z : SSet.{0})
      (p : T ⟶ NDelta.{0} 1) (r : M ⟶ T) (F : Z ⟶ (ihom M).obj M),
      IsHochschildCentre.Through q U A p r F ∧
        ∃ e, ¬ IsInvertibleEdge (Edge.mk' (F.app (op ⦋1⦌) e)) := by
  have h : zero ≤ ⟨1, one_mem _⟩ := Set.empty_subset _
  refine ⟨_, _, _, _, _, _, _, _, _, _, isCentre_center PUnit, ComposableArrows.mk₁ (homOfLE h),
    fun h' => ?_⟩
  have := le_of_isInvertibleEdge ((centralOrderIso PUnit).symm.monotone h) ((congrArg (fun e =>
    IsInvertibleEdge (Edge.mk' ((toFunctors _ _).app _ e))) (InfinityCat.nerveMap_app_mk₁
      (centralOrderIso PUnit).symm.monotone.functor (homOfLE h))).mp h')
  exact Set.one_nonempty.ne_empty (Set.subset_empty_iff.1
    ((centralOrderIso PUnit).symm.le_iff_le.1 this))

end Subsets

/-! ### The algebra of a symmetric monoidal functor -/

section Over

open FurtherNotions.CommutativePowerSets FurtherNotions.LinearPowerSets FurtherNotions.OrderedEndofunctors

variable {L M : Type} [CommMonoid L] [CommMonoid M] (φ : L →* M)

/-- **Homomorphisms of commutative monoids are examples.**  They make the subsets of `M` an algebra
over the subsets of `L`, by the functor that sends a subset to its image. -/
theorem exists_isAlgebraOver_subsets : ∃ c H, IsClassifyingEquivalence
      (PrLTensor.algebraDiagram (base L)) (OrderedMonoidModule.proj (Set L)) c ∧
    IsAlgebraOver (base L) H (OrderedMonoidModule.proj (Set M)) (c ≫ nerveMap (imageFunctor φ)) :=
  FurtherNotions.LinearPowerSets.exists_isAlgebraOver φ

/-- They define an associative algebra over the subsets of `L`. -/
theorem exists_definesAlgebra_subsets : ∃ c A, IsClassifyingEquivalence
      (PrLTensor.algebraDiagram (base L)) (OrderedMonoidModule.proj (Set L)) c ∧
    DefinesAlgebra (base L) (OrderedMonoidModule.proj (Set M)) (c ≫ nerveMap (imageFunctor φ)) A :=
  let ⟨c, _, hc, h⟩ := exists_isAlgebraOver_subsets φ
  ⟨c, _, hc, definesAlgebra h⟩

/-- **The functor matters**, not only its target: one symmetric monoidal infinity-category is an
algebra over `B` in different ways. -/
theorem exists_isAlgebraOver_not :
    ∃ (B : (commutativeAlgebras PrLTensor.proj.{0, 0}) _⦋0⦌) (H H' : _) (C : SSet.{0})
      (qC : C ⟶ NFin.{0}) (f f' : catElements (PrLTensor.algebraDiagram B) ⟶ C),
      IsAlgebraOver B H qC f ∧ IsAlgebraOver B H' qC f' ∧ ¬ IsAlgebraOver B H qC f' := by
  let L := Multiplicative (ZMod 2)
  obtain ⟨c, H, hc, h⟩ := exists_isAlgebraOver_subsets (1 : L →* L)
  obtain ⟨c', H', hc', h'⟩ := exists_isAlgebraOver_subsets (MonoidHom.id L)
  refine ⟨_, H, H', _, _, _, _, h, h', fun h' => ?_⟩
  obtain ⟨y, -, hy⟩ := h.exists_isEquivalenceOver h'
  obtain ⟨g, hg, -, hgc⟩ := hc.2.exists_inverse (isCoCartesianFibration_catElementsProj _)
  obtain ⟨t, ht, -⟩ := exists_naturalEquiv (hg.comp hc'.2
    (OrderedElements.isCoCartesianFibration_nerveMap_π _))
  have e : g ≫ c' ≫ nerveMap (imageFunctor (MonoidHom.id L)) =
      nerveMap (imageFunctor (1 : L →* L)) ≫ y := by
    rw [eq_of_areNaturallyEquivalentOver hy, Category.assoc,
      ← reassoc_of% eq_of_areNaturallyEquivalentOver hgc]
  let x (s : Fin 1 → Set L) : (nerve (OrderedElements (OrderedMonoidModule.monoidFunctor (Set L))))
    _⦋0⦌ := nerveEquiv.symm ⟨FinPtd.of 1, s⟩
  have hx (l : L) : x (fun i => MonoidHom.id L '' t (FinPtd.of 1) (fun _ => {l}) i) =
      y.app _ (x fun _ => {1}) :=
    ((ComposableArrows.ext₀ rfl).trans (congrArg ((nerveMap (imageFunctor (MonoidHom.id L))).app _)
      (ht (FinPtd.of 1) fun _ => {l})).symm).trans ((congrArg (fun ψ => ψ.app (op ⦋0⦌)
        (x fun _ => {l})) e).trans (congrArg (y.app _) (ComposableArrows.ext₀ (congrArg
          (OrderedElements.mk (FinPtd.of 1)) (funext fun _ => Set.image_singleton)))))
  obtain ⟨l, hl⟩ := exists_ne (1 : L)
  have h₁ := OrderedElements.val_injective (OrderedMonoidModule.monoidFunctor (Set L))
    (b := FinPtd.of 1) (nerveEquiv.symm.injective ((hx l).trans (hx 1).symm))
  exact hl (Set.singleton_injective (congrFun ((t (FinPtd.of 1)).injective (funext fun i =>
    (Set.image_id _).symm.trans ((congrFun h₁ i).trans (Set.image_id _)))) 0))

variable (M) in
/-- The symmetric monoidal infinity-category of the subsets is not that of the point. -/
theorem not_isClassifyingEquivalence_point [Nontrivial M] (c) : ¬ IsClassifyingEquivalence
    (PrLTensor.algebraDiagram (base PUnit.{1})) (OrderedMonoidModule.proj (Set M)) c := fun h => by
  let G : NFin.{1} ⊗ Δ[1] ⟶ nerve TypeProd := fst _ _ ≫ nerveMap (TypeProd.commMonoidFunctor PUnit)
  have hG : PrLTensor.algebraDiagram (base PUnit.{1}) =
      PrLTensor.diagram (nerveMap (TypeProd.commMonoidFunctor PUnit) ≫ PowerSets.map) :=
    congrArg PrLTensor.diagram (algebraSection_algebraOfOperadMap (isOperadMap_base PUnit))
  have h' : SSet.uliftFunctor.{1, 0}.map (fst NFin.{0} Δ[1]) ≫
      PrLTensor.algebraDiagram (base PUnit.{1}) = diagram G := congrArg (_ ≫ ·) hG
  obtain ⟨-, b, hb⟩ := exists_isEquivalence_sets
    (h' ▸ isAssociatedMap_id_of_isClassifyingEquivalence h)
  obtain ⟨-, b', hb'⟩ := exists_isEquivalence_sets
    (isAssociatedMap_imageFunctor (1 : PUnit.{1} →* M))
  obtain ⟨e⟩ := nonempty_equiv hb hb'
  rw [sets_eq 1 (algebra_fst M (1 : PUnit.{1} →* M))] at e
  obtain ⟨h₁, h₂⟩ := subsingleton_sets (G := G) rfl fun e => (congrArg
    (fun φ : NFin.{1} ⟶ nerve TypeProd => IsCoCartesianEdge TypeProd.proj (φ.app _ e))
    (ι₀_nerveHomotopy (homTrans (1 : PUnit.{1} →* M)))).mp (isCoCartesianEdge_homTrans_one M e)
  exact (isEmpty_equiv h₁ h₂).false e

/-- Among these infinity-categories not everything has the subsets of a point: there are more
presentable infinity-categories, and more that are linear over a base, than one. -/
theorem ne_of_isLinearPresentable {V : SSet.{1}} {q : V ⟶ NFin.{1}} {U : V ⟶ PrLTensor.{0, 0}}
    (h : IsLinearPresentable q U) : U ≠ q ≫ algebraSection _ (base PUnit.{1}) := by
  intro e
  have hs {W : SSet.{1}} {p : W ⟶ NFin.{1}} (H : (commutativeAlgebras p) _⦋0⦌) :
      algebraSection p H ≫ p = 𝟙 _ := (isOperadMap_algebraSection p H).1
  obtain h | ⟨B, h⟩ := h <;> cases h
  · obtain ⟨c, -, hc, -⟩ := exists_isAlgebraOver_subsets (MonoidHom.id (Multiplicative (ZMod 2)))
    have e' := congrArg (algebraSection PrLTensor.proj (base (Multiplicative (ZMod 2))) ≫ ·) e
    simp only [Category.comp_id, ← Category.assoc, hs, Category.id_comp] at e'
    have e' : PrLTensor.algebraDiagram (base (Multiplicative (ZMod 2))) =
        PrLTensor.algebraDiagram (base PUnit.{1}) := congrArg PrLTensor.diagram e'
    revert c
    rw [e']
    exact not_isClassifyingEquivalence_point _
  · have e' := congrArg (regularAlgebra PrLTensor.proj B ≫ ·) e
    simp only [← Category.assoc, regularAlgebra_comp_proj, Category.id_comp] at e'
    obtain rfl : B = base PUnit.{1} := Subtype.ext ((homVertexEquiv _ _).symm.injective e')
    obtain ⟨_, H, -, hH⟩ := exists_isAlgebraOver_subsets (1 : PUnit.{1} →* Multiplicative (ZMod 2))
    have h := exists_isClassifyingEquivalence hH
    rw [e, ← Category.assoc, hs, Category.id_comp] at h
    exact not_isClassifyingEquivalence_point _ _ h.choose_spec

/-- A point is not among these infinity-categories, whatever its functor to `Pr^L`. -/
theorem not_isLinearPresentable : ¬ IsLinearPresentable (𝟙 NFin.{1})
    (algebraSection PrLTensor.proj.{0, 0} (base PUnit.{1})) :=
  fun h => ne_of_isLinearPresentable h (Category.id_comp _).symm

/-- **The infinity-category in which the algebra lives matters.**  Read through the subsets of a
point, the algebra in a point has linear endofunctors, but no centre. -/
theorem exists_through_not :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (U : V ⟶ PrLTensor.{0, 0})
      (A : assNerve.{1} ⟶ V) (T M Z : SSet.{0})
      (p : T ⟶ NDelta.{0} 1) (r : M ⟶ T) (F : Z ⟶ (ihom M).obj M),
      IsHochschildCentre.Through q U A p r F ∧ ¬ IsHochschildCentre q U A p r F := by
  obtain ⟨H, -⟩ := exists_algebraSection_eq (q := 𝟙 NFin.{1}) (O := 𝟙 _)
    ⟨Category.id_comp _, fun _ => id⟩
  obtain ⟨T, M, Z, p, r, F, h⟩ := exists_isHochschildCentre
    (isOperadMap_algebraSection PrLTensor.proj.{0, 0} (base PUnit.{1}))
    (isOperadMap_underlyingAssociative H)
  exact ⟨_, _, _, _, T, M, Z, p, r, F, h, fun h => not_isLinearPresentable h.isLinearPresentable⟩

/-- **Not every functor exhibits a centre**: the identity lies in the centre, so none out of the
empty infinity-category does. -/
theorem exists_isLinearPresentable_not :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (U : V ⟶ PrLTensor.{0, 0})
      (A : assNerve.{1} ⟶ V) (T M Z : SSet.{0})
      (p : T ⟶ NDelta.{0} 1) (r : M ⟶ T) (F : Z ⟶ (ihom M).obj M),
      IsLinearPresentable q U ∧ ¬ IsHochschildCentre q U A p r F :=
  ⟨_, PrLTensor.proj, 𝟙 _, underlyingAssociative _ (base PUnit.{1}), _, _,
    (⊥ : (Δ[0] : SSet.{0}).Subcomplex), 𝟙 _, 𝟙 _, Subcomplex.isInitialBot.to _, .inl rfl,
    fun h => (exists_identity h).choose.2.elim⟩

/-- **The algebra is the target of the functor**, not its source. -/
theorem exists_isAlgebraOver_not_source :
    ∃ (B : (commutativeAlgebras PrLTensor.proj.{0, 0}) _⦋0⦌) (H : _) (C : SSet.{0})
      (qC : C ⟶ NFin.{0}) (f : catElements (PrLTensor.algebraDiagram B) ⟶ C),
      IsAlgebraOver B H qC f ∧ ∀ c, ¬ IsClassifyingEquivalence (PrLTensor.algebraDiagram B) qC c :=
  let ⟨_, _, _, h⟩ := exists_isAlgebraOver_subsets (1 : PUnit.{1} →* Multiplicative (ZMod 2))
  ⟨_, _, _, _, _, h, not_isClassifyingEquivalence_point _⟩

/-- A commutative monoid is the associative algebra of a commutative algebra among the sets. -/
theorem definesAlgebra_through_commMonoid :
    DefinesAlgebra.Through TypeProd.proj (fun _ => True) (monoidAlgebra M) := by
  obtain ⟨H, hH⟩ := (exists_forgetMap_comp_iff M).2 mul_comm
  have : InnerFibration TypeProd.proj := innerFibration_nerveMap _
  exact ⟨H, trivial, hH ▸ CatTransfer.areNaturallyEquivalentOver_rfl _⟩

/-- **No commutative algebra defines the permutations of three points**, as these do not commute. -/
theorem not_definesAlgebra_through_perm (P) :
    ¬ DefinesAlgebra.Through TypeProd.proj P (monoidAlgebra S₃) := fun ⟨H, _, h⟩ => by
  have h' := h.areNaturallyEquivalent.comp_left (AssociativeCut.simplexMap ≫ cutNerve)
  rw [Category.assoc, Category.assoc, cutNerve_comp_underlyingAssociative,
    ← FurtherNotions.monoidAlg_comp_fst] at h'
  exact absurd (mul_comm_of_areNaturallyEquivalent_cut h' (Equiv.swap 0 1) (Equiv.swap 1 2))
    (by decide)

/-- A commutative product on the permutations of three points. -/
abbrev otherProduct : CommMonoid S₃ :=
  (Fintype.equivOfCardEq (by decide) : S₃ ≃ Multiplicative (ZMod 6)).commMonoid

/-- **The products matter**, not only the objects. -/
theorem exists_definesAlgebra_through_not :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (P : (commutativeAlgebras q) _⦋0⦌ → Prop)
      (A A' : assNerve.{1} ⟶ V), DefinesAlgebra.Through q P A ∧
        (∀ v, A.app (op ⦋0⦌) v = A'.app (op ⦋0⦌) v) ∧ ¬ DefinesAlgebra.Through q P A' :=
  ⟨_, TypeProd.proj, _, @monoidAlgebra S₃ otherProduct.toMonoid, monoidAlgebra S₃,
    @definesAlgebra_through_commMonoid S₃ otherProduct, fun _ => ComposableArrows.ext₀ rfl,
    not_definesAlgebra_through_perm _⟩

end Over

end

end FurtherTheory.CommEnvelopingAlgebraSanity

namespace Supplements.AlgebraOver

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open InfinityCat FurtherTheory FurtherTheory.CommEnvelopingAlgebraSanity
open FurtherNotions.CommutativePowerSets FurtherNotions.LinearPowerSets
open scoped Pointwise

noncomputable section

/-- An object of a symmetric monoidal infinity-category is *invertible* if its tensor product with
some object is a unit object. -/
def IsInvertible (C : SymmetricMonoidalInfinityCategory.{u})
    (x : (underlying C.proj : SSet.{u}) _⦋0⦌) : Prop :=
  ∃ T y, C.IsTensorProduct T ∧ C.IsUnitObject (T.app _ (x, y))

/-! ### Algebras over a base are symmetric monoidal functors out of it -/

section Functors

variable {B : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌}
  {H : (commutativeAlgebras (commutativeModulesOver.proj PrLTensor.proj B)) _⦋0⦌}
  {D : SymmetricMonoidalInfinityCategory.{u}}
  {c : catElements (PrLTensor.algebraDiagram B) ⟶ D.total}

/-- **The source's notion.**  Let the base be a symmetric monoidal infinity-category `D`, such as
the modules over a ring.  An algebra over it is a presentably symmetric monoidal infinity-category
with a symmetric monoidal functor from `D` that preserves small colimits. -/
theorem isSymmetricMonoidalFunctor {C : SymmetricMonoidalInfinityCategory.{u}}
    {f : D.total ⟶ C.total} (hD : IsClassifyingEquivalence (PrLTensor.algebraDiagram B) D.proj c)
    (hf : f ≫ C.proj = D.proj) (h : IsAlgebraOver B H C.proj (c ≫ f)) :
    SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{w} C ∧
      D.IsSymmetricMonoidalFunctor C f ∧
        SSet.PreservesSmallColimits.{w} (underlyingMap f hf) := by
  obtain ⟨_, _, -, hC, hs, hp⟩ :=
    InvertibleObjects.isPresentablySymmetricMonoidal_of_isAlgebraOver (hf.symm ▸ hD.2) h
  have key {q : D.total ⟶ NFin.{u}} (hq : f ≫ C.proj = q) :
      SSet.PreservesSmallColimits.{w} (underlyingMap f hq) := by
    subst hq
    exact hp
  exact ⟨hC, ⟨hf, fun e he => hs.2 e (hf.symm ▸ he)⟩, key hf⟩

variable (H) in
/-- **Every algebra over `D`** is such a functor. -/
theorem exists_symmetricMonoidalFunctor
    (hD : IsClassifyingEquivalence (PrLTensor.algebraDiagram B) D.proj c) :
    ∃ (C : SymmetricMonoidalInfinityCategory.{u}) (f : D.total ⟶ C.total), f ≫ C.proj = D.proj ∧
      IsAlgebraOver B H C.proj (c ≫ f) := by
  obtain ⟨C, qC, f, h⟩ := exists_functor H
  obtain ⟨hf, hq, -⟩ := isCoCartesianEdge_of_isAlgebraOver h
  obtain ⟨x, hx, hc, -⟩ := hD.2.exists_inverse (isCoCartesianFibration_catElementsProj _)
  have := hq.1
  have hg : (x ≫ f) ≫ qC = D.proj := by rw [Category.assoc, hf, hx.1]
  have h' : IsAlgebraOver B H qC (c ≫ x ≫ f) := by
    refine (isAlgebraOver_iff h).2 ⟨𝟙 C, CatTransfer.isEquivalenceOver_refl qC, ?_⟩
    have e := CatTransfer.areNaturallyEquivalentOver_comp_right f hf hc
    rw [Category.id_comp, Category.assoc] at e
    rw [Category.comp_id]
    exact CatTransfer.areNaturallyEquivalentOver_symm hq e
  obtain ⟨-, hC, -⟩ :=
    InvertibleObjects.isPresentablySymmetricMonoidal_of_isAlgebraOver (hg.symm ▸ hD.2) h'
  exact ⟨⟨C, qC, hC⟩, x ≫ f, hg, h'⟩

/-- **Algebras over `B` are algebras among presentable infinity-categories with a map from `B`.**
Here the functor `f` starts at an infinity-category that is equivalent to `B`. -/
theorem exists_isAlgebraOver_iff [IsSymmetricMonoidal PrLTensor.proj.{w, u}] {C D : SSet.{u}}
    {qC : C ⟶ NFin.{u}} {f : D ⟶ C} :
    (∃ H, AdditionalLemmas.IsAlgebraFrom B H qC f) ↔ ∃ A, AdditionalLemmas.IsFunctorOf PrLTensor.proj (𝟙 _)
      (algebraSection PrLTensor.proj B) (algebraSection PrLTensor.proj A) qC f :=
  AlgebrasUnder.exists_isAlgebraOver_iff

/-- The functor sends invertible objects to invertible objects. -/
theorem isInvertible_app {C : SymmetricMonoidalInfinityCategory.{u}} {f : D.total ⟶ C.total}
    (hD : IsClassifyingEquivalence (PrLTensor.algebraDiagram B) D.proj c)
    (hf : f ≫ C.proj = D.proj) (h : IsAlgebraOver B H C.proj (c ≫ f))
    {x : (underlying D.proj : SSet.{u}) _⦋0⦌} (hx : IsInvertible D x) :
    IsInvertible C ((underlyingMap f hf).app _ x) :=
  AlgebrasUnder.exists_isUnitObject_tensor (isSymmetricMonoidalFunctor hD hf h).2.1 hx

end Functors

/-! ### Invertible objects -/

section Invertible

variable {B : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌}
  {H : (commutativeAlgebras (commutativeModulesOver.proj PrLTensor.proj B)) _⦋0⦌}
  {C D : SymmetricMonoidalInfinityCategory.{u}} {f : D.total ⟶ C.total} (hf : f ≫ C.proj = D.proj)

/-- The linear functor `F` from `D` to `C`, which preserves small colimits, is `φ` on objects. -/
def IsOnObjects (F : (cocontinuousLinearFunctors.{w} (associativeMonoidal D.proj)
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal D.proj) (𝟙 _))
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) (associativeFunctor f hf)) :
        SSet.{u}) _⦋0⦌)
    (φ : (underlying D.proj : SSet.{u}) ⟶ underlying C.proj) : Prop :=
  ∃ hF : IsLinearFunctor _ _ _ ((homVertexEquiv _ _).symm F.1), AreNaturallyEquivalent
    (hF.underlying ≫ ModuleAlong.fibreSource (pullback.lift_snd _ _ _) 0 ≫
      associativeUnderlying C.proj) (UnitValue.source₀ _ ≫ associativeUnderlying D.proj ≫ φ)

/-- The linear functor `F` from `D` to `C` sends `a` to `f a ⊗ x`. -/
def IsTensorWith (F : (InvertibleObjects.linearFunctorsFrom.{w} hf) _⦋0⦌)
    (x : (underlying C.proj : SSet.{u}) _⦋0⦌) : Prop :=
  ∃ φ μ, IsOnObjects hf F φ ∧ C.IsTensorProduct μ ∧
    AreNaturallyEquivalent φ (lift (fibreMap f hf (NFin.pt 1)) (SSet.const x) ≫ μ)

/-- The linear functor `F` from `D` to `C` is invertible: there is a linear functor `G` for which
`F a ⊗ G b` is `f (a ⊗ b)`. -/
def IsInvertibleFunctor (F : (InvertibleObjects.linearFunctorsFrom.{w} hf) _⦋0⦌) : Prop :=
  ∃ (G : (InvertibleObjects.linearFunctorsFrom.{w} hf) _⦋0⦌) (φ ψ : _) (μ₀ μ : _),
    IsOnObjects hf F φ ∧ IsOnObjects hf G ψ ∧ D.IsTensorProduct μ₀ ∧ C.IsTensorProduct μ ∧
      AreNaturallyEquivalent ((φ ⊗ₘ ψ) ≫ μ) (μ₀ ≫ fibreMap f hf (NFin.pt 1))

/-- **Invertible functors are invertible objects.**  The linear functors from the base to an algebra
`C` over it that preserve small colimits are the objects `x` of `C`, which send `a` to `f a ⊗ x`,
and the invertible ones are the invertible objects. -/
theorem exists_isEquivalence_linearFunctorsFrom
    {c : catElements (PrLTensor.algebraDiagram B) ⟶ D.total}
    (hD : IsClassifyingEquivalence (PrLTensor.algebraDiagram B) D.proj c)
    (h : IsAlgebraOver B H C.proj (c ≫ f)) :
    ∃ v : InvertibleObjects.linearFunctorsFrom.{w} hf ⟶ underlying C.proj,
      InfinityCat.IsEquivalence v ∧ ∀ F, IsTensorWith hf F (v.app _ F) ∧
        (IsInvertibleFunctor hf F ↔ IsInvertible C (v.app _ F)) := by
  obtain ⟨μ₀, hμ₀⟩ := FoundationalLemmas.exists_isTensorProduct D
  obtain ⟨μ, hμ⟩ := FoundationalLemmas.exists_isTensorProduct C
  obtain ⟨v, φ, hv, h₁, h₂, h₃⟩ :=
    InvertibleObjects.exists_isEquivalence_of_isAlgebraOver hD h hf hμ₀ hμ
  have key (F) : IsOnObjects hf F (φ F) := by
    obtain ⟨hF, -⟩ := (vertex_mem_fullSubcomplex_iff _).1 F.2.2
    exact ⟨hF, h₁ F hF⟩
  have := FoundationalLemmas.quasicategory_underlying C
  have := D.isSymmetricMonoidal
  have hD := (UnitValue.isEquivalence_source₀ (isDeltaMonoidal_associativeMonoidal D.proj)).comp
    (ExteriorProduct.isEquivalence_associativeUnderlying D.proj)
  have key' {F ψ} : IsOnObjects hf F ψ → AreNaturallyEquivalent (φ F) ψ := fun ⟨hF, e⟩ =>
    hD.cancel_left ((h₁ F hF).symm.trans e)
  refine ⟨v, hv, fun F => ⟨⟨φ F, μ, key F, hμ, h₂ F⟩, ?_, ?_⟩⟩
  · rintro ⟨G, ψ, χ, ν₀, ν, hψ, hχ, hν₀, hν, e⟩
    have e₀ := FoundationalLemmas.areNaturallyEquivalent_of_isTensorProduct hμ₀ hν₀
    have e₁ := FoundationalLemmas.areNaturallyEquivalent_of_isTensorProduct hμ hν
    obtain ⟨y, hy⟩ := (h₃ F).1 ⟨G, ((e₁.comp_left _).trans
      (((key' hψ).tensorHom (key' hχ)).comp_right ν)).trans (e.trans (e₀.symm.comp_right _))⟩
    exact ⟨μ, y, hμ, hy⟩
  · rintro ⟨ν, y, hν, hy⟩
    have e := FoundationalLemmas.areNaturallyEquivalent_of_isTensorProduct hμ hν
    obtain ⟨a, ha⟩ := e.exists_edge (v.app _ F, y)
    obtain ⟨G, hG⟩ := (h₃ F).2 ⟨y, FoundationalLemmas.isUnitObject_of_isInvertibleEdge hy ha⟩
    exact ⟨G, φ F, φ G, μ₀, μ, key F, key G, hμ₀, hμ, hG⟩

end Invertible

/-! ### The subsets of commutative monoids -/

section Subsets

variable {P M : Type} [CommMonoid P] [CommMonoid M]

/-- The objects of the algebra that a homomorphism `φ : P → M` gives are the subsets of `M`, its
tensor product is the product of subsets and its invertible objects are the units of `M`. -/
theorem exists_isAlgebraOver_isInvertible_iff (φ : P →* M) :
    ∃ (C : SymmetricMonoidalInfinityCategory.{0}) (f : _ ⟶ C.total) (H : _)
      (x : Set M ≃ (underlying C.proj : SSet.{0}) _⦋0⦌),
        IsAlgebraOver (base P) H C.proj f ∧
          (∀ T, C.IsTensorProduct T → ∀ S S', T.app _ (x S, x S') = x (S * S')) ∧
            ∀ S, IsInvertible C (x S) ↔ ∃ m : Mˣ, S = {(m : M)} := by
  obtain ⟨c, H, -, hH⟩ := exists_isAlgebraOver_subsets φ
  refine ⟨AlgebrasUnder.ordered (Set M), _, H, Equiv.ofBijective AlgebrasUnder.element
    ⟨AlgebrasUnder.element_injective, AlgebrasUnder.exists_element⟩, hH,
      fun _ => AlgebrasUnder.app_element, fun S => ?_⟩
  refine AlgebrasUnder.exists_isUnitObject_element_iff.trans (isUnit_iff_exists_inv.trans ⟨?_, ?_⟩)
  · rintro ⟨S', h⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.1 (h.symm ▸ Set.one_mem_one)
    refine ⟨⟨a, b, hab, (mul_comm b a).trans hab⟩, Set.eq_singleton_iff_unique_mem.2
      ⟨ha, fun a' ha' => ?_⟩⟩
    have h' : a' * b = 1 := Set.mem_one.1 (h ▸ Set.mul_mem_mul ha' hb)
    exact left_inv_eq_right_inv h' ((mul_comm b a).trans hab)
  · rintro ⟨m, rfl⟩
    exact ⟨{(m⁻¹.1 : M)}, by rw [Set.singleton_mul_singleton, Units.mul_inv, Set.singleton_one]⟩

/-- **The algebra matters**: a functor to one algebra does not belong to all of them. -/
theorem exists_isAlgebraOver_not_algebra :
    ∃ (B : (commutativeAlgebras PrLTensor.proj.{0, 0}) _⦋0⦌) (H H' : _) (C : SSet.{0})
      (qC : C ⟶ NFin.{0}) (f : catElements (PrLTensor.algebraDiagram B) ⟶ C),
      IsAlgebraOver B H qC f ∧ ¬ IsAlgebraOver B H' qC f :=
  let ⟨B, H, H', C, qC, _, f, _, h, h'⟩ := exists_isAlgebraOver_not
  ⟨B, H', H, C, qC, f, h, h'⟩

end Subsets

/-! ### A symmetric monoidal functor that is no algebra -/

section One

variable (M : Type) [CommMonoid M]

/-- The product of a family of units. -/
theorem map_one {a b : FinPtd.{0}} (g : a ⟶ b) :
    (OrderedMonoidModule.monoidFunctor (Set M)).map g (fun _ => 1) = fun _ => 1 :=
  funext fun (j : Fin b.card) =>
    let g' : Fin a.card → Option (Fin b.card) := g
    Finset.prod_eq_one (s := {i | g' i = some j}) (f := fun _ => (1 : Set M)) fun _ _ => rfl

/-- The functor that sends every subset to the unit, which is symmetric monoidal. -/
def oneFunctor : OrderedElements (OrderedMonoidModule.monoidFunctor (Set M)) ⥤
    OrderedElements (OrderedMonoidModule.monoidFunctor (Set M)) :=
  OrderedElements.lift _ (OrderedElements.π _) (fun x => (fun _ => 1 : Fin x.base.card → Set M))
    fun _ => (map_one M _).le

/-- It is symmetric monoidal. -/
theorem isCoCartesianEdge_oneFunctor (e) :
    IsCoCartesianEdge (OrderedMonoidModule.proj (Set M)) ((nerveMap (oneFunctor M)).app _ e) := by
  obtain ⟨x, y, g, rfl⟩ := ComposableArrows.mk₁_surjective e
  rw [InfinityCat.nerveMap_app_mk₁]
  exact (OrderedElements.isCoCartesianEdge_iff _ _).2 (map_one M _)

/-- It does not preserve the empty colimit. -/
theorem not_preservesSmallColimits_oneFunctor : ¬ SSet.PreservesSmallColimits.{0}
    (fibreMap (p := nerveMap (oneFunctor M) ≫ OrderedMonoidModule.proj (Set M))
      (q := OrderedMonoidModule.proj (Set M)) (nerveMap (oneFunctor M)) rfl (NFin.pt.{0} 1)) := by
  intro h
  let E := OrderedMonoidModule.monoidFunctor (Set M)
  let o : Set M ≃o E.obj (FinPtd.of 1) :=
    { toFun := fun s _ => s
      invFun := fun v => v (0 : Fin 1)
      left_inv := fun _ => rfl
      right_inv := fun v => funext fun (i : Fin 1) => congrArg v (Subsingleton.elim (0 : Fin 1) i)
      map_rel_iff' := ⟨fun h => h (0 : Fin 1), fun h _ => h⟩ }
  let e := OrderedMonoidModule.pointIso (Set M) E (FinPtd.of 1) o
  let F : (fibre (OrderedMonoidModule.proj (Set M)) (NFin.pt.{0} 1) : SSet.{0}) ⟶
      fibre (OrderedMonoidModule.proj (Set M)) (NFin.pt.{0} 1) :=
    fibreMap (p := nerveMap (oneFunctor M) ≫ OrderedMonoidModule.proj (Set M))
      (q := OrderedMonoidModule.proj (Set M)) (nerveMap (oneFunctor M)) rfl (NFin.pt.{0} 1)
  have hF (x : Set M) : F.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) (nerveEquiv.symm x)) =
      e.hom.app (op ⦋0⦌) (nerveEquiv.symm 1) := by
    refine (congrArg (F.app (op ⦋0⦌)) (OrderedMonoidModule.pointIso_app _ E _ o x)).trans
      (Eq.trans ?_ (OrderedMonoidModule.pointIso_app _ E _ o 1).symm)
    exact Subtype.ext (ComposableArrows.ext₀ rfl)
  have : InnerFibration (OrderedMonoidModule.proj (Set M)) :=
    (OrderedElements.isCoCartesianFibration_nerveMap_π E).1
  have : (fibre (nerveMap (OrderedElements.π E)) (nerveEquiv.symm (FinPtd.of 1)) :
      SSet.{0}).Quasicategory := quasicategory_fibre (OrderedMonoidModule.proj (Set M)) _
  have h' : SSet.PreservesSmallColimits.{0} (e.hom ≫ F ≫ e.inv) :=
    PresentableObj.preservesSmallColimits_comp (isEquivalence_of_isIso e.hom).preservesSmallColimits
      (PresentableObj.preservesSmallColimits_comp h
        (isEquivalence_of_isIso e.inv).preservesSmallColimits)
  let d := DiscreteDiagram.hom (S := PEmpty.{1}) (C := nerve (Set M)) fun e => e.elim
  have hd (n) : Small.{0} ((DiscreteDiagram.sset PEmpty.{1}).obj n) := inferInstance
  obtain ⟨c, hc⟩ := (PowerSets.isPresentable_nerve_set M).1 _ hd d
  have hl := (mapsToColimit_nerve_iff_isLUB _ _ c).1 (h' _ hd d c hc)
  have h₁ : (e.hom ≫ F ≫ e.inv).app (op ⦋0⦌) (coconeApex c) = nerveEquiv.symm (1 : Set M) := by
    obtain ⟨x, hx⟩ := nerveEquiv.symm.surjective (coconeApex c)
    exact hx ▸ (congrArg (e.inv.app (op ⦋0⦌)) (hF x)).trans (congrArg
      (fun φ : nerve (Set M) ⟶ nerve (Set M) => φ.app (op ⦋0⦌) (nerveEquiv.symm 1)) e.hom_inv_id)
  exact Set.one_nonempty.ne_empty
    (Set.subset_empty_iff.1 (h₁ ▸ hl.2 fun _ ⟨k, _⟩ => (k : PEmpty).elim))

/-- **The functor has to preserve colimits**: over the subsets of `M` this functor is no algebra. -/
theorem not_isAlgebraOver_oneFunctor :
    ∃ c, IsClassifyingEquivalence (PrLTensor.algebraDiagram (base M))
      (OrderedMonoidModule.proj (Set M)) c ∧
        ∀ H, ¬ IsAlgebraOver (base M) H (OrderedMonoidModule.proj (Set M))
          (c ≫ nerveMap (oneFunctor M)) :=
  let ⟨c, _, hc, _⟩ := exists_isAlgebraOver_subsets (MonoidHom.id M)
  ⟨c, hc, fun _ h =>
    let ⟨_, _, _, _, _, hp⟩ := InvertibleObjects.isPresentablySymmetricMonoidal_of_isAlgebraOver
      (qC := OrderedMonoidModule.proj (Set M)) (f := nerveMap (oneFunctor M)) (c := c) hc.2 h
    not_preservesSmallColimits_oneFunctor M hp⟩

end One

end

end Supplements.AlgebraOver
