import Canon.AlgebraicGeometry.Group.Action.Category.DeEquivariantization
import Canon.InfinityCat.ModuleTensorProduct.Sanity
import Canon.Lemmas.DerivedGeometry.ZeroSheafPoint
import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.BilinearDomain.Ends
import Canon.Lemmas.InfinityCat.EquivalencePullback
import Canon.Lemmas.InfinityCat.KernelTheoryOfFunctors
import Canon.Lemmas.InfinityCat.LinearFunctorSpace
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.TransportTensor
import Canon.Lemmas.InfinityCat.UnitVertexExists
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Lemmas.InfinityCat.UnitVertexUnique
import Canon.Lemmas.FurtherNotions.ModuleUnit.ExteriorProduct
import Canon.Lemmas.FurtherNotions.ModuleUnit.Unique
import Canon.Lemmas.FurtherNotions.ModuleUnit.ZeroModule
import Canon.Lemmas.SatakeTheory.Tori.Fibres.EquivalenceCancel

/-!
# Tests of de-equivariantization

The representations of `G` de-equivariantize to the complexes, and to nothing else up to
equivalence: not to zero, in particular.  Every de-equivariantization has an induced functor to it,
and only one up to natural equivalence.  Base changes are unique up to an equivalence of modules, so
the terms of a DG category acted on by `G` are the base changes of the first.
-/

namespace SSet.MonoidalDGCatCont.DeEquivariantizationSanity

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry DerivedGeometry.Prestack Opposite

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj} {π : point k ⟶ Z}
  {hη : IsClassifyingStack k H η} {hπ : IsTrivialTorsorPoint k H η π}

attribute [local instance] quasicategory_dgAlgebra

variable (hη hπ) in
/-- **The representations of `G` de-equivariantize to the complexes.** -/
theorem exists_representations [Quasicategory (QCoh Z : SSet.{u + 1})]
    (hZ : InfinityCat.IsPresentable.{u} (QCoh Z : SSet.{u + 1})) :
    ∃ P, ∃ h : IsModuleTensorProduct.{u} (qcohProj Z) (functorModule.toBase (qcohProj Z) (𝟙 _))
        (functorModule.toAlgebra (qcohProj Z) (𝟙 _)) (forgetfulBase π) (forgetfulScalars π)
        (forgetfulBase π) (forgetfulScalars π) P,
      ∃ D : DeEquivariantization hη hπ _ _, D = ⟨_, _, _, P, h⟩ := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := FurtherNotions.quasicategory_qcoh (point k)
  have hk := FurtherNotions.isPresentablySymmetricMonoidal_sheaves
    (FurtherNotions.isPerfectStack_point k).2.1.isPresentable
  have hZ' := FurtherNotions.isPresentablySymmetricMonoidal_sheaves hZ
  have hs := (FurtherNotions.isPresentableCommutativeModule_selfModule_iff _).2 hZ'
  have hp := isSymMonFunctor_pullback hq π
  have hi : IsSymMonFunctor (qcohProj Z) (qcohProj Z) (𝟙 _) := ⟨Category.id_comp _, fun _ h => h⟩
  have hk' : IsSymMonFunctor (qcohProj (point k)) (qcohProj (point k)) (𝟙 _) :=
    ⟨Category.id_comp _, fun _ h => h⟩
  have hi₁ : fibreMap (𝟙 _) hi.1 (NFin.pt 1) = 𝟙 _ := by
    rw [← cancel_mono (fibre _ _).ι]
    exact (Subcomplex.lift_ι _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  obtain ⟨P, hP⟩ := exists_isExternalTensorProduct (isSymmetricMonoidal_qcohProj hq Z)
    (isSymmetricMonoidal_qcohProj hq Z) (isSymmetricMonoidal_qcohProj hq (point k))
    (isSymmetricMonoidal_qcohProj hq (point k)) hi hp hp hk' (Category.id_comp _)
    (Category.comp_id _)
  exact ⟨P, (FurtherNotions.isModuleTensorProduct_of_isExternalTensorProduct rfl rfl
    (FurtherNotions.isPresentableCommutativeModule_functorModule (C := FurtherNotions.sheafTensor Z) hZ'
      (isSymmetricMonoidal_qcohProj hq Z) hi
      (hi₁ ▸ PresentableObj.preservesSmallColimits_id _)) hs
    (isSymmetricMonoidal_qcohProj hq (point k)) hp
    (FurtherNotions.isPresentableCommutativeModule_functorModule (C := FurtherNotions.sheafTensor (point k))
      hk (isSymmetricMonoidal_qcohProj hq Z) hp
      (FurtherTheory.SheafColimits.preservesSmallColimits_underlyingPullback π)) hP).1, _, rfl⟩

/-- **De-equivariantizations are unique** up to equivalence. -/
theorem exists_equivalence {C : SSet.{u + 1}} {s : C ⟶ NMarked.{u + 1} Unit}
    {r : C ⟶ (QCohTensor Z : SSet.{u + 1})} (D D' : DeEquivariantization hη hπ s r) :
    ∃ φ : (fibre D.toMarked (NMarked.pt 0) : SSet.{u + 1}) ⟶ fibre D'.toMarked (NMarked.pt 0),
      InfinityCat.IsEquivalence φ := by
  obtain ⟨-, _, _, -, -, Q, hQ, -⟩ := id D.isModuleTensorProduct
  obtain ⟨-, _, _, -, -, Q', hQ', -⟩ := id D'.isModuleTensorProduct
  obtain ⟨φ, hφ, -⟩ := ModuleTensorProductSanity.exists_equivalence_of_tensors
    D.isModuleTensorProduct hQ D'.isModuleTensorProduct hQ'
  exact ⟨φ, hφ⟩

/-- The de-equivariantization of the representations is not zero. -/
theorem not_isEquivalence_toPoint [Quasicategory (QCoh Z : SSet.{u + 1})]
    (hZ : InfinityCat.IsPresentable.{u} (QCoh Z : SSet.{u + 1}))
    (D : DeEquivariantization hη hπ (functorModule.toBase (qcohProj Z) (𝟙 _))
      (functorModule.toAlgebra (qcohProj Z) (𝟙 _))) :
    ¬ InfinityCat.IsEquivalence
      (ZeroCategory.isTerminalPoint.from (fibre D.toMarked (NMarked.pt 0) : SSet.{u + 1})) := by
  intro h₀
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨P, hP, D', rfl⟩ := exists_representations hη hπ hZ
  obtain ⟨φ, hφ⟩ := exists_equivalence ⟨_, _, _, P, hP⟩ D
  have h := isSymmetricMonoidal_qcohProj hq (point k)
  have h₁ := FurtherNotions.isEquivalence_functorModuleFamily_zero (isSymmetricMonoidal_qcohProj hq Z) h
    (isSymMonFunctor_pullback hq π)
  have h₂ : IsEquivalence (ZeroCategory.isTerminalPoint.from (QCoh (point k) : SSet.{u + 1})) :=
    h₁.of_comp_left ((congrArg IsEquivalence (ZeroCategory.isTerminalPoint.hom_ext _ _)).mpr
      (hφ.comp h₀))
  obtain ⟨o, ho⟩ := h.exists_isUnitVertex
  have := h₂.1
  have hi := nonempty_hoObj_iso_of_areNaturallyEquivalent
    (areNaturallyEquivalent_of_isEquivalence_toPoint h₂ (SSet.const o)
      (SSet.const (zeroSheaf (point k)))) (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u + 1}) _⦋0⦌)
  rw [InfinityCat.const_app_vertex, InfinityCat.const_app_vertex] at hi
  exact ZeroOnPoint.not_isTensorOf_empty_of_iso hi.some
    (ZeroOnPoint.isTensorOf_empty_of_isUnitVertex ho)

variable {C : SSet.{u + 1}} {s : C ⟶ NMarked.{u + 1} Unit} {r : C ⟶ (QCohTensor Z : SSet.{u + 1})}

/-- There is an induced functor to the de-equivariantization. -/
theorem exists_isInduced (D : DeEquivariantization hη hπ s r) : ∃ F, D.IsInduced F := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have h := isSymmetricMonoidal_qcohProj hq (point k)
  obtain ⟨-, h', -, T, -, hT⟩ := modulePairs.isBilinearFunctor_iff.1
    (ModuleTensorProductSanity.isBilinearFunctor D.isModuleTensorProduct)
  obtain ⟨o, ho⟩ := h.exists_isUnitVertex
  obtain ⟨_, _, G, -, hG⟩ := FurtherNotions.isEquivalence_functorModuleFamily_zero
    (isSymmetricMonoidal_qcohProj hq Z) h (isSymMonFunctor_pullback hq π)
  have hi := nonempty_hoObj_iso_of_areNaturallyEquivalent hG o
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso hi.some
  refine ⟨_, h', T, G.app _ o, hT, ?_, areNaturallyEquivalent_refl _⟩
  exact ho.of_isInvertibleEdge h.isCoCartesianFibration.1 he

/-- The induced functor is unique up to natural equivalence. -/
theorem areNaturallyEquivalent_of_isInduced (D : DeEquivariantization hη hπ s r)
    {F F' : (fibre s (NMarked.pt 0) : SSet.{u + 1}) ⟶ fibre D.toMarked (NMarked.pt 0)}
    (hF : D.IsInduced F) (hF' : D.IsInduced F') : AreNaturallyEquivalent F F' := by
  obtain ⟨_, T, x, hT, hx, hF⟩ := hF
  obtain ⟨_, T', x', hT', hx', hF'⟩ := hF'
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have h := isSymmetricMonoidal_qcohProj hq (point k)
  have hE := FurtherNotions.isEquivalence_functorModuleFamily_zero (isSymmetricMonoidal_qcohProj hq Z) h
    (isSymMonFunctor_pullback hq π)
  have hD := D.isModuleTensorProduct
  have := hD.2.2.2.1.1.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u + 1} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (fibre D.toMarked (NMarked.pt 0) : SSet.{u + 1}) := quasicategory_fibre _ _
  have := hE.1
  have := hE.2.1
  obtain ⟨i⟩ := IsUnitVertex.nonempty_iso h
    (x := (FurtherNotions.functorModuleFamily (qcohProj (point k)) (Prestack.pullback π) 0).app _ x)
    (y := (FurtherNotions.functorModuleFamily (qcohProj (point k)) (Prestack.pullback π) 0).app _ x')
    hx hx'
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
  have hc : AreNaturallyEquivalent (SSet.const (X := (fibre s (NMarked.pt 0) : SSet.{u + 1})) x)
      (SSet.const x') := hE.cancel_right (by
    rw [SSet.const_comp, SSet.const_comp]
    exact areNaturallyEquivalent_const_of_edge e he)
  have hTT' : AreNaturallyEquivalent T T' :=
    (bilinearDomain.isEquivalence_ends hD.2.1.1 hD.2.2.1.1).cancel_left (hT.symm.trans hT')
  exact hF.trans (((hTT'.comp_left _).trans ((hc.lift (𝟙 _)).comp_right T')).trans hF'.symm)

section BaseChange

variable {V W M N N' E : SSet.{u}} {q : W ⟶ NFin.{u}} {f : V ⟶ W} {s : M ⟶ NMarked.{u} Unit}
  {r : M ⟶ V} {t : N ⟶ NMarked.{u} Unit} {c : N ⟶ W} {F : M ⟶ N} {t' : N' ⟶ NMarked.{u} Unit}
  {c' : N' ⟶ W} {F' : M ⟶ N'} {sE : E ⟶ NMarked.{u} Unit} {rE : E ⟶ W}

/-- Restriction along `F` of a linear functor, as a point. -/
theorem uncurry_point_comp {R : (cocontinuousModuleFunctors.{w} t c sE rE : SSet.{u}) ⟶
      cocontinuousModuleFunctors.{w} s (r ≫ f) sE rE}
    (hR : R ≫ (cocontinuousModuleFunctors.{w} s (r ≫ f) sE rE).ι =
      (cocontinuousModuleFunctors.{w} t c sE rE).ι ≫ (MonoidalClosed.pre F).app E)
    {g : Δ[0] ⟶ (cocontinuousModuleFunctors.{w} t c sE rE : SSet.{u})} {G : N ⟶ E}
    (hg : MonoidalClosed.uncurry (g ≫ (cocontinuousModuleFunctors.{w} t c sE rE).ι) =
      fst N Δ[0] ≫ G) :
    MonoidalClosed.uncurry ((g ≫ R) ≫ (cocontinuousModuleFunctors.{w} s (r ≫ f) sE rE).ι) =
      fst M Δ[0] ≫ F ≫ G := by
  rw [Category.assoc, hR, ← Category.assoc, MonoidalClosed.uncurry_pre_app, hg,
    whiskerRight_fst_assoc]

/-- Two functors from `M` that are linear along `f` are equivalent as such. -/
abbrev AreEquivalentAlong (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ W) (sE : E ⟶ NMarked.{u} Unit)
    (rE : E ⟶ W) (B B' : M ⟶ E) : Prop :=
  AreEquivalentSections (lift sE rE) (lift s r) (IsCocontinuousModuleFunctor.{w} s r sE rE) B B'

/-- Every functor that is linear along `f` factors through the base change. -/
theorem exists_factor (h : ComplementaryLemmas.IsModuleBaseChange.{w} q f s r t c F)
    (hE : IsPresentableCommutativeModule.{w} q sE rE) {B : M ⟶ E}
    (hB : IsCocontinuousModuleFunctor.{w} s (r ≫ f) sE rE B) :
    ∃ G : N ⟶ E, IsCocontinuousModuleFunctor.{w} t c sE rE G ∧
      AreEquivalentAlong.{w} s (r ≫ f) sE rE (F ≫ G) B := by
  obtain ⟨R, hR, -, -, S, -, hS⟩ := h.2 E sE rE hE
  obtain ⟨b, hb, -⟩ : ∃! b : Δ[0] ⟶ (cocontinuousModuleFunctors.{w} s (r ≫ f) sE rE : SSet.{u}),
      MonoidalClosed.uncurry (b ≫ (cocontinuousModuleFunctors.{w} s (r ≫ f) sE rE).ι) =
        fst _ Δ[0] ≫ B :=
    existsUnique_point_sectionsWith B ⟨by rw [comp_lift, hB.1, hB.2.choose], hB⟩
  obtain ⟨G, hG, hG'⟩ := exists_section_of_point (π := lift sE rE) (m := lift t c)
    (P := IsCocontinuousModuleFunctor.{w} t c sE rE) (b ≫ S)
  exact ⟨G, hG.2, (b ≫ S) ≫ R, b, uncurry_point_comp hR hG', hb,
    (congrArg₂ AreNaturallyEquivalent (Category.assoc b S R).symm (Category.comp_id b)).mp
      (hS.comp_left b)⟩

/-- Linear functors out of a base change that agree on it up to equivalence are equivalent. -/
theorem areNaturallyEquivalentOver_of_comp (h : ComplementaryLemmas.IsModuleBaseChange.{w} q f s r t c F)
    (hE : IsPresentableCommutativeModule.{w} q sE rE) {G G' : N ⟶ E}
    (hG : IsCocontinuousModuleFunctor.{w} t c sE rE G)
    (hG' : IsCocontinuousModuleFunctor.{w} t c sE rE G')
    (e : AreEquivalentAlong.{w} s (r ≫ f) sE rE (F ≫ G) (F ≫ G')) :
    AreNaturallyEquivalentOver (lift sE rE) G G' := by
  obtain ⟨R, hR, hRe⟩ := h.2 E sE rE hE
  obtain ⟨g, g', hg, hg', e⟩ := e
  have key : ∀ {G : N ⟶ E}
      {g : Δ[0] ⟶ (cocontinuousModuleFunctors.{w} s (r ≫ f) sE rE : SSet.{u})},
      MonoidalClosed.uncurry (g ≫ (cocontinuousModuleFunctors.{w} s (r ≫ f) sE rE).ι) =
        fst _ Δ[0] ≫ F ≫ G → IsCocontinuousModuleFunctor.{w} t c sE rE G →
      ∃ a : Δ[0] ⟶ (cocontinuousModuleFunctors.{w} t c sE rE : SSet.{u}), a ≫ R = g ∧
        MonoidalClosed.uncurry (a ≫ (cocontinuousModuleFunctors.{w} t c sE rE).ι) =
          fst N Δ[0] ≫ G := fun {G g} hg hG => by
    obtain ⟨a, ha, -⟩ : ∃! a : Δ[0] ⟶ (cocontinuousModuleFunctors.{w} t c sE rE : SSet.{u}),
        MonoidalClosed.uncurry (a ≫ (cocontinuousModuleFunctors.{w} t c sE rE).ι) =
          fst N Δ[0] ≫ G :=
      existsUnique_point_sectionsWith G ⟨by rw [comp_lift, hG.1, hG.2.choose], hG⟩
    exact ⟨a, (cancel_mono (cocontinuousModuleFunctors.{w} s (r ≫ f) sE rE).ι).1
      (MonoidalClosed.uncurry_injective ((uncurry_point_comp hR ha).trans hg.symm)), ha⟩
  obtain ⟨a, rfl, ha⟩ := key hg hG
  obtain ⟨a', rfl, ha'⟩ := key hg' hG'
  have := hRe.1
  have := hE.1.innerFibration_lift
  exact AreEquivalentSections.areNaturallyEquivalentOver (π := lift sE rE) (m := lift t c)
    (P := IsCocontinuousModuleFunctor.{w} t c sE rE) (by rw [comp_lift, hG.1, hG.2.choose])
      ⟨a, a', ha, ha', hRe.cancel_right e⟩

/-- **Base changes are unique** up to an equivalence of modules. -/
theorem exists_isEquivalenceOver (h : ComplementaryLemmas.IsModuleBaseChange.{w} q f s r t c F)
    (hN : IsPresentableCommutativeModule.{w} q t c)
    (h' : ComplementaryLemmas.IsModuleBaseChange.{w} q f s r t' c' F')
    (hN' : IsPresentableCommutativeModule.{w} q t' c') :
    ∃ G : N ⟶ N', IsCocontinuousModuleFunctor.{w} t c t' c' G ∧
      IsEquivalenceOver (lift t c) (lift t' c') G ∧
        AreNaturallyEquivalentOver (lift t' c') (F ≫ G) F' := by
  have key : ∀ {X Y : SSet.{u}} {sX : X ⟶ NMarked.{u} Unit} {rX : X ⟶ W}
      {sY : Y ⟶ NMarked.{u} Unit} {rY : Y ⟶ W} {A : M ⟶ X} {B : M ⟶ Y},
      ComplementaryLemmas.IsModuleBaseChange.{w} q f s r sX rX A →
        IsPresentableCommutativeModule.{w} q sX rX → ∀ {G : X ⟶ Y} {G' : Y ⟶ X}, IsCocontinuousModuleFunctor.{w} sX rX sY rY G →
          IsCocontinuousModuleFunctor.{w} sY rY sX rX G' →
            AreEquivalentAlong.{w} s (r ≫ f) sY rY (A ≫ G) B →
              AreEquivalentAlong.{w} s (r ≫ f) sX rX (B ≫ G') A →
                AreNaturallyEquivalentOver (lift sX rX) (G ≫ G') (𝟙 X) := by
    intro X Y sX rX sY rY A B hA hX G G' hG hG' e e'
    have := hX.1.innerFibration_lift
    refine areNaturallyEquivalentOver_of_comp hA hX (hG.comp hG')
      (FurtherNotions.isCocontinuousModuleFunctor_of_iso hX.1.isCoCartesianFibration
        hX.1.isCoCartesianFibration (Iso.refl X) (Category.id_comp _) (Category.id_comp _)) ?_
    rw [Category.comp_id, ← Category.assoc]
    exact (AreEquivalentSections.postcomp e (by rw [comp_lift, hG'.1, hG'.2.choose])
      fun _ _ hB => hB.comp hG').trans e'
  obtain ⟨G, hG, e⟩ := exists_factor h hN' h'.1
  obtain ⟨G', hG', e'⟩ := exists_factor h' hN h.1
  have := hN'.1.innerFibration_lift
  have := hN.1.isIsofibration.1
  exact ⟨G, hG, ⟨by rw [comp_lift, hG.1, hG.2.choose], G', by rw [comp_lift, hG'.1, hG'.2.choose],
      LanglandsSpectral.areNaturallyEquivalentOver_symm (key h hN hG hG' e e'),
      key h' hN' hG' hG e' e⟩,
    AreEquivalentSections.areNaturallyEquivalentOver
      (by rw [comp_lift, Category.assoc, Category.assoc, hG.1, hG.2.choose, h.1.1, h.1.2.choose]) e⟩

/-- Base change along the identity is the identity. -/
theorem isModuleBaseChange_id {W M : SSet.{u}} (q : W ⟶ NFin.{u}) (s : M ⟶ NMarked.{u} Unit)
    (r : M ⟶ W) :
    ComplementaryLemmas.IsModuleBaseChange.{w} q (𝟙 W) s r s r (𝟙 M) := by
  rw [ComplementaryLemmas.IsModuleBaseChange, Category.comp_id]
  refine ⟨ModuleTensorProductSanity.isCocontinuousModuleFunctor_id s r,
    fun E sE rE hE => ⟨𝟙 _, ?_, ?_⟩⟩
  · have e : (MonoidalClosed.pre (𝟙 M)).app E = 𝟙 _ := by simp
    rw [e, Category.comp_id, Category.id_comp]
  · have := hE.1.quasicategory_cocontinuousModuleFunctors.{w} s r
    exact isEquivalence_of_isIso _

end BaseChange

/-- The terms of a DG category acted on by `G` are determined by the underlying plain DG category:
they are its base changes, which are unique. -/
theorem exists_isEquivalenceOver_cat (a : AlgebraicGeometry.AffineQCoh.GroupActionDGCat hη hπ)
    {n : SimplexCategory} (θ : ⦋0⦌ ⟶ n) {N : SSet.{u + 1}} {t : N ⟶ NMarked.{u + 1} Unit}
    {c : N ⟶ (QCohTensor ((cechNerve π).obj (op n)) : SSet.{u + 1})} {F : a.cat ⦋0⦌ ⟶ N}
    (hN : IsPresentableCommutativeModule.{u} (qcohProj _) t c)
    (hF : ComplementaryLemmas.IsModuleBaseChange.{u} (qcohProj _)
      (Prestack.pullback ((cechNerve π).map θ.op)) (a.toMarked ⦋0⦌) (a.toSheaves ⦋0⦌) t c F) :
    ∃ G : a.cat n ⟶ N, IsEquivalenceOver (lift (a.toMarked n) (a.toSheaves n)) (lift t c) G ∧
      AreNaturallyEquivalentOver (lift t c) (a.map θ ≫ G) F := by
  obtain ⟨G, -, h⟩ := exists_isEquivalenceOver (a.isBaseChange θ) (a.isPresentable n) hF hN
  exact ⟨G, h⟩

end SSet.MonoidalDGCatCont.DeEquivariantizationSanity
