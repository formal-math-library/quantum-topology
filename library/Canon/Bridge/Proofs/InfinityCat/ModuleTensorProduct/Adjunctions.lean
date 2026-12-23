import Canon.Bridge.Proofs.InfinityCat.BilinearDomain.RestrictionConservative
import Canon.Bridge.Proofs.InfinityCat.ModuleTensorProduct.Generators
import Canon.Bridge.Proofs.InfinityCat.SelfModule.Basic
import Canon.InfinityCat.TensorPairing.Proofs.Coherence
import Canon.Lemmas.InfinityCat.BilinearDomain.Bilinear
import Canon.Lemmas.InfinityCat.ModuleFunctorComposition
import Canon.Lemmas.InfinityCat.Proofs.ModuleFunctorsColimit
import Canon.Lemmas.InfinityCat.RelativeAdjoint.MateOverBase
import Canon.Lemmas.FurtherNotions.ModuleUnit.UnitEquivalence

/-!
# Tensor products of modules recognised by adjunctions

Let `φ` be a map of modules out of the algebra and `F : M ⟶ T` one with colimit-preserving linear
right adjoints `φ'` and `U`, both conservative, and let the bilinear functor `P` on `(N, M)`
restrict along `φ` to the action followed by `F`.  If the mate of this comparison is invertible
over the empty set, then `P` exhibits `T` as the tensor product: restriction along it is free on
free objects (Lurie, *Higher algebra*, Theorem 4.8.4.6 and Corollary 4.7.3.16).

## Main results

* `InfinityCat.isConservative_bilinearFunctors_mapFst`
* `InfinityCat.isUniversalBilinear_of_adjunctions`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.MapEdge (isInvertibleTransformation_iff isInvertibleTransformation_iff_at)

namespace InfinityCat

open SSet.Truncated (HomotopyCategory)

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}
  {A B M : SSet.QCat.{u}} {sA : A.obj ⟶ NMarked.{u} Unit} {rA : A.obj ⟶ V}
  {sB : B.obj ⟶ NMarked.{u} Unit} {rB : B.obj ⟶ V}
  {sM : M.obj ⟶ NMarked.{u} Unit} {rM : M.obj ⟶ V} {E : SSet.{u}}
  {sE : E ⟶ NMarked.{u} Unit} {rE : E ⟶ V}

/-- **Restriction of bilinear functors along a map of first variables** whose underlying functor
is a left adjoint of a conservative colimit-preserving one is conservative. -/
theorem isConservative_bilinearFunctors_mapFst
    (hA : IsCommutativeModule q sA rA) (hB : IsCommutativeModule q sB rB)
    (hM : IsCommutativeModule q sM rM) (hE : IsPresentableCommutativeModule.{w} q sE rE)
    {F : A.obj ⟶ B.obj} (hFs : F ≫ sB = sA) (hFr : F ≫ rB = rA)
    (hgen : GeneratesUnderColimits (fun K => K = (Λ[2, 0] : SSet.{u}) ∨ K = natNerve.{u})
      (Set.range ((fibreMap F hFs (NMarked.pt 0)).app (op ⦋0⦌))))
    {Z : ((ihom (modulePairs sA rA sM rM)).obj E).Subcomplex}
    (R : (modulePairs.bilinearFunctors.{w} sB rB sM rM sE rE : SSet.{u}) ⟶ Z)
    (hR : R ≫ Z.ι = (modulePairs.bilinearFunctors.{w} sB rB sM rM sE rE).ι ≫
      (MonoidalClosed.pre (bilinearDomain.mapFst sM rM F hFs hFr)).app E) :
    IsConservative R := by
  refine isConservative_bilinearFunctors_restriction hB hM hE.1
    (bilinearDomain.isCoCartesianFibration_toBase hB.comp_eq hB.isCoCartesianFibration
      hB.isCoCartesianEdge_map hM)
    (fun L hL => hE.hasColimitsOfShape_fibre hL)
    (fun _ hK => small_of_mem_pushoutOrNatNerve hK) hgen _ ?_ R hR
  rintro s ⟨v, rfl⟩ m
  obtain ⟨-, -, G, -, W, W₀, W₁, hW⟩ := bilinearDomain.isEquivalence_ends hA hM
  have := hA.isCoCartesianFibration.1
  have := hM.isCoCartesianFibration.1
  have := hB.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre sA (NMarked.pt.{u} (ι := Unit) 0)
  have := quasicategory_fibre sB (NMarked.pt.{u} (ι := Unit) 0)
  have := quasicategory_fibre sM (NMarked.pt.{u} (ι := Unit) 0)
  let d := fibreMap (bilinearDomain.mapFst sM rM F hFs hFr)
    (bilinearDomain.mapFst_toBase sM rM F hFs hFr) (NMarked.pt.{u} (ι := Fin 2) 0)
  have hd : d ≫ bilinearDomain.ends sB rB sM rM = bilinearDomain.ends sA rA sM rM ≫
      (fibreMap F hFs (NMarked.pt 0) ▷ _) := bilinearDomain.fibreMap_mapFst_ends sM rM F hFs hFr
  refine ⟨(G.app _ (v, m)).1, d.app _ (G.app _ (v, m)), rfl, ?_⟩
  let f := (MapEdge.component W W₀ W₁ (v, m)).map (fibreMap F hFs (NMarked.pt 0) ▷ _)
  refine ⟨Edge.mk f.edge (f.src_eq.trans
      (congrArg (fun ψ => ψ.app _ (G.app _ (v, m))) hd).symm) f.tgt_eq, ?_⟩
  refine isInvertibleEdge_of_edge_eq (f := f) rfl ?_
  exact ((isInvertibleEdge_iff_isIso_class _).2
    ((isInvertibleTransformation_iff W W₀ W₁).1 hW (v, m))).map _

variable {N T : SSet.QCat.{u}} {sN : N.obj ⟶ NMarked.{u} Unit} {rN : N.obj ⟶ V}
  {sT : T.obj ⟶ NMarked.{u} Unit} {rT : T.obj ⟶ V} [Quasicategory (selfModule q)]
  [Quasicategory (modulePairs (selfModule.toBase q) (selfModule.toAlgebra q) sM rM)]
  [Quasicategory (modulePairs sN rN sM rM)]

/-- **Recognition of the tensor product by adjunctions.** -/
theorem isUniversalBilinear_of_adjunctions
    (hN : IsPresentableCommutativeModule.{w} q sN rN)
    (hM : IsPresentableCommutativeModule.{w} q sM rM)
    (hT : IsPresentableCommutativeModule.{w} q sT rT)
    {φ : (⟨selfModule q, inferInstance⟩ : SSet.QCat.{u}) ⟶ N}
    {φ' : N ⟶ (⟨selfModule q, inferInstance⟩ : SSet.QCat.{u})} {adjφ : Adjunction φ φ'}
    (hadjφ : adjφ.IsOver (lift (selfModule.toBase q) (selfModule.toAlgebra q)) (lift sN rN))
    (hφ : IsCocontinuousModuleFunctor.{w} (selfModule.toBase q) (selfModule.toAlgebra q)
      sN rN φ.hom)
    (hφ' : IsCocontinuousModuleFunctor.{w} sN rN (selfModule.toBase q) (selfModule.toAlgebra q)
      φ'.hom)
    (hφs : φ'.hom ≫ selfModule.toBase q = sN)
    (hφc : IsConservative (fibreMap φ'.hom hφs (NMarked.pt 0)))
    (hS : IsPresentableCommutativeModule.{w} q (selfModule.toBase q) (selfModule.toAlgebra q))
    {F : M ⟶ T} {U : T ⟶ M} {adj : Adjunction F U}
    (hadj : adj.IsOver (lift sM rM) (lift sT rT))
    (hF : IsCocontinuousModuleFunctor.{w} sM rM sT rT F.hom)
    (hU : IsCocontinuousModuleFunctor.{w} sT rT sM rM U.hom) (hUs : U.hom ≫ sM = sT)
    (hUc : IsConservative (fibreMap U.hom hUs (NMarked.pt 0)))
    {act : modulePairs (selfModule.toBase q) (selfModule.toAlgebra q) sM rM ⟶ M.obj}
    (hact : modulePairs.IsBilinearFunctor.{w} (selfModule.toBase q) (selfModule.toAlgebra q) sM rM
      sM rM act)
    (hunit : ∀ (E : SSet.{u}) (sE : E ⟶ NMarked.{u} Unit) (rE : E ⟶ V),
      IsPresentableCommutativeModule.{w} q sE rE →
        IsEquivalence (bilinearRestriction (sE := sE) (rE := rE) hact))
    {P : modulePairs sN rN sM rM ⟶ T.obj}
    (hP : modulePairs.IsBilinearFunctor.{w} sN rN sM rM sT rT P)
    {ν : modulePairs (selfModule.toBase q) (selfModule.toAlgebra q) sM rM ⊗ Δ[1] ⟶ T.obj}
    (hν : ν ≫ lift sT rT = fst _ _ ≫ lift
      (bilinearDomain.toBase (selfModule.toBase q) (selfModule.toAlgebra q) sM rM ≫
        NMarked.relabel NMarked.keepBoth)
      (bilinearDomain.toAlgebra (selfModule.toBase q) (selfModule.toAlgebra q) sM rM))
    (hν₀ : ι₀ ≫ ν = act ≫ F.hom)
    (hν₁ : ι₁ ≫ ν = bilinearDomain.mapFst sM rM φ.hom
      (bilinearDomain.components_of_over hadjφ.1).1
      (bilinearDomain.components_of_over hadjφ.1).2 ≫ P)
    (hνi : IsInvertibleTransformation ν)
    (hmate : ∀ l : (modulePairs sN rN sM rM) _⦋0⦌,
      (bilinearDomain.toBase sN rN sM rM).app _ l = NMarked.pt 0 →
      IsIso (HomotopyCategory.homMk (MapEdge.component adj.unit adj.ι₀_unit adj.ι₁_unit
          (act.app _ ((bilinearDomain.mapFst sM rM φ'.hom
            (bilinearDomain.components_of_over hadjφ.2.1).1
            (bilinearDomain.components_of_over hadjφ.2.1).2).app _ l))).toTruncated ≫
        HomotopyCategory.homMk ((MapEdge.component ν hν₀ hν₁
          ((bilinearDomain.mapFst sM rM φ'.hom (bilinearDomain.components_of_over hadjφ.2.1).1
            (bilinearDomain.components_of_over hadjφ.2.1).2).app _ l)).map U.hom).toTruncated ≫
        HomotopyCategory.homMk
          ((MapEdge.component (bilinearDomain.mapFstAdjunction sM rM hadjφ).counit
            (bilinearDomain.mapFstAdjunction sM rM hadjφ).ι₀_counit
            (bilinearDomain.mapFstAdjunction sM rM hadjφ).ι₁_counit l).map
              (P ≫ U.hom)).toTruncated)) :
    IsUniversalBilinear.{w} q sN rN sM rM sT rT P := by
  let adjJ := bilinearDomain.mapFstAdjunction sM rM hadjφ
  have hadjJ := bilinearDomain.isOver_mapFstAdjunction_keepBoth sM rM hadjφ
  obtain ⟨hφs₁, hφr₁⟩ := bilinearDomain.components_of_over hadjφ.1
  obtain ⟨hφs₂, hφr₂⟩ := bilinearDomain.components_of_over hadjφ.2.1
  have : Quasicategory M.obj := M.property
  have := hM.1.innerFibration_lift
  have := hT.1.innerFibration_lift
  have hdN := bilinearDomain.isCoCartesianFibration_toBase hN.1.comp_eq
    hN.1.isCoCartesianFibration hN.1.isCoCartesianEdge_map hM.1
  obtain ⟨hPr, hPs, -⟩ := modulePairs.isBilinearFunctor_iff.1 hP
  obtain ⟨har, has, -⟩ := modulePairs.isBilinearFunctor_iff.1 hact
  have hactb : act ≫ lift sM rM = lift (bilinearDomain.toBase _ _ sM rM ≫
      NMarked.relabel NMarked.keepBoth) (bilinearDomain.toAlgebra _ _ sM rM) := by
    rw [comp_lift, has, har]
  have hPb : P ≫ lift sT rT = lift (bilinearDomain.toBase sN rN sM rM ≫
      NMarked.relabel NMarked.keepBoth) (bilinearDomain.toAlgebra sN rN sM rM) := by
    rw [comp_lift, hPs, hPr]
  obtain ⟨θ, hθ, hθ₀, hθ₁, hθc, hfree⟩ := hadj.exists_mate hadjJ hactb hPb hν hν₀ hν₁ hνi
  -- the mate is invertible, as it is over the empty set
  have hθi : IsInvertibleTransformation θ := by
    have hs : θ ≫ sM = fst _ _ ≫ bilinearDomain.toBase sN rN sM rM ≫
        NMarked.relabel NMarked.keepBoth := by
      simpa using congrArg (· ≫ fst _ _) hθ
    have hr : θ ≫ rM = fst _ _ ≫ bilinearDomain.toAlgebra sN rN sM rM := by
      simpa using congrArg (· ≫ snd _ _) hθ
    obtain ⟨-, -, h₀, -⟩ := hact.comp_mapFst hN.1.comp_eq hN.1.isCoCartesianFibration
      hN.1.isCoCartesianEdge_map hM.1 hS.1.comp_eq hφs₂ hφr₂ hφ'
    obtain ⟨-, -, h₁, -⟩ := hP.comp hU
    refine hM.1.isInvertibleTransformation_of_underlying NMarked.keepBoth hdN _ θ hs hr
      (by rw [hθ₀]; exact h₀) (by rw [hθ₁]; exact h₁) fun l => ?_
    refine (isInvertibleTransformation_iff_at θ hθ₀ hθ₁ l.1).2 ?_
    rw [hθc]
    exact hmate l.1 ((vertex_mem_fibre_iff _ _ _).1 l.2)
  refine (isUniversalBilinear_iff hP).2 ⟨hN, hM, hT, fun E sE rE hE => ?_⟩
  have := hE.1.innerFibration_lift
  have hsmall := fun {K : SSet.{u}} => small_of_mem_pushoutOrNatNerve.{w, u} (K := K)
  have hgenF := generatesUnderColimits_range_fibreMap hM hT hadj
    (bilinearDomain.components_of_over hadj.1).1 hUs hU.2.2.2 hUc
  have hgenφ := generatesUnderColimits_range_fibreMap hS hN hadjφ hφs₁ hφs hφ'.2.2.2 hφc
  have habZ : bilinearDomain.toAlgebra (selfModule.toBase q) (selfModule.toAlgebra q) sM rM ≫ q =
      (bilinearDomain.toBase _ _ sM rM ≫ NMarked.relabel NMarked.keepBoth) ≫
        NMarked.collapse := by
    rw [← har, ← has, Category.assoc, hM.1.comp_eq, Category.assoc]
  let PM := IsCocontinuousModuleFunctor.{w} sM rM sE rE
  let PT := IsCocontinuousModuleFunctor.{w} sT rT sE rE
  let PZ := modulePairs.IsBilinearFunctor.{w} (selfModule.toBase q) (selfModule.toAlgebra q) sM rM
    sE rE
  let PL := modulePairs.IsBilinearFunctor.{w} sN rN sM rM sE rE
  let π := lift sE rE
  have hFP : ∀ H, H ≫ π = lift sT rT → PT H → PM (F.hom ≫ H) := fun _ _ h => hF.comp h
  have hUP : ∀ H, H ≫ π = lift sM rM → PM H → PT (U.hom ≫ H) := fun _ _ h => hU.comp h
  have hJP : ∀ H, H ≫ π = lift (bilinearDomain.toBase sN rN sM rM ≫
      NMarked.relabel NMarked.keepBoth) (bilinearDomain.toAlgebra sN rN sM rM) → PL H →
      PZ (bilinearDomain.mapFst sM rM φ.hom hφs₁ hφr₁ ≫ H) := fun _ _ h =>
    h.comp_mapFst hS.1.comp_eq hS.1.isCoCartesianFibration
      hS.1.isCoCartesianEdge_map hM.1 hN.1.comp_eq hφs₁ hφr₁ hφ
  have hJP' : ∀ H, H ≫ π = lift (bilinearDomain.toBase _ _ sM rM ≫
      NMarked.relabel NMarked.keepBoth) (bilinearDomain.toAlgebra _ _ sM rM) → PZ H →
      PL (bilinearDomain.mapFst sM rM φ'.hom hφs₂ hφr₂ ≫ H) := fun _ _ h =>
    h.comp_mapFst hN.1.comp_eq hN.1.isCoCartesianFibration
      hN.1.isCoCartesianEdge_map hM.1 hS.1.comp_eq hφs₂ hφr₂ hφ'
  have hA : ∀ H, H ≫ π = lift sM rM → PM H → PZ (act ≫ H) := fun _ _ h => hact.comp h
  have hPr : ∀ H, H ≫ π = lift sT rT → PT H → PL (P ≫ H) := fun _ _ h => hP.comp h
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := hM.1.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have : Quasicategory (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE : SSet.{u}) :=
    inferInstanceAs (Quasicategory (sectionsWith π (lift (bilinearDomain.toBase sN rN sM rM ≫
      NMarked.relabel NMarked.keepBoth) (bilinearDomain.toAlgebra sN rN sM rM)) PL : SSet.{u}))
  refine isEquivalence_sectionsPrecomposition_of_adjunctions (π := π)
    (PM := PM) (PT := PT) (PZ := PZ) (PL := PL)
    hadj hadjJ hactb hPb hFP hUP hJP hJP' hA hPr hθ hθ₀ hθ₁ hθi hfree ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_
  · exact hunit E sE rE hE
  · exact isConservative_cocontinuousModuleFunctors_restriction hT.1 hE.1
      (fun _ hK => hsmall hK) hgenF F.hom (by rintro _ ⟨m, rfl⟩; exact ⟨m.1, rfl⟩) _
      (sectionsPrecomposition_ι _ _)
  · exact isConservative_bilinearFunctors_mapFst (A := ⟨selfModule q, inferInstance⟩) hS.1 hN.1
      hM.1 hE hφs₁ hφr₁ hgenφ _ (sectionsPrecomposition_ι _ _)
  · exact hasColimitsOfShape_cocontinuousModuleFunctors hE hE.1 (hsmall (.inl rfl)) hT.1
  · exact hasColimitsOfShape_cocontinuousModuleFunctors hE hE.1 (hsmall (.inr rfl)) hT.1
  · exact hasColimitsOfShape_bilinearFunctors hE hE.1 (hsmall (.inl rfl)) hN.1 hM.1
  · exact hasColimitsOfShape_bilinearFunctors hE hE.1 (hsmall (.inr rfl)) hN.1 hM.1
  · exact hasColimitsOfShape_bilinearFunctors hE hE.1 (hsmall (.inr rfl)) hS.1 hM.1
  · exact preservesColimitsOfShape_bilinearRestriction hE hE.1 (hsmall (.inl rfl)) hT.1 hP
  · exact preservesColimitsOfShape_bilinearRestriction hE hE.1 (hsmall (.inr rfl)) hT.1 hP
  · exact hE.1.preservesColimitsOfShape_sectionsPrecomposition habZ hadjJ.1 _
      fun d => exists_isColimitCocone_bilinearFunctors hE hE.1 (hsmall (.inr rfl)) hN.1 hM.1 d

end InfinityCat
