import Canon.Bridge.Proofs.InfinityCat.FunctorModule.Basic
import Canon.Bridge.Proofs.InfinityCat.SelfModule.Basic
import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.Families
import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.SelfAction

/-!
# Exterior products on free objects

Let `hA : A ⟶ T` and `hB : B ⟶ T` be symmetric monoidal functors under `V` and `P` their exterior
product.  An action of `V` on `B` followed by `hB` and the pairs `(fA v, b)` followed by `P` are
naturally equivalent: both are ends of coCartesian edges that let the image of `v` act on `hB b`.

See more: Lurie, *Higher algebra*, Theorem 4.8.4.6 (proof).

## Main results

* `InfinityCat.IsExternalTensorProduct.exists_transformation_freeObjects_merge`,
  `InfinityCat.IsExternalTensorProduct.exists_transformation_freeObjects`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {V A B T : SSet.{u}} {q : V ⟶ NFin.{u}} {qA : A ⟶ NFin.{u}} {qB : B ⟶ NFin.{u}}
  {qT : T ⟶ NFin.{u}} {fA : V ⟶ A} {fB : V ⟶ B} {fT : V ⟶ T} {hA : A ⟶ T} {hB : B ⟶ T}

namespace IsExternalTensorProduct

/-- The exterior product on free objects is the action followed by the functor: the natural
equivalence takes the merge `ζ` of the action, mapped to `T`, to the edges `ε` of the exterior
product at the families of the mapped edges of the section `σ` that forget the promoted point. -/
theorem exists_transformation_freeObjects_merge [Quasicategory (selfModule qT)]
    (hT : IsSymmetricMonoidal qT) (hV : IsSymmetricMonoidal q) (hB' : IsSymmetricMonoidal qB)
    (hfA : IsSymMonFunctor q qA fA) (hfB : IsSymMonFunctor q qB fB) (hfT : IsSymMonFunctor q qT fT)
    (hhB : IsSymMonFunctor qB qT hB) (eA : fA ≫ hA = fT) (eB : fB ≫ hB = fT)
    {P : functorPairs qA qB fA fB ⟶ functorModule qT fT}
    (hPr : P ≫ functorModule.toAlgebra qT fT = bilinearDomain.toAlgebra _ _ _ _)
    {ε : exteriorFamilies qA qB qT fA fB hA hB ⟶
      (coCartesianArrows (selfModule.toBase qT) : SSet.{u})}
    (hε₀ : ε ≫ (coCartesianArrows _).ι ≫ arrowEnd (selfModule qT) 0 =
      pullback.fst _ _ ≫ (coCartesianArrows _).ι ≫ arrowEnd (selfModule qT) 0)
    (hε₁ : ε ≫ (coCartesianArrows _).ι ≫ arrowEnd (selfModule qT) 1 =
      pullback.snd _ _ ≫ P ≫ pullback.fst _ _)
    (hεs : ε ≫ (coCartesianArrows _).ι ≫ (ihom (Δ[1] : SSet.{u})).map (selfModule.toBase qT) =
      pullback.snd _ _ ≫ bilinearDomain.toBase _ _ _ _ ≫ NMarked.mergePromotedArrow)
    (hεr : ε ≫ (coCartesianArrows _).ι ≫
        (ihom (Δ[1] : SSet.{u})).map (selfModule.toAlgebra qT) =
      pullback.fst _ _ ≫ (coCartesianArrows _).ι ≫
        (ihom (Δ[1] : SSet.{u})).map (selfModule.toAlgebra qT))
    (hm : IsCommutativeModule q (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB))
    {σ : selfDomain q (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB) ⟶
      promotedLifts (functorModule.toBase qB fB)} (hσ : σ ≫ promotedLifts.toDomain hm = 𝟙 _)
    {ζ : selfDomain q (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB) ⊗ Δ[1] ⟶
      functorModule qB fB}
    (hζs : ζ ≫ functorModule.toBase qB fB =
      selfDomain.toBase q (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB) ▷ Δ[1] ≫
        nerveHomotopy MarkedFin.mergePromoted)
    (hζr : ζ ≫ functorModule.toAlgebra qB fB = σ ▷ Δ[1] ≫
      promotedLifts.homotopy (functorModule.toBase qB fB) ≫ functorModule.toAlgebra qB fB)
    (hζ₀ : ι₀ ≫ ζ = σ ≫ ι₀ ≫ promotedLifts.homotopy (functorModule.toBase qB fB))
    (hζc : ∀ k, IsCoCartesianEdge (functorModule.toBase qB fB)
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ ζ))) :
    ∃ (fam : selfDomain q (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB) ⟶
        exteriorFamilies qA qB qT fA fB hA hB)
      (ψ : selfDomain q (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB) ⊗ Δ[1] ⟶
        functorModule qT fT)
      (hψ₀ : ι₀ ≫ ψ = (ι₁ ≫ ζ) ≫ functorModule.map hhB eB)
      (hψ₁ : ι₁ ≫ ψ = bilinearDomain.mapFst (functorModule.toBase qB fB)
        (functorModule.toAlgebra qB fB) (functorModule.ofSelf hfA)
        (functorModule.ofSelf_toBase hfA) (functorModule.ofSelf_toAlgebra hfA) ≫ P)
      (hz₀ : ι₀ ≫ arrowHomotopy (fam ≫ ε ≫ (coCartesianArrows _).ι) =
        (ι₀ ≫ ζ) ≫ functorModule.map hhB eB ≫ pullback.fst _ _)
      (hz₁ : ι₁ ≫ arrowHomotopy (fam ≫ ε ≫ (coCartesianArrows _).ι) =
        (bilinearDomain.mapFst (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB)
          (functorModule.ofSelf hfA) (functorModule.ofSelf_toBase hfA)
          (functorModule.ofSelf_toAlgebra hfA) ≫ P) ≫ pullback.fst _ _),
      fam ≫ pullback.snd _ _ = bilinearDomain.mapFst (functorModule.toBase qB fB)
        (functorModule.toAlgebra qB fB) (functorModule.ofSelf hfA)
        (functorModule.ofSelf_toBase hfA) (functorModule.ofSelf_toAlgebra hfA) ∧
      fam ≫ pullback.fst _ _ ≫ (coCartesianArrows _).ι =
        (σ ≫ TransformationArrows.arrow (functorModule.toBase qB fB) MarkedFin.forgetPromoted) ≫
          (ihom (Δ[1] : SSet.{u})).map (functorModule.map hhB eB ≫ pullback.fst _ _) ∧
      ψ ≫ functorModule.toBase qT fT = fst _ _ ≫
        selfDomain.toBase q (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB) ≫
          NMarked.relabel NMarked.keepBoth ∧
      ψ ≫ functorModule.toAlgebra qT fT = fst _ _ ≫
        selfDomain.toAlgebra q (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB) ∧
      IsInvertibleTransformation ψ ∧
      ∀ k, HomotopyCategory.homMk ((MapEdge.component ζ rfl rfl k).map
            (functorModule.map hhB eB ≫ pullback.fst _ _)).toTruncated ≫
          HomotopyCategory.homMk
              ((MapEdge.component ψ hψ₀ hψ₁ k).map (pullback.fst _ _)).toTruncated =
        HomotopyCategory.homMk (MapEdge.component _ hz₀ hz₁ k).toTruncated := by
  have hTm := selfModule.isCommutativeModule hT
  have ha : IsSelfAction hm (ι₁ ≫ ζ) := ⟨σ, hσ, ζ, hζs, hζr, hζ₀, hζc, rfl⟩
  let sB := functorModule.toBase qB fB
  let rB := functorModule.toAlgebra qB fB
  let D := selfDomain q sB rB
  let G : functorModule qB fB ⟶ selfModule qT := functorModule.map hhB eB ≫ pullback.fst _ _
  let m : D ⟶ functorPairs qA qB fA fB := bilinearDomain.mapFst sB rB (functorModule.ofSelf hfA)
    (functorModule.ofSelf_toBase hfA) (functorModule.ofSelf_toAlgebra hfA)
  have hGs : G ≫ selfModule.toBase qT = sB :=
    (Category.assoc _ _ _).trans (functorModule.map_toBase hhB eB)
  have hGr : G ≫ selfModule.toAlgebra qT = rB ≫ fT := by
    rw [Category.assoc, pullback.condition]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ fT) (functorModule.map_toAlgebra hhB eB))
  have hGa : G ≫ selfModule.arrow qT = functorModule.arrow qB fB hB :=
    functorModule.map_fst_arrow hhB eB
  have hGc : ∀ e, IsCoCartesianEdge sB e →
      IsCoCartesianEdge (selfModule.toBase qT) (G.app _ e) := fun e he => by
    rw [NatTrans.comp_app_apply]
    exact (hTm.isCoCartesianEdge_components hV hfT
      (functorModule.isCoCartesianEdge_map hhB eB hV hB' hT hfB hfT he)).1
  -- the edge that forgets the image of the point made from the algebra
  let e₀ : D ⟶ (ihom (Δ[1] : SSet.{u})).obj (functorModule qB fB) :=
    σ ≫ TransformationArrows.arrow sB MarkedFin.forgetPromoted
  have he₀s : e₀ ≫ (ihom (Δ[1] : SSet.{u})).map sB =
      selfDomain.toBase q sB rB ≫ NMarked.forgetPromotedArrow := by
    refine ((Category.assoc _ _ _).trans
      (congrArg (σ ≫ ·) (TransformationArrows.arrow_comp sB MarkedFin.forgetPromoted))).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (IsSelfAction.section_toBase hσ))
  have he₀r : e₀ ≫ (ihom (Δ[1] : SSet.{u})).map rB =
      selfDomain.fstVar q sB rB ≫ selfModule.arrow q :=
    IsSelfAction.section_arrow hm hσ
  have he₀₁ : e₀ ≫ arrowEnd _ 1 = selfDomain.sndVar q sB rB := by
    exact ((Category.assoc _ _ _).trans (congrArg (σ ≫ ·)
      (TransformationArrows.ι₁_homotopy sB MarkedFin.forgetPromoted).symm)).trans
      (IsSelfAction.section_sndVar hσ)
  have he₀c : ∀ x, IsCoCartesianEdge sB (ihomEdge (e₀.app _ x)) := fun x =>
    (vertex_mem_fullSubcomplex_iff _).1 ((pullback.fst ((coCartesianArrows sB).ι ≫
      (ihom (Δ[1] : SSet.{u})).map sB) (transformationArrow MarkedFin.forgetPromoted)).app _
        (σ.app _ x)).2
  let y : D ⟶ (ihom (Δ[1] : SSet.{u})).obj (selfModule qT) :=
    e₀ ≫ (ihom (Δ[1] : SSet.{u})).map G
  have hm₀ : m ≫ functorPairs.fstEdge qA qB fA fB hA =
      selfDomain.fstVar q sB rB ≫ selfModule.arrow q ≫ (ihom (Δ[1] : SSet.{u})).map fT := by
    refine (bilinearDomain.mapFst_fstVar_assoc ..).trans ?_
    simp only [functorModule.ofSelf, functorModule.arrow, pullback.lift_fst_assoc,
      selfModule.map_arrow_assoc, ← Functor.map_comp, eA]
  have hset : m ≫ functorPairs.set qA qB fA fB = selfDomain.toBase q sB rB :=
    bilinearDomain.mapFst_toBase ..
  obtain ⟨fam, θ, hθ₀, hθ₁, hz₀, hz₁, hfm, hfy, hθ, hθi, hθc⟩ :=
    exists_transformation_ends hT hε₀ hε₁ hεs hεr m (y := y) (ζ := ζ ≫ G)
    (fun x => by
      rw [NatTrans.comp_app_apply, ihomEdge_ihomMap]
      exact hGc _ (he₀c x))
    (by rw [Category.assoc, ← Functor.map_comp, hGs, he₀s, reassoc_of% hset])
    (by rw [Category.assoc, ← Functor.map_comp, hGr, Functor.map_comp, reassoc_of% he₀r, hm₀])
    (by
      refine Eq.trans ?_ (bilinearDomain.mapFst_sndVar_assoc ..).symm
      refine (Category.assoc _ _ _).trans ((congrArg (e₀ ≫ ·)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ selfModule.arrow qT)
          (map_arrowEnd G 1)).trans ((Category.assoc _ _ _).trans
            (congrArg (arrowEnd _ 1 ≫ ·) hGa))))).trans ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) he₀₁))
    (by
      rw [Category.assoc, hGs, hζs, reassoc_of% hset, ← whiskerRight_arrowHomotopy]
      exact congrArg (_ ≫ ·) (arrowHomotopy_transformationArrow MarkedFin.mergePromoted).symm)
    (by
      rw [Category.assoc, hGr, ← Category.assoc ζ rB, hζr, hm₀, ← reassoc_of% he₀r,
        ← Functor.map_comp, ← arrowHomotopy_comp, Category.assoc]
      exact congrArg (· ≫ rB ≫ fT) (whiskerRight_arrowHomotopy σ _))
    (by
      rw [reassoc_of% hζ₀]
      simp only [y, Category.assoc, map_arrowEnd]
      exact congrArg (σ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ G)
        (TransformationArrows.ι₀_homotopy sB MarkedFin.forgetPromoted))))
    (fun k => by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact hGc _ (hζc k))
  have hθs : θ ≫ selfModule.toBase qT =
      fst _ _ ≫ selfDomain.toBase q sB rB ≫ NMarked.relabel NMarked.keepBoth := by
    have e := hθ =≫ pullback.snd qT NMarked.collapse
    simp only [Category.assoc, hTm.toAlgebraOver_snd] at e
    rw [e]
    refine congrArg (fst _ _ ≫ ·) ?_
    rw [hGs, ← ha.comp_base, Category.assoc]
  have hθr : θ ≫ selfModule.toAlgebra qT =
      (fst _ _ ≫ selfDomain.toAlgebra q sB rB) ≫ fT := by
    have e := hθ =≫ pullback.fst qT NMarked.collapse
    simp only [Category.assoc, pullback.lift_fst] at e
    rw [e, Category.assoc, ← ha.comp_algebra]
    simp only [Category.assoc]
    exact congrArg (fun φ => fst _ _ ≫ ι₁ ≫ ζ ≫ φ) ((Category.assoc _ _ _).symm.trans hGr)
  let ψ : D ⊗ Δ[1] ⟶ functorModule qT fT :=
    pullback.lift θ (fst _ _ ≫ selfDomain.toAlgebra q sB rB) hθr
  have hψt : ψ ≫ pullback.fst _ _ = θ := pullback.lift_fst _ _ _
  have hψr : ψ ≫ functorModule.toAlgebra qT fT = fst _ _ ≫ selfDomain.toAlgebra q sB rB :=
    pullback.lift_snd _ _ _
  have hψs : ψ ≫ functorModule.toBase qT fT =
      fst _ _ ≫ selfDomain.toBase q sB rB ≫ NMarked.relabel NMarked.keepBoth :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ selfModule.toBase qT) hψt)).trans hθs
  refine ⟨fam, ψ, ?_, ?_, hz₀.trans (Category.assoc _ _ _).symm,
    hz₁.trans (Category.assoc _ _ _).symm, hfm, hfy, hψs, hψr, fun k => ?_, fun k => ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hψt, hθ₀]
      simp only [G, Category.assoc]
    · change (ι₀ ≫ ψ) ≫ functorModule.toAlgebra qT fT =
        ((ι₁ ≫ ζ) ≫ functorModule.map hhB eB) ≫ functorModule.toAlgebra qT fT
      rw [Category.assoc, hψr, ι₀_fst_assoc, Category.assoc, functorModule.map_toAlgebra]
      exact ha.comp_algebra.symm
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hψt, hθ₁, Category.assoc]
    · change (ι₁ ≫ ψ) ≫ functorModule.toAlgebra qT fT = (m ≫ P) ≫ functorModule.toAlgebra qT fT
      rw [Category.assoc, hψr, ι₁_fst_assoc, Category.assoc, hPr]
      exact (bilinearDomain.mapFst_toAlgebra ..).symm
  · have := hTm.isIsofibration.2.2.1
    let l' : functorModule qT fT ⟶ algebraOverMarked q Unit := pullback.lift
      (pullback.snd _ _) (pullback.fst _ _ ≫ selfModule.toBase qT)
      (hTm.restrictAlong_comp_eq hfT.1)
    have hbase : selfDomain.toAlgebra q sB rB ≫ q =
        (selfDomain.toBase q sB rB ≫ NMarked.relabel NMarked.keepBoth) ≫ NMarked.collapse := by
      rw [← ha.comp_algebra, ← ha.comp_base]
      simp only [Category.assoc, hm.comp_eq]
    have hl' : ψ ≫ l' = fst _ _ ≫ pullback.lift (selfDomain.toAlgebra q sB rB)
        (selfDomain.toBase q sB rB ≫ NMarked.relabel NMarked.keepBoth)
        hbase := by
      refine pullback.hom_ext ?_ ?_
      · simp only [l', Category.assoc, pullback.lift_fst]
        exact hψr
      · simp only [l', Category.assoc, pullback.lift_snd]
        exact hψs
    refine isInvertibleEdge_of_edge_eq (f := MapEdge.component ψ rfl rfl k) rfl ?_
    refine isInvertibleEdge_of_isPullback (hTm.isPullback_restrictAlong hfT.1)
      (MapEdge.component ψ rfl rfl k) (isInvertibleEdge_of_edge_eq ?_ (hθi k))
      (s := (pullback.lift (selfDomain.toAlgebra q sB rB)
        (selfDomain.toBase q sB rB ≫ NMarked.relabel NMarked.keepBoth)
        hbase).app _ k) ?_
    rotate_left
    · change l'.app _ (SSet.yonedaEquiv _) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hl']
      exact component_fst_comp _ k
    · rw [Edge.map_edge]
      change SSet.yonedaEquiv _ =
        (pullback.fst (selfModule.toAlgebra qT) fT).app _ (SSet.yonedaEquiv _)
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hψt]
  · refine Eq.trans (congrArg₂ (· ≫ ·) (congrArg (fun e => HomotopyCategory.homMk e.toTruncated)
      (Edge.ext ?_)) (congrArg (fun e => HomotopyCategory.homMk e.toTruncated) (Edge.ext ?_)))
      (hθc k)
    · exact (SSet.yonedaEquiv_comp _ _).symm.trans
        (congrArg SSet.yonedaEquiv (Category.assoc _ ζ G))
    · exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
        ((Category.assoc _ _ _).trans (congrArg (lift (SSet.const k) (𝟙 Δ[1]) ≫ ·) hψt)))

/-- **The exterior product on free objects is the action followed by the functor.** -/
theorem exists_transformation_freeObjects (hT : IsSymmetricMonoidal qT)
    (hV : IsSymmetricMonoidal q) (hB' : IsSymmetricMonoidal qB) (hfA : IsSymMonFunctor q qA fA)
    (hfB : IsSymMonFunctor q qB fB) (hfT : IsSymMonFunctor q qT fT)
    (hhB : IsSymMonFunctor qB qT hB)
    {P : functorPairs qA qB fA fB ⟶ functorModule qT fT}
    (hP : IsExternalTensorProduct qA qB qT fA fB fT hA hB P)
    (hm : IsCommutativeModule q (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB))
    {act : selfDomain q (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB) ⟶
      functorModule qB fB} (ha : IsSelfAction hm act) :
    ∃ ψ : selfDomain q (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB) ⊗ Δ[1] ⟶
        functorModule qT fT,
      ι₀ ≫ ψ = act ≫ functorModule.map hhB hP.snd_comp ∧
      ι₁ ≫ ψ = bilinearDomain.mapFst (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB)
          (functorModule.ofSelf hfA) (functorModule.ofSelf_toBase hfA)
          (functorModule.ofSelf_toAlgebra hfA) ≫ P ∧
      ψ ≫ functorModule.toBase qT fT = fst _ _ ≫
        selfDomain.toBase q (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB) ≫
          NMarked.relabel NMarked.keepBoth ∧
      ψ ≫ functorModule.toAlgebra qT fT = fst _ _ ≫
        selfDomain.toAlgebra q (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB) ∧
      IsInvertibleTransformation ψ := by
  obtain ⟨ε, hε₀, hε₁, hεs, hεr⟩ := hP.exists_edges
  obtain ⟨σ, hσ, ζ, hζs, hζr, hζ₀, hζc, rfl⟩ := ha
  have hTm := selfModule.isCommutativeModule hT
  have := hTm.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_of_innerFibration (selfModule.toBase qT)
  obtain ⟨_, ψ, hψ₀, hψ₁, -, -, -, -, hψs, hψr, hψi, -⟩ :=
    exists_transformation_freeObjects_merge hT hV hB' hfA hfB hfT hhB hP.fst_comp hP.snd_comp
      hP.comp_toAlgebra hε₀ hε₁ hεs hεr hm hσ hζs hζr hζ₀ hζc
  exact ⟨ψ, hψ₀, hψ₁, hψs, hψr, hψi⟩

end IsExternalTensorProduct

end InfinityCat
