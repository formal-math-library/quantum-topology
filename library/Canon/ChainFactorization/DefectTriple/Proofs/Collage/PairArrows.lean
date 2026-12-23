/-
Universal arrows to the restrictions of algebras on disks with a marked subspace to both kinds of
pieces.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.CollageArrows
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.SplitPairs
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.TaggedCylinders
import Canon.ChainFactorization.DefectTriple.Proofs.Good
import Canon.InfinityCat.TensorPresentable
import Canon.InfinityCat.TensorPairing.Proofs.UniversalArrows
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence

/-!
# Universal arrows to pairs of algebras

In a ⊗-presentable target the algebras on disks with a marked subspace have a universal arrow at
every pair of an algebra over `n`-cubes and one over `d`-cubes to their restrictions to plain
cubes and to marked slices: the pair is an algebra on the split unions, which extends by colimits.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Theorem 2.15 and
Proposition 4.8.

## Main results

* `FieldTheoryResults.DefectTriple.areNaturallyEquivalent_restriction`
* `FieldTheoryResults.DefectTriple.exists_isUniversalArrow_restrictionPair`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.Rectification FactorizationHomology ChainFactorization
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ} {V : SSet.{1}} {q : V ⟶ NFin.{1}}

/-- Restrictions along maps that are naturally equivalent over the base are naturally
equivalent. -/
theorem areNaturallyEquivalent_restriction [InnerFibration q] [Quasicategory V]
    {C D : SSet.{1}} {p : C ⟶ NFin.{1}} {p' : D ⟶ NFin.{1}} {f f' : C ⟶ D}
    (h : AreNaturallyEquivalentOver p' f f')
    {R R' : (FunTensor p' q : SSet.{1}) ⟶ (FunTensor p q : SSet.{1})}
    (hR : R ≫ (FunTensor p q).ι = (FunTensor p' q).ι ≫ (MonoidalClosed.pre f).app V)
    (hR' : R' ≫ (FunTensor p q).ι = (FunTensor p' q).ι ≫ (MonoidalClosed.pre f').app V) :
    AreNaturallyEquivalent R R' := by
  refine areNaturallyEquivalent_funTensor ?_
  have e := areNaturallyEquivalentOver_whiskerRight_comp h
    (evaluation (𝟙 (FunTensor p' q : SSet.{1}))) (evaluation_comp _)
  simp only [evaluation, Category.id_comp, ← MonoidalClosed.uncurry_pre_app] at e
  rw [evaluation, evaluation, hR, hR']
  exact e

/-- **Every pair of algebras has a universal arrow to the two restrictions through the tagged
unions**: invertible at the plain cubes, and at the marked slices, after their equivalence `c`
with the split marked slices, an invertible edge followed by the value of an arrow from an algebra
extended from the split unions, whose values are those at the unions without tags. -/
theorem exists_isUniversalArrow_restrictionPair (h : d ≤ n)
    (C : SymmetricMonoidalInfinityCategory.{1}) (κ : Cardinal.{0})
    (hC : SymmetricMonoidalInfinityCategory.IsTensorPresentable κ C)
    {rn : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1})}
    {rd : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1})}
    (hn : IsRestrictionAlong (cubeFamilies.proj n) (markedDiskOp.proj d n) C.proj
      (plainCubes d n) rn)
    (hd : IsRestrictionAlong (cubeFamilies.proj d) (markedDiskOp.proj d n) C.proj
      (markedSlices h) rd)
    {rF : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) ⟶
      (FunTensor (taggedProj d n) C.proj : SSet.{1})}
    (hrF : rF ≫ (FunTensor (taggedProj d n) C.proj).ι =
      (FunTensor (markedDiskOp.proj d n) C.proj).ι ≫ (MonoidalClosed.pre (forgetTags d n)).app _)
    {sp : (FunTensor (taggedProj d n) C.proj : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1})}
    (hsp : sp ≫ (FunTensor (cubeFamilies.proj.{1} d) C.proj).ι =
      (FunTensor (taggedProj d n) C.proj).ι ≫
        (MonoidalClosed.pre (splitMarked h ≫ (taggedSplitPart d n).ι)).app _) :
    ∃ (c : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) ⊗ Δ[1] ⟶
        (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}))
      (c₀ : ι₀ ≫ c = rd) (c₁ : ι₁ ≫ c = rF ≫ sp), IsInvertibleTransformation c ∧
      ∀ x : ((FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1}) ⊗
        (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}) : SSet.{1}) _⦋0⦌,
      ∃ (y : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) _⦋0⦌)
        (e : Edge x ((lift rn rd).app _ y))
        (x' : (FunTensor (taggedProj d n) C.proj : SSet.{1}) _⦋0⦌) (e₂ : Edge x' (rF.app _ y))
        (i : Edge ((snd _ _ : _ ⊗ (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}) ⟶ _).app
          _ x) (sp.app _ x')),
        IsExtendedFrom (taggedProj d n) IsSplitFamily C.proj ((homVertexEquiv _ _).symm x'.1) ∧
        (∀ X : TaggedFam d n, (valueEdge e₂ (OperadicNerve.vertex X)).edge =
          ((homVertexEquiv _ _).symm x'.1).app _ (OperadicNerve.edge (familyToUntagged X))) ∧
        IsUniversalArrow (lift rn rd) e ∧ IsInvertibleEdge (e.map (fst _ _)) ∧
        IsInvertibleEdge i ∧
        HomotopyCategory.homMk (e.map (snd _ _)).toTruncated ≫
            HomotopyCategory.homMk (MapEdge.component c c₀ c₁ y).toTruncated =
          HomotopyCategory.homMk i.toTruncated ≫
            HomotopyCategory.homMk (e₂.map sp).toTruncated := by
  have hq : InfinityCat.IsSymmetricMonoidal C.proj := C.isSymmetricMonoidal
  have := hq.isCoCartesianFibration.1
  have : Quasicategory C.total := quasicategory_of_innerFibration C.proj
  let P : SSet.{1} := (FunTensor (splitPartProj d n) C.proj : SSet.{1})
  let An : SSet.{1} := (FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1})
  let Ad : SSet.{1} := (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1})
  let res : (FunTensor (taggedProj d n) C.proj : SSet.{1}) ⟶ P :=
    Subcomplex.lift _ (range_pre_le_funTensor (isSymMonFunctor_fullSubcomplex_o_ι
      (isSymmetricMonoidal_taggedProj d n).isCoCartesianFibration
      exists_isCoCartesianEdge_isSplitFamily) C.proj)
  have hres : res ≫ (FunTensor (splitPartProj d n) C.proj).ι =
      (FunTensor (taggedProj d n) C.proj).ι ≫
        (MonoidalClosed.pre (taggedSplitPart d n).ι).app _ := Subcomplex.lift_ι _ _
  let R : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) ⟶ P := rF ≫ res
  have hR : R ≫ (FunTensor (splitPartProj d n) C.proj).ι =
      (FunTensor (markedDiskOp.proj d n) C.proj).ι ≫
        (MonoidalClosed.pre ((taggedSplitPart d n).ι ≫ forgetTags d n)).app _ := by
    simp only [R, Category.assoc, hres, reassoc_of% hrF, MonoidalClosed.pre_map, NatTrans.comp_app]
  let Rn : P ⟶ An :=
    Subcomplex.lift _ (range_pre_le_funTensor (isSymMonFunctor_splitPlain h) C.proj)
  let Rd : P ⟶ Ad :=
    Subcomplex.lift _ (range_pre_le_funTensor (isSymMonFunctor_splitMarked h) C.proj)
  obtain rfl : sp = res ≫ Rd := by
    rw [← cancel_mono (FunTensor (cubeFamilies.proj.{1} d) C.proj).ι, hsp]
    simp only [Rd, Category.assoc, Subcomplex.lift_ι, reassoc_of% hres, MonoidalClosed.pre_map,
      NatTrans.comp_app]
  have hP : IsEquivalence (lift Rn Rd) :=
    isEquivalence_restrictionPair_splitPart h hq (Subcomplex.lift_ι _ _) (Subcomplex.lift_ι _ _)
  have := hP.1
  have := hP.2.1
  obtain ⟨cn, cn₀, cn₁, hcn⟩ : AreNaturallyEquivalent (R ≫ Rn) rn :=
    (areNaturallyEquivalent_restriction
      (areNaturallyEquivalentOver_splitPlain_forgetTags h) hn (by
        simp only [Rn, Category.assoc, Subcomplex.lift_ι, reassoc_of% hR, MonoidalClosed.pre_map,
          NatTrans.comp_app])).symm
  obtain ⟨c, c₀, c₁, hc⟩ : AreNaturallyEquivalent rd (rF ≫ res ≫ Rd) :=
    areNaturallyEquivalent_restriction
      (areNaturallyEquivalentOver_splitMarked_forgetTags h) hd (by
        simp only [Rd, Category.assoc, Subcomplex.lift_ι, reassoc_of% hrF, reassoc_of% hres,
          MonoidalClosed.pre_map, NatTrans.comp_app])
  refine ⟨c, c₀, c₁, hc, fun x => ?_⟩
  obtain ⟨c', c'₀, c'₁, hc'c, hc'⟩ := MapEdge.exists_cls_comp_eq_id c c₀ c₁ hc
  -- the comparison of the two pairs of restrictions
  let T : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) ⊗ Δ[1] ⟶ An ⊗ Ad := lift cn c'
  have hT₀ : ι₀ ≫ T = R ≫ lift Rn Rd := by
    rw [comp_lift, comp_lift, cn₀, c'₀]
    simp only [R, Category.assoc]
  have hT₁ : ι₁ ≫ T = lift rn rd := by rw [comp_lift, cn₁, c'₁]
  have hT : IsInvertibleTransformation T := fun k =>
    isInvertibleEdge_of_edge_eq (by rw [comp_lift]; rfl) (isInvertibleEdge_tensor (hcn k) (hc' k))
  obtain ⟨a, g, hg⟩ : ∃ (a : P _⦋0⦌) (g : Edge x ((lift Rn Rd).app _ a)), IsInvertibleEdge g := by
    obtain ⟨-, -, I, -, hI⟩ := id hP
    obtain ⟨T, hT₀, hT₁, hT⟩ := hI.symm
    exact ⟨I.app _ x, Edge.mk (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ T))
      ((δ_one_component _ _).trans (by rw [hT₀]; rfl))
      ((δ_zero_component _ _).trans (by rw [hT₁]; rfl)), isInvertibleEdge_of_edge_eq
        (f := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ T))) rfl (hT x)⟩
  obtain ⟨x', y, e₀, hx', -, hdata, hev, he₀⟩ := exists_isUniversalArrow_splitPart hq
    (isGoodShapes_isSmallContractibleShape hq hC.2.2.2)
    (fun hK k => exists_isColimitCylinder_underlying hq hC.2.2.1.1 hK k)
    (fun z hz => isSmallContractibleShape_splitUnions z hz)
    exists_lift_hasCofinalCylinder_taggedProj hR a
  obtain ⟨i₀, e₂, e₀', hi₀, he₂, he₀', ⟨s⟩⟩ := hdata res rF hres hrF
  let L := lift Rn Rd
  obtain ⟨ê, hê⟩ := TwoCells.exists_homMk_eq (E := (An ⊗ Ad : SSet.{1}))
    (x := x) (y := (R ≫ L).app _ y) (HomotopyCategory.homMk g.toTruncated ≫
    HomotopyCategory.homMk (e₀.map L).toTruncated)
  have hêu : IsUniversalArrow (R ≫ L) ê :=
    (he₀.map_of_isEquivalence hP).comp_left hg hê.symm
  let η : Edge ((R ≫ L).app _ y) ((lift rn rd).app _ y) := MapEdge.component T hT₀ hT₁ y
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := (An ⊗ Ad : SSet.{1}))
    (x := x) (y := (lift rn rd).app _ y)
    (HomotopyCategory.homMk ê.toTruncated ≫ HomotopyCategory.homMk η.toTruncated)
  have heu : IsUniversalArrow (lift rn rd) e :=
    hêu.of_isInvertibleTransformation hT₀ hT₁ hT (η := η) rfl he.symm
  let Pn := mapHomotopyCategory ((truncation 2).map (fst An Ad))
  let Pd := mapHomotopyCategory ((truncation 2).map (snd An Ad))
  obtain ⟨i, hi⟩ := TwoCells.exists_homMk_eq (E := Ad) (x := (snd An Ad).app _ x)
    (y := (res ≫ Rd).app _ x')
    (Pd.map (HomotopyCategory.homMk g.toTruncated) ≫
      HomotopyCategory.homMk (i₀.map Rd).toTruncated)
  have hg' := (isInvertibleEdge_iff_isIso_class _).1 hg
  refine ⟨y, e, x', e₂, i, hx', he₂, heu, ?_, ?_, ?_⟩
  · refine (isInvertibleEdge_iff_isIso_class _).2 ?_
    have h₀ : IsInvertibleEdge (e₀.map Rn) := by
      refine isInvertibleEdge_funTensor_of_forall _ fun c => ?_
      have hRn : Rn ≫ (FunTensor (cubeFamilies.proj.{1} n) C.proj).ι =
          (FunTensor (splitPartProj d n) C.proj).ι ≫
            (MonoidalClosed.pre (splitPlain h)).app _ := Subcomplex.lift_ι _ _
      have h' := congrArg MonoidalClosed.uncurry hRn
      rw [MonoidalClosed.uncurry_natural_left, InfinityCat.SectionKan.uncurry_pre] at h'
      refine (congrArg C.total.IsInvertibleEdge ?_).mpr
        (hev ((splitPlain h).app _ c) fun j c' => ?_)
      · refine (congrArg (fun φ : (cubeFamilies.{1} n : SSet.{1}) ⊗ P ⟶ C.total =>
          φ.app _ ((cubeFamilies.{1} n : SSet.{1}).σ 0 c, e₀.edge)) h').trans ?_
        exact congrArg (fun z => (evalFun (splitPartProj d n) C.proj).app _ (z, e₀.edge))
          (σ_naturality_apply (splitPlain h) 0 c)
      · let a : CubePairs d n :=
          ((OperadicNerve.family ((cubesAsNerve n).hom.app _ c)).2 j, (emptyCubeObj d).obj)
        change ((kindsEquiv a).symm c').1 = false
        rcases hβ : (kindsEquiv a).symm c' with ⟨_ | _, k⟩
        · rfl
        · exact (k : Fin 0).elim0
    have i₁ := (isInvertibleEdge_iff_isIso_class _).1 h₀
    have i₂ : IsIso (Pn.map (HomotopyCategory.homMk η.toTruncated)) :=
      @Functor.map_isIso _ _ _ _ _ _ Pn _
        ((MapEdge.isInvertibleTransformation_iff T hT₀ hT₁).1 hT y)
    change IsIso (Pn.map (HomotopyCategory.homMk e.toTruncated))
    exact (congrArg IsIso ((congrArg Pn.map he).trans (Functor.map_comp Pn _ _))).mpr
      (@IsIso.comp_isIso _ _ _ _ _ _ _ ((congrArg IsIso
        ((congrArg Pn.map hê).trans (Functor.map_comp Pn _ _))).mpr
          (@IsIso.comp_isIso _ _ _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ Pn _ hg') i₁)) i₂)
  · refine (isInvertibleEdge_iff_isIso_class _).2 ?_
    exact hi.symm ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ Pd _ hg')
      ((isInvertibleEdge_iff_isIso_class _).1 (hi₀.map Rd))
  · obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff c' c (fst _ _ ≫ rF ≫ res ≫ Rd)
      c'₀ c'₁ c₀ c₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).1
        (hc'c.trans (MapEdge.cls_fst _ _ _).symm)
    obtain ⟨t⟩ := MapEdge.nonempty_compStruct_component (a₀ := c'₀) (a₁ := c'₁) (b₀ := c₀)
      (b₁ := c₁) (c₀ := ι₀_fst_assoc _ _) (c₁ := ι₁_fst_assoc _ _) h₂ h₀ h₁ y
    have hcc : HomotopyCategory.homMk (MapEdge.component c' c'₀ c'₁ y).toTruncated ≫
        HomotopyCategory.homMk (MapEdge.component c c₀ c₁ y).toTruncated = 𝟙 _ :=
      (Truncated.HomotopyCategory.homMk_comp_homMk t.toTruncated).trans
        ((congrArg (fun E => HomotopyCategory.homMk (Edge.toTruncated E))
          (MapEdge.component_fst _ _ _ _)).trans (Truncated.HomotopyCategory.homMk_id _))
    have hη : Pd.map (HomotopyCategory.homMk η.toTruncated) =
        HomotopyCategory.homMk (MapEdge.component c' c'₀ c'₁ y).toTruncated :=
      congrArg (fun E => HomotopyCategory.homMk (Edge.toTruncated E))
        (Edge.ext (e := η.map (snd An Ad)) (e' := MapEdge.component c' c'₀ c'₁ y)
          ((SSet.yonedaEquiv_comp (lift (SSet.const y) (𝟙 Δ[1]) ≫ T) (snd An Ad)).symm.trans
            (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
              (congrArg (lift (SSet.const y) (𝟙 Δ[1]) ≫ ·) (lift_snd cn c'))))))
    have h₀₂ : HomotopyCategory.homMk (e₀.map Rd).toTruncated =
        HomotopyCategory.homMk (i₀.map Rd).toTruncated ≫
          HomotopyCategory.homMk (e₂.map (res ≫ Rd)).toTruncated :=
      (congrArg (fun E => HomotopyCategory.homMk (Edge.toTruncated E))
        (Edge.ext (e := e₀.map Rd) (e' := e₀'.map Rd) (congrArg (Rd.app _) he₀'.symm))).trans
        (Truncated.HomotopyCategory.homMk_comp_homMk (s.map Rd).toTruncated).symm
    refine (congrArg (· ≫ _) ((congrArg Pd.map he).trans (Functor.map_comp Pd _ _))).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((congrArg (· ≫ _) hη).trans hcc)).trans
        ((Category.comp_id _).trans ?_)))
    refine ((congrArg Pd.map hê).trans (Functor.map_comp Pd _ _)).trans ?_
    refine (congrArg (_ ≫ ·) h₀₂).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact congrArg (· ≫ _) hi.symm

end FieldTheoryResults.DefectTriple

end
