/-
The comparison keeps free objects, from a recognition of free actions.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Actions.FreeComparison
import Canon.ChainFactorization.DefectTriple.Proofs.Actions.RestrictionComponents
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.Comparison
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.PairArrows
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.UntaggingPlain
import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.BifunctorUniqueness
import Canon.ChainFactorization.DefectTriple.Proofs.Actions.ActionsDetection
import Canon.Lemmas.InfinityCat.LinearAdjoint.ActionSpan
import Canon.Lemmas.FieldTheoryResults.DefectTriple.ColourPairs

/-!
# The comparison keeps free objects

A free algebra on disks with a marked subspace comes, by forgetting the tags, from an algebra
`x'` on tagged unions extended from the split ones, and the comparison to actions inverts that
passage.  So the free object goes to a free pair as soon as every functor extended from the disks
with values on tagged unions extended from the split ones gives a free action on the split marked
cube (Ayala, Francis and Tanaka, *Factorization homology of stratified spaces*, Proposition 4.8).

## Main results

* `FieldTheoryResults.DefectTriple.exists_isUniversalArrow_comparison`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet Limits
  InfinityCat InfinityCat.OperadicNerve FactorizationHomology ChainFactorization
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat.MapEdge (component)

noncomputable section

namespace FieldTheoryResults.DefectTriple

attribute [local instance] indexQuasicategory

variable {d n : ℕ}

variable (d n) in
/-- The tags of a tagged union are forgotten along a transformation over pointed finite sets
which is constant after forgetting them and constant at the untagged unions. -/
theorem exists_untagging :
    ∃ u : taggedNerve d n ⊗ Δ[1] ⟶ taggedNerve d n, ι₀ ≫ u = 𝟙 _ ∧
      ι₁ ≫ u = forgetTags d n ≫ withoutTags d n ∧
      u ≫ taggedProj d n = fst _ _ ≫ taggedProj d n ∧
      u ≫ forgetTags d n = fst _ _ ≫ forgetTags d n ∧
      withoutTags d n ▷ Δ[1] ≫ u = fst _ _ ≫ withoutTags d n ∧
      ∀ v : (taggedNerve d n) _⦋0⦌, u.app _ ((taggedNerve d n).σ 0 v, stdSimplex.objMk₁ 1) =
        edge (familyToUntagged (family v)) := by
  obtain ⟨adj, hadj, h₁, hu⟩ := exists_adjunction_forgetTags d n
  refine ⟨adj.unit, adj.ι₀_unit, adj.ι₁_unit, hadj.2.2.1, h₁, ?_, fun v => ?_⟩
  · rw [hu]
    exact whisker_unit_withoutTags
  · rw [hu]
    refine (CoherentNerve.transformation_app_edge _ _ _).trans ?_
    rfl

/-- The component of a transformation is its value at the degenerate edge and the arrow. -/
theorem app_component {K X : SSet.{1}} (b : K ⊗ Δ[1] ⟶ X) (k : K _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b) =
      b.app (op ⦋1⦌) (K.σ 0 k, stdSimplex.objMk₁ 1) := by
  refine (SSet.yonedaEquiv_comp _ _).trans (congrArg (b.app _) (Prod.ext ?_ ?_))
  · exact const_app_one (A := (Δ[1] : SSet.{1})) k (SSet.yonedaEquiv (𝟙 _))
  · exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => by fin_cases i <;> rfl)))


/-- Equal edges have equal sources. -/
theorem src_eq_of_edge_eq {X : SSet.{1}} {a b a' b' : X _⦋0⦌} {f : Edge a b} {g : Edge a' b'}
    (h : f.edge = g.edge) : a = a' :=
  f.src_eq.symm.trans ((congrArg (X.δ 1) h).trans g.src_eq)

/-- Equal edges have equal targets. -/
theorem tgt_eq_of_edge_eq {X : SSet.{1}} {a b a' b' : X _⦋0⦌} {f : Edge a b} {g : Edge a' b'}
    (h : f.edge = g.edge) : b = b' :=
  f.tgt_eq.symm.trans ((congrArg (X.δ 0) h).trans g.tgt_eq)

/-- Inverting an edge after naturally equivalent maps. -/
theorem isInvertibleEdge_map_of_equivalent {X Y : SSet.{1}} [Quasicategory Y] {F G : X ⟶ Y}
    (h : AreNaturallyEquivalent F G) {a b : X _⦋0⦌} (e : Edge a b)
    (he : IsInvertibleEdge (e.map G)) : IsInvertibleEdge (e.map F) := by
  obtain ⟨k, k₀, k₁, hk⟩ := h
  have hi := (MapEdge.isInvertibleTransformation_iff k k₀ k₁).1 hk
  refine (isInvertibleEdge_iff_isIso_class _).2 ?_
  have := (isInvertibleEdge_iff_isIso_class _).1 he
  have h' : IsIso (HomotopyCategory.homMk (e.map F).toTruncated ≫
      HomotopyCategory.homMk (component k k₀ k₁ b).toTruncated) :=
    (congrArg IsIso (homMk_component_square k k₀ k₁ e)).mp
      (@IsIso.comp_isIso _ _ _ _ _ _ _ (hi a) this)
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (hi b) h'

/-- **The comparison keeps free objects**, once the actions of functors extended from the disks,
with values on tagged unions extended from the split ones, are free on the split marked cube:
`hfree` is that recognition, in the homotopy category at one cube. -/
theorem exists_isUniversalArrow_comparison (h : d < n) {C : SymmetricMonoidalInfinityCategory.{1}}
    {κ : Cardinal.{0}} (hC : SymmetricMonoidalInfinityCategory.IsTensorPresentable κ C)
    {Λ : nerve ModuleFamily.{1} ⟶
      OperadicNerve (HalfCubes.points 0) (HalfCubes.continuous_comp (d := 0))}
    {P : nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} d : SSet.{1}) ⟶ defectNerve d n}
    (hΛ : Λ ≫ HalfIntervals.toClasses = nerveMap HalfIntervals.intervalClasses)
    (hPeq : P = (Λ ⊗ₘ (cubesAsNerve d).hom) ≫
      (intervalCubes d).nerveProd (hE := HalfCubes.continuous_comp (d := d)) ≫
        operadicNerveMap (keepsDisjoint_collarUnions h) (continuous_collarUnions_map h))
    (hP : P ≫ defectProj d n = smashProj moduleEnvelope.{1} (cubeFamilies.proj.{1} d))
    (J : (FunTensor (taggedProj d n) C.proj : SSet.{1}) ⟶
      (FunTensor (defectProj d n) C.proj : SSet.{1}))
    (hJ : ∀ x, IsExtendedFrom (defectProj d n) (piecesPart DefectPiece.IsDisk) C.proj
      ((homVertexEquiv _ _).symm (J.app _ x).1))
    (hJT : ∀ rT : (FunTensor (defectProj d n) C.proj : SSet.{1}) ⟶
        (FunTensor (taggedProj d n) C.proj : SSet.{1}),
      rT ≫ (FunTensor (taggedProj d n) C.proj).ι = (FunTensor (defectProj d n) C.proj).ι ≫
          (MonoidalClosed.pre (taggedPieces d n)).app _ →
      AreNaturallyEquivalent (J ≫ rT) (𝟙 _))
    {rF : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) ⟶
      (FunTensor (taggedProj d n) C.proj : SSet.{1})}
    (hrF : rF ≫ (FunTensor (taggedProj d n) C.proj).ι =
      (FunTensor (markedDiskOp.proj d n) C.proj).ι ≫ (MonoidalClosed.pre (forgetTags d n)).app _)
    {EP : (FunTensor (defectProj d n) C.proj : SSet.{1}) ⟶
      (FunBitensor moduleEnvelope (cubeFamilies.proj.{1} d) C.proj : SSet.{1})}
    (hEP : EP ≫ (FunBitensor moduleEnvelope (cubeFamilies.proj.{1} d) C.proj).ι =
      (FunTensor (defectProj d n) C.proj).ι ≫ (MonoidalClosed.pre P).app C.total)
    {rn : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1})}
    {rd : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1})}
    (hn : IsRestrictionAlong (cubeFamilies.proj n) (markedDiskOp.proj d n) C.proj
      (plainCubes d n) rn)
    (hd : IsRestrictionAlong (cubeFamilies.proj d) (markedDiskOp.proj d n) C.proj
      (markedSlices h.le) rd)
    {rP : (FunTensor (taggedProj d n) C.proj : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1})}
    (hrP : rP ≫ (FunTensor (cubeFamilies.proj.{1} n) C.proj).ι =
      (FunTensor (taggedProj d n) C.proj).ι ≫ (MonoidalClosed.pre (splitPlainCubes d n)).app _)
    (g : (FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1}) ⟶
      (FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) C.proj : SSet.{1}))
    (hA : AreNaturallyEquivalent
      (J ≫ EP ≫ restrictToAlgebraFamilies (cubeFamilies.proj.{1} d) C.proj) (rP ≫ g))
    (hfree : ∀ f : (FunTensor (defectProj d n) C.proj : SSet.{1}) _⦋0⦌,
      IsExtendedFrom (defectProj d n) (piecesPart DefectPiece.IsDisk) C.proj
        ((homVertexEquiv _ _).symm f.1) →
      IsExtendedFrom (taggedProj d n) IsSplitFamily C.proj
        (taggedPieces d n ≫ (homVertexEquiv _ _).symm f.1) →
      ∀ {x : ((FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}) ⊗
          (FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) C.proj : SSet.{1}) :
            SSet.{1}) _⦋0⦌}
        (u : Edge x ((lift (restrictToModuleColour (cubeFamilies.proj.{1} d) C.proj)
          (restrictToAlgebraFamilies (cubeFamilies.proj.{1} d) C.proj)).app _ (EP.app _ f))),
        IsInvertibleEdge (u.map (snd _ _)) →
        ∀ (m : Edge ((taggedPieces d n).app _
              ((taggedSplitPart d n).ι.app _ ((splitMarked h.le).app _ (oneCube.{1} d).1)))
            (P.app (op ⦋0⦌) (nerveEquiv.symm ModuleFamily.module.{1}, (oneCube.{1} d).1)))
          (i : Edge ((objectAtCube d C.proj).app _ x.1)
            (((homVertexEquiv _ _).symm f.1).app _ ((taggedPieces d n).app _
              ((taggedSplitPart d n).ι.app _ ((splitMarked h.le).app _ (oneCube.{1} d).1))))),
          (defectProj d n).app _ m.edge = NFin.σ 0 (NFin.pt 1) → IsInvertibleEdge i →
          HomotopyCategory.homMk ((objectComponentAtCube u).ofEq rfl
              (actionAtCube_restrict hEP f _)).toTruncated =
            HomotopyCategory.homMk i.toTruncated ≫
              HomotopyCategory.homMk (m.map ((homVertexEquiv _ _).symm f.1)).toTruncated →
          IsUniversalArrow (lift (restrictToModuleColour (cubeFamilies.proj.{1} d) C.proj)
            (restrictToAlgebraFamilies (cubeFamilies.proj.{1} d) C.proj)) u)
    (Φ : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) ⟶
      pullback (restrictToAlgebraFamilies (cubeFamilies.proj.{1} d) C.proj) g)
    (hΦ : Φ ≫ pairsForget (restrictToModuleColour _ C.proj) (restrictToAlgebraFamilies _ C.proj) g =
      CartesianMonoidalCategory.lift rn rd)
    (hω : AreNaturallyEquivalent (rF ≫ J ≫ EP) (Φ ≫ pullback.fst _ g)) (x) :
    ∃ (y : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) _⦋0⦌)
      (e : Edge x ((Φ ≫ pairsForget (restrictToModuleColour _ C.proj)
        (restrictToAlgebraFamilies _ C.proj) g).app _ y)),
      IsUniversalArrow (Φ ≫ pairsForget _ _ g) e ∧
        IsUniversalArrow (pairsForget _ _ g) (d := Φ.app _ y) e := by
  have hq : InfinityCat.IsSymmetricMonoidal C.proj := C.isSymmetricMonoidal
  have := hq
  let q₀ : C.total ⟶ nerve FinPtd.{1} := C.proj
  have hin : InnerFibration C.proj := hq.isCoCartesianFibration.1
  have : InnerFibration q₀ := hin
  have : Quasicategory C.total := quasicategory_of_innerFibration q₀
  have := quasicategory_cubeFamilies.{1} d
  have : InnerFibration (cubeFamilies.proj.{1} d) := (isCoCartesianFibration_cubeFamilies d).1
  have hD := (isSymmetricMonoidal_defectProj d n).isCoCartesianFibration
  have : InnerFibration (defectProj d n) := hD.1
  have hI := isIsofibration_restrictColours (cubeFamilies.proj.{1} d) C.proj
  have : Quasicategory (FunBitensor moduleEnvelope (cubeFamilies.proj.{1} d) C.proj : SSet.{1}) :=
    hI.1
  have : Quasicategory (FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) C.proj : SSet.{1}) :=
    SectionKan.quasicategory_fullSections _ _ _
  let fd := restrictToModuleColour (cubeFamilies.proj.{1} d) C.proj
  obtain ⟨u, u₀, u₁, huq, huf, huw, hue⟩ := exists_untagging d n
  -- the split marked slices and their inclusion in the unions without tags
  let sM : (cubeFamilies.{1} d : SSet.{1}) ⟶ taggedNerve d n :=
    splitMarked h.le ≫ (taggedSplitPart d n).ι
  have hsM : IsSymMonFunctor (cubeFamilies.proj.{1} d) (taggedProj d n) sM :=
    ⟨(Category.assoc _ _ _).trans (isSymMonFunctor_splitMarked h.le).1, fun e he =>
      (isSymMonFunctor_fullSubcomplex_o_ι (isSymmetricMonoidal_taggedProj d n).isCoCartesianFibration
        exists_isCoCartesianEdge_isSplitFamily).2 _ ((isSymMonFunctor_splitMarked h.le).2 e he)⟩
  have hsM' : IsSymMonFunctor (cubeFamilies.proj.{1} d) (taggedProj d n)
      (sM ≫ forgetTags d n ≫ withoutTags d n) :=
    isSymMonFunctor_comp hsM
      (isSymMonFunctor_comp (isSymMonFunctor_forgetTags d n) (isSymMonFunctor_withoutTags d n))
  let sp : (FunTensor (taggedProj d n) C.proj : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}) :=
    Subcomplex.lift _ (range_pre_le_funTensor hsM C.proj)
  let mk : (FunTensor (taggedProj d n) C.proj : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}) :=
    Subcomplex.lift _ (range_pre_le_funTensor hsM' C.proj)
  let τu := sM ▷ Δ[1] ≫ u
  have τ₀ : ι₀ ≫ τu = sM := by
    rw [← Category.assoc, show ι₀ ≫ sM ▷ Δ[1] = sM ≫ ι₀ from rfl, Category.assoc, u₀,
      Category.comp_id]
  have τ₁ : ι₁ ≫ τu = sM ≫ forgetTags d n ≫ withoutTags d n := by
    rw [← Category.assoc, show ι₁ ≫ sM ▷ Δ[1] = sM ≫ ι₁ from rfl, Category.assoc, u₁]
  have τq : τu ≫ taggedProj d n = fst _ _ ≫ cubeFamilies.proj.{1} d := by
    simp only [τu, Category.assoc, huq, whiskerRight_fst_assoc, hsM.1]
  obtain ⟨a, a₀, a₁, hav⟩ := exists_transformation_restriction (r₀ := sp) (r₁ := mk) τu τ₀ τ₁ τq
    (Subcomplex.lift_ι _ _) (Subcomplex.lift_ι _ _)
  have hτe : ∀ c, (component τu τ₀ τ₁ c).edge =
      u.app (op ⦋1⦌) ((taggedNerve d n).σ 0 (sM.app _ c), stdSimplex.objMk₁ 1) := fun c =>
    (app_component τu c).trans
      (congrArg (fun z => u.app (op ⦋1⦌) (z, stdSimplex.objMk₁ 1)) (σ_naturality_apply sM 0 c))
  -- untagged unions are left alone
  have ha : ∀ y, IsIso (HomotopyCategory.homMk
      (component a a₀ a₁ (rF.app _ y)).toTruncated) := fun y => by
    refine (isInvertibleEdge_iff_isIso_class _).1 (isInvertibleEdge_funTensor_of_forall _ fun c => ?_)
    rw [hav, homVertexEquiv_symm_restrict hrF, hτe]
    change C.total.IsInvertibleEdge (((homVertexEquiv _ _).symm y.1).app (op ⦋1⦌)
      ((u ≫ forgetTags d n).app (op ⦋1⦌) ((taggedNerve d n).σ 0 (sM.app _ c),
        stdSimplex.objMk₁ 1)))
    rw [huf]
    change C.total.IsInvertibleEdge ((forgetTags d n ≫ (homVertexEquiv _ _).symm y.1).app (op ⦋1⦌)
      ((taggedNerve d n).σ 0 (sM.app _ c)))
    rw [σ_naturality_apply]
    exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
  -- the values without tags are those of the comparison
  let rT : (FunTensor (defectProj d n) C.proj : SSet.{1}) ⟶
      (FunTensor (taggedProj d n) C.proj : SSet.{1}) :=
    Subcomplex.lift _ (range_pre_le_funTensor (isSymMonFunctor_taggedPieces d n) C.proj)
  have hrT : rT ≫ (FunTensor (taggedProj d n) C.proj).ι = (FunTensor (defectProj d n) C.proj).ι ≫
      (MonoidalClosed.pre (taggedPieces d n)).app _ := Subcomplex.lift_ι _ _
  obtain ⟨τ, t₀, t₁, hτ⟩ := (hJT rT hrT).symm
  let F₀ := sM ≫ (forgetTags d n ≫ withoutTags d n) ≫ taggedPieces d n
  let F₁ := moduleInclusion (cubeFamilies.{1} d : SSet.{1}) ≫ P
  have hν : AreNaturallyEquivalentOver (defectProj d n) F₀ F₁ := by
    have : Quasicategory (markedDiskOp d n) := inferInstanceAs (Quasicategory (OperadicNerve _ _))
    have h₁ := areNaturallyEquivalentOver_moduleInclusion h hΛ (hPeq ▸ hP)
    rw [← hPeq, ← markedSlices_withoutTags_taggedPieces h] at h₁
    have h₃ : AreNaturallyEquivalentOver (defectProj d n)
        (markedSlices h.le ≫ withoutTags d n ≫ taggedPieces d n) F₀ := by
      have := AreNaturallyEquivalentOver.postcomp_of_quasicategory
        (withoutTags d n ≫ taggedPieces d n)
        (by rw [Category.assoc, (isSymMonFunctor_taggedPieces d n).1,
          (isSymMonFunctor_withoutTags d n).1])
        (areNaturallyEquivalentOver_splitMarked_forgetTags (n := n) h.le)
      simpa only [F₀, sM, Category.assoc] using this
    have hD := (isSymmetricMonoidal_defectProj d n).isCoCartesianFibration
    exact CatTransfer.areNaturallyEquivalentOver_trans hD
      (CatTransfer.areNaturallyEquivalentOver_symm hD h₃)
      (CatTransfer.areNaturallyEquivalentOver_symm hD h₁)
  obtain ⟨ν, ν₀, ν₁, hνq, hνi⟩ := hν.exists_invertibleTransformation
  have hF₀ : IsSymMonFunctor (cubeFamilies.proj.{1} d) (defectProj d n) F₀ :=
    isSymMonFunctor_comp hsM (isSymMonFunctor_comp (isSymMonFunctor_comp
      (isSymMonFunctor_forgetTags d n) (isSymMonFunctor_withoutTags d n))
      (isSymMonFunctor_taggedPieces d n))
  have hνq' : ν ≫ defectProj d n = fst _ _ ≫ cubeFamilies.proj.{1} d :=
    hνq.trans (congrArg (fst _ _ ≫ ·) hF₀.1)
  have hfd : (EP ≫ fd) ≫ (FunTensor (cubeFamilies.proj.{1} d) C.proj).ι =
      (FunTensor (defectProj d n) C.proj).ι ≫ (MonoidalClosed.pre F₁).app _ := by
    simp only [F₁, fd, Category.assoc, restrictToModuleColour_ι, reassoc_of% hEP,
      MonoidalClosed.pre_map, NatTrans.comp_app]
  obtain ⟨β, β₀, β₁, hβv⟩ := exists_transformation_restriction (r₀ := rT ≫ mk) (r₁ := EP ≫ fd)
    ν ν₀ ν₁ hνq' (by
      simp only [mk, Category.assoc, Subcomplex.lift_ι, reassoc_of% hrT, F₀,
        MonoidalClosed.pre_map, NatTrans.comp_app]) hfd
  have b₁₀ : ι₀ ≫ τ ≫ mk = mk := by rw [← Category.assoc, t₀, Category.id_comp]
  have b₁₁ : ι₁ ≫ τ ≫ mk = J ≫ rT ≫ mk := by rw [← Category.assoc, t₁, Category.assoc]
  have b₂₀ : ι₀ ≫ J ▷ Δ[1] ≫ β = J ≫ rT ≫ mk := by
    rw [← Category.assoc, show ι₀ ≫ J ▷ Δ[1] = J ≫ ι₀ from rfl, Category.assoc, β₀]
  have b₂₁ : ι₁ ≫ J ▷ Δ[1] ≫ β = (J ≫ EP) ≫ fd := by
    rw [← Category.assoc, show ι₁ ≫ J ▷ Δ[1] = J ≫ ι₁ from rfl, Category.assoc, β₁,
      Category.assoc]
  obtain ⟨b, b₀, b₁, hb⟩ :=
    exists_transformation_comp (τ ≫ mk) (J ▷ Δ[1] ≫ β) b₁₀ b₁₁ b₂₀ b₂₁
  have hJβ : ∀ k, component (J ▷ Δ[1] ≫ β) b₂₀ b₂₁ k = component β β₀ β₁ (J.app _ k) := fun k =>
    Edge.ext (congrArg SSet.yonedaEquiv (by rw [lift_whiskerRight_assoc, const_comp]))
  have hτmk : ∀ k, (component (τ ≫ mk) b₁₀ b₁₁ k).edge =
      mk.app _ (component τ t₀ t₁ k).edge := fun k =>
    (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans (SSet.yonedaEquiv_comp _ _)
  have hbi : IsInvertibleTransformation b := (MapEdge.isInvertibleTransformation_iff b b₀ b₁).2
    fun k => by
      rw [← hb]
      refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
      · exact (isInvertibleEdge_iff_isIso_class _).1 (isInvertibleEdge_of_edge_eq (hτmk k)
          (((isInvertibleEdge_iff_isIso_class (component τ t₀ t₁ k)).2
            ((MapEdge.isInvertibleTransformation_iff τ t₀ t₁).1 hτ k)).map mk))
      · refine (isInvertibleEdge_iff_isIso_class _).1 (isInvertibleEdge_of_edge_eq
          (f := component β β₀ β₁ (J.app _ k)) (congrArg Edge.edge (hJβ k)).symm
          (isInvertibleEdge_funTensor_of_forall _ fun c => ?_))
        refine (congrArg C.total.IsInvertibleEdge (hβv _ c)).mpr ?_
        exact (isInvertibleEdge_iff_edge _).1
          ((isInvertibleEdge_iff_isIso_class _).2
            ((MapEdge.isInvertibleTransformation_iff ν ν₀ ν₁).1 hνi c) |>.map
              ((homVertexEquiv _ _).symm (J.app _ k).1))
  obtain ⟨c, c₀, c₁, hc, hx⟩ :=
    exists_isUniversalArrow_restrictionPair h.le C κ hC hn hd hrF (sp := sp) (Subcomplex.lift_ι _ _)
  obtain ⟨y, e, x', e₂, i, hx', he₂, he, heA, hi, hie⟩ := hx x
  let X' := (homVertexEquiv _ _).symm x'.1
  have hval : ∀ v : (taggedNerve d n) _⦋0⦌, (valueEdge e₂ v).edge =
      X'.app _ (u.app (op ⦋1⦌) ((taggedNerve d n).σ 0 v, stdSimplex.objMk₁ 1)) := fun v => by
    rw [hue, ← he₂, vertex_family]
  have he₂P : IsInvertibleEdge (e₂.map (J ≫ EP)) := by
    refine isInvertibleEdge_actions _ ?_ ?_
    · have h₁ : IsInvertibleEdge (e₂.map rP) := by
        refine isInvertibleEdge_funTensor_of_forall _ fun c => ?_
        refine (congrArg C.total.IsInvertibleEdge ?_).mpr
          (hx'.isInvertibleEdge_app_familyToUntagged (hq := hq)
            ((vertex_mem_fullSubcomplex_iff _).1 x'.2.2) (family ((splitPlainCubes d n).app _ c))
            fun _ _ => rfl)
        refine (app_evalVertex_eq_valueEdge (e₂.map rP) c).symm.trans ?_
        refine ((congrArg (fun φ : (FunTensor (taggedProj d n) C.proj : SSet.{1}) ⟶ C.total =>
          φ.app _ e₂.edge) (restrict_comp_evalVertex rP hrP c rfl)).trans
            (app_evalVertex_eq_valueEdge e₂ _)).trans ?_
        rw [← he₂, vertex_family]
      exact isInvertibleEdge_of_edge_eq rfl
        (isInvertibleEdge_map_of_equivalent hA e₂ (isInvertibleEdge_of_edge_eq rfl (h₁.map g)))
    · refine isInvertibleEdge_of_edge_eq rfl
        (isInvertibleEdge_map_of_equivalent (F := (J ≫ EP) ≫ fd) (G := mk)
          (AreNaturallyEquivalent.symm ⟨b, b₀, b₁, hbi⟩) e₂ ?_)
      refine isInvertibleEdge_funTensor_of_forall _ fun c => ?_
      refine (congrArg C.total.IsInvertibleEdge ?_).mpr (show C.total.IsInvertibleEdge
        (C.total.σ 0 (((sM ≫ forgetTags d n ≫ withoutTags d n) ≫ X').app _ c)) from
          ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩)
      refine (app_evalVertex_eq_valueEdge (e₂.map mk) c).symm.trans ?_
      refine ((congrArg (fun φ : (FunTensor (taggedProj d n) C.proj : SSet.{1}) ⟶ C.total =>
        φ.app _ e₂.edge) (restrict_comp_evalVertex mk (Subcomplex.lift_ι _ _) c rfl)).trans
          (app_evalVertex_eq_valueEdge e₂ _)).trans ?_
      rw [hval]
      refine (congrArg (X'.app (op ⦋1⦌)) ?_).trans (σ_naturality_apply X' 0 _)
      exact (congrArg (fun z => u.app (op ⦋1⦌) (z, stdSimplex.objMk₁ 1))
        (σ_naturality_apply (withoutTags d n) 0 _).symm).trans
        ((congrArg (fun φ : markedDiskOp d n ⊗ Δ[1] ⟶ taggedNerve d n => φ.app (op ⦋1⦌)
          (((markedDiskOp d n)).σ 0 _, stdSimplex.objMk₁ 1)) huw).trans
            (σ_naturality_apply (withoutTags d n) 0 _))
  refine exists_isUniversalArrow_pairs_of_factor (PT := J ≫ EP) hI a a₀ a₁ ha b b₀ b₁ hbi c c₀ c₁
    hc hΦ (by exact hω) he heA e₂ he₂P i hie fun v hvA hvB => ?_
  -- the functor extended from the disks at `x'`
  let f := J.app _ x'
  let G := (homVertexEquiv _ _).symm f.1
  have hG : IsExtendedFrom (taggedProj d n) IsSplitFamily C.proj (taggedPieces d n ≫ G) := by
    obtain ⟨b', hb', hbX, hcol⟩ := hx'
    have e' := CatTransfer.areNaturallyEquivalentOver_comp_left
      (lift (𝟙 _) (SSet.const x'))
      (areNaturallyEquivalentOver_uncurry_funTensor (hJT rT hrT).symm)
    simp only [← homVertexEquiv_symm_app_eq_lift_comp_uncurry] at e'
    refine ⟨b', hb', CatTransfer.areNaturallyEquivalentOver_trans hq.isCoCartesianFibration hbX
      ?_, hcol⟩
    have e'' : (homVertexEquiv _ _).symm ((J ≫ rT).app _ x').1 = taggedPieces d n ≫ G :=
      homVertexEquiv_symm_restrict hrT f
    rw [← e'']
    exact e'
  -- the classes at one cube
  let c₀' : (cubeFamilies.{1} d : SSet.{1}) _⦋0⦌ := (oneCube.{1} d).1
  let ev := objectAtCube d C.proj
  let Q := mapHomotopyCategory ((truncation 2).map ev)
  let K := component a a₀ a₁ x'
  let K₁ := component (τ ≫ mk) b₁₀ b₁₁ x'
  let K₂ := component (J ▷ Δ[1] ≫ β) b₂₀ b₂₁ x'
  let p := component τu τ₀ τ₁ c₀'
  let τx := component τ t₀ t₁ x'
  let Q₀ := valueEdge τx (sM.app _ c₀')
  let Q₁ := valueEdge τx ((sM ≫ forgetTags d n ≫ withoutTags d n).app _ c₀')
  let P₁ := (LocalizationExistence.pairEdge p (Edge.id x')).map (evalFun (taggedProj d n) C.proj)
  let P₂ := (LocalizationExistence.pairEdge p (Edge.id ((J ≫ rT).app _ x'))).map
    (evalFun (taggedProj d n) C.proj)
  obtain ⟨D, hD'⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk P₁.toTruncated ≫ HomotopyCategory.homMk Q₁.toTruncated)
  have hsq : HomotopyCategory.homMk Q₀.toTruncated ≫ HomotopyCategory.homMk P₂.toTruncated =
      HomotopyCategory.homMk D.toTruncated :=
    (LocalizationExistence.homMk_square _ p τx).symm.trans hD'.symm
  have eP₁ : (K.map ev).edge = P₁.edge :=
    ((app_evalVertex_eq_valueEdge K c₀').trans (hav x' c₀')).trans (app_evalFun_σ x' p.edge).symm
  have eQ₁ : (K₁.map ev).edge = Q₁.edge :=
    ((congrArg (ev.app _) (hτmk x')).trans
      (congrArg (fun φ : (FunTensor (taggedProj d n) C.proj : SSet.{1}) ⟶ C.total =>
        φ.app _ τx.edge) (restrict_comp_evalVertex mk (Subcomplex.lift_ι _ _) c₀' rfl))).trans
      (app_evalVertex_eq_valueEdge τx _)
  let N := component ν ν₀ ν₁ c₀'
  have eN : (K₂.map ev).edge = (N.map G).edge :=
    ((congrArg (ev.app _) (congrArg Edge.edge (hJβ x'))).trans
      (app_evalVertex_eq_valueEdge _ c₀')).trans (hβv f c₀')
  let mp : Edge ((taggedPieces d n).app _ (sM.app _ c₀')) (F₀.app _ c₀') :=
    p.map (taggedPieces d n)
  have eP₂ : P₂.edge = (mp.map G).edge :=
    (app_evalFun_σ ((J ≫ rT).app _ x') p.edge).trans
      (congrArg (fun φ : taggedNerve d n ⟶ C.total => φ.app _ p.edge)
        (homVertexEquiv_symm_restrict hrT f))
  -- the two paths around the square, in the values of the extension
  let D' : Edge (ev.app _ (sp.app _ x')) (ev.app _ ((J ≫ rT ≫ mk).app _ x')) :=
    D.ofEq (src_eq_of_edge_eq eP₁).symm (tgt_eq_of_edge_eq eQ₁).symm
  have hKD : HomotopyCategory.homMk (K.map ev).toTruncated ≫
      HomotopyCategory.homMk (K₁.map ev).toTruncated = HomotopyCategory.homMk D'.toTruncated :=
    homMk_comp_congr hD'.symm eP₁.symm eQ₁.symm rfl
  obtain ⟨eab, heab⟩ := TwoCells.exists_homMk_eq (E := C.total)
    (HomotopyCategory.homMk D'.toTruncated ≫ HomotopyCategory.homMk (K₂.map ev).toTruncated)
  have hv : HomotopyCategory.homMk ((v.map (fst _ _)).map ev).toTruncated =
      HomotopyCategory.homMk (i.map ev).toTruncated ≫ HomotopyCategory.homMk eab.toTruncated := by
    refine (congrArg Q.map hvB).symm.trans ((Functor.map_comp Q _ _).trans ?_)
    refine congrArg (_ ≫ ·) ((Functor.map_comp Q _ _).trans ?_)
    refine (congrArg (fun z => _ ≫ z) ((congrArg Q.map (hb x').symm).trans
      (Functor.map_comp Q _ _))).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ _) hKD).trans heab.symm
  let q₁ : Edge (ev.app _ (sp.app _ x')) (G.app _ ((taggedPieces d n).app _ (sM.app _ c₀'))) :=
    Q₀.ofEq (src_eq_of_edge_eq eP₁).symm (src_eq_of_edge_eq eP₂)
  let Dg : Edge (ev.app _ (sp.app _ x')) (G.app _ (F₀.app _ c₀')) :=
    D.ofEq (src_eq_of_edge_eq eP₁).symm (tgt_eq_of_edge_eq eP₂)
  have hF₁c : F₁.app _ c₀' =
      P.app (op ⦋0⦌) (nerveEquiv.symm ModuleFamily.module.{1}, c₀') :=
    congrArg (P.app (op ⦋0⦌)) (Prod.ext (show (SSet.const (nerveEquiv.symm
      ModuleFamily.module.{1}) : (cubeFamilies.{1} d : SSet.{1}) ⟶ nerve ModuleFamily.{1}).app
        (op ⦋0⦌) c₀' = nerveEquiv.symm ModuleFamily.module.{1} from const_app_zero _ _) rfl)
  let N' : Edge (F₀.app _ c₀') (P.app (op ⦋0⦌) (nerveEquiv.symm ModuleFamily.module.{1}, c₀')) :=
    N.ofEq rfl hF₁c
  let eabG : Edge (ev.app _ (sp.app _ x'))
      (G.app _ (P.app (op ⦋0⦌) (nerveEquiv.symm ModuleFamily.module.{1}, c₀'))) :=
    eab.ofEq rfl ((tgt_eq_of_edge_eq eN).trans (congrArg (G.app _) hF₁c))
  -- the arrow to the comparison, over the identity
  have hc₀ : (cubeFamilies.proj.{1} d).app _ c₀' = NFin.pt 1 :=
    proj_oneCube d
  have hpq : (defectProj d n).app _ mp.edge = NFin.σ 0 (NFin.pt 1) :=
    ((congrArg (fun φ : taggedNerve d n ⟶ NFin.{1} => φ.app _ p.edge)
      (isSymMonFunctor_taggedPieces d n).1).trans
    ((congrArg ((taggedProj d n).app _) (app_component τu c₀')).trans
    ((congrArg (fun φ : (cubeFamilies.{1} d : SSet.{1}) ⊗ Δ[1] ⟶ NFin.{1} =>
      φ.app (op ⦋1⦌) ((cubeFamilies.{1} d : SSet.{1}).σ 0 c₀', stdSimplex.objMk₁ 1)) τq).trans
    ((σ_naturality_apply (cubeFamilies.proj.{1} d) 0 c₀').trans (congrArg (NFin.σ 0) hc₀)))))
  have hNq : (defectProj d n).app _ N'.edge = NFin.σ 0 (NFin.pt 1) :=
    (congrArg ((defectProj d n).app _) (app_component ν c₀')).trans
    ((congrArg (fun φ : (cubeFamilies.{1} d : SSet.{1}) ⊗ Δ[1] ⟶ NFin.{1} =>
      φ.app (op ⦋1⦌) ((cubeFamilies.{1} d : SSet.{1}).σ 0 c₀', stdSimplex.objMk₁ 1)) hνq').trans
    ((σ_naturality_apply (cubeFamilies.proj.{1} d) 0 c₀').trans (congrArg (NFin.σ 0) hc₀)))
  obtain ⟨m, hmq, ⟨sm⟩⟩ := exists_compStruct_over (q := defectProj d n) mp N'
    (h := (Edge.id (NFin.pt.{1} 1)).ofEq (src_eq_of_edge_eq (f := mp.map (defectProj d n))
      (g := Edge.id (NFin.pt.{1} 1)) hpq).symm (tgt_eq_of_edge_eq (f := N'.map (defectProj d n))
      (g := Edge.id (NFin.pt.{1} 1)) hNq).symm)
    (Edge.CompStruct.mk (Edge.CompStruct.idComp (Edge.id (NFin.pt.{1} 1))).simplex
      ((Edge.CompStruct.idComp _).d₂.trans hpq.symm) ((Edge.CompStruct.idComp _).d₀.trans hNq.symm)
      (Edge.CompStruct.idComp _).d₁)
  obtain ⟨iT, hiT⟩ := TwoCells.exists_homMk_eq (E := C.total)
    (HomotopyCategory.homMk (i.map ev).toTruncated ≫ HomotopyCategory.homMk q₁.toTruncated)
  have hiTi : IsInvertibleEdge iT := by
    refine (isInvertibleEdge_iff_isIso_class _).2 ?_
    rw [hiT]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class _).1 (hi.map ev))
      ((isInvertibleEdge_iff_isIso_class _).1 (isInvertibleEdge_of_edge_eq
        (f := τx.map ((FunTensor (taggedProj d n) C.proj).ι ≫
          evalVertex C.total (sM.app _ c₀'))) (app_evalVertex_eq_valueEdge τx (sM.app _ c₀'))
        (((isInvertibleEdge_iff_isIso_class τx).2
          ((MapEdge.isInvertibleTransformation_iff τ t₀ t₁).1 hτ x')).map
            ((FunTensor (taggedProj d n) C.proj).ι ≫ evalVertex C.total (sM.app _ c₀')))))
  refine hfree f (hJ x') hG v hvA m iT hmq hiTi ?_
  have hmG : HomotopyCategory.homMk (mp.map G).toTruncated ≫
      HomotopyCategory.homMk (N'.map G).toTruncated = HomotopyCategory.homMk (m.map G).toTruncated :=
    Truncated.HomotopyCategory.homMk_comp_homMk (sm.map G).toTruncated
  have hqm : HomotopyCategory.homMk q₁.toTruncated ≫ HomotopyCategory.homMk (m.map G).toTruncated =
      HomotopyCategory.homMk eabG.toTruncated := by
    rw [← hmG, ← Category.assoc, homMk_comp_congr (f' := q₁) (g' := mp.map G) (h' := Dg) hsq rfl
      eP₂ rfl]
    exact homMk_comp_congr (f' := Dg) (g' := N'.map G) (h' := eabG) heab.symm rfl eN rfl
  refine Eq.trans ?_
    ((congrArg (· ≫ _) hiT).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hqm))).symm
  exact (homMk_comp_congr (f' := i.map ev) (g' := eabG)
    (h' := (objectComponentAtCube v).ofEq rfl (actionAtCube_restrict hEP f _)) hv.symm rfl rfl
    rfl).symm

end FieldTheoryResults.DefectTriple

end
