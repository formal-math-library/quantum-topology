/-
Symmetric monoidal functors on the split unions are pairs of algebras over little cubes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.CoherentNerve
import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.Bridge.Proofs.InfinityCat.FunctorModule.Basic
import Canon.Bridge.Proofs.InfinityCat.SingularHomotopyEquiv
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.PartExtension
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.TaggedNerve
import Canon.ChainFactorization.DefectTriple.Proofs.CubePartRestriction
import Canon.HomologyTheories.Proofs.Currying.Invertible
import Canon.Lemmas.ChainFactorization.CubeMonoidalMaps
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.OperadicNerveKan
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Biproduct.MemberIso
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Biproduct.PairsNerve

/-!
# The split part is the biproduct of plain cubes and marked slices

Families of split unions are equivalent to families of pairs of a union of `n`-cubes and a union
of `d`-cubes.  So restriction along the plain and the marked insertion is an equivalence from
symmetric monoidal functors on the split part to pairs of algebras over little cubes, and after
forgetting the tags the insertions are the plain cubes and the marked slices.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Theorem 2.15;
Lurie, *Higher algebra*, 2.2.4.9.

## Main results

* `FieldTheoryResults.DefectTriple.isEquivalence_toSplitPart`
* `FieldTheoryResults.DefectTriple.isEquivalence_restrictionPair_splitPart`
* `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_splitPlain_forgetTags`,
  `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_splitMarked_forgetTags`
-/

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology ChainFactorization MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FieldTheoryResults.DefectTriple

attribute [local instance] indexQuasicategory

variable {d n : ℕ}

variable (d n) in
/-- The part of unions of tagged pieces on the families of split unions. -/
abbrev taggedSplitPart : (taggedNerve d n).Subcomplex :=
  (taggedNerve d n).fullSubcomplex_o IsSplitFamily

variable (d n) in
/-- The map of the split part to pointed finite sets. -/
abbrev splitPartProj : (taggedSplitPart d n : SSet.{1}) ⟶ NFin.{1} :=
  (taggedSplitPart d n).ι ≫ taggedProj d n

variable (d n) in
/-- The operadic nerve of pairs of unions of cubes. -/
abbrev cubePairsNerve : SSet.{1} :=
  OperadicNerve (pairPoints (CubeObj.points n) (CubeObj.points d))
    (continuous_pairComp CubeObj.continuous_comp CubeObj.continuous_comp)

variable (d n) in
/-- Its map to pointed finite sets. -/
abbrev cubePairsProj : cubePairsNerve d n ⟶ NFin.{1} :=
  pairsProj (U := CubeObj.points n) (U' := CubeObj.points d) CubeObj.continuous_comp
    CubeObj.continuous_comp

variable (h : d ≤ n)

include h in
/-- Families of pairs are coCartesian fibred over pointed finite sets. -/
theorem isCoCartesianFibration_cubePairsProj : IsCoCartesianFibration (cubePairsProj d n) := by
  refine OperadicNerve.isCoCartesianFibration_proj _ _
    ⟨((emptyCubeObj n).obj, (emptyCubeObj d).obj), ?_, fun Z => ⟨?_⟩⟩ fun a b => ?_
  · exact isEmpty_sum.2 ⟨(emptyCubeObj n).isEmpty, (emptyCubeObj d).isEmpty⟩
  · exact
      { default := (((emptyCubeObj n).unique Z.1).default, ((emptyCubeObj d).unique Z.2).default)
        uniq := fun f => Prod.ext (((emptyCubeObj n).unique Z.1).uniq f.1)
          (((emptyCubeObj d).unique Z.2).uniq f.2) }
  · obtain ⟨S, inc, hS, -⟩ := exists_union_splitUnion h Bool (fun i => bif i then b else a)
    exact ⟨S, inc false, inc true, isBinaryDisjointUnion_of_bool hS⟩

/-- Split unions of families of pairs. -/
abbrev splitUnionMap : cubePairsNerve d n ⟶ taggedNerve d n :=
  operadicNerveMap (keepsDisjoint_splitUnion h) (continuous_splitUnion_map h)

/-- Split unions of families of pairs are families of split unions. -/
theorem range_splitUnionMap_le : Subcomplex.range (splitUnionMap h) ≤ taggedSplitPart d n := by
  rintro m _ ⟨y, rfl⟩ i
  rw [← NatTrans.naturality_apply (splitUnionMap h)]
  exact fun _ => isSplit_pairUnion _

/-- Split unions of families of pairs, as a map to the split part. -/
def toSplitPart : cubePairsNerve d n ⟶ (taggedSplitPart d n : SSet.{1}) :=
  Subcomplex.lift (splitUnionMap h) (range_splitUnionMap_le h)

@[reassoc]
theorem toSplitPart_ι : toSplitPart h ≫ (taggedSplitPart d n).ι = splitUnionMap h :=
  Subcomplex.lift_ι _ _

/-- The split part is a quasicategory. -/
theorem quasicategory_splitPart : Quasicategory (taggedSplitPart d n : SSet.{1}) :=
  have : Quasicategory (taggedNerve d n) :=
    inferInstanceAs (Quasicategory (OperadicNerve _ _))
  SSet.quasicategory_fullSubcomplex (X := taggedNerve d n) IsSplitFamily

/-- Split unions of families of pairs lie over pointed finite sets. -/
theorem toSplitPart_proj : toSplitPart h ≫ splitPartProj d n = cubePairsProj d n := by
  rw [splitPartProj, toSplitPart_ι_assoc]
  exact operadicNerveMap_comp_proj _ _

/-- Split unions are a homotopy equivalence on spaces of maps of families of pairs. -/
theorem isHomEquivalence_splitUnionMap : SSet.IsHomEquivalence (splitUnionMap h) := by
  have hk : ∀ a b : Fam (pairPoints (CubeObj.points n) (CubeObj.points d))
      (continuous_pairComp CubeObj.continuous_comp CubeObj.continuous_comp),
      KanComplex (a ⟶[SSet.{0}] b) := fun a b =>
    inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (a ⟶ b))))
  have hk' : ∀ a b : Fam (TaggedCubes.points d n) TaggedCubes.continuous_comp,
      KanComplex (a ⟶[SSet.{0}] b) := fun a b =>
    inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (a ⟶ b))))
  have hc := continuous_splitUnion_map (d := d) (n := n) h
  have hF : ∀ a b : Fam (pairPoints (CubeObj.points n) (CubeObj.points d))
      (continuous_pairComp CubeObj.continuous_comp CubeObj.continuous_comp),
      Canon.IsWeakEquivalence ((familyEnrichedFunctor (hC' := TaggedCubes.continuous_comp)
        (keepsDisjoint_splitUnion h) hc).map a b) := fun a b => by
    obtain ⟨e, he⟩ := exists_homotopyEquiv_familyFunctor
      (hC' := TaggedCubes.continuous_comp) (keepsDisjoint_splitUnion h)
      (fun {a b : CubePairs d n} (f : a ⟶ b) =>
        injective_pairPoints_map (fun {a b : CubeObj n} (f : a ⟶ b) => f.1.injective_map)
          (fun {a b : CubeObj d} (f : a ⟶ b) => f.1.injective_map) f)
      (fun {a b : TaggedCubes d n} (f : a ⟶ b) => f.1.1.injective_map)
      (exists_union_splitUnion h) (exists_homotopyEquiv_splitUnion_map h) a b
    have h' := Canon.IsWeakEquivalence.toSSet_map (X := TopCat.of (a ⟶ b))
      (Y := TopCat.of (familyObj (U' := TaggedCubes.points d n)
        (hC' := TaggedCubes.continuous_comp) (splitUnion h) a ⟶
          familyObj (splitUnion h) b)) e
    rwa [show TopCat.ofHom e.toFun = TopCat.ofHom
      ⟨fun F => (familyFunctor (keepsDisjoint_splitUnion h)).map F,
        continuous_familyFunctor_map _ hc a b⟩ from TopCat.hom_ext (ContinuousMap.ext he)] at h'
  exact SSet.isHomEquivalence_of_enrichedFunctor _ hk hk' hF _ fun _ _ => rfl

/-- **Families of pairs are equivalent to families of split unions.** -/
theorem isEquivalence_toSplitPart : IsEquivalence (toSplitPart (d := d) (n := n) h) := by
  have : Quasicategory (cubePairsNerve d n) :=
    inferInstanceAs (Quasicategory (OperadicNerve _ _))
  have := quasicategory_splitPart (d := d) (n := n)
  refine isEquivalence_of_isHomEquivalence
    (SSet.IsHomEquivalence.of_comp (g := (taggedSplitPart d n).ι) ?_
      (SSet.isHomEquivalence_fullSubcomplex_ι _)) fun v => ?_
  · rw [toSplitPart_ι]
    exact isHomEquivalence_splitUnionMap h
  · have hv : IsSplitFamily v.1 := vertexProperty_of_mem v.2
    choose a i using fun j => nonempty_iso_pairUnion ((family v.1).2 j) (hv j)
    let Y : Fam (pairPoints (CubeObj.points n) (CubeObj.points d))
        (continuous_pairComp CubeObj.continuous_comp CubeObj.continuous_comp) :=
      ⟨(family v.1).1, a⟩
    let I : familyObj (hC' := TaggedCubes.continuous_comp) (splitUnion h) Y ≅ family v.1 :=
      familyIsoOfMembers (fun {a b : TaggedCubes d n} (f : a ⟶ b) => f.1.1.injective_map)
        fun j => (i j).some
    have h₁ : (taggedNerve d n).δ 1 (edge I.hom) = ((toSplitPart h).app _ (vertex Y)).1 :=
      (δ_one_edge I.hom).trans (CoherentNerve.vertex_ext rfl)
    have h₀ : (taggedNerve d n).δ 0 (edge I.hom) = v.1 :=
      (δ_zero_edge _).trans (vertex_family _)
    have hm : edge I.hom ∈ (taggedSplitPart d n).obj (op ⦋1⦌) :=
      edge_mem_fullSubcomplex_o
        ((congrArg IsSplitFamily h₁).mpr
          (vertexProperty_of_mem ((toSplitPart h).app _ (vertex Y)).2))
        ((congrArg IsSplitFamily h₀).mpr hv)
    refine ⟨vertex Y, Edge.mk ⟨edge I.hom, hm⟩ (Subtype.ext h₁) (Subtype.ext h₀), ?_⟩
    refine HomologyTheories.isInvertibleEdge_of_map (taggedSplitPart d n).ι ?_ _
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' (edge I.hom)) rfl
        (isInvertibleEdge_edge_iso I))
    refine fun z hz => ⟨⟨z, fun j => ?_⟩, rfl⟩
    obtain ⟨w, hw⟩ := hz j
    exact hw ▸ vertexProperty_of_mem w.2

/-! ### The insertions -/

/-- Plain cubes as families of split unions. -/
def splitPlain : (cubeFamilies.{1} n : SSet.{1}) ⟶ (taggedSplitPart d n : SSet.{1}) :=
  (cubesAsNerve n).hom ≫ leftPairMap (U := CubeObj.points n) CubeObj.continuous_comp
    CubeObj.continuous_comp (emptyCubeObj d) ≫ toSplitPart h

/-- Marked slices as families of split unions. -/
def splitMarked : (cubeFamilies.{1} d : SSet.{1}) ⟶ (taggedSplitPart d n : SSet.{1}) :=
  (cubesAsNerve d).hom ≫ rightPairMap (U' := CubeObj.points d) CubeObj.continuous_comp
    CubeObj.continuous_comp (emptyCubeObj n) ≫ toSplitPart h

variable {V : SSet.{1}} {q : V ⟶ NFin.{1}}

/-- **Symmetric monoidal functors on the split part are pairs of algebras over little cubes.** -/
theorem isEquivalence_restrictionPair_splitPart (hq : InfinityCat.IsSymmetricMonoidal q)
    {Rn : (FunTensor (splitPartProj d n) q : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1})}
    (hRn : Rn ≫ (FunTensor (cubeFamilies.proj.{1} n) q).ι =
      (FunTensor (splitPartProj d n) q).ι ≫ (MonoidalClosed.pre (splitPlain h)).app V)
    {Rd : (FunTensor (splitPartProj d n) q : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} d) q : SSet.{1})}
    (hRd : Rd ≫ (FunTensor (cubeFamilies.proj.{1} d) q).ι =
      (FunTensor (splitPartProj d n) q).ι ≫ (MonoidalClosed.pre (splitMarked h)).app V) :
    IsEquivalence (lift Rn Rd) := by
  have : InnerFibration q := hq.isCoCartesianFibration.1
  have : Quasicategory (cubePairsNerve d n) :=
    inferInstanceAs (Quasicategory (OperadicNerve _ _))
  have := quasicategory_splitPart (d := d) (n := n)
  have : InnerFibration (splitPartProj d n) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _
  have hu : ∀ (m : ℕ) (ι : Type) [Finite ι] (M : ι → CubeObj m),
      ∃ (S : CubeObj m) (inc : ∀ i, M i ⟶ S), IsDisjointUnion (CubeObj.points m) M S inc :=
    fun m ι _ M =>
      let ⟨S, ⟨e⟩⟩ := exists_cubeObj_equiv M
      ⟨S, _, isDisjointUnion_cubeObj M S e⟩
  -- the three stages of the restriction
  have hT := isEquivalence_toSplitPart (d := d) (n := n) h
  have hTs : IsSymMonFunctor (cubePairsProj d n) (splitPartProj d n) (toSplitPart h) :=
    isSymMonFunctor_of_isEquivalence hT (toSplitPart_proj h)
  obtain ⟨RT, hRT⟩ : ∃ R : (FunTensor (splitPartProj d n) q : SSet.{1}) ⟶
      (FunTensor (cubePairsProj d n) q : SSet.{1}), R ≫ (FunTensor _ q).ι =
        (FunTensor (splitPartProj d n) q).ι ≫ (MonoidalClosed.pre (toSplitPart h)).app V :=
    ⟨Subcomplex.lift _ (range_pre_le_funTensor hTs q), Subcomplex.lift_ι _ _⟩
  let R₁ : (FunTensor (cubePairsProj d n) q : SSet.{1}) ⟶
      (FunTensor (proj (CubeObj.points n) CubeObj.continuous_comp) q : SSet.{1}) :=
    Subcomplex.lift _ (range_pre_le_funTensor (isSymMonFunctor_leftPair (emptyCubeObj d) (hu n)) q)
  let R₂ : (FunTensor (cubePairsProj d n) q : SSet.{1}) ⟶
      (FunTensor (proj (CubeObj.points d) CubeObj.continuous_comp) q : SSet.{1}) :=
    Subcomplex.lift _
      (range_pre_le_funTensor (isSymMonFunctor_rightPair (emptyCubeObj n) (hu d)) q)
  let S : ∀ m, (FunTensor (proj (CubeObj.points m) CubeObj.continuous_comp) q : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} m) q : SSet.{1}) := fun m =>
    Subcomplex.lift _ (range_pre_le_funTensor (isSymMonFunctor_cubesAsNerve m) q)
  have hS : ∀ m, IsEquivalence (S m) := fun m => by
    have : InnerFibration (proj (CubeObj.points m) CubeObj.continuous_comp) :=
      innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _
    have := quasicategory_cubeFamilies.{1} m
    exact isEquivalence_restriction_of_isEquivalence (isCoCartesianFibration_cubeFamilies m)
      (isEquivalence_of_isIso (cubesAsNerve m).hom) (isSymMonFunctor_cubesAsNerve m).1
      (Subcomplex.lift_ι _ _)
  have hP : IsEquivalence (lift R₁ R₂) :=
    isEquivalence_restrictionPair_objectPairs (emptyCubeObj n) (emptyCubeObj d)
      (fun {a b : CubeObj n} (f : a ⟶ b) => f.1.injective_map)
      (fun {a b : CubeObj d} (f : a ⟶ b) => f.1.injective_map) (hu n) (hu d) hq
      (Subcomplex.lift_ι _ _) (Subcomplex.lift_ι _ _)
  have : Quasicategory (FunTensor (proj (CubeObj.points n) CubeObj.continuous_comp) q : SSet.{1}) :=
    (hS n).1
  have : Quasicategory (FunTensor (cubeFamilies.proj.{1} d) q : SSet.{1}) := (hS d).2.1
  have key : lift Rn Rd = ((RT ≫ lift R₁ R₂) ≫ (𝟙 _ ⊗ₘ S d)) ≫ (S n ▷ _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, whiskerRight_fst]
      refine (cancel_mono (FunTensor (cubeFamilies.proj.{1} n) q).ι).1 ?_
      simp only [hRn, S, R₁, tensorHom_fst_assoc, Category.id_comp, lift_fst_assoc,
        Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc,
        reassoc_of% hRT, splitPlain, MonoidalClosed.pre_map, NatTrans.comp_app]
    · simp only [Category.assoc, lift_snd, whiskerRight_snd]
      refine (cancel_mono (FunTensor (cubeFamilies.proj.{1} d) q).ι).1 ?_
      simp only [hRd, S, R₂, lift_snd_assoc, tensorHom_snd,
        Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc,
        reassoc_of% hRT, splitMarked, MonoidalClosed.pre_map, NatTrans.comp_app]
  rw [key]
  exact (((isEquivalence_restriction_of_isEquivalence (isCoCartesianFibration_cubePairsProj h)
    hT (toSplitPart_proj h) hRT).comp hP).comp (IsEquivalence.id_tensorHom (hS d))).comp
      (IsEquivalence.whiskerRight (hS n) _)

include h in
/-- The plain insertion is symmetric monoidal. -/
theorem isSymMonFunctor_splitPlain :
    IsSymMonFunctor (cubeFamilies.proj n) (splitPartProj d n) (splitPlain h) :=
  have := quasicategory_splitPart (d := d) (n := n)
  isSymMonFunctor_trans (isSymMonFunctor_cubesAsNerve n) (isSymMonFunctor_trans
    (isSymMonFunctor_leftPair (emptyCubeObj d) fun _ _ M =>
      let ⟨S, ⟨e⟩⟩ := exists_cubeObj_equiv M
      ⟨S, _, isDisjointUnion_cubeObj M S e⟩)
    (isSymMonFunctor_of_isEquivalence (isEquivalence_toSplitPart h) (toSplitPart_proj h)))

include h in
/-- The marked insertion is symmetric monoidal. -/
theorem isSymMonFunctor_splitMarked :
    IsSymMonFunctor (cubeFamilies.proj d) (splitPartProj d n) (splitMarked h) :=
  have := quasicategory_splitPart (d := d) (n := n)
  isSymMonFunctor_trans (isSymMonFunctor_cubesAsNerve d) (isSymMonFunctor_trans
    (isSymMonFunctor_rightPair (emptyCubeObj n) fun _ _ M =>
      let ⟨S, ⟨e⟩⟩ := exists_cubeObj_equiv M
      ⟨S, _, isDisjointUnion_cubeObj M S e⟩)
    (isSymMonFunctor_of_isEquivalence (isEquivalence_toSplitPart h) (toSplitPart_proj h)))

/-! ### Forgetting the tags -/

/-- The pieces of one mark are the union when there is no piece of the other. -/
def kindIso (β : Bool) (a : CubePairs d n) (ha : (kindObj a !β).card = 0) :
    kindObj a β ≅ (TaggedCubes.forget d n).obj (pairUnion a) :=
  have hb : Function.Bijective
      (fun c : Fin (kindObj a β).card => (⟨β, c⟩ : Σ γ, Fin (kindObj a γ).card)) :=
    ⟨fun c c' e => eq_of_heq (Sigma.mk.inj e).2, fun p => by
      obtain ⟨γ, c⟩ := p
      cases β <;> cases γ
      · exact ⟨c, rfl⟩
      · exact (Fin.cast ha c).elim0
      · exact (Fin.cast ha c).elim0
      · exact ⟨c, rfl⟩⟩
  (TaggedCubes.forget d n).mapIso (TaggedCubes.renumber
    (a := ⟨kindObj a β, fun _ => true⟩) (b := pairUnion a)
    ((Equiv.ofBijective (fun c => (⟨β, c⟩ : Σ γ, Fin (kindObj a γ).card)) hb).trans
      (kindsEquiv a))
    (fun c => marked_kindsEquiv a β c) fun _ => rfl)

/-- The isomorphism is the inclusion of the pieces. -/
theorem kindIso_hom (β : Bool) (a : CubePairs d n) (ha : (kindObj a !β).card = 0) :
    (kindIso β a ha).hom = kindIncl β a :=
  Subtype.ext <| Emb1.ext (ContinuousMap.ext fun _ => rfl) (ContinuousMap.ext fun _ => rfl)

/-- **The plain insertion followed by forgetting the tags is plain cubes.** -/
theorem areNaturallyEquivalentOver_splitPlain_forgetTags :
    AreNaturallyEquivalentOver (markedDiskOp.proj d n) (plainCubes d n)
      (splitPlain h ≫ (taggedSplitPart d n).ι ≫ forgetTags d n) := by
  let G : CubeObj n ⥤ MarkedCubes d n :=
    (leftPair (C := CubeObj n) (emptyCubeObj d) ⋙ splitUnion h) ⋙ TaggedCubes.forget d n
  let η : plainFunctor d n ≅ G :=
    NatIso.ofComponents (fun a => kindIso false (a, (emptyCubeObj d).obj) rfl) fun {a b} f =>
      ((congrArg ((plainFunctor d n).map f ≫ ·) (kindIso_hom false _ rfl)).trans
        (kindIncl_comp_splitUnion_map h
          ((leftPair (C := CubeObj n) (emptyCubeObj d)).map f) false).symm).trans
        (congrArg (· ≫ G.map f) (kindIso_hom false _ rfl)).symm
  have hG : KeepsDisjoint (CubeObj.points n) (MarkedCubes.points d n) G :=
    keepsDisjoint_comp_functor
      (keepsDisjoint_comp_functor (keepsDisjoint_leftPair (emptyCubeObj d))
        (keepsDisjoint_splitUnion h)) TaggedCubes.keepsDisjoint_forget
  have cG : ∀ a b : CubeObj n, Continuous fun f : a ⟶ b => G.map f := fun a b =>
    (TaggedCubes.continuous_forget_map _ _).comp
      ((continuous_splitUnion_map h _ _).comp (continuous_leftPair_map (emptyCubeObj d) a b))
  have e : splitPlain h ≫ (taggedSplitPart d n).ι ≫ forgetTags d n =
      (cubesAsNerve n).hom ≫ operadicNerveMap (hC' := MarkedCubes.continuous_comp) hG cG := by
    simp only [splitPlain, Category.assoc, toSplitPart_ι_assoc]
    exact congrArg ((cubesAsNerve n).hom ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ forgetTags d n) (operadicNerveMap_comp_map _ _ _ _)).trans
        (operadicNerveMap_comp_map _ _ _ _)))
  rw [e]
  exact CatTransfer.areNaturallyEquivalentOver_comp_left _
    (areNaturallyEquivalentOver_operadicNerveMap
      (fun {a b : MarkedCubes d n} (f : a ⟶ b) => f.1.injective_map)
      (keepsDisjoint_plainFunctor d n) hG (continuous_plainFunctor_map d n) cG η)

/-- **The marked insertion followed by forgetting the tags is marked slices.** -/
theorem areNaturallyEquivalentOver_splitMarked_forgetTags :
    AreNaturallyEquivalentOver (markedDiskOp.proj d n) (markedSlices h)
      (splitMarked h ≫ (taggedSplitPart d n).ι ≫ forgetTags d n) := by
  let G : CubeObj d ⥤ MarkedCubes d n :=
    (rightPair (D := CubeObj d) (emptyCubeObj n) ⋙ splitUnion h) ⋙ TaggedCubes.forget d n
  let η : sliceEmbedding h ≅ G :=
    NatIso.ofComponents (fun a => kindIso true ((emptyCubeObj n).obj, a) rfl) fun {a b} f =>
      ((congrArg ((sliceEmbedding h).map f ≫ ·) (kindIso_hom true _ rfl)).trans
        (kindIncl_comp_splitUnion_map h
          ((rightPair (D := CubeObj d) (emptyCubeObj n)).map f) true).symm).trans
        (congrArg (· ≫ G.map f) (kindIso_hom true _ rfl)).symm
  have hG : KeepsDisjoint (CubeObj.points d) (MarkedCubes.points d n) G :=
    keepsDisjoint_comp_functor
      (keepsDisjoint_comp_functor (keepsDisjoint_rightPair (emptyCubeObj n))
        (keepsDisjoint_splitUnion h)) TaggedCubes.keepsDisjoint_forget
  have cG : ∀ a b : CubeObj d, Continuous fun f : a ⟶ b => G.map f := fun a b =>
    (TaggedCubes.continuous_forget_map _ _).comp
      ((continuous_splitUnion_map h _ _).comp (continuous_rightPair_map (emptyCubeObj n) a b))
  have e : splitMarked h ≫ (taggedSplitPart d n).ι ≫ forgetTags d n =
      (cubesAsNerve d).hom ≫ operadicNerveMap (hC' := MarkedCubes.continuous_comp) hG cG := by
    simp only [splitMarked, Category.assoc, toSplitPart_ι_assoc]
    exact congrArg ((cubesAsNerve d).hom ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ forgetTags d n) (operadicNerveMap_comp_map _ _ _ _)).trans
        (operadicNerveMap_comp_map _ _ _ _)))
  rw [e]
  exact CatTransfer.areNaturallyEquivalentOver_comp_left _
    (areNaturallyEquivalentOver_operadicNerveMap
      (fun {a b : MarkedCubes d n} (f : a ⟶ b) => f.1.injective_map)
      (keepsDisjoint_sliceEmbedding h) hG (continuous_sliceEmbedding_map h) cG η)

end FieldTheoryResults.DefectTriple

end
