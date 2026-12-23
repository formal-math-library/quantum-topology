/-
Extended functors invert the absorption of a collar by a marked cube.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.CollarBesideTube
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.DiskSliceColimit
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.SingleMemberEdges
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.TaggedDefect
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceTriangle

/-!
# The absorption of a collar by a marked cube

Let a functor on unions of pieces be extended by colimits from the unions of disks, its values on
the unions of tagged cubes from the split ones.  Over a union of split pieces the disks are split,
so there it is the colimit over the split disks, as it is over a union of cubes.  Hence it inverts
a morphism from the collar and a split marked cube into one marked cube that is a weak
equivalence on the spaces of maps out of unions of split disks.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Proposition 4.8.

## Main results

* `FieldTheoryResults.DefectTriple.fullSlice_isDisk_eq_isSplitDisk`: over split pieces the disks are split.
* `FieldTheoryResults.DefectTriple.IsExtendedFrom.hasSectionColimit_isSplitDisk_taggedPieces`: over unions
  of cubes the split disks suffice.
* `FieldTheoryResults.DefectTriple.IsExtendedFrom.isEquivalenceEdge_app_of_split`: the edge is inverted.
* `FieldTheoryResults.DefectTriple.IsExtendedFrom.isEquivalenceEdge_app_collarBesideSplit`: the collar and
  the split cube in the marked cube.
* `FieldTheoryResults.DefectTriple.IsExtendedFrom.isEquivalenceEdge_app_collarToTube`: the same in the
  tube.
-/

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.OperadicNerve
open InfinityCat.Rectification FactorizationHomology ChainFactorization
open FactorizationHomology.Bridge (HasSectionColimit)
open SSet.overVertex (fullSlice)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ} {V : SSet.{1}} {q : V ⟶ NFin.{1}}

/-- A disk in a split piece is a split disk. -/
theorem isSplitDisk_of_hom {a b : DefectPiece d n} (f : a ⟶ b) (hb : b.split = true)
    (ha : DefectPiece.IsDisk a) : DefectPiece.IsSplitDisk a := by
  obtain ⟨m, s, ⟨φ⟩⟩ := ha
  obtain rfl : s = true := (DefectPiece.split_of_hom (φ.inv ≫ f) hb).1
  exact ⟨m, ⟨φ⟩⟩

/-- The property of the single objects is that of their unions. -/
theorem singleProp_piecesPart (P : DefectPiece d n → Prop) :
    singleProp (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp)
      (FormalUnion.points (DefectPiece.points d n)) FormalUnion.injective_map (piecesPart P) =
        HasAtoms P :=
  funext fun _ => propext ⟨fun hv => hv (0 : Fin 1), fun hv _ => hv⟩

/-- **Over a union of split pieces the disks are split.** -/
theorem fullSlice_isDisk_eq_isSplitDisk {S : DefectUnion d n} (hS : ∀ c, (S.atom c).split = true) :
    fullSlice (unionVertex S) (HasAtoms DefectPiece.IsDisk) =
      fullSlice (unionVertex S) (HasAtoms DefectPiece.IsSplitDisk) := by
  refine Subfunctor.ext (funext fun m => Set.ext fun σ => ?_)
  refine forall_congr' fun i => ⟨fun h t => ?_, fun h t => (h t).isDisk⟩
  let w := (SSet.overVertex _).map (SimplexCategory.const ⦋0⦌ m.unop i).op σ
  obtain ⟨f⟩ := nonempty_hom_of_overVertex w
  exact isSplitDisk_of_hom (f.1 t).2 (hS _) (h t)

/-- **Where the values on unions of tagged cubes are extended from the split ones, the split disks
over them suffice.** -/
theorem IsExtendedFrom.hasSectionColimit_isSplitDisk_taggedPieces
    (hq : InfinityCat.IsSymmetricMonoidal q) {F : defectNerve d n ⟶ V}
    (hT : IsExtendedFrom (taggedProj d n) IsSplitFamily q (taggedPieces d n ≫ F))
    {b : defectNerve d n ⟶ elements q}
    (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = defectProj d n)
    (hbF : AreNaturallyEquivalentOver q (b ≫ elementsToTotal q) F)
    (w : (taggedNerve d n) _⦋0⦌) (hw : ¬ IsSplitFamily w) :
    HasSectionColimit (piecesPart DefectPiece.IsSplitDisk) b hb ((taggedPieces d n).app _ w) := by
  have : Quasicategory (taggedNerve d n) :=
    inferInstanceAs (Quasicategory (OperadicNerve _ _))
  have : Quasicategory (defectNerve d n) :=
    inferInstanceAs (Quasicategory (OperadicNerve _ _))
  have : InnerFibration (show V ⟶ nerve FinPtd.{1} from q) := hq.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{1} from q)
  obtain ⟨b', hb', hbF', hcol⟩ := hT
  have hjb : ((taggedPieces d n ≫ b) ≫ elementsToRelativeNerve q) ≫
      relativeNerveBase (straighten q) = taggedProj d n :=
    (congrArg (· ≫ _) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (taggedPieces d n ≫ ·) hb).trans (operadicNerveMap_comp_proj _ _)))
  have hP : ∀ v, IsSplitFamily v →
      piecesPart DefectPiece.IsSplitDisk ((taggedPieces d n).app _ v) :=
    fun v => (isSplitFamily_iff_piecesPart v).1
  have hh := isHomEquivalence_taggedPieces d n
  refine (hasSectionColimit_comp_of_isCofinal (taggedPieces d n) hP hq b hb hjb w
    (isCofinal_partSliceMap hP (fun a c _ _ => hh a c) (fun a _ => hh a w) fun v hv => ?_)).1
      ((hasSectionColimit_iff_of_equivalent hq hb' hjb ?_ w).1 (hcol w hw))
  · let ⟨u, _, hs, _, _, _, e, he⟩ := exists_taggedPieces_edge v fun j c => (hv j c).isDisk
    exact ⟨u, e, hs hv, he⟩
  · rw [Category.assoc]
    exact hbF'.trans_of_nerve (hbF.precomp_of_quasicategory (taggedPieces d n)).symm_of_nerve

/-- **A functor extended from the disks, on tagged cubes from the split ones, inverts a morphism
from split pieces to cubes that is an equivalence out of the split disks.** -/
theorem IsExtendedFrom.isEquivalenceEdge_app_of_split (hq : InfinityCat.IsSymmetricMonoidal q)
    {F : defectNerve d n ⟶ V}
    (hF : IsExtendedFrom (defectProj d n) (piecesPart DefectPiece.IsDisk) q F)
    (hT : IsExtendedFrom (taggedProj d n) IsSplitFamily q (taggedPieces d n ≫ F))
    {S : DefectUnion d n} (hS : ∀ c, (S.atom c).split = true) {T : TaggedCubes d n}
    (u : S ⟶ (TaggedCubes.toPieces d n).obj T)
    (hu : ∀ a, DefectUnion.All DefectPiece.IsSplitDisk a →
      Canon.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom
        (⟨fun f => f ≫ u, (FormalUnion.continuous_comp DefectPiece.continuous_comp a _ _).comp
          (continuous_id.prodMk continuous_const)⟩ :
          C(a ⟶ S, a ⟶ (TaggedCubes.toPieces d n).obj T))))) :
    IsEquivalenceEdge_o (Edge.mk' (F.app _
      (singleEdge (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp)
        (FormalUnion.points (DefectPiece.points d n)) FormalUnion.injective_map u))) := by
  obtain ⟨b, hb, hbF, hcol⟩ := hF
  have hπ := (isSymmetricMonoidal_defectProj d n).isCoCartesianFibration
  have hl := exists_isCoCartesianEdge_piecesPart (d := d) (n := n)
    (P := DefectPiece.IsSplitDisk) fun a b h ha => ha.of_iso h
  refine isEquivalenceEdge_app_single_of_hasSectionColimit _ FormalUnion.injective_map hq hπ hl
    hb hbF (DefectUnion.All DefectPiece.IsSplitDisk) (fun v hv => hv (0 : Fin 1))
    (fun v hv _ => hv) u (fun h₀ => ?_) (fun h₁ => ?_) hu
  · refine (hasSectionColimit_single_iff_of_fullSlice_eq _ FormalUnion.injective_map hq hπ
      (exists_isCoCartesianEdge_piecesPart fun a b h ha => ha.of_iso h) hl
      (fun a ha j c => (ha j c).isDisk) b hb _ ?_).2 (hcol _ fun h => h₀ fun j c => ?_)
    · rw [singleProp_piecesPart, singleProp_piecesPart]
      exact fullSlice_isDisk_eq_isSplitDisk hS
    · exact isSplitDisk_of_hom (𝟙 _) (hS c) (h j c)
  · let X : Fam (TaggedCubes.points d n) TaggedCubes.continuous_comp := ⟨1, fun _ => T⟩
    have e : (taggedPieces d n).app _ (OperadicNerve.vertex X) =
        singleVertex (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp)
          (FormalUnion.points (DefectPiece.points d n)) FormalUnion.injective_map
          ((TaggedCubes.toPieces d n).obj T) :=
      CoherentNerve.vertex_ext rfl
    rw [← e] at h₁ ⊢
    exact IsExtendedFrom.hasSectionColimit_isSplitDisk_taggedPieces hq hT hb hbF _
      fun hw => h₁ ((isSplitFamily_iff_piecesPart _).1 hw)

variable {h : d < n}

/-- The pieces of the collar and the split cube are split. -/
theorem split_collarAndCube (c : Fin 2) : ((collarAndCube h).atom c).split = true := by
  fin_cases c <;> rfl

/-- The tagged union of one marked cube that is not split. -/
abbrev taggedMarkedOne (d n : ℕ) : TaggedCubes d n :=
  (TaggedCubes.untagged d n).obj (markedOne d n)

/-- **The absorption of a collar by a marked cube is inverted.** -/
theorem IsExtendedFrom.isEquivalenceEdge_app_collarBesideSplit
    (hq : InfinityCat.IsSymmetricMonoidal q) {F : defectNerve d n ⟶ V}
    (hF : IsExtendedFrom (defectProj d n) (piecesPart DefectPiece.IsDisk) q F)
    (hT : IsExtendedFrom (taggedProj d n) IsSplitFamily q (taggedPieces d n ≫ F))
    (m : collarAndCube h ⟶ onePiece (DefectPiece.cube d n true false))
    {c : DefectPiece.collarPiece h ⟶ DefectPiece.cube d n true false}
    (hm : inclCollar h ≫ m = onePieceHom c)
    (hc : ∀ M : MarkedCubes d n, (∀ i, M.marked i = false) → ∃ E : ContinuousMap.HomotopyEquiv
        (splitCubes M ⟶ onePiece (DefectPiece.collarPiece h))
        (splitCubes M ⟶ onePiece (DefectPiece.cube d n true false)),
      ∀ f, E.toFun f = f ≫ onePieceHom c) :
    IsEquivalenceEdge_o (Edge.mk' (F.app _
      (singleEdge (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp)
        (FormalUnion.points (DefectPiece.points d n)) FormalUnion.injective_map m))) :=
  hF.isEquivalenceEdge_app_of_split hq hT split_collarAndCube (T := taggedMarkedOne d n) m
    (isWeakEquivalence_comp_of_inclCollar m hm hc)

/-- A functor on families inverts a morphism of single objects when it inverts a second one and
the composite. -/
theorem isEquivalenceEdge_app_single_of_comp {C : Type 1} [Category.{0} C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} (U : C ⥤ Type)
    (hinj : ∀ {X Y : C} (f : X ⟶ Y), Function.Injective (U.map f)) [Quasicategory V]
    (F : OperadicNerve U hC ⟶ V) {x₀ x₁ x₂ : C} (u : x₀ ⟶ x₁) (v : x₁ ⟶ x₂)
    (hv : IsEquivalenceEdge_o (Edge.mk' (F.app _ (singleEdge (hC := hC) U hinj v))))
    (huv : IsEquivalenceEdge_o (Edge.mk' (F.app _ (singleEdge (hC := hC) U hinj (u ≫ v))))) :
    IsEquivalenceEdge_o (Edge.mk' (F.app _ (singleEdge (hC := hC) U hinj u))) := by
  let G := CoherentNerve.ofNerve (Objects hC) ≫ singleFamily (hC := hC) U hinj ≫ F
  let W := ComposableArrows.mk₂ (C := Objects hC) (X₀ := x₀) (X₁ := x₁) (X₂ := x₂) u v
  have face : ∀ (j : Fin 3) (y : ComposableArrows (Objects hC) 1) (_ : (nerve _).δ j W = y),
      V.δ j (G.app (op ⦋2⦌) W) = G.app (op ⦋1⦌) y := fun j y hy =>
    (NatTrans.naturality_apply G (SimplexCategory.δ j).op W).symm.trans (congrArg (G.app _) hy)
  have h₀ := face 0 (ComposableArrows.mk₁ (C := Objects hC) (X₀ := x₁) (X₁ := x₂) v)
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have h₁ := face 1 (ComposableArrows.mk₁ (C := Objects hC) (X₀ := x₀) (X₁ := x₂) (u ≫ v))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have h₂ := face 2 (ComposableArrows.mk₁ (C := Objects hC) (X₀ := x₀) (X₁ := x₁) u)
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  exact (congrArg (fun z => IsEquivalenceEdge_o (Edge.mk' z)) h₂).mp
    ((Canon.isEquivalenceEdge_triangle _
      ((congrArg (fun z => IsEquivalenceEdge_o (Edge.mk' z)) h₀).mpr hv)).2
        ((congrArg (fun z => IsEquivalenceEdge_o (Edge.mk' z)) h₁).mpr huv))

/-- **The absorption of a collar by the tube is inverted.** -/
theorem IsExtendedFrom.isEquivalenceEdge_app_collarToTube
    (hq : InfinityCat.IsSymmetricMonoidal q) {F : defectNerve d n ⟶ V}
    (hF : IsExtendedFrom (defectProj d n) (piecesPart DefectPiece.IsDisk) q F)
    (hT : IsExtendedFrom (taggedProj d n) IsSplitFamily q (taggedPieces d n ≫ F))
    (u : collarAndCube h ⟶ onePiece (tubePiece h)) (ρ : AtomMap d false true)
    (hu : inclCollar h ≫ u = onePieceHom (atomHom h false true ρ)) :
    IsEquivalenceEdge_o (Edge.mk' (F.app _
      (singleEdge (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp)
        (FormalUnion.points (DefectPiece.points d n)) FormalUnion.injective_map u))) := by
  have : InnerFibration (show V ⟶ nerve FinPtd.{1} from q) := hq.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{1} from q)
  refine isEquivalenceEdge_app_single_of_comp _ FormalUnion.injective_map F u
    (onePieceHom (tubeToCube h)) ?_ (hF.isEquivalenceEdge_app_collarBesideSplit hq hT _
      (c := atomHom h false true ρ ≫ tubeToCube h) ?_ (exists_homotopyEquiv_comp_collarToTube h ρ))
  · refine hF.isEquivalenceEdge_app_single _ FormalUnion.injective_map hq
      (isSymmetricMonoidal_defectProj d n).isCoCartesianFibration
      (exists_isCoCartesianEdge_piecesPart fun a b h ha => ha.of_iso h)
      (DefectUnion.All DefectPiece.IsDisk) (fun v hv => hv (0 : Fin 1)) (fun v hv _ => hv) _
      fun a _ => ?_
    obtain ⟨E, hE⟩ := exists_homotopyEquiv_comp_tubeToCube h a
    rw [← show E.toFun = ⟨fun f => f ≫ onePieceHom (tubeToCube h),
      (FormalUnion.continuous_comp DefectPiece.continuous_comp a _ _).comp
        (continuous_id.prodMk continuous_const)⟩ from ContinuousMap.ext hE]
    exact Canon.IsWeakEquivalence.toSSet_map (X := TopCat.of (a ⟶ onePiece (tubePiece h)))
      (Y := TopCat.of (a ⟶ onePiece (DefectPiece.cube d n true false))) E
  · rw [← Category.assoc, hu, onePieceHom_comp]

end FieldTheoryResults.DefectTriple

end
