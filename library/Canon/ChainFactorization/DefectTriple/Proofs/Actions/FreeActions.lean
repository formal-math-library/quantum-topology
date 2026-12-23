/-
Free actions of functors extended from the disks and, on tagged unions, from the split ones.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Actions.FreeFeeding
import Canon.ChainFactorization.DefectTriple.Proofs.Actions.RestrictionComponents
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.AbsorptionEdges
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.SplitPairs
import Canon.Lemmas.InfinityCat.LinearAdjoint.ActionSpan
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Tube.FamilyTransformations

/-!
# Free actions of extended functors

A functor extended from the disks, with values on tagged unions extended from the split ones,
inverts the absorptions of a collar by the tube, so the action it restricts to is free on the
split marked cube; the marked slice of one cube in the split unions is that cube up to renumbering.

See more: Ayala, Francis and Tanaka, *Factorization homology of stratified spaces*,
Proposition 4.8.

## Main results

* `FieldTheoryResults.DefectTriple.exists_edge_splitCubeFamily`
* `FieldTheoryResults.DefectTriple.IsExtendedFrom.isUniversalArrow_colours_of_splitMarked`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.OperadicNerve ChainFactorization FactorizationHomology
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ}

/-- The marked slice of one cube, in tagged unions, is the split cube: an invertible edge over
the identity of one point. -/
theorem exists_edge_splitCubeFamily (h : d < n) :
    ∃ j : Edge (vertex (splitCubeFamily (d := d) (n := n))) ((taggedPieces d n).app _
        ((taggedSplitPart d n).ι.app _ ((splitMarked h.le).app _ (oneCube.{1} d).1))),
      InfinityCat.IsInvertibleEdge j ∧
        (defectProj d n).app _ j.edge = NFin.σ 0 (NFin.pt 1) := by
  let a : CubePairs d n := ((emptyCubeObj n).obj, ULift.up 1)
  let e₀ : Fin 1 ≃ Σ β, Fin (kindObj a β).card :=
    { toFun := fun _ => ⟨true, (0 : Fin 1)⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun ⟨β, c⟩ => by
        cases β
        · exact c.elim0
        · exact congrArg (Sigma.mk true) (Subsingleton.elim (α := Fin 1) _ _) }
  let i : (⟨⟨1, fun _ => true⟩, fun _ => true⟩ : TaggedCubes d n) ≅ pairUnion a :=
    TaggedCubes.renumber (e₀.trans (kindsEquiv a))
      (fun c => marked_kindsEquiv a true (0 : Fin 1)) fun _ => rfl
  let I : splitCubeFamily (d := d) (n := n) ≅
      Fam.ofFn _ _ fun _ : Fin 1 => (TaggedCubes.toPieces d n).obj (pairUnion a) :=
    familyIsoOfMembers FormalUnion.injective_map fun _ => (TaggedCubes.toPieces d n).mapIso i
  have hv : (taggedPieces d n).app _
      ((taggedSplitPart d n).ι.app _ ((splitMarked h.le).app _ (oneCube.{1} d).1)) =
        vertex (Fam.ofFn _ _ fun _ : Fin 1 => (TaggedCubes.toPieces d n).obj (pairUnion a)) := by
    change (taggedPieces d n).app _ ((splitUnionMap h.le).app _ ((rightPairMap
      (U' := CubeObj.points d) CubeObj.continuous_comp CubeObj.continuous_comp
      (emptyCubeObj n)).app _ ((cubesAsNerve d).hom.app _ (oneCube.{1} d).1))) = _
    rw [cubesAsNerve_hom_app_oneCube]
    exact CoherentNerve.vertex_ext rfl
  refine ⟨Edge.mk (edge I.hom) (δ_one_edge _) ((δ_zero_edge _).trans hv.symm),
    isInvertibleEdge_of_edge_eq (f := Edge.mk' (edge I.hom)) rfl (isInvertibleEdge_edge_iso I), ?_⟩
  refine (proj_app_edge_of_index I.hom rfl fun _ => rfl).trans ?_
  exact (nerve.σ_zero_nerveEquiv_symm (FinPtd.of.{1} 1)).symm

variable {V : SSet.{1}} {q : V ⟶ NFin.{1}}
  {Λ : nerve ModuleFamily.{1} ⟶
    OperadicNerve (HalfCubes.points 0) (HalfCubes.continuous_comp (d := 0))}
  {P : nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} d : SSet.{1}) ⟶ defectNerve d n}
  {EP : (FunTensor (defectProj d n) q : SSet.{1}) ⟶
    (FunBitensor moduleEnvelope (cubeFamilies.proj.{1} d) q : SSet.{1})}

/-- **Actions of extended functors are free on the split marked cube.** -/
theorem isUniversalArrow_colours_of_splitMarked (h : d < n) (hq : InfinityCat.IsSymmetricMonoidal q)
    (hΛ : Λ ≫ HalfIntervals.toClasses = nerveMap HalfIntervals.intervalClasses)
    (hPeq : P = (Λ ⊗ₘ (cubesAsNerve d).hom) ≫
      (intervalCubes d).nerveProd (hE := HalfCubes.continuous_comp (d := d)) ≫
        operadicNerveMap (hC' := FormalUnion.continuous_comp DefectPiece.continuous_comp)
          (keepsDisjoint_collarUnions h) (continuous_collarUnions_map h))
    (hP : P ≫ defectProj d n = smashProj moduleEnvelope.{1} (cubeFamilies.proj.{1} d))
    (hEP : EP ≫ (FunBitensor moduleEnvelope (cubeFamilies.proj.{1} d) q).ι =
      (FunTensor (defectProj d n) q).ι ≫ (MonoidalClosed.pre P).app V)
    (f : (FunTensor (defectProj d n) q : SSet.{1}) _⦋0⦌)
    (hf : IsExtendedFrom (defectProj d n) (piecesPart DefectPiece.IsDisk) q
      ((homVertexEquiv _ _).symm f.1))
    (hfT : IsExtendedFrom (taggedProj d n) IsSplitFamily q
      (taggedPieces d n ≫ (homVertexEquiv _ _).symm f.1))
    {x : ((FunTensor (cubeFamilies.proj.{1} d) q : SSet.{1}) ⊗
      (FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) q : SSet.{1}) : SSet.{1}) _⦋0⦌}
    (u : Edge x ((lift (restrictToModuleColour (cubeFamilies.proj.{1} d) q)
      (restrictToAlgebraFamilies (cubeFamilies.proj.{1} d) q)).app _ (EP.app _ f)))
    (hu : InfinityCat.IsInvertibleEdge (u.map (snd _ _)))
    (m : Edge ((taggedPieces d n).app _
        ((taggedSplitPart d n).ι.app _ ((splitMarked h.le).app _ (oneCube.{1} d).1)))
      (P.app (op ⦋0⦌) (nerveEquiv.symm ModuleFamily.module.{1}, (oneCube.{1} d).1)))
    (i : Edge ((objectAtCube d q).app _ x.1)
      (((homVertexEquiv _ _).symm f.1).app _ ((taggedPieces d n).app _
        ((taggedSplitPart d n).ι.app _ ((splitMarked h.le).app _ (oneCube.{1} d).1)))))
    (hm : (defectProj d n).app _ m.edge = NFin.σ 0 (NFin.pt 1))
    (hi : InfinityCat.IsInvertibleEdge i)
    (e : HomotopyCategory.homMk ((objectComponentAtCube u).ofEq rfl
        (actionAtCube_restrict hEP f _)).toTruncated =
      HomotopyCategory.homMk i.toTruncated ≫
        HomotopyCategory.homMk (m.map ((homVertexEquiv _ _).symm f.1)).toTruncated) :
    IsUniversalArrow (lift (restrictToModuleColour (cubeFamilies.proj.{1} d) q)
      (restrictToAlgebraFamilies (cubeFamilies.proj.{1} d) q)) u := by
  have := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hD := (isSymmetricMonoidal_defectProj d n).isCoCartesianFibration
  have : InnerFibration (defectProj d n) := hD.1
  have : Quasicategory (defectNerve d n) :=
    inferInstanceAs (Quasicategory (OperadicNerve _ _))
  let F := (homVertexEquiv (defectNerve d n) V).symm f.1
  obtain ⟨j, hj, hjq⟩ := exists_edge_splitCubeFamily (n := n) h
  have hjF : IsIso (HomotopyCategory.homMk (j.map F).toTruncated) :=
    (isInvertibleEdge_iff_isIso_class _).1 (hj.map F)
  obtain ⟨i', hi'⟩ := TwoCells.exists_homMk_eq (E := V)
    (HomotopyCategory.homMk i.toTruncated ≫ inv (HomotopyCategory.homMk (j.map F).toTruncated))
  have hi'i : InfinityCat.IsInvertibleEdge i' := by
    refine (isInvertibleEdge_iff_isIso_class _).2 ?_
    rw [hi']
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class _).1 hi)
      IsIso.inv_isIso
  obtain ⟨m₁, hm₁, ⟨s⟩⟩ := exists_compStruct_over (q := defectProj d n) j m
    (h := (Edge.id (NFin.pt.{1} 1)).ofEq
      (((j.map (defectProj d n)).src_eq.symm.trans (congrArg (NFin.δ 1) hjq)).trans
        (Edge.id (NFin.pt.{1} 1)).src_eq).symm
      (((m.map (defectProj d n)).tgt_eq.symm.trans (congrArg (NFin.δ 0) hm)).trans
        (Edge.id (NFin.pt.{1} 1)).tgt_eq).symm)
    (Edge.CompStruct.mk (Edge.CompStruct.idComp (Edge.id (NFin.pt.{1} 1))).simplex
      ((Edge.CompStruct.idComp _).d₂.trans hjq.symm) ((Edge.CompStruct.idComp _).d₀.trans hm.symm)
      (Edge.CompStruct.idComp _).d₁)
  have hk : HomotopyCategory.homMk i'.toTruncated ≫
      HomotopyCategory.homMk (m₁.map F).toTruncated =
        HomotopyCategory.homMk ((objectComponentAtCube u).ofEq rfl
          (actionAtCube_restrict hEP f _)).toTruncated := by
    rw [e, hi', ← HomotopyCategory.homMk_comp_homMk (s.map F).toTruncated, Category.assoc]
    exact congrArg (_ ≫ ·) (IsIso.inv_hom_id_assoc _ _)
  obtain ⟨k⟩ := (TwoCells.nonempty_compStruct_iff i' ((m₁.map F).ofEq rfl
    (actionAtCube_app_restriction hEP f ModuleFamily.module).symm) (objectComponentAtCube u)).2
    (homMk_comp_congr hk rfl rfl rfl)
  exact isUniversalArrow_colours_of_splitCube hq hΛ hPeq hP hEP f
    (fun w ρ hw => IsExtendedFrom.isEquivalenceEdge_app_collarToTube hq hf hfT w ρ hw)
    u hu i' hi'i m₁ hm₁ k

end FieldTheoryResults.DefectTriple

end
