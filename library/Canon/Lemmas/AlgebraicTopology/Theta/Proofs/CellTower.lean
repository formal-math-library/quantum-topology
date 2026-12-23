import Canon.Lemmas.AlgebraicTopology.Theta.Multisimplex
import Canon.Lemmas.HigherCat.Proofs.SingularPullback
import Canon.Lemmas.InfinityCat.SingularKan

/-!
# The boundaries of cells in a presheaf of spaces on `Θ_n`

A presheaf of spaces `F` on Joyal's category `Θ_N` restricts along multisimplices to a strictly
globular N-uple simplicial space.  Its `k`-morphisms and their boundaries are compared with the
homotopy coherent natural transformations out of the walking `k`-cell and out of its boundary, in
the sense of `HigherCat.BaseComparison`.

## Main definitions and results

* `CategoryTheory.Theta.singularSpace F`: the N-uple simplicial space of a presheaf.
* `CategoryTheory.Theta.toWalkingCell F k h`: a `k`-morphism as a transformation.
* `CategoryTheory.Theta.baseComparison`: the comparison of the boundaries.
-/

universe u

open CategoryTheory Opposite Simplicial HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace CategoryTheory.Theta

variable {N : ℕ} (F : (Theta N)ᵒᵖ ⥤ TopCat.{u})

/-- The N-uple simplicial space of the singular complexes of the values at multisimplices. -/
noncomputable abbrev singularSpace : NUpleSimplicialSpace.{u} N :=
  (fromMultisimplex N).op ⋙ F ⋙ TopCat.toSSet

/-- It is strictly globular. -/
theorem isStrictlyGlobular_singularSpace : (singularSpace F).IsStrictlyGlobular :=
  fun l k _ _ h => congrArg (fun t : (fromMultisimplex N).obj l ⟶ (fromMultisimplex N).obj k =>
    TopCat.toSSet.map (F.map t.op)) (fromMultisimplex_map_eq N h)

/-- A `k`-morphism as a homotopy coherent natural transformation out of the walking `k`-cell. -/
noncomputable def toWalkingCell (k : ℕ) (h : k ≤ N) : TopCat.toSSet.obj (kMorphisms F k h) ⟶
    coherentNat (walkingCell.{u} N k ⋙ discrete) (singularSpace F) :=
  TopCat.toSSet.map (F.map (cellIso N k h).hom.op) ≫
    (isStrictlyGlobular_singularSpace F).toCells (cellIndex N k)

/-- Source and target correspond to the restrictions to the sides of the walking cell. -/
theorem toWalkingCell_comp_res_cellSide (k : ℕ) (h : k + 1 ≤ N) (b : Bool) :
    toWalkingCell F (k + 1) h ≫ coherentNat.res (cellSide k (cond b 1 0)) (singularSpace F) =
      TopCat.toSSet.map (F.map (cellFace N k h b).op) ≫
        toWalkingCell F k (Nat.le_of_succ_le h) := by
  have e : F.map (cellIso N (k + 1) h).hom.op ≫
      F.map ((fromMultisimplex N).map (CubeBoundary.sideIndex k (cond b 1 0))).op =
        F.map (cellFace N k h b).op ≫ F.map (cellIso N k (Nat.le_of_succ_le h)).hom.op :=
    (F.map_comp _ _).symm.trans ((congrArg (fun t => F.map (Quiver.Hom.op t))
      (map_sideIndex_cellIso b N k h)).trans
        (F.map_comp (cellFace N k h b).op (cellIso N k _).hom.op))
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((isStrictlyGlobular_singularSpace F).map_toCells _).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ (isStrictlyGlobular_singularSpace F).toCells (cellIndex N k))
    ((TopCat.toSSet.map_comp _ _).symm.trans ((congrArg TopCat.toSSet.map e).trans
      (TopCat.toSSet.map_comp _ _)))

/-- The singular complex of a point is a point. -/
theorem isIso_toSSet_punit :
    IsIso (SSet.stdSimplex.isTerminalObj₀.from (TopCat.toSSet.obj (TopCat.of PUnit.{u + 1}))) :=
  Limits.isIso_of_isTerminal (TopCat.isTerminalPUnit.isTerminalObj TopCat.toSSet _)
    SSet.stdSimplex.isTerminalObj₀ _

/-- **The boundaries of cells**: if the `k`-morphisms of `F` are the transformations out of the
walking `k`-cells, the boundaries of `k`-morphisms are those out of the boundaries of the walking
cells. -/
theorem baseComparison (hi : ∀ k h, IsWeakEquivalence (toWalkingCell F k h)) (k : ℕ) (h : k ≤ N) :
    BaseComparison (TopCat.toSSet.map (sourceTarget F k h))
      (coherentNat.res (walkingCellBoundary N k).ι (singularSpace F)) (toWalkingCell F k h) := by
  have hK : ∀ d, SSet.KanComplex ((singularSpace F).obj d) := fun d =>
    inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj _))
  induction k with
  | zero =>
    have h₁ := isIso_toSSet_punit.{u}
    have h₂ := coherentNat.isIso_of_isEmpty (singularSpace F) (isEmpty_walkingCellBoundary_zero N)
    exact ⟨Δ[0], SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.from _,
      kanComplex_stdSimplex_zero, isWeakEquivalence_of_isIso (SSet.stdSimplex.isTerminalObj₀.from
        (TopCat.toSSet.obj (TopCat.of PUnit.{u + 1}))),
      isWeakEquivalence_of_isIso _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  | succ k ih =>
    have := coherentNat.mono_whiskerRight_discrete (walkingCellBoundary.{u} N k).ι fun _ =>
      Subtype.val_injective
    have : Fibration (coherentNat.res (walkingCellBoundary N k).ι (singularSpace F)) :=
      coherentNat.fibration_precomp_of_mono _ hK
    have := coherentNat.kanComplex_of_kanComplex (F := walkingCell.{u} N k ⋙ discrete) hK
    have := coherentNat.kanComplex_of_kanComplex
      (F := (walkingCellBoundary.{u} N k).toFunctor ⋙ discrete) hK
    have w : F.map (cellFace N k h false).op ≫ sourceTarget F k (Nat.le_of_succ_le h) =
        F.map (cellFace N k h true).op ≫ sourceTarget F k (Nat.le_of_succ_le h) :=
      NatTrans.congr_app ((cellBoundarySpace N k (Nat.le_of_succ_le h)).restrict_face h) F
    have w' := (TopCat.toSSet.map_comp _ _).symm.trans
      ((congrArg TopCat.toSSet.map w).trans (TopCat.toSSet.map_comp _ _))
    have c := (ih (Nat.le_of_succ_le h)).exists_next (hi k _) w'
      (isPullback_res_sides h (singularSpace F))
      (q' := coherentNat.res (walkingCellBoundary N (k + 1)).ι (singularSpace F))
      (i' := toWalkingCell F (k + 1) h)
      (toWalkingCell_comp_res_cellSide F k h false).symm
      (toWalkingCell_comp_res_cellSide F k h true).symm
    have := isIso_singularPullback (sourceTarget F k (Nat.le_of_succ_le h))
      (sourceTarget F k (Nat.le_of_succ_le h))
    exact c.of_comp (isWeakEquivalence_of_isIso (singularPullback (sourceTarget F k _)
      (sourceTarget F k _))) (map_comp_singularPullback w rfl w')

end CategoryTheory.Theta
