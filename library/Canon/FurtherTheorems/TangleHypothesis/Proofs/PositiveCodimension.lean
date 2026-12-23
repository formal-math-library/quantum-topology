import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.Directions
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.MappingSpaces
import Canon.FurtherTheorems.TangleHypothesis.Proofs.ArrowMaps
import Canon.FurtherTheorems.TangleHypothesis.Proofs.CellAdjoints
import Canon.FurtherTheorems.TangleHypothesis.Proofs.CompleteTargets
import Canon.FurtherTheorems.TangleHypothesis.Proofs.InvertibleEdges
import Canon.FurtherTheorems.TangleHypothesis.Proofs.TailCells
import Canon.Tangle.Higher.MonoidalFunctors
import Canon.TangleGeneral.Free.Proofs.Completion.Contractible
import Canon.TangleGeneral.Free.Proofs.Segal.SegalSpace
import Canon.TangleGeneral.Values.Proofs.Bridge.Labels

/-!
# Monoidal functors out of tangles of positive codimension

Monoidal functors from the framed `k`-dimensional tangles in `ℝ^m × ℝ^k`, with `m > 0`, to a
monoidal category with adjoints form an `∞`-groupoid.  A functor together with its cells is a map
of diagrams on the product with the arrow out of a product with a walking cell in the last `k`
directions.  Its start carries no information, as the levels of the delooping with a zero before are
contractible.  At its end it is a family of cells in the delooping, parametrised by tangles.  The
tangles have adjoints, so the edges of this family in the first of the last directions are
invertible.

## Main results

* `FurtherTheorems.TangleHypothesis.isWeakEquivalence_precomp_tang_tailCell`
* `FurtherTheorems.TangleHypothesis.isEssentiallyConstant_monoidalFun_of_pos`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (toUnit snd)

noncomputable section

namespace FurtherTheorems.TangleHypothesis

open Canon TangleGeneral HigherCat HigherTangle
open Canon.MultiSimplicialSpace

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {m k : ℕ}

/-- The functors out of tangles form an `∞`-groupoid when restriction along the collapse of each
walking cell is a weak equivalence of strict maps into the injectively fibrant replacement. -/
theorem isEssentiallyConstant_monoidalFun_of_precomp
    (G : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
    (h : ∀ κ, Canon.IsWeakEquivalence (mapSpace.precomp (arrowFunctor (Tang.empty 0 m k) ◁
      Functor.whiskerLeft (CategoryTheory.Prod.snd (Fin 2) _)
        (Functor.whiskerLeft (tailIndex m k).op ((NUpleSimplicialSpace.cell.{0} k).map (toZero κ))))
          (InjectiveReplacement.obj G))) :
    HigherCat.IsEssentiallyConstant (Tang.monoidalFun m k G) := fun κ => by
  refine (Bridge.isWeakEquivalence_iff _).1 ?_
  change Canon.IsWeakEquivalence (coherentNat.precomp _ G)
  rw [Bridge.precomp_eq]
  exact canon_isWeakEquivalence_comp (canon_isWeakEquivalence_of_isIso _)
    (canon_isWeakEquivalence_comp (h κ) (canon_isWeakEquivalence_of_isIso _))

/-- The `m`-fold delooping of a monoidal category with adjoints is a target of tangles. -/
theorem isTangleTarget_of_hasAdjoints {C : NUpleSimplicialSpace.{0} (m + k)}
    (hC : IsKMonoidal m 0 C) (hA : HigherCat.HasAdjoints C) : IsTangleTarget m C where
  isNFoldSegal := hC.1.1
  kanComplex := hC.1.2.1
  satisfiesCSS i hi := hC.1.2.2.1 i ((Nat.zero_add m).symm ▸ hi)
  admitsAdjoints j _ hjN := (Nat.eq_zero_or_pos j).elim
    (fun h => AdmitsAdjoints.of_eq_zero_or_lt C (Or.inl h)) fun h => hA j h hjN

variable (C : NUpleSimplicialSpace.{0} (m + k)) (x : C.Obj)

/-- The injectively fibrant replacement of a delooping with its unit. -/
abbrev replacement : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  InjectiveReplacement.obj (pointedDiagram C x)

/-- The delooping maps to the end of the replacement. -/
def toReplacement : C ⟶ Prod.sectR (1 : Fin 2) _ ⋙ replacement C x :=
  (targetIso _).hom ≫ Functor.whiskerLeft (Prod.sectR (1 : Fin 2) _)
    (InjectiveReplacement.unit (pointedDiagram C x))

/-- It does so by a weak equivalence at each level. -/
theorem isLevelwiseWeakEquivalence_toReplacement :
    IsLevelwiseWeakEquivalence (toReplacement C x) := fun d =>
  canon_isWeakEquivalence_comp (canon_isWeakEquivalence_of_isIso ((targetIso _).hom.app d))
    (isLevelwiseWeakEquivalence_unit (pointedDiagram C x) (1, d))

variable {C}

/-- The replacement is injectively fibrant. -/
theorem isInjectivelyFibrant_replacement (hC : ∀ d, SSet.KanComplex (C.obj d)) :
    IsInjectivelyFibrant (replacement C x) :=
  isInjectivelyFibrant_injectiveReplacement fun ⟨i, d⟩ => by
    fin_cases i
    · exact inferInstanceAs (SSet.KanComplex (𝟙_ SSet.{0}))
    · exact hC d

/-- The start of the replacement is contractible. -/
theorem isWeakEquivalence_toUnit_replacement_zero (d : (Fin (m + k) → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence (toUnit ((replacement C x).obj ((0 : Fin 2), d))) :=
  (canon_isWeakEquivalence_comp_iff_right
    (isLevelwiseWeakEquivalence_unit (pointedDiagram C x) (0, d))).1
      (canon_isWeakEquivalence_of_isIso (𝟙 (𝟙_ SSet.{0})))

/-- The end of the replacement of a delooping with its unit. -/
abbrev replacementEnd : MultiSimplicialSpace.{0} (m + k) :=
  Prod.sectR (1 : Fin 2) _ ⋙ replacement C x

variable (hT : IsTangleTarget m C)

include hT

/-- The end of the replacement is injectively fibrant. -/
theorem isInjectivelyFibrant_replacementEnd : IsInjectivelyFibrant (replacementEnd x) :=
  isInjectivelyFibrant_sectR (isInjectivelyFibrant_replacement x fun d => hT.kanComplex d.unop) 1

/-- The end of the replacement is a Segal space in each direction. -/
theorem isNUpleSegalSpace_replacementEnd : (replacementEnd x).IsNUpleSegalSpace :=
  isNUpleSegalSpace_of_levelwise (Bridge.canon_isNFoldSegalSpace hT.isNFoldSegal fun d =>
    hT.kanComplex d.unop).toIsNUpleSegalSpace (isLevelwiseWeakEquivalence_toReplacement C x)
      (kanComplex_obj (isInjectivelyFibrant_replacementEnd x hT))

/-- The end of the replacement is complete in the last directions. -/
theorem isCompleteSegalSpace_direction_replacementEnd (i : Fin k) (l : MultiSimplex (m + k)) :
    ((replacementEnd x).direction (Fin.natAdd m i) l).IsCompleteSegalSpace :=
  have hC := isCompleteSegalSpace_direction_of_isTangleTarget hT i l
  (isCompleteSegalSpace_iff_of_levelwise
    (isLevelwiseWeakEquivalence_direction (isLevelwiseWeakEquivalence_toReplacement C x) _ l)
      hC.isKan fun _ => kanComplex_obj (isInjectivelyFibrant_replacementEnd x hT) _).1 hC

omit hT

/-- The end of the replacement of a delooping is contractible where one of the first indices
vanishes. -/
theorem isWeakEquivalence_toUnit_replacementEnd (hC : IsKMonoidal m 0 C) (l : MultiSimplex (m + k))
    {j : Fin (m + k)} (hj : (j : ℕ) < m) (hl : l j = ⦋0⦌) :
    Canon.IsWeakEquivalence (toUnit ((replacementEnd x).obj (op l))) :=
  (canon_isWeakEquivalence_comp_iff_right
    (isLevelwiseWeakEquivalence_toReplacement C x (op l))).1
      ((Bridge.isWeakEquivalence_iff _).2
        (Free.isWeakEquivalence_toUnit_of_zero hC.1.1 hC.2 (Nat.le_add_right m k) l hj hl))

/-- **Collapse of cells between functors out of tangles**, at the end of the delooping, in positive
codimension. -/
theorem isWeakEquivalence_precomp_tang_tailCell {N : ℕ} {C : NUpleSimplicialSpace.{0} (m + (N + 1))}
    (hm : 0 < m) (hC : IsKMonoidal m 0 C) (hA : HigherCat.HasAdjoints C) (x : C.Obj)
    (κ : MultiSimplex (N + 1)) :
    Canon.IsWeakEquivalence (mapSpace.precomp (Tang 0 m (N + 1) ◁
      Functor.whiskerLeft (tailIndex m (N + 1)).op
        ((NUpleSimplicialSpace.cell.{0} (N + 1)).map (toZero κ))) (replacementEnd x)) := by
  have hT := isTangleTarget_of_hasAdjoints hC hA
  have hZ := isInjectivelyFibrant_replacementEnd x hT
  have hS := isNUpleSegalSpace_replacementEnd x hT
  refine (isWeakEquivalence_precomp_whiskerLeft_iff (t := Continuous.tangToDiagram m (N + 1))
    (fun l => (Bridge.isWeakEquivalence_iff _).2 (Continuous.isWeakEquivalence_tangToDiagram l))
    hZ _).2 ?_
  have hC' := fun (i : Fin (N + 1)) =>
    HigherFusion.Condensation.isCompleteSegalSpace_direction_exponential hZ
      (isCompleteSegalSpace_direction_replacementEnd x hT i)
  have hL := Bridge.canon_isNFoldSegalSpace (Segal.isNFoldSegal_diagram m (N + 1))
    (Segal.kanComplex_diagram _)
  refine isWeakEquivalence_precomp_tailCell hZ (fun i => hC' i _) (fun l hl f => ?_) κ
  have hm' : 0 < ((Fin.natAdd m 0 : Fin (m + (N + 1))) : ℕ) := by simpa using hm
  refine isInvertibleEdge_expAlong hm' hZ hS.isSegal
    (fun l j hj => isWeakEquivalence_toUnit_replacementEnd x hC l (by simpa [Fin.lt_def] using hj))
    (isCompleteSegalSpace_direction_replacementEnd x hT 0) (hC' 0)
    (fun l hl => (canon_bijective_mapπ₀ (hL.essentiallyConstant _ l hl)).2)
    (fun W => hasAdjointCells_map_diagram hm' (by simp) (isInjectivelyFibrant_diagramExp W hZ))
    l hl f

/-- Restriction along the product of a contractible diagram and a map in the last directions is a
weak equivalence into a diagram that is contractible where the first indices vanish. -/
theorem isWeakEquivalence_precomp_tail_of_contractible {X Z : MultiSimplicialSpace.{0} (m + k)}
    (hX : ∀ l, Canon.IsWeakEquivalence (toUnit (X.obj l))) (hZ : IsInjectivelyFibrant Z)
    (h : ∀ l : MultiSimplex k, Canon.IsWeakEquivalence
      (toUnit (Z.obj (op ((MultiSimplex.innerIncl (zeroIndex m)).obj l)))))
    {W W' : MultiSimplicialSpace.{0} k} (c : W ⟶ W') :
    Canon.IsWeakEquivalence (mapSpace.precomp
      (X ◁ Functor.whiskerLeft (tailIndex m k).op c) Z) := by
  refine (isWeakEquivalence_precomp_whiskerLeft_iff (t := toUnit X) hX hZ _).2 ?_
  rw [← canon_isWeakEquivalence_comp_iff_right (isWeakEquivalence_precomp_hom (λ_ _) Z),
    ← precomp_comp, leftUnitor_naturality, precomp_comp,
    canon_isWeakEquivalence_comp_iff_left (isWeakEquivalence_precomp_hom (λ_ _) Z)]
  let adj := (tailAdjunction m k).op.whiskerLeft SSet.{0}
  have hi : ∀ W, Canon.IsWeakEquivalence (mapSpace.adjointIso adj W Z).hom := fun _ =>
    canon_isWeakEquivalence_of_isIso _
  rw [← canon_isWeakEquivalence_comp_iff_right (hi W'), ← precomp_adjointIso adj c Z]
  exact canon_isWeakEquivalence_comp (Values.isWeakEquivalence_precomp_of_contractible
    (isInjectivelyFibrant_innerPart hZ) (fun l => h l.unop) c) (hi W)

/-- A simplicial space with no directions is essentially constant. -/
theorem isEssentiallyConstant_of_isEmpty (V : NUpleSimplicialSpace.{0} 0) :
    HigherCat.IsEssentiallyConstant V := fun κ => by
  obtain rfl : κ = zeroIndex 0 := Subsingleton.elim _ _
  rw [show toZero (zeroIndex 0) = 𝟙 _ from funext fun i => i.elim0, op_id, V.map_id]
  exact isWeakEquivalence_id _

/-- **Monoidal functors out of tangles of positive codimension form an `∞`-groupoid.** -/
theorem isEssentiallyConstant_monoidalFun_of_pos {C : NUpleSimplicialSpace.{0} (m + k)}
    (hm : 0 < m) (hC : IsKMonoidal m 0 C) (hA : HigherCat.HasAdjoints C) (x : C.Obj) :
    HigherCat.IsEssentiallyConstant (Tang.monoidalFun m k (pointedDiagram C x)) := by
  cases k with
  | zero => exact isEssentiallyConstant_of_isEmpty _
  | succ N =>
    have hT := isTangleTarget_of_hasAdjoints hC hA
    have hR := isInjectivelyFibrant_replacement x fun d => hT.kanComplex d.unop
    have hZ := isInjectivelyFibrant_replacementEnd x hT
    refine isEssentiallyConstant_monoidalFun_of_precomp _ fun κ => ?_
    refine isWeakEquivalence_precomp_whiskerLeft_snd _ _ hR
      (Values.isWeakEquivalence_precomp_of_contractible (isInjectivelyFibrant_sectR hR 0)
        (isWeakEquivalence_toUnit_replacement_zero x) _)
      (isWeakEquivalence_precomp_tail_of_contractible (fun l => ?_) hZ
        (fun l => isWeakEquivalence_toUnit_replacementEnd x hC _ (j := Fin.castAdd _ ⟨0, hm⟩) hm
          (innerIncl_obj_castAdd _ _ _)) _)
      ((isWeakEquivalence_precomp_whiskerLeft_iff
        (t := (targetIso (Tang.empty 0 m (N + 1))).hom)
        (fun l => canon_isWeakEquivalence_of_isIso _) hZ _).1
          (isWeakEquivalence_precomp_tang_tailCell hm hC hA x κ))
    exact (Bridge.isWeakEquivalence_iff _).2 (HigherBord.IntN.isWeakEquivalence_toUnit _ l)

end FurtherTheorems.TangleHypothesis
