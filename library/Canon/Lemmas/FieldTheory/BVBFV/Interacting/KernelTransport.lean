/-
The boundary operator does not see the residual fields.
-/
import Canon.FieldTheory.BVBFV.GaugeEquivalence
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorKernel
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.DataSign
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Relabel

/-!
# The boundary operator does not see residual data

A collapsing subgraph only meets boundary variables.  On a list of composite boundary fields,
read with the gauge data `G` or with the same forms without residual fields
`G.boundaryData G.eta`, the subgraphs that may collapse, their words and the forms of their faces
correspond, and so the kernels of the boundary operator agree.

## Main definitions

* `BVBFV.inclusionJoins`: the correspondence of subgraphs.

## Main results

* `BVBFV.boundaryFaceForm_inclusionJoins`, `BVBFV.boundaryFaceConverges_inclusionJoins`
* `BVBFV.hiddenFacesVanish_boundaryData_iff`
* `BVBFV.listKernelValue_operatorKernel_inclusion`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section Cast

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {k m m' q : ℕ} (G : GaugeData n M N) (h : m' = m)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] in
/-- The places of a collapse do not see the name of the number of boundary points. -/
theorem collapsePoints_cast (y : N) (t : ℝ) (u : ConfigurationVector n k m') :
    (collapsePoints G y t (0, configurationCast n k h u)).1 = (collapsePoints G y t (0, u)).1 ∧
      (collapsePoints G y t (0, configurationCast n k h u)).2 =
        (collapsePoints G y t (0, u)).2 ∘ Fin.cast h.symm := by
  subst h
  exact ⟨rfl, rfl⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] in
/-- A product of forms at a collapse does not see the name of the number of boundary points. -/
theorem wedgeValue_collapse_cast (L : List (HomForm (ConfigurationVector n (k + 1) m)))
    (y : N) (t : ℝ) (u : ConfigurationVector n k m') (v : Fin q → EuclideanSpace ℝ (Fin n)) :
    wedgeValue
        (L.map fun a => (a.comp (configurationCast n (k + 1) h)).comp
          (collapseDeriv G y t (0, u)))
        (Fin.append (fun i => (v i, 0)) fun i => (0, relativeFrame i)) =
      wedgeValue (L.map fun a => a.comp (collapseDeriv G y t (0, configurationCast n k h u)))
        (Fin.append (fun i => (v i, 0)) fun i => (0, relativeFrame i)) := by
  subst h
  rfl

/-- Integrals over relative positions do not see the name of the number of boundary points. -/
theorem integral_relativeDomain_cast (F : ConfigurationVector n k m → ℝ) :
    ∫ u in relativeDomain m', F (configurationCast n k h u) = ∫ u in relativeDomain m, F u := by
  subst h
  rfl

/-- Integrability does not see the name of the number of boundary points. -/
theorem integrableOn_relativeDomain_cast (F : ConfigurationVector n k m → ℝ) :
    IntegrableOn (fun u => F (configurationCast n k h u)) (relativeDomain m') ↔
      IntegrableOn F (relativeDomain m) := by
  subst h
  rfl

/-- Null sets do not see the name of the number of boundary points. -/
theorem ae_relativeDomain_cast (p : ConfigurationVector n k m → Prop) :
    (∀ᵐ u ∂(volume.restrict (relativeDomain (n := n) (k' := k) m')),
        p (configurationCast n k h u)) ↔
      ∀ᵐ u ∂(volume.restrict (relativeDomain (n := n) (k' := k) m)), p u := by
  subst h
  rfl

end Cast

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} (G : GaugeData n M N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A composite field keeps its word. -/
theorem block_boundaryInclusion (x : ((G.boundaryData G.eta).variables ι).Point) :
    CompositeIndex.block? (boundaryInclusion G G.eta x).1 = CompositeIndex.block? x.1 := by
  obtain ⟨⟨_, _, r⟩ | c, α⟩ := x
  · exact (r : Empty).elim
  · rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Without residual fields every variable is a boundary variable. -/
theorem isSome_block_boundaryData (x : ((G.boundaryData G.eta).variables ι).Point) :
    (CompositeIndex.block? x.1).isSome = true := by
  obtain ⟨⟨_, _, r⟩ | c, α⟩ := x
  · exact (r : Empty).elim
  · rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A composite field keeps its degree and its form degree. -/
theorem degree_boundaryInclusion (x : ((G.boundaryData G.eta).variables ι).Point) :
    (G.variables ι).degree (boundaryInclusion G G.eta x).1 =
        ((G.boundaryData G.eta).variables ι).degree x.1 ∧
      ((boundaryInclusion G G.eta x).1.elim (fun _ => 0) fun c => c.2.2 : ℕ) =
        x.1.elim (fun _ => 0) fun c => c.2.2 := by
  obtain ⟨⟨_, _, r⟩ | c, α⟩ := x
  · exact (r : Empty).elim
  · exact ⟨rfl, rfl⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A composite field keeps its form. -/
theorem boundaryForm_boundaryInclusion (x : ((G.boundaryData G.eta).variables ι).Point) (y : N) :
    boundaryForm (G := G) (l := [boundaryInclusion G G.eta x]) 0 y =
      boundaryForm (G := G.boundaryData G.eta) (l := [x]) 0 y := by
  obtain ⟨⟨_, _, r⟩ | c, α⟩ := x
  · exact (r : Empty).elim
  · rfl

variable (S : List ((G.boundaryData G.eta).variables ι).Point)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- All positions are boundary positions. -/
theorem boundaryPositions_boundaryData :
    boundaryPositions (G.boundaryData G.eta) S = List.finRange S.length :=
  List.filter_eq_self.2 fun a _ => isSome_block_boundaryData G (S.get a)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- All positions of included fields are boundary positions. -/
theorem boundaryPositions_inclusion :
    boundaryPositions G (S.map (boundaryInclusion G G.eta)) =
      List.finRange (S.map (boundaryInclusion G G.eta)).length := by
  refine List.filter_eq_self.2 fun a _ => ?_
  simp only [List.get_eq_getElem, List.getElem_map, block_boundaryInclusion]
  exact isSome_block_boundaryData G _

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The numbers of boundary vertices agree. -/
theorem boundaryCount_inclusion :
    boundaryCount G (S.map (boundaryInclusion G G.eta)) =
      boundaryCount (G.boundaryData G.eta) S := by
  simp [boundaryCount, boundaryPositions_boundaryData, boundaryPositions_inclusion]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding vertices stand at the same positions. -/
theorem boundaryPositions_get_inclusion (b : Fin (boundaryCount (G.boundaryData G.eta) S)) :
    (boundaryPositions G (S.map (boundaryInclusion G G.eta))).get
        (Fin.cast (boundaryCount_inclusion G S).symm b) =
      Fin.cast (List.length_map _).symm ((boundaryPositions (G.boundaryData G.eta) S).get b) := by
  have e : ∀ (m : ℕ) (L : List (Fin m)) (_ : L = List.finRange m) (i : Fin L.length),
      (L.get i : ℕ) = i := by
    rintro m L rfl i
    simp
  exact Fin.ext ((e _ _ (boundaryPositions_inclusion G S) _).trans
    (e _ _ (boundaryPositions_boundaryData G S) b).symm)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The variable of a vertex of an included list. -/
theorem get_boundaryPositions_inclusion (b : Fin (boundaryCount (G.boundaryData G.eta) S)) :
    (S.map (boundaryInclusion G G.eta)).get ((boundaryPositions G
        (S.map (boundaryInclusion G G.eta))).get (Fin.cast (boundaryCount_inclusion G S).symm b)) =
      boundaryInclusion G G.eta
        (S.get ((boundaryPositions (G.boundaryData G.eta) S).get b)) := by
  rw [boundaryPositions_get_inclusion]
  simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding vertices have one word. -/
theorem blockAt_inclusion (b : Fin (boundaryCount (G.boundaryData G.eta) S)) :
    blockAt G (S.map (boundaryInclusion G G.eta)) (Fin.cast (boundaryCount_inclusion G S).symm b) =
      blockAt (G.boundaryData G.eta) S b :=
  congrArg (Option.getD · _)
    ((congrArg (fun z => CompositeIndex.block? z.1) (get_boundaryPositions_inclusion G S b)).trans
      (block_boundaryInclusion G _))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding vertices have one form. -/
theorem boundaryForm_inclusion (b : Fin (boundaryCount (G.boundaryData G.eta) S)) (y : N) :
    boundaryForm (G := G) ((boundaryPositions G (S.map (boundaryInclusion G G.eta))).get
        (Fin.cast (boundaryCount_inclusion G S).symm b)) y =
      boundaryForm (G := G.boundaryData G.eta)
        ((boundaryPositions (G.boundaryData G.eta) S).get b) y :=
  (congrArg (fun z => boundaryForm (G := G) (l := [z]) 0 y)
    (get_boundaryPositions_inclusion G S b)).trans (boundaryForm_boundaryInclusion G _ y)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The boundary vertices correspond in order. -/
theorem finRange_boundaryCount_inclusion :
    List.finRange (boundaryCount G (S.map (boundaryInclusion G G.eta))) =
      (List.finRange (boundaryCount (G.boundaryData G.eta) S)).map
        (Fin.cast (boundaryCount_inclusion G S).symm) := by
  apply List.ext_getElem <;> simp [boundaryCount_inclusion]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The numbers of letters agree. -/
theorem sum_wordLength_inclusion :
    ∑ b, (blockAt G (S.map (boundaryInclusion G G.eta)) b).2.length =
      ∑ b, (blockAt (G.boundaryData G.eta) S b).2.length :=
  (Fintype.sum_equiv (finCongr (boundaryCount_inclusion G S).symm) _ _ fun b => by
    rw [finCongr_apply, blockAt_inclusion]).symm

variable {k : ℕ} (τ : Fin k → V.Monomial)

variable (V) in
/-- The correspondence of the insertions. -/
def inclusionInsertion :
    HalfEdge V (G.boundaryData G.eta) τ S ≃
      HalfEdge V G τ (S.map (boundaryInclusion G G.eta)) :=
  Equiv.sumCongr (Equiv.refl _)
    (Equiv.sigmaCongr (finCongr (boundaryCount_inclusion G S).symm) fun b =>
      finCongr (congrArg (fun z => z.2.length) (blockAt_inclusion G S b).symm))

variable (V) in
/-- The correspondence of subgraphs. -/
def inclusionJoins :
    (HalfEdge V (G.boundaryData G.eta) τ S → Option (HalfEdge V (G.boundaryData G.eta) τ S)) ≃
      (HalfEdge V G τ (S.map (boundaryInclusion G G.eta)) →
        Option (HalfEdge V G τ (S.map (boundaryInclusion G G.eta)))) :=
  Equiv.arrowCongr (inclusionInsertion V G S τ)
    (Equiv.optionCongr (inclusionInsertion V G S τ))

variable {τ}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding insertions have one field. -/
theorem field_inclusionInsertion (h : HalfEdge V (G.boundaryData G.eta) τ S) :
    (inclusionInsertion V G S τ h).field = h.field := by
  rcases h with h | ⟨b, p⟩
  · rfl
  · have key : ∀ (z z' : Bool × List ι) (ez : z' = z) (r : Fin z.2.length),
        (if z'.1 then Sum.inr (z'.2.get (Fin.cast (congrArg (fun z => z.2.length) ez.symm) r))
          else Sum.inl (z'.2.get (Fin.cast (congrArg (fun z => z.2.length) ez.symm) r)) :
            ι ⊕ ι) = if z.1 then Sum.inr (z.2.get r) else Sum.inl (z.2.get r) := by
      intro z z' ez r
      subst ez
      rfl
    exact key _ _ (blockAt_inclusion G S b) p

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding insertions may be joined alike. -/
theorem canJoin_inclusionInsertion (h h' : HalfEdge V (G.boundaryData G.eta) τ S) :
    (inclusionInsertion V G S τ h).CanJoin (inclusionInsertion V G S τ h') ↔ h.CanJoin h' := by
  simp only [HalfEdge.CanJoin, field_inclusionInsertion]
  refine and_congr_right fun _ => ⟨fun H g g' e e' => H g g' ?_ ?_, fun H g g' e e' => H g g' ?_ ?_⟩
  · rw [e]; rfl
  · rw [e']; rfl
  · exact (inclusionInsertion V G S τ).injective (e.trans (by rfl))
  · exact (inclusionInsertion V G S τ).injective (e'.trans (by rfl))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding insertions have one position. -/
theorem position_inclusionInsertion (h : HalfEdge V (G.boundaryData G.eta) τ S) :
    (inclusionInsertion V G S τ h).position = h.position := by
  rcases h with h | ⟨b, p⟩
  · rfl
  · refine congrArg₂ (· + ·) (congrArg ((∑ v : Fin k, V.arity (τ v)) + ·) ?_) rfl
    refine ((finCongr (boundaryCount_inclusion G S).symm).sum_comp fun c => if c <
      Fin.cast (boundaryCount_inclusion G S).symm b then
        (blockAt G (S.map (boundaryInclusion G G.eta)) c).2.length else 0).symm.trans
      (Finset.sum_congr rfl fun c _ => ?_)
    rw [finCongr_apply, blockAt_inclusion]
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The insertions at corresponding vertices correspond in order. -/
theorem boundaryInsertions_inclusion (b : Fin (boundaryCount (G.boundaryData G.eta) S)) :
    boundaryInsertions V G τ (S.map (boundaryInclusion G G.eta))
        (Fin.cast (boundaryCount_inclusion G S).symm b) =
      (boundaryInsertions V (G.boundaryData G.eta) τ S b).map (inclusionInsertion V G S τ) := by
  have hlen := congrArg (fun z => z.2.length) (blockAt_inclusion G S b)
  simp only [boundaryInsertions, List.map_map]
  rw [show List.finRange (blockAt G (S.map (boundaryInclusion G G.eta))
      (Fin.cast (boundaryCount_inclusion G S).symm b)).2.length =
    (List.finRange (blockAt (G.boundaryData G.eta) S b).2.length).map (Fin.cast hlen.symm) by
      apply List.ext_getElem <;> simp [hlen], List.map_map]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The insertions correspond in order. -/
theorem insertionList_inclusion :
    insertionList V G τ (S.map (boundaryInclusion G G.eta)) =
      (insertionList V (G.boundaryData G.eta) τ S).map (inclusionInsertion V G S τ) := by
  simp only [insertionList, List.map_append, List.map_flatMap]
  congr 1
  · refine List.flatMap_congr fun v _ => ?_
    simp only [bulkInsertions, List.map_map]
    rfl
  · rw [finRange_boundaryCount_inclusion, List.flatMap_map]
    exact List.flatMap_congr fun b _ => boundaryInsertions_inclusion G S b

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The orders of the action correspond. -/
theorem actionOrder_inclusion
    (rank : HalfEdge V G τ (S.map (boundaryInclusion G G.eta)) → ℕ) :
    actionOrder V G τ (S.map (boundaryInclusion G G.eta)) rank =
      actionOrder V (G.boundaryData G.eta) τ S (rank ∘ inclusionInsertion V G S τ) := by
  unfold actionOrder
  congr 1
  · refine List.flatMap_congr fun v _ => ?_
    simp only [bulkInsertions, List.map_map]
    rfl
  · rw [finRange_boundaryCount_inclusion, List.flatMap_map]
    refine List.flatMap_congr fun b _ => ?_
    rw [boundaryInsertions_inclusion, List.map_map]
    refine congrArg₂ List.cons (by rw [blockAt_inclusion, Fin.val_cast])
      (List.map_congr_left fun h _ => ?_)
    exact Prod.ext (congrArg (fieldDegree n) (field_inclusionInsertion G S h)) rfl

variable (P : HalfEdge V (G.boundaryData G.eta) τ S →
  Option (HalfEdge V (G.boundaryData G.eta) τ S))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The corresponding subgraph on a corresponding insertion. -/
theorem inclusionJoins_apply (h : HalfEdge V (G.boundaryData G.eta) τ S) :
    inclusionJoins V G S τ P (inclusionInsertion V G S τ h) =
      (P h).map (inclusionInsertion V G S τ) := by
  simp [inclusionJoins]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Joinings correspond. -/
theorem isJoining_inclusionJoins :
    IsJoining V G τ (S.map (boundaryInclusion G G.eta)) (inclusionJoins V G S τ P) ↔
      IsJoining V (G.boundaryData G.eta) τ S P := by
  simp only [IsJoining, (inclusionInsertion V G S τ).surjective.forall, inclusionJoins_apply,
    canJoin_inclusionInsertion, Option.map_eq_some_iff,
    (inclusionInsertion V G S τ).injective.eq_iff, exists_eq_right]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Collapsing subgraphs correspond.** -/
theorem isCollapsedGraph_inclusionJoins (inA : Bool) :
    IsCollapsedGraph V G τ (S.map (boundaryInclusion G G.eta)) inA (inclusionJoins V G S τ P) ↔
      IsCollapsedGraph V (G.boundaryData G.eta) τ S inA P := by
  simp only [IsCollapsedGraph, isJoining_inclusionJoins,
    (inclusionInsertion V G S τ).surjective.forall, inclusionJoins_apply,
    Option.map_eq_none_iff, field_inclusionInsertion]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The external insertions correspond in order. -/
theorem externalInsertions_inclusionJoins :
    externalInsertions V G τ (S.map (boundaryInclusion G G.eta)) (inclusionJoins V G S τ P) =
      (externalInsertions V (G.boundaryData G.eta) τ S P).map (inclusionInsertion V G S τ) := by
  simp [externalInsertions, insertionList_inclusion, List.filter_map, Function.comp_def,
    inclusionJoins_apply]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The external words agree.** -/
theorem externalWord_inclusionJoins :
    externalWord V G τ (S.map (boundaryInclusion G G.eta)) (inclusionJoins V G S τ P) =
      externalWord V (G.boundaryData G.eta) τ S P := by
  simp [externalWord, externalInsertions_inclusionJoins, field_inclusionInsertion,
    Function.comp_def]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The numbers of internal edges agree.** -/
theorem internalEdgeCount_inclusionJoins :
    internalEdgeCount V G τ (S.map (boundaryInclusion G G.eta)) (inclusionJoins V G S τ P) =
      internalEdgeCount V (G.boundaryData G.eta) τ S P := by
  unfold internalEdgeCount
  congr 1
  refine (Finset.card_equiv (inclusionInsertion V G S τ) fun h => ?_).symm
  simp [inclusionJoins_apply]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degrees of the internal products agree. -/
theorem internalDegree_inclusionJoins :
    internalDegree V G τ (S.map (boundaryInclusion G G.eta)) (inclusionJoins V G S τ P) =
      internalDegree V (G.boundaryData G.eta) τ S P := by
  unfold internalDegree
  rw [internalEdgeCount_inclusionJoins]
  congr 2
  refine (Fintype.sum_equiv (finCongr (boundaryCount_inclusion G S).symm) _ _ fun b => ?_).symm
  exact ((congrArg (fun z => (z.1.elim (fun _ => 0) fun c => c.2.2 : ℕ))
    (get_boundaryPositions_inclusion G S b)).trans (degree_boundaryInclusion G _).2).symm

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The ranks of corresponding insertions agree. -/
theorem collapsedRank_inclusionJoins (key : HalfEdge V (G.boundaryData G.eta) τ S → ℕ)
    (key' : HalfEdge V G τ (S.map (boundaryInclusion G G.eta)) → ℕ)
    (hkey : ∀ h, P h = none → key' (inclusionInsertion V G S τ h) = key h) :
    collapsedRank V G τ (S.map (boundaryInclusion G G.eta)) (inclusionJoins V G S τ P) key' ∘
        inclusionInsertion V G S τ =
      collapsedRank V (G.boundaryData G.eta) τ S P key := by
  funext h
  simp only [Function.comp_apply, collapsedRank, inclusionJoins_apply, field_inclusionInsertion,
    boundaryCount_inclusion, sum_wordLength_inclusion]
  rcases hh : P h with _ | u
  · simp [hkey h hh]
  · rcases h.field <;> simp [position_inclusionInsertion]

/-- A factor in the place of the corresponding one. -/
def inclusionFactor (f : Factor n k (boundaryCount (G.boundaryData G.eta) S) S.length) :
    Factor n k (boundaryCount G (S.map (boundaryInclusion G G.eta)))
      (S.map (boundaryInclusion G G.eta)).length :=
  (f.1.comp (configurationCast n k (boundaryCount_inclusion G S)),
    f.2.map (Fin.cast (List.length_map _).symm))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The data of the parameters do not change. -/
theorem factorData_inclusionFactor
    (f : Factor n k (boundaryCount (G.boundaryData G.eta) S) S.length) :
    factorData (inclusionFactor G S f) = factorData f := by
  obtain ⟨a, _ | p⟩ := f
  · rfl
  · refine Prod.ext rfl ?_
    simp only [factorData, inclusionFactor, Option.map_some, parameterDegree, List.get_eq_getElem,
      Fin.val_cast, List.getElem_map, (degree_boundaryInclusion G _).1]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The internal factors correspond.** -/
theorem internalFactors_inclusionJoins (x : Fin k → M)
    (y : Fin (boundaryCount G (S.map (boundaryInclusion G G.eta))) → N) :
    internalFactors V G τ (S.map (boundaryInclusion G G.eta)) (inclusionJoins V G S τ P) x y =
      (internalFactors V (G.boundaryData G.eta) τ S P x
        (y ∘ Fin.cast (boundaryCount_inclusion G S).symm)).map (inclusionFactor G S) := by
  simp only [internalFactors, vertexFactors, List.map_append, List.map_map,
    finRange_boundaryCount_inclusion, insertionList_inclusion, List.filterMap_map,
    List.map_filterMap]
  refine congrArg₂ (fun a b => a ++ b) (congrArg₂ (fun a b => a ++ b)
    (List.map_congr_left fun v _ => rfl) ((List.map_map ..).trans
      ((List.map_congr_left fun b _ => ?_).trans (List.map_map ..).symm)))
    (List.filterMap_congr fun h _ => ?_)
  · refine Prod.ext ?_ (congrArg some (boundaryPositions_get_inclusion G S b))
    exact (congrArg (fun a => HomForm.comp a
      ((ContinuousLinearMap.proj (Fin.cast (boundaryCount_inclusion G S).symm b)).comp
        (ContinuousLinearMap.snd ℝ (Fin k → EuclideanSpace ℝ (Fin (n + 1)))
          (Fin (boundaryCount G (S.map (boundaryInclusion G G.eta))) →
            EuclideanSpace ℝ (Fin n))))) (boundaryForm_inclusion G S b _)).trans rfl
  · simp only [Function.comp_apply, inclusionJoins_apply, field_inclusionInsertion]
    rcases P h with _ | u
    · rfl
    · rcases h.field with i | i
      · rcases h with g | g <;> rcases u with g' | g' <;> rfl
      · rfl

section Face

variable {k' : ℕ} {τ' : Fin (k' + 1) → V.Monomial}
  (P' : HalfEdge V (G.boundaryData G.eta) τ' S →
    Option (HalfEdge V (G.boundaryData G.eta) τ' S))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The integrands of corresponding faces agree. -/
theorem boundaryFaceIntegrand_inclusionJoins {q : ℕ} (y : N)
    (v : Fin q → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (u : ConfigurationVector n k' (boundaryCount G (S.map (boundaryInclusion G G.eta)))) :
    boundaryFaceIntegrand V G (S.map (boundaryInclusion G G.eta)) τ'
        (inclusionJoins V G S τ' P') y v t u =
      boundaryFaceIntegrand V (G.boundaryData G.eta) S τ' P' y v t
        (configurationCast n k' (boundaryCount_inclusion G S) u) := by
  unfold boundaryFaceIntegrand
  rw [internalFactors_inclusionJoins, List.map_map,
    (collapsePoints_cast (G.boundaryData G.eta) (boundaryCount_inclusion G S) y t u).1,
    (collapsePoints_cast (G.boundaryData G.eta) (boundaryCount_inclusion G S) y t u).2]
  have key := wedgeValue_collapse_cast (G.boundaryData G.eta) (boundaryCount_inclusion G S)
    ((internalFactors V (G.boundaryData G.eta) τ' S P'
      (collapsePoints (G.boundaryData G.eta) y t (0, u)).1
      ((collapsePoints (G.boundaryData G.eta) y t (0, u)).2 ∘
        Fin.cast (boundaryCount_inclusion G S).symm)).map Prod.fst)
    y t u v
  simp only [List.map_map] at key
  exact key

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The signs of the internal parameters agree. -/
theorem internalParity_inclusionJoins (y : N) :
    internalParity V G (S.map (boundaryInclusion G G.eta)) τ' (inclusionJoins V G S τ' P') y =
      internalParity V (G.boundaryData G.eta) S τ' P' y := by
  simp only [internalParity, parameterSign_eq_dataSign, internalFactors_inclusionJoins,
    List.map_map]
  exact congrArg _ (List.map_congr_left fun f _ => factorData_inclusionFactor G S f)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The forms of corresponding faces agree.** -/
theorem boundaryFaceForm_inclusionJoins (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool) :
    (⟨_, boundaryFaceForm V G (S.map (boundaryInclusion G G.eta)) τ'
        (inclusionJoins V G S τ' P') oN inA⟩ :
      Σ q, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) =
      ⟨_, boundaryFaceForm V (G.boundaryData G.eta) S τ' P' oN inA⟩ := by
  have hdeg : boundaryFaceDegree V G (S.map (boundaryInclusion G G.eta)) τ'
      (inclusionJoins V G S τ' P') = boundaryFaceDegree V (G.boundaryData G.eta) S τ' P' := by
    simp only [boundaryFaceDegree, internalDegree_inclusionJoins, boundaryCount_inclusion]
  have hval : ∀ (y : N) (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin n)),
      (((sortingSign (actionOrder V G τ' (S.map (boundaryInclusion G G.eta))
            (collapsedRank V G τ' (S.map (boundaryInclusion G G.eta))
              (inclusionJoins V G S τ' P') HalfEdge.position)) *
          internalParity V G (S.map (boundaryInclusion G G.eta)) τ'
            (inclusionJoins V G S τ' P') y : ℤˣ) : ℤ) : ℝ) *
        relativeSign oN y (k' + boundaryCount G (S.map (boundaryInclusion G G.eta))) *
        (∫ u in relativeDomain (boundaryCount G (S.map (boundaryInclusion G G.eta))),
          Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) fun t =>
            boundaryFaceIntegrand V G (S.map (boundaryInclusion G G.eta)) τ'
              (inclusionJoins V G S τ' P') y v t u) =
      (((sortingSign (actionOrder V (G.boundaryData G.eta) τ' S
            (collapsedRank V (G.boundaryData G.eta) τ' S P' HalfEdge.position)) *
          internalParity V (G.boundaryData G.eta) S τ' P' y : ℤˣ) : ℤ) : ℝ) *
        relativeSign oN y (k' + boundaryCount (G.boundaryData G.eta) S) *
        (∫ u in relativeDomain (boundaryCount (G.boundaryData G.eta) S),
          Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) fun t =>
            boundaryFaceIntegrand V (G.boundaryData G.eta) S τ' P' y v t u) := by
    intro y q v
    have hint : (∫ u in relativeDomain (boundaryCount G (S.map (boundaryInclusion G G.eta))),
        Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) fun t =>
          boundaryFaceIntegrand V G (S.map (boundaryInclusion G G.eta)) τ'
            (inclusionJoins V G S τ' P') y v t u) =
        ∫ u in relativeDomain (boundaryCount (G.boundaryData G.eta) S),
          Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) fun t =>
            boundaryFaceIntegrand V (G.boundaryData G.eta) S τ' P' y v t u := by
      simp only [boundaryFaceIntegrand_inclusionJoins]
      exact integral_relativeDomain_cast (boundaryCount_inclusion G S) fun u =>
        Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) fun t =>
          boundaryFaceIntegrand V (G.boundaryData G.eta) S τ' P' y v t u
    rw [hint, actionOrder_inclusion,
      collapsedRank_inclusionJoins G S P' HalfEdge.position HalfEdge.position
        fun h _ => position_inclusionInsertion G S h,
      internalParity_inclusionJoins,
      congrArg (fun m => relativeSign oN y (k' + m)) (boundaryCount_inclusion G S)]
  have key : ∀ (q q' : ℕ) (_ : q' = q) (s : N → Prop) (hs : DecidablePred s)
      (f : N → ∀ r, (Fin r → EuclideanSpace ℝ (Fin n)) → ℝ),
      (⟨q', fun y => if s y then formOfValues (f y q') else 0⟩ :
        Σ q, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) =
      ⟨q, fun y => if s y then formOfValues (f y q) else 0⟩ := by
    intro q q' h s hs f
    subst h
    rfl
  classical
  unfold boundaryFaceForm
  refine Eq.trans (congrArg (Sigma.mk _) (funext fun y => if_congr
    (and_congr Iff.rfl (Iff.of_eq (congrArg₂ (fun m d => k' * (n + 1) + m * n ≤ d)
      (boundaryCount_inclusion G S) (internalDegree_inclusionJoins G S P'))))
    (congrArg formOfValues (funext fun v => hval y _ v)) rfl)) ?_
  exact key _ _ hdeg _ _ fun y r v =>
    (((sortingSign (actionOrder V (G.boundaryData G.eta) τ' S
          (collapsedRank V (G.boundaryData G.eta) τ' S P' HalfEdge.position)) *
        internalParity V (G.boundaryData G.eta) S τ' P' y : ℤˣ) : ℤ) : ℝ) *
      relativeSign oN y (k' + boundaryCount (G.boundaryData G.eta) S) *
      ∫ u in relativeDomain (boundaryCount (G.boundaryData G.eta) S),
        Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) fun t =>
          boundaryFaceIntegrand V (G.boundaryData G.eta) S τ' P' y v t u

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Corresponding faces converge alike.** -/
theorem boundaryFaceConverges_inclusionJoins :
    BoundaryFaceConverges V G (S.map (boundaryInclusion G G.eta)) τ'
        (inclusionJoins V G S τ' P') ↔
      BoundaryFaceConverges V (G.boundaryData G.eta) S τ' P' := by
  unfold BoundaryFaceConverges
  refine forall_congr' fun y => forall_congr' fun q => forall_congr' fun v => and_congr ?_ ?_
  · simp only [boundaryFaceIntegrand_inclusionJoins]
    exact ae_relativeDomain_cast (boundaryCount_inclusion G S) fun u => ∃ c,
      Filter.Tendsto (fun t => boundaryFaceIntegrand V (G.boundaryData G.eta) S τ' P' y v t u)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds c)
  · simp only [boundaryFaceIntegrand_inclusionJoins]
    exact integrableOn_relativeDomain_cast (boundaryCount_inclusion G S) fun u =>
      Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) fun t =>
        boundaryFaceIntegrand V (G.boundaryData G.eta) S τ' P' y v t u

end Face

section Hidden

variable {j : ℕ} (τ'' : Fin (j + 2) → V.Monomial)
  (Q : HalfEdge V (G.boundaryData G.eta) τ'' ([] : List ((G.boundaryData G.eta).variables ι).Point) →
    Option (HalfEdge V (G.boundaryData G.eta) τ''
      ([] : List ((G.boundaryData G.eta).variables ι).Point)))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The integrals of corresponding faces at interior points agree. -/
theorem hiddenFaceIntegral_inclusionJoins {q : ℕ} (x : M)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    hiddenFaceIntegral V G τ'' (inclusionJoins V G [] τ'' Q) x v =
      hiddenFaceIntegral V (G.boundaryData G.eta) τ'' Q x v := by
  have e : ∀ ε t u, hiddenFaceIntegrand V G τ'' (inclusionJoins V G [] τ'' Q) x ε v t u =
      hiddenFaceIntegrand V (G.boundaryData G.eta) τ'' Q x ε v t u := by
    intro ε t u
    unfold hiddenFaceIntegrand
    refine congrArg (fun L => wedgeValue L _) ?_
    refine (congrArg (List.map _) ((internalFactors_inclusionJoins G [] Q _ _).trans
      (congrArg (fun y => List.map (inclusionFactor G [])
        (internalFactors V (G.boundaryData G.eta) τ'' [] Q _ y))
        (funext fun b => b.elim0 : _ = fun b => b.elim0)))).trans ?_
    rw [List.map_map]
    refine List.map_congr_left fun f _ => ?_
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext w
    exact congrArg f.1.2 (funext fun i => Prod.ext rfl (funext fun b => b.elim0))
  simp only [hiddenFaceIntegral, e]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The totals of the faces at interior points agree. -/
theorem hiddenFaceTotal_boundaryData [Fintype ι] [DecidableEq ι] (w : List (ι ⊕ ι)) (x : M)
    {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    hiddenFaceTotal V (G.boundaryData G.eta) j w x v = hiddenFaceTotal V G j w x v := by
  classical
  refine Finset.sum_congr rfl fun τ _ => ?_
  refine Finset.sum_equiv (inclusionJoins V G [] τ) (fun Q => ?_) fun Q _ => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (and_congr (isJoining_inclusionJoins G [] Q) (or_congr Iff.rfl
      (Iff.of_eq (congrArg (2 ≤ ·) (internalEdgeCount_inclusionJoins G [] Q))))).symm
  let e : {h // Q h = none} ≃ {h // inclusionJoins V G [] τ Q h = none} :=
    (inclusionInsertion V G [] τ).subtypeEquiv fun h => by simp [inclusionJoins_apply]
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl _)) _ _ fun σ => ?_
  have hσ : ∀ h, Equiv.arrowCongr e (Equiv.refl _) σ (e h) = σ h := fun h => by simp
  refine if_congr (and_congr ?_ ?_) ?_ rfl
  · rw [show (Equiv.arrowCongr e (Equiv.refl _) σ) = σ ∘ e.symm from rfl]
    exact (Function.Bijective.of_comp_iff σ e.symm.bijective).symm
  · refine Iff.trans ?_ e.surjective.forall.symm
    refine forall_congr' fun h => ?_
    rw [hσ, show (e h).1 = inclusionInsertion V G [] τ h.1 from rfl, field_inclusionInsertion]
  have hrank := collapsedRank_inclusionJoins G [] Q
    (fun h => if hh : Q h = none then (σ ⟨h, hh⟩).1 else 0)
    (fun h => if hh : inclusionJoins V G [] τ Q h = none then
      (Equiv.arrowCongr e (Equiv.refl _) σ ⟨h, hh⟩).1 else 0) fun h hh => by
      rw [dif_pos hh, dif_pos (show inclusionJoins V G [] τ Q (inclusionInsertion V G [] τ h) =
        none by rw [inclusionJoins_apply, hh]; rfl)]
      exact congrArg Fin.val (hσ ⟨h, hh⟩)
  have hord := actionOrder_inclusion G [] (collapsedRank V G τ _ (inclusionJoins V G [] τ Q)
    fun h => if hh : inclusionJoins V G [] τ Q h = none then
      (Equiv.arrowCongr e (Equiv.refl _) σ ⟨h, hh⟩).1 else 0)
  rw [hrank] at hord
  have key : ∀ (ec ec' : ℕ) (L L' : List (ℤ × ℕ)) (r r' : ℝ), ec = ec' → L = L' → r = r' →
      hbarMonomial
          (((-1) ^ (n + 1) * Complex.I) ^ ec * (((sortingSign L : ℤˣ) : ℤ) : ℂ) * (r : ℂ)) ec =
        hbarMonomial
          (((-1) ^ (n + 1) * Complex.I) ^ ec' * (((sortingSign L' : ℤˣ) : ℤ) : ℂ) * (r' : ℂ))
          ec' := by
    rintro _ _ _ _ _ _ rfl rfl rfl
    rfl
  exact key _ _ _ _ _ _ (internalEdgeCount_inclusionJoins G [] Q).symm hord.symm
    (hiddenFaceIntegral_inclusionJoins G τ Q x v).symm

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Hidden faces do not see residual fields.** -/
theorem hiddenFacesVanish_boundaryData_iff [Fintype ι] [DecidableEq ι] :
    HiddenFacesVanish V (G.boundaryData G.eta) ↔ HiddenFacesVanish V G := by
  simp only [HiddenFacesVanish, hiddenFaceTotal_boundaryData]

end Hidden

section Kernel

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Included fields lie on the same part. -/
theorem isOnPart_inclusion_iff (inA : Bool) :
    IsOnPart G inA (S.map (boundaryInclusion G G.eta)) ↔
      IsOnPart (G.boundaryData G.eta) inA S := by
  simp only [IsOnPart, List.forall_mem_map, block_boundaryInclusion]

variable {k' : ℕ} {τ' : Fin (k' + 1) → V.Monomial}
  (P' : HalfEdge V (G.boundaryData G.eta) τ' S →
    Option (HalfEdge V (G.boundaryData G.eta) τ' S))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The constants of corresponding subgraphs agree. -/
theorem collapseScalar_inclusionJoins (inA : Bool) :
    collapseScalar V G inA τ' (S.map (boundaryInclusion G G.eta)) (inclusionJoins V G S τ' P') =
      collapseScalar V (G.boundaryData G.eta) inA τ' S P' := by
  have hprod : (∏ b, blockConstant n (blockAt G (S.map (boundaryInclusion G G.eta)) b).1
      (blockAt G (S.map (boundaryInclusion G G.eta)) b).2.length) =
      ∏ b, blockConstant n (blockAt (G.boundaryData G.eta) S b).1
        (blockAt (G.boundaryData G.eta) S b).2.length :=
    (Fintype.prod_equiv (finCongr (boundaryCount_inclusion G S).symm) _ _ fun b => by
      rw [finCongr_apply, blockAt_inclusion]).symm
  have hsum : (∑ b, ((blockAt G (S.map (boundaryInclusion G G.eta)) b).2.length : ℤ)) =
      ∑ b, ((blockAt (G.boundaryData G.eta) S b).2.length : ℤ) :=
    (Fintype.sum_equiv (finCongr (boundaryCount_inclusion G S).symm) _ _ fun b => by
      rw [finCongr_apply, blockAt_inclusion]).symm
  simp only [collapseScalar, hprod, hsum, internalEdgeCount_inclusionJoins,
    externalWord_inclusionJoins, externalInsertions_inclusionJoins, List.map_map,
    Function.comp_def, field_inclusionInsertion, boundaryCount_inclusion]

variable [T2Space N] [CompactSpace N]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- What a collapse puts in the place of its variables does not see residual fields. -/
theorem listKernelValue_collapsedEntry_boundaryData (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool)
    (J : List ι) (z : Σ q, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
    (F : List (G.variables ι).Point → StateRing) :
    listKernelValue (collapsedEntry G oN inA J z.1 z.2) F =
      listKernelValue (collapsedEntry (G.boundaryData G.eta) oN inA J z.1 z.2)
        fun m => F (m.map (boundaryInclusion G G.eta)) := by
  classical
  unfold collapsedEntry listKernelValue
  by_cases hJ : J ≠ []
  · by_cases hσ : z.2 ∈ sideForms n N (bif inA then G.aPart else G.aPartᶜ) z.1
    · have hσ₀ : z.2 ∈ sideForms n N (bif inA then (G.boundaryData G.eta).aPart
        else (G.boundaryData G.eta).aPartᶜ) z.1 := hσ
      simp only [dif_pos hJ, dif_pos hσ, dif_pos hσ₀]
      rfl
    · have hσ₀ : z.2 ∉ sideForms n N (bif inA then (G.boundaryData G.eta).aPart
        else (G.boundaryData G.eta).aPartᶜ) z.1 := hσ
      simp only [dif_pos hJ, dif_neg hσ, dif_neg hσ₀]
      rfl
  · rw [dif_neg hJ, dif_neg hJ]
    split_ifs <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The kernel of `Ω_pert` does not see residual fields.** -/
theorem listKernelValue_operatorKernel_inclusion [Fintype ι] (oN : Manifold.Orientation (𝓡 n) N)
    (K : ℕ) (F : List (G.variables ι).Point → StateRing) :
    listKernelValue (operatorKernel V G oN K (S.map (boundaryInclusion G G.eta))) F =
      listKernelValue (operatorKernel V (G.boundaryData G.eta) oN K S)
        fun m => F (m.map (boundaryInclusion G G.eta)) := by
  classical
  simp only [operatorKernel, listKernelValue_flatMap]
  refine congrArg List.sum (List.map_congr_left fun inA _ => ?_)
  by_cases h : IsOnPart (G.boundaryData G.eta) inA S
  · rw [if_pos h, if_pos ((isOnPart_inclusion_iff G S inA).2 h)]
    simp only [listKernelValue_flatMap, Finset.sum_map_toList]
    refine congrArg List.sum (List.map_congr_left fun k' _ => ?_)
    refine Finset.sum_congr rfl fun τ _ => ?_
    refine (Finset.sum_equiv (inclusionJoins V G S τ) (fun P => ?_) fun P _ => ?_).symm
    · simp [isCollapsedGraph_inclusionJoins]
    simp only [graphEntry, listKernelValue_map_mul, collapseScalar_inclusionJoins,
      externalWord_inclusionJoins]
    refine congrArg (fun z => PowerSeries.X ^ (k' + 1) *
      (collapseScalar V (G.boundaryData G.eta) inA τ S P * z)) ?_
    rw [← listKernelValue_collapsedEntry_boundaryData G oN inA _
      ⟨_, boundaryFaceForm V (G.boundaryData G.eta) S τ P oN inA⟩,
      ← boundaryFaceForm_inclusionJoins G S P oN inA]
  · rw [if_neg h, if_neg fun h' => h ((isOnPart_inclusion_iff G S inA).1 h')]
    rfl

end Kernel

end BVBFV
