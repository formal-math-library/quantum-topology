/-
Insertions of graphs on two lists of variables with the same boundary vertices.
-/
import Canon.FieldTheory.BVBFV.FeynmanState

/-!
# Lists of variables with the same boundary vertices

If a map of the positions of the list `l` into those of `l'` carries the boundary vertices in
their order onto those of `l'`, keeping their words, the insertions of `l` and `l'` correspond,
with their fields, positions and points.

## Main definitions

* `BVBFV.relabel`: the correspondence of the insertions.
* `BVBFV.configurationCast`: the correspondence of the tangent vectors.

## Main results

* `BVBFV.actionOrder_relabel`, `BVBFV.insertionList_relabel`
* `BVBFV.configurationIntegral_cast`, `BVBFV.isConfigurationIntegrable_cast`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

section Cast

variable {n k m m' : ℕ}

/-- Renaming the number of boundary points in tangent vectors of configurations. -/
def configurationCast (n k : ℕ) {m m' : ℕ} (h : m' = m) :
    ConfigurationVector n k m' →L[ℝ] ConfigurationVector n k m :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    (ContinuousLinearMap.pi fun b =>
      (ContinuousLinearMap.proj (Fin.cast h.symm b)).comp (ContinuousLinearMap.snd ℝ _ _))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)
  (h : m' = m)
  (F : (Fin k → M) → (Fin m → N) →
    (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ)

/-- Integrals do not see the name of the number of boundary points. -/
theorem configurationIntegral_cast :
    configurationIntegral oM oN (fun x (y : Fin m' → N) w =>
        F x (y ∘ Fin.cast h.symm)
          (configurationCast n k h ∘ w ∘ Fin.cast (by rw [h]))) =
      configurationIntegral oM oN F := by
  subst h
  rfl

/-- Integrability does not see the name of the number of boundary points. -/
theorem isConfigurationIntegrable_cast :
    IsConfigurationIntegrable oM oN (fun x (y : Fin m' → N) w =>
        F x (y ∘ Fin.cast h.symm)
          (configurationCast n k h ∘ w ∘ Fin.cast (by rw [h]))) ↔
      IsConfigurationIntegrable oM oN F := by
  subst h
  rfl

end Cast

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {l l' : List (G.variables ι).Point} {f : Fin l.length → Fin l'.length}
  (hf : boundaryPositions G l' = (boundaryPositions G l).map f)
  (hblock : ∀ a, CompositeIndex.block? (l'.get (f a)).1 = CompositeIndex.block? (l.get a).1)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hf in
/-- The numbers of boundary vertices agree. -/
theorem boundaryCount_relabel : boundaryCount G l' = boundaryCount G l := by
  rw [boundaryCount, hf, List.length_map]; rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hf in
/-- The positions of corresponding boundary vertices. -/
theorem boundaryPositions_get_relabel (b : Fin (boundaryCount G l)) :
    (boundaryPositions G l').get (Fin.cast (boundaryCount_relabel hf).symm b) =
      f ((boundaryPositions G l).get b) := by
  simp [List.get_eq_getElem, hf]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hf hblock in
/-- Corresponding boundary vertices have one word. -/
theorem blockAt_relabel (b : Fin (boundaryCount G l)) :
    blockAt G l' (Fin.cast (boundaryCount_relabel hf).symm b) = blockAt G l b := by
  exact congrArg (Option.getD · _) ((congrArg (fun a => CompositeIndex.block? (l'.get a).1)
    (boundaryPositions_get_relabel hf b)).trans (hblock _))

variable {k : ℕ} (τ : Fin k → V.Monomial)

variable (V) in
/-- The correspondence of the insertions. -/
def relabel : HalfEdge V G τ l ≃ HalfEdge V G τ l' :=
  Equiv.sumCongr (Equiv.refl _)
    (Equiv.sigmaCongr (finCongr (boundaryCount_relabel hf).symm) fun b =>
      finCongr (congrArg (fun z => z.2.length) (blockAt_relabel hf hblock b).symm))

variable {τ}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The correspondence at a bulk vertex. -/
theorem relabel_inl (h : Σ v : Fin k, Fin (V.arity (τ v))) :
    relabel V hf hblock τ (Sum.inl h) = Sum.inl h :=
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The correspondence at a boundary vertex. -/
theorem relabel_inr (h : Σ b : Fin (boundaryCount G l), Fin (blockAt G l b).2.length) :
    relabel V hf hblock τ (Sum.inr h) = Sum.inr ⟨Fin.cast (boundaryCount_relabel hf).symm h.1,
      Fin.cast (congrArg (fun z => z.2.length) (blockAt_relabel hf hblock h.1).symm) h.2⟩ :=
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding insertions have one field. -/
theorem field_relabel (h : HalfEdge V G τ l) :
    (relabel V hf hblock τ h).field = h.field := by
  rcases h with h | ⟨b, p⟩
  · rfl
  · rw [relabel_inr]
    show (if _ then _ else _) = (if _ then _ else _)
    have e := blockAt_relabel hf hblock b
    have key : ∀ (z z' : Bool × List ι) (ez : z' = z) (q : Fin z.2.length),
        (if z'.1 then Sum.inr (z'.2.get (Fin.cast (congrArg (fun z => z.2.length) ez.symm) q))
          else Sum.inl (z'.2.get (Fin.cast (congrArg (fun z => z.2.length) ez.symm) q)) :
            ι ⊕ ι) = if z.1 then Sum.inr (z.2.get q) else Sum.inl (z.2.get q) := by
      intro z z' ez q
      subst ez
      rfl
    exact key _ _ e p

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding insertions may be joined alike. -/
theorem canJoin_relabel (h h' : HalfEdge V G τ l) :
    (relabel V hf hblock τ h).CanJoin (relabel V hf hblock τ h') ↔ h.CanJoin h' := by
  simp only [HalfEdge.CanJoin, field_relabel]
  refine and_congr_right fun _ => ⟨fun H g g' e e' => H g g' ?_ ?_, fun H g g' e e' => H g g' ?_ ?_⟩
  · rw [e, relabel_inl]
  · rw [e', relabel_inl]
  · exact (relabel V hf hblock τ).injective (e.trans (relabel_inl hf hblock g).symm)
  · exact (relabel V hf hblock τ).injective (e'.trans (relabel_inl hf hblock g').symm)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding insertions have one position. -/
theorem position_relabel (h : HalfEdge V G τ l) :
    (relabel V hf hblock τ h).position = h.position := by
  rcases h with h | ⟨b, p⟩
  · rfl
  · rw [relabel_inr]
    simp only [HalfEdge.position, Fin.val_cast]
    congr 2
    refine ((finCongr (boundaryCount_relabel hf).symm).sum_comp fun c => if c <
      Fin.cast (boundaryCount_relabel hf).symm b then (blockAt G l' c).2.length else 0).symm.trans
      (Finset.sum_congr rfl fun c _ => ?_)
    rw [finCongr_apply, blockAt_relabel hf hblock c]
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The insertions correspond in order. -/
theorem insertionList_relabel :
    insertionList V G τ l' = (insertionList V G τ l).map (relabel V hf hblock τ) := by
  have hfin : List.finRange (boundaryCount G l') = (List.finRange (boundaryCount G l)).map
      (Fin.cast (boundaryCount_relabel hf).symm) := by
    apply List.ext_getElem <;> simp [boundaryCount_relabel hf]
  simp only [insertionList, List.map_append, List.map_flatMap]
  congr 1
  · refine List.flatMap_congr fun v _ => ?_
    simp only [bulkInsertions, List.map_map]
    rfl
  · rw [hfin, List.flatMap_map]
    refine List.flatMap_congr fun b _ => ?_
    have hlen : (blockAt G l' (Fin.cast (boundaryCount_relabel hf).symm b)).2.length =
        (blockAt G l b).2.length := congrArg (fun z => z.2.length) (blockAt_relabel hf hblock b)
    simp only [boundaryInsertions, List.map_map]
    rw [show List.finRange (blockAt G l' (Fin.cast (boundaryCount_relabel hf).symm b)).2.length =
      (List.finRange (blockAt G l b).2.length).map (Fin.cast hlen.symm) by
        apply List.ext_getElem <;> simp [hlen], List.map_map]
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The orders of the action correspond. -/
theorem actionOrder_relabel (rank : HalfEdge V G τ l' → ℕ) :
    actionOrder V G τ l' rank = actionOrder V G τ l (rank ∘ relabel V hf hblock τ) := by
  have hfin : List.finRange (boundaryCount G l') = (List.finRange (boundaryCount G l)).map
      (Fin.cast (boundaryCount_relabel hf).symm) := by
    apply List.ext_getElem <;> simp [boundaryCount_relabel hf]
  unfold actionOrder
  congr 1
  · refine List.flatMap_congr fun v _ => ?_
    simp only [bulkInsertions, List.map_map]
    rfl
  · rw [hfin, List.flatMap_map]
    refine List.flatMap_congr fun b _ => ?_
    have e := blockAt_relabel hf hblock b
    have hlen : (blockAt G l' (Fin.cast (boundaryCount_relabel hf).symm b)).2.length =
        (blockAt G l b).2.length := congrArg (fun z => z.2.length) e
    simp only [boundaryInsertions, List.map_map]
    rw [show List.finRange (blockAt G l' (Fin.cast (boundaryCount_relabel hf).symm b)).2.length =
      (List.finRange (blockAt G l b).2.length).map (Fin.cast hlen.symm) by
        apply List.ext_getElem <;> simp [hlen], List.map_map]
    refine congrArg₂ List.cons (by rw [e, Fin.val_cast]) (List.map_congr_left fun p _ => ?_)
    exact Prod.ext (congrArg (fieldDegree n) (field_relabel hf hblock (Sum.inr ⟨b, p⟩))) rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding insertions lie at one point. -/
theorem point_relabel (h : HalfEdge V G τ l) (x : Fin k → M)
    (y : Fin (boundaryCount G l') → N) :
    (relabel V hf hblock τ h).point x y =
      h.point x (y ∘ Fin.cast (boundaryCount_relabel hf).symm) := by
  rcases h with h | h <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The differentials of corresponding positions. -/
theorem pointDeriv_relabel (h : HalfEdge V G τ l) (y : Fin (boundaryCount G l') → N) :
    (relabel V hf hblock τ h).pointDeriv y =
      (h.pointDeriv (y ∘ Fin.cast (boundaryCount_relabel hf).symm)).comp
        (configurationCast n k (boundaryCount_relabel hf)) := by
  rcases h with h | h <;> rfl

end BVBFV
