import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.ExchangeFaces

/-!
# The ends of the moving strands of a saddle passing a cusp

Along a map of simplices of parameters the members of the strands go to those with the moving
data read through the map.  So the member whose lines or levels move along the one-simplex joins
the members at the two ends, and the members at the signs one and minus one are joined.

## Main results

* `CobordismLow.Sites.Exchange.progress_map`: the moving function at the ends.
* `CobordismLow.Sites.Exchange.map_simplex_leftMember` and the like.
-/

open CategoryTheory Simplicial Opposite Set Function HigherCat
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace CobordismLow.Sites.Exchange

/-- The moving function at the ends of the one-simplex. -/
theorem progress_map (i : Fin 2) (x : Canon.TopologicalSimplex 0) :
    progress (Canon.TopologicalSimplex.map (SimplexCategory.δ i) x) =
      (![1, 0] : Fin 2 → unitInterval) i := by
  have hx : x = stdSimplex.vertex (S := ℝ) (0 : Fin 1) := Subtype.ext (funext fun j ↦ by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    simpa using x.2.2)
  have h : Canon.TopologicalSimplex.map (SimplexCategory.δ i) x =
      stdSimplex.vertex (S := ℝ) (i.succAbove 0) := by
    rw [hx]
    exact stdSimplex.map_vertex _ _
  rw [h]
  fin_cases i <;> exact Subtype.ext (by norm_num [progress])

/-- The moving sign at the ends of the one-simplex. -/
theorem edgeSign_map (i : Fin 2) (x : Canon.TopologicalSimplex 0) :
    edgeSign (Canon.TopologicalSimplex.map (SimplexCategory.δ i) x) = endSign i.rev := by
  rw [show SimplexCategory.δ i = SimplexCategory.const ⦋0⦌ ⦋1⦌ i.rev by revert i; decide]
  exact map_const_apply_one i.rev x

variable {v : Fin 2 → Fin 2 → ℝ} {hv : LinearIndependent ℝ v} {n n' a b m : ℕ} [NeZero m]
  (θ : ⦋n'⦌ ⟶ ⦋n⦌) {j : Fin 2} {s : C(Canon.TopologicalSimplex n, ℝ)}
  {s' : C(Canon.TopologicalSimplex n', ℝ)} {τ υ : C(Canon.TopologicalSimplex n, unitInterval)}
  {τ' υ' : C(Canon.TopologicalSimplex n', unitInterval)} {l l' : Fin (a + 1) →o Fin 3}
  {e : Fin (b + 1) →o Fin 2} {f : Fin 3 → Option (Fin m)}

/-- A line read through a map, when only the lines may change. -/
theorem between_congr {t : C(Canon.TopologicalSimplex n, unitInterval)}
    {t' : C(Canon.TopologicalSimplex n', unitInterval)} {u : ℝ}
    {w : C(Canon.TopologicalSimplex n, ℝ)} {w' : C(Canon.TopologicalSimplex n', ℝ)}
    {x : Canon.TopologicalSimplex n'}
    (ht : t (Canon.TopologicalSimplex.map θ x) = t' x)
    (hw : w (Canon.TopologicalSimplex.map θ x) = w' x) :
    between t u w (Canon.TopologicalSimplex.map θ x) = between t' u w' x := by
  simp only [between, ContinuousMap.coe_mk, ht, hw]

/-- The intervals of a strand grid read through a map. -/
theorem strandGrid_map_simplex (es : ∀ x, s (Canon.TopologicalSimplex.map θ x) = s' x)
    (eτ : ∀ x, τ (Canon.TopologicalSimplex.map θ x) = τ' x)
    (eυ : ∀ x, υ (Canon.TopologicalSimplex.map θ x) = υ' x) {k : Fin 2 → ℕ}
    (l l' : Fin (k 0 + 1) →o Fin 3) (e : Fin (k 1 + 1) →o Fin 2) (d : Fin 2) (i : Fin (k d + 1))
    (x : Canon.TopologicalSimplex n') :
    (strandGrid s τ υ l l' e).lo d i (Canon.TopologicalSimplex.map θ x) =
        (strandGrid s' τ' υ' l l' e).lo d i x ∧
      (strandGrid s τ υ l l' e).hi d i (Canon.TopologicalSimplex.map θ x) =
        (strandGrid s' τ' υ' l l' e).hi d i x := by
  fin_cases d
  · exact ⟨between_congr θ (eτ x) rfl, between_congr θ (eτ x) rfl⟩
  · have hc : centre s υ (e i) (Canon.TopologicalSimplex.map θ x) = centre s' υ' (e i) x :=
      between_congr θ (eυ x) (by simp [es x])
    exact ⟨congrArg (· - (1 / 1600 : ℝ)) hc, congrArg (· + (1 / 1600 : ℝ)) hc⟩

/-- Sheets far to the left read through a map. -/
theorem map_simplex_leftMember {hs : ∀ x, |s x| ≤ 1} {hs' : ∀ x, |s' x| ≤ 1}
    (es : ∀ x, s (Canon.TopologicalSimplex.map θ x) = s' x)
    (eυ : ∀ x, υ (Canon.TopologicalSimplex.map θ x) = υ' x) :
    (Generation.saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex 0 b))).map θ.op
        (leftMember hv s hs υ e f) = leftMember hv s' hs' υ' e f :=
  map_simplex_keptMember θ _ hs' es (fun _ ↦ rfl)
    (strandGrid_map_simplex θ es (fun _ ↦ rfl) eυ _ _ _)

/-- The sheet far to the right read through a map. -/
theorem map_simplex_rightMember {hs : ∀ x, |s x| ≤ 1} {hs' : ∀ x, |s' x| ≤ 1}
    (es : ∀ x, s (Canon.TopologicalSimplex.map θ x) = s' x)
    (eυ : ∀ x, υ (Canon.TopologicalSimplex.map θ x) = υ' x) :
    (Generation.saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex 0 b))).map θ.op
        (rightMember hv s hs υ e f) = rightMember hv s' hs' υ' e f :=
  map_simplex_keptMember θ _ hs' es (fun _ ↦ rfl)
    (strandGrid_map_simplex θ es (fun _ ↦ rfl) eυ _ _ _)

/-- The square left of the cut read through a map. -/
theorem map_simplex_leftSquare {hl : ∀ i, l i ≤ 1} {h : (∀ x, (υ x : ℝ) = 0) ∨ f 1 = none}
    {h' : (∀ x, (υ' x : ℝ) = 0) ∨ f 1 = none}
    (eυ : ∀ x, υ (Canon.TopologicalSimplex.map θ x) = υ' x) :
    (Generation.saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a b))).map θ.op
        (leftSquare hv j υ l hl e f h) = leftSquare hv j υ' l hl e f h' :=
  map_simplex_keptMember θ _ (abs_sideSign_le j) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (strandGrid_map_simplex θ (fun _ ↦ rfl) (fun _ ↦ rfl) eυ _ _ _)

/-- The square right of the cut read through a map. -/
theorem map_simplex_rightSquare {hl : ∀ i, 1 ≤ l i}
    (eυ : ∀ x, υ (Canon.TopologicalSimplex.map θ x) = υ' x) :
    (Generation.saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a b))).map θ.op
        (rightSquare hv j υ l hl e f) = rightSquare hv j υ' l hl e f :=
  map_simplex_keptMember θ _ (abs_sideSign_le j) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (strandGrid_map_simplex θ (fun _ ↦ rfl) (fun _ ↦ rfl) eυ _ _ _)

/-- The whole member read through a map. -/
theorem map_simplex_totalMember {hs : ∀ x, |s x| ≤ 1} {hs' : ∀ x, |s' x| ≤ 1}
    {hl : ∀ x i, l i = 1 → s x = 1 ∨ s x = -1} {hl' : ∀ x i, l i = 1 → s' x = 1 ∨ s' x = -1}
    (es : ∀ x, s (Canon.TopologicalSimplex.map θ x) = s' x) :
    (Generation.saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a b))).map θ.op
        (totalMember hv s hs l hl e f) = totalMember hv s' hs' l hl' e f :=
  map_simplex_keptMember θ _ hs' es (fun _ ↦ rfl)
    (strandGrid_map_simplex θ es (fun _ ↦ rfl) (fun _ ↦ rfl) _ _ _)

/-- The lines of moving strands at an end of the one-simplex. -/
theorem strandGrid_map_end (i : Fin 2) {k : Fin 2 → ℕ} (l l' l₂ : Fin (k 0 + 1) →o Fin 3)
    (e : Fin (k 1 + 1) →o Fin 2) (h : l₂ = (![l', l] : Fin 2 → _) i) (j : Fin 2) (d : Fin 2)
    (q : Fin (k d + 1)) (x : Canon.TopologicalSimplex 0) :
    (strandGrid (sideSign 1 j) progress (atEnd 1) l l' e).lo d q
        (Canon.TopologicalSimplex.map (SimplexCategory.δ i) x) =
      (strandGrid (sideSign 0 j) (atStart 0) (atEnd 0) l₂ l₂ e).lo d q x ∧
    (strandGrid (sideSign 1 j) progress (atEnd 1) l l' e).hi d q
        (Canon.TopologicalSimplex.map (SimplexCategory.δ i) x) =
      (strandGrid (sideSign 0 j) (atStart 0) (atEnd 0) l₂ l₂ e).hi d q x := by
  subst h
  fin_cases d
  · show between _ _ _ _ = between _ _ _ _ ∧ between _ _ _ _ = between _ _ _ _
    simp only [between, ContinuousMap.coe_mk, ContinuousMap.const_apply, progress_map, atStart]
    fin_cases i <;> simp
  · exact ⟨rfl, rfl⟩

/-- Moving strands at an end of the one-simplex. -/
theorem map_simplex_strandMember (i : Fin 2) {hl : ∀ q, l q ≤ 1 ∧ l' q ≤ 1}
    {l₂ : Fin (a + 1) →o Fin 3} {hl₂ : ∀ q, l₂ q ≤ 1 ∧ l₂ q ≤ 1}
    (h : l₂ = (![l', l] : Fin 2 → _) i) :
    (Generation.saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a 0))).map
        (SimplexCategory.δ i).op (strandMember hv j progress l l' hl f) =
      strandMember hv j (atStart 0) l₂ l₂ hl₂ f :=
  map_simplex_keptMember _ _ (abs_sideSign_le j) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (strandGrid_map_end i (k := fun d ↦ (cellIndex a 0 d).len) l l' l₂ (OrderHom.const _ 0) h j)

/-- The moving last strand at an end of the one-simplex. -/
theorem map_simplex_lastMember (i : Fin 2) {hl : ∀ q, 1 ≤ l q ∧ 1 ≤ l' q}
    {l₂ : Fin (a + 1) →o Fin 3} {hl₂ : ∀ q, 1 ≤ l₂ q ∧ 1 ≤ l₂ q} {hf : f 0 = none ∧ f 1 = none}
    (h : l₂ = (![l', l] : Fin 2 → _) i) :
    (Generation.saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a 0))).map
        (SimplexCategory.δ i).op (lastMember hv j progress l l' hl f hf) =
      lastMember hv j (atStart 0) l₂ l₂ hl₂ f hf :=
  map_simplex_keptMember _ _ (abs_sideSign_le j) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (strandGrid_map_end i (k := fun d ↦ (cellIndex a 0 d).len) l l' l₂ (OrderHom.const _ 0) h j)

/-- Still strands read through a map. -/
theorem map_simplex_strandMember_still {hl : ∀ q, l q ≤ 1 ∧ l q ≤ 1} :
    (Generation.saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a 0))).map θ.op
        (strandMember hv j (atStart n) l l hl f) =
      strandMember hv j (atStart n') l l hl f :=
  map_simplex_keptMember θ _ (abs_sideSign_le j) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (strandGrid_map_simplex θ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) _ _ _)

end CobordismLow.Sites.Exchange
