import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.ExchangePath
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.ExchangeFaces
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.SquareBoundary

/-!
# The saddle alone beside the cut ends the path from a pair

Left of the cut and without the further sheet the member of the strands over the two levels is,
read over the unit cell, the side of the saddle passing a cusp at which the path from the box of a
cancelling pair ends.

## Main results

* `CobordismLow.Sites.Exchange.map_squareProj_leftSquare`: the member is the side of the saddle.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace CobordismLow.Sites.Exchange

variable {v : Fin 2 → Fin 2 → ℝ} (hv : LinearIndependent ℝ v)

/-- The lines and levels of the strands left of the cut are those of the left box. -/
theorem leftGrid_eq_strandGrid (j : Fin 2) (d : Fin 2) (i : Fin 2)
    (p : Canon.TopologicalSimplex 0) :
    let D := strandGrid (k := fun d ↦ (cellIndex 1 1 d).len) (sideSign 0 j) (atStart 0)
      (atStart 0) (Fin.castSuccOrderEmb : Fin 2 ↪o Fin 3).toOrderHom
      (Fin.castSuccOrderEmb : Fin 2 ↪o Fin 3).toOrderHom OrderHom.id
    let σ := fun d ↦ ((squareProj (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).2.unop d).toOrderHom
    (leftGrid (Canon.TopologicalSimplex 0)).lo d i p = D.lo d (σ d i) p ∧
      (leftGrid (Canon.TopologicalSimplex 0)).hi d i p = D.hi d (σ d i) p := by
  fin_cases d
  · fin_cases i <;> norm_num [leftGrid, boxGrid, strandGrid, between, atStart, lineLo, lineHi,
      squareProj, Local.vertexIndex, cellIndex] <;> exact ⟨rfl, rfl⟩
  · show (leftGrid (Canon.TopologicalSimplex 0)).lo 1 i p =
        centre (sideSign 0 j) (atStart 0) i p - 1 / 1600 ∧
      (leftGrid (Canon.TopologicalSimplex 0)).hi 1 i p =
        centre (sideSign 0 j) (atStart 0) i p + 1 / 1600
    fin_cases i <;> norm_num [leftGrid, boxGrid, between, centre, atStart]

/-- **Left of the cut the saddle alone is the side of the saddle passing a cusp.** -/
theorem map_squareProj_leftSquare (j : Fin 2)
    {hl : ∀ i, (Fin.castSuccOrderEmb : Fin 2 ↪o Fin 3).toOrderHom i ≤ 1}
    {h : (∀ x, (atStart 0 x : ℝ) = 0) ∨
      (![none, some 0, some 0] : Fin 3 → Option (Fin 1)) 1 = none} :
    ((Opens.fieldBord Framed.labelType).map (squareProj (𝟙 ⦋1⦌) (𝟙 ⦋1⦌))).app (op ⦋0⦌)
        (leftSquare hv j (atStart 0) (Fin.castSuccOrderEmb : Fin 2 ↪o Fin 3).toOrderHom hl
          OrderHom.id ![none, some 0, some 0] h).1 =
      BirthPath.sideMember (endSign_eq j) hv 1 := by
  have hS := isStrip_cutLeft (r := ContinuousMap.const (Canon.TopologicalSimplex 0) (1 : ℝ))
    (s := sideSign 0 j) (τ := atStart 0) (υ := atStart 0) (k := fun d ↦ (cellIndex 1 1 d).len)
    (l := (Fin.castSuccOrderEmb : Fin 2 ↪o Fin 3).toOrderHom)
    (l' := (Fin.castSuccOrderEmb : Fin 2 ↪o Fin 3).toOrderHom) (e := OrderHom.id)
    (fun _ ↦ rfl) (sideSign_eq j) fun i ↦ ⟨hl i, hl i⟩
  have hspan := span_subset_of_reindex (D' := leftGrid (Canon.TopologicalSimplex 0))
    (leftGrid_eq_strandGrid j)
  have hA := isAdmissible_cutLeft (r := ContinuousMap.const (Canon.TopologicalSimplex 0) (1 : ℝ))
    (s := sideSign 0 j) (M := ContinuousMap.const _ v) (τ := atStart 0) (υ := atStart 0)
    (k := fun d ↦ (cellIndex 1 1 d).len)
    (l := (Fin.castSuccOrderEmb : Fin 2 ↪o Fin 3).toOrderHom)
    (l' := (Fin.castSuccOrderEmb : Fin 2 ↪o Fin 3).toOrderHom) (e := OrderHom.id)
    (f := ![none, some 0, some 0]) (fun _ ↦ rfl) (sideSign_eq j) (fun i ↦ ⟨hl i, hl i⟩)
    (fun _ ↦ hv) rfl h
  have hlab : labelFun (m := 1) (m' := 1) (squareProj (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).1 0 = some 0 :=
    labelFun_id _
  refine (Opens.fieldBord_map_apply _ _).trans
    (hA.reindex_labelled _ _ _ _ _ ?_ hspan fun q hq β ↦ ⟨?_, ?_⟩)
  · refine funext fun d ↦ IntervalFamily.ext (funext fun i ↦ funext fun x ↦ ?_)
      (funext fun i ↦ funext fun x ↦ ?_)
    · exact (leftGrid_eq_strandGrid j d i x).1.trans (by simp [IntervalGrid.reindex,
        IntervalFamily.reindex, Canon.TopologicalSimplex.map_id])
    · exact (leftGrid_eq_strandGrid j d i x).2.trans (by simp [IntervalGrid.reindex,
        IntervalFamily.reindex, Canon.TopologicalSimplex.map_id])
  · rintro ⟨i, -, hi, hf⟩
    refine ⟨0, Subsingleton.elim (α := Fin 1) _ _,
      show -1 / 2 < sideSign 0 j q.2 * q.1 1 from ?_⟩
    fin_cases i
    · exact absurd rfl hf
    · exact hi.1
    · exact (by norm_num : (-1 / 2 : ℝ) < 4).trans hi
  · rintro ⟨-, -, hq'⟩
    obtain ⟨i, hi⟩ := hS.exists_mem_band (hspan _ hq)
    fin_cases i
    · exact (lt_asymm (α := ℝ) hq' hi).elim
    · exact ⟨1, hlab.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _)), hi,
        Option.some_ne_none _⟩
    · exact ⟨2, hlab.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _)), hi,
        Option.some_ne_none _⟩

end CobordismLow.Sites.Exchange
