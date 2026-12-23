import Canon.CobordismSingularities.Structured.Datum

/-!
# Completion of a datum by an empty stratum

A datum of length `k < n` is the shorter datum of one of length `k + 1` without labels in the new
codimension (Remark 4.3.4 of Lurie).

## Main results

* `CobordismSingularities.StructuredSingularityDatum.exists_below_eq`: the completion.
-/

open Bundle HigherBord

open scoped ContDiff

namespace CobordismSingularities.StructuredSingularityDatum

variable {n k : ℕ}

/-- **Completion.** Every datum of length `k < n` is the shorter datum of one of length `k + 1`
whose space of labels of codimension `k + 1` is empty. -/
theorem exists_below_eq (hk : k + 1 ≤ n) (Y : StructuredSingularityDatum n k) :
    ∃ X : StructuredSingularityDatum n (k + 1),
      X.below = Y ∧ IsEmpty (X.bundle (Fin.last (k + 1))).Base := by
  obtain ⟨hk', B', L, W, hL, hW, hC⟩ := Y
  suffices h : ∀ B : ∀ j : Fin (k + 2), StratumBundle (n - (j : ℕ)),
      (fun j : Fin (k + 1) => B (j.castLE (Nat.le_succ (k + 1)))) = B' →
      IsEmpty (B (Fin.last (k + 1))).Base →
      ∃ X : StructuredSingularityDatum n (k + 1),
        X.below = ⟨hk', B', L, W, hL, hW, hC⟩ ∧ IsEmpty (X.bundle (Fin.last (k + 1))).Base by
    refine h (Fin.lastCases
      { Base := Empty
        Fiber := Trivial Empty
          (EuclideanSpace ℝ (Fin (n - ((Fin.last (k + 1) : Fin (k + 2)) : ℕ)))) } B') ?_ ?_
    · exact funext fun j => Fin.lastCases_castSucc (i := j)
    · rw [Fin.lastCases_last]
      exact inferInstanceAs (IsEmpty Empty)
  intro B hB hE
  subst hB
  suffices h : ∀ (L' : ∀ (i : Fin (k + 1)) (j : Fin ((i : ℕ) + 1)),
        Set ((PointVector × (ℝ × (B i.succ).Total)) ×
          (B (j.castLE (Nat.succ_le_succ i.isLt.le))).Total))
      (W' : ∀ (i : Fin (k + 1)) (i' : Fin (i : ℕ)) (_ : Fin ((i' : ℕ) + 1)),
        Set ((((B i.succ).Base × PointVector) × PointVector) × PointVector)),
      (fun (i : Fin k) (j : Fin ((i : ℕ) + 1)) => L' i.castSucc j) = L →
      (fun (i : Fin k) (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)) => W' i.castSucc i' j) = W →
      ∃ X : StructuredSingularityDatum n (k + 1),
        X.below = ⟨hk', fun j => B (j.castLE (Nat.le_succ (k + 1))), L, W, hL, hW, hC⟩ ∧
          IsEmpty (X.bundle (Fin.last (k + 1))).Base by
    refine h (Fin.lastCases (fun _ => ∅) fun i => L i) (Fin.lastCases (fun _ _ => ∅) fun i => W i)
      ?_ ?_
    · funext i j
      exact congrFun (Fin.lastCases_castSucc (i := i)) j
    · funext i i' j
      exact congrFun (congrFun (Fin.lastCases_castSucc (i := i)) i') j
  intro L' W' hL' hW'
  subst hL' hW'
  have hlink : ∀ j (z : (PointVector × (ℝ × (B (Fin.last k).succ).Total)) ×
      (B (Fin.castLE (Nat.succ_le_succ (Fin.last k).isLt.le) j)).Total), False :=
    fun j z => hE.false z.1.2.2.proj
  refine ⟨{ length_le := hk
            bundle := B
            link := L'
            linkWall := W'
            isLink := Fin.lastCases (fun α => (hE.false α.proj).elim) fun i α => hL i α
            isLinkBundle := Fin.lastCases ?_ fun i => hW i }, rfl, hE⟩
  refine ⟨fun j => ?_, fun i' j => ⟨fun q => (hE.false q.1.1).elim, ?_, ?_⟩,
    fun i' j w => (hE.false w.1.1.1).elim, fun x₀ => (hE.false x₀).elim⟩
  · have hq : ∀ q : PointVector × (ℝ × (B (Fin.last k).succ).Total), False :=
      fun q => hE.false q.2.2.proj
    exact ⟨fun q => (hq q.1).elim, continuous_of_const fun q => (hq q.1).elim,
      Set.ext fun z => (hlink j z).elim⟩
  · exact Set.ext fun w => (hE.false w.1.1.1).elim
  · exact fun q => (hE.false q.1.1).elim

end CobordismSingularities.StructuredSingularityDatum
