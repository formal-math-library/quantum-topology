import Canon.CobordismSingularities.Proofs.Excision.Config
import Canon.Lemmas.CobordismSingularities.Coordinates

/-!
# Collar widths over compact times and segments to the walls

The collars of a configuration have one width over each compact set of times and parameters of
its box.  Within this width the segment in a radial coordinate from a point to the wall lies in
the same part and has the value of the point: the cone on a link does not see the radial.

## Main results

* `CobordismSingularities.Excision.IsConfigPart.exists_collarWidth`: one width.
* `CobordismSingularities.Excision.IsConfigPart.exists_segment`: segments to the walls.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.Opens (value)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

variable {n k m : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (configType X)) m K a} {β : Fin m}

/-- **One width.** Over a compact set of times and parameters in the box all collars of a part
have one width. -/
theorem IsConfigPart.exists_collarWidth (hσ : IsConfigPart σ β)
    {T : Set ((Fin n → ℝ) × Canon.TopologicalSimplex a.len)} (hT : IsCompact T)
    (hbox : T ⊆ σ.family.intervals.box) :
    ∃ c, 0 < c ∧ ∀ (i : Fin k) (z : Point n a.len × ConfigValue X), timeParam z.1 ∈ T →
      codim z.2 ≤ i → z.1.1.1 (radialCoord k i) < c →
        (z ∈ strata σ β ↔ z ∈ coneSet i (strata σ β)) := by
  have hlevel : ∀ i : Fin k, ∃ c, 0 < c ∧ ∀ z : Point n a.len × ConfigValue X, timeParam z.1 ∈ T →
      codim z.2 ≤ i → z.1.1.1 (radialCoord k i) < c →
        (z ∈ strata σ β ↔ z ∈ coneSet i (strata σ β)) := fun i ↦ by
    refine hT.induction_on (p := fun s ↦ ∃ c, 0 < c ∧ ∀ z : Point n a.len × ConfigValue X,
        timeParam z.1 ∈ s → codim z.2 ≤ i → z.1.1.1 (radialCoord k i) < c →
          (z ∈ strata σ β ↔ z ∈ coneSet i (strata σ β)))
      ⟨1, one_pos, fun _ h ↦ absurd h (notMem_empty _)⟩
      (fun s t hst ⟨c, hc, h⟩ ↦ ⟨c, hc, fun z hz ↦ h z (hst hz)⟩)
      (fun s t ⟨c, hc, h⟩ ⟨c', hc', h'⟩ ↦ ⟨min c c', lt_min hc hc', fun z hz hi hr ↦
        hz.elim (fun hs ↦ h z hs hi (hr.trans_le (min_le_left _ _)))
          fun ht ↦ h' z ht hi (hr.trans_le (min_le_right _ _))⟩)
      fun q hq ↦ ?_
    obtain ⟨O, hO, hqO, c, hc, h⟩ := hσ.collar i q (hbox hq)
    exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hqO), c, hc, h⟩
  choose c hc h using hlevel
  refine ⟨Finset.univ.inf' Finset.univ_nonempty fun o : Option (Fin k) ↦ o.elim 1 c, ?_,
    fun i z hz hi hr ↦ h i z hz hi (hr.trans_le (Finset.inf'_le
      (fun o : Option (Fin k) ↦ o.elim 1 c) (Finset.mem_univ (some i))))⟩
  refine (Finset.lt_inf'_iff _).2 fun o _ ↦ ?_
  cases o with
  | none => exact one_pos
  | some i => exact hc i

/-- The configuration coordinates of a point with the radial coordinate of one level replaced. -/
def setRadial (n k : ℕ) (i : ℕ) (y : ℕ → ℝ) (r : ℝ) : ℕ → ℝ :=
  Function.update y (n + 2 + radialCoord k i) r

/-- Replacing a radial coordinate is continuous in it. -/
theorem continuous_setRadial (i : ℕ) (y : ℕ → ℝ) : Continuous (setRadial n k i y) :=
  continuous_const.update _ continuous_id

/-- **Segments to the walls.** Within a collar the segment in the radial coordinate lies in the
part and keeps the value. -/
theorem IsConfigPart.exists_segment (hσ : IsConfigPart σ β) (hk : k ≤ n) {i : Fin k}
    {p : σ.family.total}
    (hp : p.1 ∈ σ.family.part β) (hi : codim (value σ p) ≤ i) {c : ℝ}
    (hc : ∀ z : Point n a.len × ConfigValue X, timeParam z.1 = timeParam p.1 →
      codim z.2 ≤ i → z.1.1.1 (radialCoord k i) < c →
        (z ∈ strata σ β ↔ z ∈ coneSet i (strata σ β)))
    (hr : |coordPart n p.1.1.1 (radialCoord k i)| < c) {r : ℝ} (hrc : |r| < c) :
    ∃ h : ((setRadial n k i p.1.1.1 r, p.1.1.2), p.1.2) ∈ σ.family.part β,
      value σ ⟨_, σ.family.mem_total_of_mem_part h⟩ = value σ p := by
  let v := value σ p
  let x := foldedCoord p.1.1.1 v
  have hlt : radialCoord k i < k - codim v := by
    have := i.isLt
    have hi' : codim v ≤ i := hi
    unfold radialCoord
    omega
  have hxr : x (radialCoord k i) = |coordPart n p.1.1.1 (radialCoord k i)| := if_pos hlt
  obtain ⟨zS, hS, lab, hlab, j, zE, hE, r₀, hr₀, h₁, h₂, h₃⟩ :=
    (hc (((x, p.1.1.2), p.1.2), v) rfl hi
      (show x (radialCoord k i) < c by rw [hxr]; exact hr)).1 ⟨p.1, hp, rfl⟩
  simp only [Prod.ext_iff] at h₁
  let x' := Function.update x (radialCoord k i) |r|
  have hx' : x' = Pi.single (radialCoord k i) |r| +
      (linkEmb k i zE.1.1.1 + zS.1.1.1) +
        -Pi.single (radialCoord k i) ((linkEmb k i zE.1.1.1 + zS.1.1.1) (radialCoord k i)) := by
    funext q
    by_cases hq : q = radialCoord k i
    · subst hq
      simp only [x', Function.update_self, Pi.add_apply, Pi.single_eq_same, Pi.neg_apply]
      ring
    · have hxq : x q = _ := congrFun h₁.1.1 q
      simp [x', Function.update_of_ne hq, hxq, Pi.single_eq_of_ne hq]
  have hzero : (linkEmb k i zE.1.1.1 + zS.1.1.1) (radialCoord k i) = 0 := by
    have h₄ : linkEmb k i zE.1.1.1 (radialCoord k i) = 0 := linkEmb_eq_zero
      (fun q ↦ linkCoord_ne_radialCoord i.isLt q) _
    obtain ⟨q, hq, rfl⟩ := hS
    have hcod : codim (value σ ⟨q, σ.family.mem_total_of_mem_part hq⟩) = (i : ℕ) + 1 := by
      show (((value σ ⟨q, _⟩).1.ofTopology.1 : Fin (k + 1)) : ℕ) = (i : ℕ) + 1
      rw [hlab]
      rfl
    have hns : ¬ radialCoord k i < k - ((i : ℕ) + 1) := by unfold radialCoord; omega
    have h₅ : coordPart n q.1.1 (radialCoord k i) = 0 :=
      hσ.support ⟨q, σ.family.mem_total_of_mem_part hq⟩ hq _ (by
        rw [hcod]
        rintro (h | ⟨h, -⟩)
        · exact hns h
        · unfold radialCoord at h
          have := i.isLt
          omega)
    show linkEmb k i zE.1.1.1 (radialCoord k i) + foldedCoord q.1.1 _ (radialCoord k i) = 0
    simp only [h₄, zero_add, foldedCoord, fold, hcod, if_neg hns, h₅]
  rw [hzero, Pi.single_zero, neg_zero, add_zero, ← add_assoc] at hx'
  obtain ⟨q, hq, hqe⟩ := (hc (((x', p.1.1.2), p.1.2), v) rfl hi
    (show x' (radialCoord k i) < c by simpa [x'] using hrc)).2
      ⟨zS, hS, lab, hlab, j, zE, hE, |r|, abs_nonneg r,
        Prod.ext (Prod.ext hx' h₁.1.2) h₁.2, h₂, h₃⟩
  have hv : value σ ⟨q, σ.family.mem_total_of_mem_part hq⟩ = v :=
    (congrArg Prod.snd hqe).symm
  have hstand : IsStandIn n (codim v) (setRadial n k i p.1.1.1 r) := by
    have h := hσ.standIn p hp
    have hne : ∀ q, q < n + 2 → setRadial n k i p.1.1.1 r q = p.1.1.1 q := fun q hq ↦
      Function.update_of_ne (by omega) _ _
    have hj : codim v < n := lt_of_le_of_lt hi (i.isLt.trans_le hk)
    refine ⟨?_, ?_, fun q hq hq' ↦ (hne q hq').trans (h.rest q hq hq')⟩
    · rw [hne 0 (by omega)]
      exact h.tag
    · rw [← h.sphere]
      exact Finset.sum_congr rfl fun q hq ↦ by
        rw [hne (q + 1) (by rw [Finset.mem_range] at hq; omega)]
  have hfold : foldedCoord (setRadial n k i p.1.1.1 r) v = x' := by
    funext q
    have hcp : coordPart n (setRadial n k i p.1.1.1 r) q =
        Function.update (coordPart n p.1.1.1) (radialCoord k i) r q := by
      unfold coordPart setRadial
      by_cases hq : q = radialCoord k i
      · subst hq
        simp
      · rw [Function.update_of_ne hq, Function.update_of_ne (by omega)]
    unfold foldedCoord fold
    by_cases hq : q = radialCoord k i
    · subst hq
      simp [x', hcp, hlt]
    · simp [x', x, foldedCoord, fold, hcp, Function.update_of_ne hq]
  obtain ⟨h, hval⟩ := hσ.invariant ⟨q, σ.family.mem_total_of_mem_part hq⟩ hq
    (setRadial n k i p.1.1.1 r) (by rw [hv]; exact hstand)
    (by rw [hv, hfold]; exact (congrArg (fun z ↦ z.1.1.1) hqe :).trans (by rw [hv]))
  have hpt : ((setRadial n k i p.1.1.1 r, q.1.2), q.2) =
      (((setRadial n k i p.1.1.1 r, p.1.1.2), p.1.2) : Point n a.len) :=
    Prod.ext (Prod.ext rfl (congrArg (fun z ↦ z.1.1.2) hqe :).symm)
      (congrArg (fun z ↦ z.1.2) hqe :).symm
  refine ⟨hpt ▸ h, ?_⟩
  rw [show value σ p = v from rfl, ← hv, ← hval]
  exact congrArg (value σ) (Subtype.ext hpt.symm)

end CobordismSingularities.Excision
