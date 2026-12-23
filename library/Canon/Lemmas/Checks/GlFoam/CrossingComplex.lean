/-
The complex of a drawn diagram with one crossing.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CancellationDiagram

/-!
# The complex of a crossing

The complex of a diagram with one crossing of strands of colour one has two terms: the state space
of the web with a thick edge and that of the oriented smoothing, which lies in homological degree
zero.  At a positive crossing the thick web comes first, one power of `q` above the smoothing, and
the differential is the unzip foam; at a negative crossing it comes second, one power of `q` below,
and the differential is the zip foam.  Both terms have the factor `q ^ ((N - 1) w)`, where `w` is
the sign of the crossing.

## Main definitions

* `Checks.CrossingComplex.oriented`, `Checks.CrossingComplex.thick`: the two resolutions.
* `Checks.CrossingComplex.chainEquiv`: the chains in the degree of one resolution only.

## Main results

* `Checks.CrossingComplex.exists_positive`: the complex of a positive crossing.
* `Checks.CrossingComplex.exists_negative`: the complex of a negative crossing.
-/

open GlFoam

namespace Checks.CrossingComplex

set_option maxSynthPendingDepth 3

variable {D : DrawnDiagram}

/-- The oriented smoothing at every crossing. -/
noncomputable def oriented (D : DrawnDiagram) : D.State := fun _ => 0

/-- The web with an edge of thickness two at every crossing of a diagram of colour one. -/
noncomputable def thick (hD : D.IsUncoloured) : D.State := fun c =>
  ⟨1, by simp [DrawnDiagram.leftColour, DrawnDiagram.rightColour, hD _]⟩

/-- All edges of the oriented smoothings have thickness one. -/
theorem thickness_oriented (hD : D.IsUncoloured)
    (i : Fin (D.resolution (oriented D)).numEdges) :
    (D.resolution (oriented D)).thickness i = 1 := by
  have h : ∀ x, D.pieceThickness (oriented D) x ≠ 0 → D.pieceThickness (oriented D) x = 1 := by
    rintro (e | ⟨c, j⟩)
    · by_cases he : D.IsPlain e <;> simp [DrawnDiagram.pieceThickness, he, hD _]
    · fin_cases j <;> simp [DrawnDiagram.pieceThickness, ladderLabel, DrawnDiagram.rung, oriented,
        DrawnDiagram.leftColour, DrawnDiagram.rightColour, hD _]
  exact h _ (D.pieceThickness_pieceAt _ i)

/-- The other web has an edge of thickness two at every crossing. -/
theorem exists_thickness_thick (hD : D.IsUncoloured) (c : Fin D.numCrossings) :
    ∃ i, (D.resolution (thick hD)).tail i = D.node c 4 ∧
      (D.resolution (thick hD)).head i = D.node c 7 ∧
      (D.resolution (thick hD)).thickness i = 2 := by
  have h : D.pieceThickness (thick hD) (.inr (c, 2)) = 2 := by
    simp [DrawnDiagram.pieceThickness, ladderLabel, DrawnDiagram.rung, thick,
      DrawnDiagram.leftColour, DrawnDiagram.rightColour, hD _]
  obtain ⟨i, hi⟩ := D.exists_pieceAt (r := thick hD) (x := .inr (c, 2)) (by simp [h])
  exact ⟨i, (congrArg D.pieceTail hi).trans rfl, (congrArg D.pieceHead hi).trans rfl,
    (congrArg (D.pieceThickness (thick hD)) hi).trans h⟩

/-- A diagram with one crossing has these two resolutions only. -/
theorem eq_oriented_or_eq_thick (hD : D.IsUncoloured) (h : D.numCrossings = 1) (r : D.State) :
    r = oriented D ∨ r = thick hD := by
  have : Subsingleton (Fin D.numCrossings) := by rw [h]; infer_instance
  let c : Fin D.numCrossings := ⟨0, h ▸ one_pos⟩
  have hr : (r c : ℕ) < 2 := by
    simpa [DrawnDiagram.leftColour, DrawnDiagram.rightColour, hD _] using (r c).isLt
  rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h0 | h1
  · exact .inl (funext fun d => Subsingleton.elim c d ▸ Fin.ext (Nat.lt_one_iff.1 h0))
  · exact .inr (funext fun d => Subsingleton.elim c d ▸ Fin.ext h1)

variable (N : ℕ) (k : Type) [CommRing k]

/-- In the homological degree of a single choice of resolutions the chains are the state space of
its web. -/
noncomputable def chainEquiv {i : ℤ} (r : D.State) (hr : D.stateDegree r = i)
    (h : ∀ r', D.stateDegree r' = i → r' = r) :
    D.Chain N k i ≃ₗ[SymPoly N k] StateSpace N k (D.resolution r) :=
  letI : Unique {r : D.State // D.stateDegree r = i} :=
    ⟨⟨⟨r, hr⟩⟩, fun r' => Subtype.ext (h r'.1 r'.2)⟩
  LinearEquiv.piUnique (SymPoly N k) _

variable {N k} {i i' : ℤ} {r r' : D.State} {hr : D.stateDegree r = i}
  {h : ∀ r', D.stateDegree r' = i → r' = r} {hr' : D.stateDegree r' = i'}
  {h' : ∀ r'', D.stateDegree r'' = i' → r'' = r'}

/-- Between two such degrees the differential is its part between the two resolutions. -/
theorem chainEquiv_differential (x : D.Chain N k i) :
    chainEquiv N k r' hr' h' (D.differential N k i i' x) =
      D.transition N k r r' (chainEquiv N k r hr h x) := by
  show D.differential N k i i' x ⟨r', hr'⟩ = D.transition N k r r' (x ⟨r, hr⟩)
  simp only [DrawnDiagram.differential, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]
  exact Finset.sum_eq_single (⟨r, hr⟩ : {r : D.State // D.stateDegree r = i})
    (fun s _ hs => absurd (Subtype.ext (h s.1 s.2)) hs) fun hs => absurd (Finset.mem_univ _) hs

/-- The degree of a chain in such a degree is that of its class, moved by the power of `q`. -/
theorem chainEquiv_mem_part (x : D.Chain N k i) (j : ℤ) :
    x ∈ D.chainPart N k i j ↔
      chainEquiv N k r hr h x ∈ StateSpace.part N k (D.resolution r) (j - D.stateShift N r) := by
  refine ⟨fun hx => hx ⟨r, hr⟩ trivial, fun hx s _ => ?_⟩
  obtain rfl : s = ⟨r, hr⟩ := Subtype.ext (h s.1 s.2)
  exact hx

variable (N k) (hD : D.IsUncoloured) (hn : D.numCrossings = 1) {c : Fin D.numCrossings}

include hn in
/-- The complex of a diagram with one crossing and with two resolutions, the second one step after
the first: two state spaces and the map of the elementary foam. -/
theorem exists_two_terms (s : D.IsStepAt c r r') (h : ∀ t, t = r ∨ t = r') {a a' : ℤ}
    (hi : D.stateDegree r = i) (hi' : D.stateDegree r' = i') (ha : D.stateShift N r = a)
    (ha' : D.stateShift N r' = a') :
    ∃ (e : D.Chain N k i ≃ₗ[SymPoly N k] StateSpace N k (D.resolution r))
      (e' : D.Chain N k i' ≃ₗ[SymPoly N k] StateSpace N k (D.resolution r')),
      (∀ x, e' (D.differential N k i i' x) = StateSpace.foamMap N k (D.stepFoam s) (e x)) ∧
        (∀ j x, x ∈ D.chainPart N k i j ↔
          e x ∈ StateSpace.part N k (D.resolution r) (j - a)) ∧
        (∀ j x, x ∈ D.chainPart N k i' j ↔
          e' x ∈ StateSpace.part N k (D.resolution r') (j - a')) ∧
        ∀ l, l ≠ i → l ≠ i' → Subsingleton (D.Chain N k l) := by
  subst hi hi' ha ha'
  have hne : D.stateDegree r' ≠ D.stateDegree r := by rw [D.stateDegree_step s]; simp
  have hsign : D.stepSign c r = 1 := by
    have : Subsingleton (Fin D.numCrossings) := by rw [hn]; infer_instance
    rw [DrawnDiagram.stepSign, Finset.sum_eq_zero fun d hd => absurd (Finset.mem_filter.1 hd).2
      (by rw [Subsingleton.elim d c]; exact lt_irrefl _)]
    simp
  refine ⟨chainEquiv N k r rfl fun t ht => (h t).resolve_right fun e => hne (e ▸ ht),
    chainEquiv N k r' rfl fun t ht => (h t).resolve_left fun e => hne (e ▸ ht).symm,
    fun x => ?_, fun j x => chainEquiv_mem_part x j, fun j x => chainEquiv_mem_part x j,
    fun l hl hl' => @Pi.instSubsingleton _ _ fun t => ?_⟩
  · rw [chainEquiv_differential, DrawnDiagram.transition_of_step N k s, hsign, one_smul]
  · rcases h t.1 with e | e
    exacts [absurd (e ▸ t.2).symm hl, absurd (e ▸ t.2).symm hl']

include hn in
/-- The homological degrees and the powers of `q` of the two resolutions of a crossing. -/
theorem degree_and_shift (c : Fin D.numCrossings) :
    (D.stateDegree (oriented D) = 0 ∧ D.stateDegree (thick hD) = -D.crossingSign c) ∧
      D.stateShift N (oriented D) = D.crossingSign c * (N - 1) ∧
      D.stateShift N (thick hD) = D.crossingSign c * N := by
  have : Subsingleton (Fin D.numCrossings) := by rw [hn]; infer_instance
  have h : ∀ F : Fin D.numCrossings → ℤ, ∑ d, F d = F c := fun F =>
    Finset.sum_eq_single c (fun d _ hd => absurd (Subsingleton.elim d c) hd)
      fun hc => absurd (Finset.mem_univ c) hc
  simp [DrawnDiagram.stateDegree, DrawnDiagram.stateShift, h, oriented, thick,
    DrawnDiagram.baseShift, DrawnDiagram.leftColour, DrawnDiagram.rightColour, hD _]

include hn in
/-- **The complex of a positive crossing**: the web with a thick edge in degree `-1`, one power of
`q` above the oriented smoothing in degree `0`, and the unzip foam between them. -/
theorem exists_positive (hc : D.IsPositive c) :
    ∃ (s : D.IsStepAt c (thick hD) (oriented D))
      (e : D.Chain N k (-1) ≃ₗ[SymPoly N k] StateSpace N k (D.resolution (thick hD)))
      (e' : D.Chain N k 0 ≃ₗ[SymPoly N k] StateSpace N k (D.resolution (oriented D))),
      (∀ x, e' (D.differential N k (-1) 0 x) = StateSpace.foamMap N k (D.stepFoam s) (e x)) ∧
        (∀ j x, x ∈ D.chainPart N k (-1) j ↔
          e x ∈ StateSpace.part N k (D.resolution (thick hD)) (j - ((N - 1) + 1))) ∧
        (∀ j x, x ∈ D.chainPart N k 0 j ↔
          e' x ∈ StateSpace.part N k (D.resolution (oriented D)) (j - (N - 1))) ∧
        ∀ i, i ≠ -1 → i ≠ 0 → Subsingleton (D.Chain N k i) := by
  have hs : D.crossingSign c = 1 := if_pos hc
  obtain ⟨⟨h0, h1⟩, s0, s1⟩ := degree_and_shift N hD hn c
  rw [hs] at h1 s0 s1
  have : Subsingleton (Fin D.numCrossings) := by rw [hn]; infer_instance
  have s : D.IsStepAt c (thick hD) (oriented D) :=
    ⟨fun d hd => absurd (Subsingleton.elim d c) hd, by rw [if_pos hc]; rfl⟩
  exact ⟨s, exists_two_terms N k hn s (fun t => (eq_oriented_or_eq_thick hD hn t).symm) h1 h0
    (s1.trans (by ring)) (s0.trans (by ring))⟩

include hn in
/-- **The complex of a negative crossing**: the oriented smoothing in degree `0`, the web with a
thick edge in degree `1`, one power of `q` below it, and the zip foam between them. -/
theorem exists_negative (hc : ¬ D.IsPositive c) :
    ∃ (s : D.IsStepAt c (oriented D) (thick hD))
      (e : D.Chain N k 0 ≃ₗ[SymPoly N k] StateSpace N k (D.resolution (oriented D)))
      (e' : D.Chain N k 1 ≃ₗ[SymPoly N k] StateSpace N k (D.resolution (thick hD))),
      (∀ x, e' (D.differential N k 0 1 x) = StateSpace.foamMap N k (D.stepFoam s) (e x)) ∧
        (∀ j x, x ∈ D.chainPart N k 0 j ↔
          e x ∈ StateSpace.part N k (D.resolution (oriented D)) (j - -(N - 1))) ∧
        (∀ j x, x ∈ D.chainPart N k 1 j ↔
          e' x ∈ StateSpace.part N k (D.resolution (thick hD)) (j - (-(N - 1) - 1))) ∧
        ∀ i, i ≠ 0 → i ≠ 1 → Subsingleton (D.Chain N k i) := by
  have hs : D.crossingSign c = -1 := if_neg hc
  obtain ⟨⟨h0, h1⟩, s0, s1⟩ := degree_and_shift N hD hn c
  rw [hs] at h1 s0 s1
  have : Subsingleton (Fin D.numCrossings) := by rw [hn]; infer_instance
  have s : D.IsStepAt c (oriented D) (thick hD) :=
    ⟨fun d hd => absurd (Subsingleton.elim d c) hd, by rw [if_neg hc]; rfl⟩
  exact ⟨s, exists_two_terms N k hn s (eq_oriented_or_eq_thick hD hn) h0 (h1.trans (by ring))
    (s0.trans (by ring)) (s1.trans (by ring))⟩

end Checks.CrossingComplex
