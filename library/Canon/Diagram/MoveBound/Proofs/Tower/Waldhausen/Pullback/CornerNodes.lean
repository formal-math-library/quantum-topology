/-
The corners of a cut complex as nodes of the split graph.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.NodePlaces

/-!
# Corners and nodes

Every mark of a cell of the cut is at a tail in the cell, the sides of a point close onto the point,
and the nodes on one plane of a cell are joined on one side of the surface.

## Main results

* `LowDimensionalTopology.Tower.eqvGen_beside`: the nodes on one plane are joined on one side of the surface.
* `LowDimensionalTopology.Tower.collapseMark_nodePlace_inl`: both sides of a point close onto the point.

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern
open NormalSurfaces.Knottedness.Simplicial (apex far)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {n N : ℕ} {V : Fin n → Fin 4 → Fin N} {x : Fin n × Fin 10 → ℕ} {h : IsStageData V}
  {P : h.simplicialComplex.Pattern} {s : Point P.count → Bool}

/-! ### The corners of cells -/

section Corners

variable (hx : IsLabelledNumbers V x) (hcount : ∀ d, P.count d + 1 = dartGaps x d)

include hx hcount in
/-- **Every mark of a cell is at a tail in the cell.** -/
theorem exists_cutDart_of_mark (c : Σ t, Position x t) (j : CutCorner (positionCuts c.2)) :
    ∃ w : P.CutDart, cutCell x w = c ∧ cutBary x w = positionPoint c j := by
  have hb : positionPoint c j ∈ cutBody (fullCuts c.2) :=
    cutBody_fullCuts c.2 ▸ cutPoint_mem_cutBody j
  obtain ⟨a, b, r, hab, he, hr⟩ : ∃ (a b : Fin 4) (r : ℝ), a ≠ b ∧
      positionPoint c j = edgePoint a b r ∧ (r = 0 ∨
        ∃ q, cutForm (fullCuts c.2) (.inr q) (positionPoint c j) = 0) := by
    rcases j with ⟨a, ha⟩ | ⟨⟨q, a, b⟩, hq⟩
    · obtain ⟨b, hb⟩ := exists_ne a
      exact ⟨a, b, 0, hb.symm, by simp [positionPoint, cutPoint, edgePoint], Or.inl rfl⟩
    · have hab : a ≠ b := by rintro rfl; linarith [hq.1, hq.2.1]
      set y := positionPoint c (.inr ⟨(q, a, b), hq⟩) with hy
      obtain ⟨e₁, e₂, e₃⟩ := edgePoint_apply hab (y b)
      have hoff : ∀ e, e ≠ a → e ≠ b → y e = 0 := (edgeZero_apply hab).2.2
      have hsum : y a + y b = 1 := by
        rw [← show ∑ e, y e = 1 from cutPoint_mem _, ← Finset.sum_pair (f := y) hab]
        refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
        exact hoff e he.1 he.2
      refine ⟨a, b, y b, hab, funext fun e => ?_, Or.inr ⟨q.1, ?_⟩⟩
      · rcases eq_or_ne e a with rfl | ha
        · rw [e₁]; linarith
        rcases eq_or_ne e b with rfl | hb
        · rw [e₂]
        · rw [hoff e ha hb, e₃ e ha hb]
      · rw [cutForm_fullCuts_side]
        exact (cutForm_cutPoint (.inr ⟨(q, a, b), hq⟩) (.inr q)).1 (by simp [cutSides])
  rw [he] at hb hr
  obtain ⟨j', hj'⟩ := exists_cutPoint_edgePoint hx.numbers hab hb hr
  obtain ⟨w, hw, e⟩ := exists_cutDart hx hcount c j'
  exact ⟨w, hw, e.trans (hj'.trans he.symm)⟩

variable (harc : ∀ p : Point P.count, ∃ (k : Fin 7) (j : ℕ),
  j < x ((dartEquiv h p.1).1, k.castLE (by norm_num)) ∧
  ∀ q ∈ [p, P.arc p], discLevel x (dartEquiv h p.1).1 k
    (edgePoint (dartEquiv h q.1).2.1 (far (dartEquiv h q.1).2)
      ((q.2.1 + 1 : ℕ) / (P.count q.1 + 1 : ℕ))) = j + 1)
include hx hcount harc

/-- **Every tail is a mark of its cell.** -/
theorem exists_positionPoint_cutBary (u : P.CutDart) :
    ∃ j : CutCorner (positionCuts (cutCell x u).2),
      positionPoint (cutCell x u) j = cutBary x u := by
  obtain ⟨j, hj, -⟩ := exists_cutCorner hx hcount harc u
  have hb := cutBary_mem_cell hx hcount harc u
  rw [cutBody_fullCuts] at hb
  suffices hK : placeMap V (cutTet u) (cutBary x u) ∈ cutMarks V x by
    obtain ⟨j', hj'⟩ := (hx.isCellFamily.corners (cutCell x u)).superset
      ⟨hK, cutBary x u, ⟨hb.1, hb.2⟩, rfl⟩
    exact ⟨j', placeMap_injective hx.label_injective _ hj'⟩
  rw [← hj]
  clear hj hb
  rcases j with ⟨a, ha⟩ | ⟨⟨q, a, b⟩, ha, hb', hq⟩
  · exact Or.inl ⟨V (cutTet u) a, funext fun v => by
      simp [placeMap, cutPoint, Pi.single_apply, ite_apply]⟩
  · have hab : a ≠ b := by rintro rfl; linarith
    refine Or.inr ⟨⟨V (cutTet u) a, V (cutTet u) b, fun v hva hvb => ?_⟩, cutTet u,
      ⟨_, mem_stdSimplex_of_mem_cutBody (cutPoint_mem_cutBody (.inr ⟨(q, a, b), ha, hb', hq⟩))⟩,
      mem_flatBand_of_fullCuts
        ((cutForm_cutPoint (.inr ⟨(q, a, b), ha, hb', hq⟩) (.inr q)).1 (by simp [cutSides])), rfl⟩
    by_cases hex : ∃ c, V (cutTet u) c = v
    · obtain ⟨c, rfl⟩ := hex
      rw [placeMap_apply_label hx.label_injective]
      exact (edgeZero_apply hab).2.2 c (fun e => hva (e ▸ rfl)) fun e => hvb (e ▸ rfl)
    · push Not at hex
      exact placeMap_apply_of_notMem _ _ hex

omit hcount harc in
/-- A moved mark is on the edge of the mark. -/
theorem middlePoint_apply_eq_zero (c : Σ t, Position x t) (j : CutCorner (positionCuts c.2))
    {e : Fin 4} (he : positionPoint c j e = 0) : middlePoint hx.numbers c.2 j e = 0 :=
  (isCornerModel_middle hx.numbers c.2).corner_zero j (.inl e) (by_contra fun hn =>
    (((hx.isCellFamily.model c).corner_pos j (.inl e) hn).ne' he))

variable (hs : P.IsCoorientation s)

/-- **Both sides of a point close onto the point.** -/
theorem collapseMark_nodePlace_inl (p : Point P.count) (b : Bool) :
    collapseMark hx (nodePlace x s (.inl (p, b))) = midPlace x p := by
  obtain ⟨h₀, h₁⟩ := sideQuarter_bound (s := s) hcount (p, b)
  obtain ⟨w, hw, hw'⟩ : ∃ w : P.CutDart, cutTet w = (dartEquiv h p.1).1 ∧
      cutBary x w = dartPoint x p.1 (sideQuarter s (p, b)) := by
    by_cases hb : b = s p
    · exact ⟨.seg p.place, rfl, by
        simp [cutBary, cutStep, Point.place, sideQuarter, hb,
          show 4 * (p.2.1 + 1) + 1 = 4 * p.2.1 + 5 by ring]⟩
    · exact ⟨.along p, rfl, by simp [cutBary, cutStep, sideQuarter, hb]⟩
  obtain ⟨j, hj⟩ := exists_positionPoint_cutBary hx hcount harc w
  have hpl : nodePlace x s (.inl (p, b)) =
      placeMap V (cutTet w) (positionPoint (cutCell x w) j) := by
    rw [hj, hw', hw]; rfl
  rw [hpl, show collapseMark hx (placeMap V (cutTet w) (positionPoint (cutCell x w) j)) =
    placeMap V (cutTet w) (middlePoint hx.numbers (cutCell x w).2 j) from
      collapseMark_corner hx (cutCell x w) j, hw, midPlace]
  refine congrArg _ ?_
  set z := (dartEquiv h p.1).2 with hz
  have hne : z.1 ≠ far z := (Simplicial.ends_ne _).1
  obtain ⟨e₁, e₂, e₃⟩ := edgePoint_apply hne ((sideQuarter s (p, b) : ℝ) / (4 * dartGaps x p.1))
  obtain ⟨f₁, f₂, f₃⟩ := edgePoint_apply hne (((4 * p.2.1 + 4 : ℕ) : ℝ) / (4 * dartGaps x p.1))
  have hg : (0 : ℝ) < dartGaps x p.1 := Nat.cast_pos.2 (dartGaps_pos _)
  have hfar : positionPoint (cutCell x w) j (far z) =
      (sideQuarter s (p, b) : ℝ) / (4 * dartGaps x p.1) := by
    rw [hj, hw']; exact e₂
  have hm := (isCornerModel_middle hx.numbers (cutCell x w).2).corner_mem j
  have hoff : ∀ e, e ≠ z.1 → e ≠ far z → middlePoint hx.numbers (cutCell x w).2 j e = 0 :=
    fun e h₁ h₂ => middlePoint_apply_eq_zero hx (cutCell x w) j (by
      rw [hj, hw']; exact e₃ e h₁ h₂)
  have hfar₀ : positionPoint (cutCell x w) j (far z) ≠ 0 := by
    rw [hfar]; exact (div_pos (Nat.cast_pos.2 h₀) (by positivity)).ne'
  have hmid : middlePoint hx.numbers (cutCell x w).2 j (far z) =
      ((4 * p.2.1 + 4 : ℕ) : ℝ) / (4 * dartGaps x p.1) := by
    rcases middlePoint_spec hx (cutCell x w) j hfar₀ with ⟨hone, -⟩ |
      ⟨a, ha, ha', -, -, m, hm, hnear⟩
    · have hz0 := hone z.1 hne
      rw [hj, hw'] at hz0
      change edgePoint z.1 (far z) _ z.1 = 0 at hz0
      rw [e₁, sub_eq_zero, eq_div_iff (by positivity), one_mul] at hz0
      have hz1 : sideQuarter s (p, b) = 4 * dartGaps x p.1 := by exact_mod_cast hz0.symm
      exact absurd hz1 h₁.ne
    · obtain rfl : a = z.1 := by_contra fun hn => ha' (by rw [hj, hw']; exact e₃ a hn ha)
      have hG : edgeGaps x (cutCell x w).1 z.1 (far z) = dartGaps x p.1 := by
        show edgeGaps x (cutTet w) z.1 (far z) = _
        rw [hw]; rfl
      rw [hG] at hm hnear
      rw [hfar] at hnear
      obtain rfl : m = p.2.1 + 1 := by
        have e : (sideQuarter s (p, b) : ℝ) / (4 * dartGaps x p.1) * dartGaps x p.1 =
            (sideQuarter s (p, b) : ℝ) / 4 := by field_simp
        rw [e] at hnear
        obtain ⟨l₁, l₂⟩ := abs_le.1 hnear
        have u₁ : sideQuarter s (p, b) ≤ 4 * m + 1 := by
          have : (sideQuarter s (p, b) : ℝ) ≤ 4 * m + 1 := by linarith
          exact_mod_cast this
        have u₂ : 4 * m ≤ sideQuarter s (p, b) + 1 := by
          have : (4 : ℝ) * m ≤ sideQuarter s (p, b) + 1 := by linarith
          exact_mod_cast this
        have : sideQuarter s (p, b) = 4 * p.2.1 + 5 ∨ sideQuarter s (p, b) = 4 * p.2.1 + 3 := by
          rw [sideQuarter]; split_ifs <;> simp
        omega
      rw [eq_div_iff (by positivity)]
      push_cast at hm ⊢
      linarith
  have hsum : middlePoint hx.numbers (cutCell x w).2 j z.1 +
      middlePoint hx.numbers (cutCell x w).2 j (far z) = 1 := by
    rw [← hm, ← Finset.sum_pair (f := middlePoint hx.numbers (cutCell x w).2 j) hne]
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    exact hoff e he.1 he.2
  show _ = edgePoint z.1 (far z) (((4 * p.2.1 + 4 : ℕ) : ℝ) / (4 * dartGaps x p.1))
  funext e
  rcases eq_or_ne e z.1 with rfl | ha
  · rw [f₁]; linarith
  rcases eq_or_ne e (far z) with rfl | hb
  · rw [f₂]; exact hmid
  · rw [hoff e ha hb, f₃ e ha hb]

/-- A vertex is not moved. -/
theorem collapseMark_nodePlace_inr (a : h.simplicialComplex.Vertex) :
    collapseMark hx (nodePlace x s (.inr a)) = Pi.single (h.vertexLabel a) 1 := by
  obtain ⟨d, rfl⟩ := Quotient.exists_rep a
  obtain ⟨j, hj⟩ := exists_positionPoint_cutBary hx hcount harc (.seg ⟨d, 0⟩)
  have h0 : cutBary x (.seg ⟨d, 0⟩ : P.CutDart) = Pi.single (dartEquiv h d).2.1 1 := by
    simp [cutBary, cutStep, dartPoint_zero]
  have hpl : placeMap V (dartEquiv h d).1 (Pi.single (dartEquiv h d).2.1 1) =
      (Pi.single (h.vertexLabel ⟦d⟧) 1 : Fin N → ℝ) := by
    rw [show (⟦d⟧ : h.simplicialComplex.Vertex) = h.simplicialComplex.vertexOf d from rfl,
      h.vertexLabel_vertexOf]
    funext v
    simp [placeMap, Pi.single_apply, ite_apply]
    rfl
  rw [h0] at hj
  show collapseMark hx (Pi.single (h.vertexLabel ⟦d⟧) 1) = _
  conv_lhs => rw [← hpl, ← hj]
  rw [show collapseMark hx (placeMap V (dartEquiv h d).1 (positionPoint _ j)) =
    placeMap V (dartEquiv h d).1 (middlePoint hx.numbers (cutCell x (.seg ⟨d, 0⟩)).2 j) from
      collapseMark_corner hx (cutCell x (.seg ⟨d, 0⟩ : P.CutDart)) j, ← hpl]
  rcases middlePoint_spec hx _ j (b := (dartEquiv h d).2.1) (by rw [hj]; simp) with
    ⟨-, e⟩ | ⟨a, ha, ha', -⟩
  · rw [e, hj]
  · rw [hj] at ha'
    simp [ha] at ha'

omit hx hcount harc in
/-- The side of a point is read from its place. -/
theorem eq_of_nodePlace_eq {p : Point P.count} {b b' : Bool}
    (e : nodePlace x s (.inl (p, b)) = nodePlace x s (.inl (p, b'))) : b = b' := by
  have := quarters_eq_of_placeMap_eq p.1 e
  simp only [sideQuarter] at this
  cases b <;> cases b' <;> cases hs' : s p <;> simp [hs'] at this ⊢

omit hx harc in
/-- A point at a place of a tetrahedron is on one of its edges. -/
theorem ends_mem_range {p : Point P.count} {b : Bool} {t : Fin n} {y : Fin 4 → ℝ}
    (e : nodePlace x s (.inl (p, b)) = placeMap V t y) :
    h.vertexLabel (h.simplicialComplex.vertexOf p.1) ∈ range (V t) ∧
      h.vertexLabel (h.simplicialComplex.vertexOf (h.simplicialComplex.flip p.1)) ∈
        range (V t) := by
  obtain ⟨h₀, h₁⟩ := sideQuarter_bound (s := s) hcount (p, b)
  have key : ∀ i, nodePlace x s (.inl (p, b)) i ≠ 0 → i ∈ range (V t) := fun i hi =>
    by_contra fun hn => hi (by
      rw [e]; exact placeMap_apply_of_notMem _ _ fun b hb => hn ⟨b, hb⟩)
  exact ⟨key _ ((placeMap_dartPoint_ne_zero_iff p.1 h₀ h₁ _).2 (Or.inl rfl)),
    key _ ((placeMap_dartPoint_ne_zero_iff p.1 h₀ h₁ _).2 (Or.inr rfl))⟩

include hs in
/-- **The points on one plane of a cell are joined on one side of the surface.** -/
theorem eqvGen_beside {p p' : Point P.count}
    (hc : cutCell x (.beside p' : P.CutDart) = cutCell x (.beside p : P.CutDart))
    (hside : cutDartSide x (.beside p' : P.CutDart) = cutDartSide x (.beside p : P.CutDart)) :
    s (P.arc p') = s (P.arc p) ∧
      Relation.EqvGen (PointStep (range (V (cutTet (.beside p : P.CutDart))))) (P.arc p)
        (P.arc p') := by
  have H := isCornerDarts_cut hx hcount harc
  set Q : P.CutDart → Prop := fun u => ∃ q, u = .beside q ∧ s (P.arc q) = s (P.arc p) ∧
    cutCell x (.beside q : P.CutDart) = cutCell x (.beside p : P.CutDart) ∧
    Relation.EqvGen (PointStep (range (V (cutTet (.beside p : P.CutDart))))) (P.arc p) (P.arc q)
  have step : ∀ u, Q u → Q (P.cutNext u) := by
    rintro u ⟨q, rfl, hsq, hcq, hq⟩
    have hn := cutCell_next hx hcount harc (.beside q : P.CutDart)
    have en : P.cutNext (.beside q) = .beside (P.arc (P.flipPoint q)) := rfl
    rw [en] at hn ⊢
    have ht : cutTet (.beside q : P.CutDart) = cutTet (.beside p : P.CutDart) :=
      congrArg Sigma.fst hcq
    have m₁ : h.vertexLabel (pointVertex (P.arc q)) ∈
        range (V (cutTet (.beside p : P.CutDart))) := by
      rw [← ht]; exact ⟨_, rfl⟩
    have m₂ : h.vertexLabel (pointVertex q) ∈ range (V (cutTet (.beside p : P.CutDart))) := by
      rw [← ht, cutTet_eq]; exact ⟨_, rfl⟩
    have m₃ : h.vertexLabel (pointVertex (P.flipPoint q)) ∈
        range (V (cutTet (.beside p : P.CutDart))) := by
      rw [← ht, ← show cutTet (.beside (P.arc (P.flipPoint q)) : P.CutDart) =
        cutTet (.beside q : P.CutDart) from congrArg Sigma.fst hn]
      show _ ∈ range (V (dartEquiv h (P.arc (P.arc (P.flipPoint q))).1).1)
      rw [P.arc_arc]
      exact ⟨_, rfl⟩
    refine ⟨_, rfl, ?_, hn.trans hcq, ?_⟩ <;> rw [P.arc_arc]
    · rw [← hsq, hs.flip, hs.arc]
    · exact .trans _ _ _ hq (.trans _ _ _ (.rel _ _ ⟨Or.inl (P.arc_arc q).symm, m₁, m₂⟩)
        (.rel _ _ ⟨Or.inr (Or.inl rfl), m₂, m₃⟩))
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ((h.simplicialComplex.cut P).next ^ k) (cutEquiv P (.beside p)) =
      cutEquiv P (.beside p') :=
    (H.sameRegion_iff.2 (by
      simp only [Equiv.symm_apply_apply]
      exact ⟨hc, hside⟩)).exists_nat_pow_eq
  have hQ : ∀ k : ℕ, Q ((cutEquiv P).symm
      (((h.simplicialComplex.cut P).next ^ k) (cutEquiv P (.beside p)))) := by
    intro k
    induction k with
    | zero => exact ⟨p, by simp, rfl, rfl, .refl _⟩
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, (cutEquiv_symm_apply _).2.2.1]
      exact step _ ih
  have := hQ k
  rw [hk, Equiv.symm_apply_apply] at this
  obtain ⟨q, e, h₁, -, h₂⟩ := this
  cases e
  exact ⟨h₁, h₂⟩

/-- **A side of a band at a tail is the side of a new lake there.** -/
theorem exists_beside_of_zero (u : P.CutDart) {q : Fin 7 × Bool}
    (hq : cutForm (fullCuts (cutCell x u).2) (.inr q) (cutBary x u) = 0) :
    ∃ p, cutCell x (.beside p : P.CutDart) = cutCell x u ∧
      cutBary x (.beside p : P.CutDart) = cutBary x u ∧
      cutDartSide x (.beside p : P.CutDart) = .inr q := by
  have H := isCornerDarts_cut hx hcount harc
  obtain ⟨d, rfl⟩ : ∃ d, (cutEquiv P).symm d = u := ⟨cutEquiv P u, Equiv.symm_apply_apply _ _⟩
  obtain ⟨j, hj, hsides, -⟩ := H.exists_triple d
  have hmem : Sum.inr q ∈ cutSides (fullCuts (cutCell x ((cutEquiv P).symm d)).2) j :=
    by_contra fun hn => ((cutForm_cutPoint j _).2 hn).ne' (hj ▸ hq)
  have key : ∀ e, cutDartSide x ((cutEquiv P).symm e) = .inr q →
      cutCell x ((cutEquiv P).symm e) = cutCell x ((cutEquiv P).symm d) →
      cutBary x ((cutEquiv P).symm e) = cutBary x ((cutEquiv P).symm d) →
      ∃ p, cutCell x (.beside p : P.CutDart) = cutCell x ((cutEquiv P).symm d) ∧
        cutBary x (.beside p : P.CutDart) = cutBary x ((cutEquiv P).symm d) ∧
        cutDartSide x (.beside p : P.CutDart) = .inr q := by
    intro e he hc hb
    rcases hu : (cutEquiv P).symm e with y | p | p <;> rw [hu] at he hc hb
    · simp [cutDartSide] at he
    · simp [cutDartSide] at he
    · exact ⟨p, hc, hb, he⟩
  rw [hsides] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with e | e | e
  · exact key d e.symm rfl rfl
  · exact key _ e.symm (H.cellOf_rot d) (H.corner_rot d)
  · exact key _ e.symm ((H.cellOf_rot _).trans (H.cellOf_rot d))
      ((H.corner_rot _).trans (H.corner_rot d))

end Corners

end LowDimensionalTopology.Tower
