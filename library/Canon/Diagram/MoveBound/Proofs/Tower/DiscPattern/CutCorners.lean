/-
Cells and corners of the tails of a cut complex.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.CutDartPoints

/-!
# The corners of a cut complex

When every arc of the pattern joins two points of one disc, a tail of the cut complex is a corner
of the cell of its position, its side runs along the rim, and glued tails are placed at one point.

## Main results

* `LowDimensionalTopology.Tower.exists_cutCorner`: a tail is a corner of its cell.

This file contains auxiliary lemmas only.
-/

open Set Equiv NormalSurface TetrahedralGluing NormalSurfaces NormalSurfaces.Retriangulate
  NormalSurfaces.Knottedness
open Simplicial (EdgeDart edgeDartEquiv far apex)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {n N : ℕ} {V : Fin n → Fin 4 → Fin N} {x : Fin n × Fin 10 → ℕ} {h : IsStageData V}
  {P : h.simplicialComplex.Pattern}

variable (hx : IsLabelledNumbers V x)
  (hcount : ∀ d : Fin h.simplicialComplex.size, P.count d + 1 = dartGaps x d)
  (harc : ∀ p : PatternedComplex.Point P.count, ∃ (k : Fin 7) (j : ℕ),
    j < x ((dartEquiv h p.1).1, k.castLE (by norm_num)) ∧
    ∀ q ∈ [p, P.arc p], discLevel x (dartEquiv h p.1).1 k
      (edgePoint (dartEquiv h q.1).2.1 (far (dartEquiv h q.1).2)
        ((q.2.1 + 1 : ℕ) / (P.count q.1 + 1 : ℕ))) = j + 1)

include hcount in
/-- A tail lies before the end of its edge, at an end or off the middles of the gaps. -/
theorem cutStep_bound (u : P.CutDart) :
    (cutStep P u).2 < 4 * dartGaps x (cutStep P u).1 ∧
      ((cutStep P u).2 = 0 ∨ (cutStep P u).2 % 2 = 1) := by
  rcases u with y | p | p
  · have := y.2.2
    have := hcount y.1
    simp only [cutStep]
    split_ifs <;> omega
  · have := p.2.2
    have := hcount p.1
    simp only [cutStep]
    omega
  · have := (P.arc p).2.2
    have := hcount (P.arc p).1
    simp only [cutStep]
    omega

include hcount in
/-- A tail as a point of its tetrahedron. -/
theorem cutBary_mem (u : P.CutDart) : cutBary x u ∈ stdSimplex ℝ (Fin 4) :=
  dartPoint_mem _ (cutStep_bound hcount u).1.le

omit hx hcount harc in
/-- The tetrahedron of a segment, and of either side of an arc. -/
theorem cutTet_eq (u : P.CutDart) : cutTet u = (dartEquiv h (P.origin u)).1 := by
  rcases u with y | p | p
  · rfl
  · rfl
  · exact (eq_of_sameRegion_simplicial (P.sameRegion_arc p)).1

include hcount in
/-- **The head of a dart is the tail of the next.** -/
theorem cutBary_next (u : P.CutDart) :
    cutBary x (P.cutNext u) = cutBary x (P.cutFlip u) ∧
      cutTet (P.cutNext u) = cutTet (P.cutFlip u) ∧ cutTet (P.cutFlip u) = cutTet u := by
  have htet : cutTet (P.cutFlip u) = cutTet u := by
    rw [cutTet_eq, cutTet_eq]
    rcases u with y | p | p
    · show (dartEquiv h (h.simplicialComplex.flip y.1)).1 = _
      rw [dartEquiv_flip]
      rfl
    · rfl
    · rfl
  refine ⟨?_, ?_, htet⟩
  · rcases u with y | p | p
    · have hN := hcount y.1
      have := y.2.2
      by_cases hi : y.2.1 < P.count y.1
      · simp only [PatternedComplex.Pattern.cutNext, dif_pos hi, PatternedComplex.Pattern.cutFlip,
          cutBary, cutStep]
        rw [if_neg (by omega), dartPoint_flip]
        omega
      · simp only [PatternedComplex.Pattern.cutNext, dif_neg hi, PatternedComplex.Pattern.cutFlip,
          cutBary, cutStep]
        rw [if_pos (Fin.val_zero _), if_pos (by omega), dartPoint_zero, dartPoint_zero,
          dartEquiv_next, dartEquiv_flip, (Simplicial.ends_flip_rot _).2.2]
    · simp only [PatternedComplex.Pattern.cutNext, PatternedComplex.Pattern.cutFlip, cutBary,
        cutStep, PatternedComplex.Point.place, Fin.val_succ, Nat.succ_ne_zero, if_false]
      ring_nf
    · simp only [PatternedComplex.Pattern.cutNext, PatternedComplex.Pattern.cutFlip, cutBary,
        cutStep]
      rw [P.arc_arc (P.flipPoint p), P.val_flipPoint, P.fst_flipPoint, dartPoint_flip]
      have := p.2.2
      have := hcount p.1
      omega
  · rw [htet, cutTet_eq, cutTet_eq]
    rcases u with y | p | p
    · simp only [PatternedComplex.Pattern.cutNext]
      split_ifs
      · rfl
      · show (dartEquiv h (h.simplicialComplex.next y.1)).1 = _
        rw [dartEquiv_next]
        rfl
    · exact (eq_of_sameRegion_simplicial (P.sameRegion_arc p)).1
    · show (dartEquiv h (P.arc (P.flipPoint p)).1).1 = _
      rw [(eq_of_sameRegion_simplicial (P.sameRegion_arc _)).1, P.fst_flipPoint,
        dartEquiv_flip]
      rfl

include hcount in
/-- The tail of the turned dart is the same. -/
theorem cutBary_rot (u : P.CutDart) :
    cutBary x (P.cutNext (P.cutFlip u)) = cutBary x u ∧
      cutTet (P.cutNext (P.cutFlip u)) = cutTet u := by
  obtain ⟨h₁, h₂, -⟩ := cutBary_next hcount (P.cutFlip u)
  rw [P.cutFlip_cutFlip] at h₁ h₂
  exact ⟨h₁, h₂⟩

include hx hcount harc in
/-- **Both ends of a side of an arc are at one level of its disc, a quarter off it.** -/
theorem exists_cutLevel (p : PatternedComplex.Point P.count) :
    ∃ (k : Fin 7) (j : ℕ) (δ : ℝ), j < x ((dartEquiv h p.1).1, k.castLE (by norm_num)) ∧
      (δ = 1 / 4 ∨ δ = -(1 / 4)) ∧
      discLevel x (dartEquiv h p.1).1 k (cutBary x (.along p : P.CutDart)) = j + 1 + δ ∧
      discLevel x (dartEquiv h p.1).1 k (cutBary x (.beside p : P.CutDart)) = j + 1 + δ := by
  obtain ⟨k, j, hj, hq⟩ := harc p
  obtain ⟨ht', hapex⟩ := eq_of_sameRegion_simplicial (P.sameRegion_arc p)
  have hp := hq p (by simp)
  have hp' := hq (P.arc p) (by simp)
  rw [hcount] at hp hp'
  have hi : p.2.1 + 1 < dartGaps x p.1 := by have := p.2.2; have := hcount p.1; omega
  have hi' : (P.arc p).2.1 + 1 < dartGaps x (P.arc p).1 := by
    have := (P.arc p).2.2; have := hcount (P.arc p).1; omega
  set t := (dartEquiv h p.1).1 with ht
  set z := (dartEquiv h p.1).2 with hz
  set z' := (dartEquiv h (P.arc p).1).2 with hz'
  have hg' : dartGaps x (P.arc p).1 = edgeGaps x t z'.1 (far z') := by
    rw [dartGaps, ht']
  rw [hg'] at hi' hp'
  obtain ⟨σ, hσ, hlin⟩ :=
    exists_level_edge hx.numbers (Simplicial.ends_ne z).1 hj hi hp
  obtain ⟨σ', hσ', hlin'⟩ :=
    exists_level_edge hx.numbers (Simplicial.ends_ne z').1 hj hi' hp'
  have hN : (0 : ℝ) < dartGaps x p.1 := Nat.cast_pos.2 (dartGaps_pos p.1)
  have hN' : (0 : ℝ) < dartGaps x (P.arc p).1 := Nat.cast_pos.2 (dartGaps_pos _)
  have hiR : (p.2.1 : ℝ) + 1 + 1 ≤ dartGaps x p.1 := by exact_mod_cast hi
  have hiR' : ((P.arc p).2.1 : ℝ) + 1 + 1 ≤ edgeGaps x t z'.1 (far z') := by exact_mod_cast hi'
  have h0 : ∀ (a b c : Fin 4), edgePoint a b 0 = edgePoint a c 0 := fun a b c => by
    simp [edgePoint]
  have hopp : σ' = -σ := by
    rcases face_ends z z' hapex.symm with e | e | e
    · exfalso
      have hd : (P.arc p).1 = p.1 := (dartEquiv h).injective (Prod.ext ht' e)
      refine P.arc_ne p (PatternedComplex.Point.ext_val hd ?_)
      have hv := hlin' (((p.2.1 + 1 : ℕ) : ℝ) / dartGaps x p.1)
      rw [e, hlin, show edgeGaps x t z.1 (far z) = dartGaps x p.1 from rfl,
        div_mul_cancel₀ _ hN.ne'] at hv
      push_cast at hv
      rw [sub_self, mul_zero] at hv
      have hσ0 : σ' ≠ 0 := by rcases hσ' with rfl | rfl <;> norm_num
      have := (mul_eq_zero.1 hv.symm).resolve_left hσ0
      have : ((P.arc p).2.1 : ℝ) = p.2.1 := by linarith
      exact_mod_cast this
    · have hv := hlin 1
      have hv' := hlin' 0
      rw [show edgePoint z.1 (far z) 1 = edgePoint z'.1 (far z') 0 by
        rw [e, show (1 : ℝ) = 1 - 0 by ring, edgePoint_comm]; exact h0 _ _ _] at hv
      rw [hv, show edgeGaps x t z.1 (far z) = dartGaps x p.1 from rfl] at hv'
      rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> first | rfl | ring1 |
        (exfalso; nlinarith [Nat.cast_nonneg (α := ℝ) (P.arc p).2.1])
    · have hv := hlin 0
      have hv' := hlin' 1
      rw [show edgePoint z'.1 (far z') 1 = edgePoint z.1 (far z) 0 by
        rw [e, show (1 : ℝ) = 1 - 0 by ring, edgePoint_comm]; exact h0 _ _ _, hv] at hv'
      rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> first | rfl | ring1 |
        (exfalso; nlinarith [Nat.cast_nonneg (α := ℝ) p.2.1])
  refine ⟨k, j, -σ / 4, hj, ?_, ?_, ?_⟩
  · rcases hσ with rfl | rfl
    · exact Or.inr (by ring)
    · exact Or.inl (by ring)
  · have := hlin (((4 * p.2.1 + 3 : ℕ) : ℝ) / (4 * dartGaps x p.1))
    rw [show edgeGaps x t z.1 (far z) = dartGaps x p.1 from rfl, quarters_mul] at this
    show discLevel x t k (edgePoint z.1 (far z)
      (((4 * p.2.1 + 3 : ℕ) : ℝ) / (4 * dartGaps x p.1))) = _
    push_cast at this ⊢
    linarith
  · have := hlin' (((4 * (P.arc p).2.1 + 5 : ℕ) : ℝ) / (4 * dartGaps x (P.arc p).1))
    rw [← hg', quarters_mul, hopp] at this
    show discLevel x t k (edgePoint z'.1 (far z')
      (((4 * (P.arc p).2.1 + 5 : ℕ) : ℝ) / (4 * dartGaps x (P.arc p).1))) = _
    push_cast at this ⊢
    linarith

include hx hcount harc in
/-- **An edge of the cut complex avoids the open bands.** -/
theorem cutSegment_notMem (u : P.CutDart) {w : stdSimplex ℝ (Fin 4)} {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1)
    (hw : (w : Fin 4 → ℝ) = (1 - r) • cutBary x u + r • cutBary x (P.cutFlip u)) :
    w ∉ flatBand x (cutTet u) {r | |r| < 1 / 4} := by
  have harcs : ∀ (p : PatternedComplex.Point P.count) (w : stdSimplex ℝ (Fin 4)) (r : ℝ),
      (w : Fin 4 → ℝ) = (1 - r) • cutBary x (.along p : P.CutDart) +
        r • cutBary x (.beside p : P.CutDart) →
      w ∉ flatBand x (dartEquiv h p.1).1 {r | |r| < 1 / 4} := by
    rintro p w r hw ⟨k', j', hj', hr'⟩
    obtain ⟨k, j, δ, hj, hδ, h₁, h₂⟩ := exists_cutLevel hx hcount harc p
    have hL : discLevel x (dartEquiv h p.1).1 k w = j + 1 + δ := by
      rw [hw, discLevel_eq_sum]
      rw [discLevel_eq_sum] at h₁ h₂
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum, h₁, h₂]
      ring
    have hd : |δ| = 1 / 4 := by rcases hδ with rfl | rfl <;> norm_num
    rw [mem_ofPred_eq] at hr'
    obtain ⟨rfl, rfl⟩ := hx.numbers.eq_of_near hj hj' (y := w)
      (by rw [hL, show (j : ℝ) + 1 + δ - (j + 1) = δ by ring, hd]; norm_num) (by linarith)
    rw [hL, show (j : ℝ) + 1 + δ - (j + 1) = δ by ring, hd] at hr'
    exact lt_irrefl _ hr'
  rcases u with y | p | p
  · have hN := hcount y.1
    have := y.2.2
    set e : ℕ := if y.2.1 = P.count y.1 then 4 * dartGaps x y.1 else 4 * y.2.1 + 3 with he
    have hhead : cutBary x (P.cutFlip (.seg y)) = dartPoint x y.1 e := by
      simp only [PatternedComplex.Pattern.cutFlip, cutBary, cutStep]
      refine dartPoint_flip _ ?_
      rw [he]
      split_ifs <;> omega
    set m : ℕ := if y.2.1 = 0 then 0 else 4 * y.2.1 + 1 with hm
    have htail : cutBary x (.seg y : P.CutDart) = dartPoint x y.1 m := rfl
    rw [hhead, htail, dartPoint, dartPoint, edgePoint_line] at hw
    refine notMem_flatBand_edgePoint hx.numbers (Simplicial.ends_ne _).1 hw fun i hi => ?_
    show 1 / 4 ≤ |_ * ((dartGaps x y.1 : ℕ) : ℝ) - _|
    change i + 1 < dartGaps x y.1 at hi
    rw [add_mul, mul_assoc, mul_assoc, quarters_mul, quarters_mul]
    rcases Nat.lt_or_ge i y.2.1 with hlt | hge
    · refine le_abs.2 (Or.inl ?_)
      have h₁ : (4 : ℝ) * i + 5 ≤ m := by
        have : 4 * i + 5 ≤ m := by rw [hm]; split_ifs <;> omega
        exact_mod_cast this
      have h₂ : (4 : ℝ) * i + 5 ≤ e := by
        have : 4 * i + 5 ≤ e := by rw [he]; split_ifs <;> omega
        exact_mod_cast this
      nlinarith [hr.1, hr.2]
    · refine le_abs.2 (Or.inr ?_)
      have h₁ : (m : ℝ) ≤ 4 * i + 3 := by
        have : m ≤ 4 * i + 3 := by rw [hm]; split_ifs <;> omega
        exact_mod_cast this
      have h₂ : (e : ℝ) ≤ 4 * i + 3 := by
        have : e ≤ 4 * i + 3 := by rw [he]; split_ifs <;> omega
        exact_mod_cast this
      nlinarith [hr.1, hr.2]
  · exact harcs p w r hw
  · show w ∉ flatBand x (dartEquiv h (P.arc p).1).1 _
    rw [(eq_of_sameRegion_simplicial (P.sameRegion_arc p)).1]
    refine harcs p w (1 - r) (hw.trans ?_)
    simp only [PatternedComplex.Pattern.cutFlip]
    rw [sub_sub_cancel, add_comm]

include hx hcount harc in
/-- A tail lies in the cell of its position. -/
theorem cutBary_mem_cell (u : P.CutDart) :
    cutBary x u ∈ cutBody (fullCuts (cutCell x u).2) :=
  mem_cutBody_positionOf (y := ⟨_, cutBary_mem hcount u⟩) (cutSegment_notMem hx hcount harc u
    (r := 0) ⟨le_rfl, zero_le_one⟩ (show cutBary x u = _ by simp))

include hx hcount harc in
/-- An edge is in one cell. -/
theorem cutCell_flip (u : P.CutDart) : cutCell x (P.cutFlip u) = cutCell x u := by
  have e := positionOf_eq_of_segment (y := ⟨_, cutBary_mem hcount u⟩)
    (z := ⟨_, cutBary_mem hcount (P.cutFlip u)⟩)
    fun w r hr hw => cutSegment_notMem hx hcount harc u hr hw
  simp only [cutCell]
  rw [(cutBary_next (x := x) hcount u).2.2]
  exact congrArg (Sigma.mk _) e

include hcount in
/-- A tail is in one cell. -/
theorem cutCell_rot (u : P.CutDart) : cutCell x (P.cutNext (P.cutFlip u)) = cutCell x u := by
  obtain ⟨h₁, h₂⟩ := cutBary_rot hcount u
  simp only [cutCell, h₁]
  rw [h₂]

include hx hcount harc in
/-- The next dart is in the same cell. -/
theorem cutCell_next (u : P.CutDart) : cutCell x (P.cutNext u) = cutCell x u := by
  have h₁ := cutCell_rot hcount (P.cutFlip u) (x := x)
  rw [P.cutFlip_cutFlip, cutCell_flip hx hcount harc] at h₁
  exact h₁

include hx hcount harc in
/-- **The plane of a band contains both ends of a side of an arc.** -/
theorem exists_cutPlane (p : PatternedComplex.Point P.count) :
    ∃ q, cutForm (fullCuts (cutCell x (.beside p : P.CutDart)).2) (.inr q)
        (cutBary x (.beside p : P.CutDart)) = 0 ∧
      cutForm (fullCuts (cutCell x (.beside p : P.CutDart)).2) (.inr q)
        (cutBary x (.along p : P.CutDart)) = 0 := by
  obtain ⟨k, j, δ, hj, hδ, h₁, h₂⟩ := exists_cutLevel hx hcount harc p
  have hb := cutBary_mem_cell hx hcount harc (.beside p : P.CutDart)
  have ht : cutTet (.beside p : P.CutDart) = (dartEquiv h p.1).1 :=
    cutTet_eq (.beside p : P.CutDart)
  rw [← ht] at h₁ h₂ hj
  obtain ⟨q, hq⟩ := exists_fullCuts_of_level hj hδ hb h₂
  exact ⟨q, hq _ (sum_edgePoint _) h₂, hq _ (sum_edgePoint _) h₁⟩

include hx hcount harc in
/-- The side of a new lake vanishes at both ends of its edge. -/
theorem cutDartSide_beside (p : PatternedComplex.Point P.count) :
    ∃ q, cutDartSide x (.beside p : P.CutDart) = .inr q ∧
      cutForm (fullCuts (cutCell x (.beside p : P.CutDart)).2) (.inr q)
        (cutBary x (.beside p : P.CutDart)) = 0 ∧
      cutForm (fullCuts (cutCell x (.beside p : P.CutDart)).2) (.inr q)
        (cutBary x (.along p : P.CutDart)) = 0 := by
  obtain ⟨q, h₁, h₂⟩ := exists_cutPlane hx hcount harc p
  refine ⟨q, congrArg Sum.inr ?_, h₁, h₂⟩
  exact (isSeparatedCuts_fullCuts hx.numbers _).eq_of_zero _ (cutBary_mem_cell hx hcount harc _)
    _ _ (Classical.epsilon_spec (p := fun q =>
      cutForm (fullCuts (cutCell x (.beside p : P.CutDart)).2) (.inr q)
        (cutBary x (.beside p : P.CutDart)) = 0) ⟨q, h₁⟩) h₁

include hx hcount harc in
/-- A side vanishes at the tail. -/
theorem cutDartSide_zero (u : P.CutDart) :
    cutForm (fullCuts (cutCell x u).2) (cutDartSide x u) (cutBary x u) = 0 := by
  rcases u with y | p | p
  · exact dartPoint_apex _ _
  · exact dartPoint_apex _ _
  · obtain ⟨q, hq, h₁, -⟩ := cutDartSide_beside hx hcount harc p
    rw [hq]
    exact h₁

include hx hcount harc in
/-- The side is kept along a rim. -/
theorem cutDartSide_next (u : P.CutDart) : cutDartSide x (P.cutNext u) = cutDartSide x u := by
  rcases u with y | p | p
  · by_cases hi : y.2.1 < P.count y.1
    · simp only [PatternedComplex.Pattern.cutNext, dif_pos hi, cutDartSide]
    · simp only [PatternedComplex.Pattern.cutNext, dif_neg hi, cutDartSide]
      rw [dartEquiv_next, (Simplicial.apex_rot_flip _).1]
  · show Sum.inl (apex (dartEquiv h (P.arc p).1).2) = Sum.inl _
    rw [(eq_of_sameRegion_simplicial (P.sameRegion_arc p)).2]
  · obtain ⟨q, hq, -, h₂⟩ := cutDartSide_beside hx hcount harc p
    obtain ⟨q', hq', h₁', -⟩ := cutDartSide_beside hx hcount harc (P.arc (P.flipPoint p))
    show cutDartSide x (.beside (P.arc (P.flipPoint p)) : P.CutDart) = _
    rw [hq, hq']
    have hc := cutCell_next hx hcount harc (.beside p : P.CutDart)
    have hbary := (cutBary_next hcount (.beside p : P.CutDart)).1
    simp only [PatternedComplex.Pattern.cutNext, PatternedComplex.Pattern.cutFlip] at hc hbary
    rw [hc, hbary] at h₁'
    refine congrArg Sum.inr ((isSeparatedCuts_fullCuts hx.numbers _).eq_of_zero _ ?_ _ _ h₁' h₂)
    rw [← hc, ← hbary]
    exact cutBary_mem_cell hx hcount harc _

omit hx hcount harc in
/-- The sides at an edge differ. -/
theorem cutDartSide_flip_ne (u : P.CutDart) : cutDartSide x (P.cutFlip u) ≠ cutDartSide x u := by
  rcases u with y | p | p
  · simp only [PatternedComplex.Pattern.cutFlip, cutDartSide, ne_eq, Sum.inl.injEq]
    rw [dartEquiv_flip]
    exact apex_flip_ne _
  · simp [PatternedComplex.Pattern.cutFlip, cutDartSide]
  · simp [PatternedComplex.Pattern.cutFlip, cutDartSide]

include hcount in
/-- **Cell, tail and side name one dart.** -/
theorem cutDart_ext {u u' : P.CutDart} (ht : cutTet u' = cutTet u)
    (hb : cutBary x u' = cutBary x u) (hs : cutDartSide x u' = cutDartSide x u) : u' = u := by
  have H := dartPoint_eq (h := h) ht (cutStep_bound hcount u).1 (cutStep_bound hcount u').1 hb
  rcases u with y | p | p <;> rcases u' with y' | p' | p' <;>
    simp only [cutDartSide, Sum.inl.injEq, reduceCtorEq] at hs <;>
    simp only [cutStep] at H
  · rcases H with ⟨h₀, h₀', ha⟩ | ⟨hpos, hd, hm⟩ | ⟨hpos, hd, -⟩
    · have hd : y'.1 = y.1 := (dartEquiv h).injective
        (Prod.ext ht ((eq_of_ends _ _).2.2 ha.symm hs.symm))
      exact congrArg _ (PatternedComplex.Place.ext_val hd (by
        split_ifs at h₀ h₀'
        omega))
    · exact congrArg _ (PatternedComplex.Place.ext_val hd (by split_ifs at hpos hm <;> omega))
    · rw [hd, dartEquiv_flip] at hs
      exact absurd hs (apex_flip_ne _)
  · rcases H with ⟨-, h₀', -⟩ | ⟨hpos, -, hm⟩ | ⟨-, hd, -⟩
    · omega
    · split_ifs at hpos hm
      omega
    · rw [hd, dartEquiv_flip] at hs
      exact absurd hs (apex_flip_ne _)
  · rcases H with ⟨h₀, -, -⟩ | ⟨-, -, hm⟩ | ⟨-, hd, -⟩
    · omega
    · split_ifs at hm
      omega
    · rw [hd, dartEquiv_flip] at hs
      exact absurd hs (apex_flip_ne _)
  · rcases H with ⟨h₀, -, -⟩ | ⟨-, hd, hm⟩ | ⟨-, hd, -⟩
    · omega
    · exact congrArg _ (PatternedComplex.Point.ext_val hd (by omega))
    · rw [hd, dartEquiv_flip] at hs
      exact absurd hs (apex_flip_ne _)
  · rcases H with ⟨h₀, -, -⟩ | ⟨-, hd, hm⟩ | ⟨-, -, hm⟩
    · omega
    · exact congrArg _ (P.arc.injective (PatternedComplex.Point.ext_val hd (by omega)))
    · omega

include hcount in
/-- An edge of the cut complex has two ends. -/
theorem cutBary_flip_ne (u : P.CutDart) : cutBary x (P.cutFlip u) ≠ cutBary x u := by
  intro hb
  have H := dartPoint_eq (h := h) (cutBary_next (x := x) hcount u).2.2 (cutStep_bound hcount u).1
    (cutStep_bound hcount (P.cutFlip u)).1 hb
  rcases u with y | p | p <;> simp only [PatternedComplex.Pattern.cutFlip, cutStep] at H
  · have := y.2.2
    have := hcount y.1
    rcases H with ⟨h₀, h₀', ha⟩ | ⟨-, hd, -⟩ | ⟨hpos, -, hm⟩
    · rw [dartEquiv_flip, (Simplicial.ends_flip_rot _).1] at ha
      exact (Simplicial.ends_ne _).1 ha.symm
    · exact h.simplicialComplex.flip_ne _ hd
    · split_ifs at hpos hm <;> omega
  · rcases H with ⟨h₀, -, -⟩ | ⟨-, -, hm⟩ | ⟨-, hd, -⟩
    · omega
    · omega
    · have hr := (eq_of_sameRegion_simplicial (P.sameRegion_arc p)).2
      rw [hd, dartEquiv_flip] at hr
      exact apex_flip_ne _ hr
  · rcases H with ⟨h₀, -, -⟩ | ⟨-, -, hm⟩ | ⟨-, hd, -⟩
    · omega
    · omega
    · have hr := (eq_of_sameRegion_simplicial (P.sameRegion_arc p)).2
      rw [hd, dartEquiv_flip] at hr
      exact apex_flip_ne _ hr.symm

include hx hcount harc in
/-- A tail is a corner of its cell. -/
theorem exists_cutCorner (u : P.CutDart) :
    ∃ j : CutCorner (fullCuts (cutCell x u).2), cutPoint (fullCuts (cutCell x u).2) j =
      cutBary x u ∧ cutDartSide x u ∈ cutSides (fullCuts (cutCell x u).2) j := by
  have hmem := cutBary_mem_cell hx hcount harc u
  obtain ⟨hlt, hm⟩ := cutStep_bound (x := x) hcount u
  have hN : (0 : ℝ) < dartGaps x (cutStep P u).1 := Nat.cast_pos.2 (dartGaps_pos _)
  suffices hc : ((cutStep P u).2 : ℝ) / (4 * dartGaps x (cutStep P u).1) = 0 ∨
      ∃ q, cutForm (fullCuts (cutCell x u).2) (.inr q) (cutBary x u) = 0 by
    obtain ⟨j, hj⟩ := exists_cutPoint_edgePoint hx.numbers (Simplicial.ends_ne _).1 hmem hc
    refine ⟨j, hj, by_contra fun hn => ((cutForm_cutPoint j _).2 hn).ne' ?_⟩
    rw [hj]
    exact cutDartSide_zero hx hcount harc u
  rcases hm with h0 | hodd
  · exact Or.inl (by rw [h0]; simp)
  refine Or.inr (exists_fullCuts_of_mem_flatBand (y := ⟨_, cutBary_mem hcount u⟩) hmem ?_)
  refine (mem_flatBand_edgePoint hx.numbers (Simplicial.ends_ne _).1
    (R := {r | |r| ≤ 1 / 4}) (fun r hr => by simpa using hr)
    (fun r hr => lt_of_le_of_lt (show |r| ≤ 1 / 4 from hr) (by norm_num)) rfl).2
    ⟨((cutStep P u).2 + 1) / 4 - 1, ?_, ?_⟩
  · show _ < dartGaps x _
    rcases u with y | p | p
    · have := y.2.2
      have := hcount y.1
      simp only [cutStep] at hlt hodd ⊢
      split_ifs at hodd ⊢
      omega
    · have := p.2.2
      have := hcount p.1
      simp only [cutStep] at hlt hodd ⊢
      omega
    · have := (P.arc p).2.2
      have := hcount (P.arc p).1
      simp only [cutStep] at hlt hodd ⊢
      omega
  show |_ * ((dartGaps x _ : ℕ) : ℝ) - _| ≤ 1 / 4
  rw [quarters_mul]
  set m := (cutStep P u).2 with hm
  have hge : 3 ≤ m := by
    rcases u with y | p | p <;> simp only [hm, cutStep] at hodd ⊢
    · split_ifs at hodd ⊢
      omega
    · omega
    · omega
  have h₁ : 4 * ((m + 1) / 4 - 1) + 3 ≤ m ∧ m ≤ 4 * ((m + 1) / 4 - 1) + 5 := by omega
  have h₁' : (4 : ℝ) * (((m + 1) / 4 - 1 : ℕ) : ℝ) + 3 ≤ m := by exact_mod_cast h₁.1
  have h₂' : (m : ℝ) ≤ 4 * (((m + 1) / 4 - 1 : ℕ) : ℝ) + 5 := by exact_mod_cast h₁.2
  rw [abs_le]
  constructor <;> linarith

/-! ### Corners, glued darts and meeting cells -/

include hcount in
/-- **A point of a glued edge, seen from the glued dart.** -/
theorem placeMap_glue {d : Fin h.simplicialComplex.size}
    (hd : h.simplicialComplex.kind d = .glued) {m m' : ℕ} (hm : m + m' = 4 * dartGaps x d) :
    placeMap V (dartEquiv h (h.simplicialComplex.glue d)).1
        (dartPoint x (h.simplicialComplex.glue d) m') =
      placeMap V (dartEquiv h d).1 (dartPoint x d m) := by
  obtain ⟨q, -, h₁, -, h₃, h₄⟩ := exists_matched_glue hd
  have hg : dartGaps x (h.simplicialComplex.glue d) = dartGaps x d := by
    rw [← hcount, ← hcount, P.count_glue]
  have hN : (0 : ℝ) < dartGaps x d := Nat.cast_pos.2 (dartGaps_pos d)
  have hs : (m' : ℝ) / (4 * dartGaps x d) = 1 - m / (4 * dartGaps x d) := by
    have : (m : ℝ) + m' = 4 * dartGaps x d := by exact_mod_cast hm
    field_simp
    linarith
  rw [dartPoint, dartPoint, hg, hs, placeMap_edgePoint, placeMap_edgePoint, h₁, h₃, h₄,
    sub_sub_cancel, add_comm]

include hcount in
/-- A glued dart of the cut complex runs the other way. -/
theorem placeMap_cutGlue (u : P.CutDart) (hu : P.cutKind u = .glued) :
    placeMap V (cutTet (P.cutGlue u)) (cutBary x (P.cutGlue u)) =
      placeMap V (cutTet u) (cutBary x (P.cutFlip u)) := by
  rcases u with y | p | p
  · replace hu : h.simplicialComplex.kind y.1 = .glued := hu
    simp only [PatternedComplex.Pattern.cutGlue, if_pos hu, PatternedComplex.Pattern.cutFlip,
      cutTet, cutBary, cutStep]
    have := y.2.2
    have := hcount y.1
    set m' := if P.count y.1 - y.2.1 = 0 then 0 else 4 * (P.count y.1 - y.2.1) + 1 with hm'
    have hle : m' ≤ 4 * dartGaps x y.1 := by rw [hm']; split_ifs <;> omega
    rw [dartPoint_flip _ (show 4 * dartGaps x y.1 - m' + m' = _ by omega)]
    exact placeMap_glue hcount hu (by omega)
  · replace hu : h.simplicialComplex.kind p.1 = .glued := hu
    have hk : h.simplicialComplex.kind (P.arc p).1 = .glued := (P.kind_arc p).trans hu
    simp only [PatternedComplex.Pattern.cutGlue, if_pos hu, PatternedComplex.Pattern.cutFlip,
      cutTet, cutBary, cutStep, P.fst_gluePoint]
    rw [← (eq_of_sameRegion_simplicial (P.sameRegion_arc p)).1, P.val_gluePoint hk]
    have := (P.arc p).2.2
    have := hcount (P.arc p).1
    exact placeMap_glue hcount hk (by omega)
  · cases hu

end LowDimensionalTopology.Tower
