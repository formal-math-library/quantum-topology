/-
The signed crossing matrix of a nice code bounds the rank of its homology.
-/
import Canon.Lemmas.FloerAnalysis.ALG.SignedCount
import Canon.Lemmas.FloerAnalysis.BDC.CodeOrientation
import Canon.Lemmas.FloerAnalysis.HAT.CodeBridge
import Canon.Lemmas.FloerAnalysis.HAT.CodePolygons
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The determinant of the crossing matrix against the rank of the homology

Orient the circles of a cell code.  A generator gives a bijection of the circles, and its sign is
the sign of this permutation times the local intersection signs at its points, so the determinant
of the crossing matrix is the signed count of the generators.  The boundary of an empty bigon or
square turns at its corners only, so along each circle the turns cancel; hence the local signs of
a pair of generators joined by a bigon differ once, and those joined by a square differ by a
transposition.  The differential exchanges the signs and the signed count is at most the rank of
the homology.

## Main results

* `FloerAnalysis.BDC.exists_generatorSign`: the signs, with their sum the determinant.
* `FloerAnalysis.BDC.natAbs_det_le_finrank_hatHomology`: the bound.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.BDC

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {s : Fin m × ZMod 4 → ℤˣ} {x y : Finset (Fin m)}
  {S : Finset (Fin m × ZMod 4)}

/-- How the boundary of a function on corners changes along the circle through the end `j` of the
crossing `p`: the square of its jump at that end minus that at the opposite end. -/
def turn (φ : Fin m × ZMod 4 → ℤ) (p : Fin m) (j : ZMod 4) : ℤ :=
  (φ (p, j) - φ (p, j - 1)) ^ 2 - (φ (p, j + 2) - φ (p, j + 1)) ^ 2

/-- The first end of a crossing on its lower or upper circle. -/
def firstEnd (b : Bool) : ZMod 4 :=
  bif b then 1 else 0

/-- The two ends of one family at a crossing are the first and the one opposite to it. -/
theorem filter_endColour :
    ∀ b : Bool, (univ.filter fun j : ZMod 4 => decide (j = 1 ∨ j = 3) = b) =
      {firstEnd b, firstEnd b + 2} := by decide

/-- **The turns cancel along each circle**: an arc has opposite signs and equal jumps at its two
ends. -/
theorem sum_turn_eq_zero (hc : CodeDarts.IsDartCode edge circ) (hs : IsEndOrientation edge s)
    {φ : Fin m × ZMod 4 → ℤ} (hφ : ∀ d, φ (faceNext edge d) = φ d) (b : Bool) (i : Fin g) :
    ∑ p with circ (p, b) = i, (s (p, firstEnd b) : ℤ) * turn φ p (firstEnd b) = 0 := by
  classical
  have hjump : ∀ d : Fin m × ZMod 4, φ (d.1, d.2 - 1) = φ (edge d) := fun d => by
    have h := hφ (edge d)
    rw [faceNext, hc.edge_edge] at h
    exact h
  have hT : ∑ d ∈ (univ : Finset (Fin m × ZMod 4)).filter
      (fun d => CodeDarts.endColour d = b ∧ circ (d.1, b) = i),
      (s d : ℤ) * (φ d - φ (edge d)) ^ 2 = 0 := by
    refine sum_involution (fun d _ => edge d) (fun d _ => ?_) (fun d _ _ => hc.edge_ne d)
      (fun d hd => ?_) fun d _ => hc.edge_edge d
    · rw [hs.neg_edge, hc.edge_edge, Units.val_neg]
      ring
    · obtain ⟨hcol, hi⟩ := (mem_filter.1 hd).2
      refine mem_filter.2 ⟨mem_univ _, (hc.colour_edge d).trans hcol, ?_⟩
      rw [← hcol, hc.circ_edge, hcol, hi]
  refine Eq.trans ?_ hT
  rw [sum_filter, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  dsimp only
  split_ifs with hp
  · rw [← sum_filter, show (univ.filter fun j : ZMod 4 =>
        CodeDarts.endColour (p, j) = b ∧ circ (p, b) = i) = {firstEnd b, firstEnd b + 2} by
      rw [← filter_endColour b]
      exact filter_congr fun j _ => and_iff_left hp]
    rw [sum_pair fun e => (by decide : ∀ j : ZMod 4, j ≠ j + 2) _ e, hs.neg_opposite,
      Units.val_neg, ← hjump, ← hjump, turn]
    simp only [add_sub_assoc, show (2 : ZMod 4) - 1 = 1 from rfl]
    ring
  · exact (sum_eq_zero fun j _ => if_neg fun h => hp h.2).symm

/-- At a crossing of a domain with values zero and one, without triples and opposite pairs of
corners, the turns along the two circles vanish where there is no corner and multiply to minus
the defect otherwise. -/
theorem turn_pattern : ∀ T : Finset (ZMod 4), T.card ≠ 3 →
    (∀ j, j ∈ T → j + 2 ∈ T → j + 1 ∈ T ∨ j + 3 ∈ T) →
    let f := fun j : ZMod 4 => if j ∈ T then (1 : ℤ) else 0
    (f 1 + f 3 - f 0 - f 2 = 0 →
      (f 0 - f 3) ^ 2 - (f 2 - f 1) ^ 2 = 0 ∧ (f 1 - f 0) ^ 2 - (f 3 - f 2) ^ 2 = 0) ∧
    (f 1 + f 3 - f 0 - f 2 ≠ 0 →
      ((f 0 - f 3) ^ 2 - (f 2 - f 1) ^ 2) * ((f 1 - f 0) ^ 2 - (f 3 - f 2) ^ 2) =
        -(f 1 + f 3 - f 0 - f 2)) := by
  decide

/-- The turns of an empty polygon vanish at the crossings in both tuples or in neither and have
product one at a point of `x` only and minus one at a point of `y` only. -/
theorem turn_polygon (hdom : HeegaardFloer.IsDomain edge P (CodeDarts.ind S) x y) {p : Fin m}
    (h3 : cornerCount S p ≠ 3)
    (hopp : ∀ j, (p, j) ∈ S → (p, j + 2) ∈ S → (p, j + 1) ∈ S ∨ (p, j + 3) ∈ S) :
    ((p ∈ x ↔ p ∈ y) → turn (CodeDarts.ind S) p 0 = 0 ∧ turn (CodeDarts.ind S) p 1 = 0) ∧
    (p ∈ x → p ∉ y → turn (CodeDarts.ind S) p 0 * turn (CodeDarts.ind S) p 1 = 1) ∧
    (p ∈ y → p ∉ x → turn (CodeDarts.ind S) p 0 * turn (CodeDarts.ind S) p 1 = -1) := by
  obtain ⟨h0, h1⟩ := turn_pattern (univ.filter fun j => (p, j) ∈ S) h3
    fun j => by simpa using hopp j
  have hp := hdom.2.2 p
  have e0 : (0 : ZMod 4) - 1 = 3 ∧ (0 : ZMod 4) + 2 = 2 ∧ (0 : ZMod 4) + 1 = 1 ∧
      (1 : ZMod 4) - 1 = 0 ∧ (1 : ZMod 4) + 2 = 3 ∧ (1 : ZMod 4) + 1 = 2 := by decide
  simp only [mem_filter, mem_univ, true_and] at h0 h1
  simp only [CodeDarts.ind] at hp
  simp only [turn, CodeDarts.ind, e0.1, e0.2.1, e0.2.2.1, e0.2.2.2.1, e0.2.2.2.2.1,
    e0.2.2.2.2.2]
  rw [hp] at h0 h1
  refine ⟨fun h => h0 ?_, fun hx hy => (h1 ?_).trans ?_, fun hy hx => (h1 ?_).trans ?_⟩ <;>
    simp [*]

/-- A point of one generator that the other lacks shares its circle of either family with a point
of the other that the first lacks. -/
theorem exists_partner (hy : IsGenerator circ y) (hx : IsGenerator circ x) (b : Bool) {p : Fin m}
    (hp : p ∈ x \ y) : ∃ q ∈ y \ x, circ (q, b) = circ (p, b) := by
  obtain ⟨q, hq⟩ := card_pos.1 ((hy b (circ (p, b))).symm ▸ one_pos)
  obtain ⟨hqy, hqc⟩ := mem_filter.1 hq
  refine ⟨q, mem_sdiff.2 ⟨hqy, fun hqx => (mem_sdiff.1 hp).2 ?_⟩, hqc⟩
  exact CodeDarts.eq_of_circ_eq hx (mem_sdiff.1 hp).1 hqx hqc ▸ hqy

/-- A function that cancels along the circles of one family has opposite values at the points of
two generators on a circle, so opposite products up to sign. -/
theorem prod_sdiff_eq_prod_neg (hx : IsGenerator circ x) (hy : IsGenerator circ y) (b : Bool)
    {f : Fin m → ℤ} (h0 : ∀ p, (p ∈ x ↔ p ∈ y) → f p = 0)
    (hsum : ∀ i, ∑ p with circ (p, b) = i, f p = 0) :
    ∏ p ∈ x \ y, f p = ∏ q ∈ y \ x, -f q := by
  classical
  choose q hq hqc using fun p (hp : p ∈ x \ y) => exists_partner hy hx b hp
  refine prod_bij q hq (fun p₁ h₁ p₂ h₂ e => ?_) (fun r hr => ?_) fun p hp => ?_
  · exact CodeDarts.eq_of_circ_eq hx (mem_sdiff.1 h₂).1 (mem_sdiff.1 h₁).1
      ((hqc p₁ h₁).symm.trans (congrArg (fun t => circ (t, b)) e |>.trans (hqc p₂ h₂)))
  · obtain ⟨p, hp, hpc⟩ := exists_partner hx hy b hr
    exact ⟨p, hp, CodeDarts.eq_of_circ_eq hy (mem_sdiff.1 hr).1 (mem_sdiff.1 (hq p hp)).1
      ((hqc p hp).trans hpc)⟩
  · obtain ⟨hpx, hpy⟩ := mem_sdiff.1 hp
    obtain ⟨hqy, hqx⟩ := mem_sdiff.1 (hq p hp)
    have hne : p ≠ q p hp := fun e => hpy (e ▸ hqy)
    have hkey : f p + f (q p hp) = 0 := by
      rw [← sum_pair hne, ← hsum (circ (p, b))]
      refine sum_subset (fun r hr => ?_) fun r hr hr' => h0 r ?_
      · rcases mem_insert.1 hr with rfl | hr
        · exact mem_filter.2 ⟨mem_univ _, rfl⟩
        · exact mem_filter.2 ⟨mem_univ _, mem_singleton.1 hr ▸ hqc p hp⟩
      · simp only [mem_insert, mem_singleton, not_or] at hr'
        obtain ⟨-, hrc⟩ := mem_filter.1 hr
        exact ⟨fun h => absurd (CodeDarts.eq_of_circ_eq hx hpx h hrc) hr'.1,
          fun h => absurd (CodeDarts.eq_of_circ_eq hy hqy h (hrc.trans (hqc p hp).symm)) hr'.2⟩
    linarith

/-- **The local signs of two generators joined by a polygon differ by a sign for each point that
moves.** -/
theorem prod_crossingSign_eq (hc : CodeDarts.IsDartCode edge circ) (hs : IsEndOrientation edge s)
    (hx : IsGenerator circ x) (hy : IsGenerator circ y)
    (hdom : HeegaardFloer.IsDomain edge P (CodeDarts.ind S) x y)
    (h3 : ∀ p, cornerCount S p ≠ 3)
    (hopp : ∀ p j, (p, j) ∈ S → (p, j + 2) ∈ S → (p, j + 1) ∈ S ∨ (p, j + 3) ∈ S) :
    ∏ p ∈ x, crossingSign s p = (-1) ^ (y \ x).card * ∏ p ∈ y, crossingSign s p := by
  set f : Bool → Fin m → ℤ := fun b p =>
    (s (p, firstEnd b) : ℤ) * turn (CodeDarts.ind S) p (firstEnd b)
  have hzero : ∀ b p, (p ∈ x ↔ p ∈ y) → f b p = 0 := fun b p h => by
    obtain ⟨e0, e1⟩ := (turn_polygon hdom (h3 p) (hopp p)).1 h
    cases b <;> simp [f, firstEnd, e0, e1]
  have h := congrArg₂ (· * ·)
    (prod_sdiff_eq_prod_neg hx hy false (hzero false) (sum_turn_eq_zero hc hs hdom.1 false))
    (prod_sdiff_eq_prod_neg hx hy true (hzero true) (sum_turn_eq_zero hc hs hdom.1 true))
  simp only [← prod_mul_distrib] at h
  have hmul : ∀ p, f false p * f true p = (crossingSign s p : ℤ) *
      (turn (CodeDarts.ind S) p 0 * turn (CodeDarts.ind S) p 1) := fun p => by
    simp only [f, firstEnd, cond_false, cond_true, crossingSign, Units.val_mul]
    ring
  rw [prod_congr rfl (fun p hp => by
      rw [hmul, (turn_polygon hdom (h3 p) (hopp p)).2.1 (mem_sdiff.1 hp).1 (mem_sdiff.1 hp).2,
        mul_one] : ∀ p ∈ x \ y, f false p * f true p = (crossingSign s p : ℤ)),
    prod_congr rfl (fun p hp => by
      rw [neg_mul_neg, hmul,
        (turn_polygon hdom (h3 p) (hopp p)).2.2 (mem_sdiff.1 hp).1 (mem_sdiff.1 hp).2,
        mul_neg_one] : ∀ p ∈ y \ x, -f false p * -f true p = -(crossingSign s p : ℤ)),
    prod_neg] at h
  have h' : ∏ p ∈ x \ y, crossingSign s p = (-1) ^ (y \ x).card * ∏ p ∈ y \ x, crossingSign s p :=
    Units.ext (by push_cast; exact h)
  rw [← prod_inter_mul_prod_sdiff x y, ← prod_inter_mul_prod_sdiff y x, h', inter_comm x y,
    mul_left_comm]

/-- **The corners of a square are crosswise**: no point that appears shares both circles with one
that disappears. -/
theorem not_shared_circles_of_square (hc : CodeDarts.IsDartCode edge circ)
    (hnice : HasBigonSquareFaces edge P) (hx : IsGenerator circ x) (hy : IsGenerator circ y)
    (hS : IsEmptyPolygon edge P 2 S x y) {p q : Fin m} (hp : p ∈ x \ y) (hq : q ∈ y \ x)
    (hlow : circ (q, false) = circ (p, false)) (hup : circ (q, true) = circ (p, true)) : False := by
  classical
  obtain ⟨hdom', hfour, h3, -, hchi, hopp, -⟩ := hS
  have hdom : HeegaardFloer.IsDomain edge P (CodeDarts.ind S) x y := hdom'
  have hclosed : ∀ d, faceNext edge d ∈ S ↔ d ∈ S := fun d => by
    rw [← CodeDarts.ind_ne_zero, ← CodeDarts.ind_ne_zero, hdom.1]
  have hoff : ∀ d ∈ S, d ∉ P := fun d hd hP => CodeDarts.ind_ne_zero.2 hd (hdom.2.1 d hP)
  have hone := fun p => CodeDarts.cornerCount_eq_one_iff hdom (h3 p) (hopp p)
  have heul := (CodeDarts.euler_eq_iff hc hclosed (fun d hd => hnice d (hoff d hd)) h3 hopp).1 hchi
  have hB : S.filter (fun d => faceNext edge (faceNext edge d) = d) = ∅ :=
    card_eq_zero.1 (by omega)
  set C : Fin m × ZMod 4 → Prop := fun d => ¬ (d.1 ∈ x ↔ d.1 ∈ y)
  have htip : ∀ d, C d → ∃ r, (CodeDarts.codeMap hc).AtVertex d r ∧
      (CodeDarts.codeMap hc).IsTip (CodeDarts.ind S) r := fun d hd => by
    obtain ⟨j, hj⟩ := card_eq_one.1 ((hone d.1).2 hd)
    have hj' : ∀ i, (d.1, i) ∈ S ↔ i = j := fun i => by simpa using Finset.ext_iff.1 hj i
    have hne : ∀ j : ZMod 4, j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 3 ≠ j := by decide
    refine ⟨(d.1, j), (CodeDarts.atVertex_iff hc _ _).2 rfl, ?_⟩
    rw [DartMap.IsTip, CodeDarts.codeMap_rot_rot_rot, CodeDarts.codeMap_rot_rot,
      CodeDarts.codeMap_rot]
    simp [CodeDarts.ind, hj', hne j]
  have hsq : DartMap.IsSquareDomain (CodeDarts.codeMap hc) C (CodeDarts.ind S) := by
    refine ⟨fun d => by rw [CodeDarts.codeMap_next, hdom.1], CodeDarts.ind_nonneg S,
      fun d hd => ?_, fun _ => Iff.rfl,
      fun d hd => (CodeDarts.balanced_and_defect hc hdom d).1 (not_not.1 hd), fun d hd => ?_⟩
    · refine (CodeDarts.isSquareAt_or_next_next hc hnice
        (hoff d (CodeDarts.ind_ne_zero.1 hd.ne'))).resolve_right fun e => ?_
      rw [CodeDarts.codeMap_next, CodeDarts.codeMap_next] at e
      exact eq_empty_iff_forall_notMem.1 hB d
        (mem_filter.2 ⟨CodeDarts.ind_ne_zero.1 hd.ne', e⟩)
    · obtain ⟨r, hr, hrt⟩ := htip d hd
      rcases hr with e | e | e | e <;> subst e <;> simp [hrt]
  have hsum : ∑ d with C d, CodeDarts.ind S d ≤ 4 := by
    rw [CodeDarts.sum_ind_filter S fun p => ¬ (p ∈ x ↔ p ∈ y)]
    rw [sum_congr rfl fun p _ => show (if ¬ (p ∈ x ↔ p ∈ y) then cornerCount S p else 0) =
        if cornerCount S p = 1 then 1 else 0 by
      by_cases h : cornerCount S p = 1
      · rw [if_pos ((hone p).1 h), if_pos h, h]
      · rw [if_neg (mt (hone p).2 h), if_neg h],
      ← card_filter, hfour]
    norm_num
  have hCp : C (p, 0) := by simp [C, (mem_sdiff.1 hp).1, (mem_sdiff.1 hp).2]
  obtain ⟨k, hk, hkt⟩ := htip _ hCp
  have hkp : k.1 = p := (CodeDarts.atVertex_iff hc _ _).1 hk
  have hCk : C k := by simp [C, hkp, (mem_sdiff.1 hp).1, (mem_sdiff.1 hp).2]
  obtain ⟨L, n, hR, -, -, -, hcor, -⟩ :=
    DartMap.exists_rectangle_balanced_sub hsq (by convert hsum) hCk hkt
  set v : ℕ → ℕ → Fin m := fun a b => ((CodeDarts.codeMap hc).pos k a b).1
  have hv : ∀ r : Fin m, ¬ (r ∈ x ↔ r ∈ y) ↔
      r = v 0 0 ∨ r = v L 0 ∨ r = v 0 n ∨ r = v L n := fun r => by
    refine (hcor (r, 0)).trans ?_
    simp only [CodeDarts.atVertex_iff, v]
    constructor
    · rintro ⟨a, b, rfl | rfl, rfl | rfl, h⟩ <;> simp [h]
    · rintro (h | h | h | h)
      exacts [⟨0, 0, .inl rfl, .inl rfl, h⟩, ⟨L, 0, .inr rfl, .inl rfl, h⟩,
        ⟨0, n, .inl rfl, .inr rfl, h⟩, ⟨L, n, .inr rfl, .inr rfl, h⟩]
  -- the four corners are four crossings
  have h4 : [v 0 0, v L 0, v 0 n, v L n].Nodup := by
    have hcard : [v 0 0, v L 0, v 0 n, v L n].toFinset.card = 4 := by
      rw [← show (univ.filter fun p => cornerCount S p = 1) =
          [v 0 0, v L 0, v 0 n, v L n].toFinset from Finset.ext fun r => by
        simp [hone r, hv r], hfour]
    rw [List.card_toFinset] at hcard
    rw [← List.dedup_eq_self]
    exact (List.dedup_sublist _).eq_of_length hcard
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h4
  have hdist : v 0 0 ≠ v L 0 ∧ v 0 0 ≠ v 0 n ∧ v L n ≠ v L 0 :=
    ⟨h4.1.1, h4.1.2.1, Ne.symm h4.2.1.2⟩
  have hne4 : v L 0 ≠ v 0 n := h4.2.1.1
  set c := CodeDarts.endColour k
  have hbot : circ (v L 0, c) = circ (v 0 0, c) :=
    CodeDarts.circ_row hc (N := CodeDarts.codeMap hc) (π := id) (fun _ => rfl) (fun _ => rfl) hR
      le_rfl (Nat.zero_le _)
  have hleft : circ (v 0 n, !c) = circ (v 0 0, !c) := CodeDarts.circ_column hc k 0 n
  have hboth : ∀ b : Bool, circ (q, b) = circ (p, b) := fun b => by cases b <;> assumption
  have hv00 : v 0 0 = p := hkp
  obtain ⟨hqy, hqx⟩ := mem_sdiff.1 hq
  obtain ⟨hpx, hpy⟩ := mem_sdiff.1 hp
  -- a neighbour of a point of `x` is a point of `y`
  have hnb : ∀ {r : Fin m}, (r = v L 0 ∨ r = v 0 n) → r ∈ y ∧ r ∉ x := fun {r} hr => by
    have hC : ¬ (r ∈ x ↔ r ∈ y) := (hv r).2 (by tauto)
    suffices r ∉ x by tauto
    rintro hrx
    rcases hr with rfl | rfl
    · exact hdist.1 (hv00.trans (CodeDarts.eq_of_circ_eq hx hpx hrx (by rw [hbot, hv00])).symm)
    · exact hdist.2.1 (hv00.trans (CodeDarts.eq_of_circ_eq hx hpx hrx (by rw [hleft, hv00])).symm)
  rcases (hv q).1 (by tauto) with h | h | h | h
  · exact hqx (h.trans hv00 ▸ hpx)
  · obtain ⟨hny, -⟩ := hnb (Or.inr rfl)
    have e := CodeDarts.eq_of_circ_eq hy hny hqy (by rw [hboth, ← hv00, hleft])
    rw [← h, e] at hne4
    exact hne4 rfl
  · obtain ⟨hny, -⟩ := hnb (Or.inl rfl)
    have e := CodeDarts.eq_of_circ_eq hy hny hqy (by rw [hboth, ← hv00, hbot])
    rw [← h, e] at hne4
    exact hne4 rfl
  · obtain ⟨hny, -⟩ := hnb (Or.inl rfl)
    have e := CodeDarts.eq_of_circ_eq hy hny hqy (by rw [hboth, ← hv00, hbot])
    exact hdist.2.2 (h.symm.trans e)

/-- A generator is the set of a tuple of crossings indexed by the upper circles, whose lower
circles form a permutation; tuple and permutation are unique. -/
theorem existsUnique_tuple (hx : IsGenerator circ x) :
    ∃! cσ : (Fin g → Fin m) × Equiv.Perm (Fin g),
      ∀ i, cσ.1 i ∈ x ∧ circ (cσ.1 i, true) = i ∧ circ (cσ.1 i, false) = cσ.2 i := by
  have hex : ∀ i, ∃ p, p ∈ x ∧ circ (p, true) = i := fun i => by
    obtain ⟨p, hp⟩ := card_pos.1 ((hx true i).symm ▸ one_pos)
    exact ⟨p, mem_filter.1 hp⟩
  choose c hc hci using hex
  have hinj : Injective fun i => circ (c i, false) := fun i j h => by
    rw [← hci i, ← hci j, CodeDarts.eq_of_circ_eq hx (hc j) (hc i) h]
  refine ⟨(c, Equiv.ofBijective _ ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩),
    fun i => ⟨hc i, hci i, rfl⟩, fun cσ h => ?_⟩
  have e : cσ.1 = c := funext fun i =>
    CodeDarts.eq_of_circ_eq hx (hc i) (h i).1 ((h i).2.1.trans (hci i).symm)
  refine Prod.ext e (Equiv.ext fun i => ?_)
  rw [← (h i).2.2, e]
  rfl

/-- The tuple of a generator runs over all of it. -/
theorem image_tuple (hx : IsGenerator circ x) {c : Fin g → Fin m}
    (hc : ∀ i, c i ∈ x ∧ circ (c i, true) = i) : univ.image c = x := by
  ext p
  refine ⟨fun hp => ?_, fun hp => mem_image.2 ⟨circ (p, true), mem_univ _, ?_⟩⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hp
    exact (hc i).1
  · exact CodeDarts.eq_of_circ_eq hx hp (hc _).1 (hc _).2

/-- A tuple of crossings indexed by their upper circles repeats none. -/
theorem injective_tuple {c : Fin g → Fin m} (hc : ∀ i, circ (c i, true) = i) : Injective c :=
  fun i j e => by rw [← hc i, e, hc j]

/-- A tuple of crossings with one on each upper and each lower circle is a generator. -/
theorem isGenerator_image {c : Fin g → Fin m} {σ : Equiv.Perm (Fin g)}
    (hc : ∀ i, circ (c i, true) = i ∧ circ (c i, false) = σ i) :
    IsGenerator circ (univ.image c) := by
  intro b i
  refine card_eq_one.2 ⟨bif b then c i else c (σ.symm i), Finset.ext fun p => ?_⟩
  simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨⟨j, rfl⟩, h⟩
    cases b
    · rw [(hc j).2] at h
      simp [← h]
    · rw [(hc j).1] at h
      simp [h]
  · rintro rfl
    cases b
    · exact ⟨⟨σ.symm i, rfl⟩, by simp [(hc _).2]⟩
    · exact ⟨⟨i, rfl⟩, by simp [(hc _).1]⟩

/-- **The signs of the generators**: their sum is the determinant of the crossing matrix. -/
theorem exists_generatorSign (circ : Fin m × Bool → Fin g) (ε : Fin m → ℤˣ) :
    ∃ sg : {x : Finset (Fin m) // IsGenerator circ x} → ℤˣ,
      (∀ x (c : Fin g → Fin m) (σ : Equiv.Perm (Fin g)),
        (∀ i, c i ∈ x.1 ∧ circ (c i, true) = i ∧ circ (c i, false) = σ i) →
          sg x = Equiv.Perm.sign σ * ∏ p ∈ x.1, ε p) ∧
      (crossingMatrix circ ε).det = ∑ x, (sg x : ℤ) := by
  classical
  choose cσ hcσ huniq using fun x : {x : Finset (Fin m) // IsGenerator circ x} =>
    existsUnique_tuple x.2
  refine ⟨fun x => Equiv.Perm.sign (cσ x).2 * ∏ p ∈ x.1, ε p, fun x c σ h => ?_, ?_⟩
  · show _ * _ = _
    rw [← huniq x (c, σ) h]
  rw [Matrix.det_apply']
  simp only [crossingMatrix_apply, prod_univ_sum, mul_sum]
  rw [sum_sigma']
  refine sum_bij' (fun a ha => ⟨univ.image a.2, isGenerator_image (σ := a.1) fun i => ?_⟩)
    (fun x _ => ⟨(cσ x).2, (cσ x).1⟩) (fun _ _ => mem_univ _) (fun x _ => ?_) (fun a ha => ?_)
    (fun x _ => Subtype.ext (image_tuple x.2 fun i => ⟨(hcσ x i).1, (hcσ x i).2.1⟩))
    fun a ha => ?_
  · have := (mem_filter.1 (Fintype.mem_piFinset.1 (mem_sigma.1 ha).2 i)).2
    exact ⟨this.2, this.1⟩
  · simp only [mem_sigma, mem_univ, true_and, Fintype.mem_piFinset, mem_filter]
    exact fun i => ⟨(hcσ x i).2.2, (hcσ x i).2.1⟩
  · obtain ⟨σ, c⟩ := a
    simp only [mem_sigma, mem_univ, true_and, Fintype.mem_piFinset, mem_filter] at ha
    have h := huniq ⟨univ.image c, isGenerator_image (σ := σ) fun i => ⟨(ha i).2, (ha i).1⟩⟩
      (c, σ) fun i => ⟨mem_image_of_mem _ (mem_univ i), (ha i).2, (ha i).1⟩
    simp only [← h]
  · obtain ⟨σ, c⟩ := a
    simp only [mem_sigma, mem_univ, true_and, Fintype.mem_piFinset, mem_filter] at ha
    have h := huniq ⟨univ.image c, isGenerator_image (σ := σ) fun i => ⟨(ha i).2, (ha i).1⟩⟩
      (c, σ) fun i => ⟨mem_image_of_mem _ (mem_univ i), (ha i).2, (ha i).1⟩
    simp only [← h, Units.val_mul, Units.coe_prod]
    rw [prod_image fun i _ j _ e => injective_tuple (fun i => (ha i).2) e]
    rfl

/-- **The differential changes the sign.** -/
theorem sign_ne_of_isEmptyPolygon (hc : CodeDarts.IsDartCode edge circ)
    (hnice : HasBigonSquareFaces edge P) (hs : IsEndOrientation edge s)
    (hx : IsGenerator circ x) (hy : IsGenerator circ y)
    (hS : IsEmptyPolygon edge P 1 S x y ∨ IsEmptyPolygon edge P 2 S x y)
    {c d : Fin g → Fin m} {σ τ : Equiv.Perm (Fin g)}
    (hσ : ∀ i, c i ∈ x ∧ circ (c i, true) = i ∧ circ (c i, false) = σ i)
    (hτ : ∀ i, d i ∈ y ∧ circ (d i, true) = i ∧ circ (d i, false) = τ i) :
    Equiv.Perm.sign σ * ∏ p ∈ x, crossingSign s p =
      -(Equiv.Perm.sign τ * ∏ p ∈ y, crossingSign s p) := by
  classical
  obtain ⟨n, hn12, hdom, hcard, h3, -, -, hopp, -⟩ :
      ∃ n, (n = 1 ∨ n = 2) ∧ IsEmptyPolygon edge P n S x y :=
    hS.elim (fun h => ⟨1, Or.inl rfl, h⟩) fun h => ⟨2, Or.inr rfl, h⟩
  rw [prod_crossingSign_eq hc hs hx hy hdom h3 hopp]
  -- the crossings that move
  have hxy : x.card = y.card := by
    rw [← image_tuple hx fun i => ⟨(hσ i).1, (hσ i).2.1⟩,
      ← image_tuple hy fun i => ⟨(hτ i).1, (hτ i).2.1⟩,
      card_image_of_injective _ (injective_tuple fun i => (hσ i).2.1),
      card_image_of_injective _ (injective_tuple fun i => (hτ i).2.1)]
  have hsym : (x \ y).card = (y \ x).card := card_sdiff_comm hxy
  have hmov : (x \ y).card = n := by
    have e : (univ.filter fun p => cornerCount S p = 1) = (x \ y) ∪ (y \ x) :=
      Finset.ext fun p => by
        simp only [mem_filter, mem_univ, true_and, mem_union, mem_sdiff,
          CodeDarts.cornerCount_eq_one_iff hdom (h3 p) (hopp p)]
        tauto
    rw [e, card_union_of_disjoint (disjoint_sdiff_sdiff)] at hcard
    omega
  have hsame : ∀ i, c i ∈ y → d i = c i := fun i h =>
    CodeDarts.eq_of_circ_eq hy h (hτ i).1 ((hτ i).2.1.trans (hσ i).2.1.symm)
  have hmove : ∀ i, c i ∉ y → c i ∈ x \ y ∧ d i ∈ y \ x := fun i h =>
    ⟨mem_sdiff.2 ⟨(hσ i).1, h⟩, mem_sdiff.2 ⟨(hτ i).1, fun hd =>
      h (CodeDarts.eq_of_circ_eq hx (hσ i).1 hd ((hτ i).2.1.trans (hσ i).2.1.symm) ▸ (hτ i).1)⟩⟩
  rcases hn12 with rfl | rfl
  · -- a bigon keeps the permutation
    obtain ⟨p, hp⟩ := card_eq_one.1 hmov
    obtain ⟨q, hq⟩ := card_eq_one.1 (hsym ▸ hmov)
    have hpq : circ (q, false) = circ (p, false) := by
      obtain ⟨r, hr, hrc⟩ := exists_partner hy hx false (hp ▸ mem_singleton_self p)
      rw [hq, mem_singleton] at hr
      rwa [hr] at hrc
    have hστ : τ = σ := Equiv.ext fun i => by
      rw [← (hσ i).2.2, ← (hτ i).2.2]
      by_cases h : c i ∈ y
      · rw [hsame i h]
      · obtain ⟨h1, h2⟩ := hmove i h
        rw [hp, mem_singleton] at h1
        rw [hq, mem_singleton] at h2
        rw [h1, h2, hpq]
    rw [hστ, ← hsym, hmov]
    simp
  · -- a square exchanges two lower circles
    have hnot := fun p q => not_shared_circles_of_square hc hnice hx hy
      (p := p) (q := q) (hS.resolve_left fun h => by
        have := h.2.1
        omega)
    obtain ⟨p₁, p₂, hp12, hp⟩ := card_eq_two.1 hmov
    set i₁ := circ (p₁, true)
    set i₂ := circ (p₂, true)
    have hp₁ : p₁ ∈ x \ y := hp ▸ mem_insert_self _ _
    have hp₂ : p₂ ∈ x \ y := hp ▸ mem_insert_of_mem (mem_singleton_self _)
    have hc₁ : c i₁ = p₁ :=
      CodeDarts.eq_of_circ_eq hx (mem_sdiff.1 hp₁).1 (hσ _).1 (hσ _).2.1
    have hc₂ : c i₂ = p₂ :=
      CodeDarts.eq_of_circ_eq hx (mem_sdiff.1 hp₂).1 (hσ _).1 (hσ _).2.1
    have hne : i₁ ≠ i₂ := fun e => hp12 (by rw [← hc₁, e, hc₂])
    have hcross : ∀ i j, (i = i₁ ∧ j = i₂ ∨ i = i₂ ∧ j = i₁) → τ i = σ j := by
      intro i j hij
      obtain ⟨h1, h2⟩ := hmove i (by
        rcases hij with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [hc₁, hc₂, (mem_sdiff.1 hp₁).2,
          (mem_sdiff.1 hp₂).2])
      obtain ⟨r, hr, hrc⟩ := exists_partner hx hy false h2
      have hup : circ (d i, true) = circ (c i, true) := (hτ i).2.1.trans (hσ i).2.1.symm
      have hri : r ≠ c i := fun e => hnot _ _ h1 h2 (e ▸ hrc).symm hup
      have hrj : r = c j := by
        rw [hp, mem_insert, mem_singleton] at hr
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hc₁, hc₂] at hri ⊢ <;> tauto
      rw [← (hτ i).2.2, ← (hσ j).2.2, ← hrj, hrc]
    have hτσ : τ = σ * Equiv.swap i₁ i₂ := Equiv.ext fun i => by
      rw [Equiv.Perm.mul_apply]
      by_cases h1 : i = i₁
      · rw [h1, Equiv.swap_apply_left]
        exact hcross _ _ (Or.inl ⟨rfl, rfl⟩)
      by_cases h2 : i = i₂
      · rw [h2, Equiv.swap_apply_right]
        exact hcross _ _ (Or.inr ⟨rfl, rfl⟩)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, ← (hσ i).2.2, ← (hτ i).2.2, hsame i ?_]
      by_contra h
      have := (hmove i h).1
      rw [hp, mem_insert, mem_singleton] at this
      rcases this with e | e
      · exact h1 ((hσ i).2.1.symm.trans (congrArg (fun p => circ (p, true)) e))
      · exact h2 ((hσ i).2.1.symm.trans (congrArg (fun p => circ (p, true)) e))
    rw [hτσ, ← hsym, hmov, map_mul, Equiv.Perm.sign_swap hne]
    simp

/-- **The bound.**  For any orientation of the circles of a nice code whose differential squares to
zero the absolute value of the determinant of the crossing matrix is at most the dimension of
the homology. -/
theorem natAbs_det_le_finrank_hatHomology (hc : CodeDarts.IsDartCode edge circ)
    (hnice : HasBigonSquareFaces edge P) (hs : IsEndOrientation edge s)
    (hd : hatDifferential edge circ P ∘ₗ hatDifferential edge circ P = 0) :
    (crossingMatrix circ (crossingSign s)).det.natAbs ≤
      Module.finrank (ZMod 2) (hatHomology edge circ P) := by
  classical
  obtain ⟨sg, hsg, hdet⟩ := exists_generatorSign circ (crossingSign s)
  let δ : ({x : Finset (Fin m) // IsGenerator circ x} →₀ ZMod 2) →ₗ[ZMod 2]
      ({x : Finset (Fin m) // IsGenerator circ x} →₀ ZMod 2) :=
    (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) _).symm.toLinearMap ∘ₗ
      hatDifferential edge circ P ∘ₗ
      (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) _).toLinearMap
  have hδ : ∀ x y, δ (Finsupp.single x 1) y = (polygonCount edge P x.1 y.1 : ZMod 2) :=
    fun x y => by
      simp [δ, hatDifferential]
  obtain ⟨e⟩ := CodeBridge.nonempty_equiv_differentialHomology edge circ P (Equiv.refl _) δ hδ
  have hsq : δ ∘ₗ δ = 0 := LinearMap.ext fun v => by
    simp [δ, show ∀ w, hatDifferential edge circ P (hatDifferential edge circ P w) = 0 from
      LinearMap.congr_fun hd]
  have hflip : ∀ x y, δ (Finsupp.single x 1) y ≠ 0 → sg y ≠ sg x := fun x y hne => by
    rw [hδ] at hne
    obtain ⟨F, hF⟩ := card_pos.1 (Nat.pos_of_ne_zero fun h0 => hne (by
      rw [polygonCount] at *
      rw [h0, Nat.cast_zero]))
    obtain ⟨⟨c, σ⟩, hσ, -⟩ := existsUnique_tuple x.2
    obtain ⟨⟨d, τ⟩, hτ, -⟩ := existsUnique_tuple y.2
    rw [hsg y d τ hτ, hsg x c σ hσ,
      sign_ne_of_isEmptyPolygon hc hnice hs x.2 y.2 (mem_filter.1 hF).2 hσ hτ]
    exact (units_ne_neg_self _)
  have h := abs_sum_sign_le_finrank hsq hflip
  rw [← hdet, ← e.finrank_eq, Int.abs_eq_natAbs] at h
  exact_mod_cast h

end FloerAnalysis.BDC
