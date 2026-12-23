/-
The closed tube around an edge of glued tetrahedra.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.EdgeChart

/-!
# The tube around an edge

A point near an edge of glued truncated tetrahedra has a ratio `z` in which it divides the edge, a
distance `r` from the edge and a place `β` between `0` and `N * r` around it, where `N` is the
number of sectors: in the `j`-th sector it is `j * r` and the last coordinate.  The planes at which
the ends of the edge are cut off are `z = 0` and `z = 1`.  So the closed tube of radius `1 / 12`
around the edge is a product, linear in every sector.

## Main definitions and results

* `ComparisonTheorems.IdealTriangulation.tubePoint`: the point with given ratio, distance and place.
* `ComparisonTheorems.IdealTriangulation.tubePoint_eq`: the point in the coordinates of a sector.
* `ComparisonTheorems.IdealTriangulation.continuous_tubePoint`
* `ComparisonTheorems.IdealTriangulation.eq_or_of_tubePoint_eq`: only the places `0` and `N * r` agree.
* `ComparisonTheorems.IdealTriangulation.isOpen_image_tubePoint`: open sets of places give open sets.
-/

open Equiv TuraevViro Complex Topology
open scoped Real

noncomputable section

namespace ComparisonTheorems.IdealTriangulation

/-- Ratio, distance and place of the points near an edge with `N` sectors. -/
def Tube (N : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 1 ∧ p.2.1 ∈ Set.Icc 0 (1 / 12) ∧ p.2.2 ∈ Set.Icc 0 (N * p.2.1)}

/-- The coordinates of the point that divides an edge in the ratio `z` and has the last two
coordinates `a` and `d`. -/
def tubeCoord (z a d : ℝ) : Fin 4 → ℝ :=
  ![2 / 3 - z * (1 / 3 + (a + d)), 2 / 3 - (1 - z) * (1 / 3 + (a + d)), a, d]

/-- Near the edge these are points of the truncated tetrahedron. -/
theorem tubeCoord_mem {z a d : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h : a + d ≤ 1 / 12) : tubeCoord z a d ∈ Piece := by
  obtain ⟨h0, h1⟩ := hz
  refine mem_piece.2 ⟨fun i => ?_, ?_, fun i => ?_⟩
  · fin_cases i
    · change 0 ≤ 2 / 3 - z * (1 / 3 + (a + d))
      nlinarith
    · change 0 ≤ 2 / 3 - (1 - z) * (1 / 3 + (a + d))
      nlinarith
    · exact ha
    · exact hd
  · simp only [tubeCoord, Fin.sum_univ_four, Matrix.cons_val]
    ring
  · fin_cases i
    · change 2 / 3 - z * (1 / 3 + (a + d)) ≤ 2 / 3
      nlinarith
    · change 2 / 3 - (1 - z) * (1 / 3 + (a + d)) ≤ 2 / 3
      nlinarith
    · change a ≤ 2 / 3
      linarith
    · change d ≤ 2 / 3
      linarith

/-- The point in the `j`-th sector with given ratio, distance and place. -/
def sectorPoint {N : ℕ} (p : Tube N) (j : ℤ) (h : j * p.1.2.1 ≤ p.1.2.2)
    (h' : p.1.2.2 ≤ (j + 1) * p.1.2.1) : Piece :=
  ⟨tubeCoord p.1.1 ((j + 1) * p.1.2.1 - p.1.2.2) (p.1.2.2 - j * p.1.2.1),
    tubeCoord_mem p.2.1 (sub_nonneg.2 h') (sub_nonneg.2 h)
      ((by ring : _ = p.1.2.1).trans_le p.2.2.1.2)⟩

/-- Every place lies in a sector. -/
theorem exists_sector {N : ℕ} (p : Tube N) :
    ∃ j : ℕ, (j = 0 ∨ j < N) ∧ (j : ℤ) * p.1.2.1 ≤ p.1.2.2 ∧
      p.1.2.2 ≤ ((j : ℤ) + 1) * p.1.2.1 := by
  obtain ⟨⟨z, r, β⟩, hz, ⟨hr, hr'⟩, hβ, hβ'⟩ := p
  simp only at hz hr hr' hβ hβ' ⊢
  by_contra! h
  have key : ∀ j : ℕ, j ≤ N → j * r ≤ β := by
    intro j
    induction j with
    | zero => intro; simpa using hβ
    | succ j ih =>
      intro hj
      have := h j (Or.inr (by omega)) (by simpa using ih (by omega))
      push_cast at this ⊢
      exact this.le
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := h 0 (Or.inl rfl) (by simpa using hβ)
    push_cast at this hβ'
    linarith
  · obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
    have := h j (Or.inr (by omega)) (by simpa using key j (by omega))
    push_cast at this hβ'
    linarith

variable {Tet Face : Type} {side : Face × Bool ≃ Tet × Fin 4} {perm : Face → Perm (Fin 4)}
  (hperm : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2) (φ : Tet × Perm (Fin 4))

/-- The point of the glued space near the edge of the flag `φ` with given ratio, distance and
place. -/
def tubePoint (p : Tube (sectors hperm φ)) : GluedSpace side perm fun _ _ => True :=
  edgePoint hperm φ (exists_sector p).choose
    (sectorPoint p _ (exists_sector p).choose_spec.2.1 (exists_sector p).choose_spec.2.2)

/-- The place in the plane does not depend on the sector. -/
theorem planar_eq_of_place {N : ℕ} {k : ℤ} {r β : ℝ} :
    planar N k ((k + 1) * r - β) (β - k * r) = r * exp ((2 * π * (β / r) / N : ℝ) * I) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [planar]
  · have h1 : (k + 1) * r - β + (β - k * r) = r := by ring
    rw [planar, h1]
    congr 4
    field_simp
    ring

/-- A point of a tetrahedron that is glued to a point near an edge is near it, in a tetrahedron of
the walk around it. -/
theorem exists_flagPoint_eq {k : ℤ} {w : Piece} (hw : w.1 2 + w.1 3 ≤ 1 / 12)
    {q : Σ _ : Tet, Piece} (h : edgePoint hperm φ k w = toGluedSpace side perm q) :
    ∃ (l : ℤ) (v : Piece), flagPoint ((turn hperm ^ l) φ) v = q ∧ v.1 2 + v.1 3 ≤ 1 / 12 := by
  have he : ‖(position 1 k w).1‖ ≤ 1 / 12 := by
    change ‖planar _ _ _ _‖ ≤ 1 / 12
    rwa [norm_planar _ _ (add_nonneg' w)]
  obtain ⟨l, v, hv, hl⟩ := (iff_of_mk_eq hperm (fun p q => isAt_of_isAcross hperm φ 1 he) h).1
    ⟨k, w, rfl, rfl⟩
  refine ⟨l, v, hv, ?_⟩
  rw [← hl] at he
  change ‖planar _ _ _ _‖ ≤ 1 / 12 at he
  rwa [norm_planar _ _ (add_nonneg' v)] at he

variable [Finite Tet]

/-- The point in the coordinates of any sector that contains the place. -/
theorem tubePoint_eq (p : Tube (sectors hperm φ)) (j : ℤ) (h : j * p.1.2.1 ≤ p.1.2.2)
    (h' : p.1.2.2 ≤ (j + 1) * p.1.2.1) :
    tubePoint hperm φ p = edgePoint hperm φ j (sectorPoint p j h h') := by
  have hN0 := sectors_ne_zero hperm φ
  have hN : (turn hperm ^ sectors hperm φ) φ = φ := by
    rw [← zpow_natCast]
    exact (zpow_turn_eq_iff hperm φ _).2 dvd_rfl
  refine edgePoint_eq_of_position_eq hperm hN0 hN (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact planar_eq_of_place.trans planar_eq_of_place.symm
  · simp only [position, sectorPoint, tubeCoord, Matrix.cons_val]
    ring
  · simp only [position, sectorPoint, tubeCoord, Matrix.cons_val]
    ring

/-- The point depends continuously on ratio, distance and place. -/
theorem continuous_tubePoint : Continuous (tubePoint hperm φ) := by
  let S : Fin (sectors hperm φ) → Set (Tube (sectors hperm φ)) := fun j =>
    {p | ((j : ℕ) : ℤ) * p.1.2.1 ≤ p.1.2.2 ∧ p.1.2.2 ≤ (((j : ℕ) : ℤ) + 1) * p.1.2.1}
  have hu : (Set.univ : Set (Tube (sectors hperm φ))) = ⋃ j, S j := by
    refine (Set.eq_univ_of_forall fun p => Set.mem_iUnion.2 ?_).symm
    obtain ⟨j, hj, h, h'⟩ := exists_sector p
    have := Nat.pos_of_ne_zero (sectors_ne_zero hperm φ)
    exact ⟨⟨j, by omega⟩, h, h'⟩
  have hr : Continuous fun p : Tube (sectors hperm φ) => p.1.2.1 :=
    continuous_subtype_val.snd.fst
  have hβ : Continuous fun p : Tube (sectors hperm φ) => p.1.2.2 :=
    continuous_subtype_val.snd.snd
  have hz : Continuous fun p : Tube (sectors hperm φ) => p.1.1 := continuous_subtype_val.fst
  rw [← continuousOn_univ, hu]
  refine (locallyFinite_of_finite _).continuousOn_iUnion (fun j =>
    (isClosed_le (continuous_const.mul hr) hβ).inter (isClosed_le hβ (continuous_const.mul hr)))
    fun j => ?_
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.congr ?_ fun p => (tubePoint_eq hperm φ p.1 (j : ℕ) p.2.1 p.2.2).symm
  refine isQuotientMap_toGluedSpace.continuous.comp ((continuous_flagPoint _).comp
    (Continuous.subtype_mk (continuous_pi fun i => ?_) _))
  have hr' := hr.comp (continuous_subtype_val (p := (· ∈ S j)))
  have hβ' := hβ.comp (continuous_subtype_val (p := (· ∈ S j)))
  have hz' := hz.comp (continuous_subtype_val (p := (· ∈ S j)))
  simp only [Function.comp_def] at hr' hβ' hz'
  fin_cases i <;>
    simp only [tubeCoord, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> fun_prop

/-- Every point close to the edge has a ratio, a distance and a place. -/
theorem exists_tubePoint_eq (k : ℤ) (w : Piece) (hw : w.1 2 + w.1 3 ≤ 1 / 12) :
    ∃ p : Tube (sectors hperm φ), p.1.2.1 = w.1 2 + w.1 3 ∧
      tubePoint hperm φ p = edgePoint hperm φ k w := by
  have hN0 := sectors_ne_zero hperm φ
  have hN : (turn hperm ^ sectors hperm φ) φ = φ := by
    rw [← zpow_natCast]
    exact (zpow_turn_eq_iff hperm φ _).2 dvd_rfl
  obtain ⟨i, m, rfl⟩ := exists_fin hN0 k
  rw [edgePoint_add_mul hperm hN]
  have h2 := (mem_piece.1 w.2).1 2
  have h3 := (mem_piece.1 w.2).1 3
  have hs := add_eq_one w
  have l0 := (mem_piece.1 w.2).2.2 0
  have l1 := (mem_piece.1 w.2).2.2 1
  have hi : ((i : ℕ) : ℝ) + 1 ≤ sectors hperm φ := by exact_mod_cast i.2
  have hr : 0 < 1 / 3 + (w.1 2 + w.1 3) := by linarith
  have hmem : ((2 / 3 - w.1 0) / (1 / 3 + (w.1 2 + w.1 3)), w.1 2 + w.1 3,
      (i : ℕ) * (w.1 2 + w.1 3) + w.1 3) ∈ Tube (sectors hperm φ) := by
    refine ⟨⟨div_nonneg (by linarith) hr.le, (div_le_one hr).2 (by linarith)⟩,
      ⟨by linarith, hw⟩, by positivity, ?_⟩
    simp only
    nlinarith
  refine ⟨⟨_, hmem⟩, rfl, ?_⟩
  rw [tubePoint_eq hperm φ _ (i : ℕ) (by simpa using h3) (by push_cast; linarith)]
  have ha : (((i : ℕ) : ℤ) + 1) * (w.1 2 + w.1 3) - ((i : ℕ) * (w.1 2 + w.1 3) + w.1 3) =
      w.1 2 := by push_cast; ring
  have hd : (i : ℕ) * (w.1 2 + w.1 3) + w.1 3 - ((i : ℕ) : ℤ) * (w.1 2 + w.1 3) = w.1 3 := by
    push_cast; ring
  congr 1
  refine piece_eq_of_coord_eq ?_ ?_ ?_ ?_ <;>
    simp only [sectorPoint, tubeCoord, Matrix.cons_val, ha, hd]
  · rw [div_mul_cancel₀ _ hr.ne']
    ring
  · rw [one_sub_mul, div_mul_cancel₀ _ hr.ne']
    linarith

/-- If the edge is not glued to itself with its ends exchanged, only the places at the two ends of
the round agree. -/
theorem eq_or_of_tubePoint_eq
    (hrev : ∀ j : ℤ, (turn hperm ^ j) φ ≠ reorder Tet (swap 0 1) φ) {p q : Tube (sectors hperm φ)}
    (h : tubePoint hperm φ p = tubePoint hperm φ q) : p = q ∨ p.1.1 = q.1.1 ∧ p.1.2.1 = q.1.2.1 ∧
      (p.1.2.2 = 0 ∧ q.1.2.2 = sectors hperm φ * p.1.2.1 ∨
        q.1.2.2 = 0 ∧ p.1.2.2 = sectors hperm φ * p.1.2.1) := by
  have hN0 := sectors_ne_zero hperm φ
  obtain ⟨j, -, hj, hj'⟩ := exists_sector p
  obtain ⟨k, -, hk, hk'⟩ := exists_sector q
  rw [tubePoint_eq hperm φ p j hj hj', tubePoint_eq hperm φ q k hk hk'] at h
  have hp : ((j : ℤ) + 1) * p.1.2.1 - p.1.2.2 + (p.1.2.2 - (j : ℤ) * p.1.2.1) = p.1.2.1 := by ring
  have hq : ((k : ℤ) + 1) * q.1.2.1 - q.1.2.2 + (q.1.2.2 - (k : ℤ) * q.1.2.1) = q.1.2.1 := by ring
  obtain h | ⟨i, hi, -⟩ := position_eq_or hperm φ (hp.trans_le p.2.2.1.2) (hq.trans_le q.2.2.1.2) h
  swap
  · exact absurd hi (hrev i)
  have h1 := congrArg (fun e => e.1) h
  have h2 : 2 / 3 - p.1.1 * (1 / 3 + _) = 2 / 3 - q.1.1 * (1 / 3 + _) := congrArg (fun e => e.2.1) h
  rw [hp, hq] at h2
  change planar _ _ _ _ = planar _ _ _ _ at h1
  have hpq := add_eq_of_planar_eq (hp.trans_ge p.2.2.1.1) (hq.trans_ge q.2.2.1.1) h1
  rw [hp, hq] at hpq
  have hz : p.1.1 = q.1.1 := by
    rw [← hpq] at h2
    exact mul_right_cancel₀ (b := 1 / 3 + p.1.2.1) (by linarith [p.2.2.1.1]) (by linarith)
  rcases p.2.2.1.1.eq_or_lt with h0 | h0
  · have e1 := p.2.2.2
    have e2 := q.2.2.2
    rw [← hpq, ← h0, mul_zero, Set.Icc_self] at e2
    rw [← h0, mul_zero, Set.Icc_self] at e1
    exact Or.inl (Subtype.ext (Prod.ext hz (Prod.ext hpq (Eq.trans e1 e2.symm))))
  obtain ⟨m, hm⟩ := exists_eq_of_planar_eq hN0 (h0.trans_eq hp.symm) (hq.trans_ge q.2.2.1.1) h1
  rw [hp, ← hpq] at hm
  have hβ : p.1.2.2 = q.1.2.2 + m * (sectors hperm φ * p.1.2.1) := by
    field_simp at hm
    push_cast at hm
    linarith
  have hN : 0 < sectors hperm φ * p.1.2.1 := by positivity
  obtain ⟨e1, e2⟩ := p.2.2.2
  obtain ⟨e3, e4⟩ := q.2.2.2
  rw [← hpq] at e4
  have hm' : m = 0 ∨ m = 1 ∨ m = -1 := by
    have u1 : (m : ℝ) ≤ 1 := by
      by_contra! hlt
      nlinarith
    have u2 : -1 ≤ (m : ℝ) := by
      by_contra! hlt
      nlinarith
    have u1 : m ≤ 1 := by exact_mod_cast u1
    have u2 : -1 ≤ m := by exact_mod_cast u2
    omega
  rcases hm' with rfl | rfl | rfl
  · exact Or.inl (Subtype.ext (Prod.ext hz (Prod.ext hpq (by simpa using hβ))))
  · push_cast at hβ
    exact Or.inr ⟨hz, hpq, Or.inr ⟨by linarith, by linarith⟩⟩
  · push_cast at hβ
    exact Or.inr ⟨hz, hpq, Or.inl ⟨by linarith, by linarith⟩⟩

/-- The open tubes around an edge are open. -/
theorem isOpen_setOf_tubePoint {δ : ℝ} (hδ : δ ≤ 1 / 12) :
    IsOpen {x | ∃ p : Tube (sectors hperm φ), p.1.2.1 < δ ∧ tubePoint hperm φ p = x} := by
  have hA : IsOpen {e : ℂ × ℝ × ℝ | ‖e.1‖ < δ} := isOpen_lt continuous_fst.norm continuous_const
  convert isOpen_setOf_position hperm φ (sectors hperm φ) hA fun e he => he.le.trans hδ using 1
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨j, -, hj, hj'⟩ := exists_sector p
    refine ⟨j, _, ?_, (tubePoint_eq hperm φ p j hj hj').symm⟩
    have hr : ((j : ℤ) + 1) * p.1.2.1 - p.1.2.2 + (p.1.2.2 - (j : ℤ) * p.1.2.1) = p.1.2.1 := by ring
    change ‖planar _ _ _ _‖ < δ
    rw [norm_planar _ _ (add_nonneg' _)]
    exact hr.trans_lt hp
  · rintro ⟨k, w, hw, rfl⟩
    change ‖planar _ _ _ _‖ < δ at hw
    rw [norm_planar _ _ (add_nonneg' w)] at hw
    obtain ⟨p, hp, h⟩ := exists_tubePoint_eq hperm φ k w (hw.le.trans hδ)
    exact ⟨p, hp.trans_lt hw, h⟩

/-- The last place of a round is the first. -/
theorem tubePoint_last {p q : Tube (sectors hperm φ)} (h1 : p.1.1 = q.1.1) (h2 : p.1.2.1 = q.1.2.1)
    (h3 : p.1.2.2 = 0) (h4 : q.1.2.2 = sectors hperm φ * q.1.2.1) :
    tubePoint hperm φ p = tubePoint hperm φ q := by
  have hN0 := sectors_ne_zero hperm φ
  have hN : (turn hperm ^ sectors hperm φ) φ = φ := by
    rw [← zpow_natCast]
    exact (zpow_turn_eq_iff hperm φ _).2 dvd_rfl
  have hr := p.2.2.1.1
  have hr' := q.2.2.1.1
  rw [tubePoint_eq hperm φ p 0 (by simp [h3]) (by simpa [h3] using hr),
    tubePoint_eq hperm φ q (sectors hperm φ : ℤ) (by simp [h4]) (by rw [h4]; push_cast; linarith)]
  refine edgePoint_eq_of_position_eq hperm hN0 hN (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [position, sectorPoint, tubeCoord, Matrix.cons_val, h3, h4, h2]
    have := planar_add_mul hN0 0 1 q.1.2.1 0
    rw [zero_add, one_mul] at this
    push_cast
    convert this.symm using 2 <;> ring
  · simp only [position, sectorPoint, tubeCoord, Matrix.cons_val, h1, h2]
    ring
  · simp only [position, sectorPoint, tubeCoord, Matrix.cons_val, h1, h2]
    ring

/-- A set of places that is open in the tube, keeps off its boundary and contains the last place of
a round with the first gives an open set. -/
theorem isOpen_image_tubePoint
    (hrev : ∀ j : ℤ, (turn hperm ^ j) φ ≠ reorder Tet (swap 0 1) φ)
    {A : Set (Tube (sectors hperm φ))} (hA : IsOpen A) (hr : ∀ p ∈ A, p.1.2.1 < 1 / 12)
    (hlast : ∀ p q : Tube (sectors hperm φ), p.1.1 = q.1.1 → p.1.2.1 = q.1.2.1 → p.1.2.2 = 0 →
      q.1.2.2 = sectors hperm φ * q.1.2.1 → (p ∈ A ↔ q ∈ A)) :
    IsOpen (tubePoint hperm φ '' A) := by
  have := GluedSpace.t2Space_of_forall_ideal (side := side) (perm := perm)
    (ideal := fun _ _ => True) fun _ _ => trivial
  have hc : IsCompact (Tube (sectors hperm φ)) := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have h1 : Continuous fun p : ℝ × ℝ × ℝ => p.1 := continuous_fst
      have h2 : Continuous fun p : ℝ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
      have h3 : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := continuous_snd.comp continuous_snd
      exact (isClosed_Icc.preimage h1).inter ((isClosed_Icc.preimage h2).inter
        ((isClosed_le continuous_const h3).inter (isClosed_le h3 (continuous_const.mul h2))))
    · refine (Metric.isBounded_Icc ((0, 0, 0) : ℝ × ℝ × ℝ) (1, 1 / 12, sectors hperm φ)).subset ?_
      rintro ⟨z, r, β⟩ ⟨⟨hz, hz'⟩, ⟨hr, hr'⟩, hβ, hβ'⟩
      refine ⟨⟨hz, hr, hβ⟩, hz', hr', ?_⟩
      have : (0 : ℝ) ≤ sectors hperm φ := Nat.cast_nonneg _
      simp only at hβ' hr' ⊢
      nlinarith
  have : CompactSpace (Tube (sectors hperm φ)) := isCompact_iff_compactSpace.1 hc
  have h1 : tubePoint hperm φ '' A =
      {x | ∃ p : Tube (sectors hperm φ), p.1.2.1 < 1 / 12 ∧ tubePoint hperm φ p = x} \
        tubePoint hperm φ '' Aᶜ := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨p, hr p hp, rfl⟩, ?_⟩
      rintro ⟨q, hq, h⟩
      obtain rfl | ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := eq_or_of_tubePoint_eq hperm φ hrev h
      · exact hq hp
      · exact hq ((hlast q p h1 h2 h3 (h4.trans (by rw [h2]))).2 hp)
      · exact hq ((hlast p q h1.symm h2.symm h3 h4).1 hp)
    · rintro ⟨⟨p, -, rfl⟩, hp⟩
      exact ⟨p, by_contra fun h => hp ⟨p, h, rfl⟩, rfl⟩
  rw [h1]
  exact (isOpen_setOf_tubePoint hperm φ le_rfl).sdiff
    ((continuous_tubePoint hperm φ).isClosedMap _ hA.isClosed_compl)

end ComparisonTheorems.IdealTriangulation
