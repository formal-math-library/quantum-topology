/-
Coordinates of nearby pairs normalised to coordinates of the two-point space.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.PairBound
import Canon.Lemmas.FieldTheory.BVBFV.TwoPointSpace.Basic

/-!
# From coordinates of nearby pairs to pieces of the two-point space

The coordinates `(h, t, p, r, w)` of nearby pairs are redundant: the base point `h` may be moved
along the boundary and the scales `t` and `r` may be changed.  Normalising one of them gives the
coordinates of a piece of the two-point space.

## Main definitions

* `BVBFV.TwoPointPiece.ofNearby`: the normalised coordinates.
* `BVBFV.IsRescaled`: coordinates of nearby pairs that differ by these changes.

## Main results

* `BVBFV.TwoPointPiece.ofNearby_eq_of_isRescaled`: normalised coordinates do not see the changes.
* `BVBFV.TwoPointPiece.exists_mem_domain`: normalised coordinates lie in the piece, over the same
  pair of points.
* `BVBFV.TwoPointPiece.exists_mem_nearbySet`: every nearby pair can be normalised in some piece.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace BVBFV

universe u

variable {n : ℕ}

/-- The heights of both points and the horizontal part of their difference. -/
def relativePair (c : NearbyPair n) : Fin (n + 2) → ℝ :=
  Fin.cons (c.2.2.1 0) (Fin.cons ((c.2.2.1 + c.2.2.2.1 • c.2.2.2.2) 0)
    fun j => c.2.2.2.1 * c.2.2.2.2 j.succ)

/-- The foot of the first point on the boundary hyperplane. -/
def footPoint (c : NearbyPair n) : EuclideanSpace ℝ (Fin n) :=
  c.1 + c.2.1 • horizontalProj n c.2.2.1

/-- The coordinates in which the entry `k` of the relative position is `ε`. -/
def toBoundary (k : Fin (n + 2)) (ε : ℤˣ) (s : ℝ) (c : NearbyPair n) : PairCoordinates n :=
  (footPoint c, WithLp.toLp 2 fun j => if j = k then c.2.1 * ((ε : ℤ) * relativePair c k) else
    relativePair c j / ((ε : ℤ) * relativePair c k) + if 1 < j.1 then s else 0)

/-- The coordinates in which the entry `l` of the direction is `ε`. -/
def toDiagonal (l : Fin (n + 1)) (ε : ℤˣ) (s : ℝ) (c : NearbyPair n) : PairCoordinates n :=
  (footPoint c, WithLp.toLp 2 (Fin.cons (c.2.1 * c.2.2.1 0) fun j =>
    if j = l then c.2.2.2.1 * ((ε : ℤ) * c.2.2.2.2 l) / c.2.2.1 0 else
      c.2.2.2.2 j / ((ε : ℤ) * c.2.2.2.2 l) + s))

/-- A sign is its own inverse. -/
theorem sign_mul_self (ε : ℤˣ) : ((ε : ℤ) : ℝ) * (ε : ℤ) = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- In the coordinates of the first blow-up the relative position is normalised. -/
theorem relativePair_cornerPair (k : Fin (n + 2)) (ε : ℤˣ) (s : ℝ) (x : PairCoordinates n) :
    relativePair (cornerPair k ε s x) =
      Function.update (fun j => x.2 j - if 1 < j.1 then s else 0) k ((ε : ℤ) : ℝ) := by
  funext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
    simp [relativePair, cornerPair]

/-- Normalisation at the boundary undoes the coordinates of the first blow-up. -/
theorem toBoundary_cornerPair (k : Fin (n + 2)) (ε : ℤˣ) (s : ℝ) (x : PairCoordinates n) :
    toBoundary k ε s (cornerPair k ε s x) = x := by
  set z : Fin (n + 2) → ℝ :=
    Function.update (fun j => x.2 j - if 1 < j.1 then s else 0) k (ε : ℤ) with hz
  have hr : relativePair (cornerPair k ε s x) = z := relativePair_cornerPair k ε s x
  have hk : z k = (ε : ℤ) := by simp [hz]
  refine Prod.ext ?_ ?_
  · ext j
    simp [toBoundary, footPoint, cornerPair, horizontalProj_apply]
  · ext j
    simp only [toBoundary, hr, hk, sign_mul_self, div_one, mul_one]
    by_cases hj : j = k
    · subst hj
      simp [cornerPair]
    · rw [if_neg hj, hz, Function.update_of_ne hj]
      split_ifs <;> simp

/-- Normalisation at the diagonal undoes the coordinates of the second blow-up. -/
theorem toDiagonal_diagonalPair (l : Fin (n + 1)) (ε : ℤˣ) (s : ℝ) (x : PairCoordinates n) :
    toDiagonal l ε s (diagonalPair l ε s x) = x := by
  have hl : (diagonalPair l ε s x).2.2.2.2 l = (ε : ℤ) := by simp [diagonalPair]
  refine Prod.ext ?_ ?_
  · ext j
    simp [toDiagonal, footPoint, diagonalPair, horizontalProj_apply]
  · ext j
    simp only [toDiagonal, hl, sign_mul_self, div_one, mul_one]
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [diagonalPair]
    · by_cases hj : j = l
      · subst hj
        simp [diagonalPair]
      · simp [diagonalPair, hj]

/-- The coordinates of the piece belonging to normalised coordinates. -/
theorem cornerPair_toBoundary {k : Fin (n + 2)} {ε : ℤˣ} (s : ℝ) {c : NearbyPair n}
    (h : relativePair c k ≠ 0) : cornerPair k ε s (toBoundary k ε s c) =
      (footPoint c, c.2.1 * ((ε : ℤ) * relativePair c k),
        (c.2.2.1 0 / ((ε : ℤ) * relativePair c k)) • EuclideanSpace.single 0 1, 1,
        (c.2.2.2.1 / ((ε : ℤ) * relativePair c k)) • c.2.2.2.2) := by
  set a : ℝ := (ε : ℤ) * relativePair c k with ha
  have ha0 : a ≠ 0 := mul_ne_zero (by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp) h
  have hz : (Function.update (fun j => (toBoundary k ε s c).2 j - if 1 < j.1 then s else 0) k
      ((ε : ℤ) : ℝ)) = fun j => relativePair c j / a := by
    funext j
    by_cases hj : j = k
    · subst hj
      rw [Function.update_self, eq_div_iff ha0, ha, ← mul_assoc, sign_mul_self, one_mul]
    · rw [Function.update_of_ne hj]
      simp only [toBoundary, if_neg hj, ← ha]
      split_ifs <;> simp
  have e1 : relativePair c 1 = c.2.2.1 0 + c.2.2.2.1 * c.2.2.2.2 0 := rfl
  have e2 (j : Fin n) : relativePair c j.succ.succ = c.2.2.2.1 * c.2.2.2.2 j.succ := rfl
  have e0 : relativePair c 0 = c.2.2.1 0 := rfl
  simp only [cornerPair, hz]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_)))
  · simp [toBoundary, ha]
  · rw [e0]
  · ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [e0, e1]
      ring
    · simp [e2]
      ring

/-- The coordinates of the second blow-up belonging to normalised coordinates. -/
theorem diagonalPair_toDiagonal {l : Fin (n + 1)} {ε : ℤˣ} (s : ℝ) {c : NearbyPair n}
    (h : c.2.2.2.2 l ≠ 0) : diagonalPair l ε s (toDiagonal l ε s c) =
      (footPoint c, c.2.1 * c.2.2.1 0, EuclideanSpace.single 0 1,
        c.2.2.2.1 * ((ε : ℤ) * c.2.2.2.2 l) / c.2.2.1 0,
        ((ε : ℤ) * c.2.2.2.2 l)⁻¹ • c.2.2.2.2) := by
  have ha0 : ((ε : ℤ) : ℝ) * c.2.2.2.2 l ≠ 0 :=
    mul_ne_zero (by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp) h
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)))
  · simp [diagonalPair, toDiagonal]
  · ext j
    by_cases hj : j = l
    · subst hj
      simp only [diagonalPair, Function.update_self, PiLp.smul_apply, smul_eq_mul]
      rw [inv_mul_eq_div, eq_div_iff ha0, ← mul_assoc, sign_mul_self, one_mul]
    · simp [diagonalPair, toDiagonal, hj, div_eq_inv_mul]

/-- The foot of the first point, lifted, with its height is the first point. -/
theorem nearbyPairMap_fst_eq (c : NearbyPair n) : (nearbyPairMap c).1 =
    horizontalLift n (footPoint c) + (c.2.1 * c.2.2.1 0) • EuclideanSpace.single 0 1 := by
  rw [nearbyPairMap_eq, footPoint, map_add, map_smul, mul_smul, add_assoc, ← smul_add,
    horizontalLift_add_vertical]

/-- The points depend on the foot, the height and the separation alone. -/
theorem nearbyPairMap_eq_of_foot {c c' : NearbyPair n} (h1 : footPoint c' = footPoint c)
    (h2 : c'.2.1 * c'.2.2.1 0 = c.2.1 * c.2.2.1 0)
    (h3 : (c'.2.1 * c'.2.2.2.1) • c'.2.2.2.2 = (c.2.1 * c.2.2.2.1) • c.2.2.2.2) :
    nearbyPairMap c' = nearbyPairMap c := by
  have e : (nearbyPairMap c').1 = (nearbyPairMap c).1 := by
    rw [nearbyPairMap_fst_eq, nearbyPairMap_fst_eq, h1, h2]
  have e1 := nearbyPairMap_sub c
  have e2 := nearbyPairMap_sub c'
  rw [smul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq] at e1 e2
  exact Prod.ext e (by rw [← e1, ← e2, e, h3])

/-- A sign times a number that is not zero. -/
theorem sign_mul_ne_zero (ε : ℤˣ) {a : ℝ} (h : a ≠ 0) : ((ε : ℤ) : ℝ) * a ≠ 0 :=
  mul_ne_zero (by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp) h

/-- Coordinates normalised at the boundary have the same points. -/
theorem nearbyPairMap_toBoundary {k : Fin (n + 2)} {ε : ℤˣ} (s : ℝ) {c : NearbyPair n}
    (h : relativePair c k ≠ 0) :
    nearbyPairMap (cornerPair k ε s (toBoundary k ε s c)) = nearbyPairMap c := by
  have ha := sign_mul_ne_zero ε h
  rw [cornerPair_toBoundary s h]
  refine nearbyPairMap_eq_of_foot ?_ ?_ ?_
  · ext j
    simp [footPoint, horizontalProj_apply]
  · simp only [PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one]
    field_simp
  · simp only [smul_smul]
    congr 1
    field_simp

/-- Coordinates normalised at the diagonal have the same points. -/
theorem nearbyPairMap_toDiagonal {l : Fin (n + 1)} {ε : ℤˣ} (s : ℝ) {c : NearbyPair n}
    (h : c.2.2.2.2 l ≠ 0) (h0 : c.2.2.1 0 ≠ 0) :
    nearbyPairMap (diagonalPair l ε s (toDiagonal l ε s c)) = nearbyPairMap c := by
  have ha := sign_mul_ne_zero ε h
  rw [diagonalPair_toDiagonal s h]
  refine nearbyPairMap_eq_of_foot ?_ ?_ ?_
  · ext j
    simp [footPoint, horizontalProj_apply]
  · simp
  · simp only [smul_smul]
    congr 1
    field_simp

/-- The coordinates of two points as coordinates of nearby pairs, with scales `1`. -/
def pairLift (q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    NearbyPair n :=
  (horizontalProj n q.1, 1, q.1 0 • EuclideanSpace.single 0 1, 1, q.2 - q.1)

/-- The coordinates of two points apart. -/
def toApart (s : ℝ) (c : NearbyPair n) : PairCoordinates n :=
  (footPoint c, WithLp.toLp 2 (Fin.cons (c.2.1 * c.2.2.1 0)
    (Fin.cons (c.2.1 * c.2.2.1 0 + c.2.1 * c.2.2.2.1 * c.2.2.2.2 0)
      fun j => footPoint c j + c.2.1 * c.2.2.2.1 * c.2.2.2.2 j.succ + s)))

/-- These are coordinates of the two points. -/
theorem nearbyPairMap_pairLift
    (q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    nearbyPairMap (pairLift q) = q := by
  have e := horizontalLift_add_vertical q.1
  rw [nearbyPairMap_eq]
  simp only [pairLift, one_smul]
  rw [e, ← add_assoc, e, add_sub_cancel]

/-- Coordinates of nearby pairs that differ by a shift of the base point and by changes of the
scales. -/
def IsRescaled (c c' : NearbyPair n) : Prop :=
  footPoint c' = footPoint c ∧ ∃ κ μ : ℝ, 0 < κ ∧ 0 < μ ∧ c.2.1 = κ * c'.2.1 ∧
    c'.2.2.1 0 = κ * c.2.2.1 0 ∧ c'.2.2.2.2 = μ • c.2.2.2.2 ∧ c'.2.2.2.1 * μ = κ * c.2.2.2.1

/-- The horizontal part of the first point. -/
theorem horizontalProj_nearbyPairMap (c : NearbyPair n) :
    horizontalProj n (nearbyPairMap c).1 = footPoint c := by
  rw [nearbyPairMap_eq]
  ext j
  simp [footPoint, horizontalProj_apply, horizontalLift_apply_succ]

/-- The height of the first point. -/
theorem nearbyPairMap_fst_apply_zero (c : NearbyPair n) :
    (nearbyPairMap c).1 0 = c.2.1 * c.2.2.1 0 := by
  rw [nearbyPairMap_eq]
  simp [horizontalLift_apply_zero]

/-- The difference of the points. -/
theorem nearbyPairMap_snd_sub_fst (c : NearbyPair n) :
    (nearbyPairMap c).2 - (nearbyPairMap c).1 = (c.2.1 * c.2.2.2.1) • c.2.2.2.2 := by
  rw [nearbyPairMap_sub]
  module

/-- Positive scales with the same points differ by a rescaling. -/
theorem isRescaled_of_nearbyPairMap_eq {c c' : NearbyPair n} (ht : 0 < c.2.1) (hr : 0 < c.2.2.2.1)
    (ht' : 0 < c'.2.1) (hr' : 0 < c'.2.2.2.1) (h : nearbyPairMap c' = nearbyPairMap c) :
    IsRescaled c c' := by
  have h0 := nearbyPairMap_fst_apply_zero c'
  rw [h, nearbyPairMap_fst_apply_zero] at h0
  have h1 := nearbyPairMap_snd_sub_fst c'
  rw [h, nearbyPairMap_snd_sub_fst] at h1
  refine ⟨by rw [← horizontalProj_nearbyPairMap, h, horizontalProj_nearbyPairMap],
    c.2.1 / c'.2.1, c.2.1 * c.2.2.2.1 / (c'.2.1 * c'.2.2.2.1),
    by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
    linarith
  · rw [div_eq_inv_mul, mul_smul, h1, inv_smul_smul₀ (by positivity)]
  · field_simp

/-- The relative positions after a rescaling. -/
theorem IsRescaled.relativePair_eq {c c' : NearbyPair n} {κ μ : ℝ}
    (h0 : c'.2.2.1 0 = κ * c.2.2.1 0) (hw : c'.2.2.2.2 = μ • c.2.2.2.2)
    (hr : c'.2.2.2.1 * μ = κ * c.2.2.2.1) (j : Fin (n + 2)) :
    relativePair c' j = κ * relativePair c j := by
  have h (i : Fin (n + 1)) : c'.2.2.2.1 * c'.2.2.2.2 i = κ * (c.2.2.2.1 * c.2.2.2.2 i) := by
    rw [hw, PiLp.smul_apply, smul_eq_mul, ← mul_assoc, hr, mul_assoc]
  refine Fin.cases h0 (fun j => Fin.cases ?_ (fun j => h j.succ) j) j
  show c'.2.2.1 0 + c'.2.2.2.1 * c'.2.2.2.2 0 = κ * (c.2.2.1 0 + c.2.2.2.1 * c.2.2.2.2 0)
  rw [h0, h, mul_add]

namespace TwoPointPiece

variable {M : Type u}

/-- Coordinates of nearby pairs for the points of a piece. -/
def toNearby : TwoPointPiece M n → PairCoordinates n → NearbyPair n
  | apart x₀ y₀ s, x => pairLift ((apart x₀ y₀ s : TwoPointPiece M n).coords x)
  | boundary _ k ε s, x => cornerPair k ε s x
  | diagonal _ l ε s, x => diagonalPair l ε s x

/-- The coordinates in a piece of the points with given coordinates of nearby pairs. -/
def ofNearby : TwoPointPiece M n → NearbyPair n → PairCoordinates n
  | apart _ _ s => toApart s
  | boundary _ k ε s => toBoundary k ε s
  | diagonal _ l ε s => toDiagonal l ε s

/-- The coordinates of nearby pairs that can be normalised in a piece. -/
def normalSet : TwoPointPiece M n → Set (NearbyPair n)
  | apart _ _ _ => univ
  | boundary _ k ε _ => {c | 0 < (ε : ℤ) * relativePair c k ∧ 0 < c.2.2.2.1}
  | diagonal _ l ε _ => {c | 0 < (ε : ℤ) * c.2.2.2.2 l ∧ 0 < c.2.2.1 0 ∧
      0 < (c.2.2.1 + c.2.2.2.1 • c.2.2.2.2) 0}

/-- The coordinates of nearby pairs whose normalised coordinates lie in a piece. -/
def nearbySet (i : TwoPointPiece M n) : Set (NearbyPair n) :=
  {c ∈ i.normalSet | ∀ j ∉ i.active, 0 < (i.ofNearby c).2 j}

/-- They are coordinates of the same points. -/
theorem nearbyPairMap_toNearby (i : TwoPointPiece M n) (x : PairCoordinates n) :
    nearbyPairMap (i.toNearby x) = i.coords x := by
  cases i with
  | apart x₀ y₀ s => exact nearbyPairMap_pairLift _
  | boundary x₀ k ε s => rfl
  | diagonal x₀ l ε s => rfl

/-- Normalisation undoes the coordinates of a piece. -/
theorem ofNearby_toNearby (i : TwoPointPiece M n) (x : PairCoordinates n) :
    i.ofNearby (i.toNearby x) = x := by
  cases i with
  | apart x₀ y₀ s =>
    refine Prod.ext ?_ ?_
    · ext j
      simp [ofNearby, toNearby, toApart, pairLift, footPoint, coords, horizontalProj_apply]
    · ext j
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
      · simp [ofNearby, toNearby, toApart, pairLift, coords]
      · simp [ofNearby, toNearby, toApart, pairLift, coords]
      · simp [ofNearby, toNearby, toApart, pairLift, footPoint, coords, horizontalProj_apply]
  | boundary x₀ k ε s => exact toBoundary_cornerPair k ε s x
  | diagonal x₀ l ε s => exact toDiagonal_diagonalPair l ε s x

/-- Normalised coordinates have the same points. -/
theorem coords_ofNearby (i : TwoPointPiece M n) {c : NearbyPair n} (hc : c ∈ i.normalSet) :
    i.coords (i.ofNearby c) = nearbyPairMap c := by
  cases i with
  | apart x₀ y₀ s =>
    rw [nearbyPairMap_eq]
    refine Prod.ext ?_ ?_
    · ext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [ofNearby, toApart, coords, horizontalLift_apply_zero]
      · simp [ofNearby, toApart, coords, footPoint, horizontalLift_apply_succ, horizontalProj_apply]
    · ext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [ofNearby, toApart, coords, horizontalLift_apply_zero]
        ring
      · simp [ofNearby, toApart, coords, footPoint, horizontalLift_apply_succ, horizontalProj_apply]
        ring
  | boundary x₀ k ε s => exact nearbyPairMap_toBoundary s (right_ne_zero_of_mul hc.1.ne')
  | diagonal x₀ l ε s =>
    exact nearbyPairMap_toDiagonal s (right_ne_zero_of_mul hc.1.ne') hc.2.1.ne'

/-- Rescaled coordinates have the same normalised coordinates. -/
theorem ofNearby_eq_of_isRescaled (i : TwoPointPiece M n) {c c' : NearbyPair n}
    (h : IsRescaled c c') (hc : c ∈ i.nearbySet) :
    c' ∈ i.nearbySet ∧ i.ofNearby c' = i.ofNearby c := by
  obtain ⟨hf, κ, μ, hκ, hμ, ht, h0, hw, hr⟩ := h
  have hz := IsRescaled.relativePair_eq h0 hw hr
  have hr' : c'.2.2.2.1 = κ * c.2.2.2.1 / μ := by rw [← hr, mul_div_cancel_right₀ _ hμ.ne']
  have key : c' ∈ i.normalSet ∧ i.ofNearby c' = i.ofNearby c := by
    cases i with
    | apart x₀ y₀ s =>
      have hsep (j : Fin (n + 1)) : c'.2.1 * c'.2.2.2.1 * c'.2.2.2.2 j =
          c.2.1 * c.2.2.2.1 * c.2.2.2.2 j := by
        rw [hw, ht, hr', PiLp.smul_apply, smul_eq_mul]
        field_simp
      have hheight : c'.2.1 * c'.2.2.1 0 = c.2.1 * c.2.2.1 0 := by
        rw [h0, ht]
        ring
      refine ⟨mem_univ _, ?_⟩
      simp only [ofNearby, toApart, hf, hsep, hheight]
    | boundary x₀ k ε s =>
      obtain ⟨⟨hk, hr0⟩, -⟩ := hc
      refine ⟨⟨?_, ?_⟩, Prod.ext hf ?_⟩
      · rw [hz, mul_left_comm]
        positivity
      · rw [hr']
        positivity
      · ext j
        simp only [ofNearby, toBoundary, hz, ht]
        split_ifs
        · ring
        · rw [mul_left_comm, mul_div_mul_left _ _ hκ.ne']
        · rw [mul_left_comm, mul_div_mul_left _ _ hκ.ne']
    | diagonal x₀ l ε s =>
      obtain ⟨⟨hl, hp, hq⟩, -⟩ := hc
      refine ⟨⟨?_, ?_, ?_⟩, Prod.ext hf ?_⟩
      · rw [hw, PiLp.smul_apply, smul_eq_mul, mul_left_comm]
        positivity
      · rw [h0]
        positivity
      · exact (mul_pos hκ hq).trans_eq (hz 1).symm
      · ext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp only [ofNearby, toDiagonal, Fin.cons_zero, h0, ht]
          ring
        · simp only [ofNearby, toDiagonal, Fin.cons_succ, h0, hw, PiLp.smul_apply, smul_eq_mul]
          split_ifs
          · rw [hr']
            field_simp
          · rw [mul_left_comm, mul_div_mul_left _ _ hμ.ne']
  exact ⟨⟨key.1, fun j hj => by rw [key.2]; exact hc.2 j hj⟩, key.2⟩

/-- The relative position is smooth. -/
theorem contDiff_relativePair (j : Fin (n + 2)) :
    ContDiff ℝ ∞ fun c : NearbyPair n => relativePair c j := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  · show ContDiff ℝ ∞ fun c : NearbyPair n => c.2.2.1 0
    fun_prop
  · show ContDiff ℝ ∞ fun c : NearbyPair n => c.2.2.1 0 + c.2.2.2.1 * c.2.2.2.2 0
    fun_prop
  · show ContDiff ℝ ∞ fun c : NearbyPair n => c.2.2.2.1 * c.2.2.2.2 j.succ
    fun_prop

/-- The foot of the first point is smooth. -/
theorem contDiff_footPoint : ContDiff ℝ ∞ (footPoint (n := n)) :=
  contDiff_fst.add (contDiff_snd.fst.smul ((horizontalProj n).contDiff.comp contDiff_snd.snd.fst))

/-- Normalisation is smooth. -/
theorem contDiffOn_ofNearby (i : TwoPointPiece M n) : ContDiffOn ℝ ∞ i.ofNearby i.normalSet := by
  have hf := contDiff_footPoint (n := n)
  cases i with
  | apart x₀ y₀ s =>
    have hj (j : Fin n) : ContDiff ℝ ∞ fun c : NearbyPair n => footPoint c j :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hf
    refine (hf.prodMk (contDiff_euclidean.2 fun j => ?_)).contDiffOn
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
    · simp only [Fin.cons_zero]
      fun_prop
    · simp only [Fin.cons_succ, Fin.cons_zero]
      fun_prop
    · simp only [Fin.cons_succ]
      exact ((hj j).add (by fun_prop)).add contDiff_const
  | boundary x₀ k ε s =>
    refine hf.contDiffOn.prodMk (contDiffOn_euclidean.2 fun j => ?_)
    have hk : ContDiff ℝ ∞ fun c : NearbyPair n => ((ε : ℤ) : ℝ) * relativePair c k :=
      contDiff_const.mul (contDiff_relativePair k)
    by_cases hj : j = k
    · simp only [hj, if_true]
      exact (contDiff_snd.fst.mul hk).contDiffOn
    · simp only [hj, if_false]
      exact ((contDiff_relativePair j).contDiffOn.div hk.contDiffOn fun c hc => hc.1.ne').add
        contDiffOn_const
  | diagonal x₀ l ε s =>
    refine hf.contDiffOn.prodMk (contDiffOn_euclidean.2 fun j => ?_)
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.cons_zero]
      exact ContDiff.contDiffOn (by fun_prop)
    · simp only [Fin.cons_succ]
      by_cases hj : j = l
      · simp only [hj, if_true]
        exact ContDiffOn.div (ContDiff.contDiffOn (by fun_prop)) (ContDiff.contDiffOn (by fun_prop))
          fun c hc => hc.2.1.ne'
      · simp only [hj, if_false]
        exact (ContDiffOn.div (ContDiff.contDiffOn (by fun_prop))
          (ContDiff.contDiffOn (by fun_prop)) fun c hc => hc.1.ne').add contDiffOn_const

/-- Normalisation is defined on an open set. -/
theorem isOpen_normalSet (i : TwoPointPiece M n) : IsOpen i.normalSet := by
  cases i with
  | apart x₀ y₀ s => exact isOpen_univ
  | boundary x₀ k ε s =>
    exact (isOpen_lt continuous_const
      (continuous_const.mul (contDiff_relativePair k).continuous)).inter
        (isOpen_lt continuous_const continuous_snd.snd.snd.fst)
  | diagonal x₀ l ε s =>
    have h1 : Continuous fun c : NearbyPair n => ((ε : ℤ) : ℝ) * c.2.2.2.2 l := by fun_prop
    exact (isOpen_lt continuous_const h1).inter
      ((isOpen_lt continuous_const (contDiff_relativePair 0).continuous).inter
        (isOpen_lt continuous_const (contDiff_relativePair 1).continuous))

/-- The coordinates that can be normalised in a piece form an open set. -/
theorem isOpen_nearbySet (i : TwoPointPiece M n) : IsOpen i.nearbySet := by
  have h : IsOpen {x : PairCoordinates n | ∀ j ∉ i.active, 0 < x.2 j} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (by fun_prop)
  exact i.contDiffOn_ofNearby.continuousOn.isOpen_inter_preimage i.isOpen_normalSet h

/-- The pieces of the two blow-ups. -/
def IsBlowUp : TwoPointPiece M n → Prop
  | apart _ _ _ => False
  | _ => True

/-- Coordinates of nearby pairs can be normalised in a piece. -/
theorem exists_mem_nearbySet (x₀ : M) {c : NearbyPair n} (hc : c ∈ nearbyScales n) :
    ∃ i : TwoPointPiece M n, i.IsBlowUp ∧ i.center = (x₀, x₀) ∧ c ∈ i.nearbySet := by
  obtain ⟨-, hr0, hw, -, -, hor⟩ := hc
  -- a shift that makes the free coordinates positive
  have hshift : ∀ {m : ℕ} (a : Fin m → ℝ), ∃ s : ℝ, ∀ j, 0 < a j + s := fun {m} a => by
    obtain ⟨s, hs⟩ := (finite_range fun j => -a j).bddAbove
    exact ⟨s + 1, fun j => by linarith [hs (mem_range_self j)]⟩
  have hsign : ∀ {a : ℝ}, a ≠ 0 → ∃ ε : ℤˣ, 0 < ((ε : ℤ) : ℝ) * a := fun {a} ha => by
    rcases ha.lt_or_gt with h | h
    · exact ⟨-1, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  by_cases hr : 0 < c.2.2.2.1
  · -- the points are not yet equal
    obtain ⟨k, hk⟩ : ∃ k, relativePair c k ≠ 0 := by
      by_contra! h
      refine hw (PiLp.ext fun j => ?_)
      refine Fin.cases ?_ (fun j => ?_) j
      · have h0 : c.2.2.1 0 = 0 := h 0
        have h1 : c.2.2.1 0 + c.2.2.2.1 * c.2.2.2.2 0 = 0 := h 1
        rw [h0, zero_add] at h1
        exact (mul_eq_zero.1 h1).resolve_left hr.ne'
      · exact (mul_eq_zero.1 (h j.succ.succ)).resolve_left hr.ne'
    obtain ⟨ε, hε⟩ := hsign hk
    obtain ⟨s, hs⟩ := hshift fun j => relativePair c j / (((ε : ℤ) : ℝ) * relativePair c k)
    refine ⟨boundary x₀ k ε s, trivial, rfl, ⟨hε, hr⟩, fun j hj => ?_⟩
    have hj' : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ k := by simpa [active] using hj
    have hj1 : 1 < j.1 := by
      obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
      · exact absurd rfl hj'.1
      obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
      · exact absurd rfl hj'.2.1
      simp
    simpa [ofNearby, toBoundary, hj'.2.2, hj1] using hs j
  · obtain ⟨l, hl⟩ : ∃ l, c.2.2.2.2 l ≠ 0 := by
      by_contra! h
      exact hw (PiLp.ext h)
    obtain ⟨ε, hε⟩ := hsign hl
    obtain ⟨s, hs⟩ := hshift fun j => c.2.2.2.2 j / (((ε : ℤ) : ℝ) * c.2.2.2.2 l)
    refine ⟨diagonal x₀ l ε s, trivial, rfl, ⟨hε, hor.resolve_right hr, ?_⟩, fun j hj => ?_⟩
    · have hr' : c.2.2.2.1 = 0 := le_antisymm (not_lt.1 hr) hr0
      simpa [hr'] using hor.resolve_right hr
    · obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
      · exact absurd (Or.inl rfl) hj
      · have hj' : j ≠ l := fun h => hj (Or.inr (congrArg Fin.succ h))
        simpa [ofNearby, toDiagonal, hj'] using hs j

variable [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- Normalised coordinates lie in the piece. -/
theorem exists_mem_domain (i : TwoPointPiece M n) {c : NearbyPair n} (hc : c ∈ i.nearbySet)
    (hs : c ∈ nearbyScales n) (ht : nearbyPairMap c ∈
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) i.center).target)
    (hne : i.IsBlowUp ∨
      ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) i.center).symm (nearbyPairMap c)).1 ≠
        ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) i.center).symm (nearbyPairMap c)).2) :
    ∃ x ∈ i.domain, twoPointModel n x = i.ofNearby c ∧ i.pair x =
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) i.center).symm (nearbyPairMap c) := by
  obtain ⟨ht0, hr0, hw, hp, hq, hor⟩ := hs
  have hpos : ∀ j ∈ i.active, 0 ≤ (i.ofNearby c).2 j := by
    intro j hj
    cases i with
    | apart x₀ y₀ s =>
      rcases hj with rfl | rfl
      · exact mul_nonneg ht0 hp
      · exact (mul_nonneg ht0 hq).trans_eq
          ((mul_add _ _ _).trans (congrArg (_ + ·) (mul_assoc _ _ _).symm))
    | boundary x₀ k ε s =>
      have hk := hc.1.1
      by_cases hjk : j = k
      · simp only [ofNearby, toBoundary, hjk, if_true]
        exact mul_nonneg ht0 hk.le
      · simp only [ofNearby, toBoundary, hjk, if_false]
        rcases hj with rfl | rfl | rfl
        · exact (div_nonneg (show 0 ≤ relativePair c 0 from hp) hk.le).trans_eq (by simp)
        · exact (div_nonneg (show 0 ≤ relativePair c 1 from hq) hk.le).trans_eq (by simp)
        · exact absurd rfl hjk
    | diagonal x₀ l ε s =>
      rcases hj with rfl | rfl
      · exact mul_nonneg ht0 hp
      · simp only [ofNearby, toDiagonal, Fin.cons_succ, if_true]
        exact div_nonneg (mul_nonneg hr0 hc.1.1.le) hp
  have hnn : ∀ j, 0 ≤ (i.ofNearby c).2 j := fun j => by
    by_cases hj : j ∈ i.active
    · exact hpos j hj
    · exact (hc.2 j hj).le
  set x : TwoPointModel n := ((i.ofNearby c).1, ⟨(i.ofNearby c).2, hnn⟩) with hx
  have hxe : twoPointModel n x = i.ofNearby c := rfl
  have hpair : i.pair x =
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) i.center).symm (nearbyPairMap c) := by
    rw [← i.coords_ofNearby hc.1, ← hxe]
    rfl
  refine ⟨x, ⟨hc.2, ?_, ?_⟩, hxe, hpair⟩
  · rw [extChartAt_target] at ht
    have := ht.1
    rw [← i.coords_ofNearby hc.1, ← hxe] at this
    exact this
  · cases i with
    | apart x₀ y₀ s =>
      show ((apart x₀ y₀ s).pair x).1 ≠ ((apart x₀ y₀ s).pair x).2
      rw [hpair]
      exact hne.resolve_left id
    | boundary x₀ k ε s =>
      obtain ⟨hk, hr⟩ := hc.1
      refine ⟨or_iff_not_imp_left.2 fun hk1 => ?_, ?_⟩
      · have hz : 0 ≤ relativePair c k := by
          obtain ⟨k, hk2⟩ := k
          obtain rfl | rfl : k = 0 ∨ k = 1 := by
            simp only [not_lt] at hk1
            omega
          · exact hp
          · exact hq
        rcases Int.units_eq_one_or ε with h | h
        · exact h
        · rw [h] at hk
          simp at hk
          exact absurd hz hk.not_ge
      · rw [hxe]
        show (cornerPair k ε s (toBoundary k ε s c)).2.2.2.2 ≠ 0
        rw [cornerPair_toBoundary s (right_ne_zero_of_mul hk.ne')]
        exact smul_ne_zero (div_pos hr hk).ne' hw
    | diagonal x₀ l ε s =>
      obtain ⟨hl, hp', hq'⟩ := hc.1
      show 0 < ((diagonalPair l ε s (toDiagonal l ε s c)).2.2.1 +
        (diagonalPair l ε s (toDiagonal l ε s c)).2.2.2.1 •
          (diagonalPair l ε s (toDiagonal l ε s c)).2.2.2.2) 0
      rw [diagonalPair_toDiagonal s (right_ne_zero_of_mul hl.ne')]
      refine (div_pos hq' hp').trans_eq ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul]
      have hl' := right_ne_zero_of_mul hl.ne'
      field_simp

/-- The points of the pieces of the blow-ups have coordinates of nearby pairs. -/
theorem toNearby_mem {i : TwoPointPiece M n} (hi : i.IsBlowUp) {x : TwoPointModel n}
    (hx : x ∈ i.domain) : i.toNearby (twoPointModel n x) ∈ nearbyScales n ∩ i.nearbySet := by
  cases i with
  | apart x₀ y₀ s => exact hi.elim
  | boundary x₀ k ε s =>
    refine ⟨cornerPair_mem_nearbyScales hx, ⟨?_, one_pos⟩, ?_⟩
    · show 0 < ((ε : ℤ) : ℝ) * relativePair (cornerPair k ε s (twoPointModel n x)) k
      rw [relativePair_cornerPair, Function.update_self, sign_mul_self]
      exact one_pos
    · rw [ofNearby_toNearby]
      exact hx.1
  | diagonal x₀ l ε s =>
    refine ⟨diagonalPair_mem_nearbyScales hx, ⟨?_, ?_, hx.2.2⟩, ?_⟩
    · simp [toNearby, diagonalPair, sign_mul_self]
    · simp [toNearby, diagonalPair]
    · rw [ofNearby_toNearby]
      exact hx.1

end TwoPointPiece

end BVBFV
