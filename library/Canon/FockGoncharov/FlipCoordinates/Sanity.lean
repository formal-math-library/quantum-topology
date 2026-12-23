import Canon.FockGoncharov.FlipCoordinates
import Canon.FockGoncharov.Atlas.Sanity
import Mathlib

/-!
# Tests for the transition map of a flip on the graph coordinates

* The function `φ(z) = log (e ^ z + 1)`: `φ(0) = log 2`, `e ^ φ(z) = e ^ z + 1`,
  `φ(z) - φ(-z) = z`, and `φ(z)` is greater than `0` and than `z`.
* The rule of the transition map: the flipped edge receives `-z`; when the five edges are
  different the edges `a`, `c` receive `a + φ(z)`, `c + φ(z)` and the edges `b`, `d` receive
  `b - φ(-z)`, `d - φ(-z)`; an edge away from the flipped edge keeps its number; at a loop
  nothing changes.
* The link with the coordinates of Fock and Goncharov: in the coordinates `X_e = e ^ x_e` the
  transition map is the change `xFlip` of the coordinates of the `X`-space under the flip.
* The shear coordinates: for a framed local system with positive cross-ratios, as on a hyperbolic
  surface, the transition map is the change of the logarithms of the cross-ratios of the flags
  around the edges.
* The Fuchsian group of the source: the products of the matrices along the paths on the graph do
  not change when the graph is flipped and the numbers are changed by the transition map.
* With the two pairs of ends exchanged the rule is the change of the opposite numbers.
* The transition map of the flip back is the inverse map. The length of every hole, the sum of
  the numbers of the edges around it, is the same for the numbers relative to the graph and to
  the flipped graph; so is the sum of the numbers of all the edges, half the total length of the
  holes.
* Examples: the theta graph on the torus with one hole, where `a` and `c` are ends of one edge
  and `b` and `d` of another; the tetrahedron graph, where the five edges are different; the
  dumbbell graph, with its loops and its bridge.
-/

namespace FockGoncharov

namespace FlipCoordinatesSanity

open TrivalentRibbonGraph RibbonGraphSanity FlipSanity AtlasSanity

section Shift

/-- `φ(0) = log 2`. -/
theorem flipShift_zero : flipShift 0 = Real.log 2 := by
  rw [flipShift, Real.exp_zero]
  norm_num

/-- `e ^ φ(z) = e ^ z + 1`. -/
theorem exp_flipShift (z : ℝ) : Real.exp (flipShift z) = Real.exp z + 1 :=
  Real.exp_log (by positivity)

/-- `φ` is positive. -/
theorem flipShift_pos (z : ℝ) : 0 < flipShift z :=
  Real.log_pos (by linarith [Real.exp_pos z])

/-- `φ(z)` is greater than `z`. -/
theorem lt_flipShift (z : ℝ) : z < flipShift z := by
  rw [flipShift, Real.lt_log_iff_exp_lt (by positivity)]
  linarith

/-- `φ(z) - φ(-z) = z`. -/
theorem flipShift_sub_neg (z : ℝ) : flipShift z - flipShift (-z) = z := by
  have h : Real.exp z + 1 = Real.exp z * (Real.exp (-z) + 1) := by
    rw [mul_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, add_comm]
  rw [flipShift, flipShift, h, Real.log_mul (Real.exp_pos z).ne' (by positivity), Real.log_exp,
    add_sub_cancel_right]

/-- `φ` is strictly increasing. -/
theorem flipShift_strictMono : StrictMono flipShift := fun a b hab =>
  Real.log_lt_log (by positivity) (by linarith [Real.exp_lt_exp.2 hab])

end Shift

section General

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)

/-- At a loop the numbers do not change. -/
theorem flipCoordinates_of_isLoop (h : Γ.IsLoop k) (x : E → ℝ) : Γ.flipCoordinates k x = x :=
  if_pos h

/-- The flipped edge receives the opposite number. -/
theorem flipCoordinates_self (h : ¬ Γ.IsLoop k) (x : E → ℝ) :
    Γ.flipCoordinates k x k = -x k := by
  simp [flipCoordinates, h]

/-- An edge without an end at the two vertices of the flipped edge keeps its number. -/
theorem flipCoordinates_of_ne (x : E → ℝ) (e : E) (he : e ≠ k) (hp : (Γ.rot (k, false)).1 ≠ e)
    (hq : (Γ.rot (Γ.rot (k, false))).1 ≠ e) (hr : (Γ.rot (k, true)).1 ≠ e)
    (hs : (Γ.rot (Γ.rot (k, true))).1 ≠ e) : Γ.flipCoordinates k x e = x e := by
  by_cases h : Γ.IsLoop k
  · rw [flipCoordinates_of_isLoop Γ k h]
  · simp [flipCoordinates, h, he, hp, hq, hr, hs]

/-- When the four edges around the flipped edge `k` are different, the two whose ends follow
the ends of `k` in the cyclic order (the edges `a`, `c`) receive `φ(z)` more, and the two whose
ends precede the ends of `k` (the edges `b`, `d`) receive `φ(-z)` less. Here the ends at the two
vertices of `k` are `(k, false), a, b` and `(k, true), c, d` in the cyclic order. -/
theorem flipCoordinates_generic (h : ¬ Γ.IsLoop k) (x : E → ℝ) {a b c d : E × Bool}
    (ha : Γ.rot (k, false) = a) (hb : Γ.rot a = b) (hc : Γ.rot (k, true) = c) (hd : Γ.rot c = d)
    (hne : [a.1, b.1, c.1, d.1].Nodup) :
    Γ.flipCoordinates k x a.1 = x a.1 + flipShift (x k) ∧
      Γ.flipCoordinates k x c.1 = x c.1 + flipShift (x k) ∧
      Γ.flipCoordinates k x b.1 = x b.1 - flipShift (-x k) ∧
      Γ.flipCoordinates k x d.1 = x d.1 - flipShift (-x k) := by
  obtain ⟨h1, h2, h3, h4⟩ := fst_ne_of_not_isLoop Γ k h
  subst ha hb hc hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hne
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hne
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [flipCoordinates, h, h1, Ne.symm hab, Ne.symm hac, Ne.symm had]
  · simp [flipCoordinates, h, h3, hac, hbc, Ne.symm hcd]
  · simp [flipCoordinates, h, h2, hab, Ne.symm hbc, Ne.symm hbd]
  · simp [flipCoordinates, h, h4, had, hbd, hcd]

/-- In the coordinates `X_e = e ^ x_e` the transition map is the change of the coordinates of the
`X`-space of Fock and Goncharov under the flip. -/
theorem exp_flipCoordinates (x : E → ℝ) (e : E) :
    Real.exp (Γ.flipCoordinates k x e) = xFlip Γ k (fun e => Real.exp (x e)) e := by
  by_cases h : Γ.IsLoop k
  · rw [flipCoordinates_of_isLoop Γ k h, xFlip_of_isLoop Γ k h]
  by_cases he : e = k
  · subst he
    rw [flipCoordinates_self Γ e h, xFlip_self Γ e h, Real.exp_neg]
  have hA : Real.exp (flipShift (x k)) = 1 + Real.exp (x k) := by
    rw [exp_flipShift, add_comm]
  have hB : Real.exp (-flipShift (-x k)) = (1 + (Real.exp (x k))⁻¹)⁻¹ := by
    rw [Real.exp_neg, exp_flipShift, Real.exp_neg, add_comm]
  have e1 : Γ.flipCoordinates k x e = x e +
      ((if (Γ.rot (k, false)).1 = e then flipShift (x k) else 0) +
        (if (Γ.rot (k, true)).1 = e then flipShift (x k) else 0)) -
      ((if (Γ.rot (Γ.rot (k, false))).1 = e then flipShift (-x k) else 0) +
        (if (Γ.rot (Γ.rot (k, true))).1 = e then flipShift (-x k) else 0)) := by
    rw [flipCoordinates, if_neg h]
    simp only [if_neg he]
  have e2 : xFlip Γ k (fun e => Real.exp (x e)) e = Real.exp (x e) *
      ((if (Γ.rot (k, false)).1 = e then 1 + Real.exp (x k) else 1) *
        (if (Γ.rot (k, true)).1 = e then 1 + Real.exp (x k) else 1)) *
      ((if (Γ.rot (Γ.rot (k, false))).1 = e then (1 + (Real.exp (x k))⁻¹)⁻¹ else 1) *
        (if (Γ.rot (Γ.rot (k, true))).1 = e then (1 + (Real.exp (x k))⁻¹)⁻¹ else 1)) := by
    rw [xFlip, if_neg h]
    simp only [if_neg he]
  rw [e1, e2, ← hA, ← hB]
  split_ifs <;> simp only [← Real.exp_add, mul_one, one_mul, Real.exp_eq_exp] <;> ring_nf

/-- **The transition map is the change of the shear coordinates.** The coordinate of an edge is
the cross-ratio of the flags at the four holes around it. When all these cross-ratios are
positive, as for a hyperbolic surface, their logarithms, the shear coordinates, change under the
flip by the transition map. -/
theorem flipCoordinates_log_coordinate (L : FramedSystem Γ ℝ) (hL : ∀ e, 0 < L.coordinate e) :
    Γ.flipCoordinates k (fun e => Real.log (L.coordinate e)) =
      fun e => Real.log (FramedSystem.coordinate (L.flip k) e) := by
  funext e
  have h := exp_flipCoordinates Γ k (fun e => Real.log (L.coordinate e)) e
  simp only [Real.exp_log (hL _)] at h
  rw [L.coordinate_flip (fun e => (hL e).ne') k]
  exact (Real.log_exp _).symm.trans (congrArg Real.log h)

/-- With the two pairs of ends exchanged, `φ(z)` for each end that precedes an end of `k` and
`-φ(-z)` for each end that follows one, the rule is the change of the opposite numbers. -/
theorem neg_flipCoordinates_neg (h : ¬ Γ.IsLoop k) (x : E → ℝ) {e : E} (he : e ≠ k) :
    -Γ.flipCoordinates k (fun e => -x e) e = x e +
        ((if (Γ.rot (Γ.rot (k, false))).1 = e then flipShift (x k) else 0) +
          (if (Γ.rot (Γ.rot (k, true))).1 = e then flipShift (x k) else 0)) -
        ((if (Γ.rot (k, false)).1 = e then flipShift (-x k) else 0) +
          (if (Γ.rot (k, true)).1 = e then flipShift (-x k) else 0)) := by
  rw [flipCoordinates, if_neg h]
  simp only [if_neg he, neg_neg]
  ring

/-- The transition map of the flip back is the inverse map: a second flip at the same edge gives
the first numbers back. -/
theorem flipCoordinates_flipCoordinates (x : E → ℝ) :
    (Γ.flip k).flipCoordinates k (Γ.flipCoordinates k x) = x := by
  funext e
  have h1 := exp_flipCoordinates (Γ.flip k) k (Γ.flipCoordinates k x) e
  have h2 : (fun e => Real.exp (Γ.flipCoordinates k x e)) = xFlip Γ k fun e => Real.exp (x e) :=
    funext fun e => exp_flipCoordinates Γ k x e
  rw [h2, xFlip_xFlip Γ k _ (by positivity), Real.exp_eq_exp] at h1
  exact h1

/-- The sum of the numbers of all the edges does not change under a flip. Every edge has two
sides, each on a hole, so this sum is half the total length of the holes. -/
theorem sum_flipCoordinates [Fintype E] (x : E → ℝ) :
    ∑ e, Γ.flipCoordinates k x e = ∑ e, x e := by
  have h := prod_xFlip Γ k (fun e => Real.exp (x e)) (Real.exp_pos _).ne' (by positivity)
  simpa only [← exp_flipCoordinates, ← Real.exp_sum, Real.exp_eq_exp] using h

/-- An edge other than `k` with one end just after an end of `k` and the other end just before
the same end of `k` (a loop at a vertex of `k`) receives `z` more. -/
theorem flipCoordinates_eye (h : ¬ Γ.IsLoop k) (x : E → ℝ) (e : E)
    (ha : (Γ.rot (k, false)).1 = e) (hb : (Γ.rot (Γ.rot (k, false))).1 = e)
    (hc : (Γ.rot (k, true)).1 ≠ e) (hd : (Γ.rot (Γ.rot (k, true))).1 ≠ e) :
    Γ.flipCoordinates k x e = x e + x k := by
  have he : e ≠ k := ha ▸ (fst_ne_of_not_isLoop Γ k h).1
  have h1 := flipShift_sub_neg (x k)
  simp only [flipCoordinates, h, he, ha, hb, hc, hd, if_false, if_true, add_zero]
  linarith

end General

section HoleLength

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)

/-- The length of the hole `p` for the numbers `x`: the sum of the numbers of the edges along
the face path of `p`, an edge with the hole on both sides being counted twice. -/
def holeLength (x : E → ℝ) (p : Γ.Hole) : ℝ :=
  ∑ d : E × Bool, if Γ.hole d = p then x d.1 else 0

/-- In the coordinates `X_e = e ^ x_e` the length of a hole is the logarithm of the product of the
coordinates around the hole. -/
theorem exp_holeLength (x : E → ℝ) (p : Γ.Hole) :
    Real.exp (holeLength Γ x p) = holeProduct Γ (fun e => Real.exp (x e)) p := by
  rw [holeLength, holeProduct, Real.exp_sum]
  refine Finset.prod_congr rfl fun d _ => ?_
  split_ifs
  · rfl
  · exact Real.exp_zero

/-- **A flip keeps the lengths of the holes.** The length of a hole for the numbers relative to
the flipped graph, given by the transition map, is its length for the numbers relative to the
graph. -/
theorem holeLength_flipCoordinates (x : E → ℝ) (p : Γ.Hole) :
    holeLength (Γ.flip k) (Γ.flipCoordinates k x) (flipHole Γ k p) = holeLength Γ x p := by
  have h1 := exp_holeLength (Γ.flip k) (Γ.flipCoordinates k x) (flipHole Γ k p)
  have h2 : (fun e => Real.exp (Γ.flipCoordinates k x e)) = xFlip Γ k fun e => Real.exp (x e) :=
    funext fun e => exp_flipCoordinates Γ k x e
  rw [h2, holeProduct_xFlip Γ k _ (Real.exp_pos _).ne' (by positivity) p,
    ← exp_holeLength, Real.exp_eq_exp] at h1
  exact h1

/-- The sum of the lengths of all the holes is twice the sum of the numbers of the edges. -/
theorem sum_holeLength (x : E → ℝ) : ∑ p, holeLength Γ x p = 2 * ∑ e, x e := by
  simp only [holeLength]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib]
  ring

end HoleLength

section FuchsianGroup

/-- The matrix `X(z)` of the source, for a path that runs along an edge with the number `z`. -/
noncomputable def edgeMatrix (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, Real.exp (z / 2); -Real.exp (-(z / 2)), 0]

/-- The inverse of the matrix `L` of the source.  The source gives `L` to a path that passes
clockwise from one edge end at a vertex to the next, so `L⁻¹` belongs to the passage from an end
`d` to `Γ.rot d`. -/
noncomputable def turnMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  (!![1, 1; -1, 0])⁻¹

theorem turnMatrix_eq : turnMatrix = !![0, -1; 1, 1] := by
  rw [turnMatrix]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The matrices behind a flip: a path that turns right once at the flipped edge turns right twice
after the flip, and the other way round. -/
theorem edgeMatrix_flip (z a b : ℝ) :
    edgeMatrix b * turnMatrix * edgeMatrix a =
        edgeMatrix (b - flipShift (-z)) * turnMatrix *
          (edgeMatrix (-z) * turnMatrix * edgeMatrix (a + flipShift z)) ∧
      edgeMatrix a * turnMatrix * (edgeMatrix z * turnMatrix * edgeMatrix b) =
        edgeMatrix (a + flipShift z) * turnMatrix * edgeMatrix (b - flipShift (-z)) := by
  obtain ⟨p, hp⟩ : ∃ p, p = Real.exp (z / 2) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Real.exp (flipShift z / 2) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = Real.exp (a / 2) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = Real.exp (b / 2) := ⟨_, rfl⟩
  have hp0 : p ≠ 0 := hp ▸ (Real.exp_pos _).ne'
  have hr0 : r ≠ 0 := hr ▸ (Real.exp_pos _).ne'
  have hu0 : u ≠ 0 := hu ▸ (Real.exp_pos _).ne'
  have hv0 : v ≠ 0 := hv ▸ (Real.exp_pos _).ne'
  have hrp : r ^ 2 = p ^ 2 + 1 := by
    rw [hr, hp, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ two_ne_zero, exp_flipShift]
  have e1 : Real.exp ((a + flipShift z) / 2) = u * r := by
    rw [hu, hr, ← Real.exp_add, add_div]
  have e2 : Real.exp ((b - flipShift (-z)) / 2) = v * p / r := by
    rw [hv, hp, hr, ← Real.exp_add, ← Real.exp_sub]
    congr 1
    linarith [flipShift_sub_neg z]
  have e3 : Real.exp (-z / 2) = p⁻¹ := by rw [hp, ← Real.exp_neg, neg_div]
  simp only [edgeMatrix, turnMatrix_eq, Real.exp_neg, e1, e2, e3, ← hp, ← hu, ← hv]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp
    linear_combination -hrp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp
    linear_combination hrp

variable {E : Type*} (Γ : TrivalentRibbonGraph E)

/-- The matrix that the source gives to the path that runs along the oriented edge `d` and then,
`n` times, turns right at the vertex that it reaches and runs along the next edge: the product of
the matrices of the parts of the path, the first part on the right. -/
noncomputable def rightPath (x : E → ℝ) (d : E × Bool) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => edgeMatrix (x d.1)
  | n + 1 => edgeMatrix (x (Γ.right^[n + 1] d).1) * turnMatrix * rightPath x d n

variable [DecidableEq E] (k : E)

/-- **The transition map keeps the Fuchsian group of the source.** Let the five edges around the
flipped edge `k` be different. A path that arrives at an end that follows an end of `k` and turns
right once has to turn right twice after the flip to leave by the same edge, and a path that
arrives at an end that precedes an end of `k` and turns right twice has to turn right once. The
matrices of these paths are the same. Every path consists of right turns, a left turn being two
right turns at one vertex, so the flip changes the matrix of no path that begins and ends on the
other edges. -/
theorem rightPath_flip (h : ¬ Γ.IsLoop k) (x : E → ℝ)
    (hne : [(Γ.rot (k, false)).1, (Γ.rot (Γ.rot (k, false))).1, (Γ.rot (k, true)).1,
      (Γ.rot (Γ.rot (k, true))).1].Nodup) (b : Bool) :
    (Γ.right (otherEnd (Γ.rot (k, b))) =
          (Γ.flip k).right^[2] (otherEnd (Γ.rot (k, b))) ∧
        rightPath Γ x (otherEnd (Γ.rot (k, b))) 1 =
          rightPath (Γ.flip k) (Γ.flipCoordinates k x) (otherEnd (Γ.rot (k, b))) 2) ∧
      Γ.right^[2] (otherEnd (Γ.rot (Γ.rot (k, b)))) =
          (Γ.flip k).right (otherEnd (Γ.rot (Γ.rot (k, b)))) ∧
        rightPath Γ x (otherEnd (Γ.rot (Γ.rot (k, b)))) 2 =
          rightPath (Γ.flip k) (Γ.flipCoordinates k x) (otherEnd (Γ.rot (Γ.rot (k, b)))) 1 := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := flip_rot Γ k h
  obtain ⟨ha, hc, hb, hd⟩ := flipCoordinates_generic Γ k h x rfl rfl rfl rfl hne
  have hk := flipCoordinates_self Γ k h x
  have o : ∀ b, otherEnd (k, b) = (k, !b) := fun _ => rfl
  have n : ∀ d : E × Bool, (otherEnd d).1 = d.1 := fun _ => rfl
  cases b
  · simp only [rightPath, right, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id, Equiv.Perm.coe_mul, otherEnd_otherEnd, f1, f2, f6, o, Bool.not_true, Bool.not_false,
      Γ.rot_rot_rot, ha, hb, hc, hk, n]
    exact ⟨⟨trivial, (edgeMatrix_flip _ _ _).1⟩, trivial, (edgeMatrix_flip _ _ _).2⟩
  · simp only [rightPath, right, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id, Equiv.Perm.coe_mul, otherEnd_otherEnd, f3, f4, f5, o, Bool.not_true, Bool.not_false,
      Γ.rot_rot_rot, ha, hc, hd, hk, n]
    exact ⟨⟨trivial, (edgeMatrix_flip _ _ _).1⟩, trivial, (edgeMatrix_flip _ _ _).2⟩

end FuchsianGroup

section Examples

/-- No edge of the theta graph on the torus is a loop. -/
theorem torus_not_isLoop_zero : ¬ torus.IsLoop 0 := by
  decide

/-- The torus with one hole: at the edge `0` of the theta graph the positions `a` and `c` are
the two ends of the edge `1`, and `b` and `d` the two ends of the edge `2`. The edge `1`
receives `2 φ(z)` more and the edge `2` receives `2 φ(-z)` less. -/
theorem torus_flipCoordinates (x : Fin 3 → ℝ) :
    torus.flipCoordinates 0 x =
      ![-x 0, x 1 + 2 * flipShift (x 0), x 2 - 2 * flipShift (-x 0)] := by
  funext e
  rw [flipCoordinates, if_neg torus_not_isLoop_zero]
  fin_cases e
  · simp
  · simp [torus]
    ring
  · simp [torus]
    ring

/-- On the torus with one hole, from the numbers `0, 0, 0` the flip at the edge `0` gives
`0, 2 log 2, -2 log 2`. -/
theorem torus_flipCoordinates_zero :
    torus.flipCoordinates 0 (fun _ => 0) = ![0, 2 * Real.log 2, -(2 * Real.log 2)] := by
  rw [torus_flipCoordinates]
  simp [flipShift_zero]

/-- On the torus with one hole, from the numbers `1, 0, 0` the flip at the edge `0` gives
`-1, 2 log (e + 1), -2 log (e⁻¹ + 1)`. -/
theorem torus_flipCoordinates_one :
    torus.flipCoordinates 0 ![1, 0, 0] =
      ![-1, 2 * Real.log (Real.exp 1 + 1), -(2 * Real.log (Real.exp (-1) + 1))] := by
  rw [torus_flipCoordinates]
  simp [flipShift]

/-- The tetrahedron graph: around the edge `0` the five edges are different; `a`, `c` are the
edges `5`, `1` and `b`, `d` the edges `3`, `2`, and the edge `4` is away from the edge `0`. -/
theorem tetrahedron_flipCoordinates (x : Fin 6 → ℝ) :
    tetrahedron.flipCoordinates 0 x =
      ![-x 0, x 1 + flipShift (x 0), x 2 - flipShift (-x 0), x 3 - flipShift (-x 0), x 4,
        x 5 + flipShift (x 0)] := by
  have h : ¬ tetrahedron.IsLoop 0 := by decide
  funext e
  rw [flipCoordinates, if_neg h]
  fin_cases e <;> simp [tetrahedron, tetrahedronRot]

/-- The dumbbell graph: the edge `0` is a loop, and its transition map is the identity. -/
theorem dumbbell_flipCoordinates_loop (x : Fin 3 → ℝ) : dumbbell.flipCoordinates 0 x = x :=
  flipCoordinates_of_isLoop _ _ (by decide) x

/-- On the dumbbell graph the loop `0` keeps the number `1`. -/
theorem dumbbell_flipCoordinates_loop_one : dumbbell.flipCoordinates 0 (fun _ => 1) 0 = 1 := by
  rw [dumbbell_flipCoordinates_loop]

/-- The dumbbell graph: at the bridge `1` each loop has one end just after and one end just
before an end of the bridge, and receives `φ(z) - φ(-z) = z` more. -/
theorem dumbbell_flipCoordinates_bridge (x : Fin 3 → ℝ) :
    dumbbell.flipCoordinates 1 x = ![x 0 + x 1, -x 1, x 2 + x 1] := by
  have h : ¬ dumbbell.IsLoop 1 := by decide
  have h1 := flipShift_sub_neg (x 1)
  funext e
  rw [flipCoordinates, if_neg h]
  fin_cases e
  · simp [dumbbell, dumbbellRot]
    linarith
  · simp
  · simp [dumbbell, dumbbellRot]
    linarith

end Examples

end FlipCoordinatesSanity

end FockGoncharov
