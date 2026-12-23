import Canon.Lemmas.Braid.DiscMotion.TripleTwist
import Canon.Lemmas.Braid.Homological.Rel.CellMaps
import Canon.Lemmas.Braid.Homological.Rel.RigidStandard

/-!
# The rigid half turns on the cells of pairs

For the disc with its `n` standard punctures `p_0 < ⋯ < p_{n-1}`, the half twist `σ_i` turns the
disc with diameter `[p_i, p_{i+1}]` rigidly by half a turn, and the half turn
`Braid.tripleHalfTwist n i hi` about `p_{i+1}` turns the disc with diameter `[p_i, p_{i+2}]`
rigidly by half a turn.  A rigid half turn about the real point `c` maps a pair `x < y` of real
points of its disc to the pair `2 c - y < 2 c - x`, so it maps the cells of pairs of points of
the edges inside its disc to one another, reversing their orientation, and its lift to the
Lawrence–Krammer cover maps the lifted cells to translates of lifted cells.  This file computes
the translations and deduces the action on the classes `Braid.LKCover.triCell` and
`Braid.LKCover.sqCell` in the relative homology of the cover modulo the part above the
neighbourhoods `Braid.PairConfig.badSet` of the ends.  With `q` and `t` the covering
transformations `(1, 0)` and `(0, 1)`:

* `σ_i` sends the triangle cell `T_i` of its edge to `-q² t T_i`;
* the half turn about `p_{i+1}` sends `T_i` to `-q² t T_{i+1}`, the square cell `Q_{i,i+1}` to
  `-q³ t Q_{i,i+1}` and `T_{i+1}` to `-q⁴ t T_i`.

The exponent of `q` is found from the sheet of the lower section: above a pair of the cell of the
edges `a` and `b` the imaginary part of the logarithm of the product is `-π (2 n - 2 - a - b)`
(`Braid.LKCover.im_lowerProdLog_of_mem_cellDom`), and the lift of a rigid half turn adds `2 π`
for each puncture of its disc (`Braid.LKCover.lift_rotate_pi_im_of_real`).

## Main results

* `AlgebraicTopology.relativeHomology.ofAffineChain_eq_of_affine`: affine change of the
  parameters of a class of affine chains.
* `Braid.LKCover.lift_rotate_pi_cellMap`: the lift of a rigid half turn at the points of a
  lifted cell.
* `Braid.LKCover.relMap_triCell_of_reflection`, `Braid.LKCover.relMap_sqCell_of_reflection`: the
  class of a cell under a map that reflects its pairs.
* `Braid.LKCover.relMap_lift_halfTwist_triCell`,
  `Braid.LKCover.relMap_lift_tripleHalfTwist_triCell_left`,
  `Braid.LKCover.relMap_lift_tripleHalfTwist_sqCell`,
  `Braid.LKCover.relMap_lift_tripleHalfTwist_triCell_right`: the four facts above.

The cells of the edges away from the disc of a half twist are fixed by it; this is in
`Canon.Lemmas.Braid.Homological.Rel.FarCells`.
-/

open Metric AlgebraicTopology TupleComplex

open scoped Real

universe u v w w'

namespace TupleComplex

variable {V W : Type*}

/-- The image of the chain of a triple under a map of the vertices. -/
theorem map_tri (φ : V → W) (a b c : V) : map φ 3 (tri a b c) = tri (φ a) (φ b) (φ c) := by
  rw [map_single]
  congr 1
  funext i
  fin_cases i <;> rfl

end TupleComplex

namespace AlgebraicTopology

variable {E : Type w} {E' : Type w'} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E] [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E']
  [ContinuousAdd E'] [ContinuousSMul ℝ E'] {Q : Set E} {Q' : Set E'} (hQ : Convex ℝ Q)
  (hQ' : Convex ℝ Q')

/-- A map of convex sets that is the restriction of an affine map sends the points of the affine
simplex on a tuple of vertices to the points of the affine simplex on the images of the
vertices. -/
theorem affineSimplex_comp_apply (φ : Q → Q') (L : E →ₗ[ℝ] E') (v : E')
    (hφ : ∀ z : Q, ((φ z : Q') : E') = L (z : E) + v) {k : ℕ} (w : Fin (k + 1) → Q)
    (t : stdSimplex ℝ (Fin (k + 1))) :
    affineSimplex hQ' (φ ∘ w) t = φ (affineSimplex hQ w t) := by
  apply Subtype.ext
  rw [hφ, affineSimplex_apply_coe, affineSimplex_apply_coe, map_sum]
  simp only [Function.comp_apply, hφ, smul_add, map_smul, Finset.sum_add_distrib]
  rw [← Finset.sum_smul, stdSimplex.sum_eq_one, one_smul]

variable {X : Type u} [TopologicalSpace X] (R : Type v) [CommRing R] {A B : Set X} (h : B ⊆ A)
  {Φ : C(Q, X)} {Ψ : C(Q', X)} (hΨ : ∀ x, Ψ x ∈ A) (φ : Q → Q') (L : E →ₗ[ℝ] E') (v : E')
  (hφ : ∀ z : Q, ((φ z : Q') : E') = L (z : E) + v) (hpt : ∀ z : Q, Φ z = Ψ (φ z))

include hΨ hφ hpt

/-- **Affine change of the parameters.**  If `Φ = Ψ ∘ φ` for a map `φ` of convex sets that is
the restriction of an affine map, the class of a chain of tuples read through `Φ` is the class
of its image under `φ` read through `Ψ`. -/
theorem relativeHomology.ofAffineChain_eq_of_affine {k : ℕ} (c : Chain Q (k + 1)) :
    relativeHomology.ofAffineChain R hQ A B h Φ k c =
      relativeHomology.ofAffineChain R hQ' A B h Ψ k (TupleComplex.map φ (k + 1) c) := by
  have hΦ : ∀ x, Φ x ∈ A := fun x => by
    rw [hpt]
    exact hΨ _
  symm
  refine relativeHomology.ofAffineChain_map R hQ h hQ' hΦ hΨ φ (fun w => ?_) c
  ext t
  show Ψ (affineSimplex hQ' (φ ∘ w) t) = Φ (affineSimplex hQ w t)
  rw [affineSimplex_comp_apply hQ hQ' φ L v hφ, hpt]

/-- Affine change of the parameters of a triangle. -/
theorem relativeHomology.ofTriangle_eq_of_affine (a b c : Q) :
    relativeHomology.ofTriangle R hQ A B h Φ a b c =
      relativeHomology.ofTriangle R hQ' A B h Ψ (φ a) (φ b) (φ c) := by
  have hΦ : ∀ x, Φ x ∈ A := fun x => by
    rw [hpt]
    exact hΨ _
  rw [relativeHomology.ofTriangle_eq_ofAffineChain R hQ h hΦ,
    relativeHomology.ofTriangle_eq_ofAffineChain R hQ' h hΨ, ← map_tri]
  exact relativeHomology.ofAffineChain_eq_of_affine hQ hQ' R h hΨ φ L v hφ hpt _

/-- Affine change of the parameters of a quadrilateral. -/
theorem relativeHomology.ofSquare_eq_of_affine (a b c d : Q) :
    relativeHomology.ofSquare R hQ A B h Φ a b c d =
      relativeHomology.ofSquare R hQ' A B h Ψ (φ a) (φ b) (φ c) (φ d) := by
  have key := relativeHomology.ofAffineChain_eq_of_affine hQ hQ' R h hΨ φ L v hφ hpt
    (quad a b c d)
  rwa [map_add, map_tri, map_tri] at key

end AlgebraicTopology

namespace Braid

/-- Twice the midpoint of two neighbouring standard punctures is their sum. -/
theorem two_mul_standardMid (n i : ℕ) :
    2 * standardMid n i = standardCoord n i + standardCoord n (i + 1) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [standardMid, standardCoord, standardCoord]
  push_cast
  field_simp
  ring

/-- The index of a cell that contains a pair is less than the number of punctures. -/
theorem lt_of_standardCoord_lt_one {n a : ℕ} (h : standardCoord n a < 1) : a < n := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [standardCoord, div_lt_one hn] at h
  have h2 : (a : ℝ) < n := by linarith
  exact_mod_cast h2

namespace LKCover

/-- The imaginary part of the branch `lowerLog` at the difference of two distinct real numbers
`x` and `p`: it is `0` when `p` is to the left of `x` and `-π` when `p` is to the right. -/
theorem im_lowerLog_ofReal_sub {x p : ℝ} (h : x ≠ p) :
    (lowerLog ((x : ℂ) - (p : ℂ))).im = if p < x then 0 else -π := by
  rw [← Complex.ofReal_sub]
  split_ifs with hp
  · rw [lowerLog_ofReal_of_pos (sub_pos.2 hp), Complex.ofReal_im]
  · have hlt : x - p < 0 := sub_neg.2 (lt_of_le_of_ne (not_lt.1 hp) h)
    rw [lowerLog_ofReal_of_neg hlt]
    simp

/-- A sum over the indices `j < n` of a constant `r` on the indices `j > a`. -/
theorem sum_fin_ite_le {n a : ℕ} (ha : a < n) (r : ℝ) :
    ∑ j : Fin n, (if (j : ℕ) ≤ a then 0 else r) = ((n : ℝ) - 1 - a) * r := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ a then 0 else r) n, Finset.sum_ite,
    Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hfilter : (Finset.range n).filter (fun j => ¬ j ≤ a) = Finset.Ico (a + 1) n := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hfilter, Nat.card_Ico, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- **The sheet of the lower section above a cell.**  At a pair `(x, y)` of the cell of the
edges `a` and `b`, the imaginary part of the first logarithm of the lower section is `-π` times
the number of the standard punctures to the right of `x` plus the number of those to the right
of `y`. -/
theorem im_lowerProdLog_of_mem_cellDom {n a b : ℕ} {z : ℝ × ℝ} (hz : z ∈ cellDom n a b) :
    (lowerProdLog (standardPunctures n) (z.1 : ℂ) (z.2 : ℂ)).im =
      -(π * (2 * (n : ℝ) - 2 - a - b)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hz
  have ha : a < n := lt_of_standardCoord_lt_one (by linarith)
  have hb : b < n := lt_of_standardCoord_lt_one (by linarith)
  have key : ∀ (c : ℕ) (x : ℝ), standardCoord n c < x → x < standardCoord n (c + 1) →
      ∀ j : ℕ, (lowerLog ((x : ℂ) - (standardCoord n j : ℂ))).im =
        if j ≤ c then 0 else -π := by
    intro c x hx1 hx2 j
    by_cases hj : j ≤ c
    · have := standardCoord_le_standardCoord n hj
      rw [im_lowerLog_ofReal_sub (by linarith : x ≠ standardCoord n j), if_pos (by linarith),
        if_pos hj]
    · have := standardCoord_le_standardCoord n (show c + 1 ≤ j by omega)
      rw [im_lowerLog_ofReal_sub (by linarith : x ≠ standardCoord n j),
        if_neg (by linarith), if_neg hj]
  rw [lowerProdLog, Complex.im_sum,
    sum_standardPunctures n (fun w => (lowerLog ((z.1 : ℂ) - w) + lowerLog ((z.2 : ℂ) - w)).im)]
  simp only [Complex.add_im, key a z.1 h1 h2, key b z.2 h3 h4]
  rw [Finset.sum_add_distrib, sum_fin_ite_le ha, sum_fin_ite_le hb]
  ring

/-- At a point of a lifted cell the imaginary part of the first logarithm is the value of
`im_lowerProdLog_of_mem_cellDom`. -/
theorem im_cellMap_fst {n a b : ℕ} (z : cellDom n a b) :
    ((cellMap n a b z).1.2.1).im = -(π * (2 * (n : ℝ) - 2 - a - b)) :=
  im_lowerProdLog_of_mem_cellDom z.2

/-- At a point of a lifted cell the second logarithm is real. -/
theorem im_cellMap_snd {n a b : ℕ} (z : cellDom n a b) : ((cellMap n a b z).1.2.2).im = 0 := by
  show (sepLog (((z : ℝ × ℝ).1 : ℝ) : ℂ) (((z : ℝ × ℝ).2 : ℝ) : ℂ)).im = 0
  rw [sepLog_ofReal, Complex.ofReal_im]

/-! ### The lift of a rigid half turn at the points of a lifted cell -/

variable {n : ℕ}

/-- **The lift of a half turn on the lifted cells.**  Let `g` be a member of the group of the
disc with its standard punctures that acts as the twist about the real point `c` with radius
`ρ` by the angle `π`, and suppose that every puncture lies in the disc of radius `ρ / 2` about
`c` or at distance at least `ρ` from `c`.  Let `(x, y)` be a pair of the cell of the edges `a`
and `b` with both points in the rigidly turned disc, and let its image `(2 c - y, 2 c - x)`
under the point reflection in `c` be a pair of the cell of the edges `a'` and `b'`.  Then the
lift of `g` maps the point of the lifted cell above `{x, y}` to the translate by the covering
transformation `(k, 1)` of the point of the lifted cell above the image, where
`2 k = 2 N + a + b - a' - b'` for the number `N` of punctures in the rigidly turned disc. -/
theorem lift_rotate_pi_cellMap {c ρ : ℝ} (hρ : 0 < ρ) (hc : ‖(c : ℂ)‖ + ρ ≤ 1)
    (g : discHomeoGroup (standardPunctures n))
    (hg : ∀ z : closedBall (0 : ℂ) 1, (g.1 z : ℂ) = DiscTwist.rotate c ρ π z)
    (hP : ∀ p ∈ standardPunctures n, ‖(p : ℂ) - c‖ ≤ ρ / 2 ∨ ρ ≤ ‖(p : ℂ) - c‖)
    {a b a' b' : ℕ} (z : cellDom n a b) (z' : cellDom n a' b')
    (hx : |(z : ℝ × ℝ).1 - c| ≤ ρ / 2) (hy : |(z : ℝ × ℝ).2 - c| ≤ ρ / 2)
    (h1 : (z' : ℝ × ℝ).1 = 2 * c - (z : ℝ × ℝ).2) (h2 : (z' : ℝ × ℝ).2 = 2 * c - (z : ℝ × ℝ).1)
    (k : ℤ)
    (hk : 2 * k = 2 * (((standardPunctures n).filter fun p : ball (0 : ℂ) 1 =>
      ‖(p : ℂ) - c‖ ≤ ρ / 2).card : ℤ) + a + b - a' - b') :
    lift (standardPunctures n) g (cellMap n a b z) =
      deck (standardPunctures n) (Multiplicative.ofAdd (k, 1)) (cellMap n a' b' z') := by
  have h := isLowerPair_of_mem_cellDom z.2
  have hxy : (⟨(((z : ℝ × ℝ).1 : ℝ) : ℂ), mem_closedBall_zero_iff.2 h.norm_left⟩ :
      closedBall (0 : ℂ) 1) ≠ ⟨(((z : ℝ × ℝ).2 : ℝ) : ℂ), mem_closedBall_zero_iff.2 h.norm_right⟩ :=
    fun e => h.ne (congrArg Subtype.val e)
  have hξ : proj (standardPunctures n) (cellMap n a b z) =
      PairConfig.mk (standardPunctures n) ⟨_, mem_closedBall_zero_iff.2 h.norm_left⟩
        ⟨_, mem_closedBall_zero_iff.2 h.norm_right⟩ h.left_notMem h.right_notMem hxy :=
    proj_lowerSec h
  have hx' : ‖(((z : ℝ × ℝ).1 : ℝ) : ℂ) - (c : ℂ)‖ ≤ ρ / 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hx
  have hy' : ‖(((z : ℝ × ℝ).2 : ℝ) : ℂ) - (c : ℂ)‖ ≤ ρ / 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hy
  obtain ⟨i1, i2⟩ := lift_rotate_pi_im_of_real hρ hc g hg hP (Complex.ofReal_im c)
    (fun p hp => im_standardPuncture_eq_zero hp) h.left_notMem h.right_notMem hxy hx' hy'
    (Complex.ofReal_im _) (Complex.ofReal_im _) (cellMap n a b z) hξ
  have hproj : proj (standardPunctures n) (lift (standardPunctures n) g (cellMap n a b z)) =
      proj (standardPunctures n) (cellMap n a' b' z') := by
    rw [proj_lift_mk g h.left_notMem h.right_notMem hxy _ hξ]
    refine Quotient.sound (Or.inr (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
    · show ((g.1 _ : closedBall (0 : ℂ) 1) : ℂ) = (((z' : ℝ × ℝ).2 : ℝ) : ℂ)
      rw [hg, DiscTwist.rotate_pi_of_le_half hρ hx', h2]
      push_cast
      ring
    · show ((g.1 _ : closedBall (0 : ℂ) 1) : ℂ) = (((z' : ℝ × ℝ).1 : ℝ) : ℂ)
      rw [hg, DiscTwist.rotate_pi_of_le_half hρ hy', h1]
      push_cast
      ring
  refine eq_deck_of_im (standardPunctures n) hproj k 1 ?_ ?_
  · rw [i1, im_cellMap_fst, im_cellMap_fst]
    have hk' : (2 : ℝ) * k = 2 * (((standardPunctures n).filter fun p : ball (0 : ℂ) 1 =>
        ‖(p : ℂ) - c‖ ≤ ρ / 2).card : ℝ) + a + b - a' - b' := by exact_mod_cast hk
    linear_combination (-π) * hk'
  · rw [i2, im_cellMap_snd, im_cellMap_snd]
    push_cast
    ring

/-- **The lift of a half twist on the cell of its edge.**  The lift of the half twist `σ_i` maps
the point of the lifted cell above a pair `{x, y}` of points of the edge from `p_i` to `p_{i+1}`
to the translate by the covering transformation `(2, 1)` of the point of the lifted cell above
the reflected pair `{p_i + p_{i+1} - y, p_i + p_{i+1} - x}`. -/
theorem lift_halfTwist_cellMap (i : Fin (n - 1)) (z z' : cellDom n i i)
    (h1 : (z' : ℝ × ℝ).1 = 2 * standardMid n i - (z : ℝ × ℝ).2)
    (h2 : (z' : ℝ × ℝ).2 = 2 * standardMid n i - (z : ℝ × ℝ).1) :
    lift (standardPunctures n) (halfTwist n i) (cellMap n i i z) =
      deck (standardPunctures n) (Multiplicative.ofAdd (2, 1)) (cellMap n i i z') := by
  obtain ⟨z1, z2, z3, z4, -⟩ := z.2
  have hmid := two_mul_standardMid n i
  have hsucc := standardCoord_succ n i
  refine lift_rotate_pi_cellMap (c := standardMid n i) (ρ := 2 / ((n : ℝ) + 1)) (by positivity)
    (norm_standardMid_add_le i.isLt (two_div_le_three_div n)) (halfTwist n i) (fun _ => rfl)
    (standardPunctures_sub_standardMid n i le_rfl (two_div_le_three_div n)) z z' ?_ ?_ h1 h2 2 ?_
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith
  · rw [card_filter_standardPunctures (by have := i.isLt; omega) le_rfl
      (two_div_le_three_div n)]
    push_cast
    ring

/-- **The lift of the half turn of three punctures on the cells of its two edges.**  Let
`(x, y)` be a pair of the cell of the edges `a` and `b` with both points between `p_i` and
`p_{i+2}`, and let its image `(2 p_{i+1} - y, 2 p_{i+1} - x)` under the point reflection in
`p_{i+1}` be a pair of the cell of the edges `a'` and `b'`.  Then the lift of the half turn
about `p_{i+1}` maps the point of the lifted cell above `{x, y}` to the translate by the covering
transformation `(k, 1)` of the point of the lifted cell above the image, where
`2 k = 6 + a + b - a' - b'`. -/
theorem lift_tripleHalfTwist_cellMap (i : ℕ) (hi : i + 2 < n) {a b a' b' : ℕ}
    (z : cellDom n a b) (z' : cellDom n a' b')
    (hx : |(z : ℝ × ℝ).1 - standardCoord n (i + 1)| ≤ 2 / ((n : ℝ) + 1))
    (hy : |(z : ℝ × ℝ).2 - standardCoord n (i + 1)| ≤ 2 / ((n : ℝ) + 1))
    (h1 : (z' : ℝ × ℝ).1 = 2 * standardCoord n (i + 1) - (z : ℝ × ℝ).2)
    (h2 : (z' : ℝ × ℝ).2 = 2 * standardCoord n (i + 1) - (z : ℝ × ℝ).1)
    (k : ℤ) (hk : 2 * k = 6 + a + b - a' - b') :
    lift (standardPunctures n) (tripleHalfTwist n i hi) (cellMap n a b z) =
      deck (standardPunctures n) (Multiplicative.ofAdd (k, 1)) (cellMap n a' b' z') := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have e : 4 / ((n : ℝ) + 1) / 2 = 2 / ((n : ℝ) + 1) := by field_simp; norm_num
  refine lift_rotate_pi_cellMap (c := standardCoord n (i + 1)) (ρ := 4 / ((n : ℝ) + 1))
    (by positivity) (norm_standardCoord_succ_add_le hi) (tripleHalfTwist n i hi) (fun _ => rfl)
    (standardPunctures_sub_standardCoord_succ n i) z z' (by rw [e]; exact hx)
    (by rw [e]; exact hy) h1 h2 k ?_
  rw [card_filter_standardPunctures_succ hi, hk]
  push_cast
  ring

/-! ### The classes of the cells under the rigid half turns -/

/-- A covering transformation preserves the property that the lift of a segment lies above a set
of configurations. -/
theorem segmentMapsTo_deckMap_comp {P : Finset (ball (0 : ℂ) 1)} {E : Type} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] {Q : Set E} {Φ : C(Q, LKCover P)}
    {B : Set (PairConfig P)} {a b : Q}
    (h : SegmentMapsTo Φ (over P B) a b) (γ : Multiplicative (ℤ × ℤ)) :
    SegmentMapsTo ((deckMap P γ).comp Φ) (over P B) a b :=
  fun x hx => h x hx

/-- A group element acts on the triangle cell by translating its lift. -/
theorem of_smul_triCell (γ : Multiplicative (ℤ × ℤ)) (a : Fin (n - 1)) {δ η : ℝ} (hη : 0 < η)
    (hη' : 3 * η < 2 / ((n : ℝ) + 1)) (hηδ : η < δ) :
    MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) γ • triCell n a δ hη hη' =
      relativeHomology.ofTriangle ℤ (convex_cellDom n a a) Set.univ
        (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
        (Set.subset_univ _) ((deckMap (standardPunctures n) γ).comp (cellMap n a a))
        (triA n a hη hη') (triB n a hη hη') (triC n a hη hη') :=
  (of_smul_relHomology γ _).trans
    (relMap_triCell n a hη hη' (deckMap (standardPunctures n) γ) _
      (mapsTo_deckMap_over (standardPunctures n) _ γ) hηδ)

/-- A group element acts on the square cell by translating its lift. -/
theorem of_smul_sqCell (γ : Multiplicative (ℤ × ℤ)) {a b : Fin (n - 1)} (hab : a < b) {δ η : ℝ}
    (hη : 0 < η) (hη' : 3 * η < 2 / ((n : ℝ) + 1)) (hηδ : η < δ) :
    MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) γ • sqCell n hab δ hη hη' =
      relativeHomology.ofSquare ℤ (convex_cellDom n a b) Set.univ
        (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
        (Set.subset_univ _) ((deckMap (standardPunctures n) γ).comp (cellMap n a b))
        (sqA n a hab hη hη') (sqB n a hab hη hη') (sqC n a hab hη hη') (sqD n a hab hη hη') :=
  (of_smul_relHomology γ _).trans
    (relMap_sqCell n a hab hη hη' (deckMap (standardPunctures n) γ) _
      (mapsTo_deckMap_over (standardPunctures n) _ γ) hηδ)

/-- **A triangle cell under a map that reflects its pairs.**  Let `f` be a self-map of the cover
that commutes with the covering transformations, and let the point reflection
`(x, y) ↦ (2 c - y, 2 c - x)` map the edge `a` onto the edge `a'`.  If `f` maps the point of the
lifted cell above every pair of the edge `a` to the translate by the covering transformation `γ`
of the point of the lifted cell above the reflected pair, then the map induced by `f` sends the
triangle cell of the edge `a` to `-γ` times the triangle cell of the edge `a'`: the reflection
reverses the orientation of the triangle. -/
theorem relMap_triCell_of_reflection
    (f : C(LKCover (standardPunctures n), LKCover (standardPunctures n)))
    (hf : ∀ g x, f (deck (standardPunctures n) g x) = deck (standardPunctures n) g (f x))
    (a a' : Fin (n - 1)) (c : ℝ) (γ : Multiplicative (ℤ × ℤ))
    (hc : 2 * c = standardCoord n a + standardCoord n (a' + 1))
    (hc' : 2 * c = standardCoord n (a + 1) + standardCoord n a')
    (hpt : ∀ (z : cellDom n a a) (z' : cellDom n a' a'),
      (z' : ℝ × ℝ).1 = 2 * c - (z : ℝ × ℝ).2 → (z' : ℝ × ℝ).2 = 2 * c - (z : ℝ × ℝ).1 →
      f (cellMap n a a z) = deck (standardPunctures n) γ (cellMap n a' a' z'))
    {δ δ' η : ℝ} (hη : 0 < η) (hη' : 3 * η < 2 / ((n : ℝ) + 1)) (hηδ : η < δ) (hηδ' : η < δ')
    (hB : Set.MapsTo f
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ'))) :
    relMap (standardPunctures n) f hf hB 2 (triCell n a δ hη hη') =
      -(MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) γ • triCell n a' δ' hη hη') := by
  have ha' := a'.2
  have hlo := abs_lt.1 (abs_standardCoord_lt (n := n) (j := a') (by omega))
  have hhi := abs_lt.1 (abs_standardCoord_lt (n := n) (j := a' + 1) (by omega))
  have hrefl : ∀ z : cellDom n a a,
      (2 * c - (z : ℝ × ℝ).2, 2 * c - (z : ℝ × ℝ).1) ∈ cellDom n a' a' := by
    intro z
    obtain ⟨z1, z2, z3, z4, z5, -⟩ := z.2
    simp only [mem_cellDom]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hlo.1, hhi.2]
  obtain ⟨sAB, sBC, sAC⟩ := segmentMapsTo_tri n a' hη hη' hηδ'
  have key := relativeHomology.ofTriangle_eq_of_affine (convex_cellDom n a a)
    (convex_cellDom n a' a') ℤ
    (Set.subset_univ (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ')))
    (Φ := f.comp (cellMap n a a))
    (Ψ := (deckMap (standardPunctures n) γ).comp (cellMap n a' a')) (fun _ => Set.mem_univ _)
    (fun z => ⟨_, hrefl z⟩) ((-LinearMap.snd ℝ ℝ ℝ).prod (-LinearMap.fst ℝ ℝ ℝ)) (2 * c, 2 * c)
    (fun z => Prod.ext (by simp; ring) (by simp; ring))
    (fun z => hpt z ⟨_, hrefl z⟩ rfl rfl) (triA n a hη hη') (triB n a hη hη') (triC n a hη hη')
  have eA : (⟨_, hrefl (triA n a hη hη')⟩ : cellDom n a' a') = triB n a' hη hη' :=
    Subtype.ext (Prod.ext
      (show 2 * c - (standardCoord n a + 2 * η) = standardCoord n (a' + 1) - 2 * η by linarith)
      (show 2 * c - (standardCoord n a + η) = standardCoord n (a' + 1) - η by linarith))
  have eB : (⟨_, hrefl (triB n a hη hη')⟩ : cellDom n a' a') = triA n a' hη hη' :=
    Subtype.ext (Prod.ext
      (show 2 * c - (standardCoord n (a + 1) - η) = standardCoord n a' + η by linarith)
      (show 2 * c - (standardCoord n (a + 1) - 2 * η) = standardCoord n a' + 2 * η by linarith))
  have eC : (⟨_, hrefl (triC n a hη hη')⟩ : cellDom n a' a') = triC n a' hη hη' :=
    Subtype.ext (Prod.ext
      (show 2 * c - (standardCoord n (a + 1) - η) = standardCoord n a' + η by linarith)
      (show 2 * c - (standardCoord n a + η) = standardCoord n (a' + 1) - η by linarith))
  rw [eA, eB, eC] at key
  rw [relMap_triCell n a hη hη' f hf hB hηδ, key, of_smul_triCell γ a' hη hη' hηδ']
  exact relativeHomology.ofTriangle_swap01 ℤ (convex_cellDom n a' a') (Set.subset_univ _)
    (fun _ => Set.mem_univ _) (segmentMapsTo_deckMap_comp sAB γ)
    (segmentMapsTo_deckMap_comp sAC γ)

/-- **A square cell under a map that reflects its pairs.**  Let `f` be a self-map of the cover
that commutes with the covering transformations, and let the point reflection
`(x, y) ↦ (2 c - y, 2 c - x)` exchange the edges `a < b`.  If `f` maps the point of the lifted
cell above every pair `(x, y)` with `x` on the edge `a` and `y` on the edge `b` to the translate
by the covering transformation `γ` of the point of the lifted cell above the reflected pair,
then the map induced by `f` sends the square cell of the two edges to `-γ` times itself: the
reflection reverses the orientation of the square. -/
theorem relMap_sqCell_of_reflection
    (f : C(LKCover (standardPunctures n), LKCover (standardPunctures n)))
    (hf : ∀ g x, f (deck (standardPunctures n) g x) = deck (standardPunctures n) g (f x))
    {a b : Fin (n - 1)} (hab : a < b) (c : ℝ) (γ : Multiplicative (ℤ × ℤ))
    (hc : 2 * c = standardCoord n a + standardCoord n (b + 1))
    (hc' : 2 * c = standardCoord n (a + 1) + standardCoord n b)
    (hpt : ∀ z z' : cellDom n a b,
      (z' : ℝ × ℝ).1 = 2 * c - (z : ℝ × ℝ).2 → (z' : ℝ × ℝ).2 = 2 * c - (z : ℝ × ℝ).1 →
      f (cellMap n a b z) = deck (standardPunctures n) γ (cellMap n a b z'))
    {δ δ' η : ℝ} (hη : 0 < η) (hη' : 3 * η < 2 / ((n : ℝ) + 1)) (hηδ : η < δ) (hηδ' : η < δ')
    (hB : Set.MapsTo f
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ'))) :
    relMap (standardPunctures n) f hf hB 2 (sqCell n hab δ hη hη') =
      -(MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) γ • sqCell n hab δ' hη hη') := by
  have ha := a.2
  have hb := b.2
  have hlo := abs_lt.1 (abs_standardCoord_lt (n := n) (j := a) (by omega))
  have hhi := abs_lt.1 (abs_standardCoord_lt (n := n) (j := b + 1) (by omega))
  have hrefl : ∀ z : cellDom n a b,
      (2 * c - (z : ℝ × ℝ).2, 2 * c - (z : ℝ × ℝ).1) ∈ cellDom n a b := by
    intro z
    obtain ⟨z1, z2, z3, z4, z5, -⟩ := z.2
    simp only [mem_cellDom]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hlo.1, hhi.2]
  obtain ⟨sAB, sBC, sCD, sAD⟩ := segmentMapsTo_sq n a hab hη hη' hηδ'
  have key := relativeHomology.ofSquare_eq_of_affine (convex_cellDom n a b)
    (convex_cellDom n a b) ℤ
    (Set.subset_univ (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ')))
    (Φ := f.comp (cellMap n a b))
    (Ψ := (deckMap (standardPunctures n) γ).comp (cellMap n a b)) (fun _ => Set.mem_univ _)
    (fun z => ⟨_, hrefl z⟩) ((-LinearMap.snd ℝ ℝ ℝ).prod (-LinearMap.fst ℝ ℝ ℝ)) (2 * c, 2 * c)
    (fun z => Prod.ext (by simp; ring) (by simp; ring))
    (fun z => hpt z ⟨_, hrefl z⟩ rfl rfl) (sqA n a hab hη hη') (sqB n a hab hη hη')
    (sqC n a hab hη hη') (sqD n a hab hη hη')
  have eA : (⟨_, hrefl (sqA n a hab hη hη')⟩ : cellDom n a b) = sqC n a hab hη hη' :=
    Subtype.ext (Prod.ext
      (show 2 * c - (standardCoord n b + η) = standardCoord n (a + 1) - η by linarith)
      (show 2 * c - (standardCoord n a + η) = standardCoord n (b + 1) - η by linarith))
  have eB : (⟨_, hrefl (sqB n a hab hη hη')⟩ : cellDom n a b) = sqB n a hab hη hη' :=
    Subtype.ext (Prod.ext
      (show 2 * c - (standardCoord n b + η) = standardCoord n (a + 1) - η by linarith)
      (show 2 * c - (standardCoord n (a + 1) - η) = standardCoord n b + η by linarith))
  have eC : (⟨_, hrefl (sqC n a hab hη hη')⟩ : cellDom n a b) = sqA n a hab hη hη' :=
    Subtype.ext (Prod.ext
      (show 2 * c - (standardCoord n (b + 1) - η) = standardCoord n a + η by linarith)
      (show 2 * c - (standardCoord n (a + 1) - η) = standardCoord n b + η by linarith))
  have eD : (⟨_, hrefl (sqD n a hab hη hη')⟩ : cellDom n a b) = sqD n a hab hη hη' :=
    Subtype.ext (Prod.ext
      (show 2 * c - (standardCoord n (b + 1) - η) = standardCoord n a + η by linarith)
      (show 2 * c - (standardCoord n a + η) = standardCoord n (b + 1) - η by linarith))
  rw [eA, eB, eC, eD] at key
  rw [relMap_sqCell n a hab hη hη' f hf hB hηδ, key, of_smul_sqCell γ hab hη hη' hηδ']
  have tAB := segmentMapsTo_deckMap_comp sAB γ
  have tBC := segmentMapsTo_deckMap_comp sBC γ
  have tCD := segmentMapsTo_deckMap_comp sCD γ
  have tAD := segmentMapsTo_deckMap_comp sAD γ
  exact ((relativeHomology.ofSquare_rot ℤ (convex_cellDom n a b) (Set.subset_univ _)
    (sqB n a hab hη hη') tCD.symm tAD.symm).trans
    (relativeHomology.ofSquare_rot ℤ (convex_cellDom n a b) (Set.subset_univ _)
      (sqC n a hab hη hη') tAD tAB)).trans
    (relativeHomology.ofSquare_reflect ℤ (convex_cellDom n a b) (Set.subset_univ _)
      tAB tBC tCD tAD)

/-- **The half twist on the cell of its edge.**  The map induced by the lift of the half twist
`σ_i` sends the triangle cell of the pairs of points of the edge from `p_i` to `p_{i+1}` to
`-q² t` times itself; here `q² t` is the covering transformation `(2, 1)`. -/
theorem relMap_lift_halfTwist_triCell (i : Fin (n - 1)) {δ δ' η : ℝ} (hη : 0 < η)
    (hη' : 3 * η < 2 / ((n : ℝ) + 1)) (hηδ : η < δ) (hηδ' : η < δ')
    (hB : Set.MapsTo (lift (standardPunctures n) (halfTwist n i))
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ'))) :
    relMap (standardPunctures n)
        ((lift (standardPunctures n) (halfTwist n i) :
          LKCover (standardPunctures n) ≃ₜ LKCover (standardPunctures n)) :
          C(LKCover (standardPunctures n), LKCover (standardPunctures n)))
        (lift_deck (standardPunctures n) (halfTwist n i)) hB 2 (triCell n i δ hη hη') =
      -(MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (2, 1)) •
        triCell n i δ' hη hη') :=
  relMap_triCell_of_reflection _ (lift_deck (standardPunctures n) (halfTwist n i)) i i
    (standardMid n i) _ (two_mul_standardMid n i)
    ((two_mul_standardMid n i).trans (add_comm _ _))
    (fun z z' h1 h2 => lift_halfTwist_cellMap i z z' h1 h2) hη hη' hηδ hηδ' hB

/-- The standard puncture `p_{i+1}` is the midpoint of `p_i` and `p_{i+2}`. -/
theorem two_mul_standardCoord_succ (n i : ℕ) :
    2 * standardCoord n (i + 1) = standardCoord n i + standardCoord n (i + 1 + 1) := by
  rw [standardCoord_succ n (i + 1), standardCoord_succ n i]
  ring

/-- **The half turn of three punctures on the cell of its first edge.**  The map induced by the
lift of the half turn about `p_{i+1}` sends the triangle cell of the edge from `p_i` to `p_{i+1}`
to `-q² t` times the triangle cell of the edge from `p_{i+1}` to `p_{i+2}`. -/
theorem relMap_lift_tripleHalfTwist_triCell_left (i : ℕ) (hi : i + 2 < n) {δ δ' η : ℝ}
    (hη : 0 < η) (hη' : 3 * η < 2 / ((n : ℝ) + 1)) (hηδ : η < δ) (hηδ' : η < δ')
    (hB : Set.MapsTo (lift (standardPunctures n) (tripleHalfTwist n i hi))
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ'))) :
    relMap (standardPunctures n)
        ((lift (standardPunctures n) (tripleHalfTwist n i hi) :
          LKCover (standardPunctures n) ≃ₜ LKCover (standardPunctures n)) :
          C(LKCover (standardPunctures n), LKCover (standardPunctures n)))
        (lift_deck (standardPunctures n) (tripleHalfTwist n i hi)) hB 2
        (triCell n ⟨i, by omega⟩ δ hη hη') =
      -(MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (2, 1)) •
        triCell n ⟨i + 1, by omega⟩ δ' hη hη') := by
  have hsucc := standardCoord_succ n i
  refine relMap_triCell_of_reflection _
    (lift_deck (standardPunctures n) (tripleHalfTwist n i hi)) ⟨i, by omega⟩ ⟨i + 1, by omega⟩
    (standardCoord n (i + 1)) _ (two_mul_standardCoord_succ n i) (two_mul _)
    (fun z z' h1 h2 => ?_) hη hη' hηδ hηδ' hB
  obtain ⟨z1, z2, z3, z4, -⟩ := z.2
  refine lift_tripleHalfTwist_cellMap i hi z z' ?_ ?_ h1 h2 2 (by push_cast; ring)
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith

/-- **The half turn of three punctures on the cell of its second edge.**  The map induced by the
lift of the half turn about `p_{i+1}` sends the triangle cell of the edge from `p_{i+1}` to
`p_{i+2}` to `-q⁴ t` times the triangle cell of the edge from `p_i` to `p_{i+1}`. -/
theorem relMap_lift_tripleHalfTwist_triCell_right (i : ℕ) (hi : i + 2 < n) {δ δ' η : ℝ}
    (hη : 0 < η) (hη' : 3 * η < 2 / ((n : ℝ) + 1)) (hηδ : η < δ) (hηδ' : η < δ')
    (hB : Set.MapsTo (lift (standardPunctures n) (tripleHalfTwist n i hi))
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ'))) :
    relMap (standardPunctures n)
        ((lift (standardPunctures n) (tripleHalfTwist n i hi) :
          LKCover (standardPunctures n) ≃ₜ LKCover (standardPunctures n)) :
          C(LKCover (standardPunctures n), LKCover (standardPunctures n)))
        (lift_deck (standardPunctures n) (tripleHalfTwist n i hi)) hB 2
        (triCell n ⟨i + 1, by omega⟩ δ hη hη') =
      -(MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (4, 1)) •
        triCell n ⟨i, by omega⟩ δ' hη hη') := by
  have hsucc := standardCoord_succ n (i + 1)
  refine relMap_triCell_of_reflection _
    (lift_deck (standardPunctures n) (tripleHalfTwist n i hi)) ⟨i + 1, by omega⟩ ⟨i, by omega⟩
    (standardCoord n (i + 1)) _ (two_mul _)
    ((two_mul_standardCoord_succ n i).trans (add_comm _ _))
    (fun z z' h1 h2 => ?_) hη hη' hηδ hηδ' hB
  obtain ⟨z1, z2, z3, z4, -⟩ := z.2
  refine lift_tripleHalfTwist_cellMap i hi z z' ?_ ?_ h1 h2 4 (by push_cast; ring)
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith

/-- **The half turn of three punctures on the cell of its two edges.**  The map induced by the
lift of the half turn about `p_{i+1}` sends the square cell of the pairs with one point on the
edge from `p_i` to `p_{i+1}` and the other on the edge from `p_{i+1}` to `p_{i+2}` to `-q³ t`
times itself. -/
theorem relMap_lift_tripleHalfTwist_sqCell (i : ℕ) (hi : i + 2 < n) {δ δ' η : ℝ}
    (hη : 0 < η) (hη' : 3 * η < 2 / ((n : ℝ) + 1)) (hηδ : η < δ) (hηδ' : η < δ')
    (hB : Set.MapsTo (lift (standardPunctures n) (tripleHalfTwist n i hi))
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ')))
    (hab : (⟨i, by omega⟩ : Fin (n - 1)) < ⟨i + 1, by omega⟩) :
    relMap (standardPunctures n)
        ((lift (standardPunctures n) (tripleHalfTwist n i hi) :
          LKCover (standardPunctures n) ≃ₜ LKCover (standardPunctures n)) :
          C(LKCover (standardPunctures n), LKCover (standardPunctures n)))
        (lift_deck (standardPunctures n) (tripleHalfTwist n i hi)) hB 2
        (sqCell n hab δ hη hη') =
      -(MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (3, 1)) •
        sqCell n hab δ' hη hη') := by
  have hsucc := standardCoord_succ n i
  have hsucc' := standardCoord_succ n (i + 1)
  refine relMap_sqCell_of_reflection _
    (lift_deck (standardPunctures n) (tripleHalfTwist n i hi)) hab
    (standardCoord n (i + 1)) _ (two_mul_standardCoord_succ n i) (two_mul _)
    (fun z z' h1 h2 => ?_) hη hη' hηδ hηδ' hB
  obtain ⟨z1, z2, z3, z4, -⟩ := z.2
  refine lift_tripleHalfTwist_cellMap i hi z z' ?_ ?_ h1 h2 3 (by push_cast; ring)
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith

end LKCover

end Braid
