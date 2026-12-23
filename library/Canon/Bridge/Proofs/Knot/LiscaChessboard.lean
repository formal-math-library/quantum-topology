/-
A two-bridge knot spans a surface whose Gordon–Litherland form is a linear chain.
-/
import Canon.Bridge.Proofs.Knot.LiscaChessboard.Fractions
import Canon.Bridge.Proofs.Knot.LiscaChessboard.SelfLinking
import Canon.Knot.GordonLitherland.Proofs.Signature

/-!
# The chessboard lattice of a two-bridge knot

The swept surface of the half turns `± aₙ, …, ± a₁` spans the knot of the continued fraction of
`a₁, …, aₙ`.  The linking numbers of its core loops make the chain of these weights, up to one
sign, once the loops are numbered from the top and given alternating directions.

## Main results

* `Knot.SliceRibbon.Lisca.exists_spanningSurface_chainGram`
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace Knot.SliceRibbon.Lisca

namespace Chessboard

/-- The directions that make all the neighbouring linking numbers of a chain equal to `-s`. -/
def loopSign (s : ℤˣ) : ℕ → ℤˣ
  | 0 => 1
  | j + 1 => s * (-1) ^ j * loopSign s j

theorem loopSign_mul_succ (s : ℤˣ) (j : ℕ) :
    (loopSign s j : ℤ) * loopSign s (j + 1) * (-1) ^ (j + 1) = -(s : ℤ) := by
  have h : (loopSign s j : ℤ) * loopSign s j = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hp : ((-1 : ℤ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  simp only [loopSign, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    pow_succ]
  linear_combination (-(s : ℤ) * ((-1 : ℤ) ^ j * (-1) ^ j)) * h - (s : ℤ) * hp

/-- The transfer linking number of two core loops is the entry of the chain, once the loops are
numbered from the top and directed by `loopSign`. -/
theorem loopSign_mul_transfer {a : List ℤ} {s : ℤˣ} {i j : Fin a.length} (hij : i ≤ j) {m : ℤ}
    (hm : IsTransferLinkingNumber (surface a.length (chainTurns s a))
      (loopPoint a.length j.rev) (loopPoint a.length i.rev) m) :
    (loopSign s i : ℤ) * loopSign s j * m = (s : ℤ) * chainGram a i j := by
  have hi := i.2
  have hj := j.2
  have hij' : (i : ℕ) ≤ j := hij
  rcases hij'.lt_or_eq with hlt | heq
  · have hne : i ≠ j := fun h => by simp [h] at hlt
    rcases (Nat.succ_le_of_lt hlt).lt_or_eq with hfar | hnext
    · rw [transfer_coreLoop_of_lt (by simp only [Fin.val_rev]; omega) i.rev.2 hm, chainGram,
        if_neg hne, if_neg (by omega), mul_zero, mul_zero]
    · have e : (i.rev : ℕ) = (j.rev : ℕ) + 1 := by simp only [Fin.val_rev]; omega
      rw [e] at hm
      have hv := transfer_coreLoop_succ (by rw [← e]; exact i.rev.2) hm
      have hside : bandSide a.length (j.rev : ℕ) = decide (Even (i : ℕ)) := by
        rw [bandSide, show a.length - (j.rev : ℕ) = (i : ℕ) + 2 by simp only [Fin.val_rev]; omega]
        simp [Nat.even_add]
      have hm' : m = (-1) ^ ((i : ℕ) + 1) := by
        rw [hside] at hv
        rcases Nat.even_or_odd (i : ℕ) with he | he
        · rw [he.add_one.neg_one_pow]
          simp [sideValue, he] at hv
          exact_mod_cast hv
        · rw [he.add_one.neg_one_pow]
          simp [sideValue, Nat.not_even_iff_odd.2 he] at hv
          exact_mod_cast hv
      rw [hm', show (j : ℕ) = (i : ℕ) + 1 by omega, loopSign_mul_succ, chainGram, if_neg hne,
        if_pos (Or.inl (by omega))]
      ring
  · obtain rfl : i = j := Fin.ext heq
    rw [transfer_coreLoop_self i.rev.2 hm, chainGram, if_pos rfl, turns, dif_pos i.rev.2]
    have h : (loopSign s i : ℤ) * loopSign s i = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    simp only [Fin.eta, chainTurns, Fin.rev_rev]
    linear_combination (s : ℤ) * a.get i * h

/-- The chain is symmetric. -/
theorem chainGram_comm (a : List ℤ) (i j : Fin a.length) : chainGram a i j = chainGram a j i := by
  by_cases h : i = j
  · rw [h]
  · simp [chainGram, h, Ne.symm h, or_comm]

end Chessboard

open Chessboard GordonLitherland

/-- **The chessboard lattice of a two-bridge knot.**  A knot `b(p, m)` is, forgetting
orientations, the boundary of a connected surface whose Gordon–Litherland form is, up to one
sign, the chain of any continued fraction `p / q` with `q ≡ ± m` modulo `p`.

Route: the swept surface on a plat of the knot, whose core loops are a basis of its first
homology. -/
theorem exists_spanningSurface_chainGram {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {p : ℕ}
    {m : ℤ} (hp : 1 < p) (hK : K.toPeriodOneKnot.1.IsTwoBridgeOfType p m) (a : List ℤ)
    (h1 : (ncfPair a).1 = p) (h2 : (ncfPair a).2 ≡ m [ZMOD p] ∨ (ncfPair a).2 ≡ -m [ZMOD p]) :
    ∃ (K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (F : Set (EuclideanSpace ℝ (Fin 3))),
      K.UnorientedEquivalent K' ∧ K'.IsSpanningSurface F ∧ IsConnected F ∧
      ∃ (G : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F)))
        (v : Module.Basis (Fin a.length) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F))) (ε : ℤˣ),
        IsGordonLitherlandForm F G ∧
          LinearMap.BilinForm.toMatrix v G = (ε : ℤ) • chainGram a := by
  obtain ⟨s, K', hKK', hK'⟩ := exists_unorientedEquivalent_carrier_eq_edge hp hK a h1 h2
  obtain ⟨hconn, x₀, g, v, hg, hv⟩ := exists_coreLoop_basis a.length (chainTurns s a)
  have hF := isSpanningSurface_surface one_pos hK' hconn
  obtain ⟨G, -, -, hG, hsymm, -⟩ :=
    signature_eq_gordonLitherlandForm_add_half_eulerNumber_proved one_pos K' _ hF hconn
  have := hF.pathConnectedSpace hconn
  have hsmooth : ∀ k, ContDiff ℝ ∞ fun t : ℝ =>
      (coreLoop a.length (chainTurns s a) k (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) :=
      fun k => by
    simpa only [coreLoop_exp] using contDiff_loopPoint a.length k
  set w := ((v.map (baseEquiv x₀)).reindex Fin.revPerm).unitsSMul fun i => loopSign s i
  have hw : ∀ i : Fin a.length, w i = (loopSign s i : ℤ) •
      IsGordonLitherlandForm.curveClass (coreLoop a.length (chainTurns s a) i.rev) := fun i => by
    simp [w, Module.Basis.unitsSMul_apply, Units.smul_def, hv, baseEquiv_apply (hg _)]
    exact int_smul_eq_zsmul _ _ _
  have hval : ∀ i j : Fin a.length, i ≤ j → G (w j) (w i) = (s : ℤ) * chainGram a i j :=
    fun i j hij => by
    have hT := hG.2 _ _ (hsmooth j.rev) (hsmooth i.rev)
    simp only [coreLoop_exp] at hT
    rw [← loopSign_mul_transfer hij hT, hw, hw]
    simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul]
    ring
  refine ⟨K', _, hKK', hF, hconn, G, w, s, hG, ?_⟩
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  rcases le_total i j with hij | hij
  · rw [hsymm.eq, hval i j hij]
  · rw [hval j i hij, chainGram_comm]

end Knot.SliceRibbon.Lisca

end
