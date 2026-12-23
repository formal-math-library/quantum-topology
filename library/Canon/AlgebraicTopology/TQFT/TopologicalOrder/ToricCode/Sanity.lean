import Canon.AlgebraicTopology.TQFT.TopologicalOrder.ToricCode
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Majorana.Sanity
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Dimension

open SquareLattice

noncomputable section

namespace ToricCodeSanity

/-- `a b a b = 1` in `ℤˣ`. -/
theorem units_abab (a b : ℤˣ) : a * b * a * b = 1 := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    decide

/-- `a (b (a b)) = 1` in `ℤˣ`. -/
theorem units_abab' (a b : ℤˣ) : a * (b * (a * b)) = 1 := by
  rw [← mul_assoc, ← mul_assoc]; exact units_abab a b

/-- Degenerate case: on the `1 × 1` torus every plaquette variable is `1`. -/
theorem plaquetteVariable_one_one (s : Z2GaugeField (Edge 1 1)) (p : ZMod 1 × ZMod 1) :
    plaquetteVariable s p = 1 := by
  have h1 : p + (1, 0) = p := Subsingleton.elim _ _
  have h2 : p + (0, 1) = p := Subsingleton.elim _ _
  simp only [plaquetteVariable, plaquetteBoundary, h1, h2,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton]
  exact units_abab' _ _

/-- The configuration on the `3 × 3` torus with the single edge `((0, 0), 0)` flipped. -/
def oneFlip : Z2GaugeField (Edge 3 3) := Pi.mulSingle ((0, 0), 0) (-1)

/-- Flipping the bottom edge of plaquette `(0, 0)` (the top edge of `(0, 2)`) flips `w_p` there and
on no other plaquette. -/
theorem plaquetteVariable_oneFlip :
    plaquetteVariable oneFlip (0, 0) = -1 ∧ plaquetteVariable oneFlip (0, 2) = -1 ∧
      plaquetteVariable oneFlip (1, 0) = 1 ∧ plaquetteVariable oneFlip (2, 2) = 1 := by
  unfold plaquetteVariable oneFlip
  decide

/-- The all-`+1` configuration has `w_p = 1` everywhere, hence no vortices. -/
theorem not_hasVortex_one {L M : ℕ} (p : ZMod L × ZMod M) :
    ¬ HasVortex (1 : Z2GaugeField (Edge L M)) p :=
  by
  intro h
  change ((plaquetteBoundary p).map fun _ => (1 : ℤˣ)).prod = -1 at h
  rw [Multiset.prod_map_one] at h
  exact absurd h (by decide)

/-- The single flipped edge of `oneFlip` makes a vortex on `(0, 0)` but none on `(1, 0)`. -/
theorem hasVortex_oneFlip : HasVortex oneFlip (0, 0) ∧ ¬ HasVortex oneFlip (1, 0) :=
  ⟨plaquetteVariable_oneFlip.1, fun h =>
    absurd (plaquetteVariable_oneFlip.2.2.1.symm.trans h) (by decide)⟩

/-- `w_p` is multiplicative in the gauge field. -/
theorem plaquetteVariable_mul {L M : ℕ} (s t : Z2GaugeField (Edge L M)) (p : ZMod L × ZMod M) :
    plaquetteVariable (s * t) p = plaquetteVariable s p * plaquetteVariable t p := by
  unfold plaquetteVariable
  exact Multiset.prod_map_mul

/-- Characterisation (gauge invariance): every plaquette meets every star in an even number of
edges, so `A_v` does not change any `w_p`. -/
theorem plaquetteVariable_starField {L M : ℕ} (v p : ZMod L × ZMod M) :
    plaquetteVariable (starField v) p = 1 := by
  have e1 : p = v - (1, 0) ↔ p + (1, 0) = v := eq_sub_iff_add_eq
  have e2 : p = v - (0, 1) ↔ p + (0, 1) = v := eq_sub_iff_add_eq
  have e3 : p + (1, 0) = v - (0, 1) ↔ p + (1, 0) + (0, 1) = v := eq_sub_iff_add_eq
  have e4 : p + (0, 1) = v - (1, 0) ↔ p + (1, 0) + (0, 1) = v := by
    rw [eq_sub_iff_add_eq, add_right_comm]
  simp only [plaquetteVariable, plaquetteBoundary, starField,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, Pi.mul_apply, Pi.mulSingle_apply, Prod.mk.injEq, e1, e2, e3, e4,
    and_true, and_false, Fin.isValue, Fin.reduceEq, if_false, one_mul, mul_one]
  split_ifs <;> rfl

/-- Parity on a finite torus: `∏_p w_p(s) = 1`, each edge bounding two plaquettes. -/
theorem prod_plaquetteVariable {L M : ℕ} [NeZero L] [NeZero M] (s : Z2GaugeField (Edge L M)) :
    ∏ p, plaquetteVariable s p = 1 := by
  simp only [plaquetteVariable, plaquetteBoundary,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, Finset.prod_mul_distrib]
  have e1 : ∏ p : ZMod L × ZMod M, s (p + (1, 0), 1) = ∏ p, s (p, 1) :=
    Fintype.prod_equiv (Equiv.addRight (1, 0)) _ _ (fun _ => rfl)
  have e2 : ∏ p : ZMod L × ZMod M, s (p + (0, 1), 0) = ∏ p, s (p, 0) :=
    Fintype.prod_equiv (Equiv.addRight (0, 1)) _ _ (fun _ => rfl)
  rw [e1, e2]
  exact units_abab' _ _

/-- Degenerate case with normalisation: on the `1 × 1` torus all four configurations are
vortex-free, so every amplitude of the vortex-free state is `4^{-1/2} = 1/2`. -/
theorem vortexFreeState_one_one (s : Z2GaugeField (Edge 1 1)) : vortexFreeState s = 1 / 2 := by
  have hv : ∀ (t : Z2GaugeField (Edge 1 1)) p, ¬ HasVortex t p :=
    fun t p h =>
      absurd ((plaquetteVariable_one_one t p).symm.trans h) (by decide)
  have hsq : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  simp [vortexFreeState, vortexState, hv,
    Fintype.card_units_int, hsq]

/-- A configuration with a vortex has amplitude `0` in the vortex-free state. -/
theorem vortexFreeState_oneFlip : vortexFreeState oneFlip = 0 := by
  simp only [vortexFreeState, vortexState, PiLp.toLp_apply]
  rw [if_neg]
  intro hall
  simpa using (hall (0, 0)).1 hasVortex_oneFlip.1

/-- Degenerate case decided: on a finite torus there is no single-vortex state (it is `0`). -/
theorem vortexState_singleton {L M : ℕ} [NeZero L] [NeZero M] (p₀ : ZMod L × ZMod M) :
    vortexState {p₀} = 0 := by
  ext s
  simp only [vortexState, PiLp.toLp_apply, PiLp.zero_apply]
  rw [if_neg]
  intro hall
  have hw : ∀ p, plaquetteVariable s p = if p = p₀ then -1 else 1 := by
    intro p
    by_cases hp : p = p₀
    · rw [if_pos hp]; exact (hall p).2 (by simp [hp])
    · rw [if_neg hp]
      rcases Int.units_eq_one_or (plaquetteVariable s p) with h | h
      · exact h
      · exact absurd ((hall p).1 h) (by simp [hp])
  have h := prod_plaquetteVariable s
  simp only [hw, Finset.prod_ite_eq', Finset.mem_univ, if_true] at h
  exact absurd h (by decide)

/-- A configuration whose vortex set is exactly `V` has a nonzero amplitude in
`vortexState V`. -/
theorem vortexState_apply_ne_zero {L M : ℕ} [NeZero L] [NeZero M] (V : Finset (ZMod L × ZMod M))
    (s : Z2GaugeField (Edge L M)) (hs : ∀ p, HasVortex s p ↔ p ∈ V) : vortexState V s ≠ 0 := by
  simp only [vortexState, PiLp.toLp_apply, if_pos hs, ne_eq, Complex.ofReal_eq_zero,
    inv_eq_zero, Real.sqrt_eq_zero', not_le, Nat.cast_pos, Finset.card_pos]
  exact ⟨s, by simp [hs]⟩

/-- Characterisation: the star and plaquette operators commute. -/
theorem starOperator_commute_plaquetteOperator {L M : ℕ} [NeZero L] [NeZero M]
    (v p : ZMod L × ZMod M) : Commute (starOperator v) (plaquetteOperator p) := by
  show starOperator v * plaquetteOperator p = plaquetteOperator p * starOperator v
  ext σ τ
  simp only [starOperator, plaquetteOperator, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.of_apply]
  split_ifs with h
  · subst h; simp [plaquetteVariable_mul, plaquetteVariable_starField]
  · simp

/-- Degenerate case: on the `1 × 1` torus `A_v = B_p = 1`, so `H = -(J_e + J_m)`. -/
theorem toricCodeHamiltonian_one_one (Je Jm : ℝ) :
    toricCodeHamiltonian (L := 1) (M := 1) Je Jm = -(((Je + Jm : ℝ) : ℂ) • 1) := by
  have hs : ∀ v : ZMod 1 × ZMod 1, starField v = 1 := fun v => by
    have h1 : v - (1, 0) = v := Subsingleton.elim _ _
    have h2 : v - (0, 1) = v := Subsingleton.elim _ _
    rw [starField, h1, h2]
    funext e
    exact units_abab _ _
  have hA : ∀ v : ZMod 1 × ZMod 1, starOperator v = 1 := fun v => by
    ext σ τ; simp [starOperator, hs, Matrix.one_apply]
  have hB : ∀ p : ZMod 1 × ZMod 1, plaquetteOperator p = 1 := fun p => by
    simp [plaquetteOperator, plaquetteVariable_one_one]
  simp only [toricCodeHamiltonian, hA, hB]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, mul_one, one_smul,
    Complex.ofReal_add, add_smul, neg_add']

/-- `A_v` is not the identity: on the `3 × 3` torus `A_0 |1⟩ = |starField 0⟩`, so the entry of
`A_0` at `(starField 0, 1)` is `1` and its diagonal entry at `1` is `0`. -/
theorem starOperator_three_three_zero :
    starOperator (L := 3) (M := 3) 0 (starField 0) 1 = 1 ∧
      starOperator (L := 3) (M := 3) 0 1 1 = 0 := by
  have hA : (1 : Z2GaugeField (Edge 3 3)) ≠ starField 0 := by
    intro h
    have h1 := congr_fun h ((0, 0), 0)
    revert h1
    unfold starField
    decide
  simp [starOperator, hA]

/-- On the `3 × 3` torus every `A_v` has zero diagonal (each star flips its edges) and every `w_p`
of the all-`+1` configuration is `1`, so `⟨1| H |1⟩ = -9 J_m`: the `J_e` term does not enter. -/
theorem toricCodeHamiltonian_three_three_apply_one (Je Jm : ℝ) :
    toricCodeHamiltonian (L := 3) (M := 3) Je Jm 1 1 = -((9 * Jm : ℝ) : ℂ) := by
  have hA : ∀ (v : ZMod 3 × ZMod 3) (s : Z2GaugeField (Edge 3 3)), s ≠ s * starField v := by
    intro v s h
    have h1 := congr_fun (mul_eq_left.mp h.symm) (v, 0)
    clear h
    revert h1 v
    unfold starField
    decide
  have hw : ∑ p : ZMod 3 × ZMod 3, ((plaquetteVariable (1 : Z2GaugeField (Edge 3 3)) p : ℤ) : ℂ)
      = 9 := by
    have h :
        ∑ p : ZMod 3 × ZMod 3, (plaquetteVariable (1 : Z2GaugeField (Edge 3 3)) p : ℤ) = 9 := by
      unfold plaquetteVariable
      decide
    exact_mod_cast h
  simp only [toricCodeHamiltonian, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.sum_apply, starOperator, plaquetteOperator, Matrix.of_apply, Matrix.diagonal_apply_eq,
    if_neg (hA _ 1), Finset.sum_const_zero, smul_eq_mul, hw]
  push_cast; ring

/-- On the `3 × 3` torus with one flipped edge, seven plaquettes have `w_p = 1` and two have
`w_p = -1`, so `⟨s| H |s⟩ = -5 J_m`: `B_p` reads the plaquette variable. -/
theorem toricCodeHamiltonian_three_three_apply_oneFlip (Je Jm : ℝ) :
    toricCodeHamiltonian (L := 3) (M := 3) Je Jm oneFlip oneFlip = -((5 * Jm : ℝ) : ℂ) := by
  have hA : ∀ (v : ZMod 3 × ZMod 3) (s : Z2GaugeField (Edge 3 3)), s ≠ s * starField v := by
    intro v s h
    have h1 := congr_fun (mul_eq_left.mp h.symm) (v, 0)
    clear h
    revert h1 v
    unfold starField
    decide
  have hw : ∑ p : ZMod 3 × ZMod 3, ((plaquetteVariable oneFlip p : ℤ) : ℂ) = 5 := by
    have h : ∑ p : ZMod 3 × ZMod 3, (plaquetteVariable oneFlip p : ℤ) = 5 := by
      unfold plaquetteVariable oneFlip
      decide
    exact_mod_cast h
  simp only [toricCodeHamiltonian, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.sum_apply, starOperator, plaquetteOperator, Matrix.of_apply, Matrix.diagonal_apply_eq,
    if_neg (hA _ oneFlip), Finset.sum_const_zero, smul_eq_mul, hw]
  push_cast; ring

/-- `B_p` is diagonal and reads the plaquette variable: on the `3 × 3` torus with the edge
`((0, 0), 0)` flipped, its diagonal entry at that configuration is `-1` for the plaquette `(0, 0)`,
which carries a vortex, and `1` for the plaquette `(1, 0)`, which carries none. -/
theorem plaquetteOperator_mulSingle :
    plaquetteOperator (L := 3) (M := 3) (0, 0) (Pi.mulSingle ((0, 0), 0) (-1))
        (Pi.mulSingle ((0, 0), 0) (-1)) = -1 ∧
      plaquetteOperator (L := 3) (M := 3) (1, 0) (Pi.mulSingle ((0, 0), 0) (-1))
        (Pi.mulSingle ((0, 0), 0) (-1)) = 1 := by
  have h := plaquetteVariable_oneFlip
  unfold oneFlip at h
  simp only [plaquetteOperator, Matrix.diagonal_apply_eq, h.1, h.2.2.1]
  norm_num

/-- Count: the periodic `L × M` square lattice has `2 L M` edges, a horizontal and a vertical
one at each vertex; for `L = 0` or `M = 0` both sides are zero, the lattice being infinite. -/
theorem card_edge (L M : ℕ) : Nat.card (Edge L M) = 2 * (L * M) := by
  rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_zmod, Nat.card_fin, mul_comm]

/-- Count (Euler characteristic of the torus): the lattice has as many edges as vertices and
plaquettes together. -/
theorem card_edge_eq_card_vertex_add_card_plaquette (L M : ℕ) :
    Nat.card (Edge L M) = Nat.card (ZMod L × ZMod M) + Nat.card (ZMod L × ZMod M) := by
  rw [card_edge, Nat.card_prod, Nat.card_zmod, Nat.card_zmod, two_mul]

/-- Count: a set of `n` edges carries `2 ^ n` gauge fields, two values for each edge. -/
theorem card_z2GaugeField (n : ℕ) : Nat.card (Z2GaugeField (Fin n)) = 2 ^ n := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_units_int]

/-- Count: the `3 × 3` torus carries `2 ^ 18` gauge fields. -/
theorem card_z2GaugeField_edge_three_three : Nat.card (Z2GaugeField (Edge 3 3)) = 2 ^ 18 := by
  rw [Nat.card_fun, card_edge, Nat.card_eq_fintype_card, Fintype.card_units_int]

section TimeReversal

variable {J κ : Type*} [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ]
  {S : MajoranaSpinRep J κ}

/-- Characterisation: `T σ̃^α_j T⁻¹ = -σ̃^α_j` for the spin operators `σ̃^α_j = i b^α_j c_j`. -/
theorem timeReversal_map_pauli (T : S.TimeReversal) (j : J) (α : Fin 3)
    (ψ : EuclideanSpace ℂ κ) :
    T.op (Matrix.toEuclideanLin (S.pauli j α) ψ) =
      -Matrix.toEuclideanLin (S.pauli j α) (T.op ψ) := by
  simp only [MajoranaSpinRep.pauli, map_smul, LinearMap.smul_apply, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply, LinearIsometryEquiv.map_smulₛₗ, T.map_b, T.map_c, Complex.conj_I,
    neg_smul]

/-- Characterisation: `T` commutes with the gauge operators `D_j`, so it preserves the physical
subspace. -/
theorem timeReversal_map_gaugeOperator (T : S.TimeReversal) (j : J) (ψ : EuclideanSpace ℂ κ) :
    T.op (Matrix.toEuclideanLin (S.gaugeOperator j) ψ) =
      Matrix.toEuclideanLin (S.gaugeOperator j) (T.op ψ) := by
  simp only [MajoranaSpinRep.gaugeOperator, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    T.map_b, T.map_c]

end TimeReversal

/-- Complex conjugation `(Kψ)_i = conj ψ_i` of `ℓ²(κ)`, an antiunitary. -/
def conjEuclidean (κ : Type*) [Fintype κ] :
    EuclideanSpace ℂ κ ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ κ where
  toFun ψ := WithLp.toLp 2 fun i => star (ψ i)
  invFun ψ := WithLp.toLp 2 fun i => star (ψ i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  norm_map' _ := by simp [EuclideanSpace.norm_eq]

/-- Degenerate case: with no spins (Fock space `ℂ¹`) the laws are vacuous and complex conjugation
is a time reversal. -/
theorem noSpins_timeReversal_nonempty : Nonempty MajoranaSanity.noSpins.TimeReversal :=
  ⟨{ op := conjEuclidean (Fin 1), map_b := fun j => j.elim, map_c := fun j => j.elim }⟩

/-- Non-instance: bare complex conjugation is not a time reversal of one spin, since
`b^y = σʸ ⊗ 1` has non-real entries (`K b^y = -b^y K`). -/
theorem oneSpin_conj_not_timeReversal (T : MajoranaSanity.oneSpin.TimeReversal) :
    T.op ≠ conjEuclidean (Fin 4) := by
  intro hT
  have h := congr_arg (fun φ : EuclideanSpace ℂ (Fin 4) => φ 2)
    (T.map_b () 1 (EuclideanSpace.single 0 1))
  simp only [hT, MajoranaSanity.oneSpin_by] at h
  simp [conjEuclidean, MajoranaSanity.BY, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four] at h
  norm_num [Complex.ext_iff] at h

/-- The antiunitary `T = K ∘ (b^y c)` of `ℂ⁴`: `b^y c` is the real signed permutation
`ψ ↦ (ψ₃, -ψ₂, ψ₁, -ψ₀)`, commuting with the real `b^x, b^z` and anticommuting with the imaginary
`b^y, c`. -/
def oneSpinTimeReversalOp : EuclideanSpace ℂ (Fin 4) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 4) where
  toFun ψ := WithLp.toLp 2 ![star (ψ 3), -star (ψ 2), star (ψ 1), -star (ψ 0)]
  invFun ψ := WithLp.toLp 2 ![-star (ψ 3), star (ψ 2), -star (ψ 1), star (ψ 0)]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  left_inv _ := by ext i; fin_cases i <;> simp
  right_inv _ := by ext i; fin_cases i <;> simp
  norm_map' _ := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simp; ring_nf

/-- `T = K ∘ (b^y c)` is a time reversal of the one-spin representation on `ℂ⁴`. -/
def oneSpinTimeReversal : MajoranaSanity.oneSpin.TimeReversal where
  op := oneSpinTimeReversalOp
  map_b j α ψ := by
    obtain ⟨⟩ := j
    fin_cases α <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, MajoranaSanity.oneSpin_bx,
        MajoranaSanity.oneSpin_by, MajoranaSanity.oneSpin_bz] <;>
      ext i <;> fin_cases i <;>
      simp [oneSpinTimeReversalOp, MajoranaSanity.BX, MajoranaSanity.BY, MajoranaSanity.BZ,
        Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      ring
  map_c j ψ := by
    obtain ⟨⟩ := j
    rw [MajoranaSanity.oneSpin_c]
    ext i; fin_cases i <;>
      simp [oneSpinTimeReversalOp, MajoranaSanity.CC, Matrix.toEuclideanLin, Matrix.mulVec,
        dotProduct, Fin.sum_univ_four] <;>
      ring

/-- Test (non-vacuity): the one-spin representation has a time reversal. -/
theorem oneSpin_timeReversal_nonempty : Nonempty MajoranaSanity.oneSpin.TimeReversal :=
  ⟨oneSpinTimeReversal⟩

namespace TwoSpins

open Complex MajoranaSanity
open scoped Matrix Kronecker

theorem star_kronecker {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) : star (A ⊗ₖ B) = star A ⊗ₖ star B := by
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]

theorem sub_kronecker {m n : Type*} (A A' : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A - A') ⊗ₖ B = A ⊗ₖ B - A' ⊗ₖ B := by
  ext i j; simp [sub_mul]

theorem kronecker_sub {m n : Type*} (A : Matrix m m ℂ) (B B' : Matrix n n ℂ) :
    A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' := by
  ext i j; simp [mul_sub]

/-- Entrywise conjugation distributes over the Kronecker product. -/
theorem map_conj_kronecker {m n : Type*} (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₖ B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) ⊗ₖ B.map (starRingEnd ℂ) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [Matrix.kronecker_apply]

/-- `((A ⊗ B) w)_(i,j) = ∑_k A_ik ∑_l B_jl w_(k,l)`: the Kronecker product acts factor by
factor. -/
theorem kronecker_mulVec_apply {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m m ℂ)
    (B : Matrix n n ℂ) (w : m × n → ℂ) (i : m) (j : n) :
    ((A ⊗ₖ B) *ᵥ w) (i, j) = (A *ᵥ fun k => (B *ᵥ fun l => w (k, l)) j) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Finset.mul_sum, mul_assoc]

/-- Conjugating `M v` coordinatewise is `conj M` applied to the conjugate of `v`. -/
theorem conj_mulVec {κ : Type*} [Fintype κ] (M : Matrix κ κ ℂ) (v : κ → ℂ) :
    (fun p => star ((M *ᵥ v) p)) = M.map (starRingEnd ℂ) *ᵥ fun p => star (v p) := by
  funext p
  exact RingHom.map_mulVec (starRingEnd ℂ) M v p

/-- The fermion parity `(-1)^(n₀+n₁) = diag(1, -1, -1, 1)` of the two modes on `ℂ⁴`. -/
def PP : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]

/-- The two Jordan–Wigner modes `a₀ = aX`, `a₁ = aZ` of one spin. -/
def mode : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ := ![aX, aZ]

theorem mode_zero : mode 0 = aX := rfl
theorem mode_one : mode 1 = aZ := rfl

theorem PP_star : star PP = PP := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp only [Matrix.star_apply]; simp [PP])
theorem PP_sq : PP * PP = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [PP])

theorem aX_PP : aX * PP + PP * aX = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply]
     simp [aX, PP])
theorem aZ_PP : aZ * PP + PP * aZ = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply]
     simp [aZ, PP])
theorem PP_star_aX : PP * star aX + star aX * PP = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply,
      Matrix.star_apply]
     simp [aX, PP])
theorem PP_star_aZ : PP * star aZ + star aZ * PP = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply,
      Matrix.star_apply]
     simp [aZ, PP])

theorem mode_PP (k : Fin 2) : mode k * PP + PP * mode k = 0 := by
  fin_cases k <;> simp [mode, aX_PP, aZ_PP]
theorem PP_star_mode (k : Fin 2) : PP * star (mode k) + star (mode k) * PP = 0 := by
  fin_cases k <;> simp [mode, PP_star_aX, PP_star_aZ]
theorem mode_anticomm (k l : Fin 2) : mode k * mode l + mode l * mode k = 0 := by
  fin_cases k <;> fin_cases l <;> simp [mode, aX_aX, aZ_aZ, aX_aZ, aZ_aX]
theorem mode_anticomm_star (k l : Fin 2) :
    mode k * star (mode l) + star (mode l) * mode k = if k = l then 1 else 0 := by
  fin_cases k <;> fin_cases l <;> simp [mode, aX_star_aX, aZ_star_aZ, aX_star_aZ, aZ_star_aX]

/-- The four modes of two spins on `ℂ⁴ ⊗ ℂ⁴`: `a_(0,k) = a_k ⊗ 1` and `a_(1,k) = P ⊗ a_k`. -/
def modeTwo (p : Fin 2 × Fin 2) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  ![mode p.2 ⊗ₖ 1, PP ⊗ₖ mode p.2] p.1

theorem modeTwo_zero (k : Fin 2) : modeTwo (0, k) = mode k ⊗ₖ 1 := by simp [modeTwo]
theorem modeTwo_one (k : Fin 2) : modeTwo (1, k) = PP ⊗ₖ mode k := by simp [modeTwo]

theorem h00 (k l : Fin 2) :
    (mode k ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * (mode l ⊗ₖ 1) +
      (mode l ⊗ₖ 1) * (mode k ⊗ₖ 1) = 0 := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.add_kronecker,
    mode_anticomm, Matrix.zero_kronecker]
theorem h01 (k l : Fin 2) :
    (mode k ⊗ₖ 1) * (PP ⊗ₖ mode l) + (PP ⊗ₖ mode l) * (mode k ⊗ₖ 1) = 0 := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
    ← Matrix.add_kronecker, mode_PP, Matrix.zero_kronecker]
theorem h10 (k l : Fin 2) :
    (PP ⊗ₖ mode k) * (mode l ⊗ₖ 1) + (mode l ⊗ₖ 1) * (PP ⊗ₖ mode k) = 0 := by
  rw [add_comm, h01]
theorem h11 (k l : Fin 2) :
    (PP ⊗ₖ mode k) * (PP ⊗ₖ mode l) + (PP ⊗ₖ mode l) * (PP ⊗ₖ mode k) = 0 := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, PP_sq, ← Matrix.kronecker_add,
    mode_anticomm, Matrix.kronecker_zero]

theorem s00 (k l : Fin 2) :
    (mode k ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * star (mode l ⊗ₖ 1) +
      star (mode l ⊗ₖ 1) * (mode k ⊗ₖ 1) = if k = l then 1 else 0 := by
  rw [star_kronecker, star_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one,
    ← Matrix.add_kronecker, mode_anticomm_star]
  split_ifs
  · exact Matrix.one_kronecker_one
  · exact Matrix.zero_kronecker _
theorem s01 (k l : Fin 2) :
    (mode k ⊗ₖ 1) * star (PP ⊗ₖ mode l) + star (PP ⊗ₖ mode l) * (mode k ⊗ₖ 1) = 0 := by
  rw [star_kronecker, PP_star, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul,
    mul_one, ← Matrix.add_kronecker, mode_PP, Matrix.zero_kronecker]
theorem s10 (k l : Fin 2) :
    (PP ⊗ₖ mode k) * star (mode l ⊗ₖ 1) + star (mode l ⊗ₖ 1) * (PP ⊗ₖ mode k) = 0 := by
  rw [star_kronecker, star_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one,
    one_mul, ← Matrix.add_kronecker, PP_star_mode, Matrix.zero_kronecker]
theorem s11 (k l : Fin 2) :
    (PP ⊗ₖ mode k) * star (PP ⊗ₖ mode l) + star (PP ⊗ₖ mode l) * (PP ⊗ₖ mode k) =
      if k = l then 1 else 0 := by
  rw [star_kronecker, PP_star, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, PP_sq,
    ← Matrix.kronecker_add, mode_anticomm_star]
  split_ifs
  · exact Matrix.one_kronecker_one
  · exact Matrix.kronecker_zero _

/-- Two spins `J = Fin 2` in their Majorana representation on the `16`-dimensional Fock space
`ℂ⁴ ⊗ ℂ⁴` of their four fermionic modes (Jordan–Wigner across the two spins).
See more: Kitaev, Anyons in an exactly solved model and beyond, §2.1, unnumbered (eq. 11), p. 12. -/
def twoSpins : MajoranaSpinRep (Fin 2) (Fin 4 × Fin 4) where
  modes :=
    { a := modeTwo
      anticomm := by
        rintro ⟨j, k⟩ ⟨j', k'⟩
        fin_cases j <;> fin_cases j' <;> simp [modeTwo, h00, h01, h10, h11]
      anticomm_star := by
        rintro ⟨j, k⟩ ⟨j', k'⟩
        fin_cases j <;> fin_cases j' <;> simp [modeTwo, s00, s01, s10, s11] }
  card_eq := by simp

theorem aX_add_star : aX + star aX = BX := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.star_apply]; simp [aX, BX])
theorem aX_sub_star : (-I) • (aX - star aX) = BY := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.star_apply]; simp [aX, BY])
theorem aZ_add_star : aZ + star aZ = BZ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.star_apply]; simp [aZ, BZ])
theorem aZ_sub_star : (-I) • (aZ - star aZ) = CC := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.star_apply]; simp [aZ, CC])

theorem twoSpins_b_zero_x : twoSpins.b 0 0 = BX ⊗ₖ 1 := by
  change modeTwo (0, 0) + star (modeTwo (0, 0)) = BX ⊗ₖ 1
  rw [modeTwo_zero, star_kronecker, star_one, ← Matrix.add_kronecker, mode_zero, aX_add_star]
theorem twoSpins_b_zero_y : twoSpins.b 0 1 = BY ⊗ₖ 1 := by
  change (-I) • (modeTwo (0, 0) - star (modeTwo (0, 0))) = BY ⊗ₖ 1
  rw [modeTwo_zero, star_kronecker, star_one, ← sub_kronecker, ← Matrix.smul_kronecker,
    mode_zero, aX_sub_star]
theorem twoSpins_b_zero_z : twoSpins.b 0 2 = BZ ⊗ₖ 1 := by
  change modeTwo (0, 1) + star (modeTwo (0, 1)) = BZ ⊗ₖ 1
  rw [modeTwo_zero, star_kronecker, star_one, ← Matrix.add_kronecker, mode_one, aZ_add_star]
theorem twoSpins_c_zero : twoSpins.c 0 = CC ⊗ₖ 1 := by
  change (-I) • (modeTwo (0, 1) - star (modeTwo (0, 1))) = CC ⊗ₖ 1
  rw [modeTwo_zero, star_kronecker, star_one, ← sub_kronecker, ← Matrix.smul_kronecker,
    mode_one, aZ_sub_star]

theorem twoSpins_b_one_x : twoSpins.b 1 0 = PP ⊗ₖ BX := by
  change modeTwo (1, 0) + star (modeTwo (1, 0)) = PP ⊗ₖ BX
  rw [modeTwo_one, star_kronecker, PP_star, ← Matrix.kronecker_add, mode_zero, aX_add_star]
theorem twoSpins_b_one_y : twoSpins.b 1 1 = PP ⊗ₖ BY := by
  change (-I) • (modeTwo (1, 0) - star (modeTwo (1, 0))) = PP ⊗ₖ BY
  rw [modeTwo_one, star_kronecker, PP_star, ← kronecker_sub, ← Matrix.kronecker_smul,
    mode_zero, aX_sub_star]
theorem twoSpins_b_one_z : twoSpins.b 1 2 = PP ⊗ₖ BZ := by
  change modeTwo (1, 1) + star (modeTwo (1, 1)) = PP ⊗ₖ BZ
  rw [modeTwo_one, star_kronecker, PP_star, ← Matrix.kronecker_add, mode_one, aZ_add_star]
theorem twoSpins_c_one : twoSpins.c 1 = PP ⊗ₖ CC := by
  change (-I) • (modeTwo (1, 1) - star (modeTwo (1, 1))) = PP ⊗ₖ CC
  rw [modeTwo_one, star_kronecker, PP_star, ← kronecker_sub, ← Matrix.kronecker_smul,
    mode_one, aZ_sub_star]

/-- `Q = b^y c`: the real signed permutation `(ψ₀, ψ₁, ψ₂, ψ₃) ↦ (ψ₃, -ψ₂, ψ₁, -ψ₀)` of
`ℂ⁴`. -/
def QQ : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0]

/-- The permutation `i ↦ 3 - i` of the coordinates underlying `Q`. -/
def perm4 : Fin 4 → Fin 4 := ![3, 2, 1, 0]

/-- The signs `(1, -1, 1, -1)` of `Q`. -/
def sign4 : Fin 4 → ℂ := ![1, -1, 1, -1]

theorem QQ_mulVec (v : Fin 4 → ℂ) (i : Fin 4) : (QQ *ᵥ v) i = sign4 i * v (perm4 i) := by
  fin_cases i <;> simp [QQ, sign4, perm4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- `Q` commutes with the real matrix `b^x`. -/
theorem QQ_conj_BX : QQ * BX.map (starRingEnd ℂ) = BX * QQ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply]; simp [QQ, BX])
/-- `Q` anticommutes with the imaginary matrix `b^y`, so it commutes with its conjugate. -/
theorem QQ_conj_BY : QQ * BY.map (starRingEnd ℂ) = BY * QQ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply]; simp [QQ, BY])
/-- `Q` commutes with the real matrix `b^z`. -/
theorem QQ_conj_BZ : QQ * BZ.map (starRingEnd ℂ) = BZ * QQ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply]; simp [QQ, BZ])
/-- `Q` anticommutes with the imaginary matrix `c`, so it commutes with its conjugate. -/
theorem QQ_conj_CC : QQ * CC.map (starRingEnd ℂ) = CC * QQ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply]; simp [QQ, CC])
/-- `Q` commutes with the real parity `P`. -/
theorem QQ_conj_PP : QQ * PP.map (starRingEnd ℂ) = PP * QQ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply]; simp [QQ, PP])
theorem QQ_conj_one : QQ * (1 : Matrix (Fin 4) (Fin 4) ℂ).map (starRingEnd ℂ) = 1 * QQ := by
  rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one]

/-- `Q ⊗ Q` commutes with the conjugate of `A ⊗ B` whenever `Q` does so with those of `A`,
`B`. -/
theorem kron_conj_comm {A B : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : QQ * A.map (starRingEnd ℂ) = A * QQ) (hB : QQ * B.map (starRingEnd ℂ) = B * QQ) :
    (QQ ⊗ₖ QQ) * (A ⊗ₖ B).map (starRingEnd ℂ) = (A ⊗ₖ B) * (QQ ⊗ₖ QQ) := by
  rw [map_conj_kronecker, ← Matrix.mul_kronecker_mul, hA, hB, Matrix.mul_kronecker_mul]

/-- The coordinate permutation of `Q ⊗ Q`. -/
def perm16 (p : Fin 4 × Fin 4) : Fin 4 × Fin 4 := (perm4 p.1, perm4 p.2)

/-- The signs of `Q ⊗ Q`. -/
def sign16 (p : Fin 4 × Fin 4) : ℂ := sign4 p.1 * sign4 p.2

theorem perm16_perm16 : ∀ p, perm16 (perm16 p) = p := by decide

/-- The coordinate permutation of `Q ⊗ Q`, as an involutive permutation. -/
def perm16Equiv : Equiv.Perm (Fin 4 × Fin 4) := Function.Involutive.toPerm perm16 perm16_perm16

theorem norm_sign16 (p : Fin 4 × Fin 4) : ‖sign16 p‖ = 1 := by
  obtain ⟨i, j⟩ := p
  fin_cases i <;> fin_cases j <;> simp [sign16, sign4]

theorem sign16_star_sign16 (p : Fin 4 × Fin 4) : sign16 p * star (sign16 (perm16 p)) = 1 := by
  obtain ⟨i, j⟩ := p
  fin_cases i <;> fin_cases j <;> simp [sign16, sign4, perm16, perm4]

theorem sign16_star_cancel (p : Fin 4 × Fin 4) (x : ℂ) :
    sign16 p * star (sign16 (perm16 p) * star x) = x := by
  rw [star_mul', star_star]
  linear_combination x * sign16_star_sign16 p

theorem kron_QQ_mulVec (w : Fin 4 × Fin 4 → ℂ) (p : Fin 4 × Fin 4) :
    ((QQ ⊗ₖ QQ) *ᵥ w) p = sign16 p * w (perm16 p) := by
  obtain ⟨i, j⟩ := p
  rw [kronecker_mulVec_apply, QQ_mulVec, QQ_mulVec]
  simp only [sign16, perm16, mul_assoc]

/-- `T ψ = (Q ⊗ Q) (conj ψ)`: complex conjugation followed by the real signed permutation. -/
def tFun (ψ : EuclideanSpace ℂ (Fin 4 × Fin 4)) : EuclideanSpace ℂ (Fin 4 × Fin 4) :=
  WithLp.toLp 2 ((QQ ⊗ₖ QQ) *ᵥ fun p => star (ψ p))

theorem tFun_apply (ψ : EuclideanSpace ℂ (Fin 4 × Fin 4)) (p : Fin 4 × Fin 4) :
    tFun ψ p = sign16 p * star (ψ (perm16 p)) := by
  simp only [tFun, PiLp.toLp_apply, kron_QQ_mulVec]

/-- `T` intertwines `M` with itself as soon as `(Q ⊗ Q) conj M = M (Q ⊗ Q)`. -/
theorem tFun_toEuclideanLin {g : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ}
    (hg : (QQ ⊗ₖ QQ) * g.map (starRingEnd ℂ) = g * (QQ ⊗ₖ QQ))
    (ψ : EuclideanSpace ℂ (Fin 4 × Fin 4)) :
    tFun (Matrix.toEuclideanLin g ψ) = Matrix.toEuclideanLin g (tFun ψ) := by
  simp only [tFun, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, PiLp.toLp_apply]
  rw [conj_mulVec, Matrix.mulVec_mulVec _ (QQ ⊗ₖ QQ) (g.map (starRingEnd ℂ)), hg,
    ← Matrix.mulVec_mulVec]

/-- The antiunitary `T = K ∘ (Q ⊗ Q)` of `ℂ⁴ ⊗ ℂ⁴`, an involution. -/
def tOp : EuclideanSpace ℂ (Fin 4 × Fin 4) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 4 × Fin 4) where
  toFun := tFun
  invFun := tFun
  map_add' ψ φ := by
    ext p; simp only [tFun_apply, PiLp.add_apply, star_add, mul_add]
  map_smul' c ψ := by
    ext p
    simp only [tFun_apply, PiLp.smul_apply, smul_eq_mul, star_mul', starRingEnd_apply]
    ring
  left_inv ψ := by
    ext p; rw [tFun_apply, tFun_apply, perm16_perm16, sign16_star_cancel]
  right_inv ψ := by
    ext p; rw [tFun_apply, tFun_apply, perm16_perm16, sign16_star_cancel]
  norm_map' ψ := by
    show ‖tFun ψ‖ = ‖ψ‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [tFun_apply, norm_mul, norm_star, norm_sign16, one_mul]
    exact Fintype.sum_equiv perm16Equiv _ _ fun p => rfl

theorem tOp_apply (ψ : EuclideanSpace ℂ (Fin 4 × Fin 4)) : tOp ψ = tFun ψ := rfl

theorem tOp_toEuclideanLin {g : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ}
    (hg : (QQ ⊗ₖ QQ) * g.map (starRingEnd ℂ) = g * (QQ ⊗ₖ QQ))
    (ψ : EuclideanSpace ℂ (Fin 4 × Fin 4)) :
    tOp (Matrix.toEuclideanLin g ψ) = Matrix.toEuclideanLin g (tOp ψ) := by
  rw [tOp_apply, tOp_apply]
  exact tFun_toEuclideanLin hg ψ

/-- `Q ⊗ Q` commutes with the conjugate of each `b^α_j` (one case per Majorana operator; the
real ones `b^x, b^z` commute with `Q`, the imaginary `b^y` anticommutes, `P` commutes). -/
theorem kron_conj_b (j : Fin 2) (α : Fin 3) :
    (QQ ⊗ₖ QQ) * (twoSpins.b j α).map (starRingEnd ℂ) = twoSpins.b j α * (QQ ⊗ₖ QQ) := by
  fin_cases j <;> fin_cases α <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, twoSpins_b_zero_x,
      twoSpins_b_zero_y, twoSpins_b_zero_z, twoSpins_b_one_x, twoSpins_b_one_y, twoSpins_b_one_z]
  · exact kron_conj_comm QQ_conj_BX QQ_conj_one
  · exact kron_conj_comm QQ_conj_BY QQ_conj_one
  · exact kron_conj_comm QQ_conj_BZ QQ_conj_one
  · exact kron_conj_comm QQ_conj_PP QQ_conj_BX
  · exact kron_conj_comm QQ_conj_PP QQ_conj_BY
  · exact kron_conj_comm QQ_conj_PP QQ_conj_BZ

/-- `Q ⊗ Q` commutes with the conjugate of each `c_j`. -/
theorem kron_conj_c (j : Fin 2) :
    (QQ ⊗ₖ QQ) * (twoSpins.c j).map (starRingEnd ℂ) = twoSpins.c j * (QQ ⊗ₖ QQ) := by
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, twoSpins_c_zero, twoSpins_c_one]
  · exact kron_conj_comm QQ_conj_CC QQ_conj_one
  · exact kron_conj_comm QQ_conj_PP QQ_conj_CC

/-- The time-reversal operator `T = K ∘ (Q ⊗ Q)` of two spins `J = Fin 2` in their Majorana
representation on `ℂ⁴ ⊗ ℂ⁴`: `T b^α_j T⁻¹ = b^α_j` and `T c_j T⁻¹ = c_j` for both spins `j`,
because `Q` commutes with the real Majorana matrices and anticommutes with the imaginary ones,
which complex conjugation negates.
See more: Kitaev, Anyons in an exactly solved model and beyond, §2.3, unnumbered (eq. 17), p. 14.
Catalogue: qt-def-time-reversal-symmetry-operator. -/
def twoSpinsTimeReversal_prepWitness : twoSpins.TimeReversal where
  op := tOp
  map_b j α ψ := tOp_toEuclideanLin (kron_conj_b j α) ψ
  map_c j ψ := tOp_toEuclideanLin (kron_conj_c j) ψ

/-- Kitaev's eq. (17) in this model: `T σ̃^α_j T⁻¹ = -σ̃^α_j` for both spins. -/
theorem twoSpinsTimeReversal_prepWitness_map_pauli (j : Fin 2) (α : Fin 3)
    (ψ : EuclideanSpace ℂ (Fin 4 × Fin 4)) :
    twoSpinsTimeReversal_prepWitness.op (Matrix.toEuclideanLin (twoSpins.pauli j α) ψ) =
      -Matrix.toEuclideanLin (twoSpins.pauli j α) (twoSpinsTimeReversal_prepWitness.op ψ) :=
  timeReversal_map_pauli twoSpinsTimeReversal_prepWitness j α ψ

/-- `T` is not bare complex conjugation: it moves the basis vector `|0,0⟩` to `-|3,3⟩`. -/
theorem twoSpinsTimeReversal_prepWitness_op_single_ne :
    twoSpinsTimeReversal_prepWitness.op (EuclideanSpace.single (0, 0) 1) ≠
      EuclideanSpace.single (0, 0) 1 := by
  intro h
  have h0 := congr_arg (fun φ : EuclideanSpace ℂ (Fin 4 × Fin 4) => φ (0, 0)) h
  simp only [twoSpinsTimeReversal_prepWitness, tOp_apply, tFun_apply] at h0
  simp [perm16, perm4, sign16, sign4, PiLp.single_apply] at h0

end TwoSpins

/-- The character of `B_2 = ⟨σ_1⟩` sending `σ_1` to `θ`. -/
def twoStrandChar {G : Type*} [Group G] (θ : G) : BraidGroup 2 →* G :=
  PresentedGroup.toGroup (f := fun _ => θ) (by
    rintro _ ⟨⟨i, i'⟩, rfl⟩
    obtain rfl : i = i' := Fin.ext (by have := i.isLt; have := i'.isLt; omega)
    simp [CoxeterMatrix.braidRelation])

/-- `twoStrandChar θ σ_1 = θ`. -/
theorem twoStrandChar_sigma {G : Type*} [Group G] (θ : G) (i : Fin (2 - 1)) :
    twoStrandChar θ (BraidGroup.sigma i) = θ :=
  PresentedGroup.toGroup.of _

/-- The one-dimensional statistics of two particles on `ℂ` with exchange `σ_1 ↦ χ θ`. -/
def twoStrandScalar {G : Type*} [Group G] (χ : G →* ℂ) (θ : G) : BraidStatistics 2 ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ).toRingHom.toMonoidHom.comp (χ.comp (twoStrandChar θ))

/-- The exchange acts by `χ θ`. -/
theorem twoStrandScalar_sigma {G : Type*} [Group G] (χ : G →* ℂ) (θ : G) (i : Fin (2 - 1))
    (x : ℂ) : twoStrandScalar χ θ (BraidGroup.sigma i) x = χ θ * x := by
  show χ (twoStrandChar θ (BraidGroup.sigma i)) • x = χ θ * x
  rw [twoStrandChar_sigma, smul_eq_mul]

/-- Braid, not permutation, statistics: two particles can have an exchange whose square is not
`1` (semions, `σ_1 ↦ i`). -/
theorem exists_braidStatistics_sq_ne_one :
    ∃ ρ : BraidStatistics 2 ℂ,
      ρ (BraidGroup.sigma ⟨0, by decide⟩ * BraidGroup.sigma ⟨0, by decide⟩) ≠ 1 := by
  refine ⟨twoStrandScalar (Units.coeHom ℂ) (Units.mk0 Complex.I Complex.I_ne_zero), fun h => ?_⟩
  have h1 := LinearMap.congr_fun h 1
  rw [map_mul, Module.End.mul_apply, twoStrandScalar_sigma, twoStrandScalar_sigma] at h1
  norm_num at h1

/-- Degenerate case: `B_1` is trivial, so the statistics of a single particle is trivial. -/
theorem braidStatistics_one {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : BraidStatistics 1 V)
    (g : BraidGroup 1) : ρ g = 1 := by
  have hg : g ∈ (⊤ : Subgroup (PresentedGroup (CoxeterMatrix.A (1 - 1)).braidRelationsSet)) :=
    Subgroup.mem_top _
  rw [← PresentedGroup.closure_range_of,
    Set.range_eq_empty_iff.2 ⟨fun i => by have := i.isLt; omega⟩, Subgroup.closure_empty] at hg
  rw [Subgroup.mem_bot.mp hg, map_one]

/-- Phases give abelian statistics. -/
theorem twoStrandScalar_circle_isAbelian (θ : Circle) :
    BraidStatistics.IsAbelian (twoStrandScalar Circle.coeHom θ) :=
  ⟨Module.finrank_self ℂ, fun g =>
    ⟨(twoStrandChar θ g : ℂ), Circle.norm_coe _, LinearMap.ext fun _ => rfl⟩⟩

/-- The Laughlin `ν = 1/3` quasiparticle, exchange phase `e^{iπ/3}`, is an abelian anyon. -/
theorem laughlin_isAbelian :
    BraidStatistics.IsAbelian (twoStrandScalar Circle.coeHom (Circle.exp (Real.pi / 3))) ∧
      ∀ x, twoStrandScalar Circle.coeHom (Circle.exp (Real.pi / 3))
        (BraidGroup.sigma ⟨0, by decide⟩) x = Complex.exp (↑(Real.pi / 3) * Complex.I) * x :=
  ⟨twoStrandScalar_circle_isAbelian _, fun x => twoStrandScalar_sigma _ _ _ x⟩

/-- Bosons (trivial statistics on `ℂ`) are abelian anyons. -/
theorem boson_isAbelian :
    BraidStatistics.IsAbelian (Representation.trivial (k := ℂ) (G := BraidGroup 2) (V := ℂ)) :=
  ⟨Module.finrank_self ℂ, fun _ => ⟨1, by simp, by ext; simp⟩⟩

/-- Non-instance: an exchange `σ_1 ↦ 2` is not a phase. -/
theorem two_not_isAbelian :
    ¬ BraidStatistics.IsAbelian
      (twoStrandScalar (Units.coeHom ℂ) (Units.mk0 (2 : ℂ) two_ne_zero)) := by
  rintro ⟨-, h⟩
  obtain ⟨z, hz, hρ⟩ := h (BraidGroup.sigma ⟨0, by decide⟩)
  have h1 := LinearMap.congr_fun hρ 1
  rw [twoStrandScalar_sigma] at h1
  simp only [Units.coeHom_apply, Units.val_mk0, mul_one, LinearMap.smul_apply, LinearMap.id_apply,
    smul_eq_mul] at h1
  rw [← h1] at hz
  norm_num at hz

/-- Non-instance: trivial statistics on `ℂ²` is not one-dimensional. -/
theorem trivial_two_not_isAbelian :
    ¬ BraidStatistics.IsAbelian
      (Representation.trivial (k := ℂ) (G := BraidGroup 2) (V := Fin 2 → ℂ)) := by
  rintro ⟨h, -⟩
  simp at h

open CategoryTheory Limits in
/-- Agreement of the alias `CategoryTheory.SimpleClass` with the source's superselection sector, a
class of (simple) excitations that can be transformed into one another: two simple objects `X`,
`Y` give the same sector in `SimpleClass C` exactly when some invertible morphism `X ⟶ Y`
transforms one into the other.
Catalogue: qt-def-superselection-sector. -/
theorem simpleClass_eq_iff_exists_isIso {C : Type*} [Category C] [HasZeroMorphisms C]
    {X Y : C} [hX : Simple X] [hY : Simple Y] :
    (⟨Quotient.mk _ X, Simple.of_iso (Quotient.mk_out (s := isIsomorphicSetoid C) X).some⟩ :
        SimpleClass C) =
      ⟨Quotient.mk _ Y, Simple.of_iso (Quotient.mk_out (s := isIsomorphicSetoid C) Y).some⟩ ↔
      ∃ f : X ⟶ Y, IsIso f := by
  rw [Subtype.mk.injEq, Quotient.eq]
  constructor
  · rintro ⟨e⟩
    exact ⟨e.hom, inferInstance⟩
  · rintro ⟨f, hf⟩
    exact ⟨asIso f⟩

open CategoryTheory Limits in
/-- Agreement of the alias `CategoryTheory.SimpleClass` with the source's superselection sector,
stated on the sectors themselves: two sectors `a b : SimpleClass C` coincide exactly when their
representative simple objects can be transformed into one another by an invertible morphism.
Catalogue: qt-def-superselection-sector. -/
theorem simpleClass_eq_iff_exists_isIso_out {C : Type*} [Category C] [HasZeroMorphisms C]
    (a b : SimpleClass C) :
    a = b ↔ ∃ f : a.1.out ⟶ b.1.out, IsIso f := by
  constructor
  · rintro rfl
    exact ⟨𝟙 _, inferInstance⟩
  · rintro ⟨f, hf⟩
    apply Subtype.ext
    rw [← Quotient.out_eq a.1, ← Quotient.out_eq b.1, Quotient.eq]
    exact ⟨asIso f⟩

section StarPlaquette

open Matrix

section Pauli

variable {L M : ℕ} [NeZero L] [NeZero M]

/-- The Pauli operator `σˣ_j` of the edge `j` on the configuration basis: its entry at
`(σ, τ)` is `1` if `σ` is `τ` with the sign of `j` reversed, and `0` otherwise. -/
def pauliX (j : Edge L M) : Matrix (Z2GaugeField (Edge L M)) (Z2GaugeField (Edge L M)) ℂ :=
  Matrix.of fun σ τ => if σ = τ * Pi.mulSingle j (-1) then 1 else 0

/-- The Pauli operator `σᶻ_j` of the edge `j` on the configuration basis: diagonal, with
entry `s_j` at the configuration `s`. -/
def pauliZ (j : Edge L M) : Matrix (Z2GaugeField (Edge L M)) (Z2GaugeField (Edge L M)) ℂ :=
  Matrix.diagonal fun s => ((s j : ℤ) : ℂ)

/-- Every `ℤ/2` gauge field is its own inverse. -/
theorem gaugeField_mul_self {E : Type*} (f : Z2GaugeField E) : f * f = 1 :=
  funext fun e => Int.units_mul_self (f e)

/-- The product of two sign-flip matrices is the sign-flip matrix of the product. -/
theorem flip_mul_flip (f g : Z2GaugeField (Edge L M)) :
    (Matrix.of fun σ τ : Z2GaugeField (Edge L M) => if σ = τ * f then (1 : ℂ) else 0) *
        (Matrix.of fun σ τ : Z2GaugeField (Edge L M) => if σ = τ * g then (1 : ℂ) else 0) =
      Matrix.of fun σ τ : Z2GaugeField (Edge L M) => if σ = τ * (f * g) then (1 : ℂ) else 0 := by
  ext σ τ
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ * g)]
  · simp only [Matrix.of_apply, if_true, mul_one]
    rw [mul_assoc, mul_comm g f]
  · intro ρ _ hρ
    simp only [Matrix.of_apply, if_neg hρ, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A sign-flip matrix acts on a vector by flipping the argument. -/
theorem flip_mulVec (f : Z2GaugeField (Edge L M)) (ψ : Z2GaugeField (Edge L M) → ℂ)
    (σ : Z2GaugeField (Edge L M)) :
    ((Matrix.of fun σ τ : Z2GaugeField (Edge L M) => if σ = τ * f then (1 : ℂ) else 0) *ᵥ ψ) σ =
      ψ (σ * f) := by
  change ∑ τ, (if σ = τ * f then (1 : ℂ) else 0) * ψ τ = _
  rw [Finset.sum_eq_single (σ * f)]
  · rw [if_pos (by rw [mul_assoc, gaugeField_mul_self, mul_one]), one_mul]
  · intro ρ _ hρ
    rw [if_neg, zero_mul]
    rintro rfl
    exact hρ (by rw [mul_assoc, gaugeField_mul_self, mul_one])
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `σˣ_j |s⟩ = |s'⟩`, where `s'` is `s` with the sign of `s_j` reversed. -/
theorem pauliX_mulVec_single (j : Edge L M) (s : Z2GaugeField (Edge L M)) :
    pauliX j *ᵥ Pi.single s 1 = Pi.single (s * Pi.mulSingle j (-1)) 1 := by
  funext σ
  rw [pauliX, flip_mulVec, Pi.single_apply, Pi.single_apply]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · rw [← h, mul_assoc, gaugeField_mul_self, mul_one]
  · rw [h, mul_assoc, gaugeField_mul_self, mul_one]

/-- `σᶻ_j |s⟩ = s_j |s⟩`. -/
theorem pauliZ_mulVec_single (j : Edge L M) (s : Z2GaugeField (Edge L M)) :
    pauliZ j *ᵥ Pi.single s 1 = ((s j : ℤ) : ℂ) • Pi.single s 1 := by
  funext σ
  rw [pauliZ, Matrix.mulVec_diagonal, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs with h
  · rw [h]
  · rw [mul_zero, mul_zero]

/-- The source's formula `A_v = ∏_{j ∈ star(v)} σˣ_j`: the star operator is the product of the
Pauli operators `σˣ` of the four edge slots at `v`, two leaving `v` and two arriving at it. -/
theorem starOperator_eq_pauliX (v : ZMod L × ZMod M) :
    starOperator v =
      pauliX (v, 0) * pauliX (v, 1) * pauliX (v - (1, 0), 0) * pauliX (v - (0, 1), 1) := by
  simp only [pauliX, flip_mul_flip]
  rfl

/-- The source's formula `B_p = ∏_{j ∈ boundary(p)} σᶻ_j`: the plaquette operator is the product
of the Pauli operators `σᶻ` of the four edges around `p`. -/
theorem plaquetteOperator_eq_pauliZ (p : ZMod L × ZMod M) :
    plaquetteOperator p =
      pauliZ (p, 0) * pauliZ (p + (1, 0), 1) * pauliZ (p + (0, 1), 0) * pauliZ (p, 1) := by
  simp only [pauliZ, Matrix.diagonal_mul_diagonal, plaquetteOperator]
  congr 1
  funext s
  simp only [plaquetteVariable, plaquetteBoundary,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton]
  push_cast
  ring

end Pauli

section Regime

variable {L M : ℕ}

/-- For `L ≥ 2` a horizontal step on the torus moves every vertex. -/
theorem horizontal_step_ne_zero (hL : 2 ≤ L) : ((1 : ZMod L), (0 : ZMod M)) ≠ 0 := by
  have : Fact (1 < L) := ⟨hL⟩
  exact fun h => one_ne_zero (congrArg Prod.fst h)

/-- For `M ≥ 2` a vertical step on the torus moves every vertex. -/
theorem vertical_step_ne_zero (hM : 2 ≤ M) : ((0 : ZMod L), (1 : ZMod M)) ≠ 0 := by
  have : Fact (1 < M) := ⟨hM⟩
  exact fun h => one_ne_zero (congrArg Prod.snd h)

/-- The source's regime `L, M ≥ 2`: the four edge slots of a star are four different edges, so
`A_v` is a four-body operator. -/
theorem star_nodup (hL : 2 ≤ L) (hM : 2 ≤ M) (v : ZMod L × ZMod M) :
    ([(v, 0), (v, 1), (v - (1, 0), 0), (v - (0, 1), 1)] : List (Edge L M)).Nodup := by
  have h1 : v ≠ v - (1, 0) := fun h => horizontal_step_ne_zero hL (sub_eq_self.mp h.symm)
  have h2 : v ≠ v - (0, 1) := fun h => vertical_step_ne_zero hM (sub_eq_self.mp h.symm)
  simp [h1, h2]

/-- The source's regime `L, M ≥ 2`: the boundary of a plaquette consists of four different
edges, so `B_p` is a four-body operator. -/
theorem plaquetteBoundary_nodup (hL : 2 ≤ L) (hM : 2 ≤ M) (p : ZMod L × ZMod M) :
    (plaquetteBoundary p).Nodup := by
  have h1 : p + (1, 0) ≠ p := fun h => horizontal_step_ne_zero hL (add_eq_left.mp h)
  have h2 : p + (0, 1) ≠ p := fun h => vertical_step_ne_zero hM (add_eq_left.mp h)
  simp [plaquetteBoundary, h1, h2, h1.symm, h2.symm]

/-- In the source's regime `L, M ≥ 2` the field of the star at `v` is `-1` exactly on the four
edges that meet `v`: the two that leave `v` and the two that arrive at it. -/
theorem starField_apply_eq_neg_one_iff (hL : 2 ≤ L) (hM : 2 ≤ M) (v : ZMod L × ZMod M)
    (e : Edge L M) :
    starField v e = -1 ↔ e = (v, 0) ∨ e = (v, 1) ∨ e = (v - (1, 0), 0) ∨ e = (v - (0, 1), 1) := by
  have h1 : v ≠ v - (1, 0) := fun h => horizontal_step_ne_zero hL (sub_eq_self.mp h.symm)
  have h2 : v ≠ v - (0, 1) := fun h => vertical_step_ne_zero hM (sub_eq_self.mp h.symm)
  obtain ⟨w, i⟩ := e
  simp only [starField, Pi.mul_apply, Pi.mulSingle_apply, Prod.mk.injEq]
  fin_cases i
  · by_cases hw : w = v
    · subst hw
      simp [h1]
    · by_cases hw' : w = v - (1, 0)
      · subst hw'
        simp [h1.symm]
      · simp [hw, hw']
  · by_cases hw : w = v
    · subst hw
      simp [h2]
    · by_cases hw' : w = v - (0, 1)
      · subst hw'
        simp [h2.symm]
      · simp [hw, hw']

/-- Outside the source's regime: on a torus of width `L = 1` the two horizontal slots of every
star are the same edge, which is flipped twice, that is, not at all: no star changes the sign
of a horizontal edge. -/
theorem starField_width_one_apply (v w : ZMod 1 × ZMod M) : starField v (w, 0) = 1 := by
  have h : v - (1, 0) = v := sub_eq_self.mpr (Prod.ext (Subsingleton.elim _ _) rfl)
  simp only [starField, h, Pi.mul_apply, Pi.mulSingle_apply, Prod.mk.injEq]
  by_cases hw : w = v
  · simp [hw]
  · simp [hw]

/-- Outside the source's regime: on a torus of height `M = 1` the two vertical slots of every
star are the same edge, and no star changes the sign of a vertical edge. -/
theorem starField_height_one_apply (v w : ZMod L × ZMod 1) : starField v (w, 1) = 1 := by
  have h : v - (0, 1) = v := sub_eq_self.mpr (Prod.ext rfl (Subsingleton.elim _ _))
  simp only [starField, h, Pi.mul_apply, Pi.mulSingle_apply, Prod.mk.injEq]
  by_cases hw : w = v
  · simp [hw]
  · simp [hw]

end Regime

section Spectrum

variable {L M : ℕ} [NeZero L] [NeZero M]

/-- The sign-flip matrix of the trivial field is the identity. -/
theorem flip_one :
    (Matrix.of fun σ τ : Z2GaugeField (Edge L M) => if σ = τ * 1 then (1 : ℂ) else 0) = 1 := by
  ext σ τ
  simp [Matrix.one_apply]

/-- `A_v² = 1`: flipping the edges of a star twice changes nothing. -/
theorem starOperator_mul_self (v : ZMod L × ZMod M) : starOperator v * starOperator v = 1 := by
  unfold starOperator
  rw [flip_mul_flip, gaugeField_mul_self, flip_one]

/-- `B_p² = 1`: the plaquette variable is a sign. -/
theorem plaquetteOperator_mul_self (p : ZMod L × ZMod M) :
    plaquetteOperator p * plaquetteOperator p = 1 := by
  unfold plaquetteOperator
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext s
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

/-- Star operators commute with one another. -/
theorem starOperator_commute (v w : ZMod L × ZMod M) :
    Commute (starOperator v) (starOperator w) := by
  change starOperator v * starOperator w = starOperator w * starOperator v
  unfold starOperator
  rw [flip_mul_flip, flip_mul_flip, mul_comm]

/-- Plaquette operators commute with one another. -/
theorem plaquetteOperator_commute (p q : ZMod L × ZMod M) :
    Commute (plaquetteOperator p) (plaquetteOperator q) := by
  change plaquetteOperator p * plaquetteOperator q = plaquetteOperator q * plaquetteOperator p
  unfold plaquetteOperator
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  exact mul_comm _ _

/-- `A_v` is Hermitian. -/
theorem starOperator_isHermitian (v : ZMod L × ZMod M) : (starOperator v).IsHermitian := by
  ext σ τ
  simp only [starOperator, Matrix.conjTranspose_apply, Matrix.of_apply]
  have h : τ = σ * starField v ↔ σ = τ * starField v :=
    ⟨fun h => by rw [h, mul_assoc, gaugeField_mul_self, mul_one],
      fun h => by rw [h, mul_assoc, gaugeField_mul_self, mul_one]⟩
  by_cases h' : σ = τ * starField v
  · rw [if_pos h', if_pos (h.mpr h'), star_one]
  · rw [if_neg h', if_neg (fun h'' => h' (h.mp h'')), star_zero]

/-- `B_p` is Hermitian. -/
theorem plaquetteOperator_isHermitian (p : ZMod L × ZMod M) :
    (plaquetteOperator p).IsHermitian := by
  unfold plaquetteOperator
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1
  funext s
  simp

/-- The amplitudes of a vortex state do not change when the edges of a star are
flipped, because no plaquette variable changes. -/
theorem vortexState_mul_starField (V : Finset (ZMod L × ZMod M)) (v : ZMod L × ZMod M)
    (σ : Z2GaugeField (Edge L M)) : vortexState V (σ * starField v) = vortexState V σ := by
  have h : (∀ p, HasVortex (σ * starField v) p ↔ p ∈ V) ↔
      ∀ p, HasVortex σ p ↔ p ∈ V := by
    refine forall_congr' fun p => ?_
    have : plaquetteVariable (σ * starField v) p =
        plaquetteVariable σ p := by
      have h1 := plaquetteVariable_mul σ (starField v) p
      rw [plaquetteVariable_starField, mul_one] at h1
      exact h1
    rw [HasVortex, HasVortex, this]
  simp only [vortexState, PiLp.toLp_apply]
  by_cases hc : ∀ p, HasVortex σ p ↔ p ∈ V
  · rw [if_pos hc, if_pos (h.mpr hc)]
  · rw [if_neg hc, if_neg fun h' => hc (h.mp h')]

/-- On the configurations that carry the vortex state of `V`, the plaquette variable
is `-1` on the plaquettes of `V` and `1` on the others. -/
theorem plaquetteVariable_mul_vortexState (V : Finset (ZMod L × ZMod M)) (p : ZMod L × ZMod M)
    (σ : Z2GaugeField (Edge L M)) :
    ((plaquetteVariable σ p : ℤ) : ℂ) * vortexState V σ =
      (if p ∈ V then -1 else 1) * vortexState V σ := by
  by_cases h : ∀ q, HasVortex σ q ↔ q ∈ V
  · congr 1
    by_cases hp : p ∈ V
    · rw [if_pos hp]
      have : plaquetteVariable σ p = -1 := (h p).2 hp
      rw [this]
      simp
    · rw [if_neg hp]
      rcases Int.units_eq_one_or (plaquetteVariable σ p) with h1 | h1
      · rw [h1]
        simp
      · exact absurd ((h p).1 h1) hp
  · have : vortexState V σ = 0 := by
      simp only [vortexState, PiLp.toLp_apply]
      exact if_neg h
    rw [this, mul_zero, mul_zero]

/-- Every star operator fixes every vortex state: `A_v ψ_V = ψ_V`. In particular
`A_v |Ψ⟩ = |Ψ⟩` for the vortex-free state. -/
theorem starOperator_vortexState (V : Finset (ZMod L × ZMod M)) (v : ZMod L × ZMod M) :
    Matrix.toEuclideanLin (starOperator v) (vortexState V) = vortexState V := by
  change WithLp.toLp 2 (starOperator v *ᵥ WithLp.ofLp (vortexState V)) = vortexState V
  apply (WithLp.ofLp_injective 2)
  funext σ
  change (starOperator v *ᵥ WithLp.ofLp (vortexState V)) σ = vortexState V σ
  rw [starOperator, flip_mulVec]
  exact vortexState_mul_starField V v σ

/-- A plaquette operator reads the vortex: `B_p ψ_V = -ψ_V` for `p ∈ V` and `B_p ψ_V = ψ_V`
otherwise. In particular `B_p |Ψ⟩ = |Ψ⟩` for the vortex-free state. -/
theorem plaquetteOperator_vortexState (V : Finset (ZMod L × ZMod M)) (p : ZMod L × ZMod M) :
    Matrix.toEuclideanLin (plaquetteOperator p) (vortexState V) =
      (if p ∈ V then (-1 : ℂ) else 1) • vortexState V := by
  change WithLp.toLp 2 (plaquetteOperator p *ᵥ WithLp.ofLp (vortexState V)) = _
  apply (WithLp.ofLp_injective 2)
  funext σ
  change (plaquetteOperator p *ᵥ WithLp.ofLp (vortexState V)) σ =
    (if p ∈ V then (-1 : ℂ) else 1) * vortexState V σ
  rw [plaquetteOperator, Matrix.mulVec_diagonal]
  exact plaquetteVariable_mul_vortexState V p σ

/-- Count: the periodic `L × M` lattice has `L M` vertices, and as many plaquettes. -/
theorem card_vertex : Fintype.card (ZMod L × ZMod M) = L * M := by
  rw [Fintype.card_prod, ZMod.card, ZMod.card]

/-- The signs `-1` on `V` and `1` off `V` add up to `L M - 2 |V|`. -/
theorem sum_sign_mem (V : Finset (ZMod L × ZMod M)) :
    ∑ p : ZMod L × ZMod M, (if p ∈ V then (-1 : ℂ) else 1) = (L * M : ℂ) - 2 * V.card := by
  have h : ∀ p : ZMod L × ZMod M,
      (if p ∈ V then (-1 : ℂ) else 1) = 1 - 2 * (if p ∈ V then 1 else 0) := by
    intro p
    split_ifs <;> norm_num
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, card_vertex, nsmul_eq_mul,
    mul_one]
  push_cast
  ring

/-- **Energy of vortices.** The vortex state of `V` is an eigenvector of the toric code
Hamiltonian with eigenvalue `-(J_e + J_m) L M + 2 J_m |V|`: each vortex costs the energy
`2 J_m` above the value `-(J_e + J_m) L M` of the vortex-free state. -/
theorem toricCodeHamiltonian_vortexState (Je Jm : ℝ) (V : Finset (ZMod L × ZMod M)) :
    Matrix.toEuclideanLin (toricCodeHamiltonian Je Jm) (vortexState V) =
      ((-(Je + Jm) * (L * M) + 2 * Jm * V.card : ℝ) : ℂ) • vortexState V := by
  unfold toricCodeHamiltonian
  rw [map_sub, map_neg, map_smul, map_smul, map_sum, map_sum]
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, starOperator_vortexState,
    plaquetteOperator_vortexState]
  rw [Finset.sum_const, ← Finset.sum_smul, sum_sign_mem, Finset.card_univ, card_vertex,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, ← neg_smul, ← sub_smul]
  congr 1
  push_cast
  ring

/-- **The vortex-free state is an eigenvector**: `H |Ψ⟩ = -(J_e + J_m) L M |Ψ⟩`. -/
theorem toricCodeHamiltonian_vortexFreeState (Je Jm : ℝ) :
    Matrix.toEuclideanLin (toricCodeHamiltonian (L := L) (M := M) Je Jm) vortexFreeState =
      ((-(Je + Jm) * (L * M) : ℝ) : ℂ) • vortexFreeState := by
  rw [vortexFreeState, toricCodeHamiltonian_vortexState]
  simp

/-- The normalizing constant: a vortex state that is carried by at least one configuration has
norm `1`. -/
theorem norm_vortexState (V : Finset (ZMod L × ZMod M)) (s : Z2GaugeField (Edge L M))
    (hs : ∀ p, HasVortex s p ↔ p ∈ V) :
    ‖(vortexState V : EuclideanSpace ℂ (Z2GaugeField (Edge L M)))‖ = 1 := by
  classical
  set n : ℕ := (Finset.univ.filter fun t : Z2GaugeField (Edge L M) =>
    ∀ p, HasVortex t p ↔ p ∈ V).card with hn
  have hpos : 0 < n := Finset.card_pos.mpr ⟨s, by simp [hs]⟩
  have hterm : ∀ t : Z2GaugeField (Edge L M), ‖(vortexState V : EuclideanSpace ℂ _) t‖ ^ 2 =
      if ∀ p, HasVortex t p ↔ p ∈ V then (n : ℝ)⁻¹ else 0 := by
    intro t
    simp only [vortexState, PiLp.toLp_apply]
    by_cases ht : ∀ p, HasVortex t p ↔ p ∈ V
    · rw [if_pos ht, if_pos ht, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    · rw [if_neg ht, if_neg ht, norm_zero]
      norm_num
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp only [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hn' : ((Finset.univ.filter fun t : Z2GaugeField (Edge L M) =>
      ∀ p, HasVortex t p ↔ p ∈ V).card : ℝ) = n := by
    rw [hn]
  rw [hn']
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')

/-- The vortex-free state `|Ψ⟩` is normalized. -/
theorem norm_vortexFreeState :
    ‖(vortexFreeState : EuclideanSpace ℂ (Z2GaugeField (Edge L M)))‖ = 1 :=
  norm_vortexState ∅ 1 fun p => by
    simpa using not_hasVortex_one (L := L) (M := M) p

open scoped ComplexOrder in
/-- If `A` is Hermitian with `A² = 1`, then `1 - A` is positive semidefinite, being
half of `(1 - A)ᴴ (1 - A)`. -/
theorem posSemidef_one_sub {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (hA2 : A * A = 1) : Matrix.PosSemidef (1 - A) := by
  have h : 1 - A = (1 / 2 : ℂ) • ((1 - A)ᴴ * (1 - A)) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA.eq, sub_mul, mul_sub, mul_sub,
      one_mul, mul_one, one_mul, hA2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h2 : (0 : ℂ) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    exact Complex.zero_le_real.mpr (by norm_num)
  rw [h]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).smul h2

open scoped ComplexOrder in
/-- **The vortex-free state is a ground state.** For couplings `J_e, J_m ≥ 0` the operator
`H + (J_e + J_m) L M` is positive semidefinite, so no eigenvalue of `H` lies below
`-(J_e + J_m) L M`, the eigenvalue of the vortex-free state
(`toricCodeHamiltonian_vortexFreeState`). -/
theorem toricCodeHamiltonian_add_posSemidef {Je Jm : ℝ} (hJe : 0 ≤ Je) (hJm : 0 ≤ Jm) :
    Matrix.PosSemidef (toricCodeHamiltonian (L := L) (M := M) Je Jm +
      (((Je + Jm) * (L * M) : ℝ) : ℂ) • 1) := by
  have h : toricCodeHamiltonian (L := L) (M := M) Je Jm + (((Je + Jm) * (L * M) : ℝ) : ℂ) • 1 =
      (Je : ℂ) • ∑ v : ZMod L × ZMod M, (1 - starOperator v) +
        (Jm : ℂ) • ∑ p : ZMod L × ZMod M, (1 - plaquetteOperator p) := by
    simp only [toricCodeHamiltonian, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      card_vertex, smul_sub, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    push_cast
    module
  rw [h]
  exact ((Matrix.posSemidef_sum _ fun v _ =>
      posSemidef_one_sub (starOperator_isHermitian v) (starOperator_mul_self v)).smul
        (Complex.zero_le_real.mpr hJe)).add
    ((Matrix.posSemidef_sum _ fun p _ =>
      posSemidef_one_sub (plaquetteOperator_isHermitian p) (plaquetteOperator_mul_self p)).smul
        (Complex.zero_le_real.mpr hJm))

/-- The configuration `oneFlip` of the `3 × 3` torus carries vortices exactly on the two
plaquettes `(0, 0)` and `(0, 2)` that share the flipped edge. -/
theorem hasVortex_oneFlip_iff (p : ZMod 3 × ZMod 3) :
    HasVortex oneFlip p ↔
      p ∈ ({((0 : ZMod 3), (0 : ZMod 3)), (0, 2)} : Finset (ZMod 3 × ZMod 3)) := by
  revert p
  unfold HasVortex plaquetteVariable oneFlip
  decide

/-- **A pair of vortices.** On the `3 × 3` torus the state with vortices on the plaquettes
`(0, 0)` and `(0, 2)` is a unit vector and an eigenvector of `H` with eigenvalue
`-9 (J_e + J_m) + 4 J_m`: two vortices, each costing `2 J_m` (a single vortex does not exist on
the torus, `vortexState_singleton`). -/
theorem toricCodeHamiltonian_vortexState_pair (Je Jm : ℝ) :
    ‖(vortexState {((0 : ZMod 3), (0 : ZMod 3)), (0, 2)} :
        EuclideanSpace ℂ (Z2GaugeField (Edge 3 3)))‖ = 1 ∧
      Matrix.toEuclideanLin (toricCodeHamiltonian (L := 3) (M := 3) Je Jm)
          (vortexState {((0 : ZMod 3), (0 : ZMod 3)), (0, 2)}) =
        ((-(9 * (Je + Jm)) + 4 * Jm : ℝ) : ℂ) •
          vortexState {((0 : ZMod 3), (0 : ZMod 3)), (0, 2)} := by
  refine ⟨norm_vortexState _ oneFlip hasVortex_oneFlip_iff, ?_⟩
  rw [toricCodeHamiltonian_vortexState, Finset.card_pair (by decide)]
  congr 2
  push_cast
  ring

/-- The state `σᶻ_j |Ψ⟩`, with a `ℤ/2`-charge at each end of the edge `j`. -/
def chargeState (j : Edge L M) : EuclideanSpace ℂ (Z2GaugeField (Edge L M)) :=
  Matrix.toEuclideanLin (pauliZ j) vortexFreeState

/-- The amplitudes of `σᶻ_j |Ψ⟩`. -/
theorem chargeState_apply (j : Edge L M) (σ : Z2GaugeField (Edge L M)) :
    chargeState j σ = ((σ j : ℤ) : ℂ) * vortexFreeState σ := by
  change (pauliZ j *ᵥ WithLp.ofLp vortexFreeState) σ = _
  rw [pauliZ, Matrix.mulVec_diagonal]

/-- The state `σᶻ_j |Ψ⟩` is not zero. -/
theorem chargeState_ne_zero (j : Edge L M) : chargeState j ≠ 0 := by
  intro h
  have h1 : chargeState j 1 = 0 := by
    rw [h]
    rfl
  rw [chargeState_apply] at h1
  have h2 : (vortexFreeState : EuclideanSpace ℂ (Z2GaugeField (Edge L M))) 1 ≠ 0 :=
    vortexState_apply_ne_zero ∅ 1 fun p => by
      simpa using not_hasVortex_one (L := L) (M := M) p
  simp only [Pi.one_apply, Units.val_one, Int.cast_one, one_mul] at h1
  exact h2 h1

/-- A star operator measures the charge: `A_v σᶻ_j |Ψ⟩ = ± σᶻ_j |Ψ⟩`, with the sign `-1`
exactly when the star at `v` flips the edge `j`. -/
theorem starOperator_chargeState (v : ZMod L × ZMod M) (j : Edge L M) :
    Matrix.toEuclideanLin (starOperator v) (chargeState j) =
      ((starField v j : ℤ) : ℂ) • chargeState j := by
  change WithLp.toLp 2 (starOperator v *ᵥ WithLp.ofLp (chargeState j)) = _
  apply (WithLp.ofLp_injective 2)
  funext σ
  change (starOperator v *ᵥ WithLp.ofLp (chargeState j)) σ =
    ((starField v j : ℤ) : ℂ) * chargeState j σ
  rw [starOperator, flip_mulVec]
  change chargeState j (σ * starField v) = _
  rw [chargeState_apply, chargeState_apply, vortexFreeState, vortexState_mul_starField,
    Pi.mul_apply]
  push_cast
  ring

/-- The charged state carries no vortex: `B_p σᶻ_j |Ψ⟩ = σᶻ_j |Ψ⟩`. -/
theorem plaquetteOperator_chargeState (p : ZMod L × ZMod M) (j : Edge L M) :
    Matrix.toEuclideanLin (plaquetteOperator p) (chargeState j) = chargeState j := by
  change WithLp.toLp 2 (plaquetteOperator p *ᵥ WithLp.ofLp (chargeState j)) = _
  apply (WithLp.ofLp_injective 2)
  funext σ
  change (plaquetteOperator p *ᵥ WithLp.ofLp (chargeState j)) σ = chargeState j σ
  rw [plaquetteOperator, Matrix.mulVec_diagonal]
  change ((plaquetteVariable σ p : ℤ) : ℂ) * chargeState j σ = _
  rw [chargeState_apply, mul_left_comm, vortexFreeState, plaquetteVariable_mul_vortexState]
  simp

/-- In the source's regime `L, M ≥ 2` exactly two stars flip a given edge, those at its two
ends, so the signs `starField v j` add up to `L M - 4`. -/
theorem sum_starField_apply (hL : 2 ≤ L) (hM : 2 ≤ M) (j : Edge L M) :
    ∑ v : ZMod L × ZMod M, ((starField v j : ℤ) : ℂ) = (L * M : ℂ) - 4 := by
  classical
  have h : ∀ v : ZMod L × ZMod M,
      ((starField v j : ℤ) : ℂ) = 1 - 2 * (if starField v j = -1 then 1 else 0) := by
    intro v
    rcases Int.units_eq_one_or (starField v j) with h1 | h1
    · rw [h1, if_neg (by decide)]
      norm_num
    · rw [h1, if_pos rfl]
      norm_num
  have hcard : (Finset.univ.filter fun v : ZMod L × ZMod M => starField v j = -1).card = 2 := by
    obtain ⟨w, i⟩ := j
    have hi : i = 0 ∨ i = 1 := by
      fin_cases i <;> simp
    rcases hi with rfl | rfl
    · have hset : (Finset.univ.filter fun v : ZMod L × ZMod M => starField v (w, 0) = -1) =
          {w, w + (1, 0)} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, starField_apply_eq_neg_one_iff hL hM, Prod.mk.injEq]
        simp [eq_comm, eq_sub_iff_add_eq]
      rw [hset, Finset.card_pair]
      exact fun h => horizontal_step_ne_zero hL (left_eq_add.mp h)
    · have hset : (Finset.univ.filter fun v : ZMod L × ZMod M => starField v (w, 1) = -1) =
          {w, w + (0, 1)} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, starField_apply_eq_neg_one_iff hL hM, Prod.mk.injEq]
        simp [eq_comm, eq_sub_iff_add_eq]
      rw [hset, Finset.card_pair]
      exact fun h => vertical_step_ne_zero hM (left_eq_add.mp h)
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.sum_boole,
    Finset.card_univ, card_vertex, nsmul_eq_mul, mul_one, hcard]
  push_cast
  ring

/-- **Energy of charges.** In the source's regime `L, M ≥ 2` the state `σᶻ_j |Ψ⟩` is an
eigenvector of the toric code Hamiltonian with eigenvalue `-(J_e + J_m) L M + 4 J_e`: it has
a charge at each of the two ends of `j`, and each charge costs the energy `2 J_e`. -/
theorem toricCodeHamiltonian_chargeState (hL : 2 ≤ L) (hM : 2 ≤ M) (Je Jm : ℝ)
    (j : Edge L M) :
    Matrix.toEuclideanLin (toricCodeHamiltonian Je Jm) (chargeState j) =
      ((-(Je + Jm) * (L * M) + 4 * Je : ℝ) : ℂ) • chargeState j := by
  unfold toricCodeHamiltonian
  rw [map_sub, map_neg, map_smul, map_smul, map_sum, map_sum]
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, starOperator_chargeState, plaquetteOperator_chargeState]
  rw [Finset.sum_const, ← Finset.sum_smul, sum_starField_apply hL hM, Finset.card_univ,
    card_vertex, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, ← neg_smul, ← sub_smul]
  congr 1
  push_cast
  ring

/-- Outside the source's regime: on the `1 × 1` torus every slot of a star is filled twice, so
`A_v = 1`. -/
theorem starOperator_one_one (v : ZMod 1 × ZMod 1) : starOperator v = 1 := by
  have hs : starField v = 1 := by
    have h1 : v - (1, 0) = v := Subsingleton.elim _ _
    have h2 : v - (0, 1) = v := Subsingleton.elim _ _
    rw [starField, h1, h2]
    funext e
    exact units_abab _ _
  ext σ τ
  simp [starOperator, hs, Matrix.one_apply]

/-- Outside the source's regime: on the `1 × 1` torus every edge lies on two sides of the
plaquette, so `B_p = 1`. -/
theorem plaquetteOperator_one_one (p : ZMod 1 × ZMod 1) : plaquetteOperator p = 1 := by
  simp [plaquetteOperator, plaquetteVariable_one_one]

/-- Outside the source's regime the count of charges changes: on a torus of width `L = 1` both
ends of a horizontal edge `j` are the same vertex, the two `ℤ/2`-charges cancel, and
`σᶻ_j |Ψ⟩` has the energy `-(J_e + J_m) M` of the vortex-free state itself. -/
theorem toricCodeHamiltonian_chargeState_width_one (Je Jm : ℝ) (w : ZMod 1 × ZMod M) :
    Matrix.toEuclideanLin (toricCodeHamiltonian Je Jm) (chargeState (w, 0)) =
      ((-(Je + Jm) * M : ℝ) : ℂ) • chargeState (w, 0) := by
  unfold toricCodeHamiltonian
  rw [map_sub, map_neg, map_smul, map_smul, map_sum, map_sum]
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, starOperator_chargeState, plaquetteOperator_chargeState,
    starField_width_one_apply, Units.val_one, Int.cast_one, one_smul]
  rw [Finset.sum_const, Finset.card_univ, card_vertex, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    smul_smul, ← neg_smul, ← sub_smul]
  congr 1
  push_cast
  ring

end Spectrum

end StarPlaquette

end ToricCodeSanity
