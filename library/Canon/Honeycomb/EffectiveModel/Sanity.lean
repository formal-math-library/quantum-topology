import Canon.Honeycomb.EffectiveModel
import Canon.Honeycomb.LinkEquiv
import Canon.Honeycomb.Model
import Canon.Honeycomb.PerturbationTheory.Sanity
import Canon.Lemmas.Honeycomb.FourthOrder
import Canon.Lemmas.Honeycomb.Perturbation
import Canon.Lemmas.Honeycomb.ToricRotation
import Canon.Lemmas.Quantum.GroundSpace
import Canon.Lemmas.Quantum.ProductOperator
import Canon.Lemmas.Quantum.TensorMatrix
import Canon.Lemmas.ToricCode.Operators

/-!
# Tests for the effective spin model of the honeycomb model

The hexagon operator `Q_p` is tested in four ways: its algebra (a Hermitian involution, all `Q_p`
commute), its value on a basis vector and its commutation with the one-spin Pauli operators (which
fix the four spins it acts on and the Pauli operator on each), its origin (it is the plaquette
operator `W_p` of the honeycomb model, read on the effective spins), and its image in the toric
code. The effective Hamiltonian is tested through its symmetries, its value on the smallest torus,
its eigenvalue on the states fixed by all `Q_p`, which exist, and on these states with one spin
flipped by `σᶻ`, its least eigenvalue and its ground states (formula (40): for non-zero couplings
they are the states fixed by all `Q_p`), its conjugation into the toric code Hamiltonian (formula
(39)), and its origin: the term of fourth order of the perturbation theory of the honeycomb model
is a constant plus the effective Hamiltonian, and the terms of lower order are constants.
-/

namespace Honeycomb

namespace EffectiveModelTest

open Quantum

variable (L : ℕ) [NeZero L]

/-! ### The four spins of a hexagon -/

/-- The left and right spins of a hexagon differ from its upper and lower spins. -/
theorem ne_sites (p : ZMod L × ZMod (2 * L)) :
    p ≠ p + (1, 1) ∧ p ≠ p - (0, 1) ∧ p + (1, 0) ≠ p + (1, 1) ∧ p + (1, 0) ≠ p - (0, 1) := by
  have : Fact (1 < 2 * L) := ⟨by have := NeZero.pos L; omega⟩
  have h1 : (1 : ZMod (2 * L)) ≠ 0 := one_ne_zero
  refine ⟨fun h => h1 ?_, fun h => h1 ?_, fun h => h1 ?_, fun h => h1 ?_⟩
  · exact left_eq_add.mp (congrArg Prod.snd h)
  · exact sub_eq_self.mp (congrArg Prod.snd h).symm
  · have h2 : p.2 + 0 = p.2 + 1 := congrArg Prod.snd h
    exact (add_left_cancel h2).symm
  · have h2 : p.2 + 0 = p.2 - 1 := congrArg Prod.snd h
    rw [add_zero] at h2
    exact sub_eq_self.mp h2.symm

omit [NeZero L] in
/-- On a torus with `L ≥ 2` the left and right spins of a hexagon are different, and so are the
upper and lower spins. -/
theorem ne_sites_of_two_le (hL : 2 ≤ L) (p : ZMod L × ZMod (2 * L)) :
    p ≠ p + (1, 0) ∧ p + (1, 1) ≠ p - (0, 1) := by
  have : Fact (1 < L) := ⟨hL⟩
  have h1 : (1 : ZMod L) ≠ 0 := one_ne_zero
  refine ⟨fun h => h1 ?_, fun h => h1 ?_⟩
  · exact left_eq_add.mp (congrArg Prod.fst h)
  · have h2 : p.1 + 1 = p.1 - 0 := congrArg Prod.fst h
    rw [sub_zero] at h2
    exact add_eq_left.mp h2

/-! ### The hexagon operator is a Hermitian involution -/

omit [NeZero L] in
/-- A product of four pairwise commuting involutions is an involution. -/
theorem mul_self_of_commute {M : Type*} [Monoid M] {a b c d : M} (hab : Commute a b)
    (hac : Commute a c) (had : Commute a d) (hbc : Commute b c) (hbd : Commute b d)
    (hcd : Commute c d) (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) (hd : d * d = 1) :
    a * b * c * d * (a * b * c * d) = 1 := by
  have h1 : Commute d (a * b * c) := ((had.symm.mul_right hbd.symm).mul_right hcd.symm)
  have h2 : Commute c (a * b) := hac.symm.mul_right hbc.symm
  calc a * b * c * d * (a * b * c * d)
      = a * b * c * (a * b * c) * (d * d) := (h1.mul_mul_mul_comm _ _)
    _ = a * b * (a * b) * (c * c) * (d * d) := by rw [h2.mul_mul_mul_comm]
    _ = a * a * (b * b) * (c * c) * (d * d) := by rw [hab.symm.mul_mul_mul_comm]
    _ = 1 := by rw [ha, hb, hc, hd, one_mul, one_mul, one_mul]

/-- The four Pauli operators in a hexagon operator commute with each other. -/
theorem commute_factors (p : ZMod L × ZMod (2 * L)) :
    Commute (pauliY p) (pauliY (p + (1, 0))) ∧ Commute (pauliY p) (pauliZ (p + (1, 1))) ∧
      Commute (pauliY p) (pauliZ (p - (0, 1))) ∧
      Commute (pauliY (p + (1, 0))) (pauliZ (p + (1, 1))) ∧
      Commute (pauliY (p + (1, 0))) (pauliZ (p - (0, 1))) ∧
      Commute (pauliZ (p + (1, 1))) (pauliZ (p - (0, 1))) := by
  obtain ⟨h1, h2, h3, h4⟩ := ne_sites L p
  exact ⟨pauliY_mul_pauliY_comm _ _, pauliY_mul_pauliZ_comm_of_ne h1,
    pauliY_mul_pauliZ_comm_of_ne h2, pauliY_mul_pauliZ_comm_of_ne h3,
    pauliY_mul_pauliZ_comm_of_ne h4, pauliZ_mul_pauliZ_comm _ _⟩

/-- The hexagon operator squares to the identity. -/
theorem hexagonOp_mul_self (p : ZMod L × ZMod (2 * L)) : hexagonOp L p * hexagonOp L p = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := commute_factors L p
  exact mul_self_of_commute h1 h2 h3 h4 h5 h6 (pauliY_mul_self _) (pauliY_mul_self _)
    (pauliZ_mul_self _) (pauliZ_mul_self _)

/-- The hexagon operator is Hermitian. -/
theorem star_hexagonOp (p : ZMod L × ZMod (2 * L)) : star (hexagonOp L p) = hexagonOp L p := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := commute_factors L p
  unfold hexagonOp
  rw [star_mul, star_mul, star_mul, star_pauliY, star_pauliY, star_pauliZ, star_pauliZ]
  have e1 : Commute (pauliZ (p - (0, 1))) (pauliY p * pauliY (p + (1, 0)) * pauliZ (p + (1, 1))) :=
    (h3.symm.mul_right h5.symm).mul_right h6.symm
  have e2 : Commute (pauliZ (p + (1, 1))) (pauliY p * pauliY (p + (1, 0))) :=
    h2.symm.mul_right h4.symm
  rw [h1.symm.eq, e2.eq, e1.eq]

/-- The hexagon operator is unitary: it preserves the norm of every vector. -/
theorem norm_hexagonOp_apply (p : ZMod L × ZMod (2 * L))
    (ψ : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)) : ‖hexagonOp L p ψ‖ = ‖ψ‖ := by
  have h : hexagonOp L p ∈ unitary (EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)) := by
    rw [Unitary.mem_iff, star_hexagonOp, hexagonOp_mul_self]
    exact ⟨rfl, rfl⟩
  exact ContinuousLinearMap.norm_map_of_mem_unitary h ψ

/-- On the `1 × 1` torus the left and right spins of a hexagon coincide, as do the upper and lower
ones, and the hexagon operator is the identity. -/
theorem hexagonOp_one (p : ZMod 1 × ZMod (2 * 1)) : hexagonOp 1 p = 1 := by
  have h1 : p + (1, 0) = p := by revert p; decide
  have h2 : p + (1, 1) = p - (0, 1) := by revert p; decide
  unfold hexagonOp
  rw [h1, h2, pauliY_mul_self, one_mul, pauliZ_mul_self]

/-! ### The value on a basis vector -/

/-- On a torus with `L ≥ 2` the hexagon operator sends the basis vector of the bit string `0` to
minus the basis vector of the bit string with `1` at the left and right spins of the hexagon. -/
theorem hexagonOp_single_zero (hL : 2 ≤ L) (p : ZMod L × ZMod (2 * L)) :
    hexagonOp L p (EuclideanSpace.single 0 1) =
      -EuclideanSpace.single (Pi.single p 1 + Pi.single (p + (1, 0)) 1) 1 := by
  obtain ⟨h1, -⟩ := ne_sites_of_two_le L hL p
  unfold hexagonOp
  rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, pauliZ_single, pauliZ_single,
    pauliY_single, pauliY_single, neg_single]
  rw [add_comm (0 + Pi.single (p + (1, 0)) 1), zero_add]
  congr 1
  simp [h1]

/-- On a torus with `L ≥ 2` no hexagon operator is the identity. -/
theorem hexagonOp_ne_one (hL : 2 ≤ L) (p : ZMod L × ZMod (2 * L)) : hexagonOp L p ≠ 1 := by
  intro h
  have h1 := hexagonOp_single_zero L hL p
  rw [h, one_apply_eq_self] at h1
  have h2 := congrArg (fun v : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) => v.ofLp 0) h1
  have h3 : (0 : ZMod L × ZMod (2 * L) → ZMod 2) ≠ Pi.single p 1 + Pi.single (p + (1, 0)) 1 := by
    intro h0
    have h4 := congrFun h0 p
    rw [Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (ne_sites_of_two_le L hL p).1, Pi.zero_apply, add_zero] at h4
    exact zero_ne_one h4
  simp [h3] at h2

/-! ### Which Pauli operator on which spin

The hexagon operator anticommutes with `σᶻ` on its left and right spins and with `σˣ` on its upper
and lower spins; it commutes with `σʸ` on its left and right spins, with `σᶻ` on its upper and
lower spins, and with every Pauli operator on the other spins. These relations determine a product
of Pauli operators up to a scalar. -/

omit [NeZero L] in
/-- If `x` anticommutes and `y` commutes with `z`, then `x * y` anticommutes with `z`. -/
theorem mul_anticomm_left {R : Type*} [Ring R] {x y z : R} (hx : x * z = -(z * x))
    (hy : y * z = z * y) : x * y * z = -(z * (x * y)) := by
  rw [mul_assoc, hy, ← mul_assoc, hx, neg_mul, mul_assoc]

omit [NeZero L] in
/-- If `x` commutes and `y` anticommutes with `z`, then `x * y` anticommutes with `z`. -/
theorem mul_anticomm_right {R : Type*} [Ring R] {x y z : R} (hx : x * z = z * x)
    (hy : y * z = -(z * y)) : x * y * z = -(z * (x * y)) := by
  rw [mul_assoc, hy, mul_neg, ← mul_assoc, hx, mul_assoc]

omit [NeZero L] in
/-- If `x` and `y` commute with `z`, then `x * y` commutes with `z`. -/
theorem mul_comm_of_comm {R : Type*} [Ring R] {x y z : R} (hx : x * z = z * x)
    (hy : y * z = z * y) : x * y * z = z * (x * y) := by
  rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

/-- The hexagon operator anticommutes with `σᶻ` on its left spin. -/
theorem hexagonOp_mul_pauliZ_left (hL : 2 ≤ L) (p : ZMod L × ZMod (2 * L)) :
    hexagonOp L p * pauliZ p = -(pauliZ p * hexagonOp L p) := by
  obtain ⟨h1, -⟩ := ne_sites_of_two_le L hL p
  exact mul_anticomm_left (mul_anticomm_left (mul_anticomm_left (pauliY_mul_pauliZ_self p)
    (pauliY_mul_pauliZ_comm_of_ne h1.symm)) (pauliZ_mul_pauliZ_comm _ _))
    (pauliZ_mul_pauliZ_comm _ _)

/-- The hexagon operator anticommutes with `σᶻ` on its right spin. -/
theorem hexagonOp_mul_pauliZ_right (hL : 2 ≤ L) (p : ZMod L × ZMod (2 * L)) :
    hexagonOp L p * pauliZ (p + (1, 0)) = -(pauliZ (p + (1, 0)) * hexagonOp L p) := by
  obtain ⟨h1, -⟩ := ne_sites_of_two_le L hL p
  exact mul_anticomm_left (mul_anticomm_left (mul_anticomm_right
    (pauliY_mul_pauliZ_comm_of_ne h1) (pauliY_mul_pauliZ_self _)) (pauliZ_mul_pauliZ_comm _ _))
    (pauliZ_mul_pauliZ_comm _ _)

/-- `σᶻ` and `σˣ` on the same spin anticommute. -/
theorem pauliZ_mul_pauliX_self (e : ZMod L × ZMod (2 * L)) :
    pauliZ e * pauliX e = -(pauliX e * pauliZ e) :=
  (neg_eq_iff_eq_neg.mpr (pauliX_mul_pauliZ_self e)).symm

/-- The hexagon operator anticommutes with `σˣ` on its upper spin. -/
theorem hexagonOp_mul_pauliX_up (hL : 2 ≤ L) (p : ZMod L × ZMod (2 * L)) :
    hexagonOp L p * pauliX (p + (1, 1)) = -(pauliX (p + (1, 1)) * hexagonOp L p) := by
  obtain ⟨h1, h2, h3, h4⟩ := ne_sites L p
  obtain ⟨-, h5⟩ := ne_sites_of_two_le L hL p
  exact mul_anticomm_left (mul_anticomm_right (mul_comm_of_comm
    (pauliX_mul_pauliY_comm_of_ne h1.symm).symm (pauliX_mul_pauliY_comm_of_ne h3.symm).symm)
    (pauliZ_mul_pauliX_self L _)) (pauliX_mul_pauliZ_comm_of_ne h5).symm

/-- The hexagon operator anticommutes with `σˣ` on its lower spin. -/
theorem hexagonOp_mul_pauliX_down (hL : 2 ≤ L) (p : ZMod L × ZMod (2 * L)) :
    hexagonOp L p * pauliX (p - (0, 1)) = -(pauliX (p - (0, 1)) * hexagonOp L p) := by
  obtain ⟨h1, h2, h3, h4⟩ := ne_sites L p
  obtain ⟨-, h5⟩ := ne_sites_of_two_le L hL p
  exact mul_anticomm_right (mul_comm_of_comm (mul_comm_of_comm
    (pauliX_mul_pauliY_comm_of_ne h2.symm).symm (pauliX_mul_pauliY_comm_of_ne h4.symm).symm)
    (pauliX_mul_pauliZ_comm_of_ne h5.symm).symm) (pauliZ_mul_pauliX_self L _)

/-- The hexagon operator commutes with `σʸ` on its left spin. -/
theorem hexagonOp_mul_pauliY_left (p : ZMod L × ZMod (2 * L)) :
    hexagonOp L p * pauliY p = pauliY p * hexagonOp L p := by
  obtain ⟨h1, h2, h3, h4⟩ := ne_sites L p
  exact mul_comm_of_comm (mul_comm_of_comm (mul_comm_of_comm (pauliY_mul_pauliY_comm _ _)
    (pauliY_mul_pauliY_comm _ _)) (pauliY_mul_pauliZ_comm_of_ne h1).symm)
    (pauliY_mul_pauliZ_comm_of_ne h2).symm

/-- The hexagon operator commutes with `σʸ` on its right spin. -/
theorem hexagonOp_mul_pauliY_right (p : ZMod L × ZMod (2 * L)) :
    hexagonOp L p * pauliY (p + (1, 0)) = pauliY (p + (1, 0)) * hexagonOp L p := by
  obtain ⟨h1, h2, h3, h4⟩ := ne_sites L p
  exact mul_comm_of_comm (mul_comm_of_comm (mul_comm_of_comm (pauliY_mul_pauliY_comm _ _)
    (pauliY_mul_pauliY_comm _ _)) (pauliY_mul_pauliZ_comm_of_ne h3).symm)
    (pauliY_mul_pauliZ_comm_of_ne h4).symm

/-- The hexagon operator commutes with `σᶻ` on its upper spin. -/
theorem hexagonOp_mul_pauliZ_up (p : ZMod L × ZMod (2 * L)) :
    hexagonOp L p * pauliZ (p + (1, 1)) = pauliZ (p + (1, 1)) * hexagonOp L p := by
  obtain ⟨h1, h2, h3, h4⟩ := ne_sites L p
  exact mul_comm_of_comm (mul_comm_of_comm (mul_comm_of_comm (pauliY_mul_pauliZ_comm_of_ne h1)
    (pauliY_mul_pauliZ_comm_of_ne h3)) (pauliZ_mul_pauliZ_comm _ _)) (pauliZ_mul_pauliZ_comm _ _)

/-- The hexagon operator commutes with `σᶻ` on its lower spin. -/
theorem hexagonOp_mul_pauliZ_down (p : ZMod L × ZMod (2 * L)) :
    hexagonOp L p * pauliZ (p - (0, 1)) = pauliZ (p - (0, 1)) * hexagonOp L p := by
  obtain ⟨h1, h2, h3, h4⟩ := ne_sites L p
  exact mul_comm_of_comm (mul_comm_of_comm (mul_comm_of_comm (pauliY_mul_pauliZ_comm_of_ne h2)
    (pauliY_mul_pauliZ_comm_of_ne h4)) (pauliZ_mul_pauliZ_comm _ _)) (pauliZ_mul_pauliZ_comm _ _)

/-- The hexagon operator commutes with `σˣ` on every spin other than its four spins. -/
theorem hexagonOp_mul_pauliX_of_ne (p j : ZMod L × ZMod (2 * L)) (h1 : j ≠ p)
    (h2 : j ≠ p + (1, 0)) (h3 : j ≠ p + (1, 1)) (h4 : j ≠ p - (0, 1)) :
    hexagonOp L p * pauliX j = pauliX j * hexagonOp L p :=
  mul_comm_of_comm (mul_comm_of_comm (mul_comm_of_comm (pauliX_mul_pauliY_comm_of_ne h1).symm
    (pauliX_mul_pauliY_comm_of_ne h2).symm) (pauliX_mul_pauliZ_comm_of_ne h3).symm)
    (pauliX_mul_pauliZ_comm_of_ne h4).symm

/-- The hexagon operator commutes with `σᶻ` on every spin other than its left and right spins. -/
theorem hexagonOp_mul_pauliZ_of_ne (p j : ZMod L × ZMod (2 * L)) (h1 : j ≠ p)
    (h2 : j ≠ p + (1, 0)) : hexagonOp L p * pauliZ j = pauliZ j * hexagonOp L p :=
  mul_comm_of_comm (mul_comm_of_comm (mul_comm_of_comm (pauliY_mul_pauliZ_comm_of_ne h1.symm)
    (pauliY_mul_pauliZ_comm_of_ne h2.symm)) (pauliZ_mul_pauliZ_comm _ _))
    (pauliZ_mul_pauliZ_comm _ _)

/-! ### The hexagon operator is the plaquette operator of the honeycomb model on effective spins -/

/-- The hexagon operator is the effective spin representation of the plaquette operator `W_p` of
the honeycomb model: `W_p Υ = Υ Q_p`, where `Υ` is the embedding of the effective spins onto the
ground states of the main part of the honeycomb Hamiltonian, for either sign of `J_z`. -/
theorem plaquetteOp_comp_embedding (Jz : ℝ) (p : ZMod L × ZMod (2 * L)) :
    (plaquetteOp L p).comp (embedding L Jz) = (embedding L Jz).comp (hexagonOp L p) := by
  unfold hexagonOp
  exact _root_.Honeycomb.plaquetteOp_comp_embedding L Jz p

/-! ### Hexagons become vertices and faces of the square lattice -/

/-- The hexagon operators, carried to the links of the square lattice `Λ′`, are conjugated by one
product of one-spin rotations, a rotation `X` on the horizontal links and a rotation `Y` on the
vertical links, into the operators of the toric code: a hexagon whose left `z`-link sits on the
horizontal link `(x, y, 0)` becomes the vertex operator at the vertex `(x + 1, y)`, and a hexagon
whose left `z`-link sits on the vertical link `(x, y, 1)` becomes the face operator of the face
`(x, y)`. -/
theorem exists_rotations_conj_hexagonOp :
    ∃ X Y : Matrix.specialUnitaryGroup (ZMod 2) ℂ,
      (∀ x y : ZMod L,
        tensorOp (fun e : ZMod L × ZMod L × Fin 2 =>
            if e.2.2 = 0 then (X : Matrix (ZMod 2) (ZMod 2) ℂ) else Y) *
          relabel (linkEquiv L) (hexagonOp L ((linkEquiv L).symm (x, y, 0))) *
          star (tensorOp (fun e : ZMod L × ZMod L × Fin 2 =>
            if e.2.2 = 0 then (X : Matrix (ZMod 2) (ZMod 2) ℂ) else Y)) =
        ToricCode.vertexOp L (x + 1, y)) ∧
      ∀ x y : ZMod L,
        tensorOp (fun e : ZMod L × ZMod L × Fin 2 =>
            if e.2.2 = 0 then (X : Matrix (ZMod 2) (ZMod 2) ℂ) else Y) *
          relabel (linkEquiv L) (hexagonOp L ((linkEquiv L).symm (x, y, 1))) *
          star (tensorOp (fun e : ZMod L × ZMod L × Fin 2 =>
            if e.2.2 = 0 then (X : Matrix (ZMod 2) (ZMod 2) ℂ) else Y)) =
        ToricCode.plaquetteOp L (x, y) := by
  refine ⟨⟨quarterTurnZ, quarterTurnZ_mem⟩, ⟨thirdTurnDiagonal, thirdTurnDiagonal_mem⟩,
    fun x y => ?_, fun x y => ?_⟩
  · unfold hexagonOp
    simp only [relabel_mul, relabel_pauliY, relabel_pauliZ, Equiv.apply_symm_apply,
      linkEquiv_right_of_horizontal, linkEquiv_up_of_horizontal, linkEquiv_down_of_horizontal]
    exact conj_linkRotation_star L ⟨quarterTurnZ, quarterTurnZ_mem⟩
      ⟨thirdTurnDiagonal, thirdTurnDiagonal_mem⟩ quarterTurnZ_conj_sigmaY
      thirdTurnDiagonal_conj_sigmaZ x y
  · unfold hexagonOp
    simp only [relabel_mul, relabel_pauliY, relabel_pauliZ, Equiv.apply_symm_apply,
      linkEquiv_right_of_vertical, linkEquiv_up_of_vertical, linkEquiv_down_of_vertical]
    exact conj_linkRotation_boundary L ⟨quarterTurnZ, quarterTurnZ_mem⟩
      ⟨thirdTurnDiagonal, thirdTurnDiagonal_mem⟩ quarterTurnZ_conj_sigmaZ
      thirdTurnDiagonal_conj_sigmaY x y

/-- Any two hexagon operators commute. -/
theorem hexagonOp_comm (p q : ZMod L × ZMod (2 * L)) :
    hexagonOp L p * hexagonOp L q = hexagonOp L q * hexagonOp L p := by
  obtain ⟨X, Y, hv, hf⟩ := exists_rotations_conj_hexagonOp L
  generalize hV : tensorOp (fun e : ZMod L × ZMod L × Fin 2 =>
    if e.2.2 = 0 then (X : Matrix (ZMod 2) (ZMod 2) ℂ) else Y) = V at hv hf
  have hVV : star V * V = 1 := by
    rw [← hV]
    refine Unitary.star_mul_self_of_mem (tensorOp_mem_unitary fun e => ?_)
    split_ifs
    · exact (Matrix.mem_specialUnitaryGroup_iff.mp X.2).1
    · exact (Matrix.mem_specialUnitaryGroup_iff.mp Y.2).1
  -- the images of the hexagon operators commute
  have key : ∀ e f : ZMod L × ZMod L × Fin 2,
      Commute (V * relabel (linkEquiv L) (hexagonOp L ((linkEquiv L).symm e)) * star V)
        (V * relabel (linkEquiv L) (hexagonOp L ((linkEquiv L).symm f)) * star V) := by
    rintro ⟨x, y, t⟩ ⟨x', y', t'⟩
    fin_cases t <;> fin_cases t'
    · rw [show ((x, y, (⟨0, by decide⟩ : Fin 2)) : ZMod L × ZMod L × Fin 2) = (x, y, 0) from rfl,
        show ((x', y', (⟨0, by decide⟩ : Fin 2)) : ZMod L × ZMod L × Fin 2) = (x', y', 0) from rfl,
        hv, hv, ToricCode.vertexOp_eq_pauliXString, ToricCode.vertexOp_eq_pauliXString]
      exact commute_pauliXString _ _
    · rw [show ((x, y, (⟨0, by decide⟩ : Fin 2)) : ZMod L × ZMod L × Fin 2) = (x, y, 0) from rfl,
        show ((x', y', (⟨1, by decide⟩ : Fin 2)) : ZMod L × ZMod L × Fin 2) = (x', y', 1) from rfl,
        hv, hf, ToricCode.vertexOp_eq_pauliXString, ToricCode.plaquetteOp_eq_pauliZString]
      exact ToricCode.commute_pauliXString_starVec_pauliZString_faceVec L _ _
    · rw [show ((x, y, (⟨1, by decide⟩ : Fin 2)) : ZMod L × ZMod L × Fin 2) = (x, y, 1) from rfl,
        show ((x', y', (⟨0, by decide⟩ : Fin 2)) : ZMod L × ZMod L × Fin 2) = (x', y', 0) from rfl,
        hv, hf, ToricCode.vertexOp_eq_pauliXString, ToricCode.plaquetteOp_eq_pauliZString]
      exact (ToricCode.commute_pauliXString_starVec_pauliZString_faceVec L _ _).symm
    · rw [show ((x, y, (⟨1, by decide⟩ : Fin 2)) : ZMod L × ZMod L × Fin 2) = (x, y, 1) from rfl,
        show ((x', y', (⟨1, by decide⟩ : Fin 2)) : ZMod L × ZMod L × Fin 2) = (x', y', 1) from rfl,
        hf, hf, ToricCode.plaquetteOp_eq_pauliZString, ToricCode.plaquetteOp_eq_pauliZString]
      exact commute_pauliZString _ _
  -- conjugation by `V` after relabelling is multiplicative and injective
  have hmul : ∀ A B : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2),
      V * relabel (linkEquiv L) (A * B) * star V =
        (V * relabel (linkEquiv L) A * star V) * (V * relabel (linkEquiv L) B * star V) := by
    intro A B
    rw [relabel_mul]
    calc V * (relabel (linkEquiv L) A * relabel (linkEquiv L) B) * star V
        = V * relabel (linkEquiv L) A * 1 * relabel (linkEquiv L) B * star V := by
          simp only [mul_assoc, one_mul]
      _ = _ := by rw [← hVV]; simp only [mul_assoc]
  have hinj : ∀ A B : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2),
      V * relabel (linkEquiv L) A * star V = V * relabel (linkEquiv L) B * star V → A = B := by
    intro A B h
    have h1 : star V * (V * relabel (linkEquiv L) A * star V) * V =
        star V * (V * relabel (linkEquiv L) B * star V) * V := by rw [h]
    have h2 : ∀ C : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) →L[ℂ]
        EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2),
        star V * (V * C * star V) * V = C := by
      intro C
      calc star V * (V * C * star V) * V = (star V * V) * C * (star V * V) := by
            simp only [mul_assoc]
        _ = C := by rw [hVV, one_mul, mul_one]
    rw [h2, h2, relabel_eq_conj, relabel_eq_conj] at h1
    exact EquivLike.injective _ h1
  refine hinj _ _ ?_
  rw [hmul, hmul]
  have hp := key (linkEquiv L p) (linkEquiv L q)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hp
  exact hp.eq

/-- Some non-zero vector is fixed by all hexagon operators, so that the conditions `Q_p Ψ = Ψ`
can be met together on every torus: a vector fixed by all vertex and face operators of the toric
code is carried back to the effective spins by the rotations and the identification of the
effective spins with the links of the square lattice `Λ′`. -/
theorem exists_ne_zero_hexagonOp_fixed :
    ∃ ψ : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2), ψ ≠ 0 ∧
      ∀ p, hexagonOp L p ψ = ψ := by
  obtain ⟨X, Y, hv, hf⟩ := exists_rotations_conj_hexagonOp L
  obtain ⟨Ψ, hΨ, hA, hB⟩ := ToricCode.exists_ne_zero_fixed L
  simp only [← ToricCode.vertexOp_eq_pauliXString, ← ToricCode.plaquetteOp_eq_pauliZString]
    at hA hB
  have hU := linkRotation_mem_unitary L X Y
  unfold linkRotation at hU
  generalize tensorOp (fun e : ZMod L × ZMod L × Fin 2 =>
    if e.2.2 = 0 then (X : Matrix (ZMod 2) (ZMod 2) ℂ) else Y) = U at hv hf hU
  have h1 : star U * U = 1 := Unitary.star_mul_self_of_mem hU
  have h2 : U * star U = 1 := Unitary.mul_star_self_of_mem hU
  let W := (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    ((linkEquiv L).arrowCongr (Equiv.refl (ZMod 2)))).toContinuousLinearEquiv
  have hW : ∀ (A : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)) φ,
      relabel (linkEquiv L) A φ = W (A (W.symm φ)) := fun A φ => by
    rw [relabel_eq_conj]
    rfl
  refine ⟨W.symm (star U Ψ), fun h => hΨ ?_, fun p => ?_⟩
  · have h3 : star U Ψ = 0 := by simpa using congrArg W h
    have h4 := congrArg U h3
    rwa [← mul_apply_eq_comp, h2, one_apply_eq_self, map_zero] at h4
  · have key : ∀ T : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) →L[ℂ]
        EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2),
        U * relabel (linkEquiv L) (hexagonOp L p) * star U = T → T Ψ = Ψ →
        hexagonOp L p (W.symm (star U Ψ)) = W.symm (star U Ψ) := by
      intro T hT hTΨ
      have h3 : relabel (linkEquiv L) (hexagonOp L p) = star U * T * U := by
        rw [← hT, mul_assoc, mul_assoc, h1, mul_one, ← mul_assoc, h1, one_mul]
      have h4 : relabel (linkEquiv L) (hexagonOp L p) (star U Ψ) = star U Ψ := by
        rw [h3, mul_apply_eq_comp, mul_apply_eq_comp, ← mul_apply_eq_comp U, h2,
          one_apply_eq_self, hTΨ]
      rw [hW] at h4
      simpa using congrArg W.symm h4
    obtain ⟨⟨x, y, t⟩, rfl⟩ := (linkEquiv L).symm.surjective p
    fin_cases t
    · exact key _ (hv x y) (hA _)
    · exact key _ (hf x y) (hB _)

/-! ### The effective Hamiltonian -/

/-- The effective Hamiltonian in Kitaev's second form: the hexagons whose left `z`-link sits on a
horizontal link of `Λ′` are the vertices of `Λ′`, those whose left `z`-link sits on a vertical link
are its faces, and `H_eff = -J_eff (∑_vertices Q + ∑_faces Q)`. -/
theorem effectiveHamiltonian_eq_sum_vertices_add_sum_faces (Jx Jy Jz : ℝ) :
    effectiveHamiltonian L Jx Jy Jz =
      -((Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3)) •
        (∑ s : ZMod L × ZMod L, hexagonOp L ((linkEquiv L).symm (s.1, s.2, 0)) +
          ∑ f : ZMod L × ZMod L, hexagonOp L ((linkEquiv L).symm (f.1, f.2, 1)))) := by
  unfold effectiveHamiltonian
  rw [← (linkEquiv L).symm.sum_comp]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]

omit [NeZero L] in
/-- The opposite of a real multiple of a sum of self-adjoint elements is self-adjoint. -/
theorem star_neg_smul_sum {A : Type*} [Ring A] [StarRing A] [Module ℝ A] [StarModule ℝ A]
    {ι : Type*} (s : Finset ι) (Q : ι → A) (c : ℝ) (h : ∀ i, star (Q i) = Q i) :
    star (-(c • ∑ i ∈ s, Q i)) = -(c • ∑ i ∈ s, Q i) := by
  rw [star_neg, star_smul, star_sum]
  simp [h]

omit [NeZero L] in
/-- An element that commutes with each term commutes with a complex multiple of the sum. -/
theorem mul_smul_sum {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*} (s : Finset ι) (Q : ι → A)
    (c : ℂ) (a : A) (h : ∀ i, a * Q i = Q i * a) :
    a * (c • ∑ i ∈ s, Q i) = (c • ∑ i ∈ s, Q i) * a := by
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  simp [h]

/-- The effective Hamiltonian as a complex multiple of the sum of the hexagon operators. -/
theorem effectiveHamiltonian_eq_smul (Jx Jy Jz : ℝ) :
    effectiveHamiltonian L Jx Jy Jz =
      (-((Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3) : ℝ) : ℂ)) • ∑ p, hexagonOp L p := by
  unfold effectiveHamiltonian
  rw [← Complex.coe_smul (Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3)) (∑ p, hexagonOp L p)]
  exact (neg_smul _ _).symm

/-- The effective Hamiltonian is Hermitian. -/
theorem star_effectiveHamiltonian (Jx Jy Jz : ℝ) :
    star (effectiveHamiltonian L Jx Jy Jz) = effectiveHamiltonian L Jx Jy Jz := by
  unfold effectiveHamiltonian
  exact star_neg_smul_sum _ _ _ (star_hexagonOp L)

/-- The effective Hamiltonian depends on `J_z` through `|J_z|` only. -/
theorem effectiveHamiltonian_neg (Jx Jy Jz : ℝ) :
    effectiveHamiltonian L Jx Jy (-Jz) = effectiveHamiltonian L Jx Jy Jz := by
  unfold effectiveHamiltonian
  rw [abs_neg]

/-- The effective Hamiltonian is an energy: it is homogeneous of degree one in the three
couplings. -/
theorem effectiveHamiltonian_mul (t : ℝ) (ht : t ≠ 0) (Jx Jy Jz : ℝ) :
    effectiveHamiltonian L (t * Jx) (t * Jy) (t * Jz) = |t| • effectiveHamiltonian L Jx Jy Jz := by
  unfold effectiveHamiltonian
  have h : (t * Jx) ^ 2 * (t * Jy) ^ 2 / (16 * |t * Jz| ^ 3) =
      |t| * (Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3)) := by
    have h0 : |t| ≠ 0 := abs_ne_zero.mpr ht
    have h2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    rw [abs_mul, mul_pow, mul_pow, mul_pow, h2]
    field_simp
  rw [h, smul_neg, smul_smul]

/-- Each hexagon operator commutes with the effective Hamiltonian. -/
theorem hexagonOp_mul_effectiveHamiltonian (Jx Jy Jz : ℝ) (p : ZMod L × ZMod (2 * L)) :
    hexagonOp L p * effectiveHamiltonian L Jx Jy Jz =
      effectiveHamiltonian L Jx Jy Jz * hexagonOp L p := by
  rw [effectiveHamiltonian_eq_smul]
  exact mul_smul_sum _ _ _ _ (hexagonOp_comm L p)

/-- A state fixed by all hexagon operators has the energy `-J_eff` per hexagon, and there are
`2 L²` hexagons. -/
theorem effectiveHamiltonian_apply_of_fixed (Jx Jy Jz : ℝ)
    (ψ : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)) (h : ∀ p, hexagonOp L p ψ = ψ) :
    effectiveHamiltonian L Jx Jy Jz ψ =
      (-(2 * (L : ℝ) ^ 2 * (Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3)))) • ψ := by
  unfold effectiveHamiltonian
  simp only [_root_.neg_apply, smul_apply, sum_apply, h, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, ZMod.card]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, neg_smul]
  congr 2
  push_cast
  ring

/-- Excitations come in pairs, each of the energy `4 J_eff`. On a torus with `L ≥ 2`, in a state
fixed by all hexagon operators, `σᶻ` on one effective spin `j` changes the sign of the two hexagon
operators that have `j` as their left or right spin, and of no other: the result is an eigenvector
of the effective Hamiltonian, and its energy is `4 J_eff` above the energy `-2 L² J_eff` of the
state, that is `2 J_eff` for each of the two hexagons. -/
theorem effectiveHamiltonian_apply_pauliZ_of_fixed (hL : 2 ≤ L) (Jx Jy Jz : ℝ)
    (ψ : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)) (h : ∀ p, hexagonOp L p ψ = ψ)
    (j : ZMod L × ZMod (2 * L)) :
    effectiveHamiltonian L Jx Jy Jz (pauliZ j ψ) =
      (-(2 * (L : ℝ) ^ 2 * (Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3))) +
        4 * (Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3))) • pauliZ j ψ := by
  have hne : j - (1, 0) ≠ j := by
    have : Fact (1 < L) := ⟨hL⟩
    intro h0
    have h1 := congrArg Prod.fst h0
    simp at h1
  have key : ∀ p, hexagonOp L p (pauliZ j ψ) =
      ((1 : ℂ) - 2 * (if p = j then 1 else 0) - 2 * (if p = j - (1, 0) then 1 else 0)) •
        pauliZ j ψ := by
    intro p
    by_cases h1 : p = j
    · subst h1
      have h2 := DFunLike.congr_fun (hexagonOp_mul_pauliZ_left L hL p) ψ
      rw [mul_apply_eq_comp, _root_.neg_apply, mul_apply_eq_comp, h] at h2
      rw [h2, if_pos rfl, if_neg (Ne.symm hne)]
      module
    · by_cases h2 : p = j - (1, 0)
      · have h3 : j = p + (1, 0) := by rw [h2, sub_add_cancel]
        subst h3
        have h4 := DFunLike.congr_fun (hexagonOp_mul_pauliZ_right L hL p) ψ
        rw [mul_apply_eq_comp, _root_.neg_apply, mul_apply_eq_comp, h] at h4
        rw [h4, if_neg h1, if_pos h2]
        module
      · have h3 : j ≠ p + (1, 0) := fun h3 => h2 (by rw [h3, add_sub_cancel_right])
        have h4 := DFunLike.congr_fun (hexagonOp_mul_pauliZ_of_ne L p j (Ne.symm h1) h3) ψ
        rw [mul_apply_eq_comp, mul_apply_eq_comp, h] at h4
        rw [h4, if_neg h1, if_neg h2]
        module
  unfold effectiveHamiltonian
  simp only [_root_.neg_apply, smul_apply, sum_apply, key, ← Finset.sum_smul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card]
  rw [← Complex.coe_smul, smul_smul, ← neg_smul, ← Complex.coe_smul]
  congr 1
  push_cast
  ring

/-- The effective Hamiltonian as minus the sum of the hexagon operators, each with the coupling
`J_eff`. -/
theorem effectiveHamiltonian_eq_neg_sum (Jx Jy Jz : ℝ) :
    effectiveHamiltonian L Jx Jy Jz =
      -∑ p, ((Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3) : ℝ) : ℂ) • hexagonOp L p := by
  rw [effectiveHamiltonian_eq_smul, ← Finset.smul_sum]
  exact neg_smul _ (∑ p, hexagonOp L p)

/-- For non-zero couplings the least eigenvalue of the effective Hamiltonian is `-2 L² J_eff`,
that is `-J_eff` for each of the `2 L²` hexagons. -/
theorem isLeast_eigenvalue_effectiveHamiltonian (Jx Jy Jz : ℝ) (hx : Jx ≠ 0) (hy : Jy ≠ 0)
    (hz : Jz ≠ 0) :
    IsLeast {μ : ℝ | Module.End.HasEigenvalue
        (effectiveHamiltonian L Jx Jy Jz :
          EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →ₗ[ℂ]
            EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)) (μ : ℂ)}
      (-(2 * (L : ℝ) ^ 2 * (Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3)))) := by
  have hJ : 0 < Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3) := by positivity
  have h := isLeast_eigenvalue_neg_sum_smul (fun _ : ZMod L × ZMod (2 * L) =>
    Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3)) (fun _ => hJ) (hexagonOp L) (norm_hexagonOp_apply L)
    (exists_ne_zero_hexagonOp_fixed L)
  rw [← effectiveHamiltonian_eq_neg_sum] at h
  convert h using 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  push_cast
  ring

/-- Formula (40) on the effective spins: for non-zero couplings the ground states of the effective
Hamiltonian, its eigenvectors with the least eigenvalue `-2 L² J_eff`, are exactly the vectors
fixed by every hexagon operator. A ground state minimises each term of the Hamiltonian
separately. -/
theorem effectiveHamiltonian_apply_eq_iff_fixed (Jx Jy Jz : ℝ) (hx : Jx ≠ 0) (hy : Jy ≠ 0)
    (hz : Jz ≠ 0) (ψ : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)) :
    effectiveHamiltonian L Jx Jy Jz ψ =
        (-(2 * (L : ℝ) ^ 2 * (Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3)))) • ψ ↔
      ∀ p, hexagonOp L p ψ = ψ := by
  have hJ : 0 < Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3) := by positivity
  have h := groundSpace_neg_sum_smul (fun _ : ZMod L × ZMod (2 * L) =>
    Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3)) (fun _ => hJ) (hexagonOp L) (norm_hexagonOp_apply L)
    (star_hexagonOp L) (exists_ne_zero_hexagonOp_fixed L)
  rw [← effectiveHamiltonian_eq_neg_sum, groundSpace_eq_of_isLeast _
    (star_effectiveHamiltonian L Jx Jy Jz) _
    (isLeast_eigenvalue_effectiveHamiltonian L Jx Jy Jz hx hy hz)] at h
  have h' := Set.ext_iff.mp h ψ
  simp only [SetLike.mem_coe, Module.End.mem_eigenspace_iff, Set.mem_ofPred_eq,
    ContinuousLinearMap.coe_coe] at h'
  rw [← h', Complex.coe_smul]

/-- Formula (39) for the whole Hamiltonian: there are two spin rotations `X` and `Y` such that the
product of `X` on every horizontal link and `Y` on every vertical link of the square lattice `Λ′`
conjugates the effective Hamiltonian, carried to these links, into `-J_eff (∑_s A_s + ∑_p B_p)`,
the sums running over the vertex operators `A_s` and the face operators `B_p` of the toric
code. -/
theorem exists_rotations_conj_effectiveHamiltonian (Jx Jy Jz : ℝ) :
    ∃ X Y : Matrix.specialUnitaryGroup (ZMod 2) ℂ,
      tensorOp (fun e : ZMod L × ZMod L × Fin 2 =>
          if e.2.2 = 0 then (X : Matrix (ZMod 2) (ZMod 2) ℂ) else Y) *
        relabel (linkEquiv L) (effectiveHamiltonian L Jx Jy Jz) *
        star (tensorOp (fun e : ZMod L × ZMod L × Fin 2 =>
          if e.2.2 = 0 then (X : Matrix (ZMod 2) (ZMod 2) ℂ) else Y)) =
      -((Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3)) •
        (∑ s : ZMod L × ZMod L, ToricCode.vertexOp L s +
          ∑ p : ZMod L × ZMod L, ToricCode.plaquetteOp L p)) := by
  refine ⟨⟨quarterTurnZ, quarterTurnZ_mem⟩, ⟨thirdTurnDiagonal, thirdTurnDiagonal_mem⟩, ?_⟩
  have h := conj_linkRotation_relabel_effectiveHamiltonian L ⟨quarterTurnZ, quarterTurnZ_mem⟩
    ⟨thirdTurnDiagonal, thirdTurnDiagonal_mem⟩ quarterTurnZ_conj_sigmaY quarterTurnZ_conj_sigmaZ
    thirdTurnDiagonal_conj_sigmaZ thirdTurnDiagonal_conj_sigmaY Jx Jy Jz
  unfold linkRotation ToricCode.hamiltonian at h
  rw [h, smul_add, neg_add, sub_eq_add_neg]

/-- On the `1 × 1` torus both hexagon operators are the identity and the effective Hamiltonian is
the scalar `-2 J_eff`. -/
theorem effectiveHamiltonian_one (Jx Jy Jz : ℝ) :
    effectiveHamiltonian 1 Jx Jy Jz = -((2 * (Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3))) • 1) := by
  unfold effectiveHamiltonian
  simp only [hexagonOp_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 2
  push_cast
  ring

/-! ### The fourth order of perturbation theory -/

/-- The computation behind formula (37): on a torus with `L ≥ 3`, the fourth-order term
`Υ† V G₀′ V G₀′ V G₀′ V Υ` of the self-energy of the honeycomb model is a constant plus the
effective Hamiltonian. Here `Υ` is the embedding of the effective spins onto the ground states of
the main part of the Hamiltonian, `V` is the perturbation (the Hamiltonian with `J_z = 0`) and
`G₀′ = G₀′(E₀)` is the Green function on the excited states, at the ground state energy `E₀` of
the main part. -/
theorem fourthOrder_eq_const_add_effectiveHamiltonian (hL : 3 ≤ L) (Jx Jy Jz : ℝ) :
    ∃ c : ℝ, (ContinuousLinearMap.adjoint (embedding L Jz)).comp
        ((hamiltonian L Jx Jy 0 * excitedGreen L Jz (groundEnergy L Jz) *
          hamiltonian L Jx Jy 0 * excitedGreen L Jz (groundEnergy L Jz) *
          hamiltonian L Jx Jy 0 * excitedGreen L Jz (groundEnergy L Jz) *
          hamiltonian L Jx Jy 0).comp (embedding L Jz)) =
      c • 1 + effectiveHamiltonian L Jx Jy Jz :=
  exists_fourthOrder_eq_effectiveHamiltonian L hL Jx Jy Jz

/-- The effective Hamiltonian is the first term of the perturbation theory that is not a constant.
On a torus with `L ≥ 3` the terms `H_eff^(n)` of order one, two and three have the values of the
paper: `0`, the constant `-N (J_x² + J_y²) / (4 |J_z|)` with `N = 2 L²`, and `0`; the term of order
four is a constant plus the effective Hamiltonian. -/
theorem perturbationTerm_orders (hL : 3 ≤ L) (Jx Jy Jz : ℝ) :
    perturbationTerm L Jx Jy Jz 1 = 0 ∧
    perturbationTerm L Jx Jy Jz 2 =
      (-(2 * (L : ℝ) ^ 2 * ((Jx ^ 2 + Jy ^ 2) / (4 * |Jz|)))) • 1 ∧
    perturbationTerm L Jx Jy Jz 3 = 0 ∧
    ∃ c : ℝ, perturbationTerm L Jx Jy Jz 4 = c • 1 + effectiveHamiltonian L Jx Jy Jz :=
  ⟨PerturbationTheoryTest.perturbationTerm_one L Jx Jy Jz,
    PerturbationTheoryTest.perturbationTerm_two L (by omega) Jx Jy Jz,
    PerturbationTheoryTest.perturbationTerm_three L Jx Jy Jz,
    PerturbationTheoryTest.perturbationTerm_four L hL Jx Jy Jz⟩

end EffectiveModelTest

end Honeycomb
