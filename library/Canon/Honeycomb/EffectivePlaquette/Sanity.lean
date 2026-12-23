/-
Tests for the effective plaquette operator of the honeycomb model on the lattice of `z`-links.
-/
import Canon.Honeycomb.EffectivePlaquette
import Canon.Honeycomb.PerturbationTheory
import Canon.Lemmas.Honeycomb.FourthOrder
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Tests for `Honeycomb.effectivePlaquetteOp`

* The Pauli operators on wave functions: their values, `σ² = 1`, the products
  `σˣ σʸ = i σᶻ`, `σʸ σᶻ = i σˣ`, `σᶻ σˣ = i σʸ` at one spin, anticommutation at one spin and
  commutation at two different spins.  For finitely many spins they are the Pauli operators
  `Quantum.pauliX`, `Quantum.pauliY`, `Quantum.pauliZ` of the register of qubits.
* On the infinite lattice (`L = M = 0`, where `ZMod 0 = ℤ`): the four spins of a hexagon are
  different; the value of `Q_p ψ` at a configuration; `Q_p` is an involution; it commutes with
  `σʸ` of its left and right spins and with `σᶻ` of its upper and lower spins, anticommutes with
  the other Pauli operators of the left and of the upper spin, and commutes with the Pauli
  operators of every other spin; `Q_p` commutes with the operators of the hexagons to its right
  and to its upper right.
* Link: on the periodic lattice `ZMod L × ZMod (2 * L)` it is the operator `Honeycomb.hexagonOp`.
* In the honeycomb model on that periodic lattice, with the two spins of each `z`-link:
  `W_p Υ = Υ Q_p`, the plaquette operator `W_p = σˣ σʸ σᶻ σˣ σʸ σᶻ` of the model acts on the
  ground states of the main part `-J_z ∑ σᶻ σᶻ` of the Hamiltonian as `Q_p` on the effective
  spins, for either sign of `J_z`; and for `L ≥ 3` the term of fourth order of the perturbation
  theory is a constant minus `(J_x² J_y² / (16 |J_z|³)) ∑_p Q_p`.
-/

namespace Honeycomb.EffectivePlaquetteSanity

/-! ### The Pauli operators on wave functions -/


/-- `σˣ` flips the spin `e`. -/
theorem waveX_apply {ι : Type*} [DecidableEq ι] (e : ι) (ψ : (ι → ZMod 2) → ℂ)
    (x : ι → ZMod 2) : waveX e ψ x = ψ (x + Pi.single e 1) :=
  rfl

/-- `σᶻ` multiplies the amplitude of `x` by `1` if the spin `e` is up in `x` and by `-1` if it
is down. -/
theorem waveZ_apply {ι : Type*} (e : ι) (ψ : (ι → ZMod 2) → ℂ) (x : ι → ZMod 2) :
    waveZ e ψ x = (if x e = 0 then 1 else -1) * ψ x :=
  rfl

/-- `σʸ` flips the spin `e` and multiplies the amplitude by `-i` if the spin `e` is up in `x`
and by `i` if it is down. -/
theorem waveY_apply {ι : Type*} [DecidableEq ι] (e : ι) (ψ : (ι → ZMod 2) → ℂ)
    (x : ι → ZMod 2) :
    waveY e ψ x = (if x e = 0 then -Complex.I else Complex.I) * ψ (x + Pi.single e 1) := by
  have h : waveY e ψ x = Complex.I * ((if (x + Pi.single e 1 : ι → ZMod 2) e = 0 then 1 else -1) *
      ψ (x + Pi.single e 1)) := rfl
  rw [h, Pi.add_apply, Pi.single_eq_same]
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (x e) with h0 | h0 <;> rw [h0]
  · simp
  · rw [if_pos (by decide), if_neg (by decide)]
    ring

/-- The Pauli operators are involutions. -/
theorem wave_mul_self {ι : Type*} [DecidableEq ι] (e : ι) :
    waveX e * waveX e = 1 ∧ waveY e * waveY e = 1 ∧ waveZ e * waveZ e = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> refine LinearMap.ext fun ψ => funext fun x => ?_
  · rw [Module.End.mul_apply, waveX_apply, waveX_apply, add_assoc, ZModModule.add_self, add_zero]
    rfl
  · rw [Module.End.mul_apply, waveY_apply, waveY_apply, Pi.add_apply, Pi.single_eq_same,
      add_assoc, ZModModule.add_self, add_zero]
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (x e) with h0 | h0 <;> rw [h0]
    · rw [if_pos rfl, if_neg (by decide), ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      rfl
    · rw [if_neg (by decide), if_pos (by decide), ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg,
        one_mul]
      rfl
  · rw [Module.End.mul_apply, waveZ_apply, waveZ_apply, ← mul_assoc]
    split_ifs <;> simp

/-- At one spin, `σˣ σʸ = i σᶻ`, `σʸ σᶻ = i σˣ` and `σᶻ σˣ = i σʸ`. -/
theorem wave_mul_cyclic {ι : Type*} [DecidableEq ι] (e : ι) :
    waveX e * waveY e = Complex.I • waveZ e ∧ waveY e * waveZ e = Complex.I • waveX e ∧
      waveZ e * waveX e = Complex.I • waveY e := by
  refine ⟨?_, ?_, ?_⟩ <;> refine LinearMap.ext fun ψ => funext fun x => ?_
  · rw [Module.End.mul_apply, waveX_apply, waveY_apply, LinearMap.smul_apply, Pi.smul_apply,
      waveZ_apply, Pi.add_apply, Pi.single_eq_same, add_assoc, ZModModule.add_self, add_zero,
      smul_eq_mul]
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (x e) with h0 | h0 <;> rw [h0]
    · rw [if_neg (by decide), if_pos rfl, one_mul]
    · rw [if_pos (by decide), if_neg (by decide)]
      ring
  · rw [Module.End.mul_apply, waveY_apply, waveZ_apply, LinearMap.smul_apply, Pi.smul_apply,
      waveX_apply, Pi.add_apply, Pi.single_eq_same, smul_eq_mul]
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (x e) with h0 | h0 <;> rw [h0]
    · rw [if_pos rfl, if_neg (by decide)]
      ring
    · rw [if_neg (by decide), if_pos (by decide), one_mul]
  · rw [Module.End.mul_apply, waveZ_apply, waveX_apply, LinearMap.smul_apply, Pi.smul_apply,
      waveY_apply, smul_eq_mul]
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (x e) with h0 | h0 <;> rw [h0]
    · rw [if_pos rfl, if_pos rfl, one_mul, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    · rw [if_neg (by decide), if_neg (by decide), ← mul_assoc, Complex.I_mul_I]

/-- Flipping the spin `e` does not change the other spins. -/
theorem add_single_apply_of_ne {ι : Type*} [DecidableEq ι] {e f : ι} (h : f ≠ e)
    (x : ι → ZMod 2) : (x + Pi.single e 1 : ι → ZMod 2) f = x f := by
  rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

/-- The Pauli operators of two different spins commute; so do `σˣ` and `σˣ`, `σʸ` and `σʸ`,
`σᶻ` and `σᶻ` of any two spins. -/
theorem wave_commute {ι : Type*} [DecidableEq ι] (e f : ι) :
    Commute (waveX e) (waveX f) ∧ Commute (waveY e) (waveY f) ∧ Commute (waveZ e) (waveZ f) ∧
      (e ≠ f → Commute (waveX e) (waveY f) ∧ Commute (waveY e) (waveZ f) ∧
        Commute (waveZ e) (waveX f)) := by
  have hXX : Commute (waveX e) (waveX f) := LinearMap.ext fun ψ => funext fun x => by
    rw [Module.End.mul_apply, Module.End.mul_apply, waveX_apply, waveX_apply, waveX_apply,
      waveX_apply, add_right_comm]
  have hZZ : Commute (waveZ e) (waveZ f) := LinearMap.ext fun ψ => funext fun x => by
    rw [Module.End.mul_apply, Module.End.mul_apply, waveZ_apply, waveZ_apply, waveZ_apply,
      waveZ_apply, mul_left_comm]
  have hXZ : ∀ a b : ι, a ≠ b → Commute (waveX a) (waveZ b) := fun a b hab =>
    LinearMap.ext fun ψ => funext fun x => by
      rw [Module.End.mul_apply, Module.End.mul_apply, waveX_apply, waveZ_apply, waveZ_apply,
        waveX_apply, add_single_apply_of_ne hab.symm]
  have hYY : Commute (waveY e) (waveY f) := by
    by_cases h : e = f
    · rw [h]
    · exact ((hXX.mul_right (hXZ e f h)).mul_left
        ((hXZ f e (Ne.symm h)).symm.mul_right hZZ)).smul_left _ |>.smul_right _
  refine ⟨hXX, hYY, hZZ, fun h => ⟨?_, ?_, ?_⟩⟩
  · exact (hXX.mul_right (hXZ e f h)).smul_right _
  · exact ((hXZ e f h).mul_left hZZ).smul_left _
  · exact (hXZ f e (Ne.symm h)).symm

/-- At one spin the three Pauli operators anticommute. -/
theorem wave_anticommute {ι : Type*} [DecidableEq ι] (e : ι) :
    waveX e * waveY e = -(waveY e * waveX e) ∧ waveY e * waveZ e = -(waveZ e * waveY e) ∧
      waveZ e * waveX e = -(waveX e * waveZ e) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine LinearMap.ext fun ψ => funext fun x => ?_
  · rw [LinearMap.neg_apply, Pi.neg_apply, Module.End.mul_apply, Module.End.mul_apply, waveX_apply,
      waveY_apply, waveY_apply, waveX_apply, Pi.add_apply, Pi.single_eq_same]
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (x e) with h0 | h0 <;> rw [h0]
    · rw [if_neg (by decide), if_pos rfl, neg_mul, neg_neg]
    · rw [if_pos (by decide), if_neg (by decide), neg_mul]
  · rw [LinearMap.neg_apply, Pi.neg_apply, Module.End.mul_apply, Module.End.mul_apply, waveY_apply,
      waveZ_apply, waveZ_apply, waveY_apply, Pi.add_apply, Pi.single_eq_same]
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (x e) with h0 | h0 <;> rw [h0]
    · rw [if_pos rfl, if_neg (by decide), if_pos rfl]
      ring
    · rw [if_neg (by decide), if_pos (by decide), if_neg (by decide)]
      ring
  · rw [LinearMap.neg_apply, Pi.neg_apply, Module.End.mul_apply, Module.End.mul_apply, waveZ_apply,
      waveX_apply, waveX_apply, waveZ_apply, Pi.add_apply, Pi.single_eq_same]
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (x e) with h0 | h0 <;> rw [h0]
    · rw [if_pos rfl, if_neg (by decide)]
      ring
    · rw [if_neg (by decide), if_pos (by decide)]
      ring

/-! ### The link with the Pauli operators of a finite register -/

/-- For finitely many spins, the wave functions are the vectors of the register
`EuclideanSpace ℂ (ι → ZMod 2)`, and the three Pauli operators on wave functions are the Pauli
operators `Quantum.pauliX`, `Quantum.pauliY`, `Quantum.pauliZ` of the register. -/
theorem wave_ofLp {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι)
    (v : EuclideanSpace ℂ (ι → ZMod 2)) :
    waveX e v.ofLp = (Quantum.pauliX e v).ofLp ∧ waveY e v.ofLp = (Quantum.pauliY e v).ofLp ∧
      waveZ e v.ofLp = (Quantum.pauliZ e v).ofLp := by
  have key : ∀ x y : ι → ZMod 2, x = y + Pi.single e 1 ↔ y = x + Pi.single e 1 := by
    intro x y
    constructor <;> rintro rfl <;> rw [add_assoc, ZModModule.add_self, add_zero]
  refine ⟨?_, ?_, ?_⟩ <;> funext x
  · rw [waveX_apply, Quantum.pauliX, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single (x + Pi.single e 1)]
    · rw [Matrix.of_apply, if_pos ((key _ _).mpr rfl), one_mul]
    · intro y _ hy
      rw [Matrix.of_apply, if_neg (fun h => hy ((key _ _).mp h)), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [waveY_apply, Quantum.pauliY, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single (x + Pi.single e 1)]
    · rw [Matrix.of_apply, if_pos ((key _ _).mpr rfl), Pi.add_apply, Pi.single_eq_same]
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (x e) with h0 | h0 <;> rw [h0]
      · rw [if_pos rfl, if_neg (by decide)]
      · rw [if_neg (by decide), if_pos (by decide)]
    · intro y _ hy
      rw [Matrix.of_apply, if_neg (fun h => hy ((key _ _).mp h)), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [waveZ_apply, Quantum.pauliZ, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

/-! ### The plaquette operator on the infinite lattice -/

/-- The four spins of a hexagon of the infinite lattice are different. -/
theorem sites_ne (p : ZMod 0 × ZMod 0) :
    p + (1, 0) ≠ p ∧ p + (1, 1) ≠ p ∧ p - (0, 1) ≠ p ∧ p + (1, 1) ≠ p + (1, 0) ∧
      p - (0, 1) ≠ p + (1, 0) ∧ p - (0, 1) ≠ p + (1, 1) := by
  have h1 : (1 : ZMod 0) ≠ 0 := by decide
  refine ⟨fun h => h1 ?_, fun h => h1 ?_, fun h => h1 ?_, fun h => h1 ?_, fun h => h1 ?_,
    fun h => h1 ?_⟩
  · exact add_eq_left.mp (congrArg Prod.fst h)
  · exact add_eq_left.mp (congrArg Prod.fst h)
  · exact sub_eq_self.mp (congrArg Prod.snd h)
  · have h2 : p.2 + 1 = p.2 + 0 := congrArg Prod.snd h
    exact add_left_cancel h2
  · have h2 : p.1 - 0 = p.1 + 1 := congrArg Prod.fst h
    rw [sub_zero] at h2
    exact left_eq_add.mp h2
  · have h2 : p.1 - 0 = p.1 + 1 := congrArg Prod.fst h
    rw [sub_zero] at h2
    exact left_eq_add.mp h2

/-- The action of `Q_p` on a wave function of the infinite lattice: it flips the left and right
spins of the hexagon, and multiplies the amplitude by `∓i` for each of these two spins (`-i` if
it is up, `i` if it is down) and by `±1` for the upper and for the lower spin (`1` if it is up,
`-1` if it is down). -/
theorem effectivePlaquetteOp_apply (p : ZMod 0 × ZMod 0) (ψ : (ZMod 0 × ZMod 0 → ZMod 2) → ℂ)
    (x : ZMod 0 × ZMod 0 → ZMod 2) :
    effectivePlaquetteOp 0 0 p ψ x =
      (if x p = 0 then -Complex.I else Complex.I) *
        (if x (p + (1, 0)) = 0 then -Complex.I else Complex.I) *
        (if x (p + (1, 1)) = 0 then 1 else -1) * (if x (p - (0, 1)) = 0 then 1 else -1) *
        ψ (x + Pi.single p 1 + Pi.single (p + (1, 0)) 1) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := sites_ne p
  have h : effectivePlaquetteOp 0 0 p ψ x =
      waveY p (waveY (p + (1, 0)) (waveZ (p + (1, 1)) (waveZ (p - (0, 1)) ψ))) x := rfl
  rw [h, waveY_apply, waveY_apply, waveZ_apply, waveZ_apply, add_single_apply_of_ne h1,
    add_single_apply_of_ne h4, add_single_apply_of_ne h2, add_single_apply_of_ne h5,
    add_single_apply_of_ne h3]
  ring

/-- If `t` anticommutes with `a` and commutes with `b`, it anticommutes with `a * b`. -/
theorem anticomm_mul_left {R : Type*} [Ring R] {a b t : R} (ha : a * t = -(t * a))
    (hb : Commute b t) : a * b * t = -(t * (a * b)) := by
  rw [mul_assoc, hb.eq, ← mul_assoc, ha, neg_mul, mul_assoc]

/-- If `t` commutes with `a` and anticommutes with `b`, it anticommutes with `a * b`. -/
theorem anticomm_mul_right {R : Type*} [Ring R] {a b t : R} (ha : Commute a t)
    (hb : b * t = -(t * b)) : a * b * t = -(t * (a * b)) := by
  rw [mul_assoc, hb, mul_neg, ← mul_assoc, ha.eq, mul_assoc]

/-- On the infinite lattice `Q_p` is an involution. -/
theorem effectivePlaquetteOp_mul_self (p : ZMod 0 × ZMod 0) :
    effectivePlaquetteOp 0 0 p * effectivePlaquetteOp 0 0 p = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sites_ne p
  have hab : Commute (waveY p) (waveY (p + (1, 0))) := (wave_commute _ _).2.1
  have hac : Commute (waveY p) (waveZ (p + (1, 1))) := ((wave_commute _ _).2.2.2 h2.symm).2.1
  have had : Commute (waveY p) (waveZ (p - (0, 1))) := ((wave_commute _ _).2.2.2 h3.symm).2.1
  have hbc : Commute (waveY (p + (1, 0))) (waveZ (p + (1, 1))) :=
    ((wave_commute _ _).2.2.2 h4.symm).2.1
  have hbd : Commute (waveY (p + (1, 0))) (waveZ (p - (0, 1))) :=
    ((wave_commute _ _).2.2.2 h5.symm).2.1
  have hcd : Commute (waveZ (p + (1, 1))) (waveZ (p - (0, 1))) := (wave_commute _ _).2.2.1
  have hd : Commute (waveZ (p - (0, 1))) (waveY p * waveY (p + (1, 0)) * waveZ (p + (1, 1))) :=
    (had.symm.mul_right hbd.symm).mul_right hcd.symm
  have hc : Commute (waveZ (p + (1, 1))) (waveY p * waveY (p + (1, 0))) :=
    hac.symm.mul_right hbc.symm
  have h : effectivePlaquetteOp 0 0 p =
      waveY p * waveY (p + (1, 0)) * waveZ (p + (1, 1)) * waveZ (p - (0, 1)) := rfl
  have s1 : waveY p * waveY p = 1 := (wave_mul_self p).2.1
  have s2 : waveY (p + (1, 0)) * waveY (p + (1, 0)) = 1 := (wave_mul_self _).2.1
  have s3 : waveZ (p + (1, 1)) * waveZ (p + (1, 1)) = 1 := (wave_mul_self _).2.2
  have s4 : waveZ (p - (0, 1)) * waveZ (p - (0, 1)) = 1 := (wave_mul_self _).2.2
  rw [h, hd.mul_mul_mul_comm, hc.mul_mul_mul_comm, hab.symm.mul_mul_mul_comm, s1, s2, s3, s4,
    one_mul, one_mul, one_mul]

/-- On the infinite lattice `Q_p` commutes with the Pauli operator that it has at each of its
four spins: `σʸ` at the left and right spins, `σᶻ` at the upper and lower spins. -/
theorem effectivePlaquetteOp_commute (p : ZMod 0 × ZMod 0) :
    Commute (effectivePlaquetteOp 0 0 p) (waveY p) ∧
      Commute (effectivePlaquetteOp 0 0 p) (waveY (p + (1, 0))) ∧
      Commute (effectivePlaquetteOp 0 0 p) (waveZ (p + (1, 1))) ∧
      Commute (effectivePlaquetteOp 0 0 p) (waveZ (p - (0, 1))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sites_ne p
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((((wave_commute _ _).2.1.mul_left (wave_commute _ _).2.1).mul_left
      ((wave_commute _ _).2.2.2 h2.symm).2.1.symm).mul_left
      ((wave_commute _ _).2.2.2 h3.symm).2.1.symm)
  · exact ((((wave_commute _ _).2.1.mul_left (wave_commute _ _).2.1).mul_left
      ((wave_commute _ _).2.2.2 h4.symm).2.1.symm).mul_left
      ((wave_commute _ _).2.2.2 h5.symm).2.1.symm)
  · exact ((((wave_commute _ _).2.2.2 h2.symm).2.1.mul_left
      ((wave_commute _ _).2.2.2 h4.symm).2.1).mul_left (wave_commute _ _).2.2.1).mul_left
      (wave_commute _ _).2.2.1
  · exact ((((wave_commute _ _).2.2.2 h3.symm).2.1.mul_left
      ((wave_commute _ _).2.2.2 h5.symm).2.1).mul_left (wave_commute _ _).2.2.1).mul_left
      (wave_commute _ _).2.2.1

/-- On the infinite lattice `Q_p` anticommutes with `σˣ` and `σᶻ` of its left spin, with `σᶻ`
of its right spin, and with `σˣ` and `σʸ` of its upper spin: it has `σʸ` on the left and on the
right, and `σᶻ` above. -/
theorem effectivePlaquetteOp_anticommute (p : ZMod 0 × ZMod 0) :
    effectivePlaquetteOp 0 0 p * waveX p = -(waveX p * effectivePlaquetteOp 0 0 p) ∧
      effectivePlaquetteOp 0 0 p * waveZ p = -(waveZ p * effectivePlaquetteOp 0 0 p) ∧
      effectivePlaquetteOp 0 0 p * waveX (p + (1, 1)) =
        -(waveX (p + (1, 1)) * effectivePlaquetteOp 0 0 p) ∧
      effectivePlaquetteOp 0 0 p * waveY (p + (1, 1)) =
        -(waveY (p + (1, 1)) * effectivePlaquetteOp 0 0 p) ∧
      effectivePlaquetteOp 0 0 p * waveZ (p + (1, 0)) =
        -(waveZ (p + (1, 0)) * effectivePlaquetteOp 0 0 p) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sites_ne p
  have a1 : waveY p * waveX p = -(waveX p * waveY p) := by
    rw [(wave_anticommute p).1, neg_neg]
  have a2 : waveZ (p + (1, 1)) * waveY (p + (1, 1)) =
      -(waveY (p + (1, 1)) * waveZ (p + (1, 1))) := by
    rw [(wave_anticommute _).2.1, neg_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact anticomm_mul_left (anticomm_mul_left (anticomm_mul_left a1
      ((wave_commute _ _).2.2.2 h1.symm).1.symm) ((wave_commute _ _).2.2.2 h2).2.2)
      ((wave_commute _ _).2.2.2 h3).2.2
  · exact anticomm_mul_left (anticomm_mul_left (anticomm_mul_left (wave_anticommute p).2.1
      ((wave_commute _ _).2.2.2 h1).2.1) (wave_commute _ _).2.2.1) (wave_commute _ _).2.2.1
  · exact anticomm_mul_left (anticomm_mul_right
      (((wave_commute _ _).2.2.2 h2).1.symm.mul_left ((wave_commute _ _).2.2.2 h4).1.symm)
      (wave_anticommute _).2.2) ((wave_commute _ _).2.2.2 h6).2.2
  · exact anticomm_mul_left (anticomm_mul_right
      ((wave_commute _ _).2.1.mul_left (wave_commute _ _).2.1) a2)
      ((wave_commute _ _).2.2.2 h6.symm).2.1.symm
  · exact anticomm_mul_left (anticomm_mul_left (anticomm_mul_right
      ((wave_commute _ _).2.2.2 h1.symm).2.1 (wave_anticommute _).2.1)
      (wave_commute _ _).2.2.1) (wave_commute _ _).2.2.1

/-- On the infinite lattice `Q_p` acts as the identity on the spins outside the hexagon: it
commutes with the Pauli operators of every spin other than its four spins. -/
theorem effectivePlaquetteOp_commute_of_ne (p e : ZMod 0 × ZMod 0) (h0 : e ≠ p)
    (h1 : e ≠ p + (1, 0)) (h2 : e ≠ p + (1, 1)) (h3 : e ≠ p - (0, 1)) :
    Commute (effectivePlaquetteOp 0 0 p) (waveX e) ∧
      Commute (effectivePlaquetteOp 0 0 p) (waveY e) ∧
      Commute (effectivePlaquetteOp 0 0 p) (waveZ e) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (((((wave_commute _ _).2.2.2 h0).1.symm.mul_left
      ((wave_commute _ _).2.2.2 h1).1.symm).mul_left
      ((wave_commute _ _).2.2.2 h2.symm).2.2).mul_left ((wave_commute _ _).2.2.2 h3.symm).2.2)
  · exact ((((wave_commute _ _).2.1.mul_left (wave_commute _ _).2.1).mul_left
      ((wave_commute _ _).2.2.2 h2).2.1.symm).mul_left ((wave_commute _ _).2.2.2 h3).2.1.symm)
  · exact (((((wave_commute _ _).2.2.2 h0.symm).2.1.mul_left
      ((wave_commute _ _).2.2.2 h1.symm).2.1).mul_left (wave_commute _ _).2.2.1).mul_left
      (wave_commute _ _).2.2.1)

/-- On the infinite lattice the operators of a hexagon and of the hexagon to its right commute:
they share one spin, on which both have `σʸ`. -/
theorem effectivePlaquetteOp_commute_right (p : ZMod 0 × ZMod 0) :
    Commute (effectivePlaquetteOp 0 0 p) (effectivePlaquetteOp 0 0 (p + (1, 0))) := by
  have h1 : (1 : ZMod 0) ≠ 0 := by decide
  have n1 : p + (1, 0) + (1, 1) ≠ p := fun h => by
    have h2 : p.2 + 0 + 1 = p.2 := congrArg Prod.snd h
    rw [add_zero] at h2
    exact h1 (add_eq_left.mp h2)
  have n2 : p + (1, 0) - (0, 1) ≠ p := fun h => by
    have h2 : p.1 + 1 - 0 = p.1 := congrArg Prod.fst h
    rw [sub_zero] at h2
    exact h1 (add_eq_left.mp h2)
  have n3 : p + (1, 0) + (1, 1) ≠ p + (1, 0) := fun h =>
    h1 (add_eq_left.mp (congrArg Prod.fst h))
  have n4 : p + (1, 0) - (0, 1) ≠ p + (1, 0) := fun h => by
    have h2 : p.2 + 0 - 1 = p.2 + 0 := congrArg Prod.snd h
    exact h1 (sub_eq_self.mp h2)
  have n5 : p + (1, 0) ≠ p + (1, 1) := fun h => by
    have h2 : p.2 + 0 = p.2 + 1 := congrArg Prod.snd h
    exact h1 (add_left_cancel h2).symm
  have n6 : p + (1, 0) + (1, 0) ≠ p + (1, 1) := fun h => by
    have h2 : p.2 + 0 + 0 = p.2 + 1 := congrArg Prod.snd h
    rw [add_zero] at h2
    exact h1 (add_left_cancel h2).symm
  have n7 : p + (1, 0) ≠ p - (0, 1) := fun h => by
    have h2 : p.1 + 1 = p.1 - 0 := congrArg Prod.fst h
    rw [sub_zero] at h2
    exact h1 (add_eq_left.mp h2)
  have n8 : p + (1, 0) + (1, 0) ≠ p - (0, 1) := fun h => by
    have h2 : p.2 + 0 + 0 = p.2 - 1 := congrArg Prod.snd h
    rw [add_zero, add_zero] at h2
    exact h1 (sub_eq_self.mp h2.symm)
  have key : ∀ t : Module.End ℂ ((ZMod 0 × ZMod 0 → ZMod 2) → ℂ),
      Commute (waveY p) t → Commute (waveY (p + (1, 0))) t → Commute (waveZ (p + (1, 1))) t →
      Commute (waveZ (p - (0, 1))) t → Commute (effectivePlaquetteOp 0 0 p) t :=
    fun t ha hb hc hd => ((ha.mul_left hb).mul_left hc).mul_left hd
  refine (((Commute.mul_right ?_ ?_).mul_right ?_).mul_right ?_)
  · exact key _ (wave_commute _ _).2.1 (wave_commute _ _).2.1
      ((wave_commute _ _).2.2.2 n5).2.1.symm ((wave_commute _ _).2.2.2 n7).2.1.symm
  · exact key _ (wave_commute _ _).2.1 (wave_commute _ _).2.1
      ((wave_commute _ _).2.2.2 n6).2.1.symm ((wave_commute _ _).2.2.2 n8).2.1.symm
  · exact key _ ((wave_commute _ _).2.2.2 n1.symm).2.1 ((wave_commute _ _).2.2.2 n3.symm).2.1
      (wave_commute _ _).2.2.1 (wave_commute _ _).2.2.1
  · exact key _ ((wave_commute _ _).2.2.2 n2.symm).2.1 ((wave_commute _ _).2.2.2 n4.symm).2.1
      (wave_commute _ _).2.2.1 (wave_commute _ _).2.2.1

/-- If `q` anticommutes with `a` and with `b`, it commutes with `a * b`. -/
theorem commute_mul_of_anticomm {R : Type*} [Ring R] {q a b : R} (ha : q * a = -(a * q))
    (hb : q * b = -(b * q)) : Commute q (a * b) := by
  change q * (a * b) = a * b * q
  rw [← mul_assoc, ha, neg_mul, mul_assoc, hb, mul_neg, neg_neg, mul_assoc]

/-- On the infinite lattice the operators of a hexagon and of the hexagon to its upper right
commute: they share two spins, the upper spin of the first, where they have `σᶻ` and `σʸ`, and
its right spin, where they have `σʸ` and `σᶻ`. -/
theorem effectivePlaquetteOp_commute_upper_right (p : ZMod 0 × ZMod 0) :
    Commute (effectivePlaquetteOp 0 0 p) (effectivePlaquetteOp 0 0 (p + (1, 1))) := by
  have h1 : (1 : ZMod 0) ≠ 0 := by decide
  have e : p + (1, 1) - (0, 1) = p + (1, 0) := by
    refine Prod.ext ?_ ?_
    · change p.1 + 1 - 0 = p.1 + 1
      rw [sub_zero]
    · change p.2 + 1 - 1 = p.2 + 0
      rw [add_sub_cancel_right, add_zero]
  have n1 : p + (1, 1) + (1, 0) ≠ p := fun h => by
    have h2 : p.2 + 1 + 0 = p.2 := congrArg Prod.snd h
    rw [add_zero] at h2
    exact h1 (add_eq_left.mp h2)
  have n2 : p + (1, 1) + (1, 0) ≠ p + (1, 0) := fun h => by
    have h2 : p.2 + 1 + 0 = p.2 + 0 := congrArg Prod.snd h
    rw [add_zero, add_zero] at h2
    exact h1 (add_eq_left.mp h2)
  have n3 : p + (1, 1) + (1, 0) ≠ p + (1, 1) := fun h =>
    h1 (add_eq_left.mp (congrArg Prod.fst h))
  have n4 : p + (1, 1) + (1, 0) ≠ p - (0, 1) := fun h => by
    have h2 : p.1 + 1 + 1 = p.1 - 0 := congrArg Prod.fst h
    rw [sub_zero, add_assoc] at h2
    have h3 : (1 : ZMod 0) + 1 = 0 := add_eq_left.mp h2
    exact absurd h3 (by decide)
  have n5 : p + (1, 1) + (1, 1) ≠ p := fun h => by
    have h2 : p.1 + 1 + 1 = p.1 := congrArg Prod.fst h
    rw [add_assoc] at h2
    have h3 : (1 : ZMod 0) + 1 = 0 := add_eq_left.mp h2
    exact absurd h3 (by decide)
  have n6 : p + (1, 1) + (1, 1) ≠ p + (1, 0) := fun h => by
    have h2 : p.1 + 1 + 1 = p.1 + 1 := congrArg Prod.fst h
    exact h1 (add_eq_left.mp h2)
  have n7 : p + (1, 1) + (1, 1) ≠ p + (1, 1) := fun h =>
    h1 (add_eq_left.mp (congrArg Prod.fst h))
  have n8 : p + (1, 1) + (1, 1) ≠ p - (0, 1) := fun h => by
    have h2 : p.1 + 1 + 1 = p.1 - 0 := congrArg Prod.fst h
    rw [sub_zero, add_assoc] at h2
    have h3 : (1 : ZMod 0) + 1 = 0 := add_eq_left.mp h2
    exact absurd h3 (by decide)
  have hb := (effectivePlaquetteOp_commute_of_ne p _ n1 n2 n3 n4).2.1
  have hc := (effectivePlaquetteOp_commute_of_ne p _ n5 n6 n7 n8).2.2
  have had := commute_mul_of_anticomm (effectivePlaquetteOp_anticommute p).2.2.2.1
    (effectivePlaquetteOp_anticommute p).2.2.2.2
  have hd : Commute (waveZ (p + (1, 0))) (waveY (p + (1, 1) + (1, 0)) *
      waveZ (p + (1, 1) + (1, 1))) :=
    ((wave_commute _ _).2.2.2 n2).2.1.symm.mul_right (wave_commute _ _).2.2.1
  have h : effectivePlaquetteOp 0 0 (p + (1, 1)) =
      waveY (p + (1, 1)) * waveZ (p + (1, 0)) *
        (waveY (p + (1, 1) + (1, 0)) * waveZ (p + (1, 1) + (1, 1))) := by
    have h' : effectivePlaquetteOp 0 0 (p + (1, 1)) =
        waveY (p + (1, 1)) * waveY (p + (1, 1) + (1, 0)) * waveZ (p + (1, 1) + (1, 1)) *
          waveZ (p + (1, 1) - (0, 1)) := rfl
    rw [h', e, mul_assoc (waveY (p + (1, 1))), mul_assoc (waveY (p + (1, 1))), ← hd.eq,
      ← mul_assoc]
  rw [h]
  exact had.mul_right (hb.mul_right hc)

/-! ### The link with the hexagon operator of the periodic lattice -/

/-- On the periodic lattice `ZMod L × ZMod (2 * L)`, where the wave functions are the vectors of
the register of the effective spins, `Q_p` is the hexagon operator `Honeycomb.hexagonOp L p`. -/
theorem effectivePlaquetteOp_ofLp (L : ℕ) [NeZero L] (p : ZMod L × ZMod (2 * L))
    (v : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)) :
    effectivePlaquetteOp L (2 * L) p v.ofLp = (hexagonOp L p v).ofLp := by
  have h : effectivePlaquetteOp L (2 * L) p v.ofLp =
      waveY p (waveY (p + (1, 0)) (waveZ (p + (1, 1)) (waveZ (p - (0, 1)) v.ofLp))) := rfl
  rw [h, (wave_ofLp _ _).2.2, (wave_ofLp _ _).2.2, (wave_ofLp _ _).2.1, (wave_ofLp _ _).2.1]
  rfl

/-! ### The honeycomb model and its perturbation theory -/

/-- `Q_p` is the plaquette operator of the honeycomb model on the effective spins.  On the
periodic lattice, where the honeycomb model has a spin at each end of every `z`-link, the
plaquette operator `W_p = σˣ σʸ σᶻ σˣ σʸ σᶻ` of the six spins around the hexagon `p` acts on the
ground states of the main part `-J_z ∑ σᶻ σᶻ` of the Hamiltonian as `Q_p` acts on the effective
spins: `W_p Υ = Υ Q_p`, where `Υ` embeds the states of the effective spins onto these ground
states.  This holds for either sign of `J_z`. -/
theorem plaquetteOp_embedding (L : ℕ) [NeZero L] (Jz : ℝ) (p : ZMod L × ZMod (2 * L))
    (v : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)) :
    plaquetteOp L p (embedding L Jz v) =
      embedding L Jz (WithLp.toLp 2 (effectivePlaquetteOp L (2 * L) p v.ofLp)) := by
  have h := congrArg (fun f => f v) (plaquetteOp_comp_embedding L Jz p)
  rw [effectivePlaquetteOp_ofLp]
  exact h

/-- The effective Hamiltonian of the source.  On the periodic lattice with `L ≥ 3`, the term of
fourth order of the perturbation theory of the honeycomb model with couplings `J_x`, `J_y`,
`J_z` about the main part `-J_z ∑ σᶻ σᶻ` is a constant minus
`(J_x² J_y² / (16 |J_z|³)) ∑_p Q_p`, the sum being over all hexagons `p`. -/
theorem exists_perturbationTerm_four (L : ℕ) [NeZero L] (hL : 3 ≤ L) (Jx Jy Jz : ℝ) :
    ∃ c : ℝ, ∀ v : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2),
      (perturbationTerm L Jx Jy Jz 4 v).ofLp =
        (c : ℂ) • v.ofLp - ((Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3) : ℝ) : ℂ) •
          ∑ p : ZMod L × ZMod (2 * L), effectivePlaquetteOp L (2 * L) p v.ofLp := by
  obtain ⟨c, hc⟩ := exists_fourthOrder_eq_effectiveHamiltonian L hL Jx Jy Jz
  refine ⟨c, fun v => ?_⟩
  have h4 : perturbationTerm L Jx Jy Jz 4 = c • 1 + effectiveHamiltonian L Jx Jy Jz := by
    rw [← hc]
    simp only [perturbationTerm, pow_succ, pow_zero, one_mul, mul_assoc]
  have hsum : ∑ p : ZMod L × ZMod (2 * L), effectivePlaquetteOp L (2 * L) p v.ofLp =
      ((∑ p : ZMod L × ZMod (2 * L), hexagonOp L p) v).ofLp := by
    rw [sum_apply, WithLp.ofLp_sum]
    exact Finset.sum_congr rfl fun p _ => effectivePlaquetteOp_ofLp L p v
  rw [h4, hsum]
  simp only [effectiveHamiltonian, add_apply, neg_apply, smul_apply, one_apply_eq_self,
    WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_smul, ← Complex.coe_smul]
  rw [sub_eq_add_neg]

end Honeycomb.EffectivePlaquetteSanity
