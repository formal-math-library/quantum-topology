/-
Gauge changes of the golden string-net model.
-/
import Canon.YangLee.StringNet
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# All normalizations of the golden string-net model have the same spectrum

The F-symbols of the Fibonacci fusion rules are only determined up to a gauge `c ≠ 0`: the block is
`[[1/d, c/s], [1/(c s), -1/d]]`. In each gauge they define a Hamiltonian, and for two hexagons or
more in each direction these are conjugate by a diagonal matrix, the product of a factor for each
vertex at which three labels `τ` meet.

## Main results

* `Checks.StringNetGauge.diagonal_mul_hamiltonianOf`: the Hamiltonians are intertwined by a diagonal
  matrix.
* `Checks.StringNetGauge.spectrum_hamiltonianOf`: so they have the same energies.
* `Checks.StringNetGauge.spectrum_hamiltonian_neg`: in particular the sign of the square root `s` of
  the dimension does not matter.
-/

noncomputable section

namespace Checks.StringNetGauge

open YangLee.StringNet

/-- The F-symbols in the gauge `c`. -/
def gaugedSymbol (s c : ℂ) (x y z e m n : Bool) : ℂ :=
  fSymbol s x y z e m n *
    if x && y && z && e then (if m then 1 else c) * (if n then 1 else c⁻¹) else 1

variable {L : ℕ}

/-- The matrix of the operator that fuses a loop `a` into a plaquette, with the table `F` in place
of the F-symbols. -/
def loopMatrix (F : Bool → Bool → Bool → Bool → Bool → Bool → ℂ) (a : Bool) [NeZero L]
    (p : ZMod L × ZMod L) : Matrix (Labelling L) (Labelling L) ℂ :=
  Matrix.of fun c' c =>
    if ∀ e, (∀ k, plaquetteSide p k ≠ e) → c'.1 e = c.1 e then
      ∏ k, F (c'.1 (plaquetteSide p k)) a (c.1 (plaquetteSide p (k + 1)))
        (c.1 (plaquetteLeg p k)) (c.1 (plaquetteSide p k)) (c'.1 (plaquetteSide p (k + 1)))
    else 0

/-- The Hamiltonian `J ∑ (1 - B_p)` with the table `F` in place of the F-symbols. -/
def hamiltonianOf [NeZero L] (F : Bool → Bool → Bool → Bool → Bool → Bool → ℂ) (J s : ℂ) :
    Module.End ℂ (EuclideanSpace ℂ (Labelling L)) :=
  J • ∑ p : ZMod L × ZMod L, (1 - ∑ a : Bool, (labelDim s a / (1 + s ^ 4)) •
    Matrix.toLpLinAlgEquiv 2 (loopMatrix F a p))

/-- With the F-symbols of the model it is the Hamiltonian of the model. -/
theorem hamiltonianOf_fSymbol [NeZero L] (J s : ℂ) :
    hamiltonianOf (L := L) (fSymbol s) J s = hamiltonian J s :=
  rfl

/-- The factor `u` of a vertex at which three labels `τ` meet. -/
def vertexFactor (u : ℂ) (a b c : Bool) : ℂ :=
  if a && b && c then u else 1

/-- A gauge `c = u⁻²` multiplies each vertex `τττ` of a symbol by `u`. -/
theorem gaugedSymbol_mul (s : ℂ) {u : ℂ} (hu : u ≠ 0) (x y z e m n : Bool) :
    gaugedSymbol s (u ^ 2)⁻¹ x y z e m n * (vertexFactor u y z n * vertexFactor u x n e) =
      fSymbol s x y z e m n * (vertexFactor u x y m * vertexFactor u m z e) := by
  cases x <;> cases y <;> cases z <;> cases e <;> cases m <;> cases n <;>
    simp [gaugedSymbol, fSymbol, vertexAllowed, vertexFactor] <;> (field_simp; try simp)

/-- The edges at the `k`-th corner of a plaquette, which is the vertex `A(i, j)` for odd `k` and
`B(i, j)` for even `k`. -/
def corner (p : ZMod L × ZMod L) : Fin 6 → Bool × ZMod L × ZMod L :=
  ![(false, p.1, p.2), (true, p.1 + 1, p.2), (false, p.1 + 1, p.2 - 1), (true, p.1 + 1, p.2 - 1),
    (false, p.1, p.2 - 1), (true, p.1, p.2)]

/-- The factor of the vertex `A(i, j)` or `B(i, j)` in a labelling. -/
def factorAt (u : ℂ) (c : Edge L → Bool) (v : Bool × ZMod L × ZMod L) : ℂ :=
  if v.1 then vertexFactor u (c (0, v.2)) (c (1, v.2)) (c (2, v.2))
  else vertexFactor u (c (0, v.2)) (c (1, v.2.1 + 1, v.2.2)) (c (2, v.2.1, v.2.2 + 1))

/-- The factor at a corner is that of its two sides and its leg. -/
theorem factorAt_corner (u : ℂ) (c : Edge L → Bool) (p : ZMod L × ZMod L) (k : Fin 6) :
    factorAt u c (corner p k) = vertexFactor u (c (plaquetteSide p k)) (c (plaquetteSide p (k + 1)))
      (c (plaquetteLeg p k)) := by
  fin_cases k <;> simp [factorAt, corner, plaquetteSide, plaquetteLeg, vertexFactor, and_comm,
    and_left_comm, and_assoc, add_assoc, one_add_one_eq_two]

theorem one_ne_zero_of_ne_one (hL : L ≠ 1) : (1 : ZMod L) ≠ 0 := fun h =>
  hL (Nat.dvd_one.1 ((ZMod.natCast_eq_zero_iff 1 L).1 (by simpa using h)))

/-- For two hexagons or more in each direction the corners of a plaquette are six vertices. -/
theorem corner_injective (hL : L ≠ 1) (p : ZMod L × ZMod L) : Function.Injective (corner p) := by
  have h1 := one_ne_zero_of_ne_one hL
  obtain ⟨i, j⟩ := p
  intro k l h
  fin_cases k <;> fin_cases l <;> simp_all [corner]
  all_goals exact h1 (sub_eq_self.1 h.symm)

/-- For two hexagons or more in each direction the legs of a plaquette are none of its sides. -/
theorem plaquetteSide_ne_plaquetteLeg (hL : L ≠ 1) (p : ZMod L × ZMod L) (k l : Fin 6) :
    plaquetteSide p k ≠ plaquetteLeg p l := by
  have h1 := one_ne_zero_of_ne_one hL
  have h2 : (1 : ZMod L) ≠ 2 := fun h => h1 (by linear_combination -h)
  have h3 (j : ZMod L) : j ≠ j - 1 := fun h => h1 (by linear_combination h)
  obtain ⟨i, j⟩ := p
  fin_cases k <;> fin_cases l <;> simp [plaquetteSide, plaquetteLeg, h1, h2, h3]

/-- A vertex off the corners of a plaquette has none of its sides. -/
theorem factorAt_eq_of_notMem (u : ℂ) {c c' : Edge L → Bool} {p : ZMod L × ZMod L}
    (h : ∀ e, (∀ k, plaquetteSide p k ≠ e) → c' e = c e) {v : Bool × ZMod L × ZMod L}
    (hv : ∀ k, corner p k ≠ v) : factorAt u c' v = factorAt u c v := by
  obtain ⟨t, i, j⟩ := v
  obtain ⟨a, b⟩ := p
  cases t
  · simp only [factorAt]
    rw [h (0, i, j), h (1, i + 1, j), h (2, i, j + 1)]
    all_goals simp [Fin.forall_fin_succ, corner, plaquetteSide] at hv ⊢
    all_goals grind
  · simp only [factorAt]
    rw [h (0, i, j), h (1, i, j), h (2, i, j)]
    all_goals simp [Fin.forall_fin_succ, corner, plaquetteSide] at hv ⊢
    all_goals grind

/-- The weight of a labelling: the product of the factors of its vertices. -/
def weight [NeZero L] (u : ℂ) (c : Edge L → Bool) : ℂ :=
  ∏ v, factorAt u c v

theorem vertexFactor_ne_zero {u : ℂ} (hu : u ≠ 0) (a b c : Bool) : vertexFactor u a b c ≠ 0 := by
  unfold vertexFactor
  split_ifs <;> simp [hu]

theorem weight_ne_zero [NeZero L] {u : ℂ} (hu : u ≠ 0) (c : Edge L → Bool) : weight u c ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => by
    unfold factorAt
    split_ifs <;> exact vertexFactor_ne_zero hu _ _ _

/-- Off the corners of a plaquette the weights of two labellings that agree off its sides are the
same. -/
theorem weight_mul_prod [NeZero L] (hL : L ≠ 1) (u : ℂ) {c c' : Edge L → Bool}
    {p : ZMod L × ZMod L} (h : ∀ e, (∀ k, plaquetteSide p k ≠ e) → c' e = c e) :
    weight u c' * ∏ k, factorAt u c (corner p k) =
      weight u c * ∏ k, factorAt u c' (corner p k) := by
  have key (d : Edge L → Bool) : weight u d = (∏ k, factorAt u d (corner p k)) *
      ∏ v ∈ Finset.univ \ Finset.univ.image (corner p), factorAt u d v := by
    rw [weight, ← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.image (corner p))), mul_comm,
      Finset.prod_image fun _ _ _ _ h => corner_injective hL p h]
  have off : ∀ v ∈ Finset.univ \ Finset.univ.image (corner p), factorAt u c' v = factorAt u c v :=
    fun v hv => factorAt_eq_of_notMem u h fun k hk =>
      (Finset.mem_sdiff.1 hv).2 (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩)
  rw [key c, key c', Finset.prod_congr rfl off]
  ring

/-- The product of the symbols around a plaquette in the gauge `u⁻²` differs from that of the model
by the weights of the two labellings. -/
theorem prod_gaugedSymbol_mul_weight [NeZero L] (hL : L ≠ 1) (s : ℂ) {u : ℂ} (hu : u ≠ 0) (a : Bool)
    {c c' : Edge L → Bool} {p : ZMod L × ZMod L}
    (h : ∀ e, (∀ k, plaquetteSide p k ≠ e) → c' e = c e) :
    (∏ k, gaugedSymbol s (u ^ 2)⁻¹ (c' (plaquetteSide p k)) a (c (plaquetteSide p (k + 1)))
      (c (plaquetteLeg p k)) (c (plaquetteSide p k)) (c' (plaquetteSide p (k + 1)))) * weight u c' =
    (∏ k, fSymbol s (c' (plaquetteSide p k)) a (c (plaquetteSide p (k + 1)))
      (c (plaquetteLeg p k)) (c (plaquetteSide p k)) (c' (plaquetteSide p (k + 1)))) *
        weight u c := by
  have h0 : ∏ k, factorAt u c (corner p k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => by
    rw [factorAt_corner]
    exact vertexFactor_ne_zero hu _ _ _
  have h1 : ∏ k, vertexFactor u a (c (plaquetteSide p (k + 1)))
      (c' (plaquetteSide p (k + 1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => vertexFactor_ne_zero hu _ _ _
  have h2 : ∏ k, vertexFactor u (c' (plaquetteSide p k)) a (c (plaquetteSide p k)) =
      ∏ k, vertexFactor u a (c (plaquetteSide p (k + 1))) (c' (plaquetteSide p (k + 1))) := by
    refine (Equiv.prod_comp (Equiv.addRight (1 : Fin 6)) _).symm.trans
      (Finset.prod_congr rfl fun k _ => ?_)
    simp only [vertexFactor, Equiv.coe_addRight]
    congr 2
    simp only [Bool.and_comm, Bool.and_left_comm]
  have h3 := weight_mul_prod hL u h
  have h4 := Fintype.prod_congr _ _ fun k =>
    gaugedSymbol_mul s hu (c' (plaquetteSide p k)) a (c (plaquetteSide p (k + 1)))
      (c (plaquetteLeg p k)) (c (plaquetteSide p k)) (c' (plaquetteSide p (k + 1)))
  simp only [Finset.prod_mul_distrib] at h4
  have h5 : ∏ k, factorAt u c' (corner p k) = ∏ k, vertexFactor u (c' (plaquetteSide p k))
      (c' (plaquetteSide p (k + 1))) (c (plaquetteLeg p k)) :=
    Finset.prod_congr rfl fun k _ => by
      rw [factorAt_corner, h _ fun l => plaquetteSide_ne_plaquetteLeg hL p l k]
  rw [h2, ← h5, ← Finset.prod_congr rfl fun k _ => factorAt_corner u c p k] at h4
  refine mul_right_cancel₀ h0 (mul_right_cancel₀ h1 ?_)
  linear_combination weight u c * h4 + (∏ k, gaugedSymbol s (u ^ 2)⁻¹ (c' (plaquetteSide p k)) a
    (c (plaquetteSide p (k + 1))) (c (plaquetteLeg p k)) (c (plaquetteSide p k))
    (c' (plaquetteSide p (k + 1)))) *
    (∏ k, vertexFactor u a (c (plaquetteSide p (k + 1))) (c' (plaquetteSide p (k + 1)))) * h3

/-- In the gauge `u⁻²` the Hamiltonian is intertwined with that of the model by the diagonal matrix
of the weights. -/
theorem diagonal_mul_hamiltonianOf [NeZero L] (hL : L ≠ 1) {u : ℂ} (hu : u ≠ 0) (J s : ℂ) :
    Matrix.toLpLinAlgEquiv 2 (Matrix.diagonal fun c : Labelling L => weight u c.1) *
        hamiltonianOf (gaugedSymbol s (u ^ 2)⁻¹) J s =
      hamiltonianOf (fSymbol s) J s *
        Matrix.toLpLinAlgEquiv 2 (Matrix.diagonal fun c : Labelling L => weight u c.1) := by
  have key (a : Bool) (p : ZMod L × ZMod L) :
      Matrix.diagonal (fun c : Labelling L => weight u c.1) *
          loopMatrix (gaugedSymbol s (u ^ 2)⁻¹) a p =
        loopMatrix (fSymbol s) a p * Matrix.diagonal fun c : Labelling L => weight u c.1 := by
    ext c' c
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, loopMatrix, loopMatrix, Matrix.of_apply,
      Matrix.of_apply]
    split_ifs with h
    · rw [mul_comm, prod_gaugedSymbol_mul_weight hL s hu a h]
    · simp
  simp only [hamiltonianOf, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, mul_sub,
    sub_mul, mul_one, one_mul, ← map_mul, key]

/-- In every gauge the Hamiltonian has the energies of the model. -/
theorem spectrum_hamiltonianOf [NeZero L] (hL : L ≠ 1) {g : ℂ} (hg : g ≠ 0) (J s : ℂ) :
    spectrum ℂ (hamiltonianOf (L := L) (gaugedSymbol s g) J s) =
      spectrum ℂ (hamiltonian J s : Module.End ℂ (EuclideanSpace ℂ (Labelling L))) := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq g⁻¹ two_pos
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact inv_ne_zero hg (by simpa using hu.symm)
  obtain rfl : g = (u ^ 2)⁻¹ := by rw [hu, inv_inv]
  obtain ⟨W, hW⟩ := IsUnit.map (Matrix.toLpLinAlgEquiv (R := ℂ) (n := Labelling L) 2)
    (Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun c => (weight_ne_zero hu0 c.1).isUnit))
  rw [← hamiltonianOf_fSymbol, ← spectrum.units_conjugate (u := W), hW,
    diagonal_mul_hamiltonianOf hL hu0, ← hW, Units.mul_inv_cancel_right]

/-- The other square root of the dimension is the gauge `-1`. -/
theorem gaugedSymbol_neg_one (s : ℂ) : gaugedSymbol s (-1) = fSymbol (-s) := by
  funext x y z e m n
  cases x <;> cases y <;> cases z <;> cases e <;> cases m <;> cases n <;>
    simp [gaugedSymbol, fSymbol, vertexAllowed, div_neg]

/-- The energies do not depend on the square root of the dimension. -/
theorem spectrum_hamiltonian_neg [NeZero L] (hL : L ≠ 1) (J s : ℂ) :
    spectrum ℂ (hamiltonian J (-s) : Module.End ℂ (EuclideanSpace ℂ (Labelling L))) =
      spectrum ℂ (hamiltonian J s : Module.End ℂ (EuclideanSpace ℂ (Labelling L))) := by
  rw [← spectrum_hamiltonianOf hL (neg_ne_zero.2 one_ne_zero) J s, ← hamiltonianOf_fSymbol,
    gaugedSymbol_neg_one]
  simp only [hamiltonianOf, labelDim, neg_sq, Even.neg_pow (by decide : Even 4)]

end Checks.StringNetGauge

end
