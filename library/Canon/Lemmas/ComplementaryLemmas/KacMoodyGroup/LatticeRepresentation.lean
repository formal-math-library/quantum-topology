import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.BaseChange
import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.DividedAction
import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.Weights

/-!
# The representation on the direct sum of all integrable lattices

Over a field of characteristic zero the Chevalley generators act on the direct sum of all integrable
lattices with the relations of Serre, and the root groups are their exponentials. For each simple
root a unipotent automorphism that keeps the Lie algebra of operators splits off an element of the
root group.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open Finsupp

namespace ComplementaryLemmas.KacMoodyGroup

open IntegrableLattice

section Field

/-- The powers of the first member of a family of divided powers. -/
lemma DividedFamily.op_one_pow {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (d : DividedFamily R V) (n : ℕ) : (d.op 1) ^ n = n.factorial • d.op n := by
  induction n with
  | zero => rw [pow_zero, d.op_zero, Nat.factorial_zero, one_smul]
  | succ n ih =>
    rw [pow_succ', ih, mul_smul_comm, d.op_mul, Nat.choose_one_right, smul_smul, add_comm 1 n,
      Nat.factorial_succ, mul_comm]

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (d : DividedFamily F V)

/-- The first member is locally nilpotent. -/
lemma DividedFamily.exists_pow_eq_zero (v : V) : ∃ n, ((d.op 1) ^ n) v = 0 := by
  obtain ⟨n, hn⟩ := d.finite v
  exact ⟨n, by rw [d.op_one_pow, LinearMap.smul_apply, hn n le_rfl, smul_zero]⟩

/-- Over a field of characteristic zero the members of a family of divided powers are the divided
powers of the first member. -/
lemma DividedFamily.op_eq_dividedPower [CharZero F] (n : ℕ) :
    d.op n = dividedPower (d.op 1) n := by
  rw [dividedPower, d.op_one_pow, ← Nat.cast_smul_eq_nsmul F,
    inv_smul_smul₀ (by exact_mod_cast n.factorial_ne_zero)]

/-- The Serre relation in terms of divided powers. -/
lemma DividedFamily.ad_pow_eq_zero {y : Module.End F V} {n : ℕ}
    (h : ∑ p ∈ Finset.antidiagonal n, (-1 : ℤ) ^ p.1 • (d.op p.1 * y * d.op p.2) = 0) :
    ((LieAlgebra.ad F (Module.End F V) (d.op 1)) ^ n) y = 0 := by
  rw [ad_pow_apply F d.op_one_pow, ← smul_zero n.factorial, ← smul_zero ((-1 : ℤ) ^ n), ← h]
  refine congrArg (fun x : Module.End F V ↦ n.factorial • x) ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.mem_antidiagonal.1 hp, smul_smul, pow_add, mul_right_comm, ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_mul]

end Field

section Integral

variable {I X : Type*} [Finite I] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {D : KacMoodyRootDatum I X} (R : Type*) [CommRing R]

/-- Integral operators on all integrable lattices act on the direct sum over each ring. -/
def ofIntegral : (∀ M : IntegrableLattice D, Module.End ℤ (M.basis →₀ ℤ)) →+* Operators D R :=
  (mapEnd (Int.castRingHom R)).comp sigmaEnd

/-- The divided powers come from integral operators. -/
lemma chevalley_op (s : ℤˣ) (i : I) (n : ℕ) :
    (chevalley D R s i).op n = ofIntegral R fun M ↦ M.divPow s i n := by
  have h (M : IntegrableLattice D) : baseChange ℤ (M.divPow s i n) = M.divPow s i n :=
    baseChange_int _
  rw [← mapEnd_chevalley (Int.castRingHom R)]
  exact congrArg (fun φ ↦ mapEnd (Int.castRingHom R) (sigmaEnd φ)) (funext h)

/-- Integral diagonal operators on all integrable lattices. -/
lemma ofIntegral_diag (c : ∀ M : IntegrableLattice D, M.basis → ℤ) :
    ofIntegral R (fun M ↦ diag (c M)) = diag fun p ↦ (c p.1 p.2 : R) :=
  (congrArg (mapEnd (Int.castRingHom R)) (sigmaEnd_diag c)).trans (mapEnd_diag _ _)

/-- The brackets of the Chevalley generators. -/
lemma chevalley_bracket [DecidableEq I] (i j : I) :
    (chevalley D R 1 i).op 1 * (chevalley D R (-1) j).op 1 -
      (chevalley D R (-1) j).op 1 * (chevalley D R 1 i).op 1 =
        if i = j then diag fun p ↦ (D.coroot i (weight p).1 : R) else 0 := by
  rw [chevalley_op, chevalley_op, ← map_mul, ← map_mul]
  refine (map_sub (ofIntegral R) _ _).symm.trans ?_
  split_ifs with h
  · subst h
    refine Eq.trans (congrArg (ofIntegral R) (funext fun M ↦ ?_))
      (ofIntegral_diag R fun M b ↦ D.coroot i (M.weight b))
    refine lhom_ext' fun b ↦ LinearMap.ext_ring ((M.bracket_self i b).trans ?_)
    rw [LinearMap.comp_apply, lsingle_apply, diag_single, smul_single_one, one_mul]
  · refine (congrArg (ofIntegral R) (funext fun M ↦ ?_)).trans (map_zero _)
    exact sub_eq_zero.2 (M.bracket_of_ne h)

end Integral

section Representation

variable {I X : Type*} [Finite I] [DecidableEq I] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (D : KacMoodyRootDatum I X) (F : Type*) [Field F] [CharZero F]

omit [DecidableEq I] [CharZero F] in
/-- The Serre relations. -/
lemma chevalley_serre (s : ℤˣ) {i j : I} (h : i ≠ j) :
    ((LieAlgebra.ad F (Operators D F) ((chevalley D F s i).op 1)) ^ (1 - D.cartan i j).toNat)
      ((chevalley D F s j).op 1) = 0 := by
  refine (chevalley D F s i).ad_pow_eq_zero ?_
  have h1 : (∑ p ∈ Finset.antidiagonal (1 - D.cartan i j).toNat, (-1 : ℤ) ^ p.1 •
      ((fun M ↦ M.divPow s i p.1) * (fun M ↦ M.divPow s j 1) * fun M ↦ M.divPow s i p.2) :
        ∀ M : IntegrableLattice D, Module.End ℤ (M.basis →₀ ℤ)) = 0 := by
    refine funext fun M ↦ Eq.trans ?_ (M.serre s h)
    rw [Finset.sum_apply]
    rfl
  have h2 := congrArg (ofIntegral F) h1
  rw [map_sum, map_zero] at h2
  refine Eq.trans (Finset.sum_congr rfl fun p _ ↦ ?_) h2
  rw [map_zsmul, map_mul, map_mul, ← chevalley_op, ← chevalley_op, ← chevalley_op]

omit [CharZero F] in
/-- The Chevalley generators on the direct sum of all integrable lattices. -/
theorem isRepresentation : (gradedRoots D).IsRepresentation weight
    (fun i ↦ (chevalley D F 1 i).op 1) (fun i ↦ (chevalley D F (-1) i).op 1) where
  moves_e i := (moves_chevalley 1 i 1).mono fun a b h ↦ by
    rw [h, one_nsmul, Units.val_one, one_smul]
  moves_f i := (moves_chevalley (-1) i 1).mono fun a b h ↦ by
    rw [h, one_nsmul, Units.val_neg, Units.val_one, neg_smul, one_smul]
  lie_e_f i j := chevalley_bracket F i j
  serre_e i j h := chevalley_serre D F 1 h
  serre_f i j h := chevalley_serre D F (-1) h
  nilpotent_e i := (chevalley D F 1 i).exists_pow_eq_zero
  nilpotent_f i := (chevalley D F (-1) i).exists_pow_eq_zero

/-- The automorphisms that keep the Lie algebra generated by the Chevalley generators and the
functionals on the weights. -/
def keeping : Subgroup (Operators D F)ˣ :=
  keepingGroup (operatorAlgebra weight (fun i ↦ (chevalley D F 1 i).op 1)
    (fun i ↦ (chevalley D F (-1) i).op 1))

omit [DecidableEq I] in
/-- The root groups consist of exponentials. -/
lemma rootElt_eq_endExp (s : ℤˣ) (i : I) :
    rootElt D F s i = endExp (chevalley D F s i).exists_pow_eq_zero :=
  congrArg DividedFamily.expUnits (DividedFamily.ext (chevalley D F s i).op_eq_dividedPower)

/-- The root groups keep the Lie algebra. -/
lemma rootElt_mem_keeping (s : ℤˣ) (i : I) (a : Multiplicative F) :
    rootElt D F s i a ∈ keeping D F := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [rootElt_eq_endExp]
    exact (isRepresentation D F).expE_mem_keepingGroup i a
  · rw [rootElt_eq_endExp]
    exact (isRepresentation D F).expF_mem_keepingGroup i a

variable {D F}

/-- A unipotent automorphism that keeps the Lie algebra splits off an element of the root group of
each simple root. -/
theorem exists_rootElt_mul_mem (i : I) {u : (Operators D F)ˣ}
    (hu : u ∈ unipotentGroup F weight (gradedRoots D).StrictlyBelow) (hL : u ∈ keeping D F) :
    ∃ c : F, rootElt D F 1 i (.ofAdd c) * u ∈
      unipotentGroup F weight ((gradedRoots D).Outside i) := by
  rw [rootElt_eq_endExp]
  exact (isRepresentation D F).exists_expE_mul_mem i hu hL

end Representation

end ComplementaryLemmas.KacMoodyGroup
