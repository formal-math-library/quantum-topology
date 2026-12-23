import Canon.BraidRep.Homological.GenericVerma
import Canon.Lemmas.BraidRep.GenericVerma.Submodules
import Canon.Lemmas.BraidRep.GenericVerma.WeightTwo
import Canon.Lemmas.LinearAlgebra.AdjacentOperatorBraid
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.Lemmas.QuantumGroup.Hopf
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.Presentation
import Canon.Lemmas.QuantumGroup.VermaLift
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.Tactic.FieldSimp

/-!
# Tests for the generic Verma module of quantum `sl₂`

* The module: `E` lowers the index with coefficient one and kills `v_0`, `K` and `F` have the
  values of Jackson and Kerler, at an integral weight `F v_j = [j+1]_q [m-j]_q v_(j+1)`; the
  divided powers of `F` have their formula, the relation with `E` and the invariant lattice.
* It is the Verma module of the quantum group when no coefficient of `F` vanishes, and it is
  reducible exactly for the weights `±q^m`, where the `v_j`, `j ≤ m`, span a submodule.
* The action on tensor powers: the values of `E`, `F` and `K`, which single out the coproduct.
* The braiding: the closed formula, its values one and two steps below the top, its commutation
  with the action and the braid relation.
* The highest weight spaces over the Laurent polynomials: the vectors `w_{i,j}` of Jackson and
  Kerler, freeness and rank, vectors outside, half the top vector among them.
* Their extension of scalars to a field: the vectors of a level that `E` kills, the dimension, also
  at `s = ±1`, and the action of the braidings.
-/

namespace QuantumGroup.GenericVerma.Tests

open scoped TensorProduct

variable {k : Type*} [Field k] (q s : kˣ)

/-- The algebra is the quantum group of `sl₂` with generators `E`, `F`, `K` and `K⁻¹`: there is
an isomorphism that matches the generators. -/
theorem exists_algEquiv_quantumSlTwo :
    ∃ e : QuantumSlTwo q ≃ₐ[k] Uq k q (RootDatum.rootLattice CartanDatum.slTwo), e (QuantumSlTwo.E q) = Uq.E k q _ 0 ∧
      e (QuantumSlTwo.F q) = Uq.F k q _ 0 ∧
      e (QuantumSlTwo.K q) = Uq.K k q _ (Finsupp.single 0 1) := by
  have hp : (RootDatum.rootLattice CartanDatum.slTwo).pairing 0 (Finsupp.single 0 1) = 2 := by
    have h := (RootDatum.rootLattice CartanDatum.slTwo).pairing_root 0 0
    rw [slTwo_cartan, slTwo_d] at h
    exact h
  have r3 : Uq.K k q _ (Finsupp.single 0 1) * Uq.E k q _ 0 *
      Uq.K k q _ (-Finsupp.single 0 1) = ((q : k) ^ 2 • Uq.E k q _ 0 : Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) := by
    rw [Uq.K_mul_E, smul_mul_assoc, mul_assoc, Uq.K_mul_K_neg, mul_one, hp]
    norm_num
  have r4 : Uq.K k q _ (Finsupp.single 0 1) * Uq.F k q _ 0 *
      Uq.K k q _ (-Finsupp.single 0 1) = ((q : k) ^ (-2 : ℤ) • Uq.F k q _ 0 : Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) := by
    rw [Uq.K_mul_F, smul_mul_assoc, mul_assoc, Uq.K_mul_K_neg, mul_one, hp]
    simp
  have r5 : Uq.E k q _ 0 * Uq.F k q _ 0 - Uq.F k q _ 0 * Uq.E k q _ 0 =
      (((q : k) - (q : k)⁻¹)⁻¹ • (Uq.K k q _ (Finsupp.single 0 1) -
        Uq.K k q _ (-Finsupp.single 0 1)) : Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) := by
    have h := Uq.E_mul_F_sub (k := k) (q := q)
      (R := RootDatum.rootLattice CartanDatum.slTwo) 0
    rw [slTwo_d, pow_one] at h
    rw [show (RootDatum.rootLattice CartanDatum.slTwo).root 0 = Finsupp.single 0 1 from rfl,
      Units.val_inv_eq_inv_val] at h
    exact h
  let f : QuantumSlTwo q →ₐ[k] Uq k q (RootDatum.rootLattice CartanDatum.slTwo) :=
    QuantumSlTwo.lift q _ _ _ _ (Uq.K_mul_K_neg _) (Uq.K_neg_mul_K _) r3 r4 r5
  let κ : (QuantumSlTwo q)ˣ := ⟨QuantumSlTwo.K q, QuantumSlTwo.Kinv q,
    QuantumSlTwo.K_mul_Kinv q, QuantumSlTwo.Kinv_mul_K q⟩
  let g : Uq k q (RootDatum.rootLattice CartanDatum.slTwo) →ₐ[k] QuantumSlTwo q :=
    Uq.liftRootLattice (fun _ => QuantumSlTwo.E q) (fun _ => QuantumSlTwo.F q) (fun _ => κ)
      (fun _ _ => rfl)
      (fun i j => by
        rw [slTwo_cartan i j, slTwo_d, pow_one]
        exact QuantumSlTwo.K_mul_E_mul_Kinv q)
      (fun i j => by
        rw [slTwo_cartan i j, slTwo_d, pow_one, Units.val_zpow_eq_zpow_val]
        exact QuantumSlTwo.K_mul_F_mul_Kinv q)
      (fun i => by
        rw [slTwo_d, pow_one, Units.val_inv_eq_inv_val]
        exact QuantumSlTwo.E_mul_F_sub_F_mul_E q)
      (fun i j h => absurd (Subsingleton.elim i j) h)
      (fun i j h => absurd (Subsingleton.elim i j) h)
      (fun i j h => absurd (Subsingleton.elim i j) h)
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, ?_, ?_, ?_⟩
  · apply Uq.hom_ext_rootLattice <;> intro i <;> obtain rfl : i = 0 := Subsingleton.elim _ _ <;>
      simp [f, g, κ]
  · apply QuantumSlTwo.algHom_ext <;> simp [f, g, κ]
  all_goals simp [f]

/-- `E` lowers the index with coefficient one. -/
theorem rep_E_succ (j : ℕ) :
    rep q s (Uq.E k q _ 0) (Finsupp.single (j + 1) 1) = Finsupp.single j 1 :=
  rep_E_single_succ q s j

/-- `E v_1 = v_0` for every weight, also for `s = ±1`. -/
theorem rep_E_one : rep q s (Uq.E k q _ 0) (Finsupp.single 1 1) = Finsupp.single 0 1 :=
  rep_E_succ q s 0

/-- The top vector is killed by `E`. -/
theorem rep_E_zero : rep q s (Uq.E k q _ 0) (Finsupp.single 0 1) = 0 :=
  rep_E_single_zero q s

/-- `F v_j = [j+1]_q (s q^(-j) - s⁻¹ q^j) / (q - q⁻¹) v_(j+1)`. -/
theorem rep_F (j : ℕ) :
    rep q s (Uq.F k q _ 0) (Finsupp.single j 1) =
      (qInt q ((j : ℤ) + 1) * ((s : k) * ((q ^ (-(j : ℤ)) : kˣ) : k) -
        ((s⁻¹ : kˣ) : k) * ((q ^ (j : ℤ) : kˣ) : k)) / ((q : k) - ((q⁻¹ : kˣ) : k))) •
        Finsupp.single (j + 1) 1 := by
  rw [rep_F_single, lowerCoeff]

/-- For an integral weight `s = q^m`, where `λ = m`, it is `F v_j = [j+1]_q [m-j]_q v_(j+1)`. -/
theorem rep_F_integral (hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0) (m : ℤ) (j : ℕ) :
    rep q (q ^ m) (Uq.F k q _ 0) (Finsupp.single j 1) =
      (qInt q ((j : ℤ) + 1) * qInt q (m - j)) • Finsupp.single (j + 1) 1 := by
  rw [rep_F]
  congr 1
  rw [← zpow_neg, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add,
    show -m + (j : ℤ) = -(m - j) by ring, show m + -(j : ℤ) = m - j by ring, ← sub_inv_mul_qInt]
  field_simp

theorem rep_K (j : ℕ) :
    rep q s (Uq.K k q _ (Finsupp.single 0 1)) (Finsupp.single j 1) =
      ((s * q ^ (-2 * (j : ℤ)) : kˣ) : k) • Finsupp.single j 1 := by
  rw [rep, Uq.liftRootLattice_K_single]
  exact opDiag_single _ _

theorem rep_K_neg (j : ℕ) :
    rep q s (Uq.K k q _ (-Finsupp.single 0 1)) (Finsupp.single j 1) =
      (((s * q ^ (-2 * (j : ℤ)))⁻¹ : kˣ) : k) • Finsupp.single j 1 := by
  rw [rep, Uq.liftRootLattice_K, ofAdd_neg, map_inv, Uq.torusHom_single]
  exact opDiag_single _ _

/-- The highest weight is `s`. -/
theorem rep_K_zero :
    rep q s (Uq.K k q _ (Finsupp.single 0 1)) (Finsupp.single 0 1) =
      (s : k) • Finsupp.single 0 1 := by
  simp [rep_K]

/-- `E F v_0 = (s - s⁻¹) / (q - q⁻¹) v_0`. -/
theorem rep_EF_zero :
    rep q s (Uq.E k q _ 0) (rep q s (Uq.F k q _ 0) (Finsupp.single 0 1)) =
      (((s : k) - ((s⁻¹ : kˣ) : k)) / ((q : k) - ((q⁻¹ : kˣ) : k))) • Finsupp.single 0 1 := by
  rw [rep_F, map_smul, rep_E_succ]
  simp [qInt]

/-- At `q = 2`, `s = 3` the vector `v_0` is killed by `E`. -/
theorem rep_E_zero_value :
    rep (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero)
        (Uq.E ℚ _ _ 0) (Finsupp.single 0 1) = 0 :=
  rep_E_zero _ _

/-- At `q = 2`, `s = 3` the highest weight is `3`. -/
theorem rep_K_zero_value :
    rep (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero)
        (Uq.K ℚ _ _ (Finsupp.single 0 1)) (Finsupp.single 0 1) =
      (3 : ℚ) • Finsupp.single 0 1 := by
  rw [rep_K_zero]
  rfl

/-- At `q = 2`, `s = 3` it is `F v_1 = 25/18 v_2`. -/
theorem rep_F_one_value :
    rep (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero)
        (Uq.F ℚ _ _ 0) (Finsupp.single 1 1) = (25 / 18 : ℚ) • Finsupp.single 2 1 := by
  rw [rep_F]
  congr 1
  rw [show ((1 : ℕ) : ℤ) + 1 = ((2 : ℕ) : ℤ) from rfl, qInt_natCast]
  simp [Finset.sum_range_succ]
  norm_num

/-- The divided powers of `F`. -/
theorem rep_F_divided (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (j n : ℕ) :
    (((q : k) - ((q⁻¹ : kˣ) : k)) ^ n / qFactorial q n) •
        (rep q s (Uq.F k q _ 0) ^ n) (Finsupp.single j 1) =
      (qBinomial q (n + j) j * ∏ i ∈ Finset.range n,
        ((s : k) * ((q ^ (-((i : ℤ) + j)) : kˣ) : k) -
          ((s⁻¹ : kˣ) : k) * ((q ^ ((i : ℤ) + j) : kˣ) : k))) • Finsupp.single (n + j) 1 :=
  rep_F_divided_single hq j n

/-- The lattice over the ring generated by `q^{±1}` and `s^{±1}` is kept by `E`, `K^{±1}` and the
divided powers of `F`. -/
theorem rep_lattice (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (x : ℕ →₀ k)
    (hx : x ∈ Submodule.span
      (Subring.closure {(q : k), ((q⁻¹ : kˣ) : k), (s : k), ((s⁻¹ : kˣ) : k)})
      (Set.range fun j : ℕ => Finsupp.single j (1 : k))) :
    rep q s (Uq.E k q _ 0) x ∈ Submodule.span
        (Subring.closure {(q : k), ((q⁻¹ : kˣ) : k), (s : k), ((s⁻¹ : kˣ) : k)})
        (Set.range fun j : ℕ => Finsupp.single j (1 : k)) ∧
      ∀ n : ℕ, (((q : k) - ((q⁻¹ : kˣ) : k)) ^ n / qFactorial q n) •
          (rep q s (Uq.F k q _ 0) ^ n) x ∈ Submodule.span
        (Subring.closure {(q : k), ((q⁻¹ : kˣ) : k), (s : k), ((s⁻¹ : kˣ) : k)})
        (Set.range fun j : ℕ => Finsupp.single j (1 : k)) :=
  let h := rep_lattice_mem hq _ (Subring.subset_closure (by simp)) (Subring.subset_closure (by simp))
    (Subring.subset_closure (by simp)) (Subring.subset_closure (by simp)) x hx
  ⟨h.1, h.2.2.2⟩

/-- For the weight `s = q^m` the vectors `v_j` with `j ≤ m` span a submodule, neither zero nor
everything. -/
theorem rep_supported_invariant (m : ℕ) (u : Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) :
    (∀ x ∈ Finsupp.supported k k (Set.Iic m),
        rep q (q ^ m) u x ∈ Finsupp.supported k k (Set.Iic m)) ∧
      Finsupp.supported k k (Set.Iic m) ≠ ⊥ ∧ Finsupp.supported k k (Set.Iic m) ≠ ⊤ :=
  ⟨rep_mem_supported (lowerCoeff_eq_zero rfl) u, supported_Iic_ne m⟩

/-- For `q` not a root of unity the module is reducible exactly for the weights `±q^m`. -/
theorem rep_reducible_iff (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) :
    (∃ N : Submodule k (ℕ →₀ k),
      (∀ u, ∀ x ∈ N, rep q s u x ∈ N) ∧ N ≠ ⊥ ∧ N ≠ ⊤) ↔ ∃ m : ℕ, s ^ 2 = q ^ (2 * m) :=
  exists_invariant_iff hq

/-- At the weight `s = q^m` it is no Verma module: `v_0` does not generate it. -/
theorem not_generated (m : ℕ) :
    ¬ ∀ x : ℕ →₀ k, ∃ u, rep q (q ^ m) u (Finsupp.single 0 1) = x := by
  intro h
  obtain ⟨u, hu⟩ := h (Finsupp.single (m + 1) 1)
  have hmem := (rep_supported_invariant q m u).1 _
    (Finsupp.single_mem_supported k (1 : k) (Set.mem_Iic.2 m.zero_le))
  rw [hu, Finsupp.mem_supported'] at hmem
  simpa using hmem (m + 1) (by simp)

/-- At `q = 2` the weight `4` gives a reducible module and the weight `3` an irreducible one. -/
theorem rep_reducible_values :
    (∃ N : Submodule ℚ (ℕ →₀ ℚ),
      (∀ u, ∀ x ∈ N, rep (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (4 : ℚ) four_ne_zero) u x ∈ N) ∧
        N ≠ ⊥ ∧ N ≠ ⊤) ∧
    ¬ ∃ N : Submodule ℚ (ℕ →₀ ℚ),
      (∀ u, ∀ x ∈ N, rep (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero) u x ∈ N) ∧
        N ≠ ⊥ ∧ N ≠ ⊤ := by
  have hq : ∀ m : ℕ, m ≠ 0 → (Units.mk0 (2 : ℚ) two_ne_zero) ^ m ≠ 1 := fun m hm h =>
    (one_lt_pow₀ (one_lt_two (α := ℚ)) hm).ne' (by simpa [Units.ext_iff] using h)
  rw [exists_invariant_iff hq, exists_invariant_iff hq]
  refine ⟨⟨2, by simp [Units.ext_iff]; norm_num⟩, ?_⟩
  rintro ⟨m, hm⟩
  have h : (9 : ℚ) = 4 ^ m := by
    simpa [Units.ext_iff, pow_mul, show (3 : ℚ) ^ 2 = 9 by norm_num,
      show (2 : ℚ) ^ 2 = 4 by norm_num] using hm
  rcases m with _ | _ | m
  · norm_num at h
  · norm_num at h
  · have : (16 : ℚ) ≤ 4 ^ (m + 2) := by
      calc (16 : ℚ) = 4 ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [← h] at this
    norm_num at this

/-- For a negative integral weight no coefficient of `F` vanishes. -/
theorem lowerCoeff_ne_zero_neg (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (m j : ℕ) :
    lowerCoeff q (q ^ (-((m : ℤ) + 1))) j ≠ 0 := by
  rw [Ne, lowerCoeff_eq_zero_iff hq]
  intro h
  refine hq (2 * (j + m + 1)) (by omega) ?_
  rw [← zpow_natCast _ (2 * j), ← zpow_natCast _ 2, ← zpow_mul] at h
  rw [← zpow_natCast, show ((2 * (j + m + 1) : ℕ) : ℤ) =
    ((2 * j : ℕ) : ℤ) + -(-((m : ℤ) + 1) * ((2 : ℕ) : ℤ)) by push_cast; ring, zpow_add, zpow_neg,
    ← h, mul_inv_cancel]

/-- For an integral weight at which no coefficient of `F` vanishes it is the Verma module of the
quantum group. -/
theorem exists_equiv_vermaModule (wt : (Fin 1 →₀ ℤ) →+ ℤ)
    (hs' : ∀ j : ℕ, lowerCoeff q (q ^ wt (Finsupp.single 0 1)) j ≠ 0) :
    ∃ f : VermaModuleB q (RootDatum.rootLattice CartanDatum.slTwo) wt ≃ₗ[k] (ℕ →₀ k),
      f (vermaVac q _ wt) = Finsupp.single 0 1 ∧
        ∀ u x, f (u • x) = rep q (q ^ wt (Finsupp.single 0 1)) u (f x) := by
  set s := q ^ wt (Finsupp.single 0 1) with hs
  let R := RootDatum.rootLattice CartanDatum.slTwo
  let _ : Module (Uq k q R) (ℕ →₀ k) := Module.compHom _ (rep q s).toRingHom
  have _ : IsScalarTower k (Uq k q R) (ℕ →₀ k) :=
    ⟨fun a u x => show rep q s (a • u) x = a • rep q s u x by rw [map_smul]; rfl⟩
  have hE : ∀ i, Uq.E k q R i • (Finsupp.single 0 1 : ℕ →₀ k) = 0 := fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    show rep q s _ _ = 0
    exact rep_E_single_zero _ _
  have hK : ∀ μ, Uq.K k q R μ • (Finsupp.single 0 1 : ℕ →₀ k) =
      ((q ^ wt μ : kˣ) : k) • Finsupp.single 0 1 := fun μ => by
    show rep q s _ _ = _
    obtain ⟨z, rfl⟩ : ∃ z : ℤ, μ = z • Finsupp.single 0 1 :=
      ⟨μ 0, Finsupp.ext fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; simp⟩
    rw [rep, Uq.liftRootLattice_K, ofAdd_zsmul, map_zpow, Uq.torusHom_single, map_zsmul,
      smul_eq_mul, mul_comm, zpow_mul, ← hs]
    induction z using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [zpow_add_one, zpow_add_one, Units.val_mul, Units.val_mul, Module.End.mul_apply]
      rw [show ((opK q s : (Module.End k (ℕ →₀ k))ˣ) : Module.End k (ℕ →₀ k)) (Finsupp.single 0 1) =
        (s : k) • Finsupp.single 0 1 by simp [opK, opDiag_single], map_smul, ih, smul_smul,
        mul_comm]
    | pred i ih =>
      rw [zpow_sub_one, zpow_sub_one, Units.val_mul, Units.val_mul, Module.End.mul_apply]
      rw [show (((opK q s)⁻¹ : (Module.End k (ℕ →₀ k))ˣ) : Module.End k (ℕ →₀ k)) (Finsupp.single 0 1) =
        ((s⁻¹ : kˣ) : k) • Finsupp.single 0 1 by simp [opK, opDiag_single], map_smul, ih, smul_smul,
        mul_comm]
  let g := (VermaModuleB.lift q R wt (Finsupp.single 0 1) hE hK).restrictScalars k
  have hF : ∀ j : ℕ, g (Uq.F k q R default ^ j • vermaVac q R wt) = vermaBasis hs' j := fun j => by
    show VermaModuleB.lift q R wt _ hE hK _ = _
    rw [map_smul, VermaModuleB.lift_vermaVac]
    show rep q s _ _ = _
    rw [map_pow, ← vermaBasis_zero hs']
    exact (rep_F_pow_vermaBasis hs' 0 j).trans (by rw [zero_add])
  refine ⟨LinearEquiv.ofBijective g ⟨?_, ?_⟩, VermaModuleB.lift_vermaVac (hE := hE) (hK := hK), fun u x => ?_⟩
  · refine LinearMap.ker_eq_bot.1 ?_
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have hmem : x ∈ Submodule.span k (Set.range fun j : ℕ => Uq.F k q R default ^ j • vermaVac q R wt) := by
      rw [VermaModuleB.span_F_pow_smul_vermaVac]
      exact Submodule.mem_top
    obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
    have ha : a = 0 := by
      have : Finsupp.linearCombination k (vermaBasis hs') a = 0 := by
        rw [← hx, map_finsuppSum, Finsupp.linearCombination_apply]
        simp only [map_smul, hF]
      exact linearIndependent_iff.1 (vermaBasis hs').linearIndependent a this
    simp [ha]
  · intro y
    refine Finsupp.induction_linear y ⟨0, map_zero g⟩ (fun a b ⟨x, hx⟩ ⟨z, hz⟩ => ⟨x + z, by rw [map_add, hx, hz]⟩) fun j c => ⟨(c * (∏ i ∈ Finset.range j, lowerCoeff q s i)⁻¹) •
      (Uq.F k q R default ^ j • vermaVac q R wt), by
      rw [map_smul, hF, vermaBasis_apply, smul_smul, mul_assoc,
        inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => hs' i), mul_one,
        Finsupp.smul_single, smul_eq_mul, mul_one]⟩
  · show VermaModuleB.lift q R wt _ hE hK (u • x) = _
    rw [map_smul]
    rfl

theorem basis_two (x y : ℕ) :
    PiTensorProduct.tprod k ![Finsupp.single x 1, Finsupp.single y (1 : k)] =
      tensorBasis k 2 ![x, y] := by
  rw [tensorBasis_apply]
  refine congrArg _ (funext fun i => ?_)
  fin_cases i <;> rfl

/-- Without factors an element acts by the counit. -/
theorem powRep_zero (u : Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) (x : ⨂[k]^0 (ℕ →₀ k)) :
    powRep q s 0 u x = Coalgebra.counit (R := k) u • x := by
  simp [powRep, Hopf.tensorPowerRep, Hopf.trivialRep]
  rw [mul_smul]
  exact congrArg _ ((PiTensorProduct.isEmptyEquiv (Fin 0)).symm_apply_apply x)

/-- On one factor the tensor power is the module itself, for the generators. -/
theorem powRep_one (v : ℕ →₀ k) :
    powRep q s 1 (Uq.E k q _ 0) (PiTensorProduct.tprod k ![v]) =
        PiTensorProduct.tprod k ![rep q s (Uq.E k q _ 0) v] ∧
      powRep q s 1 (Uq.F k q _ 0) (PiTensorProduct.tprod k ![v]) =
        PiTensorProduct.tprod k ![rep q s (Uq.F k q _ 0) v] ∧
      powRep q s 1 (Uq.K k q _ (Finsupp.single 0 1)) (PiTensorProduct.tprod k ![v]) =
        PiTensorProduct.tprod k ![rep q s (Uq.K k q _ (Finsupp.single 0 1)) v] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [powRep_E_tprod, Fin.sum_univ_one]
    exact congrArg _ (funext fun i => by fin_cases i; simp)
  · rw [powRep_F_tprod, Fin.sum_univ_one]
    exact congrArg _ (funext fun i => by fin_cases i; simp)
  · rw [powRep_K_tprod]
    exact congrArg _ (funext fun i => by fin_cases i; simp)

/-- `Δ E` on `v ⊗ w` is `E v ⊗ K w + v ⊗ E w`. -/
theorem powRep_two_E (v w : ℕ →₀ k) :
    powRep q s 2 (Uq.E k q _ 0) (PiTensorProduct.tprod k ![v, w]) =
      PiTensorProduct.tprod k ![rep q s (Uq.E k q _ 0) v,
          rep q s (Uq.K k q _ (Finsupp.single 0 1)) w] +
        PiTensorProduct.tprod k ![v, rep q s (Uq.E k q _ 0) w] := by
  rw [powRep_E_tprod, Fin.sum_univ_two]
  congr 1 <;> exact congrArg _ (funext fun i => by fin_cases i <;> simp)

/-- `Δ F` on `v ⊗ w` is `F v ⊗ w + K⁻¹ v ⊗ F w`. -/
theorem powRep_two_F (v w : ℕ →₀ k) :
    powRep q s 2 (Uq.F k q _ 0) (PiTensorProduct.tprod k ![v, w]) =
      PiTensorProduct.tprod k ![rep q s (Uq.F k q _ 0) v, w] +
        PiTensorProduct.tprod k ![rep q s (Uq.K k q _ (-Finsupp.single 0 1)) v,
          rep q s (Uq.F k q _ 0) w] := by
  rw [powRep_F_tprod, Fin.sum_univ_two]
  congr 1 <;> exact congrArg _ (funext fun i => by fin_cases i <;> simp)

/-- `Δ E` on two basis vectors: `E` on the left factor brings the weight of the right one. -/
theorem powRep_two_E_basis (a b : ℕ) :
    powRep q s 2 (Uq.E k q _ 0) (tensorBasis k 2 ![a, b]) =
      ((if a = 0 then 0 else 1) * ((s : k) * ((q⁻¹ : kˣ) : k) ^ (2 * b))) •
          tensorBasis k 2 ![a - 1, b] +
        (if b = 0 then (0 : k) else 1) • tensorBasis k 2 ![a, b - 1] := by
  rw [powRep_E_tensorBasis, Fin.sum_univ_two,
    show Finset.Ioi (0 : Fin 2) = {1} from rfl, show Finset.Ioi (1 : Fin 2) = ∅ from rfl,
    Finset.prod_singleton, Finset.prod_empty, mul_one]
  congr 3 <;> (funext i; fin_cases i <;> simp)

/-- At `q = 2`, `s = 3` the coproduct `E ⊗ K + 1 ⊗ E` sends `v_1 ⊗ v_0` to `3 v_0 ⊗ v_0`. -/
theorem powRep_two_E_value :
    powRep (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero) 2 (Uq.E ℚ _ _ 0)
        (PiTensorProduct.tprod ℚ ![Finsupp.single 1 1, Finsupp.single 0 1]) =
      (3 : ℚ) • PiTensorProduct.tprod ℚ ![Finsupp.single 0 1, Finsupp.single 0 1] := by
  rw [basis_two, basis_two, powRep_two_E_basis]
  simp

/-- **The closed formula of Jackson and Kerler**. -/
theorem braiding_formula (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (i j : ℕ) :
    braiding q s (Finsupp.single i 1 ⊗ₜ[k] Finsupp.single j 1) =
      ∑ n ∈ Finset.range (i + 1),
        (((s⁻¹ : kˣ) : k) ^ (i + j) * (q : k) ^ (2 * (i - n) * (j + n)) *
            (q : k) ^ (n * (n - 1) / 2) * qBinomial q (n + j) j *
            ∏ m ∈ Finset.range n, ((s : k) * ((q ^ (-((m : ℤ) + j)) : kˣ) : k) -
              ((s⁻¹ : kˣ) : k) * ((q ^ ((m : ℤ) + j) : kˣ) : k))) •
          (Finsupp.single (j + n) 1 ⊗ₜ[k] Finsupp.single (i - n) 1) :=
  braiding_single hq i j

/-- `Ř` on `v_0 ⊗ v_b`: it is `s^(-b) v_b ⊗ v_0`. -/
theorem braiding_zero_left (b : ℕ) :
    braiding q s (Finsupp.single 0 1 ⊗ₜ[k] Finsupp.single b 1) =
      ((s ^ (-(b : ℤ)) : kˣ) : k) • (Finsupp.single b 1 ⊗ₜ[k] Finsupp.single 0 1) := by
  simp [braiding, quasiR_single, cartanFactor_single, qFactorial]

/-- `Ř` fixes `v_0 ⊗ v_0`. -/
theorem braiding_zero_zero :
    braiding q s (Finsupp.single 0 1 ⊗ₜ[k] Finsupp.single 0 1) =
      Finsupp.single 0 1 ⊗ₜ[k] Finsupp.single 0 1 := by
  simp [braiding_zero_left]

/-- `Ř` on `v_1 ⊗ v_0`: it is `s⁻¹ v_0 ⊗ v_1 + (1 - s⁻²) v_1 ⊗ v_0`. -/
theorem braiding_one_zero (hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0) :
    braiding q s (Finsupp.single 1 1 ⊗ₜ[k] Finsupp.single 0 1) =
      ((s⁻¹ : kˣ) : k) • (Finsupp.single 0 1 ⊗ₜ[k] Finsupp.single 1 1) +
        (1 - ((s⁻¹ : kˣ) : k) ^ 2) • (Finsupp.single 1 1 ⊗ₜ[k] Finsupp.single 0 1) := by
  simp only [braiding, LinearMap.comp_apply, quasiR_single, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, pow_zero, pow_one, Module.End.one_apply, rep_E_one, rep_F,
    map_add, map_smul, TensorProduct.tmul_smul, smul_smul, cartanFactor_single,
    LinearEquiv.coe_coe, TensorProduct.comm_tmul, Nat.cast_zero]
  have hs := s.mul_inv
  congr 2
  · simp [qFactorial]
  · rw [qFactorial_succ, qFactorial_zero]
    have h1 : qInt q (1 : ℤ) = (1 : k) := by simp [qInt]
    simp only [Nat.cast_zero, zero_add, h1, neg_zero, zpow_zero, Units.val_one, mul_one, Nat.sub_self,
      Nat.zero_div, pow_zero, one_mul, div_one]
    field_simp
    linear_combination hs

/-- At `q = 2`, `s = 3` the coefficient of `v_1 ⊗ v_1` in `Ř (v_1 ⊗ v_1)` is
`q² s⁻² = 4 / 9`. -/
theorem braiding_one_one_value :
    (Finsupp.basisSingleOne.tensorProduct Finsupp.basisSingleOne).repr
        (braiding (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero)
          (Finsupp.single 1 1 ⊗ₜ[ℚ] Finsupp.single 1 1)) (1, 1) = 4 / 9 := by
  have hq : ∀ m : ℕ, m ≠ 0 → (Units.mk0 (2 : ℚ) two_ne_zero) ^ m ≠ 1 := fun m hm h =>
    (one_lt_pow₀ (one_lt_two (α := ℚ)) hm).ne' (by simpa [Units.ext_iff] using h)
  rw [braiding_formula _ _ hq]
  simp [Finset.sum_range_succ, qBinomial_self]
  norm_num

/-- At `q = 2`, `s = 3` the coefficient of `v_2 ⊗ v_0` in `Ř (v_2 ⊗ v_0)` is `40 / 81`: the term
`q (q - q⁻¹)² / [2]! E² ⊗ F²` of the series. -/
theorem braiding_two_zero_value :
    (Finsupp.basisSingleOne.tensorProduct Finsupp.basisSingleOne).repr
        (braiding (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero)
          (Finsupp.single 2 1 ⊗ₜ[ℚ] Finsupp.single 0 1)) (2, 0) = 40 / 81 := by
  have hq : ∀ m : ℕ, m ≠ 0 → (Units.mk0 (2 : ℚ) two_ne_zero) ^ m ≠ 1 := fun m hm h =>
    (one_lt_pow₀ (one_lt_two (α := ℚ)) hm).ne' (by simpa [Units.ext_iff] using h)
  rw [braiding_formula _ _ hq]
  simp [Finset.sum_range_succ, qBinomial_zero_right, Finset.prod_range_succ]
  norm_num

/-- The coefficient of `v_1 ⊗ v_1` in `Ř (v_2 ⊗ v_0)` is `q² (s⁻¹ - s⁻³)`. -/
theorem braiding_two_zero_one_one (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) :
    (Finsupp.basisSingleOne.tensorProduct Finsupp.basisSingleOne).repr
        (braiding q s (Finsupp.single 2 1 ⊗ₜ[k] Finsupp.single 0 1)) (1, 1) =
      (q : k) ^ 2 * (((s⁻¹ : kˣ) : k) - ((s⁻¹ : kˣ) : k) ^ 3) := by
  rw [braiding_formula q s hq]
  simp [Finset.sum_range_succ, qBinomial_zero_right]
  have := s.ne_zero
  field_simp

/-- At `q = 2`, `s = 3` the coefficient of `v_1 ⊗ v_1` in `Ř (v_2 ⊗ v_0)` is
`4 (1/3 - 1/27) = 32 / 27`. -/
theorem braiding_two_zero_one_one_value :
    (Finsupp.basisSingleOne.tensorProduct Finsupp.basisSingleOne).repr
        (braiding (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero)
          (Finsupp.single 2 1 ⊗ₜ[ℚ] Finsupp.single 0 1)) (1, 1) = 32 / 27 := by
  rw [braiding_two_zero_one_one _ _ fun m hm h =>
    (one_lt_pow₀ (one_lt_two (α := ℚ)) hm).ne' (by simpa [Units.ext_iff] using h)]
  norm_num

/-- `Ř` commutes with `Δ F = F ⊗ 1 + K⁻¹ ⊗ F` at `v_0 ⊗ v_0`. -/
theorem braiding_F_zero (hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0) :
    braiding q s (Finsupp.single 1 1 ⊗ₜ[k] Finsupp.single 0 1 +
        ((s⁻¹ : kˣ) : k) • (Finsupp.single 0 1 ⊗ₜ[k] Finsupp.single 1 1)) =
      Finsupp.single 1 1 ⊗ₜ[k] Finsupp.single 0 1 +
        ((s⁻¹ : kˣ) : k) • (Finsupp.single 0 1 ⊗ₜ[k] Finsupp.single 1 1) := by
  rw [map_add, map_smul, braiding_one_zero q s hq, braiding_zero_left, smul_smul]
  simp only [zpow_neg, zpow_natCast, pow_one, Units.val_inv_eq_inv_val]
  match_scalars <;> ring

/-- For generic parameters `Ř` commutes with the action of `U` on two factors. -/
theorem braiding_commute_powRep (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    (hs : ∀ m : ℕ, s ^ 2 ≠ q ^ (2 * m))
    (u : Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) :
    Commute (TensorPower.adjacentOperator k (ℕ →₀ k) 2 0 (braiding q s)) (powRep q s 2 u) :=
  adjacentOperator_commute_powRep hq (fun j => (lowerCoeff_eq_zero_iff hq j).not.2 (hs j)) 0 u

/-- For generic parameters `Ř` satisfies the braid relation on three factors. -/
theorem braiding_braid_relation (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    (hs : ∀ m : ℕ, s ^ 2 ≠ q ^ (2 * m)) :
    TensorPower.adjacentOperator k (ℕ →₀ k) 3 0 (braiding q s) *
        TensorPower.adjacentOperator k (ℕ →₀ k) 3 1 (braiding q s) *
        TensorPower.adjacentOperator k (ℕ →₀ k) 3 0 (braiding q s) =
      TensorPower.adjacentOperator k (ℕ →₀ k) 3 1 (braiding q s) *
        TensorPower.adjacentOperator k (ℕ →₀ k) 3 0 (braiding q s) *
        TensorPower.adjacentOperator k (ℕ →₀ k) 3 1 (braiding q s) := by
  obtain ⟨ρ, hρ, -⟩ :=
    exists_braidGroup hq (fun j => (lowerCoeff_eq_zero_iff (s := s) hq j).not.2 (hs j)) 3
  have h : (Braid.BraidGroup.σ 0 : Braid.BraidGroup 3) * Braid.BraidGroup.σ 1 *
      Braid.BraidGroup.σ 0 = Braid.BraidGroup.σ 1 * Braid.BraidGroup.σ 0 * Braid.BraidGroup.σ 1 :=
    mul_inv_eq_one.1 (PresentedGroup.one_of_mem
      (rels := Braid.artinRelators 3) (Or.inr ⟨0, 1, rfl, rfl⟩))
  have h' := congrArg (fun b => (ρ b).val) h
  simpa [hρ, mul_assoc] using h'

/-- On two factors this member is no multiple of the identity: it moves `v_0 ⊗ v_1` to a multiple
of `v_1 ⊗ v_0`. -/
theorem adjacentOperator_two :
    TensorPower.adjacentOperator k (ℕ →₀ k) 2 0 (braiding q s)
        (PiTensorProduct.tprod k ![Finsupp.single 0 1, Finsupp.single 1 1]) =
      ((s⁻¹ : kˣ) : k) • PiTensorProduct.tprod k ![Finsupp.single 1 1, Finsupp.single 0 1] := by
  rw [TensorPower.adjacentOperator_tprod (a := 0) (b := 1) 0 (by decide) rfl rfl]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, braiding_zero_left, Nat.cast_one,
    zpow_neg_one, map_smul, TensorPower.insertTwo_tmul]
  congr 2
  funext x
  fin_cases x <;> simp

theorem mem_level (n : ℕ) (j : Fin n → ℕ) (l : ℕ) (h : ∑ i, j i = l) :
    (PiTensorProduct.tprod k fun i => Finsupp.single (j i) (1 : k)) ∈ level k n l :=
  Submodule.subset_span ⟨j, h, rfl⟩

/-- A tensor one step below the top is not two steps below it. -/
theorem not_mem_level :
    (PiTensorProduct.tprod k ![Finsupp.single 1 1, Finsupp.single 0 (1 : k)]) ∉ level k 2 2 := by
  intro h
  let b := Basis.piTensorProduct (R := k) fun _ : Fin 2 => Finsupp.basisSingleOne (R := k) (ι := ℕ)
  have key : ∀ x ∈ level k 2 2, b.repr x ![1, 0] = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      have hb : (PiTensorProduct.tprod k fun i => Finsupp.single (j i) (1 : k)) = b j := by
        simp [b]
      beta_reduce
      rw [hb, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
      intro e
      subst e
      simp [Fin.sum_univ_two] at hj
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  have hb : (PiTensorProduct.tprod k ![Finsupp.single 1 1, Finsupp.single 0 (1 : k)]) =
      b ![1, 0] := by
    simp [b]
    congr 1
    funext i
    fin_cases i <;> rfl
  have := key _ h
  rw [hb, Module.Basis.repr_self, Finsupp.single_eq_same] at this
  exact one_ne_zero this

/-- Over the Laurent polynomials `E` on `v_a ⊗ v_b` is
`s q^(-2b) v_(a-1) ⊗ v_b + v_a ⊗ v_(b-1)`, with `v_(-1) = 0`. -/
theorem laurentE_two (a b : ℕ) :
    laurentE 2 (PiTensorProduct.tprod Laurent ![Finsupp.single a 1, Finsupp.single b 1]) =
      (if a = 0 then 0 else (MonoidAlgebra.single (Multiplicative.ofAdd (-2 * b, 1)) 1 : Laurent) •
        PiTensorProduct.tprod Laurent ![Finsupp.single (a - 1) 1, Finsupp.single b 1]) +
      if b = 0 then 0 else
        PiTensorProduct.tprod Laurent ![Finsupp.single a 1, Finsupp.single (b - 1) 1] := by
  rw [laurentE, Fin.sum_univ_two, LinearMap.add_apply, PiTensorProduct.map_tprod,
    PiTensorProduct.map_tprod]
  congr 1
  · split_ifs with ha
    · exact (PiTensorProduct.tprod Laurent).map_coord_zero 0 (by simp [ha])
    · let f : Fin 2 → ℕ →₀ Laurent := ![Finsupp.single (a - 1) 1, Finsupp.single b 1]
      have h := (PiTensorProduct.tprod Laurent).map_update_smul f 1
        (MonoidAlgebra.single (Multiplicative.ofAdd (-2 * (b : ℤ), (1 : ℤ))) 1) (f 1)
      rw [Function.update_eq_self] at h
      refine Eq.trans (congrArg _ (funext fun m => ?_)) h
      fin_cases m <;> simp [ha, f]
  · split_ifs with hb
    · exact (PiTensorProduct.tprod Laurent).map_coord_zero 1 (by simp [hb])
    · refine congrArg _ (funext fun m => ?_)
      fin_cases m <;> simp [hb]

/-- **The definition of Jackson and Kerler**: the highest weight space is the intersection of the
kernel of `E` and the eigenspace of `K ⊗ ⋯ ⊗ K` for `s^n q^(-2l)`. -/
theorem mem_highest_iff_weight (n l : ℕ) (x : ⨂[Laurent]^n (ℕ →₀ Laurent)) :
    x ∈ highest n l ↔
      PiTensorProduct.map (fun _ : Fin n => Finsupp.linearCombination Laurent fun j : ℕ =>
          Finsupp.single j (laurentWeight j : Laurent)) x =
        (MonoidAlgebra.single (Multiplicative.ofAdd (-2 * l, n)) 1 : Laurent) • x ∧
      laurentE n x = 0 := by
  set K := PiTensorProduct.map (fun _ : Fin n => Finsupp.linearCombination Laurent fun j : ℕ =>
    Finsupp.single j (laurentWeight j : Laurent)) with hKdef
  have hK : ∀ α, (tensorBasis Laurent n).repr (K x) α =
      MonoidAlgebra.single (Multiplicative.ofAdd (-2 * ∑ i, (α i : ℤ), (n : ℤ))) 1 *
        (tensorBasis Laurent n).repr x α := by
    intro α
    have h : (Finsupp.lapply α ∘ₗ (tensorBasis Laurent n).repr.toLinearMap) ∘ₗ K =
        (MonoidAlgebra.single (Multiplicative.ofAdd (-2 * ∑ i, (α i : ℤ), (n : ℤ))) 1 : Laurent) •
          (Finsupp.lapply α ∘ₗ (tensorBasis Laurent n).repr.toLinearMap) := by
      refine (tensorBasis Laurent n).ext fun β => ?_
      have hβ : K (tensorBasis Laurent n β) =
          (MonoidAlgebra.single (Multiplicative.ofAdd (-2 * ∑ i, (β i : ℤ), (n : ℤ))) 1 : Laurent) •
            tensorBasis Laurent n β := by
        have hw : ∀ m, Finsupp.single (β m) (laurentWeight (β m) : Laurent) =
          (laurentWeight (β m) : Laurent) • Finsupp.single (β m) 1 := fun m => by simp
        rw [tensorBasis_apply, hKdef, PiTensorProduct.map_tprod]
        simp only [Finsupp.linearCombination_single, one_smul, hw]
        rw [MultilinearMap.map_smul_univ]
        congr 1
        have h : ∀ i, (laurentWeight i : Laurent) =
          MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (-2 * (i : ℤ), 1)) := fun _ => rfl
        simp only [h]
        rw [← map_prod, ← ofAdd_sum, MonoidAlgebra.of_apply]
        congr 2
        exact Prod.ext (by simp [Prod.fst_sum, Finset.mul_sum]) (by simp [Prod.snd_sum])
      by_cases hαβ : β = α
      · subst hαβ
        simp [hβ]
      · simp [hβ, Finsupp.single_eq_of_ne (Ne.symm hαβ)]
    simpa using LinearMap.congr_fun h x
  rw [highest_eq]
  refine and_congr ?_ Iff.rfl
  rw [SetLike.mem_coe, Module.Basis.mem_span_image, ← (tensorBasis Laurent n).repr.injective.eq_iff,
    Finsupp.ext_iff, Set.subset_def]
  refine forall_congr' fun α => ?_
  rw [hK, map_smul, Finsupp.smul_apply, smul_eq_mul, SetLike.mem_coe, Finsupp.mem_support_iff,
    Set.mem_ofPred_eq]
  refine ⟨fun h => ?_, fun h h0 => ?_⟩
  · by_cases h0 : (tensorBasis Laurent n).repr x α = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [← h h0, Nat.cast_sum]
  · have := (MonoidAlgebra.single_left_inj one_ne_zero).1 (mul_right_cancel₀ h0 h)
    simpa [← Nat.cast_sum] using this

/-- At the top the highest weight space is the free module on the top vector. -/
theorem highest_zero (n : ℕ) :
    highest n 0 = Laurent ∙ PiTensorProduct.tprod Laurent fun _ : Fin n => Finsupp.single 0 1 := by
  have h : {j : Fin n → ℕ | ∑ i, j i = 0} = {0} := by
    ext j
    simp [funext_iff]
  rw [highest, h, Set.image_singleton]
  refine inf_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  show laurentE n _ = 0
  rw [laurentE, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [PiTensorProduct.map_tprod]
  exact (PiTensorProduct.tprod Laurent).map_coord_zero i (by simp)

/-- The scalars are Laurent polynomials with integer coefficients: no highest weight vector is half
the top vector. -/
theorem two_smul_ne_top (n : ℕ) : ∀ x ∈ highest n 0,
    (2 : Laurent) • x ≠ PiTensorProduct.tprod Laurent fun _ => Finsupp.single 0 1 := by
  intro x _ h
  have h1 := congrArg (LawrenceKrammer.laurentEval (1 : ℤˣ) 1) (congrArg (PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra Laurent (Fin n) Laurent).compLinearMap fun _ =>
      Finsupp.lapply 0)) h)
  rw [map_smul, smul_eq_mul, map_mul, map_ofNat] at h1
  simp at h1
  omega

/-- One step below the top of two factors `w_1 = v_1 ⊗ v_0 - s v_0 ⊗ v_1` is a highest weight
vector. -/
theorem sub_mem_highest_one :
    PiTensorProduct.tprod Laurent ![Finsupp.single 1 1, Finsupp.single 0 1] +
        (MonoidAlgebra.single (Multiplicative.ofAdd (0, 1)) (-1) : Laurent) •
          PiTensorProduct.tprod Laurent ![Finsupp.single 0 1, Finsupp.single 1 1] ∈
      highest 2 1 := by
  refine ⟨add_mem (Submodule.subset_span ⟨![1, 0], rfl, ?_⟩)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨![0, 1], rfl, ?_⟩)), ?_⟩
  · exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
  · exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
  · show laurentE 2 _ = 0
    rw [map_add, map_smul, laurentE_two, laurentE_two]
    simp [← add_smul]

/-- The vector `v_1 ⊗ v_0` alone is none. -/
theorem single_one_zero_not_mem_highest :
    PiTensorProduct.tprod Laurent ![Finsupp.single 1 1, Finsupp.single 0 1] ∉ highest 2 1 := by
  intro h
  have h0 := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra Laurent (Fin 2)
    Laurent).compLinearMap fun _ => Finsupp.lapply 0)) (show laurentE 2 _ = 0 from h.2)
  simp [laurentE_two, Fin.prod_univ_two] at h0

/-- The top vector is not one step below itself. -/
theorem top_not_mem_highest :
    PiTensorProduct.tprod Laurent ![Finsupp.single 0 1, Finsupp.single 0 1] ∉ highest 2 1 := by
  intro h
  let f := PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra Laurent (Fin 2)
    Laurent).compLinearMap fun _ => Finsupp.lapply 0)
  have hf : highest 2 1 ≤ LinearMap.ker f := by
    refine inf_le_left.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨j, hj, rfl⟩
    rw [Set.mem_ofPred_eq, Fin.sum_univ_two] at hj
    obtain h | h : j 0 ≠ 0 ∨ j 1 ≠ 0 := by omega
    all_goals simp [f, Fin.prod_univ_two, h]
  simpa [f, Fin.prod_univ_two] using hf h

/-- The vector `v_2 ⊗ v_0`, two steps below the top, is no highest weight vector. -/
theorem single_two_zero_not_mem_highest :
    PiTensorProduct.tprod Laurent ![Finsupp.single 2 1, Finsupp.single 0 1] ∉ highest 2 2 := by
  intro h
  have h0 := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra Laurent (Fin 2)
    Laurent).compLinearMap ![Finsupp.lapply 1, Finsupp.lapply 0])) (show laurentE 2 _ = 0 from h.2)
  simp [laurentE_two, Fin.prod_univ_two] at h0

/-- The coefficient of a term of `E` on a basis vector of the tensor power is a monomial. -/
theorem prod_laurentWeight (n : ℕ) (α : Fin n → ℕ) (l : Fin n) :
    ∏ m ∈ Finset.Ioi l, (laurentWeight (α m) : Laurent) = MonoidAlgebra.single
      (Multiplicative.ofAdd (-2 * ∑ m ∈ Finset.Ioi l, (α m : ℤ), (n - 1 - l : ℤ))) 1 := by
  have h : ∀ i, (laurentWeight i : Laurent) =
    MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (-2 * (i : ℤ), 1)) := fun _ => rfl
  simp only [h]
  rw [← map_prod, ← ofAdd_sum, MonoidAlgebra.of_apply]
  congr 2
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum, Finset.mul_sum]
  · have := l.isLt
    simp [Prod.snd_sum]
    omega

/-- **The vectors `w_{i,j} = a_{i,j} - s^(j-i) q⁻² b_j - s^(i-j) b_i` of Jackson and Kerler
are highest weight vectors**. -/
theorem w_mem_highest (n : ℕ) (i j : Fin n) (hij : i < j) :
    tensorBasis Laurent n (Pi.single i 1 + Pi.single j 1) +
        (MonoidAlgebra.single (Multiplicative.ofAdd (-2, (j : ℤ) - i)) (-1) : Laurent) •
          tensorBasis Laurent n (Pi.single j 2) +
        (MonoidAlgebra.single (Multiplicative.ofAdd (0, (i : ℤ) - j)) (-1) : Laurent) •
          tensorBasis Laurent n (Pi.single i 2) ∈ highest n 2 := by
  have hlev : ∀ α : Fin n → ℕ, ∑ m, α m = 2 → tensorBasis Laurent n α ∈
      Submodule.span Laurent (tensorBasis Laurent n '' {α | ∑ i, α i = 2}) := fun α h =>
    Submodule.subset_span ⟨α, h, rfl⟩
  rw [highest_eq]
  refine ⟨add_mem (add_mem (hlev _ ?_) (Submodule.smul_mem _ _ (hlev _ ?_)))
      (Submodule.smul_mem _ _ (hlev _ ?_)), ?_⟩
  iterate 3 simp [Finset.sum_add_distrib]
  show laurentE n _ = 0
  have hb : ∀ a : Fin n, laurentE n (tensorBasis Laurent n (Pi.single a 2)) =
      (MonoidAlgebra.single (Multiplicative.ofAdd (0, (n - 1 - a : ℤ))) 1 : Laurent) •
        tensorBasis Laurent n (Pi.single a 1) := fun a => by
    rw [laurentE_tensorBasis, Finset.sum_eq_single a (fun b _ hb => by
      simp [Pi.single_eq_of_ne hb]) (by simp), prod_laurentWeight,
      Finset.sum_eq_zero fun x hx => by simp [Pi.single_eq_of_ne (Finset.mem_Ioi.1 hx).ne'],
      Pi.single_eq_same, if_neg two_ne_zero, one_mul, mul_zero]
    congr 2
    exact funext fun x => by by_cases h : x = a <;> simp [h]
  have ha : laurentE n (tensorBasis Laurent n (Pi.single i 1 + Pi.single j 1)) =
      (MonoidAlgebra.single (Multiplicative.ofAdd (-2, (n - 1 - i : ℤ))) 1 : Laurent) •
          tensorBasis Laurent n (Pi.single j 1) +
        (MonoidAlgebra.single (Multiplicative.ofAdd (0, (n - 1 - j : ℤ))) 1 : Laurent) •
          tensorBasis Laurent n (Pi.single i 1) := by
    have hij' : i ≠ j := hij.ne
    rw [laurentE_tensorBasis, ← Finset.sum_subset (Finset.subset_univ {i, j}) (fun x _ hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [Pi.single_eq_of_ne hx.1, Pi.single_eq_of_ne hx.2]), Finset.sum_pair hij',
      prod_laurentWeight, prod_laurentWeight,
      Finset.sum_eq_single_of_mem j (Finset.mem_Ioi.2 hij) (fun x hx hxj => by
        simp [Pi.single_eq_of_ne (Finset.mem_Ioi.1 hx).ne', Pi.single_eq_of_ne hxj]),
      Finset.sum_eq_zero fun x hx => by
        simp [Pi.single_eq_of_ne (Finset.mem_Ioi.1 hx).ne',
          Pi.single_eq_of_ne (hij.trans (Finset.mem_Ioi.1 hx)).ne']]
    congr 1
    · congr 2
      · simp [hij']
      · funext x
        by_cases h : x = i
        · subst h; simp [hij']
        · simp [h]
    · congr 2
      · simp [hij'.symm]
      · funext x
        by_cases h : x = j
        · subst h; simp [hij'.symm]
        · simp [h]
  simp only [map_add, map_smul, ha, hb, smul_smul, MonoidAlgebra.single_mul_single, ← ofAdd_add,
    Prod.mk_add_mk]
  rw [show (j : ℤ) - i + (n - 1 - j) = n - 1 - i by ring,
    show (i : ℤ) - j + (n - 1 - i) = n - 1 - j by ring, add_assoc, add_add_add_comm, ← add_smul,
    ← add_smul, add_zero, add_zero, ← MonoidAlgebra.single_add, ← MonoidAlgebra.single_add]
  simp

/-- **The highest weight spaces are free** over the ring of Laurent polynomials. -/
theorem free_highest' {n : ℕ} (hn : 1 ≤ n) (l : ℕ) : Module.Free Laurent (highest n l) :=
  free_highest hn l

/-- The rank `l` steps below the top of `n` factors is `binom(n + l - 2, l)`. -/
theorem finrank_highest' {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    Module.finrank Laurent (highest n l) = (n + l - 2).choose l :=
  finrank_highest hn l

/-- The coefficients of a basis vector of the tensor power are evaluated. -/
theorem evalPower_smul_tprod (n : ℕ) (j : Fin n → ℕ) (c : Laurent) :
    evalPower q s n (c • PiTensorProduct.tprod Laurent fun i => Finsupp.single (j i) 1) =
      LawrenceKrammer.laurentEval q s c •
        PiTensorProduct.tprod k fun i => Finsupp.single (j i) (1 : k) := by
  rw [← tensorBasis_apply, ← tensorBasis_apply, map_smulₛₗ]
  congr 1
  refine (tensorBasis k n).repr.injective (Finsupp.ext fun α => ?_)
  rw [repr_evalPower, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply,
    Finsupp.single_apply, apply_ite (LawrenceKrammer.laurentEval q s), map_one, map_zero]

/-- **The operator `E` is that of the quantum group**: evaluation at `q` and `s` carries it to the
action of `U` on the tensor power of the generic Verma module. -/
theorem evalPower_laurentE (n : ℕ) (x : ⨂[Laurent]^n (ℕ →₀ Laurent)) :
    evalPower q s n (laurentE n x) = powRep q s n (Uq.E k q _ 0) (evalPower q s n x) :=
  (powRep_E_evalPower q s n x).symm

/-- **The extension of scalars** of a highest weight space consists of the vectors `l` steps below
the top that `E` kills, for all parameters. -/
theorem mem_highestBaseChange (n l : ℕ) (x : ⨂[k]^n (ℕ →₀ k)) :
    x ∈ highestBaseChange q s n l ↔
      x ∈ level k n l ∧ powRep q s n (Uq.E k q _ 0) x = 0 := by
  rw [highestBaseChange_eq]
  rfl

/-- It is the tensor product of the highest weight space with the field. -/
theorem exists_equiv_baseChange {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    letI : Algebra Laurent k := (LawrenceKrammer.laurentEval q s).toAlgebra
    ∃ f : k ⊗[Laurent] highest n l ≃ₗ[k] highestBaseChange q s n l,
      ∀ w : highest n l, (f (1 ⊗ₜ[Laurent] w) : ⨂[k]^n (ℕ →₀ k)) = evalPower q s n w :=
  exists_equiv_highestBaseChange q s hn l

/-- When `q` and `s` satisfy no algebraic relation, the highest weight space over the Laurent
polynomials is the part of its extension of scalars with such coefficients. -/
theorem mem_highest_iff (h : Function.Injective (LawrenceKrammer.laurentEval q s)) (n l : ℕ)
    (x : ⨂[Laurent]^n (ℕ →₀ Laurent)) :
    x ∈ highest n l ↔ evalPower q s n x ∈ highestBaseChange q s n l := by
  refine ⟨fun hx => Submodule.subset_span ⟨x, hx, rfl⟩, fun hx => ?_⟩
  rw [mem_highestBaseChange, mem_level_iff, ← evalPower_laurentE] at hx
  rw [highest_eq]
  refine ⟨Module.Basis.mem_span_image _ |>.2 fun α hα => hx.1 α ?_, ?_⟩
  · rw [repr_evalPower, Ne, map_eq_zero_iff _ h]
    exact Finsupp.mem_support_iff.1 hα
  · refine (tensorBasis Laurent n).repr.injective (Finsupp.ext fun α => h ?_)
    rw [← repr_evalPower, hx.2]
    simp

/-- Two steps below the top the extension of scalars has the dimension `n (n - 1) / 2`, for all
parameters. -/
theorem finrank_highestBaseChange_two (n : ℕ) :
    Module.finrank k (highestBaseChange q s n 2) = n.choose 2 :=
  finrank_highest_two n

/-- One step below the top of two factors it has dimension one, also at `s = ±1`. -/
theorem finrank_highestBaseChange_one : Module.finrank k (highestBaseChange q s 2 1) = 1 :=
  finrank_highestBaseChange one_le_two 1

/-- At `q = 2`, `s = 3` the highest weight vector one step below the top of two factors is
`v_1 ⊗ v_0 - 3 v_0 ⊗ v_1`. -/
theorem sub_mem_highestBaseChange_value :
    PiTensorProduct.tprod ℚ ![Finsupp.single 1 1, Finsupp.single 0 (1 : ℚ)] +
      (-3 : ℚ) • PiTensorProduct.tprod ℚ ![Finsupp.single 0 1, Finsupp.single 1 (1 : ℚ)] ∈
        highestBaseChange (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero) 2 1 := by
  rw [mem_highestBaseChange, basis_two, basis_two]
  refine ⟨add_mem (Submodule.subset_span ⟨![1, 0], rfl, (tensorBasis_apply 2 _).symm⟩)
    (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨![0, 1], rfl, (tensorBasis_apply 2 _).symm⟩)), ?_⟩
  simp [powRep_two_E_basis, ← add_smul]

/-- At `q = 2`, `s = 3` the vector `v_2 ⊗ v_0 - 9 v_0 ⊗ v_2` is no highest weight vector. -/
theorem sub_not_mem_highestBaseChange :
    PiTensorProduct.tprod ℚ ![Finsupp.single 2 1, Finsupp.single 0 (1 : ℚ)] -
        (9 : ℚ) • PiTensorProduct.tprod ℚ ![Finsupp.single 0 1, Finsupp.single 2 (1 : ℚ)] ∉
      highestBaseChange (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero) 2 2 := by
  intro h
  have h2 := ((mem_highestBaseChange _ _ _ _ _).1 h).2
  rw [basis_two, basis_two, map_sub, map_smul, powRep_two_E_basis, powRep_two_E_basis] at h2
  simpa using congrArg (fun v => (tensorBasis ℚ 2).repr v ![1, 0]) h2

/-- For generic parameters the braidings preserve the highest weight spaces. -/
theorem adjacentOperator_mem_highest' (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    (hs : ∀ m : ℕ, s ^ 2 ≠ q ^ (2 * m)) (n l : ℕ)
    (i : Fin (n - 1)) (x : ⨂[k]^n (ℕ →₀ k)) (hx : x ∈ highestBaseChange q s n l) :
    TensorPower.adjacentOperator k (ℕ →₀ k) n i (braiding q s) x ∈ highestBaseChange q s n l :=
  adjacentOperator_mem_highest hq (fun j => (lowerCoeff_eq_zero_iff hq j).not.2 (hs j)) i hx

/-- For `q` not a root of unity a level is the eigenspace of `K` for `s^n q^(-2l)`. -/
theorem level_eq_eigenspace (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (n l : ℕ)
    (x : ⨂[k]^n (ℕ →₀ k)) :
    x ∈ level k n l ↔
      weightOperator q s n x = ((s : k) ^ n * ((q⁻¹ : kˣ) : k) ^ (2 * l)) • x :=
  mem_level_iff_K hq

/-- The level `l` of `n` factors has the dimension `binom(n + l - 1, l)`, the number of the
multisets of size `l` on the `n` places. -/
theorem finrank_level_eq (n l : ℕ) :
    Module.finrank k (level k n l) = (n + l - 1).choose l :=
  finrank_level n l

/-- Over `ℚ` the tensor `v_1 ⊗ v_0` is not two steps below the top. -/
theorem not_mem_level_rat :
    (PiTensorProduct.tprod ℚ ![Finsupp.single 1 1, Finsupp.single 0 (1 : ℚ)]) ∉ level ℚ 2 2 :=
  not_mem_level

theorem weightOperator_zero (x : ⨂[k]^0 (ℕ →₀ k)) : weightOperator q s 0 x = x := by
  rw [weightOperator, powRep_zero]
  simp [Uq.counit_apply]

/-- `K ⊗ K` multiplies `v_a ⊗ v_b` by `s² q^(-2(a+b))`. -/
theorem weightOperator_two (a b : ℕ) :
    weightOperator q s 2 (PiTensorProduct.tprod k ![Finsupp.single a 1, Finsupp.single b 1]) =
      ((s * s * q ^ (-2 * ((a : ℤ) + b)) : kˣ) : k) •
        PiTensorProduct.tprod k ![Finsupp.single a 1, Finsupp.single b 1] := by
  have h : (fun m : Fin 2 => rep q s (Uq.K k q _ (Finsupp.single 0 1))
      (![Finsupp.single a 1, Finsupp.single b 1] m)) = fun m =>
      ((s * q ^ (-2 * ((![a, b] m : ℕ) : ℤ)) : kˣ) : k) •
        ![Finsupp.single a 1, Finsupp.single b 1] m := by
    funext m
    fin_cases m <;> exact rep_K q s _
  rw [weightOperator, powRep_K_tprod, h, MultilinearMap.map_smul_univ, Fin.prod_univ_two,
    ← Units.val_mul, mul_mul_mul_comm, ← zpow_add]
  congr 3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  ring

/-- At `q = 2`, `s = 3` the top vector of two factors has weight `9` and `v_1 ⊗ v_0` weight
`9 / 4`. -/
theorem weightOperator_values :
    weightOperator (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero) 2
        (PiTensorProduct.tprod ℚ ![Finsupp.single 0 1, Finsupp.single 0 1]) =
      (9 : ℚ) • PiTensorProduct.tprod ℚ ![Finsupp.single 0 1, Finsupp.single 0 1] ∧
    weightOperator (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero) 2
        (PiTensorProduct.tprod ℚ ![Finsupp.single 1 1, Finsupp.single 0 1]) =
      (9 / 4 : ℚ) • PiTensorProduct.tprod ℚ ![Finsupp.single 1 1, Finsupp.single 0 1] := by
  rw [weightOperator_two, weightOperator_two]
  constructor <;> congr 1 <;> norm_num

theorem one_mem_commutant (n : ℕ) : (1 : Module.End k (⨂[k]^n (ℕ →₀ k))) ∈ commutant q s n :=
  one_mem _

/-- A map is an endomorphism of the module exactly when it commutes with `E`, `F` and `K`. -/
theorem mem_commutant_iff_generators (n : ℕ) (f : Module.End k (⨂[k]^n (ℕ →₀ k))) :
    f ∈ commutant q s n ↔ Commute f (powRep q s n (Uq.E k q _ 0)) ∧
      Commute f (powRep q s n (Uq.F k q _ 0)) ∧
        Commute f (powRep q s n (Uq.K k q _ (Finsupp.single 0 1))) := by
  constructor
  · intro h
    exact ⟨(h _ ⟨_, rfl⟩).symm, (h _ ⟨_, rfl⟩).symm, (h _ ⟨_, rfl⟩).symm⟩
  · rintro ⟨hE, hF, hK⟩ _ ⟨u, rfl⟩
    have hKneg : Commute f (powRep q s n (Uq.K k q _ (-Finsupp.single 0 1))) := by
      have h1 := congrArg (powRep q s n) (Uq.K_mul_K_neg (q := q)
        (R := RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1))
      have h2 := congrArg (powRep q s n) (Uq.K_neg_mul_K (q := q)
        (R := RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1))
      rw [map_mul, map_one] at h1 h2
      exact Commute.units_inv_right (u := ⟨_, _, h1, h2⟩) hK
    have hKμ : ∀ μ : Fin 1 →₀ ℤ, Commute f (powRep q s n (Uq.K k q _ μ)) := by
      intro μ
      obtain ⟨m, rfl⟩ : ∃ m : ℤ, μ = Finsupp.single 0 m := ⟨μ 0, Finsupp.unique_ext (by simp)⟩
      induction m with
      | zero => simp [Uq.K_zero]
      | succ m ih =>
        rw [Finsupp.single_add, ← Uq.K_mul_K, map_mul]
        exact ih.mul_right hK
      | pred m ih =>
        rw [sub_eq_add_neg, Finsupp.single_add, Finsupp.single_neg 0 (1 : ℤ), ← Uq.K_mul_K, map_mul]
        exact ih.mul_right hKneg
    obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k
      (Uq.Rel k q (RootDatum.rootLattice CartanDatum.slTwo)) u
    let π : FreeAlgebra k (Fin 1 ⊕ Fin 1 ⊕ (Fin 1 →₀ ℤ)) →ₐ[k]
        Uq k q (RootDatum.rootLattice CartanDatum.slTwo) := RingQuot.mkAlgHom k _
    symm
    show Commute f ((powRep q s n).comp π x)
    induction x using FreeAlgebra.induction with
    | grade0 c =>
      rw [AlgHom.commutes]
      exact (Algebra.commutes c f).symm
    | grade1 y =>
      rcases y with i | i | μ
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        exact hE
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        exact hF
      · exact hKμ μ
    | mul a b ha hb =>
      rw [map_mul]
      exact ha.mul_right hb
    | add a b ha hb =>
      rw [map_add]
      exact ha.add_right hb

/-- At `q = 2`, `s = 3` the operator `K` of one factor is no endomorphism of the module: it does
not commute with `F`. -/
theorem weightOperator_not_mem_commutant :
    weightOperator (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero) 1 ∉
      commutant (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero) 1 := by
  intro h
  set q : ℚˣ := Units.mk0 2 two_ne_zero with hq
  set s : ℚˣ := Units.mk0 3 three_ne_zero with hs
  have h0 := LinearMap.congr_fun ((mem_commutant_iff_generators q s 1 _).1 h).2.1.eq
    (PiTensorProduct.tprod ℚ ![Finsupp.single 0 1])
  rw [weightOperator, Module.End.mul_apply, Module.End.mul_apply,
    (powRep_one q s (Finsupp.single 0 1)).2.1, (powRep_one q s _).2.2,
    (powRep_one q s _).2.2, (powRep_one q s _).2.1, rep_F, map_smul, rep_K, rep_K, map_smul,
    rep_F, smul_smul, smul_smul] at h0
  have e := congrArg (PiTensorProduct.subsingletonEquiv (0 : Fin 1)) h0
  simp only [PiTensorProduct.subsingletonEquiv_apply_tprod] at e
  have e' := DFunLike.congr_fun e 1
  simp [hq, hs, qInt] at e' 
  norm_num at e'

/-- For generic parameters the braidings of neighbouring factors are endomorphisms of the module
`V^{⊗n}`. -/
theorem adjacentOperator_mem_commutant (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    (hs : ∀ m : ℕ, s ^ 2 ≠ q ^ (2 * m)) (n : ℕ) (i : Fin (n - 1)) :
    TensorPower.adjacentOperator k (ℕ →₀ k) n i (braiding q s) ∈ commutant q s n := by
  rw [commutant, Subalgebra.mem_centralizer_iff]
  rintro _ ⟨u, rfl⟩
  exact (adjacentOperator_commute_powRep hq
    (fun j => (lowerCoeff_eq_zero_iff hq j).not.2 (hs j)) i u).eq.symm

end QuantumGroup.GenericVerma.Tests
