/-
The spectrum of the counting field on the square lattice.
-/
import Canon.Lemmas.BulkGap.GroundGroup
import Canon.Lemmas.BulkGap.PeriodicSpectrum
import Canon.Lemmas.BulkGap.Spectrum
import Canon.Lemmas.Checks.Quantum.BulkHamiltonian
import Canon.Lemmas.LatticeDynamics.LatticeGeometry
import Canon.Lemmas.Quantum.Lattice.FiniteRangeDynamics
import Canon.Lemmas.Quantum.Lattice.PlanarModel

/-!
# The counting field

On the square lattice of qubits the unit field counts the sites in the upper level.  In the GNS
representation of the state with no such site the energy is the number of excitations, so its
spectrum is the set of the natural numbers.  Fields of other weights give each excitation the energy
of its site.

* `ComparisonTheorems.BulkGap.hasCommutator_siteTerm`: the energies of the single-entry operators.
* `ComparisonTheorems.BulkGap.exists_isResolvent_field_iff`: the spectrum of the counting field.
* `ComparisonTheorems.BulkGap.exists_vacuumGroup`: an algebra, a dynamics and a ground state of a field.
-/

open Filter Topology Complex
open Quantum.Lattice LatticeDynamics FurtherTheory
open scoped InnerProductSpace ComplexOrder

namespace ComparisonTheorems.BulkGap

variable {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A} {ω : A →ₗ[ℂ] ℂ}

/-- The energy of a configuration of a volume in the field of weights `c`. -/
noncomputable def fieldEnergy (c : Finset (Fin 2 → ℤ) → ℝ) (X : Finset (Fin 2 → ℤ))
    (u : ∀ _ : X, Fin 2) : ℝ :=
  ∑ Z : X.powerset, siteEnergy 2 c Z.1 fun i => u ⟨i, Finset.mem_powerset.1 Z.2 i.2⟩

/-- Terms off single sites vanish. -/
theorem card_eq_one_of_siteTerm_ne_zero {c : Finset (Fin 2 → ℤ) → ℝ} {Z : Finset (Fin 2 → ℤ)}
    (h : PlanarModel.siteTerm c Z ≠ 0) : Z.card = 1 := by
  by_contra h1
  refine h (opMatrix_injective ?_)
  rw [PlanarModel.siteTerm, opMatrix_diagonalOp]
  ext u v
  simp [siteEnergy, h1, opMatrix]

/-- The commutator of a local operator with the energy of a field. -/
theorem hasCommutator_siteTerm (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    (c : Finset (Fin 2 → ℤ) → ℝ) (X : Finset (Fin 2 → ℤ)) (a : VolumeOp (fun _ => 2) X) :
    HasCommutator ι (PlanarModel.siteTerm c) (ι X a)
      (ι X (diagonalOp X (fieldEnergy c X) * a - a * diagonalOp X (fieldEnergy c X))) := by
  have hH : volumeHamiltonian (PlanarModel.siteTerm c) X = diagonalOp X (fieldEnergy c X) := by
    refine opMatrix_injective ?_
    rw [opMatrix_volumeHamiltonian (Φ := PlanarModel.siteTerm c) (fun Z => siteEnergy 2 c Z)
      (fun _ => rfl), opMatrix_diagonalOp]
    rfl
  have hlim := tendsto_commutator (Φ := PlanarModel.siteTerm c) hι (subset_refl X)
    (fun Z hZ hd => ?_) a
  · rwa [hH, includeOp_of_refl] at hlim
  · obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 (card_eq_one_of_siteTerm_ne_zero hZ)
    simpa using hd

/-- The unit field has integral energies. -/
theorem exists_fieldEnergy_eq (X : Finset (Fin 2 → ℤ)) (u : ∀ _ : X, Fin 2) :
    ∃ n : ℕ, fieldEnergy (fun _ => 1) X u = n := by
  refine ⟨∑ Z : X.powerset, if (Z.1.card = 1 ∧ (fun i : Z.1 =>
    u ⟨i, Finset.mem_powerset.1 Z.2 i.2⟩) ≠ fun _ => 0) then 1 else 0, ?_⟩
  rw [fieldEnergy]
  push_cast
  rfl

/-- The vacuum has no energy. -/
theorem fieldEnergy_zero (c : Finset (Fin 2 → ℤ) → ℝ) (X : Finset (Fin 2 → ℤ)) :
    fieldEnergy c X (fun _ => 0) = 0 :=
  Finset.sum_eq_zero fun Z _ => by simp [siteEnergy]

/-- With every site of a volume excited the energy is the sum of the weights. -/
theorem fieldEnergy_one (c : Finset (Fin 2 → ℤ) → ℝ) (X : Finset (Fin 2 → ℤ)) :
    fieldEnergy c X (fun _ => 1) = ∑ p ∈ X, c {p} := by
  have h : ∀ Z : X.powerset, siteEnergy 2 c Z.1 (fun _ => 1) =
      if Z.1.card = 1 then c Z else 0 := fun Z => by
    refine if_congr (and_iff_left_of_imp fun h => ?_) rfl rfl
    obtain ⟨q, hq⟩ := Finset.card_eq_one.1 h
    exact fun h' => one_ne_zero (congrFun h' ⟨q, by simp [hq]⟩)
  simp only [fieldEnergy, h]
  rw [Finset.sum_coe_sort X.powerset fun Z => if Z.card = 1 then c Z else 0, ← Finset.sum_filter,
    ← Finset.powersetCard_eq_filter, Finset.powersetCard_one, Finset.sum_map]
  rfl

/-- The vacuum sees the column of the zero configuration. -/
theorem apply_star_mul (hω : IsVacuum ι ω) (X : Finset (Fin 2 → ℤ))
    (a b : VolumeOp (fun _ => 2) X) : ω (star (ι X a) * ι X b) =
      ∑ u, star (opMatrix a u fun _ => 0) * opMatrix b u fun _ => 0 := by
  have hs : opMatrix (star a) = star (opMatrix a) := by
    conv_lhs => rw [show a = Matrix.toEuclideanCLM (𝕜 := ℂ) (opMatrix a) from
      (StarAlgEquiv.apply_symm_apply _ a).symm, ← map_star]
    exact StarAlgEquiv.symm_apply_apply _ _
  rw [← map_star, ← map_mul, hω.apply_local, show opMatrix (star a * b) = opMatrix (star a) *
    opMatrix b from map_mul _ _ _, hs]
  rfl

/-- The commutator with the energy multiplies the entries of that column by their energies. -/
theorem opMatrix_commutator_zero (c : Finset (Fin 2 → ℤ) → ℝ) (X : Finset (Fin 2 → ℤ))
    (a : VolumeOp (fun _ => 2) X) (u : ∀ _ : X, Fin 2) :
    opMatrix (diagonalOp X (fieldEnergy c X) * a - a * diagonalOp X (fieldEnergy c X)) u
      (fun _ => 0) = fieldEnergy c X u * opMatrix a u fun _ => 0 := by
  rw [show opMatrix (diagonalOp X (fieldEnergy c X) * a - a * diagonalOp X (fieldEnergy c X)) =
    opMatrix (diagonalOp X (fieldEnergy c X)) * opMatrix a -
      opMatrix a * opMatrix (diagonalOp X (fieldEnergy c X)) by
    simp only [opMatrix, map_sub, map_mul], opMatrix_diagonalOp]
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, fieldEnergy_zero]

/-- The energies of a field of nonnegative weights are nonnegative. -/
theorem fieldEnergy_nonneg {c : Finset (Fin 2 → ℤ) → ℝ} (hc : ∀ p, 0 ≤ c {p})
    (X : Finset (Fin 2 → ℤ)) (u : ∀ _ : X, Fin 2) : 0 ≤ fieldEnergy c X u :=
  Finset.sum_nonneg fun Z _ => by
    rw [siteEnergy]
    split_ifs with h
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.1 h.1
      exact hq ▸ hc q
    · exact le_rfl

/-- The vacuum is a ground state of every field of nonnegative weights. -/
theorem isGroundState_siteTerm (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (hω : IsVacuum ι ω)
    {c : Finset (Fin 2 → ℤ) → ℝ} (hc : ∀ p, 0 ≤ c {p}) :
    IsGroundState ι (PlanarModel.siteTerm c) ω := by
  refine ⟨hι, hω.isState, fun Z => isSelfAdjoint_diagonalOp Z _, fun X a => ?_⟩
  refine ⟨_, hasCommutator_siteTerm hι c X a, ?_⟩
  rw [apply_star_mul hω]
  refine Finset.sum_nonneg fun u _ => ?_
  rw [opMatrix_commutator_zero, mul_left_comm]
  exact mul_nonneg (by exact_mod_cast fieldEnergy_nonneg hc X u) (star_mul_self_nonneg _)

section Field

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H} {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} {U : ℝ → H →L[ℂ] H}

/-- Fields have the range zero. -/
theorem dist_le_of_siteTerm_ne_zero {c : Finset (Fin 2 → ℤ) → ℝ} (Z : Finset (Fin 2 → ℤ))
    (hZ : PlanarModel.siteTerm c Z ≠ 0) (x : Fin 2 → ℤ) (hx : x ∈ Z) (y : Fin 2 → ℤ) (hy : y ∈ Z) :
    (supGeometry (Fin 2)).dist x y ≤ 0 := by
  obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 (card_eq_one_of_siteTerm_ne_zero hZ)
  rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy, SiteGeometry.dist_self]

/-- Bounded weights give bounded terms. -/
theorem norm_siteTerm_le {c : Finset (Fin 2 → ℤ) → ℝ} {M : ℝ} (hM : ∀ Z, |c Z| ≤ M)
    (Z : Finset (Fin 2 → ℤ)) : ‖PlanarModel.siteTerm c Z‖ ≤ M := by
  rw [PlanarModel.siteTerm_eq_smul, norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (PlanarModel.norm_field Z).1).trans (hM Z)

/-- In a field the single-entry operators are eigenvectors of the generator of the dynamics. -/
theorem hasDerivAt_dynamics_matrixUnit {c : Finset (Fin 2 → ℤ) → ℝ} {M : ℝ} (hM : ∀ Z, |c Z| ≤ M)
    (hτ : IsDynamics ι (PlanarModel.siteTerm c) τ) (X : Finset (Fin 2 → ℤ))
    (u v : ∀ _ : X, Fin 2) :
    HasDerivAt (fun t => τ t (ι X (matrixUnit X u v))) (I •
      ((fieldEnergy c X u - fieldEnergy c X v : ℝ) : ℂ) • ι X (matrixUnit X u v)) 0 := by
  have h := Checks.Quantum.hasDerivAt_bulkGroup dist_le_of_siteTerm_ne_zero 0 (norm_siteTerm_le hM)
    hτ (hasCommutator_siteTerm hτ.isQuasiLocalAlgebra c X (matrixUnit X u v))
  rwa [commutator_diagonalOp, map_smul] at h

/-- In a field of nonnegative weights no element lowers the energy of the vacuum. -/
theorem nonneg_of_hasDerivAt {c : Finset (Fin 2 → ℤ) → ℝ} {M : ℝ} (hM : ∀ Z, |c Z| ≤ M)
    (hc : ∀ p, 0 ≤ c {p}) (hτ : IsDynamics ι (PlanarModel.siteTerm c) τ) (hω : IsVacuum ι ω)
    {a b : A} (h : HasDerivAt (fun t => τ t a) b 0) : 0 ≤ -I * ω (star a * b) :=
  (Checks.Quantum.isGroundState_iff_generator dist_le_of_siteTerm_ne_zero 0 (norm_siteTerm_le hM)
    hτ hω.isState).1 (isGroundState_siteTerm hτ.isQuasiLocalAlgebra hω hc) a b h

/-- In a field a single-entry operator moves the vacuum to an eigenvector of the energy. -/
theorem hasDerivAt_matrixUnit {c : Finset (Fin 2 → ℤ) → ℝ} {M : ℝ} (hM : ∀ Z, |c Z| ≤ M)
    (hτ : IsDynamics ι (PlanarModel.siteTerm c) τ) (hcov : ∀ t a, U t (π a Ω) = π (τ t a) Ω)
    (X : Finset (Fin 2 → ℤ)) (u v : ∀ _ : X, Fin 2) :
    HasDerivAt (fun t => U t (π (ι X (matrixUnit X u v)) Ω)) (I •
      ((fieldEnergy c X u - fieldEnergy c X v : ℝ) : ℂ) • π (ι X (matrixUnit X u v)) Ω) 0 := by
  simp only [hcov]
  refine (Checks.Quantum.hasDerivAt_apply_vector
    (hasDerivAt_dynamics_matrixUnit hM hτ X u v)).congr_deriv ?_
  rw [map_smul, map_smul, smul_apply, smul_apply]

/-- The single-entry operators with the zero configuration as their source move the vacuum to unit
vectors. -/
theorem apply_star_matrixUnit_mul (hω : IsVacuum ι ω) (X : Finset (Fin 2 → ℤ))
    (u : ∀ _ : X, Fin 2) : ω (star (ι X (matrixUnit X u fun _ => 0)) *
      ι X (matrixUnit X u fun _ => 0)) = 1 := by
  rw [← map_star, ← map_mul, star_matrixUnit, matrixUnit_mul, if_pos rfl, hω.apply_local,
    opMatrix_matrixUnit, Matrix.single_apply_same]

/-- They do not annihilate the vacuum. -/
theorem apply_matrixUnit_ne_zero (hω : IsVacuum ι ω) (hπ : π.IsGNSTriple ω Ω)
    (X : Finset (Fin 2 → ℤ)) (u : ∀ _ : X, Fin 2) : π (ι X (matrixUnit X u fun _ => 0)) Ω ≠ 0 := by
  intro h
  have h1 := hπ.inner_apply_apply (ι X (matrixUnit X u fun _ => 0))
    (ι X (matrixUnit X u fun _ => 0))
  rw [h, inner_zero_left, apply_star_matrixUnit_mul hω] at h1
  exact zero_ne_one h1

/-- The energies of the configurations lie in the spectrum of the energy above the vacuum. -/
theorem not_exists_isResolvent_siteTerm {c : Finset (Fin 2 → ℤ) → ℝ} {M : ℝ} (hM : ∀ Z, |c Z| ≤ M)
    (hω : IsVacuum ι ω) (hτ : IsDynamics ι (PlanarModel.siteTerm c) τ) (hπ : π.IsGNSTriple ω Ω)
    (hcov : ∀ t a, U t (π a Ω) = π (τ t a) Ω) (X : Finset (Fin 2 → ℤ)) (u : ∀ _ : X, Fin 2) :
    ¬ ∃ R : H →L[ℂ] H, Published3.IsResolvent (UnitaryGroup.generator U) (fieldEnergy c X u) R := by
  rintro ⟨R, -, hR⟩
  have hd := hasDerivAt_matrixUnit hM hτ hcov X u fun _ => 0
  rw [fieldEnergy_zero, sub_zero] at hd
  obtain ⟨x, hx1, hx2⟩ := (LinearPMap.mem_graph_iff _).1
    ((UnitaryGroup.mem_graph_generator _ _).2 hd)
  simp only at hx1 hx2
  have h := hR x
  rw [hx2, hx1, sub_self, map_zero] at h
  exact apply_matrixUnit_ne_zero hω hπ X _ h.symm

/-- The group of the counting field has the period `2 π`. -/
theorem bulkGroup_field_two_pi (hτ : IsDynamics ι PlanarModel.field τ) (hπ : π.IsGNSTriple ω Ω)
    (hU : UnitaryGroup U) (hcov : ∀ t a, U t (π a Ω) = π (τ t a) Ω) : U (2 * Real.pi) = 1 := by
  have hloc : ∀ a, U (2 * Real.pi) (π a Ω) = π a Ω := by
    have hc : Continuous fun a => π a Ω := (ContinuousLinearMap.apply ℂ H Ω).continuous.comp
      (AddMonoidHomClass.continuous_of_bound π 1 fun a => by
        rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le π a)
    refine congrFun (Continuous.ext_on hτ.isQuasiLocalAlgebra.dense ((U _).continuous.comp hc) hc
      ?_)
    intro x hx
    obtain ⟨X, a, rfl⟩ := Set.mem_iUnion.1 hx
    show U (2 * Real.pi) (π (ι X a) Ω) = π (ι X a) Ω
    rw [eq_sum_opMatrix_smul_matrixUnit a]
    simp only [map_sum, map_smul, sum_apply, smul_apply]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    congr 1
    obtain ⟨m, hm⟩ := exists_fieldEnergy_eq X u
    obtain ⟨n, hn⟩ := exists_fieldEnergy_eq X v
    have h2π : I * (((m : ℝ) - (n : ℝ) : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        ((m - n : ℤ) : ℂ) * (2 * Real.pi * I) := by
      push_cast
      ring
    rw [apply_eigenvector hU
      (hasDerivAt_matrixUnit (c := fun _ => 1) (M := 1) (by simp) hτ hcov X u v), hm, hn, h2π,
      Complex.exp_int_mul_two_pi_mul_I, one_smul]
  exact DFunLike.coe_injective
    (hπ.denseRange.equalizer (U _).continuous continuous_id (funext hloc))

/-- **The spectrum of the counting field** is the set of the natural numbers. -/
theorem exists_isResolvent_field_iff (hω : IsVacuum ι ω) (hτ : IsDynamics ι PlanarModel.field τ)
    (hπ : π.IsGNSTriple ω Ω) (hU : UnitaryGroup U) (hcov : ∀ t a, U t (π a Ω) = π (τ t a) Ω)
    (z : ℂ) : (∃ R : H →L[ℂ] H, Published3.IsResolvent (UnitaryGroup.generator U) z R) ↔
      ∀ n : ℕ, z ≠ n := by
  constructor
  · rintro h n rfl
    obtain ⟨X, hX⟩ := Infinite.exists_subset_card_eq (Fin 2 → ℤ) n
    refine not_exists_isResolvent_siteTerm (c := fun _ => 1) (M := 1) (by simp) hω hτ hπ hcov X
      (fun _ => 1) ?_
    rwa [fieldEnergy_one, Finset.sum_const, hX, nsmul_eq_mul, mul_one, ofReal_natCast]
  · intro hz
    by_cases hint : ∃ m : ℤ, z = m
    · obtain ⟨m, rfl⟩ := hint
      have hm : m < 0 := by
        by_contra! h
        lift m to ℕ using h
        exact hz m (by push_cast; rfl)
      have hg := PlanarModel.field_groundState hτ.isQuasiLocalAlgebra hω (c := fun _ => 1) one_pos
        fun _ => le_rfl
      have hb := ((Checks.Quantum.isGappedGroundState_iff_spectrum dist_le_of_siteTerm_ne_zero 0
        (norm_siteTerm_le (M := 1) (by simp)) hτ hg.1.isGroundState hπ hU hcov).1 hg.1).2.2
      refine (exists_isResolvent_iff_bijective hU _).2
        (hb m (by exact_mod_cast hm.ne) fun r hr h => ?_)
      have h1 : (m : ℝ) = r := by exact_mod_cast h
      have h2 : (m : ℝ) < 0 := by exact_mod_cast hm
      linarith
    · push Not at hint
      exact exists_isResolvent_of_periodic hU (bulkGroup_field_two_pi hτ hπ hU hcov) hint

/-- The energy above the vacuum is positive. -/
theorem inner_generator_nonneg {c : Finset (Fin 2 → ℤ) → ℝ} {M : ℝ} (hM : ∀ Z, |c Z| ≤ M)
    (hc : ∀ p, 0 ≤ c {p}) (hω : IsVacuum ι ω) (hτ : IsDynamics ι (PlanarModel.siteTerm c) τ)
    (hπ : π.IsGNSTriple ω Ω) (hU : UnitaryGroup U) (hcov : ∀ t a, U t (π a Ω) = π (τ t a) Ω)
    (x : (UnitaryGroup.generator U).domain) : 0 ≤ ⟪(x : H), UnitaryGroup.generator U x⟫_ℂ :=
  inner_nonneg_of_ground hτ.apply_add hτ.continuous
    (fun _ _ hab => nonneg_of_hasDerivAt hM hc hτ hω hab) hπ hU hcov
    (UnitaryGroup.hasDerivAt_generator x)

/-- If every weight is zero or at least `γ`, so are the energies. -/
theorem fieldEnergy_eq_zero_or_le {c : Finset (Fin 2 → ℤ) → ℝ} (hc : ∀ p, 0 ≤ c {p}) {γ : ℝ}
    (h : ∀ p, c {p} = 0 ∨ γ ≤ c {p}) (X : Finset (Fin 2 → ℤ)) (u : ∀ _ : X, Fin 2) :
    fieldEnergy c X u = 0 ∨ γ ≤ fieldEnergy c X u := by
  have hE : ∀ Z : Finset (Fin 2 → ℤ), ∀ v, 0 ≤ siteEnergy 2 c Z v ∧
      (siteEnergy 2 c Z v = 0 ∨ γ ≤ siteEnergy 2 c Z v) := fun Z v => by
    rw [siteEnergy]
    split_ifs with hZ
    · obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 hZ.1
      exact ⟨hc q, h q⟩
    · exact ⟨le_rfl, .inl rfl⟩
  by_cases h0 : ∀ Z ∈ (Finset.univ : Finset X.powerset),
      siteEnergy 2 c Z.1 (fun i => u ⟨i, Finset.mem_powerset.1 Z.2 i.2⟩) = 0
  · exact .inl (Finset.sum_eq_zero h0)
  · push Not at h0
    obtain ⟨Z, hZ, hne⟩ := h0
    exact .inr (((hE _ _).2.resolve_left hne).trans
      (Finset.single_le_sum (f := fun Z : X.powerset =>
        siteEnergy 2 c Z.1 fun i => u ⟨i, Finset.mem_powerset.1 Z.2 i.2⟩)
        (fun Z _ => (hE _ _).1) hZ))

/-- **The gap of a field.** Let the weights be nonnegative and `γ > 0`.  Above the vacuum every
number off `0` and `[γ, ∞)` has a bounded resolvent exactly when each weight is zero or at least
`γ`. -/
theorem forall_exists_isResolvent_siteTerm_iff {c : Finset (Fin 2 → ℤ) → ℝ} {M : ℝ}
    (hM : ∀ Z, |c Z| ≤ M) (hc : ∀ p, 0 ≤ c {p}) (hω : IsVacuum ι ω)
    (hτ : IsDynamics ι (PlanarModel.siteTerm c) τ) (hπ : π.IsGNSTriple ω Ω) (hU : UnitaryGroup U)
    (hcov : ∀ t a, U t (π a Ω) = π (τ t a) Ω) {γ : ℝ} (hγ : 0 < γ) :
    (∀ z : ℂ, z ≠ 0 → (∀ r : ℝ, γ ≤ r → z ≠ r) →
      ∃ R : H →L[ℂ] H, Published3.IsResolvent (UnitaryGroup.generator U) z R) ↔
      ∀ p, c {p} = 0 ∨ γ ≤ c {p} := by
  constructor
  · refine fun h p => or_iff_not_imp_left.2 fun h0 => ?_
    by_contra! hlt
    have h1 := not_exists_isResolvent_siteTerm hM hω hτ hπ hcov {p} fun _ => 1
    rw [fieldEnergy_one, Finset.sum_singleton] at h1
    exact h1 (h (c {p}) (by exact_mod_cast h0) fun r hr h2 =>
      absurd (hr.trans_eq (Complex.ofReal_injective h2).symm) (not_le.2 hlt))
  · intro h
    obtain ⟨W, -, hcov', hcore⟩ := Checks.Quantum.exists_bulkGroup dist_le_of_siteTerm_ne_zero 0
      (norm_siteTerm_le hM) hτ (isGroundState_siteTerm hτ.isQuasiLocalAlgebra hω hc) hπ
    obtain rfl := unitaryGroup_unique hπ.denseRange hcov hcov'
    refine (forall_exists_isResolvent_iff hU hγ (fun x => (Complex.nonneg_iff.1
      (inner_generator_nonneg hM hc hω hτ hπ hU hcov x)).1) ?_ fun p hp =>
        hcore p.1 p.2 ((UnitaryGroup.mem_graph_generator _ _).1 hp)).2 ?_
    · rintro _ ⟨X, a, b, hb, rfl⟩
      refine (UnitaryGroup.mem_graph_generator _ _).2 ?_
      simp only [hcov]
      refine (Checks.Quantum.hasDerivAt_apply_vector (Checks.Quantum.hasDerivAt_bulkGroup
        dist_le_of_siteTerm_ne_zero 0 (norm_siteTerm_le hM) hτ hb)).congr_deriv ?_
      rw [map_smul, smul_apply]
    · rintro _ ⟨X, a, b, hb, rfl⟩
      obtain rfl := tendsto_nhds_unique hb (hasCommutator_siteTerm hτ.isQuasiLocalAlgebra c X a)
      simp only
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hπ.inner_apply_apply, hπ.inner_apply_apply,
        apply_star_mul hω, apply_star_mul hω, RCLike.re_eq_complex_re, Complex.re_sum,
        Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [opMatrix_commutator_zero]
      have h1 : ∀ z : ℂ, 0 ≤ z.re * z.re + z.im * z.im := fun z => Complex.normSq_nonneg z
      rcases fieldEnergy_eq_zero_or_le hc h X u with h0 | h0
      · simp [h0]
      · generalize opMatrix a u _ = z
        simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
        nlinarith [mul_nonneg (mul_nonneg (fieldEnergy_nonneg hc X u) (sub_nonneg.2 h0)) (h1 z)]

end Field

/-- Bounded fields have a dynamics. -/
theorem exists_isDynamics_siteTerm (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    {c : Finset (Fin 2 → ℤ) → ℝ} {M : ℝ} (hM : ∀ Z, |c Z| ≤ M) :
    ∃ τ, IsDynamics ι (PlanarModel.siteTerm c) τ :=
  hι.exists_isDynamics_of_finiteRange (supGeometry (Fin 2)) 0 (norm_siteTerm_le hM)
    dist_le_of_siteTerm_ne_zero fun Z => isSelfAdjoint_diagonalOp Z _

/-- A bounded field of nonnegative weights has an algebra, a dynamics, the vacuum and a unitary
group that implements the dynamics on the GNS space of the vacuum. -/
theorem exists_vacuumGroup {c : Finset (Fin 2 → ℤ) → ℝ} {M : ℝ} (hM : ∀ Z, |c Z| ≤ M)
    (hc : ∀ p, 0 ≤ c {p}) :
    ∃ (A : Type) (_ : CStarAlgebra A)
      (ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A) (τ : ℝ → (A ≃⋆ₐ[ℂ] A))
      (ω : A →ₗ[ℂ] ℂ) (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
      (_ : CompleteSpace L) (π : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (Ω : L) (U : ℝ → L →L[ℂ] L),
      IsDynamics ι (PlanarModel.siteTerm c) τ ∧ IsVacuum ι ω ∧ π.IsGNSTriple ω Ω ∧
        UnitaryGroup U ∧ ∀ t a, U t (π a Ω) = π (τ t a) Ω := by
  obtain ⟨A, _, ι, hι⟩ :=
    exists_isQuasiLocalAlgebra (V := Fin 2 → ℤ) (fun _ => 2) fun _ => one_le_two
  obtain ⟨τ, hτ⟩ := exists_isDynamics_siteTerm hι hM
  obtain ⟨ω, hω⟩ := exists_isVacuum hι
  obtain ⟨L₀, _, _, _, π₀, Ω₀, -, h₀⟩ := hω.isState.exists_gns
  obtain ⟨L, _, _, _, π, Ω, hπ⟩ :=
    StarAlgHom.exists_isGNSTriple_of_vector π₀ Ω₀ ω fun a => (h₀ a).symm
  obtain ⟨U, hU, hcov, -⟩ := Checks.Quantum.exists_bulkGroup dist_le_of_siteTerm_ne_zero 0
    (norm_siteTerm_le hM) hτ (isGroundState_siteTerm hι hω hc) hπ
  exact ⟨A, _, ι, τ, ω, L, _, _, _, π, Ω, U, hτ, hω, hπ, hU, hcov⟩

end ComparisonTheorems.BulkGap
