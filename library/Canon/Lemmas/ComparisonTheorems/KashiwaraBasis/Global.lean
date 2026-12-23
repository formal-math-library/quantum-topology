/-
The upper global basis of Kashiwara's quantized coordinate ring of `SL₂` consists of monomials.
-/
import Canon.QuantumGroup.OqSL2.KashiwaraGlobal
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.KashiwaraRing
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.Uniqueness

/-!
# The upper global basis of Kashiwara's quantized coordinate ring

Let `Φ` be an isomorphism of `O_{v⁻¹}(SL₂)` with Kashiwara's quantized coordinate ring `A_v(sl₂)`
that sends the generators `a`, `b`, `c`, `d` to the matrix coefficients of the module `V(1)`. For
every element `b` of the crystal there is exactly one element `G^up(b)` of `A_v(sl₂)`, the image
under `Φ` of a monomial `c ^ l a ^ m b ^ n` or `c ^ l d ^ m b ^ n`.

## Main results

* `isUpperGlobal_iff`: the element `G^up(b)` is the image of a monomial.
* `existsUnique_isUpperGlobal`: there is exactly one element `G^up(b)`.
* `bijOn_kashiwaraBasis`: the isomorphism carries the monomials onto the upper global basis.
-/

open scoped TensorProduct Pointwise

noncomputable section

namespace ComparisonTheorems.KashiwaraBasis

open QuantumGroup QuantumSlTwo OqSL2 Crystal Matrix

/-- The vector `F^(k) u_n` of the module `V(n)` is the `k`-th vector of the standard basis. -/
theorem lowerVector_eq (n : ℕ) (k : Fin n.succ) : lowerVector n k = Pi.single k 1 :=
  (congrArg (· *ᵥ Pi.single 0 1) (genericWeylRep_dividedPower_F n k)).trans
    (FDiv_mulVec_single_zero _ n k)

/-- The matrix coefficient of the `k`-th coordinate form and the vector `q ^ (l (n - l)) F^(l) u_n`
of the module `V(n)`. -/
theorem matrixCoeff_proj_upperVector_eq (n : ℕ) (k l : Fin n.succ) :
    matrixCoeff n (LinearMap.proj k) (upperVector n l) = upperCoeff ⟨n, k, l⟩ := by
  refine LinearMap.ext fun x => ?_
  change (simpleRep n x *ᵥ ((RatFunc.X : RatFunc ℚ) ^ ((l : ℕ) * (n - l)) • lowerVector n l)) k = _
  rw [lowerVector_eq, Matrix.mulVec_smul, Matrix.mulVec_single_one]
  rfl

/-- The upper crystal lattice of the linear forms on the quantum group of `sl₂` is spanned by the
rescaled matrix coefficients of the simple modules in their bases of divided powers. -/
theorem coordinateLattice_eq_weylLattice : coordinateLattice = weylLattice := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro φ ⟨n, f, hf, v, hv, rfl⟩
    refine mem_weylLattice_of_forall n f v (fun k => ?_) ?_ _ fun x => rfl
    · rw [← lowerVector_eq]
      exact hf _ (Submodule.subset_span ⟨k, rfl⟩)
    · have h : (fun k : Fin n.succ => upperVector n k) = fun k : Fin n.succ =>
          (RatFunc.X : RatFunc ℚ) ^ ((k : ℕ) * (n - (k : ℕ))) •
            (Pi.single k 1 : Fin n.succ → RatFunc ℚ) := by
        funext k
        rw [upperVector, lowerVector_eq]
      rw [upperLattice, h] at hv
      exact (mem_span_range_smul_single_iff _ v).mp hv
  · rintro φ ⟨⟨n, k, l⟩, rfl⟩
    refine Submodule.subset_span ⟨n, LinearMap.proj k, fun v hv => ?_, upperVector n l,
      Submodule.subset_span ⟨l, rfl⟩, (matrixCoeff_proj_upperVector_eq n k l).symm⟩
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, rfl⟩ := hv
      beta_reduce
      rw [lowerVector_eq, LinearMap.proj_apply, Pi.single_apply]
      split_ifs
      exacts [one_mem _, zero_mem _]
    | zero => exact zero_mem _
    | add v w _ _ hv hw => exact add_mem hv hw
    | smul c v _ hv => exact mul_mem c.2 hv

/-- The elements of Kashiwara's coordinate ring in the upper crystal lattice `L` are those whose
linear forms lie in the lattice spanned by the rescaled matrix coefficients. -/
theorem map_crystalLattice :
    crystalLattice.map (linearForm.restrictScalars regularAtZero) = weylLattice := by
  rw [← coordinateLattice_eq_weylLattice, crystalLattice, Submodule.map_span, coordinateLattice]
  congr 1
  ext φ
  constructor
  · rintro ⟨_, ⟨n, f, hf, w, hw, rfl⟩, rfl⟩
    exact ⟨n, f, hf, w, hw, rfl⟩
  · rintro ⟨n, f, hf, w, hw, rfl⟩
    exact ⟨_, ⟨n, f, hf, w, hw, rfl⟩, rfl⟩

/-- An element of Kashiwara's coordinate ring lies in the upper crystal lattice `L` if and only if
its linear form lies in the lattice spanned by the rescaled matrix coefficients. -/
theorem mem_crystalLattice_iff (φ : kashiwaraRing) :
    φ ∈ crystalLattice ↔ linearForm φ ∈ weylLattice := by
  rw [← map_crystalLattice]
  exact (Function.Injective.mem_set_image linearForm_injective).symm

/-- An element of Kashiwara's coordinate ring lies in `q L` if and only if its linear form lies in
`q` times the lattice spanned by the rescaled matrix coefficients. -/
theorem mem_X_smul_crystalLattice_iff (φ : kashiwaraRing) :
    φ ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice ↔
      linearForm φ ∈ (RatFunc.X : RatFunc ℚ) • weylLattice := by
  rw [mem_X_smul_iff, mem_X_smul_iff, mem_crystalLattice_iff, map_smul]

/-- The bar involution of linear forms is an involution. -/
theorem barForm_barForm (φ : Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))) :
    barForm (barForm φ) = φ := by
  refine LinearMap.ext fun x => ?_
  change ratFuncBar (ratFuncBar (φ (barHom (barHom x)))) = φ x
  rw [ratFuncBar_ratFuncBar, barHom_barHom]

/-- The elements `G^up(b)` of Kashiwara's coordinate ring in terms of their linear forms. -/
theorem isUpperGlobal_iff_linearForm (n : ℕ) (k l : Fin n.succ) (φ : kashiwaraRing) :
    IsUpperGlobal n k l φ ↔
      (∀ u ∈ QuantumSlTwo.integralForm, linearForm φ u ∈ laurentSubalgebra ℤ ℚ) ∧
        linearForm φ ∈ weylLattice ∧ barForm (linearForm φ) = linearForm φ ∧
          linearForm φ - upperCoeff ⟨n, k, l⟩ ∈ (RatFunc.X : RatFunc ℚ) • weylLattice := by
  refine and_congr Iff.rfl (and_congr (mem_crystalLattice_iff φ) (and_congr ?_ ?_))
  · exact ⟨fun h => (LinearMap.ext h).symm, fun h => LinearMap.congr_fun h.symm⟩
  · have h : linearForm (matrixCoefficient n (LinearMap.proj k ⊗ₜ upperVector n l)) =
        upperCoeff ⟨n, k, l⟩ := matrixCoeff_proj_upperVector_eq n k l
    rw [mem_X_smul_crystalLattice_iff, map_sub, h]

variable {D : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ]
    QuantumSlTwo (genericParameter ℚ) ⊗[RatFunc ℚ] QuantumSlTwo (genericParameter ℚ)}
  {ρ : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ] Matrix (Fin 2) (Fin 2) (RatFunc ℚ)}
  {Φ : OqSL2 (RatFunc ℚ) (genericParameter ℚ)⁻¹ ≃ₐ[RatFunc ℚ] kashiwaraRing}

/-- **The element `G^up(b)` is a monomial.**  For an isomorphism of `O_{q⁻¹}(SL₂)` with Kashiwara's
coordinate ring that sends the generators to the matrix coefficients of `V(1)`, the image of a
monomial is the only element `G^up(b)`, for the element `b` of the crystal that belongs to it. -/
theorem isUpperGlobal_iff (h : IsPairing D ρ (linearForm ∘ₗ Φ.toLinearMap))
    (s : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) (φ : kashiwaraRing) :
    IsUpperGlobal (weylIndex s).1 (weylIndex s).2.1 (weylIndex s).2.2 φ ↔
      φ = Φ (monomial _ _ s) := by
  obtain ⟨x, rfl⟩ := Φ.surjective φ
  rw [isUpperGlobal_iff_linearForm, Φ.injective.eq_iff]
  refine ⟨fun hx => (h.eq_monomial_iff s x).2 ⟨hx.1, hx.2.1, hx.2.2.1.symm ▸ hx.2.1, hx.2.2.2⟩, ?_⟩
  rintro rfl
  have h1 := (h.eq_monomial_iff s _).1 rfl
  exact ⟨h1.1, h1.2.1, h.barForm_monomial s, h1.2.2.2⟩

/-- For every element `b` of the crystal there is exactly one element `G^up(b)` of Kashiwara's
coordinate ring. -/
theorem existsUnique_isUpperGlobal (h : IsPairing D ρ (linearForm ∘ₗ Φ.toLinearMap)) (n : ℕ)
    (k l : Fin n.succ) : ∃! φ, IsUpperGlobal n k l φ := by
  obtain ⟨s, hs⟩ := weylIndex_bijective.2 ⟨n, k, l⟩
  have h1 := isUpperGlobal_iff h s
  rw [hs] at h1
  exact ⟨_, (h1 _).mpr rfl, fun φ hφ => (h1 φ).mp hφ⟩

/-- The isomorphism of `O_{q⁻¹}(SL₂)` with Kashiwara's coordinate ring carries the monomials
bijectively onto the upper global basis. -/
theorem bijOn_kashiwaraBasis (h : IsPairing D ρ (linearForm ∘ₗ Φ.toLinearMap)) :
    Set.BijOn Φ (kashiwaraBasis (RatFunc ℚ) (genericParameter ℚ)⁻¹)
      {φ | ∃ n k l, IsUpperGlobal n k l φ} := by
  refine ⟨fun x hx => ?_, Φ.injective.injOn, ?_⟩
  · obtain ⟨s, rfl⟩ := exists_monomial_eq_of_mem_kashiwaraBasis hx
    exact ⟨_, _, _, (isUpperGlobal_iff h s _).mpr rfl⟩
  · rintro φ ⟨n, k, l, hφ⟩
    obtain ⟨s, hs⟩ := weylIndex_bijective.2 ⟨n, k, l⟩
    have h1 := isUpperGlobal_iff h s φ
    rw [hs] at h1
    exact ⟨_, monomial_mem_kashiwaraBasis s, (h1.mp hφ).symm⟩

end ComparisonTheorems.KashiwaraBasis
