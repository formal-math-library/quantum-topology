/-
The dimension of a connected affine algebraic group is the dimension of its Lie algebra.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Density
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Canon.Lemmas.RingTheory.RegularLocal.Smooth

/-!
# Dimension of an affine algebraic group

In characteristic zero an affine algebraic group is smooth, so the local ring at the unit is
regular and its cotangent space is dual to the point derivations.  For a connected group the
functions form an affine domain, all of whose maximal ideals have full height.

## Main results

* `HopfAlgebra.finrank_cotangentSpace_counit`: the Lie algebra is dual to the cotangent space.
* `HopfAlgebra.ringKrullDim_eq_finrank_pointDerivation`: `dim G = dim Lie G`.
-/

noncomputable section

universe u

open IsLocalRing

namespace HopfAlgebra

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]

variable (k H) in
/-- The ideal of functions vanishing at the unit. -/
abbrev unitIdeal : Ideal H :=
  RingHom.ker (Bialgebra.counitAlgHom k H)

/-- The unit is a closed point. -/
instance isMaximal_unitIdeal : (unitIdeal k H).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap k H c, by simp⟩

variable (k H) in
/-- The differential of a function at the unit, in the cotangent space of the local ring. -/
def unitDifferential : H →ₗ[k] CotangentSpace (Localization.AtPrime (unitIdeal k H)) where
  toFun f := (maximalIdeal _).toCotangent
    ⟨algebraMap H (Localization.AtPrime (unitIdeal k H))
        (f - algebraMap k H (Coalgebra.counit f)), by
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ (unitIdeal k H)]
      simp⟩
  map_add' f g := by
    rw [← map_add]
    congr 1
    apply Subtype.ext
    simp only [map_add, map_sub, Submodule.coe_add]
    ring
  map_smul' c f := by
    rw [RingHom.id_apply, ← LinearMap.map_smul_of_tower]
    congr 1
    apply Subtype.ext
    change algebraMap H _ _ = c • algebraMap H (Localization.AtPrime (unitIdeal k H)) _
    rw [map_smul, smul_eq_mul, ← algebraMap_smul H c (algebraMap H _ _),
      Algebra.smul_def (algebraMap k H c), ← map_mul, Algebra.smul_def c f, map_mul (algebraMap k H),
      mul_sub]

/-- Every cotangent vector at the unit is the differential of a function. -/
theorem unitDifferential_surjective : Function.Surjective (unitDifferential k H) := by
  intro x
  obtain ⟨⟨z, hz⟩, rfl⟩ := Ideal.toCotangent_surjective _ x
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (unitIdeal k H).primeCompl z
  have hs : Coalgebra.counit (R := k) (s : H) ≠ 0 := fun h => s.2 (by simpa using h)
  refine ⟨(Coalgebra.counit (R := k) (s : H))⁻¹ • a, (Ideal.toCotangent_eq _).2 ?_⟩
  have ha : Coalgebra.counit (R := k) a = 0 := by
    simpa using (IsLocalization.AtPrime.mk'_mem_maximal_iff (Localization.AtPrime (unitIdeal k H))
      (unitIdeal k H) a s).1 hz
  set c := (Coalgebra.counit (R := k) (s : H))⁻¹ with hc
  set L := Localization.AtPrime (unitIdeal k H)
  have key : algebraMap H L (c • a - algebraMap k H (Coalgebra.counit (c • a))) -
      IsLocalization.mk' L a s =
        algebraMap H L (algebraMap k H c * (s : H) - 1) * IsLocalization.mk' L a s := by
    rw [map_smul, ha, smul_zero, map_zero, sub_zero, map_sub, map_one, sub_mul, one_mul, map_mul,
      mul_assoc, IsLocalization.mk'_spec', ← map_mul, Algebra.smul_def]
  rw [key, pow_two]
  refine Ideal.mul_mem_mul ?_ ?_
  · rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ (unitIdeal k H)]
    simp [hc, hs]
  · exact hz

/-- A point derivation kills the functions with zero differential at the unit. -/
theorem PointDerivation.toForm_eq_zero_of_unitDifferential (ξ : PointDerivation k H) {f : H}
    (hf : unitDifferential k H f = 0) : PointDerivation.toForm k H ξ f = 0 := by
  set g := f - algebraMap k H (Coalgebra.counit f)
  have hgf : PointDerivation.toForm k H ξ g = PointDerivation.toForm k H ξ f := by
    simp [g, Algebra.algebraMap_eq_smul_one, PointDerivation.toForm_one]
  rw [← hgf]
  have h : algebraMap H (Localization.AtPrime (unitIdeal k H)) g ∈ maximalIdeal _ ^ 2 :=
    (Ideal.toCotangent_eq_zero _ _).1 hf
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow] at h
  obtain ⟨⟨⟨y, hy⟩, s⟩, hys⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (unitIdeal k H).primeCompl _).1 h
  rw [← map_mul] at hys
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists (unitIdeal k H).primeCompl _).1 hys
  have hts : Coalgebra.counit (R := k) ((t : H) * s) ≠ 0 := fun h => by
    refine ((unitIdeal k H).primeCompl.mul_mem t.2 s.2) ?_
    simpa using h
  -- derivations kill the square of the ideal
  have hsq : ∀ z ∈ (unitIdeal k H) ^ 2, PointDerivation.toForm k H ξ z = 0 := by
    intro z hz
    rw [pow_two] at hz
    refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) fun a b ha hb => by
      rw [map_add, ha, hb, add_zero]
    rw [PointDerivation.toForm_mul, show Coalgebra.counit (R := k) a = 0 by simpa using ha,
      show Coalgebra.counit (R := k) b = 0 by simpa using hb]
    simp
  have hmem : (t : H) * s * g ∈ (unitIdeal k H) ^ 2 := by
    rw [show (t : H) * s * g = (t : H) * (g * s) by ring, ht]
    exact Ideal.mul_mem_left _ _ hy
  have h0 := hsq _ hmem
  rw [PointDerivation.toForm_mul, show Coalgebra.counit (R := k) g = 0 by simp [g],
    mul_zero, add_zero] at h0
  exact (mul_eq_zero.1 h0).resolve_left hts

variable (k H) in
/-- A cotangent functional at the unit is a point derivation. -/
def dualCotangentToPointDerivation :
    Module.Dual k (CotangentSpace (Localization.AtPrime (unitIdeal k H))) →ₗ[k]
      PointDerivation k H where
  toFun φ := PointDerivation.mk (φ ∘ₗ unitDifferential k H) fun a b => by
    have h : unitDifferential k H (a * b) = Coalgebra.counit (R := k) a • unitDifferential k H b +
        Coalgebra.counit (R := k) b • unitDifferential k H a := by
      rw [← map_smul, ← map_smul, ← map_add]
      refine (Ideal.toCotangent_eq _).2 ?_
      rw [pow_two, ← map_sub]
      set m := maximalIdeal (Localization.AtPrime (unitIdeal k H))
      have hmem : ∀ f, algebraMap H _ (f - algebraMap k H (Coalgebra.counit (R := k) f)) ∈ m :=
        fun f => by
          rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ (unitIdeal k H)]
          simp
      convert Ideal.mul_mem_mul (hmem a) (hmem b) using 1
      rw [← map_mul]
      congr 1
      simp only [map_add, Bialgebra.counit_mul, map_mul, Algebra.smul_def,
        Bialgebra.counit_algebraMap]
      ring
    simp only [LinearMap.comp_apply, h, map_add, map_smul, smul_eq_mul]
    ring
  map_add' φ ψ := PointDerivation.ext fun f => by simp
  map_smul' c φ := PointDerivation.ext fun f => by simp

/-- The Lie algebra is the dual of the cotangent space at the unit. -/
theorem dualCotangentToPointDerivation_bijective :
    Function.Bijective (dualCotangentToPointDerivation k H) := by
  refine ⟨fun φ ψ h => LinearMap.ext fun x => ?_, fun ξ => ?_⟩
  · obtain ⟨f, rfl⟩ := unitDifferential_surjective x
    simpa [dualCotangentToPointDerivation] using
      congrArg (fun η => PointDerivation.toForm k H η f) h
  · let φ := (LinearMap.ker (unitDifferential k H)).liftQ (PointDerivation.toForm k H ξ)
      fun f hf => ξ.toForm_eq_zero_of_unitDifferential hf
    refine ⟨φ ∘ₗ ((unitDifferential k H).quotKerEquivOfSurjective
      unitDifferential_surjective).symm.toLinearMap, PointDerivation.ext fun f => ?_⟩
    have h : ((unitDifferential k H).quotKerEquivOfSurjective
        unitDifferential_surjective).symm (unitDifferential k H f) =
          (LinearMap.ker (unitDifferential k H)).mkQ f := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    change φ (((unitDifferential k H).quotKerEquivOfSurjective
      unitDifferential_surjective).symm (unitDifferential k H f)) = _
    rw [h]
    rfl

/-- The Lie algebra has the dimension of the cotangent space at the unit. -/
theorem finrank_cotangentSpace_counit [Algebra.FiniteType k H] :
    Module.finrank (ResidueField (Localization.AtPrime (unitIdeal k H)))
      (CotangentSpace (Localization.AtPrime (unitIdeal k H))) =
        Module.finrank k (PointDerivation k H) := by
  set L := Localization.AtPrime (unitIdeal k H)
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  have : IsScalarTower k (ResidueField L) (CotangentSpace L) :=
    IsScalarTower.to₁₃₄ k L (ResidueField L) (CotangentSpace L)
  have hsurj : Function.Surjective (algebraMap k (ResidueField L)) := by
    intro x
    obtain ⟨z, rfl⟩ := residue_surjective x
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (unitIdeal k H).primeCompl z
    have hs : Coalgebra.counit (R := k) (s : H) ≠ 0 := fun h => s.2 (by simpa using h)
    have hk : ∀ b : H, residue L (algebraMap H L b) =
        algebraMap k (ResidueField L) (Coalgebra.counit b) := fun b => by
      rw [IsScalarTower.algebraMap_apply k L (ResidueField L), IsScalarTower.algebraMap_apply k H L]
      refine Ideal.Quotient.eq.2 ?_
      rw [← map_sub, IsLocalization.AtPrime.to_map_mem_maximal_iff _ (unitIdeal k H)]
      simp
    refine ⟨Coalgebra.counit a * (Coalgebra.counit (R := k) (s : H))⁻¹, ?_⟩
    rw [map_mul, map_inv₀, ← hk, ← hk, ← div_eq_mul_inv, div_eq_iff (by
      rw [hk]; exact (map_ne_zero _).2 hs), ← map_mul, IsLocalization.mk'_spec]
  have : Module.Finite k (ResidueField L) :=
    Module.Finite.of_surjective (Algebra.linearMap k _) hsurj
  have hone : Module.finrank k (ResidueField L) = 1 := by
    rw [← (LinearEquiv.ofBijective (Algebra.linearMap k (ResidueField L))
      ⟨(algebraMap k _).injective, hsurj⟩).finrank_eq, Module.finrank_self]
  have : Module.Finite k (CotangentSpace L) := Module.Finite.trans (ResidueField L) _
  have htower := Module.finrank_mul_finrank k (ResidueField L) (CotangentSpace L)
  rw [hone, one_mul] at htower
  rw [htower, ← (LinearEquiv.ofBijective (dualCotangentToPointDerivation k H)
    dualCotangentToPointDerivation_bijective).finrank_eq, Subspace.dual_finrank_eq]

/-- **The dimension of a connected affine algebraic group in characteristic zero is the dimension
of its Lie algebra.** -/
theorem ringKrullDim_eq_finrank_pointDerivation {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] :
    ringKrullDim H = Module.finrank k (PointDerivation k H) := by
  have : IsDomain H := isDomain_of_connectedSpace k H
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  have : Algebra.Smooth k H := smooth_of_charZero
  have : IsRegularLocalRing (Localization.AtPrime (unitIdeal k H)) :=
    Algebra.isRegularLocalRing_of_mem_smoothLocus k ⟨unitIdeal k H, inferInstance⟩
      (Algebra.smoothLocus_eq_univ.ge (Set.mem_univ _))
  rw [← Algebra.FiniteType.height_eq_ringKrullDim_of_isMaximal k (unitIdeal k H),
    ← IsLocalization.AtPrime.ringKrullDim_eq_height (unitIdeal k H)
      (Localization.AtPrime (unitIdeal k H)),
    ← (IsRegularLocalRing.iff_finrank_cotangentSpace _).1 inferInstance,
    finrank_cotangentSpace_counit]

end HopfAlgebra
