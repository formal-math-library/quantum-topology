import Canon.Algebra.Vertex.Rational.Fusion
import Canon.Lemmas.Vertex.BosonAlgebra

/-!
# Representations of the trivial chiral algebra

The trivial chiral algebra is `ℂ`, with `Y(a, z) = a` and central charge `0`. Its modes act on every
representation by scalars, so the line `ℂ` is its only irreducible representation, of weight `0`.

## Main results

* `ComplementaryLemmas.TrivialChiralAlgebra.chiralAlgebra`: the trivial chiral algebra.
* `ComplementaryLemmas.TrivialChiralAlgebra.ncoeff_eq`: the modes on a representation.
* `ComplementaryLemmas.TrivialChiralAlgebra.exists_linearEquiv`: an irreducible representation is a line.
* `ComplementaryLemmas.TrivialChiralAlgebra.decomposition`: `ℂ = ℂ ⊗ ℂ` as a sum of one sector.
-/

noncomputable section

open VertexOperator ChiralAlgebra
open scoped TensorProduct DirectSum

namespace ComplementaryLemmas.TrivialChiralAlgebra

/-- The fields `Y(a, z) = a` on `ℂ`. -/
def field : ℂ →ₗ[ℂ] VertexOperator ℂ ℂ := LinearMap.toSpanSingleton ℂ _ (Local.identity ℂ ℂ)

theorem ncoeff_field (a : ℂ) (n : ℤ) :
    ncoeff (field a) n = if n = -1 then a • (1 : Module.End ℂ ℂ) else 0 := by
  rw [field, LinearMap.toSpanSingleton_apply, map_smul, Pi.smul_apply, Local.ncoeff_identity]
  split_ifs
  · rfl
  · exact smul_zero a

theorem ncoeff_field_apply (a : ℂ) (n : ℤ) (v : ℂ) :
    ncoeff (field a) n v = if n = -1 then a * v else 0 := by
  rw [ncoeff_field]
  split_ifs <;> rfl

theorem borcherdsIdentity_field : BorcherdsIdentity field field := by
  obtain ⟨Y, h₁, -, -, hl, hp⟩ := Local.exists_stateField (R := ℂ) (vac := (1 : ℂ)) (T := 0) (S := ∅)
    rfl (Set.empty_subset _) fun W h1 _ => (eq_bot_or_eq_top W).resolve_left fun h =>
      one_ne_zero ((Submodule.mem_bot ℂ).1 (h ▸ h1) : (1 : ℂ) = 0)
  obtain rfl : Y = field := LinearMap.ext_ring (h₁.trans (one_smul ℂ _).symm)
  exact Local.borcherdsIdentity (fun a b => (hl a).2.2 _ ⟨b, rfl⟩) hp

/-- The trivial chiral algebra, with `Y(a, z) = a` and `c = 0`. -/
def chiralAlgebra : ChiralAlgebra ℂ where
  vacuum := 1
  field := field
  conformalVector := 0
  centralCharge := 0
  vacuum_ne_zero := one_ne_zero
  ncoeff_field_vacuum n := by rw [ncoeff_field, one_smul]
  ncoeff_neg_one_vacuum a := by rw [ncoeff_field_apply, if_pos rfl, mul_one]
  ncoeff_vacuum_of_nonneg a n hn := by rw [ncoeff_field_apply, if_neg (by omega)]
  borcherds := borcherdsIdentity_field
  ncoeff_one_conformalVector := by simp
  ncoeff_two_conformalVector := by simp
  ncoeff_three_conformalVector := by simp
  ncoeff_conformalVector_of_four_le j _ := by simp
  translation a n := by
    refine LinearMap.ext fun v => ?_
    rw [map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply, map_zero, map_zero, Pi.zero_apply,
      LinearMap.zero_apply, LinearMap.smul_apply, ncoeff_field_apply]
    split_ifs with h
    · obtain rfl : n = 0 := by omega
      simp
    · rw [smul_zero]
  iSup_eigenspace := by
    refine eq_top_iff.mpr fun x _ => Submodule.mem_iSup_of_mem 0 ?_
    simp

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {YM : ℂ →ₗ[ℂ] VertexOperator ℂ M}

/-- The modes of the trivial chiral algebra on a representation. -/
theorem ncoeff_eq (h : chiralAlgebra.IsRepresentation YM) (a : ℂ) (n : ℤ) :
    ncoeff (YM a) n = if n = -1 then a • (1 : Module.End ℂ M) else 0 := by
  have h1 := h.1 n
  change ncoeff (YM 1) n = _ at h1
  rw [← mul_one a, ← smul_eq_mul, map_smul, map_smul, Pi.smul_apply, h1, smul_eq_mul, mul_one]
  split_ifs
  · rfl
  · exact smul_zero a

/-- An irreducible representation of the trivial chiral algebra is the line `ℂ`. -/
theorem exists_linearEquiv (h : chiralAlgebra.IsRepresentation YM) (hi : IsIrreducible YM) :
    ∃ f : M ≃ₗ[ℂ] ℂ, ∀ (a : ℂ) (n : ℤ), f.toLinearMap ∘ₗ ncoeff (YM a) n =
      ncoeff (field a) n ∘ₗ f.toLinearMap := by
  have := hi.1
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  have htop : Submodule.span ℂ {v} = ⊤ := by
    refine (hi.2 _ fun a n x hx => ?_).resolve_left fun h0 => hv (by simpa using h0)
    rw [ncoeff_eq h]
    split_ifs
    · exact Submodule.smul_mem _ a hx
    · exact Submodule.zero_mem _
  let e := (LinearEquiv.toSpanNonzeroSingleton ℂ M v hv).trans (LinearEquiv.ofTop _ htop)
  refine ⟨e.symm, fun a n => LinearMap.ext fun x => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ncoeff_eq h, ncoeff_field]
  split_ifs
  · exact map_smul e.symm a x
  · exact map_zero e.symm

theorem isRepresentation_field : chiralAlgebra.IsRepresentation field :=
  ⟨chiralAlgebra.ncoeff_field_vacuum, chiralAlgebra.borcherds⟩

theorem isIrreducible_field : IsIrreducible field :=
  ⟨inferInstance, fun N _ => eq_bot_or_eq_top N⟩

theorem isHighestWeightVector_one :
    chiralAlgebra.IsHighestWeightVector field 1 0 := by
  refine ⟨one_ne_zero, ?_, fun a h _ n hn => ?_⟩
  · change ncoeff (field 0) 1 1 = _
    rw [ncoeff_field_apply, if_neg (by norm_num), zero_smul]
  · rw [ncoeff_field_apply, if_neg (by omega)]

/-- Multiplication is an invariant pairing of the line with itself. -/
theorem isConjugate_field : chiralAlgebra.IsConjugate field field := by
  refine ⟨LinearMap.mul ℂ ℂ, fun a h h0 _ n u v => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h0 : (h : ℂ) * a = 0 := by
      have h1 : ncoeff (field 0) 1 a = (h : ℂ) • a := h0
      rwa [ncoeff_field_apply, if_neg (by norm_num), eq_comm] at h1
    rw [ncoeff_field_apply, ncoeff_field_apply]
    rcases mul_eq_zero.1 h0 with h0 | rfl
    · obtain rfl : h = 0 := by exact_mod_cast h0
      by_cases hn : n = 0
      · subst hn
        simp [mul_left_comm, mul_assoc]
      · rw [if_neg (by push_cast; omega), if_neg (by push_cast; omega)]
        simp
    · simp
  · simpa using hx 1
  · simpa using hx 1

/-- The state space `ℂ` as the tensor product of the two lines. -/
def lineEquiv : (⨁ _ : Unit, ℂ ⊗[ℂ] ℂ) ≃ₗ[ℂ] ℂ :=
  (DirectSum.lid ℂ (ℂ ⊗[ℂ] ℂ) Unit).trans (TensorProduct.lid ℂ ℂ)

theorem lineEquiv_lof (i : Unit) (x y : ℂ) :
    lineEquiv (DirectSum.lof ℂ Unit (fun _ => ℂ ⊗[ℂ] ℂ) i (x ⊗ₜ y)) = x * y := by
  simp [lineEquiv]

/-- The state space `ℂ` of the trivial theory has one sector. -/
def decomposition : chiralAlgebra.HilbertSpaceDecomposition field field where
  Label := Unit
  Sector _ := ℂ
  action _ := field
  pairing := Equiv.refl _
  equiv := lineEquiv
  vacuumLabel := ()
  vacuumSectorEquiv := LinearEquiv.refl _ _
  vacuumSectorEquiv_ncoeff _ _ := rfl
  pairing_vacuumLabel := rfl
  isRepresentation _ := isRepresentation_field
  isIrreducible _ := isIrreducible_field
  exists_isHighestWeightVector _ := ⟨1, 0, isHighestWeightVector_one⟩
  finiteDimensional_eigenspace _ _ := inferInstance
  exists_isConjugate i := ⟨i, isConjugate_field⟩
  isMultiplicityFree _ _ _ := rfl
  ncoeff_left a n i x y := by
    erw [lineEquiv_lof, lineEquiv_lof]
    rw [ncoeff_field_apply, ncoeff_field_apply]
    split_ifs <;> ring
  ncoeff_right a n i x y := by
    erw [lineEquiv_lof, lineEquiv_lof]
    rw [ncoeff_field_apply, ncoeff_field_apply]
    split_ifs <;> ring

end ComplementaryLemmas.TrivialChiralAlgebra
