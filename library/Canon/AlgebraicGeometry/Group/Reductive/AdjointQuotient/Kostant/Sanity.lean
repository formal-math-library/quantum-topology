import Canon.AlgebraicGeometry.Group.Reductive.AdjointQuotient.Kostant
import Canon.Lemmas.ComplementaryLemmas.PolynomialFamily

noncomputable section

open LieAlgebra LieAlgebra.SpecialLinear TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace KostantSliceSanity

/-- `ℤˣ = {±1}` acting on `ℚ` by sign. -/
def signRep : Representation ℚ ℤˣ ℚ where
  toFun u := ((u : ℤ) : ℚ) • LinearMap.id
  map_one' := LinearMap.ext fun x => by simp
  map_mul' u v := LinearMap.ext fun x => by
    simp only [Units.val_mul, Int.cast_mul, LinearMap.smul_apply, LinearMap.id_apply,
      Module.End.mul_apply, smul_eq_mul]
    ring

lemma signRep_apply (u : ℤˣ) (x : ℚ) : signRep u x = (u : ℤ) * x := rfl

lemma dual_neg_one_ι (ℓ : Module.Dual ℚ ℚ) :
    SymmetricAlgebra.lift (SymmetricAlgebra.ι ℚ _ ∘ₗ signRep.dual (-1))
        (SymmetricAlgebra.ι ℚ _ ℓ) = -SymmetricAlgebra.ι ℚ _ ℓ := by
  rw [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, ← map_neg]
  congr 1
  refine LinearMap.ext fun x => ?_
  simp [Representation.dual_apply, Module.Dual.transpose_apply, signRep_apply]

/-- Test (`a = ℚ // ±1`): there is no invariant polynomial function of `𝔾ₘ`-weight `1`, since
`p(-x) = -p(x)` for linear `p`.
Catalogue: rt-con-chevalley-space-lie-algebra. -/
theorem adjointQuotientGrading_signRep_one : signRep.adjointQuotientGrading 1 = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨p, hp⟩ hdeg
  rw [Submodule.mem_bot]
  apply Subtype.ext
  change p ∈ LinearMap.range (SymmetricAlgebra.ι ℚ (Module.Dual ℚ ℚ)) ^ 1 at hdeg
  rw [pow_one] at hdeg
  obtain ⟨ℓ, rfl⟩ := LinearMap.mem_range.1 hdeg
  simp only [AlgebraicGeometry.symInvariants, Algebra.mem_iInf, AlgHom.mem_equalizer,
    AlgHom.id_apply] at hp
  have hinv := hp (-1)
  rw [dual_neg_one_ι] at hinv
  change SymmetricAlgebra.ι ℚ _ ℓ = 0
  have h2 : (2 : ℚ) • SymmetricAlgebra.ι ℚ (Module.Dual ℚ ℚ) ℓ = 0 := by
    rw [two_smul]; nth_rewrite 1 [← hinv]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Degenerate: the constants are invariants of `𝔾ₘ`-weight `0`, for every representation.
Catalogue: rt-con-chevalley-quotient-adjoint-quotient-lie-algebra. -/
theorem one_mem_symInvariantsGrading_zero {k H 𝔤 : Type*} [CommRing k] [Group H]
    [AddCommGroup 𝔤] [Module k 𝔤] (ρ : Representation k H 𝔤) :
    (1 : AlgebraicGeometry.symInvariants ρ) ∈ AlgebraicGeometry.symInvariantsGrading ρ 0 := by
  rw [AlgebraicGeometry.symInvariantsGrading, Submodule.mem_comap]
  change (1 : SymmetricAlgebra k 𝔤) ∈ LinearMap.range (SymmetricAlgebra.ι k 𝔤) ^ 0
  rw [pow_zero]
  exact Submodule.one_le.1 le_rfl

/-- Degenerate: the constants are invariant polynomial functions of `𝔾ₘ`-weight `0`, for every
representation.
Catalogue: rt-con-chevalley-space-lie-algebra. -/
theorem one_mem_adjointQuotientGrading_zero {k G V : Type*} [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) :
    (1 : AlgebraicGeometry.symInvariants ρ.dual) ∈ ρ.adjointQuotientGrading 0 :=
  one_mem_symInvariantsGrading_zero ρ.dual

lemma sym_action_ι (u : ℤˣ) (x : ℚ) :
    SymmetricAlgebra.lift (SymmetricAlgebra.ι ℚ ℚ ∘ₗ signRep u) (SymmetricAlgebra.ι ℚ ℚ x) =
      ((u : ℤ) : ℚ) • SymmetricAlgebra.ι ℚ ℚ x := by
  rw [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, signRep_apply, ← smul_eq_mul,
    map_smul]

/-- Test (`C = ℚ* // ±1`): no invariant of `𝔾ₘ`-weight `1` in `Sym ℚ`.
Catalogue: rt-con-chevalley-quotient-adjoint-quotient-lie-algebra. -/
theorem symInvariantsGrading_signRep_one :
    AlgebraicGeometry.symInvariantsGrading signRep 1 = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨p, hp⟩ hdeg
  rw [Submodule.mem_bot]
  apply Subtype.ext
  change p ∈ LinearMap.range (SymmetricAlgebra.ι ℚ ℚ) ^ 1 at hdeg
  rw [pow_one] at hdeg
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hdeg
  simp only [AlgebraicGeometry.symInvariants, Algebra.mem_iInf, AlgHom.mem_equalizer,
    AlgHom.id_apply] at hp
  have hinv := hp (-1)
  rw [sym_action_ι] at hinv
  change SymmetricAlgebra.ι ℚ ℚ x = 0
  have h2 : (2 : ℚ) • SymmetricAlgebra.ι ℚ ℚ x = 0 := by
    rw [two_smul]; nth_rewrite 1 [← hinv]; simp
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Test (`C = ℚ* // ±1 ≅ 𝔸¹`, coordinate `x²` of weight `2`): the weight-`2` part is nonzero.
Catalogue: rt-con-chevalley-quotient-adjoint-quotient-lie-algebra. -/
theorem symInvariantsGrading_signRep_two_ne_bot :
    AlgebraicGeometry.symInvariantsGrading signRep 2 ≠ ⊥ := by
  intro h
  have hinv : SymmetricAlgebra.ι ℚ ℚ 1 * SymmetricAlgebra.ι ℚ ℚ 1 ∈
      AlgebraicGeometry.symInvariants signRep := by
    simp only [AlgebraicGeometry.symInvariants, Algebra.mem_iInf, AlgHom.mem_equalizer,
      AlgHom.id_apply, map_mul]
    intro u
    rw [sym_action_ι, smul_mul_smul_comm]
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have hmem : (⟨_, hinv⟩ : AlgebraicGeometry.symInvariants signRep) ∈
      AlgebraicGeometry.symInvariantsGrading signRep 2 := by
    rw [AlgebraicGeometry.symInvariantsGrading, Submodule.mem_comap]
    change SymmetricAlgebra.ι ℚ ℚ 1 * SymmetricAlgebra.ι ℚ ℚ 1 ∈
      LinearMap.range (SymmetricAlgebra.ι ℚ ℚ) ^ 2
    rw [pow_two]
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ 1) (LinearMap.mem_range_self _ 1)
  rw [h, Submodule.mem_bot] at hmem
  have := congrArg (fun x : AlgebraicGeometry.symInvariants signRep =>
    SymmetricAlgebra.lift (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (x : SymmetricAlgebra ℚ ℚ)) hmem
  simp [SymmetricAlgebra.lift_ι_apply] at this

/-- The form `c xy` on `ℚ`. -/
def kappa (c : ℚ) : LinearMap.BilinForm ℚ ℚ := c • LinearMap.mul ℚ ℚ

lemma kappa_nondeg {c : ℚ} (hc : c ≠ 0) : ((kappa c).restrict ⊤).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have := hx ⟨1, Submodule.mem_top⟩
    exact Subtype.ext (by simpa [kappa, hc] using this)
  · have := hy ⟨1, Submodule.mem_top⟩
    exact Subtype.ext (by simpa [kappa, hc] using this)

/-- `e : 𝔥 = ℚ ≅ ť* = ℚ*`, `x ↦ (y ↦ x y)`. -/
def eDual : (⊤ : Submodule ℚ ℚ) ≃ₗ[ℚ] Module.Dual ℚ (⊤ : Submodule ℚ ℚ) :=
  ((kappa 1).restrict ⊤).toDual (kappa_nondeg one_ne_zero)

lemma toDual_symm_eDual {c : ℚ} (hc : c ≠ 0) (x : (⊤ : Submodule ℚ ℚ)) :
    (((kappa c).restrict ⊤).toDual (kappa_nondeg hc)).symm (eDual x) = c⁻¹ • x := by
  rw [LinearEquiv.symm_apply_eq]
  refine LinearMap.ext fun w => ?_
  simp only [eDual, LinearMap.BilinForm.toDual_def, map_smul, LinearMap.smul_apply]
  simp [kappa]
  field_simp

lemma dualCartanForm_kappa {c : ℚ} (hc : c ≠ 0) (x y : (⊤ : Submodule ℚ ℚ)) :
    LinearMap.BilinForm.dualCartanForm (kappa c) ⊤ (kappa_nondeg hc) eDual x y =
      (x : ℚ) * y / c := by
  rw [LinearMap.BilinForm.dualCartanForm, LinearMap.BilinForm.comp_apply]
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, toDual_symm_eDual hc]
  simp [kappa]
  field_simp

/-- `κ̌ = 2xy` on `ť = ℚ` induces `κ_𝔥 = xy/2` on `𝔥 = ť*` (the inverse form, not `2xy`).
Catalogue: rt-con-inner-product-0-g-induced-0-l-g. -/
theorem dualCartanForm_kappa_two (x y : (⊤ : Submodule ℚ ℚ)) :
    LinearMap.BilinForm.dualCartanForm (kappa 2) ⊤ (kappa_nondeg two_ne_zero) eDual x y =
      (x : ℚ) * y / 2 :=
  dualCartanForm_kappa two_ne_zero x y

/-- Agreement: when `e` is the identification `ť ≅ ť*` given by `κ̌ = xy` itself, `κ_𝔥 = κ̌`.
Catalogue: rt-con-inner-product-0-g-induced-0-l-g. -/
theorem dualCartanForm_kappa_one (x y : (⊤ : Submodule ℚ ℚ)) :
    LinearMap.BilinForm.dualCartanForm (kappa 1) ⊤ (kappa_nondeg one_ne_zero) eDual x y =
      (x : ℚ) * y := by
  rw [dualCartanForm_kappa one_ne_zero, div_one]

/-- On the abelian `𝔤 = 𝔥 = ℚ`, the form induced by `κ̌ = 2xy` is `xy/2`.
Catalogue: rt-con-inner-product-0-g-induced-0-l-g. -/
theorem isInducedInvariantForm_half :
    LinearMap.BilinForm.IsInducedInvariantForm (kappa 2) ⊤ (kappa_nondeg two_ne_zero)
      (⊤ : Submodule ℚ ℚ) eDual ((1 / 2 : ℚ) • LinearMap.mul ℚ ℚ) := by
  refine ⟨fun x y z => ?_, LinearMap.ext fun x => LinearMap.ext fun y => ?_⟩
  · simp only [LieRing.of_associative_ring_bracket, LinearMap.smul_apply, LinearMap.mul_apply',
      smul_eq_mul]
    ring
  · rw [dualCartanForm_kappa_two]
    simp
    ring

/-- Non-instance: `xy` is invariant but is not the form induced by `κ̌ = 2xy`.
Catalogue: rt-con-inner-product-0-g-induced-0-l-g. -/
theorem not_isInducedInvariantForm_mul :
    ¬ LinearMap.BilinForm.IsInducedInvariantForm (kappa 2) ⊤ (kappa_nondeg two_ne_zero)
      (⊤ : Submodule ℚ ℚ) eDual (LinearMap.mul ℚ ℚ) := by
  rintro ⟨-, h⟩
  have := congrArg (fun B : LinearMap.BilinForm ℚ (⊤ : Submodule ℚ ℚ) =>
    B ⟨1, Submodule.mem_top⟩ ⟨1, Submodule.mem_top⟩) h
  simp only [dualCartanForm_kappa_two] at this
  norm_num at this

/-- `𝔰𝔩₂(ℚ)`. -/
abbrev Sl2 : Type := sl (Fin 2) ℚ

instance : Module.Finite ℚ Sl2 :=
  Module.Finite.of_injective (sl (Fin 2) ℚ).incl.toLinearMap Subtype.val_injective

/-- `e = E₁₂`. -/ def sE : Sl2 := single 0 1 zero_ne_one 1
/-- `f = E₂₁`. -/ def sF : Sl2 := single 1 0 one_ne_zero 1
/-- `h = diag(1, -1)`. -/ def sH : Sl2 := singleSubSingle 0 1 1

lemma bracket_val (x y : Sl2) : (⁅x, y⁆ : Sl2).val = x.val * y.val - y.val * x.val := rfl

lemma lie_sH_sE : ⁅sH, sE⁆ = 2 • sE := by
  ext a b; rw [bracket_val]
  fin_cases a <;> fin_cases b <;> norm_num [sH, sE, Matrix.mul_apply, Matrix.single]

lemma lie_sH_sF : ⁅sH, sF⁆ = -(2 • sF) := by
  ext a b; rw [bracket_val]
  fin_cases a <;> fin_cases b <;> norm_num [sH, sF, Matrix.mul_apply, Matrix.single]

lemma lie_sE_sF : ⁅sE, sF⁆ = sH := by
  ext a b; rw [bracket_val]
  fin_cases a <;> fin_cases b <;> simp [sH, sE, sF, Matrix.mul_apply, Matrix.single]

lemma lie_sF_sH : ⁅sF, sH⁆ = 2 • sF := by rw [← lie_skew, lie_sH_sF, neg_neg]

lemma sE_ne_zero : sE ≠ 0 := fun h => by
  have := congrArg (fun x : Sl2 => x.val 0 1) h
  simp [sE, Matrix.single] at this

lemma sF_ne_zero : sF ≠ 0 := fun h => by
  have := congrArg (fun x : Sl2 => x.val 1 0) h
  simp [sF, Matrix.single] at this

lemma two_nsmul_ne_zero {x : Sl2} (hx : x ≠ 0) : 2 • x ≠ 0 := by
  intro h
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_eq_zero] at h
  exact hx (h.resolve_left (by norm_num))

lemma ker_ad_sE_le : LinearMap.ker (ad ℚ Sl2 sE) ≤ Submodule.span ℚ {sE} := by
  intro x hx
  rw [LinearMap.mem_ker, ad_apply] at hx
  have h10 : x.val 1 0 = 0 := by
    have := congrArg (fun y : Sl2 => y.val 0 0) hx
    simpa [LieRing.of_associative_ring_bracket, sE, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.single] using this
  have h11 : x.val 1 1 = x.val 0 0 := by
    have := congrArg (fun y : Sl2 => y.val 0 1) hx
    simp [LieRing.of_associative_ring_bracket, sE, Matrix.mul_apply, Matrix.single] at this
    linarith
  have htr : x.val 0 0 + x.val 1 1 = 0 := by rw [← Matrix.trace_fin_two]; exact x.2
  rw [Submodule.mem_span_singleton]
  refine ⟨x.val 0 1, ?_⟩
  ext a b
  fin_cases a <;> fin_cases b <;> simp [sE, Matrix.single] <;> linarith

lemma one_le_finrank_ker_ad (y : Sl2) : 1 ≤ Module.finrank ℚ (LinearMap.ker (ad ℚ Sl2 y)) := by
  have hne : LinearMap.ker (ad ℚ Sl2 y) ≠ ⊥ := by
    by_cases hy : y = 0
    · subst hy; exact (Submodule.ne_bot_iff _).2 ⟨sE, by simp, sE_ne_zero⟩
    · exact (Submodule.ne_bot_iff _).2 ⟨y, by simp, hy⟩
  exact Nat.one_le_iff_ne_zero.2 fun h => hne (Submodule.finrank_eq_zero.1 h)

lemma isNilpotent_ad_sE : IsNilpotent (ad ℚ Sl2 sE) := by
  refine ⟨3, LinearMap.ext fun x => ?_⟩
  rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_succ, pow_succ, pow_one, Module.End.mul_apply,
    Module.End.mul_apply, ad_apply, ad_apply, ad_apply, LinearMap.zero_apply]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [LieRing.of_associative_ring_bracket, sE, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.single]

lemma sE_mem_derived : sE ∈ ⁅(⊤ : LieIdeal ℚ Sl2), (⊤ : LieIdeal ℚ Sl2)⁆ := by
  have h : ⁅sH, sE⁆ ∈ ⁅(⊤ : LieIdeal ℚ Sl2), (⊤ : LieIdeal ℚ Sl2)⁆ :=
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  have he : sE = (1 / 2 : ℚ) • ⁅sH, sE⁆ := by
    rw [lie_sH_sE, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]; norm_num
  rw [he]; exact SMulMemClass.smul_mem _ h

lemma isPrincipalNilpotent_sE : IsPrincipalNilpotent ℚ sE :=
  ⟨isNilpotent_ad_sE, sE_mem_derived, fun y =>
    ((Submodule.finrank_mono ker_ad_sE_le).trans (finrank_span_singleton sE_ne_zero).le).trans
      (one_le_finrank_ker_ad y)⟩

/-- The identity of `𝔰𝔩₂(ℚ)` as a principal `sl₂`-triple. -/
def idTriple : PrincipalSl2Triple ℚ Sl2 := ⟨LieHom.id, isPrincipalNilpotent_sE⟩

/-- `SL₂(ℚ)` acting on `𝔰𝔩₂(ℚ)` by conjugation. -/
def conjRep : Representation ℚ (Matrix.SpecialLinearGroup (Fin 2) ℚ) Sl2 where
  toFun g :=
    { toFun := Matrix.SpecialLinearGroup.conjSl g
      map_add' := fun x y => Subtype.ext <| by
        simp [Matrix.SpecialLinearGroup.conjSl, mul_add, add_mul]
      map_smul' := fun c x => Subtype.ext <| by simp [Matrix.SpecialLinearGroup.conjSl] }
  map_one' := LinearMap.ext fun x => Subtype.ext <| by simp [Matrix.SpecialLinearGroup.conjSl]
  map_mul' g h := LinearMap.ext fun x => Subtype.ext <| by
    simp [Matrix.SpecialLinearGroup.conjSl, mul_assoc, -Matrix.SpecialLinearGroup.coe_inv]

lemma conjRep_val (g : Matrix.SpecialLinearGroup (Fin 2) ℚ) (x : Sl2) :
    (conjRep g x).val = (g : Matrix (Fin 2) (Fin 2) ℚ) * x.val *
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) := rfl

lemma conjRep_transvection_upper (t : ℚ) :
    conjRep (Matrix.SpecialLinearGroup.transvection zero_ne_one t) =
      ∑ n ∈ Finset.range 3, (t ^ n / n.factorial) • ad ℚ Sl2 sE ^ n := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, LinearMap.add_apply,
    LinearMap.smul_apply, pow_zero, pow_one, sq, Module.End.mul_apply, Module.End.one_apply,
    ad_apply, conjRep_val,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.transvection_coe,
    Matrix.adjugate_fin_two]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [LieRing.of_associative_ring_bracket, sE, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.single] <;> ring

lemma conjRep_transvection_lower (t : ℚ) :
    conjRep (Matrix.SpecialLinearGroup.transvection one_ne_zero t) =
      ∑ n ∈ Finset.range 3, (t ^ n / n.factorial) • ad ℚ Sl2 sF ^ n := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, LinearMap.add_apply,
    LinearMap.smul_apply, pow_zero, pow_one, sq, Module.End.mul_apply, Module.End.one_apply,
    ad_apply, conjRep_val,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.transvection_coe,
    Matrix.adjugate_fin_two]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [LieRing.of_associative_ring_bracket, sF, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.single] <;> ring

/-- The identity `SL₂(ℚ) → SL₂(ℚ)`, with differential the identity of `𝔰𝔩₂(ℚ)`. -/
def idSl2Hom : Sl2Homomorphism ℚ (Matrix.SpecialLinearGroup (Fin 2) ℚ) Sl2 conjRep :=
  ⟨MonoidHom.id _, LieHom.id, fun _ _ => rfl,
    ComplementaryLemmas.PolynomialFamily.exists_sum_eq_of_forall_eq_exp (by omega)
      conjRep_transvection_upper,
    ComplementaryLemmas.PolynomialFamily.exists_sum_eq_of_forall_eq_exp (by omega)
      conjRep_transvection_lower⟩

lemma coe_diagCocharacter {k : Type*} [Field k] (t : kˣ) :
    ((Matrix.SpecialLinearGroup.diagCocharacter t : Matrix.SpecialLinearGroup (Fin 2) k) :
      Matrix (Fin 2) (Fin 2) k) = Matrix.diagonal ![(t : k), (t : k)⁻¹] := by
  show ((Matrix.SpecialLinearGroup.diag2 (t : k) t.ne_zero : Matrix.SpecialLinearGroup (Fin 2) k) :
    Matrix (Fin 2) (Fin 2) k) = _
  rw [Matrix.SpecialLinearGroup.diag2_coe]
  congr 1; ext i; fin_cases i <;> rfl

/-- Characterisation: `h ∈ 𝔱 = Z(h)` for the principal `sl₂` of `𝔰𝔩₂`.
Catalogue: rt-def-cartan-subalgebra-t-z-g-cartan-subgroup-t. -/
theorem sH_mem_neutralCentralizer : sH ∈ idTriple.neutralCentralizer := by
  intro x hx
  rw [Set.mem_singleton_iff.1 hx]
  exact lie_self _

/-- Non-instance: `e ∉ 𝔱`, since `⁅h, e⁆ = 2e ≠ 0`.
Catalogue: rt-def-cartan-subalgebra-t-z-g-cartan-subgroup-t. -/
theorem sE_not_mem_neutralCentralizer : sE ∉ idTriple.neutralCentralizer := fun h => by
  have := h idTriple.neutral (Set.mem_singleton _)
  change ⁅sH, sE⁆ = 0 at this
  rw [lie_sH_sE] at this
  exact two_nsmul_ne_zero sE_ne_zero this

/-- The diagonal torus `diag(t, t⁻¹)` of `SL₂(ℚ)` lies in `T = Z_G(𝔱)`.
Catalogue: rt-def-cartan-subalgebra-t-z-g-cartan-subgroup-t. -/
theorem diagCocharacter_mem_cartanSubgroup (t : ℚˣ) :
    Matrix.SpecialLinearGroup.diagCocharacter t ∈ idTriple.cartanSubgroup conjRep := by
  intro x hx
  have h0 := hx idTriple.neutral (Set.mem_singleton _)
  change ⁅sH, x⁆ = 0 at h0
  have h01 : x.val 0 1 = 0 := by
    have := congrArg (fun y : Sl2 => y.val 0 1) h0
    simp [LieRing.of_associative_ring_bracket, sH, Matrix.mul_apply, Matrix.single] at this
    linarith
  have h10 : x.val 1 0 = 0 := by
    have := congrArg (fun y : Sl2 => y.val 1 0) h0
    simp [LieRing.of_associative_ring_bracket, sH, Matrix.mul_apply, Matrix.single] at this
    linarith
  have ht := t.ne_zero
  apply Subtype.ext
  rw [conjRep_val, ← map_inv, coe_diagCocharacter, coe_diagCocharacter]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal_mul, Matrix.mul_diagonal, h01, h10] <;>
    field_simp

/-- Non-instance: the transvection `1 + E₁₂` is not in `T`: it moves `h` to `h - 2e`.
Catalogue: rt-def-cartan-subalgebra-t-z-g-cartan-subgroup-t. -/
theorem transvection_not_mem_cartanSubgroup :
    Matrix.SpecialLinearGroup.transvection zero_ne_one (1 : ℚ) ∉
      idTriple.cartanSubgroup conjRep := fun h => by
  have := congrArg (fun y : Sl2 => y.val 0 1) (h sH sH_mem_neutralCentralizer)
  simp [conjRep_val, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.SpecialLinearGroup.transvection_coe, sH, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.single] at this

/-- Degenerate: for the trivial representation every element fixes `𝔱`, so `T = G`.
Catalogue: rt-def-cartan-subalgebra-t-z-g-cartan-subgroup-t. -/
theorem cartanSubgroup_one {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (j : PrincipalSl2Triple K L) {G : Type*} [Group G] :
    j.cartanSubgroup (1 : Representation K G L) = ⊤ :=
  eq_top_iff.2 fun _ _ _ _ => by rw [MonoidHom.one_apply, Module.End.one_apply]

section Slice

variable {k G L : Type*} [Field k] [Infinite k] [Group G] [LieRing L] [LieAlgebra k L]
  {Ad : Representation k G L} (ϕ : Sl2Homomorphism k G L Ad)

lemma ad_cocharacter_nilpotent (t : kˣ) :
    Ad (ϕ.cocharacter t) ϕ.nilpotent = ((t : k) ^ 2) • ϕ.nilpotent := by
  rw [Sl2Homomorphism.cocharacter, MonoidHom.comp_apply, Sl2Homomorphism.nilpotent, ϕ.map_conj,
    ← map_smul ϕ.diff]
  have h1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.conjSl, coe_diagCocharacter, h1, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single, sq]

lemma ad_cocharacter_lower (t : kˣ) :
    Ad (ϕ.cocharacter t) (ϕ.diff (single 1 0 one_ne_zero 1)) =
      ((t : k)⁻¹ ^ 2) • ϕ.diff (single 1 0 one_ne_zero 1) := by
  rw [Sl2Homomorphism.cocharacter, MonoidHom.comp_apply, ϕ.map_conj, ← map_smul ϕ.diff]
  have h0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.conjSl, coe_diagCocharacter, h0, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single, sq]

/-- Characterisation: `e + f ∈ S_e = e + Z(f)`. Catches `e + Z(e)`.
Catalogue: rt-con-slodowy-slice-contracting-torus-action. -/
theorem nilpotent_add_lower_mem_slodowySlice :
    ϕ.nilpotent + ϕ.diff (single 1 0 one_ne_zero 1) ∈ ϕ.slodowySlice := by
  rw [Sl2Homomorphism.slodowySlice, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left,
    LinearMap.mem_ker, ad_apply, lie_self]

/-- Characterisation: `(c, t) · e = t⁻² t² Ad(c) e = e` for `c` fixing `e`; the action fixes the
base point of the slice.
Catalogue: rt-con-slodowy-slice-contracting-torus-action. -/
theorem sliceTorusAction_nilpotent (C : Subgroup G)
    (hC : ∀ c ∈ C, ∀ g, c * ϕ.toMonoidHom g = ϕ.toMonoidHom g * c) (p : C × kˣ)
    (hp : Ad p.1 ϕ.nilpotent = ϕ.nilpotent) :
    ϕ.sliceTorusAction C hC p ϕ.nilpotent = ϕ.nilpotent := by
  show (((p.2⁻¹ : kˣ) : k) ^ 2 • Ad (p.1 * ϕ.cocharacter p.2)) ϕ.nilpotent = _
  rw [LinearMap.smul_apply, map_mul, Module.End.mul_apply, ad_cocharacter_nilpotent, map_smul, hp,
    smul_smul, ← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow, one_smul]

/-- Characterisation (contraction): `t ∈ 𝔾ₘ` acts on `f` by `t⁻⁴`, so `e + s f → e` as `t → ∞`.
Catalogue: rt-con-slodowy-slice-contracting-torus-action. -/
theorem sliceTorusAction_lower (C : Subgroup G)
    (hC : ∀ c ∈ C, ∀ g, c * ϕ.toMonoidHom g = ϕ.toMonoidHom g * c) (t : kˣ) :
    ϕ.sliceTorusAction C hC (1, t) (ϕ.diff (single 1 0 one_ne_zero 1)) =
      ((t : k) ^ 4)⁻¹ • ϕ.diff (single 1 0 one_ne_zero 1) := by
  show (((t⁻¹ : kˣ) : k) ^ 2 • Ad (((1 : C) : G) * ϕ.cocharacter t))
    (ϕ.diff (single 1 0 one_ne_zero 1)) = _
  rw [LinearMap.smul_apply, OneMemClass.coe_one, one_mul, ad_cocharacter_lower, smul_smul,
    Units.val_inv_eq_inv_val]
  congr 1
  ring

/-- Characterisation: `m = (φ(-1) z, -1)` acts by `Ad z`, trivially when `Ad z = 1`.
Catalogue: rt-con-slodowy-slice-contracting-torus-action. -/
theorem sliceTorusAction_sliceKernelElement (C : Subgroup G)
    (hC : ∀ c ∈ C, ∀ g, c * ϕ.toMonoidHom g = ϕ.toMonoidHom g * c) (z : G)
    (hz : ϕ.cocharacter (-1) * z ∈ C) (hcent : ∀ g, g * z = z * g) (hAd : Ad z = 1) :
    ϕ.sliceTorusAction C hC (ϕ.sliceKernelElement C z hz) = 1 := by
  show (((-1 : kˣ)⁻¹ : kˣ) : k) ^ 2 • Ad (ϕ.cocharacter (-1) * z * ϕ.cocharacter (-1)) = 1
  have hs : ϕ.cocharacter (-1) * ϕ.cocharacter (-1) = 1 := by
    rw [← map_mul, ← sq, neg_one_sq, map_one]
  rw [mul_assoc, ← hcent, ← mul_assoc, hs, one_mul, hAd]
  simp

/-- Characterisation: `m² = (z², 1)` for central `z`.
Catalogue: rt-con-slodowy-slice-contracting-torus-action. -/
theorem sliceKernelElement_sq (C : Subgroup G) (z : G) (hz : ϕ.cocharacter (-1) * z ∈ C)
    (hcent : ∀ g, g * z = z * g) :
    (((ϕ.sliceKernelElement C z hz) ^ 2).1 : G) = z ^ 2 ∧
      ((ϕ.sliceKernelElement C z hz) ^ 2).2 = 1 := by
  have hs : ϕ.cocharacter (-1) * ϕ.cocharacter (-1) = 1 := by
    rw [← map_mul, ← sq, neg_one_sq, map_one]
  refine ⟨?_, neg_one_sq⟩
  show (ϕ.cocharacter (-1) * z) ^ 2 = z ^ 2
  rw [sq, sq, mul_assoc, ← mul_assoc z, ← hcent, ← mul_assoc, ← mul_assoc, hs, one_mul]

/-- Characterisation: `i(m) = (φ(-1) z φ(-1), (-1)⁻¹) = (z, -1) ∈ G̃` for central `z`.
Catalogue: rt-con-slodowy-slice-contracting-torus-action. -/
theorem sliceTorusHom_sliceKernelElement (C : Subgroup G)
    (hC : ∀ c ∈ C, ∀ g, c * ϕ.toMonoidHom g = ϕ.toMonoidHom g * c) (z : G)
    (hz : ϕ.cocharacter (-1) * z ∈ C) (hcent : ∀ g, g * z = z * g) :
    ϕ.sliceTorusHom C hC (ϕ.sliceKernelElement C z hz) = (z, -1) := by
  have hs : ϕ.cocharacter (-1) * ϕ.cocharacter (-1) = 1 := by
    rw [← map_mul, ← sq, neg_one_sq, map_one]
  refine Prod.ext ?_ inv_neg_one
  show ϕ.cocharacter (-1) * z * ϕ.cocharacter (-1) = z
  rw [mul_assoc, ← hcent, ← mul_assoc, hs, one_mul]

omit [LieRing L] [LieAlgebra k L] in
/-- A polynomial `∑ sⁿ cₙ` with values in a vector space vanishing on an infinite field has all
coefficients zero. -/
lemma eq_zero_of_forall_sum_pow_smul {M : Type*} [AddCommGroup M] [Module k M]
    (N : ℕ) (c : ℕ → M) (h : ∀ s : k, ∑ n ∈ Finset.range N, s ^ n • c n = 0) {m : ℕ}
    (hm : m < N) : c m = 0 := by
  by_contra hne
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k M, φ (c m) ≠ 0 := by
    by_contra! H
    exact hne ((Module.forall_dual_apply_eq_zero_iff k (c m)).1 H)
  have hP : (∑ n ∈ Finset.range N, Polynomial.C (φ (c n)) * Polynomial.X ^ n) = 0 := by
    refine Polynomial.funext fun s => ?_
    have := congrArg φ (h s)
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at this
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
    rw [← this]
    exact Finset.sum_congr rfl fun n _ => mul_comm _ _
  have := congrArg (fun P => Polynomial.coeff P m) hP
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
    Finset.sum_ite_eq, Finset.mem_range, hm, if_true] at this
  exact hφ this

omit [Group G] [Infinite k] in
lemma conjSl_lower_nilpotent (s : k) :
    Matrix.SpecialLinearGroup.conjSl (Matrix.SpecialLinearGroup.transvection one_ne_zero s)
        (single 0 1 zero_ne_one 1) =
      single 0 1 zero_ne_one 1 - s • singleSubSingle 0 1 1 - s ^ 2 • single 1 0 one_ne_zero 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.conjSl, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single] <;> ring

/-- An endomorphism `A` with `A ϕ(u(s)) = ϕ(u(μ s)) A` for the lower transvections `u(s)`
satisfies `A ∘ ad f = μ ad f ∘ A`, by comparing the coefficients of `s`. -/
lemma ad_lower_comm (A : Module.End k L) (μ : k)
    (hA : ∀ s : k,
      A * Ad (ϕ.toMonoidHom (Matrix.SpecialLinearGroup.transvection one_ne_zero s)) =
        Ad (ϕ.toMonoidHom (Matrix.SpecialLinearGroup.transvection one_ne_zero (μ * s))) * A) :
    A * ad k L (ϕ.diff (single 1 0 one_ne_zero 1)) =
      μ • (ad k L (ϕ.diff (single 1 0 one_ne_zero 1)) * A) := by
  obtain ⟨P, hP, h⟩ := ϕ.map_transvection_lower
  have hsum (s : k) := (h s).trans
    (P.sum_over_range' (fun n => smul_zero (s ^ n)) (P.natDegree + 2) (by omega))
  have key := eq_zero_of_forall_sum_pow_smul (k := k) (P.natDegree + 2)
    (fun n => A * P.coeff n - μ ^ n • (P.coeff n * A)) (fun s => ?_) (m := 1) (by omega)
  · simpa [sub_eq_zero, hP] using key
  have h' := hA s
  rw [hsum, hsum, Finset.mul_sum, Finset.sum_mul, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h'
  rw [← h']
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, mul_pow]
  module

omit [Infinite k] [LieRing L] [LieAlgebra k L] in
lemma diagCocharacter_mul_transvection (t : kˣ) (s : k) :
    Matrix.SpecialLinearGroup.diagCocharacter t *
        Matrix.SpecialLinearGroup.transvection one_ne_zero s =
      Matrix.SpecialLinearGroup.transvection one_ne_zero ((t : k)⁻¹ ^ 2 * s) *
        Matrix.SpecialLinearGroup.diagCocharacter t := by
  have ht := t.ne_zero
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_diagCocharacter,
    Matrix.SpecialLinearGroup.transvection_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single] <;>
    field_simp

/-- Characterisation (the source's claim): `C̃` preserves `S_e` when `C` fixes `e`, which `hC`
alone does not imply for a group of points (`G = SL₂ × 𝔾ₘ`, `Ad(g, s) = s · conj g`,
`C = 1 × 𝔾ₘ`). The infinite field turns the transvection identities into commutation with `ad f`.
Catalogue: rt-con-slodowy-slice-contracting-torus-action. -/
theorem sliceTorusAction_mem_slodowySlice (C : Subgroup G)
    (hC : ∀ c ∈ C, ∀ g, c * ϕ.toMonoidHom g = ϕ.toMonoidHom g * c)
    (hCe : ∀ c ∈ C, Ad c ϕ.nilpotent = ϕ.nilpotent) (p : C × kˣ) {x : L}
    (hx : x ∈ ϕ.slodowySlice) : ϕ.sliceTorusAction C hC p x ∈ ϕ.slodowySlice := by
  set F := ad k L (ϕ.diff (single 1 0 one_ne_zero 1))
  have hFc : Ad p.1 * F = (1 : k) • (F * Ad p.1) := ad_lower_comm ϕ _ 1 fun s => by
    rw [one_mul, ← map_mul, ← map_mul, hC _ p.1.2]
  have hFt : Ad (ϕ.cocharacter p.2) * F = ((p.2 : k)⁻¹ ^ 2) • (F * Ad (ϕ.cocharacter p.2)) :=
    ad_lower_comm ϕ _ _ fun s => by
      rw [← map_mul, ← map_mul, Sl2Homomorphism.cocharacter, MonoidHom.comp_apply, ← map_mul,
        ← map_mul, diagCocharacter_mul_transvection]
  rw [Sl2Homomorphism.slodowySlice, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker] at hx ⊢
  have hx' : x = ϕ.nilpotent + (x - ϕ.nilpotent) := by abel
  set y := x - ϕ.nilpotent
  show F (((p.2⁻¹ : kˣ) : k) ^ 2 • Ad (p.1 * ϕ.cocharacter p.2) x - ϕ.nilpotent) = 0
  rw [hx', map_mul, Module.End.mul_apply, map_add, map_add, ad_cocharacter_nilpotent, map_smul,
    hCe _ p.1.2, smul_add, smul_smul, ← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_pow, one_smul, add_sub_cancel_left, map_smul]
  have h1 : F (Ad p.1 (Ad (ϕ.cocharacter p.2) y)) = Ad p.1 (F (Ad (ϕ.cocharacter p.2) y)) := by
    have := LinearMap.congr_fun hFc (Ad (ϕ.cocharacter p.2) y)
    rw [one_smul] at this
    exact this.symm
  have h2 : F (Ad (ϕ.cocharacter p.2) y) = 0 := by
    have hx0 : F y = 0 := hx
    have := LinearMap.congr_fun hFt y
    rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, hx0, map_zero] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (inv_ne_zero p.2.ne_zero))
  rw [h1, h2, map_zero, smul_zero]

end Slice

/-- Non-instance: `e + h ∉ S_e` for `𝔰𝔩₂`, since `⁅f, h⁆ = 2f ≠ 0`. Catches `S_e = 𝔤`.
Catalogue: rt-con-slodowy-slice-contracting-torus-action. -/
theorem nilpotent_add_sH_not_mem_slodowySlice :
    idSl2Hom.nilpotent + sH ∉ idSl2Hom.slodowySlice := by
  rw [Sl2Homomorphism.slodowySlice, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left,
    LinearMap.mem_ker, ad_apply]
  change ⁅sF, sH⁆ ≠ 0
  rw [lie_sF_sH]
  exact two_nsmul_ne_zero sF_ne_zero

/-- Test (the source's claim, `𝔰𝔩₂(ℚ)`, `C = ⊥`): `C̃` preserves `S_e`.
Catalogue: rt-con-slodowy-slice-contracting-torus-action. -/
theorem sliceTorusAction_idSl2Hom_mem_slodowySlice
    (hC : ∀ c ∈ (⊥ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℚ)), ∀ g,
      c * idSl2Hom.toMonoidHom g = idSl2Hom.toMonoidHom g * c)
    (p : (⊥ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℚ)) × ℚˣ) {x : Sl2}
    (hx : x ∈ idSl2Hom.slodowySlice) :
    idSl2Hom.sliceTorusAction ⊥ hC p x ∈ idSl2Hom.slodowySlice :=
  sliceTorusAction_mem_slodowySlice idSl2Hom ⊥ hC
    (fun c hc => by rw [Subgroup.mem_bot.1 hc, map_one, Module.End.one_apply]) p hx

/-- Test (`𝔰𝔩₂(ℚ)`, `C = ⊥`): `i(1, 2) = (φ(2), 2⁻¹) = (diag(2, 1/2), 1/2)`. The second
component separates `t⁻¹` from `t`, which `i(m) = (z, -1)` cannot (`-1 = (-1)⁻¹`).
Catalogue: rt-con-slodowy-slice-contracting-torus-action. -/
theorem sliceTorusHom_idSl2Hom_two
    (hC : ∀ c ∈ (⊥ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℚ)), ∀ g,
      c * idSl2Hom.toMonoidHom g = idSl2Hom.toMonoidHom g * c) :
    ((idSl2Hom.sliceTorusHom ⊥ hC (1, Units.mk0 2 two_ne_zero)).1 :
        Matrix (Fin 2) (Fin 2) ℚ) = !![2, 0; 0, 1 / 2] ∧
      ((idSl2Hom.sliceTorusHom ⊥ hC (1, Units.mk0 2 two_ne_zero)).2 : ℚ) = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · show (((1 : (⊥ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℚ))) :
        Matrix.SpecialLinearGroup (Fin 2) ℚ) *
        Matrix.SpecialLinearGroup.diagCocharacter (Units.mk0 (2 : ℚ) two_ne_zero) :
          Matrix (Fin 2) (Fin 2) ℚ) = _
    rw [OneMemClass.coe_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul,
      coe_diagCocharacter]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [one_div]
  · show (((Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ : ℚˣ) : ℚ) = 1 / 2
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, one_div]

/-- The trivial `sl₂`-homomorphism `ϕ = 1`, `dϕ = 0`. -/
def trivialSl2Hom : Sl2Homomorphism ℚ (Matrix.SpecialLinearGroup (Fin 2) ℚ) Sl2 conjRep :=
  have h (x : Sl2) (hx : x = 0) (u : ℚ → Matrix.SpecialLinearGroup (Fin 2) ℚ) :
      ∃ P : Polynomial (Module.End ℚ Sl2), P.coeff 1 = ad ℚ Sl2 x ∧ ∀ t : ℚ,
        conjRep ((1 : _ →* Matrix.SpecialLinearGroup (Fin 2) ℚ) (u t)) =
          P.sum fun n A => t ^ n • A :=
    ⟨.C 1, by rw [Polynomial.coeff_C_of_ne_zero one_ne_zero, hx, map_zero], fun t => by
      rw [Polynomial.sum_C_index (f := fun n A => t ^ n • A) (smul_zero _), pow_zero, one_smul,
        MonoidHom.one_apply, map_one]⟩
  ⟨1, 0, fun _ _ => by simp, h _ (LieHom.zero_apply _) _, h _ (LieHom.zero_apply _) _⟩

/-- Degenerate: for the trivial `sl₂`-homomorphism (`e = f = 0`), `S_e = 0 + Z(0) = 𝔤`.
Catalogue: rt-con-slodowy-slice-contracting-torus-action. -/
theorem slodowySlice_trivialSl2Hom : trivialSl2Hom.slodowySlice = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  rw [Sl2Homomorphism.slodowySlice, AffineSubspace.mem_mk', LinearMap.mem_ker]
  show ⁅(0 : sl (Fin 2) ℚ →ₗ⁅ℚ⁆ Sl2) (single 1 0 one_ne_zero 1), _⁆ = 0
  rw [LieHom.zero_apply, zero_lie]

/-- The coordinate `x ↦ x_{ij}` on `𝔰𝔩₂(ℚ)`. -/
def coord (i j : Fin 2) : Module.Dual ℚ Sl2 where
  toFun x := x.val i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma coord_apply (i j : Fin 2) (x : Sl2) : coord i j x = x.val i j := rfl

lemma val_one_one (x : Sl2) : x.val 1 1 = -x.val 0 0 := by
  have h : x.val 0 0 + x.val 1 1 = 0 := by rw [← Matrix.trace_fin_two]; exact x.2
  linarith

/-- `δ(x) = x₁₁² + x₁₂ x₂₁ = -det x`. -/
def negDet (x : Sl2) : ℚ := x.val 0 0 ^ 2 + x.val 0 1 * x.val 1 0

lemma ad_pow_three (x : Sl2) : ad ℚ Sl2 x ^ 3 = (4 * negDet x) • ad ℚ Sl2 x := by
  refine LinearMap.ext fun y => ?_
  rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_succ, pow_succ, pow_one, Module.End.mul_apply,
    Module.End.mul_apply, ad_apply, ad_apply, ad_apply, LinearMap.smul_apply, ad_apply]
  have hx := val_one_one x
  have hy := val_one_one y
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_two, negDet, hx,
      hy] <;> ring

lemma isNilpotent_ad_iff_negDet (x : Sl2) : IsNilpotent (ad ℚ Sl2 x) ↔ negDet x = 0 := by
  refine ⟨fun ⟨n, hn⟩ => ?_, fun hδ => ⟨3, by rw [ad_pow_three, hδ, mul_zero, zero_smul]⟩⟩
  by_contra hδ
  have key : ∀ m : ℕ, ad ℚ Sl2 x ^ (2 * m + 1) = (4 * negDet x) ^ m • ad ℚ Sl2 x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, pow_add, ih, smul_mul_assoc,
        ← pow_succ', ad_pow_three, smul_smul, ← pow_succ]
  have h0 : ad ℚ Sl2 x ^ (2 * n + 1) = 0 := by
    rw [show 2 * n + 1 = n + (n + 1) by ring, pow_add, hn, zero_mul]
  rw [key] at h0
  have hadx : ad ℚ Sl2 x = 0 :=
    (smul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (mul_ne_zero four_ne_zero hδ))
  have hx := val_one_one x
  have h2 := congrArg (fun y : Sl2 => y.val 1 0) (LinearMap.congr_fun hadx sH)
  have h3 := congrArg (fun y : Sl2 => y.val 0 1) (LinearMap.congr_fun hadx sE)
  simp [LieRing.of_associative_ring_bracket, sH, sE, Matrix.mul_apply, Matrix.single, hx] at h2 h3
  apply hδ
  simp [negDet, h2, h3]

lemma ev_action (x : Sl2) (g : Matrix.SpecialLinearGroup (Fin 2) ℚ)
    (q : Module.PolynomialFunctions ℚ Sl2) :
    SymmetricAlgebra.lift (Module.Dual.eval ℚ Sl2 x)
        (SymmetricAlgebra.lift (SymmetricAlgebra.ι ℚ _ ∘ₗ conjRep.dual g) q) =
      SymmetricAlgebra.lift (Module.Dual.eval ℚ Sl2 (conjRep g⁻¹ x)) q := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun ℓ => ?_)
  simp [SymmetricAlgebra.lift_ι_apply, Module.Dual.transpose_apply]

lemma ev_conjRep (x : Sl2) (p : AlgebraicGeometry.symInvariants conjRep.dual)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℚ) :
    SymmetricAlgebra.lift (Module.Dual.eval ℚ Sl2 (conjRep g x)) (p : _) =
      SymmetricAlgebra.lift (Module.Dual.eval ℚ Sl2 x) (p : _) := by
  have hp := p.2
  simp only [AlgebraicGeometry.symInvariants, Algebra.mem_iInf, AlgHom.mem_equalizer,
    AlgHom.id_apply] at hp
  conv_rhs => rw [← hp g⁻¹]
  rw [ev_action, inv_inv]

lemma ev_smul (x : Sl2) (c : ℚ) {d : ℕ} {p : Module.PolynomialFunctions ℚ Sl2}
    (hp : p ∈ LinearMap.range (SymmetricAlgebra.ι ℚ (Module.Dual ℚ Sl2)) ^ d) :
    SymmetricAlgebra.lift (Module.Dual.eval ℚ Sl2 (c • x)) p =
      c ^ d * SymmetricAlgebra.lift (Module.Dual.eval ℚ Sl2 x) p := by
  induction hp using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add a b i _ _ ha hb => rw [map_add, map_add, ha, hb, mul_add]
  | mem_mul m hm i q _ ih =>
    obtain ⟨ℓ, rfl⟩ := hm
    rw [map_mul, map_mul, ih, SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply,
      Module.Dual.eval_apply, Module.Dual.eval_apply, map_smul, smul_eq_mul, pow_succ]
    ring

lemma ev_eq_zero_of_eigen {x : Sl2} {d : ℕ} {p : AlgebraicGeometry.symInvariants conjRep.dual}
    (hp : p ∈ conjRep.adjointQuotientGrading d) (g : Matrix.SpecialLinearGroup (Fin 2) ℚ)
    (c : ℚ) (hc : c ^ d ≠ 1) (hx : conjRep g x = c • x) :
    SymmetricAlgebra.lift (Module.Dual.eval ℚ Sl2 x) (p : _) = 0 := by
  have hp' : (p : Module.PolynomialFunctions ℚ Sl2) ∈
      LinearMap.range (SymmetricAlgebra.ι ℚ (Module.Dual ℚ Sl2)) ^ d := hp
  have h1 := ev_conjRep x p g
  rw [hx, ev_smul x c hp'] at h1
  have : (c ^ d - 1) * SymmetricAlgebra.lift (Module.Dual.eval ℚ Sl2 x) (p : _) = 0 := by
    rw [sub_mul, h1, one_mul, sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hc)

lemma conjRep_two_sE (c : ℚ) :
    conjRep (idSl2Hom.cocharacter (Units.mk0 2 two_ne_zero)) (c • sE) = (2 ^ 2 : ℚ) • c • sE := by
  rw [map_smul, smul_comm]
  congr 1
  exact ad_cocharacter_nilpotent idSl2Hom _

lemma conjRep_two_sF (c : ℚ) :
    conjRep (idSl2Hom.cocharacter (Units.mk0 2 two_ne_zero)) (c • sF) =
      ((2 : ℚ)⁻¹ ^ 2) • c • sF := by
  rw [map_smul, smul_comm]
  congr 1
  exact ad_cocharacter_lower idSl2Hom _

/-- The invariant `x₁₁² + x₁₂ x₂₁ = -det` of weight `2`. -/
def negDetPoly : Module.PolynomialFunctions ℚ Sl2 :=
  SymmetricAlgebra.ι ℚ _ (coord 0 0) * SymmetricAlgebra.ι ℚ _ (coord 0 0) +
    SymmetricAlgebra.ι ℚ _ (coord 0 1) * SymmetricAlgebra.ι ℚ _ (coord 1 0)

lemma dual_coord (g : Matrix.SpecialLinearGroup (Fin 2) ℚ) :
    conjRep.dual g (coord 0 0) = (g.1 0 0 * g.1 1 1 + g.1 0 1 * g.1 1 0) • coord 0 0 +
        (g.1 1 1 * g.1 1 0) • coord 0 1 + (-(g.1 0 1 * g.1 0 0)) • coord 1 0 ∧
      conjRep.dual g (coord 0 1) = (2 * g.1 0 1 * g.1 1 1) • coord 0 0 +
        (g.1 1 1 ^ 2) • coord 0 1 + (-g.1 0 1 ^ 2) • coord 1 0 ∧
      conjRep.dual g (coord 1 0) = (-(2 * g.1 0 0 * g.1 1 0)) • coord 0 0 +
        (-g.1 1 0 ^ 2) • coord 0 1 + (g.1 0 0 ^ 2) • coord 1 0 := by
  refine ⟨LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_⟩ <;>
    simp [Representation.dual_apply, Module.Dual.transpose_apply, coord_apply, conjRep_val,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, val_one_one x] <;> ring

lemma negDetPoly_mem : negDetPoly ∈ AlgebraicGeometry.symInvariants conjRep.dual := by
  simp only [AlgebraicGeometry.symInvariants, Algebra.mem_iInf, AlgHom.mem_equalizer,
    AlgHom.id_apply]
  intro g
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
  obtain ⟨h00, h01, h10⟩ := dual_coord g
  simp only [negDetPoly, map_add, map_mul, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    h00, h01, h10, map_smul, Algebra.smul_def, map_neg, map_mul, map_pow, map_ofNat]
  set X := SymmetricAlgebra.ι ℚ (Module.Dual ℚ Sl2) (coord 0 0)
  set Y := SymmetricAlgebra.ι ℚ (Module.Dual ℚ Sl2) (coord 0 1)
  set Z := SymmetricAlgebra.ι ℚ (Module.Dual ℚ Sl2) (coord 1 0)
  have hD := congrArg (algebraMap ℚ (Module.PolynomialFunctions ℚ Sl2)) hdet
  simp only [map_sub, map_mul, map_one] at hD
  linear_combination (algebraMap ℚ (Module.PolynomialFunctions ℚ Sl2) (g.1 0 0) *
    algebraMap ℚ (Module.PolynomialFunctions ℚ Sl2) (g.1 1 1) -
      algebraMap ℚ (Module.PolynomialFunctions ℚ Sl2) (g.1 0 1) *
        algebraMap ℚ (Module.PolynomialFunctions ℚ Sl2) (g.1 1 0) + 1) * (X * X + Y * Z) * hD

lemma negDetPoly_mem_range_pow :
    negDetPoly ∈ LinearMap.range (SymmetricAlgebra.ι ℚ (Module.Dual ℚ Sl2)) ^ 2 := by
  rw [pow_two]
  exact add_mem (Submodule.mul_mem_mul (LinearMap.mem_range_self _ _)
    (LinearMap.mem_range_self _ _)) (Submodule.mul_mem_mul (LinearMap.mem_range_self _ _)
      (LinearMap.mem_range_self _ _))

lemma ev_negDetPoly (x : Sl2) :
    SymmetricAlgebra.lift (Module.Dual.eval ℚ Sl2 x) negDetPoly = negDet x := by
  simp [negDetPoly, SymmetricAlgebra.lift_ι_apply, coord_apply, negDet, sq]

/-- Test (Kostant, on `ℚ`-points of `𝔰𝔩₂(ℚ)`, `SL₂(ℚ)` by conjugation): `x` lies over
`0 ∈ a` (all invariants of positive `𝔾ₘ`-weight vanish at `x`) iff `x` is nilpotent. Catches a
grading with negative or zero weights in positive degree.
Catalogue: rt-con-chevalley-space-lie-algebra. -/
theorem forall_adjointQuotientGrading_eval_eq_zero_iff_isNilpotent (x : Sl2) :
    (∀ d, 0 < d → ∀ p ∈ conjRep.adjointQuotientGrading d,
      SymmetricAlgebra.lift (Module.Dual.eval ℚ Sl2 x)
        (p : Module.PolynomialFunctions ℚ Sl2) = 0) ↔ IsNilpotent (ad ℚ Sl2 x) := by
  rw [isNilpotent_ad_iff_negDet]
  refine ⟨fun h => ?_, fun hδ d hd p hp => ?_⟩
  · have := h 2 two_pos ⟨negDetPoly, negDetPoly_mem⟩ negDetPoly_mem_range_pow
    rwa [ev_negDetPoly] at this
  have hx := val_one_one x
  have hpow4 : ((2 : ℚ) ^ 2) ^ d ≠ 1 := (one_lt_pow₀ (by norm_num) hd.ne').ne'
  have hpow14 : ((2 : ℚ)⁻¹ ^ 2) ^ d ≠ 1 := (pow_lt_one₀ (by norm_num) (by norm_num) hd.ne').ne
  by_cases hc : x.val 1 0 = 0
  · have h00 : x.val 0 0 = 0 := by
      simpa [negDet, hc] using hδ
    have hxe : x = x.val 0 1 • sE := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [sE, Matrix.single, h00, hc, hx]
    refine ev_eq_zero_of_eigen hp (idSl2Hom.cocharacter (Units.mk0 2 two_ne_zero)) _ hpow4 ?_
    rw [hxe, conjRep_two_sE]
  · set u := Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1)
      (-(x.val 0 0 / x.val 1 0))
    have hb : x.val 0 1 = -(x.val 0 0 ^ 2 / x.val 1 0) := by
      rw [negDet] at hδ
      field_simp
      linear_combination hδ
    have hu : conjRep u x = x.val 1 0 • sF := by
      apply Subtype.ext
      rw [conjRep_val]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [u, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
          Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.single, sF, hx, hb] <;> field_simp <;> ring
    rw [← ev_conjRep x p u]
    refine ev_eq_zero_of_eigen hp (idSl2Hom.cocharacter (Units.mk0 2 two_ne_zero)) _ hpow14 ?_
    rw [hu, conjRep_two_sF]

/-- `ℚˣ` acting on `⊥\ℚˣ = ℚˣ` by left multiplication. -/
def leftMul : ℚˣ →* Equiv.Perm (Quotient (QuotientGroup.rightRel (⊥ : Subgroup ℚˣ))) where
  toFun t := Quotient.congr (Equiv.mulLeft t) fun a b => by
    simp only [QuotientGroup.rightRel_apply, Subgroup.mem_bot, mul_inv_eq_one, Equiv.coe_mulLeft,
      mul_right_inj]
  map_one' := Equiv.ext fun x => Quotient.inductionOn x fun g => by simp
  map_mul' s t := Equiv.ext fun x => Quotient.inductionOn x fun g => by simp

/-- `ϖ = id : ℚˣ → N(⊥)/⊥ = ℚˣ`. -/
def varpi : ℚˣ →* Subgroup.normalizer ((⊥ : Subgroup ℚˣ) : Set ℚˣ) ⧸
    (⊥ : Subgroup ℚˣ).subgroupOf (Subgroup.normalizer ((⊥ : Subgroup ℚˣ) : Set ℚˣ)) :=
  (QuotientGroup.mk' _).comp (MonoidHom.codRestrict (MonoidHom.id ℚˣ) _ fun t => by
    rw [Subgroup.normalizer_eq_top_iff.2 inferInstance]; exact Subgroup.mem_top _)

/-- Left multiplication by `λ` on `⊥\ℚˣ` has cocharacter `ϖ(λ) = λ` (not `λ⁻¹`).
Catalogue: rt-con-cocharacter-attached-ggr-action-near-closed-orbit. -/
theorem isOrbitCocharacter_leftMul : Subgroup.IsOrbitCocharacter ℚ ⊥ leftMul varpi := by
  intro t n hn g
  rw [varpi, MonoidHom.comp_apply, QuotientGroup.mk'_apply] at hn
  have hnt := QuotientGroup.eq.1 hn
  simp [inv_mul_eq_one] at hnt
  show Quotient.mk _ (t * g) = Quotient.mk _ ((n : ℚˣ) * g)
  rw [hnt]

/-- Non-instance: the trivial cocharacter is not that of left multiplication.
Catalogue: rt-con-cocharacter-attached-ggr-action-near-closed-orbit. -/
theorem not_isOrbitCocharacter_leftMul_one : ¬ Subgroup.IsOrbitCocharacter ℚ ⊥ leftMul 1 := by
  intro h
  have := h (Units.mk0 2 two_ne_zero) 1 (by rw [MonoidHom.one_apply, QuotientGroup.mk_one]) 1
  change Quotient.mk _ (Units.mk0 (2 : ℚ) two_ne_zero * 1) =
    Quotient.mk _ (((1 : Subgroup.normalizer ((⊥ : Subgroup ℚˣ) : Set ℚˣ)) : ℚˣ) * 1) at this
  have h2 : QuotientGroup.rightRel ⊥ _ _ := Quotient.exact this
  rw [QuotientGroup.rightRel_apply, Subgroup.mem_bot] at h2
  have h3 : Units.mk0 (2 : ℚ) two_ne_zero = 1 := by simpa using h2
  have := congrArg Units.val h3
  norm_num at this

/-- The point `ξ(x) = x₁₁` of `𝔰𝔩₂(ℚ)*`. -/
def xi00 : Module.Dual ℚ Sl2 where
  toFun x := x.val 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma sl2_decomp (y : Sl2) : y = y.val 0 0 • sH + y.val 0 1 • sE + y.val 1 0 • sF := by
  have hy := val_one_one y
  ext a b
  fin_cases a <;> fin_cases b <;> simp [sH, sE, sF, Matrix.single, hy]

section Centralizer

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- The coadjoint map `F ⊗ 𝔰𝔩₂ → Hom(𝔰𝔩₂, F)` at an `F`-point `η`. -/
def phi (η : SymmetricAlgebra ℚ Sl2 →ₐ[ℚ] F) : F ⊗[ℚ] Sl2 →ₗ[F] Sl2 →ₗ[ℚ] F :=
  LinearMap.liftBaseChange F (LinearMap.llcomp ℚ Sl2 Sl2 F
    (η.toLinearMap ∘ₗ SymmetricAlgebra.ι ℚ Sl2) ∘ₗ (ad ℚ Sl2 : Sl2 →ₗ[ℚ] Module.End ℚ Sl2))

lemma mem_coadjointKernel_iff (η : SymmetricAlgebra ℚ Sl2 →ₐ[ℚ] F) (z : F ⊗[ℚ] Sl2) :
    z ∈ coadjointKernel ℚ Sl2 η ↔ phi η z = 0 := Iff.rfl

/-- The coordinate `z ↦ z_{ij}` on `F ⊗ 𝔰𝔩₂`. -/
def crd (i j : Fin 2) : F ⊗[ℚ] Sl2 →ₗ[F] F :=
  LinearMap.liftBaseChange F (Algebra.linearMap ℚ F ∘ₗ coord i j)

lemma crd_smul_tmul (i j : Fin 2) (c : F) (b : Sl2) :
    crd i j (c • ((1 : F) ⊗ₜ[ℚ] b)) = c * algebraMap ℚ F (b.val i j) := by
  rw [map_smul, crd, LinearMap.liftBaseChange_tmul, one_smul, smul_eq_mul]
  rfl

lemma tensor_decomp (z : F ⊗[ℚ] Sl2) :
    z = crd 0 0 z • ((1 : F) ⊗ₜ[ℚ] sH) + crd 0 1 z • ((1 : F) ⊗ₜ[ℚ] sE) +
      crd 1 0 z • ((1 : F) ⊗ₜ[ℚ] sF) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a y =>
    conv_lhs => rw [sl2_decomp y]
    simp only [crd, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, coord_apply,
      Algebra.linearMap_apply, TensorProduct.tmul_add, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.smul_def]
    ring_nf
  | add z₁ z₂ h₁ h₂ =>
    conv_lhs => rw [h₁, h₂]
    simp only [map_add, add_smul]
    abel

lemma phi_smul_tmul (η : SymmetricAlgebra ℚ Sl2 →ₐ[ℚ] F) (c : F) (x y : Sl2) :
    phi η (c • ((1 : F) ⊗ₜ[ℚ] x)) y = c * η (SymmetricAlgebra.ι ℚ Sl2 ⁅x, y⁆) := by
  rw [map_smul, phi, LinearMap.liftBaseChange_tmul, one_smul, LinearMap.smul_apply, smul_eq_mul]
  rfl

lemma phi_apply_decomp (η : SymmetricAlgebra ℚ Sl2 →ₐ[ℚ] F) (z : F ⊗[ℚ] Sl2) (b : Sl2) :
    phi η z b = crd 0 0 z * η (SymmetricAlgebra.ι ℚ Sl2 ⁅sH, b⁆) +
      crd 0 1 z * η (SymmetricAlgebra.ι ℚ Sl2 ⁅sE, b⁆) +
        crd 1 0 z * η (SymmetricAlgebra.ι ℚ Sl2 ⁅sF, b⁆) := by
  conv_lhs => rw [tensor_decomp z]
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, phi_smul_tmul, phi_smul_tmul,
    phi_smul_tmul]

lemma eta_nsmul (η : SymmetricAlgebra ℚ Sl2 →ₐ[ℚ] F) (x : Sl2) :
    η (SymmetricAlgebra.ι ℚ Sl2 (2 • x)) = 2 * η (SymmetricAlgebra.ι ℚ Sl2 x) := by
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat]

/-- The nine values `η(ι⁅a, b⁆)` on the basis `h, e, f`. -/
lemma eta_lie (η : SymmetricAlgebra ℚ Sl2 →ₐ[ℚ] F) :
    η (SymmetricAlgebra.ι ℚ Sl2 ⁅sH, sH⁆) = 0 ∧
    η (SymmetricAlgebra.ι ℚ Sl2 ⁅sH, sE⁆) = 2 * η (SymmetricAlgebra.ι ℚ Sl2 sE) ∧
    η (SymmetricAlgebra.ι ℚ Sl2 ⁅sH, sF⁆) = -(2 * η (SymmetricAlgebra.ι ℚ Sl2 sF)) ∧
    η (SymmetricAlgebra.ι ℚ Sl2 ⁅sE, sH⁆) = -(2 * η (SymmetricAlgebra.ι ℚ Sl2 sE)) ∧
    η (SymmetricAlgebra.ι ℚ Sl2 ⁅sE, sE⁆) = 0 ∧
    η (SymmetricAlgebra.ι ℚ Sl2 ⁅sE, sF⁆) = η (SymmetricAlgebra.ι ℚ Sl2 sH) ∧
    η (SymmetricAlgebra.ι ℚ Sl2 ⁅sF, sH⁆) = 2 * η (SymmetricAlgebra.ι ℚ Sl2 sF) ∧
    η (SymmetricAlgebra.ι ℚ Sl2 ⁅sF, sE⁆) = -η (SymmetricAlgebra.ι ℚ Sl2 sH) ∧
    η (SymmetricAlgebra.ι ℚ Sl2 ⁅sF, sF⁆) = 0 := by
  refine ⟨by rw [lie_self, map_zero, map_zero], by rw [lie_sH_sE, eta_nsmul],
    by rw [lie_sH_sF, map_neg, map_neg, eta_nsmul],
    by rw [← lie_skew, lie_sH_sE, map_neg, map_neg, eta_nsmul],
    by rw [lie_self, map_zero, map_zero], by rw [lie_sE_sF], by rw [lie_sF_sH, eta_nsmul],
    by rw [← lie_skew, lie_sE_sF, map_neg, map_neg],
    by rw [lie_self, map_zero, map_zero]⟩

lemma phi_eq_zero_iff (η : SymmetricAlgebra ℚ Sl2 →ₐ[ℚ] F) (z : F ⊗[ℚ] Sl2) :
    phi η z = 0 ↔ phi η z sH = 0 ∧ phi η z sE = 0 ∧ phi η z sF = 0 := by
  refine ⟨fun h => by simp [h], fun ⟨hh, he, hf⟩ => LinearMap.ext fun y => ?_⟩
  rw [sl2_decomp y, map_add, map_add, map_smul, map_smul, map_smul, hh, he, hf]
  rw [LinearMap.zero_apply]
  simp only [Algebra.smul_def, mul_zero, add_zero]

lemma crd_one_tmul_sH_ne_zero : ((1 : F) ⊗ₜ[ℚ] sH) ≠ 0 := fun h => by
  have := crd_smul_tmul (F := F) 0 0 1 sH
  rw [one_smul, h, map_zero] at this
  simp [sH, Matrix.single] at this

/-- Every `F`-point of `𝔰𝔩₂*` has a nonzero stabiliser: `γ h + 2β e + 2α f` for
`(α, β, γ) = (η e, η f, η h)`, or `h` when these vanish. -/
lemma coadjointKernel_ne_bot (η : SymmetricAlgebra ℚ Sl2 →ₐ[ℚ] F) :
    (coadjointKernel ℚ Sl2 η).toSubmodule ≠ ⊥ := by
  obtain ⟨hhh, hhe, hhf, heh, hee, hef, hfh, hfe, hff⟩ := eta_lie η
  set α := η (SymmetricAlgebra.ι ℚ Sl2 sE)
  set β := η (SymmetricAlgebra.ι ℚ Sl2 sF)
  set γ := η (SymmetricAlgebra.ι ℚ Sl2 sH)
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℚ F)]
    exact (map_ne_zero _).2 two_ne_zero
  rw [Submodule.ne_bot_iff]
  by_cases h0 : α = 0 ∧ β = 0 ∧ γ = 0
  · obtain ⟨hα, hβ, hγ⟩ := h0
    refine ⟨(1 : F) • ((1 : F) ⊗ₜ[ℚ] sH), ?_, by rw [one_smul]; exact crd_one_tmul_sH_ne_zero⟩
    rw [LieSubalgebra.mem_toSubmodule, mem_coadjointKernel_iff, phi_eq_zero_iff]
    simp only [phi_smul_tmul, hhh, hhe, hhf, hα, hβ, mul_zero, neg_zero, and_self]
  · refine ⟨γ • ((1 : F) ⊗ₜ[ℚ] sH) + (2 * β) • ((1 : F) ⊗ₜ[ℚ] sE) +
      (2 * α) • ((1 : F) ⊗ₜ[ℚ] sF), ?_, fun hz => h0 ?_⟩
    · rw [LieSubalgebra.mem_toSubmodule, mem_coadjointKernel_iff, phi_eq_zero_iff]
      simp only [map_add, LinearMap.add_apply, phi_smul_tmul, hhh, hhe, hhf, heh, hee, hef, hfh,
        hfe, hff]
      refine ⟨by ring, by ring, by ring⟩
    · have h00 := congrArg (crd 0 0) hz
      have h01 := congrArg (crd 0 1) hz
      have h10 := congrArg (crd 1 0) hz
      simp only [map_add, crd_smul_tmul, map_zero] at h00 h01 h10
      simp [sH, sE, sF, Matrix.single] at h00 h01 h10
      exact ⟨h10.resolve_left h2, h01.resolve_left h2, h00⟩

lemma one_le_finrank_coadjointKernel (η : SymmetricAlgebra ℚ Sl2 →ₐ[ℚ] F) :
    1 ≤ Module.finrank F (coadjointKernel ℚ Sl2 η).toSubmodule :=
  Nat.one_le_iff_ne_zero.2 fun h => coadjointKernel_ne_bot η (Submodule.finrank_eq_zero.1 h)

/-- At a point with `η(ι x) = x₁₁`, the stabiliser lies in the line through `h`. -/
lemma coadjointKernel_le_span (η : SymmetricAlgebra ℚ Sl2 →ₐ[ℚ] F)
    (hη : ∀ x, η (SymmetricAlgebra.ι ℚ Sl2 x) = algebraMap ℚ F (x.val 0 0)) :
    (coadjointKernel ℚ Sl2 η).toSubmodule ≤ Submodule.span F {(1 : F) ⊗ₜ[ℚ] sH} := by
  intro z hz
  obtain ⟨-, hhe, hhf, -, hee, hef, -, hfe, hff⟩ := eta_lie η
  have hα : η (SymmetricAlgebra.ι ℚ Sl2 sE) = 0 := by rw [hη]; simp [sE, Matrix.single]
  have hβ : η (SymmetricAlgebra.ι ℚ Sl2 sF) = 0 := by rw [hη]; simp [sF, Matrix.single]
  have hγ : η (SymmetricAlgebra.ι ℚ Sl2 sH) = 1 := by rw [hη]; simp [sH, Matrix.single]
  have hz' : phi η z = 0 := hz
  have he := LinearMap.congr_fun hz' sE
  have hf := LinearMap.congr_fun hz' sF
  rw [phi_apply_decomp, hhe, hee, hfe, hα, hγ, LinearMap.zero_apply] at he
  rw [phi_apply_decomp, hhf, hef, hff, hβ, hγ, LinearMap.zero_apply] at hf
  have h10 : crd 1 0 z = 0 := by linear_combination -he
  have h01 : crd 0 1 z = 0 := by linear_combination hf
  rw [tensor_decomp z, h01, h10, zero_smul, zero_smul, add_zero, add_zero]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

lemma isCoadjointRegular_of (η₀ : SymmetricAlgebra ℚ Sl2 →ₐ[ℚ] F)
    (hη : ∀ x, η₀ (SymmetricAlgebra.ι ℚ Sl2 x) = algebraMap ℚ F (x.val 0 0)) :
    IsCoadjointRegular ℚ Sl2 η₀ := fun η =>
  ((Submodule.finrank_mono (coadjointKernel_le_span η₀ hη)).trans
    (finrank_span_singleton crd_one_tmul_sH_ne_zero).le).trans
    (one_le_finrank_coadjointKernel η)

lemma sE_not_mem_coadjointKernel (η₀ : SymmetricAlgebra ℚ Sl2 →ₐ[ℚ] F)
    (hη : ∀ x, η₀ (SymmetricAlgebra.ι ℚ Sl2 x) = algebraMap ℚ F (x.val 0 0)) :
    (1 : F) • ((1 : F) ⊗ₜ[ℚ] sE) ∉ coadjointKernel ℚ Sl2 η₀ := by
  rw [mem_coadjointKernel_iff]
  intro h
  have := LinearMap.congr_fun h sF
  rw [phi_smul_tmul, lie_sE_sF, hη, LinearMap.zero_apply, one_mul] at this
  simp [sH, Matrix.single] at this

lemma coadjointKernel_eq_top (η : SymmetricAlgebra ℚ Sl2 →ₐ[ℚ] F)
    (hη : ∀ x, η (SymmetricAlgebra.ι ℚ Sl2 x) = 0) : coadjointKernel ℚ Sl2 η = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  rw [mem_coadjointKernel_iff, phi_eq_zero_iff]
  simp only [phi_apply_decomp, hη, mul_zero, add_zero, and_self]

end Centralizer

lemma lift_xi00_ι (x : Sl2) :
    SymmetricAlgebra.lift xi00 (SymmetricAlgebra.ι ℚ Sl2 x) = algebraMap ℚ ℚ (x.val 0 0) := by
  rw [SymmetricAlgebra.lift_ι_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rfl

/-- `ξ = x₁₁` is a regular point of `𝔰𝔩₂(ℚ)*`: at every residue field its stabiliser is the line
through `h`, of the least dimension `1 = rk 𝔰𝔩₂`.
Catalogue: rt-def-centralizer-sheaf-z-reg. -/
theorem isCoadjointRegularPoint_xi00 :
    IsCoadjointRegularPoint ℚ Sl2 (SymmetricAlgebra.lift xi00) := fun Q =>
  isCoadjointRegular_of _ fun x => by
    rw [AlgHom.comp_apply, lift_xi00_ι, IsScalarTower.coe_toAlgHom', Algebra.algebraMap_self,
      RingHom.id_apply]

/-- The regular point `ξ = x₁₁` of `𝔰𝔩₂(ℚ)*`. -/
def xi00Reg : {ξ : SymmetricAlgebra ℚ Sl2 →ₐ[ℚ] ℚ // IsCoadjointRegularPoint ℚ Sl2 ξ} :=
  ⟨_, isCoadjointRegularPoint_xi00⟩

lemma mem_coadjointKernel_tmul (ξ : Module.Dual ℚ Sl2) (x : Sl2) :
    (1 : ℚ) ⊗ₜ x ∈ coadjointKernel ℚ Sl2 (SymmetricAlgebra.lift ξ) ↔
      ∀ y, ξ ⁅x, y⁆ = 0 := by
  rw [mem_coadjointKernel_iff, phi, LinearMap.liftBaseChange_tmul, one_smul, LinearMap.ext_iff]
  simp [SymmetricAlgebra.lift_ι_apply]

/-- `h` stabilises the regular point `ξ = x₁₁` under the coadjoint action (`⁅h, y⁆` has
zero diagonal).
Catalogue: rt-def-centralizer-sheaf-z-reg. -/
theorem sH_mem_centralizerSheafSections :
    (1 : ℚ) ⊗ₜ sH ∈ centralizerSheafSections ℚ Sl2 xi00Reg := by
  refine (mem_coadjointKernel_tmul xi00 sH).2 fun y => ?_
  show (⁅sH, y⁆ : Sl2).val 0 0 = 0
  rw [bracket_val]
  simp [sH, Matrix.mul_apply, Matrix.single]

/-- Non-instance: `e` does not stabilise `ξ = x₁₁`: `ξ⁅e, f⁆ = ξ(h) = 1`.
Catalogue: rt-def-centralizer-sheaf-z-reg. -/
theorem sE_not_mem_centralizerSheafSections :
    (1 : ℚ) ⊗ₜ sE ∉ centralizerSheafSections ℚ Sl2 xi00Reg := by
  intro h
  have := (mem_coadjointKernel_tmul xi00 sE).1 h sF
  rw [lie_sE_sF] at this
  change sH.val 0 0 = 0 at this
  simp [sH, Matrix.single] at this

/-- The sections at the regular point `ξ = x₁₁` form a commutative Lie algebra (the line
through `h`), as `z` is a sheaf of commutative Lie algebras on `(𝔤*)^reg`.
Catalogue: rt-def-centralizer-sheaf-z-reg. -/
theorem lie_eq_zero_of_mem_centralizerSheafSections_xi00 {x y : ℚ ⊗[ℚ] Sl2}
    (hx : x ∈ centralizerSheafSections ℚ Sl2 xi00Reg)
    (hy : y ∈ centralizerSheafSections ℚ Sl2 xi00Reg) : ⁅x, y⁆ = 0 := by
  have hle := coadjointKernel_le_span (F := ℚ) (SymmetricAlgebra.lift xi00) lift_xi00_ι
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hle hx)
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 (hle hy)
  rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- Degenerate: at the origin `ξ = 0` of `𝔤*` the kernel of the coadjoint map is all of `𝔤`, and
the origin is not a regular point, so it is outside the domain of `centralizerSheafSections`.
Catalogue: rt-def-centralizer-sheaf-z-reg. -/
theorem centralizerSheafSections_zero :
    coadjointKernel ℚ Sl2 (SymmetricAlgebra.lift (0 : Module.Dual ℚ Sl2)) = ⊤ ∧
      ¬ IsCoadjointRegularPoint ℚ Sl2 (SymmetricAlgebra.lift (0 : Module.Dual ℚ Sl2)) := by
  refine ⟨coadjointKernel_eq_top _ fun x => by simp [SymmetricAlgebra.lift_ι_apply], fun h => ?_⟩
  let Q : PrimeSpectrum ℚ := ⟨⊥, Ideal.isPrime_bot⟩
  set κ := Q.asIdeal.ResidueField
  set η₀ := (IsScalarTower.toAlgHom ℚ ℚ κ).comp (SymmetricAlgebra.lift xi00)
  have hη₀ : ∀ x, η₀ (SymmetricAlgebra.ι ℚ Sl2 x) = algebraMap ℚ κ (x.val 0 0) := fun x => by
    rw [AlgHom.comp_apply, lift_xi00_ι, IsScalarTower.coe_toAlgHom', Algebra.algebraMap_self,
      RingHom.id_apply]
  have htop : coadjointKernel ℚ Sl2
      ((IsScalarTower.toAlgHom ℚ ℚ κ).comp (SymmetricAlgebra.lift (0 : Module.Dual ℚ Sl2))) = ⊤ :=
    coadjointKernel_eq_top _ fun x => by simp [SymmetricAlgebra.lift_ι_apply]
  have hle := h Q η₀
  rw [htop, LieSubalgebra.top_toSubmodule] at hle
  have heq := Submodule.eq_of_le_of_finrank_le le_top hle
  refine sE_not_mem_coadjointKernel η₀ hη₀ ?_
  rw [← LieSubalgebra.mem_toSubmodule, heq]
  exact Submodule.mem_top

end KostantSliceSanity
