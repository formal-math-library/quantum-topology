import Canon.Algebra.Central.CrossedProduct
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.SimpleRing.Congr

universe w

open groupCohomology Quaternion

section CrossedProductSanity

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The constant 2-cochain with value `c ∈ Kˣ ⊆ Lˣ` (a 2-cocycle; normalised only for `c = 1`). -/
abbrev constCochain (c : Kˣ) : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) → Lˣ :=
  fun _ => Units.map (algebraMap K L : K →* L) c

/-- Characterisation: for the constant cocycle `c ∈ Kˣ`, `A(c)` acts `K`-linearly on `L` by
`e_σ ↦ c·σ` and `a ↦ (a ·)` (for `c = 1`: the split algebra `End_K(L)`).
Catalogue: nt-con-crossed-product-algebra. -/
theorem GaloisCrossedProduct.exists_algHom_end (c : Kˣ) :
    ∃ f : GaloisCrossedProduct K (constCochain (L := L) c) →ₐ[K] Module.End K L,
      (∀ σ, f (GaloisCrossedProduct.e σ) = (c : K) • σ.toLinearMap) ∧
        ∀ a, f (GaloisCrossedProduct.incl a) = LinearMap.mulLeft K a := by
  refine ⟨RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K (Sum.elim (fun a => LinearMap.mulLeft K a)
      (fun σ => (c : K) • σ.toLinearMap)), fun x y h => ?_⟩, fun σ => ?_, fun a => ?_⟩
  · cases h <;> ext <;>
      simp [Algebra.smul_def, add_mul, mul_assoc, mul_left_comm, map_mul, AlgEquiv.mul_apply]
  · show RingQuot.liftAlgHom K _ (RingQuot.mkAlgHom K _ (FreeAlgebra.ι K (Sum.inr σ))) = _
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
    rfl
  · show RingQuot.liftAlgHom K _ (RingQuot.mkAlgHom K _ (FreeAlgebra.ι K (Sum.inl a))) = _
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
    rfl

/-- Non-degeneracy: the crossed product of the constant (non-normalised for `c ≠ 1`) cocycle
`c ∈ Kˣ` is not the zero ring.
Catalogue: nt-con-crossed-product-algebra. -/
theorem GaloisCrossedProduct.nontrivial_const (c : Kˣ) :
    Nontrivial (GaloisCrossedProduct K (constCochain (L := L) c)) := by
  obtain ⟨f, -⟩ := GaloisCrossedProduct.exists_algHom_end (L := L) c
  exact f.toRingHom.domain_nontrivial

end CrossedProductSanity

section Quaternion

/-- The quaternion `i`. -/
def qI : ℍ[ℝ] := (⟨0, 1, 0, 0⟩ : ℍ[ℝ,-1,0,-1])

/-- The quaternion `j`. -/
def qJ : ℍ[ℝ] := (⟨0, 0, 1, 0⟩ : ℍ[ℝ,-1,0,-1])

@[simp] theorem qI_re : qI.re = 0 := rfl
@[simp] theorem qI_imI : qI.imI = 1 := rfl
@[simp] theorem qI_imJ : qI.imJ = 0 := rfl
@[simp] theorem qI_imK : qI.imK = 0 := rfl
@[simp] theorem qJ_re : qJ.re = 0 := rfl
@[simp] theorem qJ_imI : qJ.imI = 0 := rfl
@[simp] theorem qJ_imJ : qJ.imJ = 1 := rfl
@[simp] theorem qJ_imK : qJ.imK = 0 := rfl

theorem qI_mul_qI : qI * qI = -1 := by
  ext <;> simp

theorem qJ_mul_qJ : qJ * qJ = -1 := by
  ext <;> simp

instance : Algebra.IsCentral ℝ ℍ[ℝ] where
  out z hz := by
    rw [Subalgebra.mem_center_iff] at hz
    have h1 := congrArg QuaternionAlgebra.imJ (hz qI)
    have h2 := congrArg QuaternionAlgebra.imK (hz qI)
    have h3 := congrArg QuaternionAlgebra.imK (hz qJ)
    simp at h1 h2 h3
    refine Algebra.mem_bot.2 ⟨z.re, ?_⟩
    ext <;> simp [Quaternion.algebraMap_def] <;> linarith

/-- `ℍ` as a central simple `ℝ`-algebra. -/
noncomputable abbrev quaternionCSA : CSA.{0, 0} ℝ := ⟨AlgCat.of ℝ ℍ[ℝ]⟩

/-- The embedding `ℂ ↪ ℍ`, `I ↦ i`. -/
noncomputable def complexToQuaternion : ℂ →ₐ[ℝ] ℍ[ℝ] := Complex.liftAux qI qI_mul_qI

/-- `(ℍ, ℂ ↪ ℍ)` as a member of `A(ℂ/ℝ)`. -/
noncomputable def quaternionWith : CSA.WithMaximalSubfield.{0, 0, 0} ℝ ℂ where
  toCSA := quaternionCSA
  ι := complexToQuaternion
  finrank_eq := by
    show Module.finrank ℝ ℍ[ℝ] = Module.finrank ℝ ℂ ^ 2
    rw [Quaternion.finrank_eq_four, Complex.finrank_real_complex]
    norm_num

end Quaternion

/-- Hamilton's quaternions with `ℂ = ℝ(i) ⊆ ℍ` lie in `A(ℂ/ℝ)` (`[ℍ:ℝ] = 4 = [ℂ:ℝ]²`).
Catalogue: nt-con-the-class-a-l-k-of-central-simple-algebras-containing-l-of-d. -/
theorem CSA.WithMaximalSubfield.nonempty_real_complex :
    Nonempty (CSA.WithMaximalSubfield.{0, 0, 0} ℝ ℂ) :=
  ⟨{ toCSA := quaternionCSA
     ι := complexToQuaternion
     finrank_eq := by
       show Module.finrank ℝ ℍ[ℝ] = Module.finrank ℝ ℂ ^ 2
       rw [Quaternion.finrank_eq_four, Complex.finrank_real_complex]
       norm_num }⟩

/-- Degenerate case `L = K`: every member of `A(K/K)` is `K` itself (the embedding `K → A` is
bijective), so e.g. `M₂(K) ⊇ K` is not in `A(K/K)`.
Catalogue: nt-con-the-class-a-l-k-of-central-simple-algebras-containing-l-of-d. -/
theorem CSA.WithMaximalSubfield.bijective_ι_self {K : Type*} [Field K]
    (x : CSA.WithMaximalSubfield.{_, _, w} K K) : Function.Bijective x.ι := by
  have h : Module.finrank K K = Module.finrank K x.toCSA := by
    rw [x.finrank_eq, Module.finrank_self]; norm_num
  have hinj : Function.Injective x.ι := x.ι.toRingHom.injective
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := x.ι.toLinearMap) h).1 hinj⟩

section Zeta

open ComplexConjugate

theorem galCR_cases (σ : ℂ ≃ₐ[ℝ] ℂ) : σ = 1 ∨ σ = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj σ.toAlgHom with h | h
  · exact .inl (AlgEquiv.ext fun z => by simpa using DFunLike.congr_fun h z)
  · exact .inr (AlgEquiv.ext fun z => by simpa using DFunLike.congr_fun h z)

theorem conjAe_mul_conjAe : Complex.conjAe * Complex.conjAe = (1 : ℂ ≃ₐ[ℝ] ℂ) :=
  AlgEquiv.ext fun z => by simp

theorem conjAe_ne_one : Complex.conjAe ≠ (1 : ℂ ≃ₐ[ℝ] ℂ) := fun h => by
  have := congrArg Complex.im (DFunLike.congr_fun h Complex.I)
  simp at this
  linarith

theorem one_ne_conjAe : (1 : ℂ ≃ₐ[ℝ] ℂ) ≠ Complex.conjAe := conjAe_ne_one.symm

theorem galCR_smul_val (σ : ℂ ≃ₐ[ℝ] ℂ) (u : ℂˣ) : ((σ • u : ℂˣ) : ℂ) = σ u := rfl

/-- The units `1` and `j` of `ℍ`. -/
noncomputable def qJUnit : ℍ[ℝ]ˣ :=
  Units.mk0 qJ fun h => by simpa using congrArg QuaternionAlgebra.imJ h

open Classical in
/-- The 2-cocycle of `ℍ`: `φ(c, c) = -1`, `φ = 1` otherwise (`c` complex conjugation). -/
noncomputable def conjCocycle (p : (ℂ ≃ₐ[ℝ] ℂ) × (ℂ ≃ₐ[ℝ] ℂ)) : ℂˣ :=
  if p.1 = Complex.conjAe ∧ p.2 = Complex.conjAe then -1 else 1

theorem complexToQuaternion_apply (z : ℂ) :
    complexToQuaternion z = algebraMap ℝ ℍ[ℝ] z.re + z.im • qI :=
  Complex.liftAux_apply _ _ z

/-- A unit of `ℍ ∈ A(ℂ/ℝ)`, viewed in `ℍ`. -/
noncomputable def qv (u : (quaternionWith.toCSA)ˣ) : ℍ[ℝ] := (u : quaternionWith.toCSA)

/-- `ζ(ℍ) ≠ 0` in `H²(ℂ/ℝ)`: Hamilton's quaternions give the nontrivial class of
`Br(ℂ/ℝ) ≅ H²(ℂ/ℝ) ≅ ℤ/2`. Any admissible `e_c` anticommutes with `i`, so `e_c² < 0` in `ℝ`, while a
coboundary would make `e_c² = φ(c,c) φ(1,1) = |a(c)|² > 0`.
Catalogue: nt-con-the-cohomology-class-a-attached-to-an-algebra-in-a-l-k. -/
theorem CSA.WithMaximalSubfield.factorSetClass_quaternion_ne_zero :
    quaternionWith.factorSetClass ≠ 0 := by
  classical
  unfold CSA.WithMaximalSubfield.factorSetClass
  split_ifs with hex
  · intro h0
    have hcob := (H2π_eq_zero_iff (A := Rep.ofAlgebraAutOnUnits ℝ ℂ) _).1 h0
    obtain ⟨a, ha⟩ := isMulCoboundary₂_of_mem_coboundaries₂ (G := ℂ ≃ₐ[ℝ] ℂ) (M := ℂˣ) _ hcob
    have ha' : ∀ g h, g • a h / a (g * h) * a g = hex.choose_spec.choose (g, h) :=
      fun g h => ha g h
    obtain ⟨hsmul, hmul, -⟩ := hex.choose_spec.choose_spec
    generalize hex.choose_spec.choose = φ at ha' hmul
    generalize hex.choose = e at hsmul hmul
    have h11 : a 1 = φ (1, 1) := by simpa using ha' 1 1
    have hcc := ha' Complex.conjAe Complex.conjAe
    rw [conjAe_mul_conjAe] at hcc
    have key : φ (Complex.conjAe, Complex.conjAe) * φ (1, 1) =
        Complex.conjAe • a Complex.conjAe * a Complex.conjAe := by
      rw [← hcc, ← h11, div_mul_eq_mul_div, div_mul_cancel]
    have key' : ((φ (Complex.conjAe, Complex.conjAe) : ℂ) * (φ (1, 1) : ℂ)) =
        ((Complex.normSq (a Complex.conjAe : ℂ) : ℝ) : ℂ) := by
      have := congrArg Units.val key
      rw [Units.val_mul, Units.val_mul, galCR_smul_val, Complex.conjAe_coe] at this
      rw [this, mul_comm, Complex.mul_conj]
    have he1 : ((e 1 : quaternionWith.toCSA) : ℍ[ℝ]) = complexToQuaternion (φ (1, 1)) := by
      have h := hmul 1 1
      rw [mul_one, Units.val_mul] at h
      exact (Units.mul_left_inj (e 1)).1 h
    have hsq : qv (e Complex.conjAe) * qv (e Complex.conjAe) =
        algebraMap ℝ ℍ[ℝ] (Complex.normSq (a Complex.conjAe : ℂ)) := by
      have h := hmul Complex.conjAe Complex.conjAe
      rw [conjAe_mul_conjAe, Units.val_mul, he1] at h
      refine h.trans ?_
      change complexToQuaternion _ * complexToQuaternion _ = _
      rw [← map_mul, key']
      exact complexToQuaternion.commutes _
    have hanti : qv (e Complex.conjAe) * complexToQuaternion Complex.I =
        complexToQuaternion (Complex.conjAe Complex.I) * qv (e Complex.conjAe) :=
      hsmul Complex.conjAe Complex.I
    simp only [complexToQuaternion_apply, Complex.conjAe_coe, Complex.conj_I] at hanti
    generalize qv (e Complex.conjAe) = q at hanti hsq
    have r1 := congrArg QuaternionAlgebra.re hanti
    have r2 := congrArg QuaternionAlgebra.imI hanti
    have r3 := congrArg QuaternionAlgebra.re hsq
    simp [Quaternion.algebraMap_def] at r1 r2 r3
    have hpos : 0 < Complex.normSq (a Complex.conjAe : ℂ) :=
      Complex.normSq_pos.2 (a Complex.conjAe).ne_zero
    have hre : q.re = 0 := by linarith
    have hI : q.imI = 0 := by linarith
    have h1 : q.re * q.re = 0 := by rw [hre]; ring
    have h2 : q.imI * q.imI = 0 := by rw [hI]; ring
    nlinarith [mul_self_nonneg q.imJ, mul_self_nonneg q.imK]
  · refine absurd ⟨fun σ => if σ = 1 then (1 : ℍ[ℝ]ˣ) else qJUnit, conjCocycle, ?_, ?_, ?_⟩ hex
    · intro σ z
      change ((if σ = 1 then (1 : ℍ[ℝ]ˣ) else qJUnit : ℍ[ℝ]ˣ) : ℍ[ℝ]) * complexToQuaternion z =
        complexToQuaternion (σ z) * ((if σ = 1 then (1 : ℍ[ℝ]ˣ) else qJUnit : ℍ[ℝ]ˣ) : ℍ[ℝ])
      rcases galCR_cases σ with rfl | rfl
      · simp
      · simp only [if_neg conjAe_ne_one, qJUnit, Units.val_mk0, complexToQuaternion_apply,
          Complex.conjAe_coe]
        ext <;> simp [Quaternion.algebraMap_def]
    · intro σ τ
      change (((if σ = 1 then (1 : ℍ[ℝ]ˣ) else qJUnit) * (if τ = 1 then (1 : ℍ[ℝ]ˣ) else qJUnit) :
          ℍ[ℝ]ˣ) : ℍ[ℝ]) = complexToQuaternion (conjCocycle (σ, τ)) *
        ((if σ * τ = 1 then (1 : ℍ[ℝ]ˣ) else qJUnit : ℍ[ℝ]ˣ) : ℍ[ℝ])
      rcases galCR_cases σ with rfl | rfl <;> rcases galCR_cases τ with rfl | rfl <;>
        simp [conjCocycle, conjAe_ne_one, one_ne_conjAe, conjAe_mul_conjAe, qJUnit, qJ_mul_qJ]
    · intro g h j
      rcases galCR_cases g with rfl | rfl <;> rcases galCR_cases h with rfl | rfl <;>
        rcases galCR_cases j with rfl | rfl <;>
        simp [conjCocycle, one_ne_conjAe, conjAe_mul_conjAe]

/-- Degenerate case `L = K`: `Gal(K/K)` is trivial, so `ζ` vanishes on `A(K/K)`.
Catalogue: nt-con-the-cohomology-class-a-attached-to-an-algebra-in-a-l-k. -/
theorem CSA.WithMaximalSubfield.factorSetClass_self {K : Type} [Field K]
    (x : CSA.WithMaximalSubfield.{0, 0, w} K K) : x.factorSetClass = 0 := by
  classical
  unfold CSA.WithMaximalSubfield.factorSetClass
  split_ifs with hex
  · have hG : ∀ σ : K ≃ₐ[K] K, σ = 1 := fun σ => AlgEquiv.ext fun a => σ.commutes a
    exact (H2π_eq_zero_iff (A := Rep.ofAlgebraAutOnUnits K K) _).2
      (coboundariesOfIsMulCoboundary₂ (f := hex.choose_spec.choose)
        ⟨fun _ => hex.choose_spec.choose (1, 1), fun g h => by rw [hG g, hG h]; simp⟩).2
  · rfl

/-- `End_ℝ(ℂ) ≅ M₂(ℝ)` as a central simple `ℝ`-algebra. -/
noncomputable abbrev endRealComplexCSA : CSA.{0, 0} ℝ :=
  letI e := (LinearMap.toMatrixAlgEquiv Complex.basisOneI).symm
  haveI : Algebra.IsCentral ℝ (Module.End ℝ ℂ) := Algebra.IsCentral.of_algEquiv ℝ _ _ e
  haveI : IsSimpleRing (Module.End ℝ ℂ) := IsSimpleRing.of_ringEquiv e.toRingEquiv inferInstance
  ⟨AlgCat.of ℝ (Module.End ℝ ℂ)⟩

/-- The split algebra `(End_ℝ(ℂ), ℂ ↪ End_ℝ(ℂ))` (left multiplication) as a member of `A(ℂ/ℝ)`. -/
noncomputable def endRealComplexWith : CSA.WithMaximalSubfield.{0, 0, 0} ℝ ℂ where
  toCSA := endRealComplexCSA
  ι := Algebra.lmul ℝ ℂ
  finrank_eq := by
    show Module.finrank ℝ (Module.End ℝ ℂ) = Module.finrank ℝ ℂ ^ 2
    rw [Module.finrank_linearMap, Complex.finrank_real_complex, sq]

/-- A unit of `End_ℝ(ℂ) ∈ A(ℂ/ℝ)`, viewed in `End_ℝ(ℂ)`. -/
noncomputable def evEnd (u : (endRealComplexWith.toCSA)ˣ) : Module.End ℝ ℂ :=
  (u : endRealComplexWith.toCSA)

/-- (Helper for `factorSetClass_end_eq_zero`.) Every factor set of `End_ℝ(ℂ) ∈ A(ℂ/ℝ)` is a
coboundary: `e_c = z · conj` with `z = e_c(1)`, so `φ(c,c) φ(1,1) = |z|²`, and `a(1) = φ(1,1)`,
`a(c) = z` trivialises `φ`. -/
theorem CSA.WithMaximalSubfield.isMulCoboundary₂_of_end
    (e : (ℂ ≃ₐ[ℝ] ℂ) → (endRealComplexWith.toCSA)ˣ) (φ : (ℂ ≃ₐ[ℝ] ℂ) × (ℂ ≃ₐ[ℝ] ℂ) → ℂˣ)
    (hsmul : ∀ σ a, (e σ : endRealComplexWith.toCSA) * endRealComplexWith.ι a =
      endRealComplexWith.ι (σ a) * e σ)
    (hmul : ∀ σ τ, ((e σ * e τ : (endRealComplexWith.toCSA)ˣ) : endRealComplexWith.toCSA) =
      endRealComplexWith.ι (φ (σ, τ)) * e (σ * τ))
    (hcoc : IsMulCocycle₂ φ) : IsMulCoboundary₂ φ := by
  classical
  have hE : ∀ x : ℂ, evEnd (e Complex.conjAe) x = conj x * evEnd (e Complex.conjAe) 1 := by
    intro x
    have h := LinearMap.congr_fun (hsmul Complex.conjAe x) 1
    change evEnd (e Complex.conjAe) (x * 1) = Complex.conjAe x * evEnd (e Complex.conjAe) 1 at h
    simpa only [mul_one, Complex.conjAe_coe] using h
  have he1 : evEnd (e 1) = Algebra.lmul ℝ ℂ (φ (1, 1)) := by
    have h := hmul 1 1
    rw [mul_one, Units.val_mul] at h
    exact (Units.mul_left_inj (e 1)).1 h
  set z := evEnd (e Complex.conjAe) 1
  have hz0 : z ≠ 0 := by
    intro h0
    have h1 : evEnd (e Complex.conjAe) = 0 :=
      LinearMap.ext fun x => by rw [hE, h0, mul_zero]; rfl
    exact (e Complex.conjAe).ne_zero h1
  have hcc : conj z * z = (φ (Complex.conjAe, Complex.conjAe) : ℂ) * φ (1, 1) := by
    have h := LinearMap.congr_fun (hmul Complex.conjAe Complex.conjAe) 1
    rw [conjAe_mul_conjAe, Units.val_mul] at h
    change evEnd (e Complex.conjAe) (evEnd (e Complex.conjAe) 1) =
      (φ (Complex.conjAe, Complex.conjAe) : ℂ) * evEnd (e 1) 1 at h
    rw [he1, hE] at h
    change conj z * z = (φ (Complex.conjAe, Complex.conjAe) : ℂ) * ((φ (1, 1) : ℂ) * 1) at h
    rw [h, mul_one]
  have h1c := hcoc 1 1 Complex.conjAe
  have hc1 := hcoc Complex.conjAe 1 1
  simp only [one_mul, mul_one, one_smul] at h1c hc1
  refine ⟨fun σ => if σ = 1 then φ (1, 1) else Units.mk0 z hz0, fun g h => ?_⟩
  rcases galCR_cases g with rfl | rfl <;> rcases galCR_cases h with rfl | rfl
  · simp
  · simpa [conjAe_ne_one] using mul_left_cancel h1c
  · simpa [conjAe_ne_one] using (mul_right_cancel hc1).symm
  · rw [conjAe_mul_conjAe]
    simp only [if_neg conjAe_ne_one, ↓reduceIte]
    ext
    simp only [Units.val_mul, Units.val_div_eq_div_val, galCR_smul_val, Units.val_mk0,
      Complex.conjAe_coe]
    have h11 := (φ (1, 1)).ne_zero
    field_simp
    linear_combination hcc

/-- Split case: `ζ(End_ℝ(ℂ)) = 0` in `H²(ℂ/ℝ)` for the split algebra `End_ℝ(ℂ) ≅ M₂(ℝ)` with `ℂ`
embedded by left multiplication (`[End_ℝ(ℂ)] = 0` in `Br(ℂ/ℝ)`). Together with
`factorSetClass_quaternion_ne_zero` it separates `ζ` from every constant map.
Catalogue: nt-con-the-cohomology-class-a-attached-to-an-algebra-in-a-l-k. -/
theorem CSA.WithMaximalSubfield.factorSetClass_end_eq_zero :
    endRealComplexWith.factorSetClass = 0 := by
  classical
  unfold CSA.WithMaximalSubfield.factorSetClass
  split_ifs with hex
  · obtain ⟨hsmul, hmul, hcoc⟩ := hex.choose_spec.choose_spec
    exact (H2π_eq_zero_iff (A := Rep.ofAlgebraAutOnUnits ℝ ℂ) _).2
      (coboundariesOfIsMulCoboundary₂ (isMulCoboundary₂_of_end _ _ hsmul hmul hcoc)).2
  · rfl

end Zeta

section GaloisH2

open CategoryTheory

/-- `ℂ` is an algebraic closure of `ℝ`. -/
theorem CrossedProductSanity.isAlgClosure_real_complex : IsAlgClosure ℝ ℂ :=
  ⟨Complex.isAlgClosed, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩

attribute [local instance] CrossedProductSanity.isAlgClosure_real_complex

/-- `ℂ/ℝ` is Galois. -/
theorem CrossedProductSanity.isGalois_real_complex : IsGalois ℝ ℂ where

attribute [local instance] CrossedProductSanity.isGalois_real_complex

/-- Characterisation: for a finite Galois extension `L/K` the Krull topology on `Gal(L/K)` is
discrete, every cochain is continuous, and the continuous `H²(L/K)` is the abstract second
cohomology `groupCohomology.H2 (Rep.ofAlgebraAutOnUnits K L)` (the target of `ζ`).
Catalogue: nt-not-notation-h-2-l-k-for-the-galois-cohomology-of-l-x. -/
theorem galoisH2_iso_H2_of_finiteDimensional (K L : Type) [Field K] [Field L] [Algebra K L]
    [IsGalois K L] [FiniteDimensional K L] :
    Nonempty (galoisH2 K L ≅ H2 (Rep.ofAlgebraAutOnUnits K L)) := by
  let _ : TopologicalSpace (Rep.ofAlgebraAutOnUnits K L) := ⊥
  refine ⟨HomologicalComplex.homologyMapIso (HomologicalComplex.Hom.isoOfComponents
    (fun n => LinearEquiv.toModuleIso
      { ContinuousMap.equivFnOfDiscrete with
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }) ?_) 2⟩
  rintro i _ rfl
  simp only [ContinuousCohomology.inhomogeneousCochains, CochainComplex.of_d]
  ext
  rfl

/-- `H²(ℂ/ℝ) ≠ 0` (it is `Br(ℝ) ≅ ℤ/2`): the class `ζ(ℍ)` is a nonzero element. The
continuous `H²(L/K)` is not the zero group for a nontrivial finite Galois extension.
Catalogue: nt-not-notation-h-2-l-k-for-the-galois-cohomology-of-l-x. -/
theorem galoisH2_real_complex_nontrivial : Nontrivial (galoisH2 ℝ ℂ) := by
  obtain ⟨i⟩ := galoisH2_iso_H2_of_finiteDimensional ℝ ℂ
  have : Nontrivial (H2 (Rep.ofAlgebraAutOnUnits ℝ ℂ)) :=
    nontrivial_of_ne _ _ CSA.WithMaximalSubfield.factorSetClass_quaternion_ne_zero
  exact i.toLinearEquiv.symm.injective.nontrivial

end GaloisH2
