import Canon.Khovanov.Frobenius
import Canon.Lemmas.Bordism.CircleAlgebraIso
import Canon.Lemmas.Bordism.CirclePairing
import Canon.Lemmas.Bordism.FrobeniusTheory
import Canon.Lemmas.Bordism.Genus
import Canon.Lemmas.Bordism.StateSumCircle
import Canon.Lemmas.Frobenius.IsStructure
import Canon.Lemmas.Khovanov.Frobenius
import Mathlib.Algebra.DirectSum.Module

/-!
# Graded Frobenius algebras and their two-dimensional theories

Material on Frobenius algebras given by four linear maps which are homogeneous for a family of
submodules, and on Khovanov's graded Frobenius algebra.

## Main results

* `FrobeniusAlgebra.IsStructure.isInternal_of_homogeneous`: a family of submodules of a Frobenius
  algebra for which the four structure maps are homogeneous decomposes the algebra into a direct
  sum.
* `BordismB.khovanovGrading`: the grading of the dual numbers `R[ε]` with `1` in degree `1` and
  `ε` in degree `-1`; `BordismB.isInternal_khovanovGrading`, `BordismB.khovanov_homogeneous`:
  it is a direct sum decomposition for which the four maps of Khovanov's Frobenius algebra are
  homogeneous of the degrees `-1`, `1`, `-1`, `1`.
* `BordismB.exists_isHom_of_frobeniusAlgebra`, `BordismB.exists_isHom_khovanov`,
  `BordismB.exists_isHom_of_isStructure`: a commutative Frobenius algebra, Khovanov's in
  particular, and a module with four linear maps satisfying the laws of a commutative Frobenius
  algebra, are the value on the circle of a two-dimensional theory.
-/

open scoped TensorProduct

namespace FrobeniusAlgebra

section Graded

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  {m : A ⊗[R] A →ₗ[R] A} {ι : R →ₗ[R] A} {Δ : A →ₗ[R] A ⊗[R] A} {ε : A →ₗ[R] R}

/-- In a Frobenius algebra every element `a` is recovered from the copairing `Δ (ι 1)`: the map
`x ⊗ y ↦ ε (m (a ⊗ x)) • y` sends it to `a`. -/
theorem IsStructure.lid_rTensor_counit_mul_comul_unit (h : IsStructure m ι Δ ε) (a : A) :
    TensorProduct.lid R A ((ε ∘ₗ m ∘ₗ TensorProduct.mk R A A a).rTensor A (Δ (ι 1))) = a := by
  have h1 : m (a ⊗ₜ[R] ι 1) = a := by
    have := LinearMap.congr_fun h.mul_one (a ⊗ₜ[R] (1 : R))
    simpa using this
  have h2 := LinearMap.congr_fun h.comul_comp_mul_eq_rTensor (a ⊗ₜ[R] ι 1)
  have h3 := LinearMap.congr_fun h.counit_comul a
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, h1,
    TensorProduct.mk_apply] at h2 h3
  have h4 : (ε ∘ₗ m ∘ₗ TensorProduct.mk R A A a).rTensor A =
      ε.rTensor A ∘ₗ m.rTensor A ∘ₗ (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
        TensorProduct.mk R A (A ⊗[R] A) a := by
    refine TensorProduct.ext' fun x y => ?_
    simp
  rw [h4]
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe]
  rw [← h2, h3, TensorProduct.lid_tmul, one_smul]

/-- The pairing `(a, b) ↦ ε (m (a ⊗ b))` of a Frobenius algebra is nondegenerate. -/
theorem IsStructure.eq_zero_of_counit_mul_eq_zero (h : IsStructure m ι Δ ε) {a : A}
    (ha : ∀ b, ε (m (a ⊗ₜ[R] b)) = 0) : a = 0 := by
  rw [← h.lid_rTensor_counit_mul_comul_unit a]
  have h0 : ε ∘ₗ m ∘ₗ TensorProduct.mk R A A a = 0 := LinearMap.ext ha
  rw [h0, LinearMap.rTensor_zero, LinearMap.zero_apply, map_zero]

/-- A family of submodules `𝒜 i` of a Frobenius algebra for which the four structure maps are
homogeneous, of any degrees, decomposes the algebra into a direct sum. -/
theorem IsStructure.isInternal_of_homogeneous (h : IsStructure m ι Δ ε) (𝒜 : ℤ → Submodule R A)
    (dm dι dΔ dε : ℤ)
    (hm : ∀ i j, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, m (a ⊗ₜ[R] b) ∈ 𝒜 (i + j + dm)) (hι : ι 1 ∈ 𝒜 dι)
    (hΔ : ∀ i, ∀ a ∈ 𝒜 i, Δ a ∈ Submodule.span R
      {t | ∃ p q, p + q = i + dΔ ∧ ∃ x ∈ 𝒜 p, ∃ y ∈ 𝒜 q, x ⊗ₜ[R] y = t})
    (hε : ∀ i, ∀ a ∈ 𝒜 i, i + dε ≠ 0 → ε a = 0) : DirectSum.IsInternal 𝒜 := by
  have htop : ⨆ i, 𝒜 i = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro a
    rw [← h.lid_rTensor_counit_mul_comul_unit a]
    have hle : (Submodule.span R
        {t | ∃ p q, p + q = dι + dΔ ∧ ∃ x ∈ 𝒜 p, ∃ y ∈ 𝒜 q, x ⊗ₜ[R] y = t}).map
          ((TensorProduct.lid R A).toLinearMap ∘ₗ
            (ε ∘ₗ m ∘ₗ TensorProduct.mk R A A a).rTensor A) ≤ ⨆ i, 𝒜 i := by
      rw [Submodule.map_span_le]
      rintro _ ⟨p, q, -, x, -, y, hy, rfl⟩
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, TensorProduct.mk_apply]
      exact Submodule.mem_iSup_of_mem q (Submodule.smul_mem _ _ hy)
    exact hle (Submodule.mem_map_of_mem (hΔ dι (ι 1) hι))
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_def.2 fun i => Submodule.disjoint_def.2 fun a ha hs => ?_, htop⟩
  refine h.eq_zero_of_counit_mul_eq_zero fun b => ?_
  have key : (⨆ k, 𝒜 k) ≤ LinearMap.ker (ε ∘ₗ m ∘ₗ TensorProduct.mk R A A a) := by
    refine iSup_le fun k b hb => ?_
    rw [LinearMap.mem_ker]
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply]
    by_cases hk : i + k + dm + dε = 0
    · have hle : (⨆ (j) (_ : j ≠ i), 𝒜 j) ≤
          LinearMap.ker (ε ∘ₗ m ∘ₗ (TensorProduct.mk R A A).flip b) := by
        refine iSup₂_le fun j hj x hx => ?_
        rw [LinearMap.mem_ker]
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
        exact hε _ _ (hm j k x hx b hb) (by omega)
      simpa using hle hs
    · exact hε _ _ (hm i k a ha b hb) hk
  have hb : b ∈ ⨆ k, 𝒜 k := htop ▸ Submodule.mem_top
  simpa using key hb

end Graded

end FrobeniusAlgebra

namespace BordismB

namespace TQFT

section Circle

universe u

variable {R : Type u} [CommRing R] {A : Type*} [AddCommGroup A] [Module R A]
  {m : A ⊗[R] A →ₗ[R] A} {ι : R →ₗ[R] A} {Δ : A →ₗ[R] A ⊗[R] A} {ε : A →ₗ[R] R}

/-- A product identified with the product on the circle of a two-dimensional theory is
commutative. -/
theorem mul_comp_comm_of_isHom {Z : TQFT 1 (ModuleCat.{u} R)} (φ : Z.obj circle ≃ₗ[R] A)
    (hφ : FrobeniusAlgebra.IsHom Z.circleMul Z.circleUnit Z.circleComul Z.circleCounit m ι Δ ε
      φ.toLinearMap) : m ∘ₗ (TensorProduct.comm R A A).toLinearMap = m := by
  refine TensorProduct.ext' fun a b => ?_
  have h1 := LinearMap.congr_fun hφ.map_mul (φ.symm a ⊗ₜ[R] φ.symm b)
  have h2 := LinearMap.congr_fun hφ.map_mul (φ.symm b ⊗ₜ[R] φ.symm a)
  have h3 := LinearMap.congr_fun Z.circleMul_comp_comm (φ.symm a ⊗ₜ[R] φ.symm b)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    LinearEquiv.apply_symm_apply, TensorProduct.comm_tmul] at h1 h2 h3 ⊢
  rw [← h1, ← h2, h3]

/-- A coproduct identified with the coproduct on the circle of a two-dimensional theory is
cocommutative. -/
theorem comm_comp_comul_of_isHom {Z : TQFT 1 (ModuleCat.{u} R)} (φ : Z.obj circle ≃ₗ[R] A)
    (hφ : FrobeniusAlgebra.IsHom Z.circleMul Z.circleUnit Z.circleComul Z.circleCounit m ι Δ ε
      φ.toLinearMap) : (TensorProduct.comm R A A).toLinearMap ∘ₗ Δ = Δ := by
  have h1 : Δ = TensorProduct.map φ.toLinearMap φ.toLinearMap ∘ₗ Z.circleComul ∘ₗ
      φ.symm.toLinearMap := by
    rw [← LinearMap.comp_assoc, ← hφ.map_comul, LinearMap.comp_assoc]
    ext a
    simp
  have h2 : (TensorProduct.comm R A A).toLinearMap ∘ₗ
      TensorProduct.map φ.toLinearMap φ.toLinearMap =
        TensorProduct.map φ.toLinearMap φ.toLinearMap ∘ₗ
          (TensorProduct.comm R (Z.obj circle) (Z.obj circle)).toLinearMap :=
    TensorProduct.ext' fun x y => by simp
  rw [h1, ← LinearMap.comp_assoc, h2, LinearMap.comp_assoc]
  congr 1
  rw [← LinearMap.comp_assoc, Z.comm_comp_circleComul]

/-- The number of the sphere, a disc followed by a reversed disc, in a theory whose value on the
circle is identified with a Frobenius algebra: the counit of the unit. -/
theorem circleCounit_circleUnit_of_isHom {Z : TQFT 1 (ModuleCat.{u} R)}
    (φ : Z.obj circle ≃ₗ[R] A)
    (hφ : FrobeniusAlgebra.IsHom Z.circleMul Z.circleUnit Z.circleComul Z.circleCounit m ι Δ ε
      φ.toLinearMap) : Z.circleCounit (Z.circleUnit 1) = ε (ι 1) := by
  have h1 := LinearMap.congr_fun hφ.map_counit (Z.circleUnit 1)
  have h2 := LinearMap.congr_fun hφ.map_unit 1
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2
  rw [← h1, h2]

/-- The number of the closed surface of genus `g`, a disc followed by `g` handles and a reversed
disc, in a theory whose value on the circle is identified with a Frobenius algebra.  A handle is
a reversed pair of pants followed by a pair of pants. -/
theorem circleCounit_handle_pow_of_isHom {Z : TQFT 1 (ModuleCat.{u} R)}
    (φ : Z.obj circle ≃ₗ[R] A)
    (hφ : FrobeniusAlgebra.IsHom Z.circleMul Z.circleUnit Z.circleComul Z.circleCounit m ι Δ ε
      φ.toLinearMap) (g : ℕ) :
    Z.circleCounit (((Z.circleMul ∘ₗ Z.circleComul) ^ g) (Z.circleUnit 1)) =
      ε (((m ∘ₗ Δ) ^ g) (ι 1)) := by
  have h : ∀ x, φ (((Z.circleMul ∘ₗ Z.circleComul) ^ g) x) = ((m ∘ₗ Δ) ^ g) (φ x) := by
    induction g with
    | zero => intro x; rfl
    | succ g ih =>
      intro x
      have h1 := LinearMap.congr_fun hφ.map_mul
        (Z.circleComul (((Z.circleMul ∘ₗ Z.circleComul) ^ g) x))
      have h2 := LinearMap.congr_fun hφ.map_comul (((Z.circleMul ∘ₗ Z.circleComul) ^ g) x)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, h1, ← h2, ih]
  have h1 := LinearMap.congr_fun hφ.map_counit
    (((Z.circleMul ∘ₗ Z.circleComul) ^ g) (Z.circleUnit 1))
  have h2 := LinearMap.congr_fun hφ.map_unit 1
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2
  rw [← h1, h, h2]

/-- Two theories whose values on the circle are identified with the same Frobenius algebra are
isomorphic. -/
theorem nonempty_iso_of_isHom {Z₁ Z₂ : TQFT 1 (ModuleCat.{u} R)} (φ₁ : Z₁.obj circle ≃ₗ[R] A)
    (h₁ : FrobeniusAlgebra.IsHom Z₁.circleMul Z₁.circleUnit Z₁.circleComul Z₁.circleCounit
      m ι Δ ε φ₁.toLinearMap) (φ₂ : Z₂.obj circle ≃ₗ[R] A)
    (h₂ : FrobeniusAlgebra.IsHom Z₂.circleMul Z₂.circleUnit Z₂.circleComul Z₂.circleCounit
      m ι Δ ε φ₂.toLinearMap) : Nonempty (Z₁ ≅ Z₂) := by
  refine nonempty_iso_of_circle_linearEquiv (φ₁.trans φ₂.symm) ?_ (fun x y => ?_) (fun x => ?_)
  · have e1 := LinearMap.congr_fun h₁.map_unit 1
    have e2 := LinearMap.congr_fun h₂.map_unit 1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e1 e2
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq, e1, e2]
  · have e1 := LinearMap.congr_fun h₁.map_mul (x ⊗ₜ[R] y)
    have e2 := LinearMap.congr_fun h₂.map_mul (φ₂.symm (φ₁ x) ⊗ₜ[R] φ₂.symm (φ₁ y))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      LinearEquiv.apply_symm_apply] at e1 e2
    simp only [LinearEquiv.trans_apply]
    rw [LinearEquiv.symm_apply_eq, e1, e2]
  · have e1 := LinearMap.congr_fun h₁.map_counit x
    have e2 := LinearMap.congr_fun h₂.map_counit (φ₂.symm (φ₁ x))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at e1 e2
    simp only [LinearEquiv.trans_apply]
    rw [← e2, e1]

/-- A theory isomorphic to one whose value on the circle is identified with a Frobenius algebra
has its value on the circle identified with that algebra too. -/
theorem exists_isHom_of_iso {Z Z' : TQFT 1 (ModuleCat.{u} R)} (i : Z ≅ Z')
    (φ' : Z'.obj circle ≃ₗ[R] A)
    (h' : FrobeniusAlgebra.IsHom Z'.circleMul Z'.circleUnit Z'.circleComul Z'.circleCounit
      m ι Δ ε φ'.toLinearMap) :
    ∃ φ : Z.obj circle ≃ₗ[R] A, FrobeniusAlgebra.IsHom Z.circleMul Z.circleUnit Z.circleComul
      Z.circleCounit m ι Δ ε φ.toLinearMap := by
  obtain ⟨ψ, hu, hm, hc⟩ := exists_linearEquiv_of_iso i
  have hψ := isHom_of_linearEquiv ψ hu hm hc
  have e : (ψ.trans φ').toLinearMap = φ'.toLinearMap ∘ₗ ψ.toLinearMap := rfl
  refine ⟨ψ.trans φ', isStructure_circle Z, h'.isStructure_target, ?_, ?_, ?_, ?_⟩
  · rw [e, LinearMap.comp_assoc, hψ.map_mul, ← LinearMap.comp_assoc, h'.map_mul,
      LinearMap.comp_assoc, ← TensorProduct.map_comp]
  · rw [e, LinearMap.comp_assoc, hψ.map_unit, h'.map_unit]
  · rw [e, ← LinearMap.comp_assoc, h'.map_comul, LinearMap.comp_assoc, hψ.map_comul,
      ← LinearMap.comp_assoc, ← TensorProduct.map_comp]
  · rw [e, ← LinearMap.comp_assoc, h'.map_counit, hψ.map_counit]

end Circle

end TQFT

section Existence

universe u

/-- A commutative Frobenius algebra is the value on the circle of a two-dimensional theory, with
its product, unit, coproduct and counit. -/
theorem exists_isHom_of_frobeniusAlgebra (R : Type u) [CommRing R] (A : Type u) [CommRing A]
    [Algebra R A] [Coalgebra R A] [FrobeniusAlgebra R A] :
    ∃ (Z : TQFT 1 (ModuleCat.{u} R)) (φ : Z.obj circle ≃ₗ[R] A),
      FrobeniusAlgebra.IsHom Z.circleMul Z.circleUnit Z.circleComul Z.circleCounit
        (LinearMap.mul' R A) (Algebra.linearMap R A) Coalgebra.comul Coalgebra.counit
        φ.toLinearMap :=
  ⟨stateSumTQFT genusData R A, exists_isHom_stateSumTQFT genusData R A⟩

/-- A module with four linear maps which satisfy the laws of a Frobenius algebra, and whose
product is commutative, is the value on the circle of a two-dimensional theory, with these four
maps. -/
theorem exists_isHom_of_isStructure {R : Type u} [CommRing R] {A : Type u} [AddCommGroup A]
    [Module R A] {m : A ⊗[R] A →ₗ[R] A} {ι : R →ₗ[R] A} {Δ : A →ₗ[R] A ⊗[R] A} {ε : A →ₗ[R] R}
    (h : FrobeniusAlgebra.IsStructure m ι Δ ε)
    (hc : m ∘ₗ (TensorProduct.comm R A A).toLinearMap = m) :
    ∃ (Z : TQFT 1 (ModuleCat.{u} R)) (φ : Z.obj circle ≃ₗ[R] A),
      FrobeniusAlgebra.IsHom Z.circleMul Z.circleUnit Z.circleComul Z.circleCounit m ι Δ ε
        φ.toLinearMap := by
  let ring : CommRing A :=
    { (inferInstance : AddCommGroup A) with
      mul := fun a b => m (a ⊗ₜ[R] b)
      one := ι 1
      left_distrib := fun a b c => by
        change m (a ⊗ₜ[R] (b + c)) = m (a ⊗ₜ[R] b) + m (a ⊗ₜ[R] c)
        rw [TensorProduct.tmul_add, map_add]
      right_distrib := fun a b c => by
        change m ((a + b) ⊗ₜ[R] c) = m (a ⊗ₜ[R] c) + m (b ⊗ₜ[R] c)
        rw [TensorProduct.add_tmul, map_add]
      zero_mul := fun a => by
        change m ((0 : A) ⊗ₜ[R] a) = 0
        rw [TensorProduct.zero_tmul, map_zero]
      mul_zero := fun a => by
        change m (a ⊗ₜ[R] (0 : A)) = 0
        rw [TensorProduct.tmul_zero, map_zero]
      mul_assoc := fun a b c => by
        change m (m (a ⊗ₜ[R] b) ⊗ₜ[R] c) = m (a ⊗ₜ[R] m (b ⊗ₜ[R] c))
        simpa using LinearMap.congr_fun h.mul_assoc ((a ⊗ₜ[R] b) ⊗ₜ[R] c)
      one_mul := fun a => by
        change m (ι 1 ⊗ₜ[R] a) = a
        simpa using LinearMap.congr_fun h.one_mul ((1 : R) ⊗ₜ[R] a)
      mul_one := fun a => by
        change m (a ⊗ₜ[R] ι 1) = a
        simpa using LinearMap.congr_fun h.mul_one (a ⊗ₜ[R] (1 : R))
      mul_comm := fun a b => by
        change m (a ⊗ₜ[R] b) = m (b ⊗ₜ[R] a)
        simpa using LinearMap.congr_fun hc (b ⊗ₜ[R] a) }
  let alg : Algebra R A := Algebra.ofModule
    (fun r x y => by
      change m ((r • x) ⊗ₜ[R] y) = r • m (x ⊗ₜ[R] y)
      rw [← TensorProduct.smul_tmul', map_smul])
    (fun r x y => by
      change m (x ⊗ₜ[R] (r • y)) = r • m (x ⊗ₜ[R] y)
      rw [TensorProduct.tmul_smul, map_smul])
  let coalg : Coalgebra R A :=
    { comul := Δ
      counit := ε
      coassoc := h.comul_coassoc
      rTensor_counit_comp_comul := h.counit_comul
      lTensor_counit_comp_comul := h.comul_counit }
  have hmul : LinearMap.mul' R A = m := TensorProduct.ext' fun a b => rfl
  have hunit : Algebra.linearMap R A = ι := LinearMap.ext_ring (by
    change algebraMap R A 1 = ι 1
    rw [map_one]
    rfl)
  have frob : FrobeniusAlgebra R A :=
    ⟨by rw [hmul]; exact h.comul_comp_mul_eq_rTensor,
      by rw [hmul]; exact h.comul_comp_mul_eq_lTensor⟩
  obtain ⟨Z, φ, hφ⟩ := exists_isHom_of_frobeniusAlgebra R A
  rw [hmul, hunit] at hφ
  exact ⟨Z, φ, hφ⟩

end Existence

end BordismB

open scoped DualNumber

namespace BordismB

section Khovanov

variable (R : Type*) [CommRing R]

/-- The grading of the dual numbers `R[ε]` in which the line through `1` is the piece of degree
`1`, the line through `ε` the piece of degree `-1`, and every other piece is zero. -/
def khovanovGrading (i : ℤ) : Submodule R R[ε] :=
  if i = 1 then R ∙ (1 : R[ε]) else if i = -1 then R ∙ (ε : R[ε]) else ⊥

variable {R}

/-- A dual number lies in the piece of degree `i` exactly when its coefficient of `1` vanishes
unless `i = 1` and its coefficient of `ε` vanishes unless `i = -1`. -/
theorem mem_khovanovGrading_iff {i : ℤ} {a : R[ε]} :
    a ∈ khovanovGrading R i ↔ (i ≠ 1 → a.fst = 0) ∧ (i ≠ -1 → a.snd = 0) := by
  unfold khovanovGrading
  split_ifs with h1 h2
  · subst h1
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨fun h => absurd rfl h, fun _ => by simp⟩
    · rintro ⟨-, h⟩
      exact ⟨a.fst, by ext <;> simp [h (by decide)]⟩
  · subst h2
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨fun _ => by simp, fun h => absurd rfl h⟩
    · rintro ⟨h, -⟩
      exact ⟨a.snd, by ext <;> simp [h (by decide)]⟩
  · rw [Submodule.mem_bot]
    constructor
    · rintro rfl
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rintro ⟨h, h'⟩
      ext
      · exact h h1
      · exact h' h2

variable (R)

/-- The unit `1` has degree `1`. -/
theorem one_mem_khovanovGrading : (1 : R[ε]) ∈ khovanovGrading R 1 :=
  mem_khovanovGrading_iff.2 ⟨fun h => absurd rfl h, fun _ => by simp⟩

/-- The generator `ε` has degree `-1`. -/
theorem eps_mem_khovanovGrading : (ε : R[ε]) ∈ khovanovGrading R (-1) :=
  mem_khovanovGrading_iff.2 ⟨fun _ => by simp, fun h => absurd rfl h⟩

/-- The dual numbers are the direct sum of the pieces of `BordismB.khovanovGrading`. -/
theorem isInternal_khovanovGrading : DirectSum.IsInternal (khovanovGrading R) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_def.2 fun i => Submodule.disjoint_def.2 fun a ha hs => ?_, ?_⟩
  · rw [mem_khovanovGrading_iff] at ha
    have h1 : i = 1 → a.fst = 0 := by
      rintro rfl
      have hle : (⨆ (j) (_ : j ≠ (1 : ℤ)), khovanovGrading R j) ≤
          LinearMap.ker (TrivSqZeroExt.fstHom R R R).toLinearMap :=
        iSup₂_le fun j hj b hb => (mem_khovanovGrading_iff.1 hb).1 hj
      exact hle hs
    have h2 : i = -1 → a.snd = 0 := by
      rintro rfl
      have hle : (⨆ (j) (_ : j ≠ (-1 : ℤ)), khovanovGrading R j) ≤
          LinearMap.ker (TrivSqZeroExt.sndHom R R) :=
        iSup₂_le fun j hj b hb => (mem_khovanovGrading_iff.1 hb).2 hj
      exact hle hs
    ext
    · by_cases hi : i = 1
      · exact h1 hi
      · exact ha.1 hi
    · by_cases hi : i = -1
      · exact h2 hi
      · exact ha.2 hi
  · rw [Submodule.eq_top_iff']
    intro a
    have ha : a = a.fst • (1 : R[ε]) + a.snd • (ε : R[ε]) := by ext <;> simp
    rw [ha]
    exact add_mem
      (Submodule.mem_iSup_of_mem 1 (Submodule.smul_mem _ _ (one_mem_khovanovGrading R)))
      (Submodule.mem_iSup_of_mem (-1) (Submodule.smul_mem _ _ (eps_mem_khovanovGrading R)))

/-- With `BordismB.khovanovGrading` the four maps of Khovanov's Frobenius algebra are
homogeneous: the multiplication of degree `-1`, the unit of degree `1`, the comultiplication
`KhovanovB.comul` of degree `-1` and the counit `KhovanovB.counit` of degree `1`. -/
theorem khovanov_homogeneous :
    (∀ i j, ∀ a ∈ khovanovGrading R i, ∀ b ∈ khovanovGrading R j,
      LinearMap.mul' R R[ε] (a ⊗ₜ[R] b) ∈ khovanovGrading R (i + j + -1)) ∧
    Algebra.linearMap R R[ε] 1 ∈ khovanovGrading R 1 ∧
    (∀ i, ∀ a ∈ khovanovGrading R i, KhovanovB.comul R a ∈ Submodule.span R
      {t | ∃ p q, p + q = i + -1 ∧ ∃ x ∈ khovanovGrading R p, ∃ y ∈ khovanovGrading R q,
        x ⊗ₜ[R] y = t}) ∧
    ∀ i, ∀ a ∈ khovanovGrading R i, i + 1 ≠ 0 → KhovanovB.counit R a = 0 := by
  refine ⟨fun i j a ha b hb => ?_, ?_, fun i a ha => ?_, fun i a ha hi => ?_⟩
  · rw [LinearMap.mul'_apply]
    rw [mem_khovanovGrading_iff] at ha hb ⊢
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [TrivSqZeroExt.fst_mul]
      by_cases hi : i = 1
      · rw [hb.1 (by omega), mul_zero]
      · rw [ha.1 hi, zero_mul]
    · rw [TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      by_cases hi : i = 1
      · rw [hb.2 (by omega), mul_zero, zero_add]
        by_cases hj : j = 1
        · rw [ha.2 (by omega), zero_mul]
        · rw [hb.1 hj, mul_zero]
      · rw [ha.1 hi, zero_mul, zero_add]
        by_cases hj : j = 1
        · rw [ha.2 (by omega), zero_mul]
        · rw [hb.1 hj, mul_zero]
  · rw [Algebra.linearMap_apply, map_one]
    exact one_mem_khovanovGrading R
  · rw [KhovanovB.comul_apply]
    rw [mem_khovanovGrading_iff] at ha
    refine add_mem ?_ ?_
    · by_cases hi : i = 1
      · subst hi
        refine Submodule.smul_mem _ _ (add_mem ?_ ?_)
        · exact Submodule.subset_span ⟨1, -1, by norm_num, 1, one_mem_khovanovGrading R, ε,
            eps_mem_khovanovGrading R, rfl⟩
        · exact Submodule.subset_span ⟨-1, 1, by norm_num, ε, eps_mem_khovanovGrading R, 1,
            one_mem_khovanovGrading R, rfl⟩
      · rw [ha.1 hi, zero_smul]
        exact zero_mem _
    · by_cases hi : i = -1
      · subst hi
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨-1, -1, by norm_num, ε,
          eps_mem_khovanovGrading R, ε, eps_mem_khovanovGrading R, rfl⟩)
      · rw [ha.2 hi, zero_smul]
        exact zero_mem _
  · rw [KhovanovB.counit_apply]
    exact (mem_khovanovGrading_iff.1 ha).2 (by omega)

/-- Khovanov's coalgebra structure on the dual numbers satisfies the Frobenius laws. -/
theorem frobeniusAlgebra_khovanov : @FrobeniusAlgebra R R[ε] _ _ _ (KhovanovB.coalgebra R) := by
  let _ := KhovanovB.coalgebra R
  have hc : (Coalgebra.comul : R[ε] →ₗ[R] R[ε] ⊗[R] R[ε]) = KhovanovB.comul R := rfl
  constructor
  · rw [hc]
    apply KhovanovB.dualNumber_tensor_linearMap_ext <;> simp [TensorProduct.tmul_add, add_comm]
  · rw [hc]
    apply KhovanovB.dualNumber_tensor_linearMap_ext <;> simp [TensorProduct.add_tmul, add_comm]

end Khovanov

section KhovanovTheory

universe u

/-- Khovanov's Frobenius algebra is the value on the circle of a two-dimensional theory: the
dual numbers with their product and unit, the coproduct `KhovanovB.comul` and the counit
`KhovanovB.counit`. -/
theorem exists_isHom_khovanov (R : Type u) [CommRing R] :
    ∃ (Z : TQFT 1 (ModuleCat.{u} R)) (φ : Z.obj circle ≃ₗ[R] R[ε]),
      FrobeniusAlgebra.IsHom Z.circleMul Z.circleUnit Z.circleComul Z.circleCounit
        (LinearMap.mul' R R[ε]) (Algebra.linearMap R R[ε]) (KhovanovB.comul R)
        (KhovanovB.counit R) φ.toLinearMap := by
  let _ := KhovanovB.coalgebra R
  have _ := frobeniusAlgebra_khovanov R
  exact exists_isHom_of_frobeniusAlgebra R R[ε]

end KhovanovTheory

end BordismB
