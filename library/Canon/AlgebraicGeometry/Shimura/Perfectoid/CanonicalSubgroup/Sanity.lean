import Canon.AlgebraicGeometry.Shimura.Perfectoid.CanonicalSubgroup
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.Topology.Instances.AddCircle.Real

noncomputable section
open TensorProduct

namespace LinearMap
variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [ExpChar R p]

/-- The coordinatewise Frobenius `(xᵢ) ↦ (xᵢ^p)` on `ι → R`. -/
def frobeniusPi (ι : Type*) : (ι → R) →ₛₗ[_root_.frobenius R p] (ι → R) where
  toFun x i := _root_.frobenius R p (x i)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

/-- The Frobenius twist of the standard basis of `ι → R` along `frobeniusPi`. -/
def stdTwist (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (Pi.basisFun R ι).FrobeniusTwist p (ι → R) where
  basis := Pi.basisFun R ι
  toSemilinear := frobeniusPi p ι
  map_basis i := by ext j; by_cases h : j = i <;> simp [frobeniusPi, h]

/-- **Model** (`g = 1`, `p = 2`): for an elliptic curve over the non-perfect base `S = Spec 𝔽₂[t]`
with `ω ≅ 𝔽₂[t]` trivialised by `b`, the twist `ω^(2) = F^*ω ≅ 𝔽₂[t]` with basis `1 ⊗ b`,
`m ↦ 1 ⊗ m` being `f ↦ f²`. -/
def stdTwistPolyTwo :
    (Pi.basisFun (Polynomial (ZMod 2)) (Fin 1)).FrobeniusTwist 2 (Fin 1 → Polynomial (ZMod 2)) :=
  stdTwist 2 (Fin 1)

/-- For `g = 0` (the zero abelian scheme, ordinary) the Hasse invariant is `1`. -/
theorem hasseInvariant_of_isEmpty {ι M N : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {b : Module.Basis ι R M}
    (T : b.FrobeniusTwist p N) (V : M →ₗ[R] N) : hasseInvariant T V = 1 :=
  Matrix.det_isEmpty

/-- If `V^* = 0` (a supersingular elliptic curve, `g = 1`) then `Ha = 0`. -/
theorem hasseInvariant_zero_unit :
    hasseInvariant (stdTwist p Unit) (0 : (Unit → R) →ₗ[R] (Unit → R)) = 0 := by
  rw [hasseInvariant, map_zero, Matrix.det_zero]

/-- If `V^*` is an isomorphism (the ordinary case) then `Ha` is invertible. -/
theorem isUnit_hasseInvariant_of_linearEquiv {ι M N : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {b : Module.Basis ι R M}
    (T : b.FrobeniusTwist p N) (e : M ≃ₗ[R] N) : IsUnit (hasseInvariant T e.toLinearMap) := by
  refine IsUnit.of_mul_eq_one (LinearMap.toMatrix T.basis b e.symm.toLinearMap).det ?_
  have he : e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id := by ext x; simp
  rw [hasseInvariant, ← Matrix.det_mul, ← LinearMap.toMatrix_comp, he, LinearMap.toMatrix_id,
    Matrix.det_one]

/-- The twisted basis is forced by the semilinear map: for any Frobenius twist of the standard
basis of `R` along `x ↦ x^p`, the identity `V^* = id` has `Ha = 1`. -/
theorem hasseInvariant_id_of_toSemilinear
    (T : (Pi.basisFun R Unit).FrobeniusTwist p (Unit → R))
    (hT : ∀ x, T.toSemilinear x = frobeniusPi p Unit x) : hasseInvariant T LinearMap.id = 1 := by
  have hb : T.basis default = Pi.basisFun R Unit default := by
    rw [← T.map_basis, hT]; exact (stdTwist p Unit).map_basis default
  rw [hasseInvariant, Matrix.det_unique, LinearMap.toMatrix_apply, LinearMap.id_apply, ← hb,
    Module.Basis.repr_self, Finsupp.single_eq_same]
end LinearMap

namespace HopfAlgebra

/-- The trivial group scheme `Spec R` has trivial Frobenius kernel at every level. -/
theorem frobeniusKernelIdeal_self (p m : ℕ) [Fact p.Prime] (hp : p ≠ 0) :
    frobeniusKernelIdeal p m ℤ ℤ = ⊥ := by
  rw [frobeniusKernelIdeal, Ideal.span_eq_bot]
  rintro _ ⟨x, hx, rfl⟩
  have hx0 : x = 0 := hx
  subst hx0
  exact zero_pow (pow_ne_zero _ hp)

/-- The trivial subgroup of the trivial group scheme over `ℤ`, `p = 2`, `ε = 0`. -/
theorem isWeakCanonicalSubgroup_bot (m : ℕ) (ha : ℤ)
    (hha : (1 : ℤ) ∈ Ideal.span {ha ^ ∑ i ∈ Finset.range m, 2 ^ i, ((2 : ℕ) : ℤ)}) :
    IsWeakCanonicalSubgroup 2 m ha 1 2 (⊥ : Ideal ℤ) where
  mul_eq := by norm_num
  p_mem_nonZeroDivisors := mem_nonZeroDivisors_of_ne_zero (by norm_num)
  lt_half := ⟨2, by rw [mem_nonunits_iff, Int.isUnit_iff]; omega, by ring⟩
  hasse_dvd := hha
  counit_eq_zero x hx := by rw [Ideal.mem_bot] at hx; subst hx; exact map_zero _
  comul_mem x hx := by rw [Ideal.mem_bot] at hx; subst hx; simp
  antipode_mem x hx := by rw [Ideal.mem_bot] at hx; subst hx; simp
  flat := Module.Flat.of_linearEquiv ((Ideal.quotientEquivAlgOfEq (R₁ := ℤ)
    ((RingHom.injective_iff_ker_eq_bot (f := AlgHom.id ℤ ℤ)).1 fun _ _ h => h).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := AlgHom.id ℤ ℤ)
      Function.surjective_id)).toLinearEquiv
  congr := by rw [frobeniusKernelIdeal_self 2 m two_ne_zero]

/-- Ordinary case (`Ha = 1`, `ε = 0`): the weak canonical subgroup is `ker F^m`, here trivial. -/
theorem isWeakCanonicalSubgroup_bot_ordinary (m : ℕ) :
    IsWeakCanonicalSubgroup 2 m (1 : ℤ) 1 2 (⊥ : Ideal ℤ) :=
  isWeakCanonicalSubgroup_bot m 1 (Ideal.subset_span (by simp))

/-- At level `0` the Hasse condition is vacuous (`(p^0-1)/(p-1) = 0`), even for `Ha = 2`. -/
theorem isWeakCanonicalSubgroup_bot_level_zero :
    IsWeakCanonicalSubgroup 2 0 (2 : ℤ) 1 2 (⊥ : Ideal ℤ) :=
  isWeakCanonicalSubgroup_bot 0 2 (Ideal.subset_span (by simp))

/-- The whole group is not congruent to `ker F^m` (trivial here) modulo `p`. -/
theorem not_isWeakCanonicalSubgroup_top (m : ℕ) (ha : ℤ) :
    ¬ IsWeakCanonicalSubgroup 2 m ha 1 2 (⊤ : Ideal ℤ) := by
  intro h
  have h2 := h.congr
  rw [frobeniusKernelIdeal_self 2 m two_ne_zero, top_sup_eq, bot_sup_eq, eq_comm,
    Ideal.span_singleton_eq_top] at h2
  simp [Int.isUnit_iff] at h2

/-- A supersingular datum (`Ha = 2 = p`) with `ε = 0` has no weak canonical subgroup of level 1. -/
theorem not_isWeakCanonicalSubgroup_supersingular (J : Ideal ℤ) :
    ¬ IsWeakCanonicalSubgroup 2 1 (2 : ℤ) 1 2 J := by
  intro h
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h.hasse_dvd
  norm_num at hab; omega

/-- Over `𝔽₂` (where `p = 0`) the datum `ϖ = ϖ' = 0` satisfies `ϖϖ' = p` and `ϖ' = ϖ · 0` with `0`
a nonunit, and makes the Hasse condition vacuous; it is rejected, for every `Ha` (so also for the
supersingular `Ha = 0`) and every level, because `p` is not a non-zero-divisor of `𝔽₂`. -/
theorem not_isWeakCanonicalSubgroup_zmodTwo_zero (m : ℕ) (ha : ZMod 2) :
    ¬ IsWeakCanonicalSubgroup 2 m ha 0 0 (⊥ : Ideal (ZMod 2)) := fun h => by
  have h0 := h.p_mem_nonZeroDivisors
  rw [show ((2 : ℕ) : ZMod 2) = 0 by decide] at h0
  exact zero_notMem_nonZeroDivisors h0

/-- For the strong notion: with `Ha = 1` the trivial subgroup is canonical. -/
theorem isCanonicalSubgroup_bot_ordinary (m : ℕ) :
    IsCanonicalSubgroup 2 m (1 : ℤ) 1 2 (⊥ : Ideal ℤ) :=
  ⟨isWeakCanonicalSubgroup_bot_ordinary m, Ideal.subset_span (by simp)⟩

/-- Strong is stronger: at level `0` with `Ha = 2` the weak canonical subgroup is not canonical. -/
theorem not_isCanonicalSubgroup_level_zero :
    ¬ IsCanonicalSubgroup 2 0 (2 : ℤ) 1 2 (⊥ : Ideal ℤ) := by
  intro h
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h.hasse_dvd_strong
  norm_num at hab; omega
end HopfAlgebra

namespace AddSubgroup
variable {D : Type*} [AddCommGroup D] (p : ℕ) [Fact p.Prime] (C : ℕ → AddSubgroup D)

/-- A `Γ₀(p^∞)`-structure is trivial at level `0`: `H_0 ⊆ D[1] = 0`. -/
theorem IsGammaZeroTower.eq_bot_zero {H : ℕ → AddSubgroup D} (h : IsGammaZeroTower p H) :
    H 0 = ⊥ :=
  eq_bot_iff.2 fun x hx => by simpa using h.le_torsionBy 0 hx

/-- The canonical tower maps down isomorphically: each fibre has at most one point. -/
theorem canonicalTower_subsingleton : (canonicalTower p C).Subsingleton :=
  fun _ h₁ _ h₂ => by
    simp only [canonicalTower, Set.mem_ofPred_eq] at h₁ h₂
    exact h₁.2.trans h₂.2.symm

/-- The canonical tower is not anticanonical when `C_1 ≠ 0`. -/
theorem not_mem_anticanonicalTower_self (hC : C 1 ≠ ⊥) : C ∉ anticanonicalTower p C :=
  fun h => by
    simp only [anticanonicalTower, Set.mem_ofPred_eq, inf_idem] at h
    exact hC h.2

/-- Degenerate case `C_1 = 0` (no canonical subgroup of level `1`): every `Γ₀(p^∞)`-structure is
anticanonical. -/
theorem anticanonicalTower_of_eq_bot (hC : C 1 = ⊥) :
    anticanonicalTower p C = {H | IsGammaZeroTower p H} := by
  ext H; simp [anticanonicalTower, hC]
end AddSubgroup

namespace HopfAlgebra.MuTwoZTwo
open Polynomial

/-- The character group `ℤ/2` of `μ₂` (written multiplicatively). -/
abbrev C2 := Multiplicative (ZMod 2)

/-- The coordinate ring `ℤ^{ℤ/2} = ℤ[e]/(e² - e)` of the constant group scheme `ℤ/2` over `ℤ`,
`e` the indicator function of the non-trivial element. -/
abbrev K := AdjoinRoot (X ^ 2 - X : ℤ[X])

/-- The indicator function `e` of the non-trivial element of `ℤ/2`. -/
abbrev e : K := AdjoinRoot.root (X ^ 2 - X : ℤ[X])

theorem e_mul_e : e * e = e := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - X : ℤ[X])
  simp only [eval₂_sub, eval₂_X_pow, eval₂_X] at h
  linear_combination h

theorem idem_aux {A : Type*} [CommRing A] {a b : A} (ha : a * a = a) (hb : b * b = b) :
    (a + b - a * b - a * b) ^ 2 - (a + b - a * b - a * b) = 0 := by
  linear_combination (1 + 4 * b ^ 2 - 4 * b) * ha + hb

/-- `ℤ^{ℤ/2} ⊗ ℤ^{ℤ/2}`, the coordinate ring of `ℤ/2 × ℤ/2` (tensor product taken with the
algebras' module structures). -/
abbrev KK := @TensorProduct ℤ _ K K _ _ Algebra.toModule Algebra.toModule

/-- `e ⊗ 1`. -/
abbrev e₁ : KK := Algebra.TensorProduct.includeLeft (S := ℤ) e
/-- `1 ⊗ e`. -/
abbrev e₂ : KK := Algebra.TensorProduct.includeRight e

/-- The group law of `ℤ/2`: `e(g₁ + g₂) = e(g₁) + e(g₂) - 2 e(g₁) e(g₂)`. -/
def comulK : K →ₐ[ℤ] KK :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId ℤ _) (e₁ + e₂ - e₁ * e₂ - e₁ * e₂) (by
    simp only [eval₂_sub, eval₂_X_pow, eval₂_X]
    apply idem_aux <;> rw [← map_mul, e_mul_e])

/-- The unit section of `ℤ/2`: `e(0) = 0`. -/
def counitK : K →ₐ[ℤ] ℤ :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId ℤ ℤ) 0 (by simp)

@[simp] theorem comulK_e : comulK e = e₁ + e₂ - e₁ * e₂ - e₁ * e₂ :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

@[simp] theorem counitK_e : counitK e = 0 := AdjoinRoot.liftAlgHom_root _ _ _ _

instance : Bialgebra ℤ K := Bialgebra.ofAlgHom comulK counitK
  (AdjoinRoot.algHom_ext (by
    simp only [AlgHom.comp_apply, comulK_e, map_add, map_sub, e₁, e₂,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.assoc_tmul, map_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, tmul_add, add_tmul, tmul_sub, sub_tmul, Algebra.TensorProduct.one_def]
    abel))
  (AdjoinRoot.algHom_ext (by simp))
  (AdjoinRoot.algHom_ext (by simp))

theorem comulAlgHom_K (k : K) : Bialgebra.comulAlgHom ℤ K k = comulK k := rfl

theorem counitAlgHom_K (k : K) : Bialgebra.counitAlgHom ℤ K k = counitK k := rfl

theorem counit_K (k : K) : Coalgebra.counit (R := ℤ) k = counitK k := rfl

/-- `ℤ/2` is its own inverse: the antipode of `ℤ^{ℤ/2}` is the identity. -/
instance : HopfAlgebra ℤ K := HopfAlgebra.ofAlgHom (AlgHom.id ℤ K)
  (AdjoinRoot.algHom_ext (by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, comulAlgHom_K, counitAlgHom_K, comulK_e, counitK_e]
    simp only [map_add, map_sub, map_mul, map_zero, e₁, e₂, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply]
    erw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
    simp [e_mul_e]))
  (AdjoinRoot.algHom_ext (by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, comulAlgHom_K, counitAlgHom_K, comulK_e, counitK_e]
    simp only [map_add, map_sub, map_mul, map_zero, e₁, e₂, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply]
    erw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
    simp [e_mul_e]))

/-- Every function on `ℤ/2` is its value at `0` plus a multiple of `e`. -/
theorem sub_counit_mem (k : K) : k - algebraMap ℤ K (Coalgebra.counit (R := ℤ) k) ∈
    Ideal.span {e} := by
  induction k using AdjoinRoot.induction_on with
  | ih q =>
  obtain ⟨r, hr⟩ := Polynomial.X_dvd_sub_C (p := q)
  rw [Ideal.mem_span_singleton']
  refine ⟨AdjoinRoot.mk _ r, ?_⟩
  rw [counit_K, counitK, AdjoinRoot.liftAlgHom_mk]
  have h := congrArg (AdjoinRoot.mk (X ^ 2 - X : ℤ[X])) hr
  rw [map_sub, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X] at h
  rw [mul_comm, ← h]
  simp [Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]

/-- The coordinate ring `ℤ[ℤ/2] ⊗ ℤ^{ℤ/2}` of `μ₂ × ℤ/2` over `ℤ`. -/
abbrev HG :=
  @TensorProduct ℤ _ (MonoidAlgebra ℤ C2) K _ _ Algebra.toModule Algebra.toModule

/-- Restriction to `μ₂ × 0`: `a ⊗ k ↦ k(0) a`, a map of Hopf algebras. -/
def restr : HG →ₐc[ℤ] MonoidAlgebra ℤ C2 :=
  (Bialgebra.TensorProduct.rid ℤ ℤ (MonoidAlgebra ℤ C2)).toBialgHom.comp
    (Bialgebra.TensorProduct.map (BialgHom.id ℤ _) (Bialgebra.counitBialgHom ℤ K))

/-- The function `e` pulled back to `μ₂ × ℤ/2`, `1 ⊗ e`. -/
abbrev eH : HG := (Algebra.TensorProduct.includeRight : K →ₐ[ℤ] HG) e

theorem restr_tmul (a : MonoidAlgebra ℤ C2) (k : K) :
    restr (a ⊗ₜ k) = Coalgebra.counit (R := ℤ) k • a := rfl

/-- The embedding `μ₂ × ℤ/2 → μ₂`, `a ↦ a ⊗ 1` (pull-back along the projection). -/
abbrev incl : MonoidAlgebra ℤ C2 →ₐ[ℤ] HG := Algebra.TensorProduct.includeLeft

theorem restr_incl (a : MonoidAlgebra ℤ C2) : restr (incl a) = a := by
  simp [restr_tmul]

theorem restr_surjective : Function.Surjective restr := fun a => ⟨incl a, restr_incl a⟩

/-- The Hopf ideal of `μ₂ × 0 ⊆ μ₂ × ℤ/2`: the kernel of restriction, `(1 ⊗ e)`. -/
def muTwoIdeal : Ideal HG := RingHom.ker (restr : HG →ₐ[ℤ] MonoidAlgebra ℤ C2)

theorem mem_muTwoIdeal {x : HG} : x ∈ muTwoIdeal ↔ restr x = 0 := RingHom.mem_ker

theorem sub_restr_mem (x : HG) : x - incl (restr x) ∈ Ideal.span {eH} := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, add_sub_add_comm]; exact Ideal.add_mem _ hx hy
  | tmul a k =>
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (sub_counit_mem k)
    rw [Ideal.mem_span_singleton']
    refine ⟨incl a * (Algebra.TensorProduct.includeRight : K →ₐ[ℤ] HG) c, ?_⟩
    rw [eH, mul_assoc, ← map_mul, hc, map_sub, AlgHom.commutes, mul_sub, restr_tmul, map_zsmul,
      Algebra.smul_def, mul_comm (algebraMap ℤ HG _)]
    simp [Algebra.TensorProduct.tmul_mul_tmul]

theorem span_le_muTwoIdeal : Ideal.span {eH} ≤ muTwoIdeal := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_muTwoIdeal,
    eH, Algebra.TensorProduct.includeRight_apply, restr_tmul, counit_K, counitK_e, zero_smul]

theorem sq_mk_sub_counit (I : Ideal (MonoidAlgebra ℤ C2)) (h2 : (2 : MonoidAlgebra ℤ C2 ⧸ I) = 0)
    (a : MonoidAlgebra ℤ C2) :
    (Ideal.Quotient.mk I (a - algebraMap ℤ _ (Coalgebra.counit (R := ℤ) a))) ^ 2 = 0 := by
  have hg2 : ∀ g : C2, g ^ 2 = 1 := by decide
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, add_sub_add_comm, map_add]
    linear_combination ha + hb + (Ideal.Quotient.mk I (a - algebraMap ℤ _
      (Coalgebra.counit (R := ℤ) a)) * Ideal.Quotient.mk I (b - algebraMap ℤ _
      (Coalgebra.counit (R := ℤ) b))) * h2
  | single g r =>
    have hs : MonoidAlgebra.single g r - algebraMap ℤ _
        (Coalgebra.counit (R := ℤ) (MonoidAlgebra.single g r)) =
        algebraMap ℤ _ r * (MonoidAlgebra.of ℤ C2 g - 1) := by
      simp only [MonoidAlgebra.counit_single, MonoidAlgebra.of_apply]
      simp [MonoidAlgebra.intCast_def, mul_sub, MonoidAlgebra.single_mul_single]
    have hg : (Ideal.Quotient.mk I (MonoidAlgebra.of ℤ C2 g)) ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, hg2, map_one, map_one]
    rw [hs, map_mul, map_sub, map_one, mul_pow]
    linear_combination (Ideal.Quotient.mk I (algebraMap ℤ _ r)) ^ 2 *
      (hg - Ideal.Quotient.mk I (MonoidAlgebra.of ℤ C2 g) * h2 + h2)

/-- On `μ₂`, every function vanishing at `1` squares into `(2)`. -/
theorem sq_mem_of_counit_eq_zero (a : MonoidAlgebra ℤ C2) (ha : Coalgebra.counit (R := ℤ) a = 0) :
    a ^ 2 ∈ Ideal.span {algebraMap ℤ (MonoidAlgebra ℤ C2) 2} := by
  set I := Ideal.span {algebraMap ℤ (MonoidAlgebra ℤ C2) 2}
  have h2 : (2 : MonoidAlgebra ℤ C2 ⧸ I) = 0 := by
    rw [← map_ofNat (Ideal.Quotient.mk I) 2, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have h := sq_mk_sub_counit I h2 a
  rw [ha, map_zero, sub_zero, ← map_pow, Ideal.Quotient.eq_zero_iff_mem] at h
  exact h

theorem restr_antipode (x : HG) :
    restr (HopfAlgebra.antipode ℤ x) = HopfAlgebra.antipode ℤ (restr x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a k =>
    rw [TensorProduct.antipode_def, TensorProduct.AlgebraTensorModule.map_tmul,
      restr_tmul, restr_tmul, HopfAlgebra.counit_antipode, map_smul]

/-- The Frobenius kernel ideal at `p = 2`, `m = 1`, plus `(2)`. -/
abbrev frobTwo : Ideal HG :=
  HopfAlgebra.frobeniusKernelIdeal 2 1 ℤ HG ⊔ Ideal.span {algebraMap ℤ HG 2}

theorem muTwo_congr : muTwoIdeal ⊔ Ideal.span {algebraMap ℤ HG 2} = frobTwo := by
  have hE : Ideal.span {eH} ≤
      HopfAlgebra.frobeniusKernelIdeal 2 1 ℤ HG := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    refine Ideal.subset_span ⟨eH, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, eH, Algebra.TensorProduct.includeRight_apply,
        TensorProduct.counit_tmul, counit_K, counitK_e, zero_smul]
    · show eH ^ 2 = eH
      rw [eH, ← map_pow, sq e, e_mul_e]
  refine le_antisymm (sup_le_sup_right (fun x hx => hE ?_) _) (sup_le ?_ le_sup_right)
  · simpa [(mem_muTwoIdeal).1 hx] using sub_restr_mem x
  · rw [HopfAlgebra.frobeniusKernelIdeal, Ideal.span_le]
    rintro _ ⟨y, hy, rfl⟩
    have hr : Coalgebra.counit (R := ℤ) (restr y) = 0 := by
      rw [CoalgHomClass.counit_comp_apply restr y]; exact hy
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (sq_mem_of_counit_eq_zero _ hr)
    have hsq : y ^ 2 = (y - incl (restr y)) * (y + incl (restr y)) +
        incl c * algebraMap ℤ HG 2 := by
      rw [← AlgHom.commutes incl, ← map_mul, hc, map_pow]
      ring
    show y ^ 2 ∈ _
    rw [hsq]
    refine Ideal.add_mem _ (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right ?_)
    · exact span_le_muTwoIdeal (Ideal.mul_mem_right _ _ (sub_restr_mem y))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

/-- `ℤ[μ₂ × ℤ/2] / (1 ⊗ e) ≅ ℤ[μ₂]`. -/
def quotEquiv : (HG ⧸ muTwoIdeal) ≃ₐ[ℤ] MonoidAlgebra ℤ C2 :=
  Ideal.quotientKerAlgEquivOfSurjective (f := (restr : HG →ₐ[ℤ] MonoidAlgebra ℤ C2))
    restr_surjective

theorem mk_eq_symm (x : HG) :
    Ideal.Quotient.mkₐ ℤ muTwoIdeal x = quotEquiv.symm (restr x) := by
  rw [AlgEquiv.eq_symm_apply]; rfl

end HopfAlgebra.MuTwoZTwo

namespace HopfAlgebra
open MuTwoZTwo

/-- **Model** (`p = 2`, `m = 1`, `g = 1`, ordinary: `Ha = 1`, `ε = 0`, so `p^ε = 1`,
`p^{1-ε} = 2`): in `E[2] = μ₂ × ℤ/2` (the `2`-torsion of an ordinary elliptic curve whose
`2`-torsion splits into its connected and étale parts; killed by `p^m = 2`, rank `4 = p^{2mg}`)
the subgroup `μ₂ × 0 = Spec ℤ[μ₂]` is the level-`1` weak canonical subgroup, the lift of `ker F`. -/
theorem muTwoInMuTwoZTwo_weak :
    IsWeakCanonicalSubgroup 2 1 (1 : ℤ) 1 2 muTwoIdeal where
  mul_eq := by norm_num
  p_mem_nonZeroDivisors := mem_nonZeroDivisors_of_ne_zero (by norm_num)
  lt_half := ⟨2, by rw [mem_nonunits_iff, Int.isUnit_iff]; omega, by ring⟩
  hasse_dvd := Ideal.subset_span (by simp)
  counit_eq_zero x hx := by
    rw [← CoalgHomClass.counit_comp_apply restr x, (mem_muTwoIdeal).1 hx, map_zero]
  comul_mem x hx := by
    have hmk : (Ideal.Quotient.mkₐ ℤ muTwoIdeal).toLinearMap =
        quotEquiv.symm.toLinearMap ∘ₗ restr.toCoalgHom.toLinearMap :=
      LinearMap.ext fun y => mk_eq_symm y
    rw [hmk, TensorProduct.map_comp, LinearMap.comp_apply]
    rw [show TensorProduct.map restr.toCoalgHom.toLinearMap restr.toCoalgHom.toLinearMap
        (Coalgebra.comul x) = Coalgebra.comul (R := ℤ) (restr x) from
        CoalgHomClass.map_comp_comul_apply restr x,
      (mem_muTwoIdeal).1 hx, map_zero, map_zero]
  antipode_mem x hx := by
    rw [mem_muTwoIdeal, restr_antipode, (mem_muTwoIdeal).1 hx, map_zero]
  flat := Module.Flat.of_linearEquiv quotEquiv.toLinearEquiv
  congr := muTwo_congr

/-- Example: `μ₂ × 0 ⊆ μ₂ × ℤ/2 = E[2]` is moreover the (strong) canonical subgroup of level `1`
(`Ha = 1`), and it is `ker F` modulo `p` (the `congr` field). -/
theorem muTwoInMuTwoZTwo_strong :
    IsCanonicalSubgroup 2 1 (1 : ℤ) 1 2 muTwoIdeal :=
  ⟨muTwoInMuTwoZTwo_weak, Ideal.subset_span (by simp)⟩
end HopfAlgebra

namespace AddSubgroup

/-- The `n`-torsion of the circle `ℝ/ℤ` has exactly `n` points. -/
theorem card_torsionBy_addCircle (n : ℕ) (hn : 0 < n) :
    Nat.card (AddSubgroup.torsionBy (AddCircle (1 : ℝ)) n) = n := by
  have hsub : AddSubgroup.zmultiples (((1 : ℝ) / n : ℝ) : AddCircle (1 : ℝ)) ≤
      AddSubgroup.torsionBy (AddCircle (1 : ℝ)) n := by
    rw [AddSubgroup.zmultiples_le]
    show (n : ℤ) • (((1 : ℝ) / n : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [natCast_zsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero, AddCircle.addOrderOf_period_div hn]
  have hle : {x : AddCircle (1 : ℝ) | n • x = 0}.encard ≤ n :=
    AddCircle.card_torsion_le_of_isSMulRegular 1 n hn.ne'
      (fun a b h => by simpa [hn.ne'] using h)
  have hset : (AddSubgroup.torsionBy (AddCircle (1 : ℝ)) n : Set (AddCircle (1 : ℝ))) =
      {x | n • x = 0} := by
    ext x; simp [natCast_zsmul]
  have hfin : (AddSubgroup.torsionBy (AddCircle (1 : ℝ)) n : Set (AddCircle (1 : ℝ))).Finite := by
    rw [hset]; exact Set.finite_of_encard_le_coe hle
  have hcard_le : Nat.card (AddSubgroup.torsionBy (AddCircle (1 : ℝ)) n) ≤ n := by
    have h := hfin.cast_ncard_eq
    rw [hset] at h
    rw [← h] at hle
    have : Nat.card (AddSubgroup.torsionBy (AddCircle (1 : ℝ)) n) =
        (AddSubgroup.torsionBy (AddCircle (1 : ℝ)) n : Set (AddCircle (1 : ℝ))).ncard :=
      Nat.card_coe_set_eq _
    rw [this, hset]; exact_mod_cast hle
  have : Finite (AddSubgroup.torsionBy (AddCircle (1 : ℝ)) n) := hfin.to_subtype
  refine le_antisymm hcard_le ?_
  have h1 := AddSubgroup.card_le_of_le hsub
  rwa [Nat.card_zmultiples, AddCircle.addOrderOf_period_div hn] at h1

/-- The canonical tower of `E(ℂ) ≅ (ℝ/ℤ)²` (`g = 1`): `H_m = (ℝ/ℤ)[p^m] × 0`, the `p^m`-torsion
of the first factor. -/
def circleTower (p : ℕ) (m : ℕ) : AddSubgroup (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
  (AddSubgroup.torsionBy (AddCircle (1 : ℝ)) ((p : ℤ) ^ m)).prod ⊥

theorem mem_circleTower {p m : ℕ} {x : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)} :
    x ∈ circleTower p m ↔ ((p : ℤ) ^ m) • x.1 = 0 ∧ x.2 = 0 := by
  simp [circleTower, AddSubgroup.mem_prod]

/-- The first-factor tower of `(ℝ/ℤ)²` is a `Γ₀(p^∞)`-structure with `g = 1`, for `p` prime. -/
theorem isGammaZeroTower_circleTower (p : ℕ) [Fact p.Prime] :
    IsGammaZeroTower p (circleTower p) where
  le_torsionBy m x hx := by
    rw [mem_circleTower] at hx
    simp [Prod.smul_fst, Prod.smul_snd, Prod.ext_iff, hx.1, hx.2]
  inf_torsionBy m := by
    ext x
    simp only [AddSubgroup.mem_inf, mem_circleTower, AddSubgroup.torsionBy,
      Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff]
    constructor
    · rintro ⟨⟨-, h2⟩, h⟩
      exact ⟨by simpa using congrArg Prod.fst h, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, h2⟩, ?_⟩
      · rw [pow_succ, mul_comm, mul_zsmul, h1, zsmul_zero]
      · simp [Prod.ext_iff, h1, h2]
  card_eq m := by
    have e : circleTower p m ≃ AddSubgroup.torsionBy (AddCircle (1 : ℝ)) ((p : ℤ) ^ m) :=
      { toFun x := ⟨x.1.1, ((mem_circleTower).1 x.2).1⟩
        invFun y := ⟨(y.1, 0), (mem_circleTower).2 ⟨y.2, rfl⟩⟩
        left_inv x := by
          ext
          · rfl
          · exact (((mem_circleTower).1 x.2).2).symm
        right_inv y := rfl }
    rw [Nat.card_congr e, ← Nat.cast_pow]
    exact card_torsionBy_addCircle _ (pow_pos (Fact.out : p.Prime).pos m)

/-- **Model.** A `Γ₀(2^∞)`-tower of an elliptic curve `E/ℂ`, `E(ℂ) ≅ (ℝ/ℤ)²`,
`p = 2`, `g = 1`: `H_m = E[2^m] ∩ (ℝ/ℤ × 0) ≅ ℤ/2^m`. -/
theorem isGammaZeroTower_circleTower_two : IsGammaZeroTower 2 (circleTower 2) :=
  isGammaZeroTower_circleTower 2

end AddSubgroup

