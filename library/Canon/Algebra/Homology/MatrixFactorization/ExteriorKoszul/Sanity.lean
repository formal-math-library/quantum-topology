import Canon.Algebra.Homology.MatrixFactorization.ExteriorKoszul
import Canon.Algebra.Homology.MatrixFactorization.KoszulFactorization
import Mathlib.CategoryTheory.Iso

namespace Duplex

universe v u

open CategoryTheory CliffordAlgebra

section EvenOddPart

variable (R : Type u) [CommRing R] (N : Type v) [AddCommGroup N] [Module R N]

/-- The unit of `ΛN` is even. -/
theorem one_mem_evenOddPart_zero :
    (1 : ExteriorAlgebra R N) ∈ ExteriorAlgebra.evenOddPart R N 0 :=
  SetLike.one_mem_graded (evenOdd (0 : QuadraticForm R N))

/-- The vectors of `N` are odd elements of `ΛN`. -/
theorem ι_mem_evenOddPart_one (n : N) :
    ι (0 : QuadraticForm R N) n ∈ ExteriorAlgebra.evenOddPart R N 1 :=
  ι_mem_evenOdd_one _ n

/-- The product of two vectors of `N` is an even element of `ΛN`. -/
theorem ι_mul_ι_mem_evenOddPart_zero (n₁ n₂ : N) :
    ι (0 : QuadraticForm R N) n₁ * ι (0 : QuadraticForm R N) n₂ ∈
      ExteriorAlgebra.evenOddPart R N 0 :=
  ι_mul_ι_mem_evenOdd_zero _ n₁ n₂

/-- `ΛN` is the direct sum of its even and its odd part. -/
theorem isCompl_evenOddPart :
    IsCompl (ExteriorAlgebra.evenOddPart R N 0) (ExteriorAlgebra.evenOddPart R N 1) :=
  evenOdd_isCompl _

end EvenOddPart

section Values

variable {R : Type u} [CommRing R] {N : Type v} [AddCommGroup N] [Module R N]
  (α : R →ₗ[R] N) (β : Module.Dual R N)

/-- The unit of `ΛN` is an element of `M⁰ = Λ^even N`. -/
theorem exists_exteriorKoszulFactorization_X₀_eq_one :
    ∃ x : (exteriorKoszulFactorization α β).X₀,
      (ExteriorAlgebra.evenOddPart R N 0).subtype x = 1 :=
  ⟨⟨1, one_mem_evenOddPart_zero R N⟩, rfl⟩

/-- Every vector of `N` is an element of `M¹ = Λ^odd N`. -/
theorem exists_exteriorKoszulFactorization_X₁_eq_ι (n : N) :
    ∃ y : (exteriorKoszulFactorization α β).X₁,
      (ExteriorAlgebra.evenOddPart R N 1).subtype y = ι (0 : QuadraticForm R N) n :=
  ⟨⟨_, ι_mem_evenOddPart_one R N n⟩, rfl⟩

/-- In degree `0`: the map `M⁰ → M¹` of `{α, β}` sends `1` to `α(1)`. -/
theorem exteriorKoszulFactorization_d₀_of_eq_one (x : (exteriorKoszulFactorization α β).X₀)
    (hx : (ExteriorAlgebra.evenOddPart R N 0).subtype x = 1) :
    (ExteriorAlgebra.evenOddPart R N 1).subtype ((exteriorKoszulFactorization α β).d₀ x) =
      ι (0 : QuadraticForm R N) (α 1) := by
  change (LinearMap.mulLeft R (ι (0 : QuadraticForm R N) (α 1)) + contractLeft β :
    ExteriorAlgebra R N →ₗ[R] ExteriorAlgebra R N)
      ((ExteriorAlgebra.evenOddPart R N 0).subtype x) = _
  rw [hx, LinearMap.add_apply, LinearMap.mulLeft_apply, mul_one, contractLeft_one, add_zero]

/-- In degree `1`: the map `M¹ → M⁰` of `{α, β}` sends a vector `n` to `α(1) ∧ n + β(n)`. -/
theorem exteriorKoszulFactorization_d₁_of_eq_ι (n : N)
    (y : (exteriorKoszulFactorization α β).X₁)
    (hy : (ExteriorAlgebra.evenOddPart R N 1).subtype y = ι (0 : QuadraticForm R N) n) :
    (ExteriorAlgebra.evenOddPart R N 0).subtype ((exteriorKoszulFactorization α β).d₁ y) =
      ι (0 : QuadraticForm R N) (α 1) * ι (0 : QuadraticForm R N) n +
        algebraMap R (ExteriorAlgebra R N) (β n) := by
  change (LinearMap.mulLeft R (ι (0 : QuadraticForm R N) (α 1)) + contractLeft β :
    ExteriorAlgebra R N →ₗ[R] ExteriorAlgebra R N)
      ((ExteriorAlgebra.evenOddPart R N 1).subtype y) = _
  rw [hy, LinearMap.add_apply, LinearMap.mulLeft_apply, contractLeft_ι]

/-- In degree `2`: the map `M⁰ → M¹` of `{α, β}` sends `n₁ ∧ n₂` to
`α(1) ∧ n₁ ∧ n₂ + β(n₁) n₂ - β(n₂) n₁`. -/
theorem exteriorKoszulFactorization_d₀_of_eq_ι_mul_ι (n₁ n₂ : N)
    (x : (exteriorKoszulFactorization α β).X₀)
    (hx : (ExteriorAlgebra.evenOddPart R N 0).subtype x =
      ι (0 : QuadraticForm R N) n₁ * ι (0 : QuadraticForm R N) n₂) :
    (ExteriorAlgebra.evenOddPart R N 1).subtype ((exteriorKoszulFactorization α β).d₀ x) =
      ι (0 : QuadraticForm R N) (α 1) * (ι (0 : QuadraticForm R N) n₁ *
        ι (0 : QuadraticForm R N) n₂) + (β n₁ • ι (0 : QuadraticForm R N) n₂ -
          β n₂ • ι (0 : QuadraticForm R N) n₁) := by
  change (LinearMap.mulLeft R (ι (0 : QuadraticForm R N) (α 1)) + contractLeft β :
    ExteriorAlgebra R N →ₗ[R] ExteriorAlgebra R N)
      ((ExteriorAlgebra.evenOddPart R N 0).subtype x) = _
  rw [hx, LinearMap.add_apply, LinearMap.mulLeft_apply, contractLeft_ι_mul, contractLeft_ι,
    ← Algebra.commutes, ← Algebra.smul_def]

/-- Both composites of the two maps of `{α, β}` are multiplication by `β(α(1))`. -/
theorem exteriorKoszulFactorization_d_d_apply (x : (exteriorKoszulFactorization α β).X₀)
    (y : (exteriorKoszulFactorization α β).X₁) :
    (exteriorKoszulFactorization α β).d₁ ((exteriorKoszulFactorization α β).d₀ x) =
        β (α 1) • x ∧
      (exteriorKoszulFactorization α β).d₀ ((exteriorKoszulFactorization α β).d₁ y) =
        β (α 1) • y :=
  ⟨LinearMap.congr_fun (exteriorKoszulFactorization α β).d₁_comp_d₀ x,
    LinearMap.congr_fun (exteriorKoszulFactorization α β).d₀_comp_d₁ y⟩

/-- `{α, β}` is a 2-complex exactly when `α` and `β` are orthogonal, `β α = 0`. -/
theorem exteriorKoszulFactorization_d₁_comp_d₀_eq_zero_iff :
    (exteriorKoszulFactorization α β).d₁ ∘ₗ (exteriorKoszulFactorization α β).d₀ = 0 ↔
      β (α 1) = 0 := by
  refine ⟨fun h => ?_, fun h => LinearMap.ext fun x => ?_⟩
  · obtain ⟨x, hx⟩ := exists_exteriorKoszulFactorization_X₀_eq_one α β
    have h1 : β (α 1) • (ExteriorAlgebra.evenOddPart R N 0).subtype x = 0 :=
      congrArg (ExteriorAlgebra.evenOddPart R N 0).subtype
        (((exteriorKoszulFactorization_d_d_apply α β x
          ((exteriorKoszulFactorization α β).d₀ x)).1).symm.trans (LinearMap.congr_fun h x))
    rw [hx, ← Algebra.algebraMap_eq_smul_one] at h1
    exact (ExteriorAlgebra.algebraMap_inj N _ _).1 (h1.trans (map_zero _).symm)
  · exact ((exteriorKoszulFactorization_d_d_apply α β x
      ((exteriorKoszulFactorization α β).d₀ x)).1).trans
        ((congrArg (· • x) h).trans (zero_smul R x))

/-- With `α = 0` and `β = 0` both maps of `{α, β}` are zero. -/
theorem exteriorKoszulFactorization_zero :
    (exteriorKoszulFactorization (0 : R →ₗ[R] N) 0).d₀ = 0 ∧
      (exteriorKoszulFactorization (0 : R →ₗ[R] N) 0).d₁ = 0 := by
  refine ⟨LinearMap.ext fun x => Subtype.ext ?_, LinearMap.ext fun x => Subtype.ext ?_⟩ <;>
  · change (LinearMap.mulLeft R (ι (0 : QuadraticForm R N) ((0 : R →ₗ[R] N) 1)) +
      contractLeft (0 : Module.Dual R N) : ExteriorAlgebra R N →ₗ[R] ExteriorAlgebra R N) _ = 0
    simp

end Values

section RankOne

variable {R : Type u} [CommRing R]

/-- In `Λ(R)` the product of two vectors vanishes. -/
theorem ι_mul_ι_eq_zero_of_self (x y : R) :
    ι (0 : QuadraticForm R R) x * ι (0 : QuadraticForm R R) y = 0 := by
  have h : ∀ z : R, ι (0 : QuadraticForm R R) z = z • ι (0 : QuadraticForm R R) 1 := fun z => by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [h x, h y, smul_mul_smul_comm, ι_sq_scalar, zero_apply, map_zero, smul_zero]

/-- Every even element of `Λ(R)` is a scalar: `Λ^even R = R`. -/
theorem exists_algebraMap_eq_of_mem_evenOddPart_zero (x : ExteriorAlgebra R R)
    (hx : x ∈ ExteriorAlgebra.evenOddPart R R 0) :
    ∃ r : R, algebraMap R (ExteriorAlgebra R R) r = x := by
  induction x, hx using evenOdd_induction with
  | range_ι_pow v hv =>
    change v ∈ LinearMap.range (ι (0 : QuadraticForm R R)) ^ 0 at hv
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp (by rwa [pow_zero] at hv)
    exact ⟨r, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := hy
    exact ⟨r + t, map_add _ r t⟩
  | ι_mul_ι_mul m₁ m₂ x _ _ =>
    exact ⟨0, by rw [ι_mul_ι_eq_zero_of_self, zero_mul, map_zero]⟩

/-- Every odd element of `Λ(R)` is a vector: `Λ^odd R = R`. -/
theorem exists_ι_eq_of_mem_evenOddPart_one (x : ExteriorAlgebra R R)
    (hx : x ∈ ExteriorAlgebra.evenOddPart R R 1) :
    ∃ r : R, ι (0 : QuadraticForm R R) r = x := by
  induction x, hx using evenOdd_induction with
  | range_ι_pow v hv =>
    change v ∈ LinearMap.range (ι (0 : QuadraticForm R R)) ^ 1 at hv
    obtain ⟨r, rfl⟩ := LinearMap.mem_range.mp (by rwa [pow_one] at hv)
    exact ⟨r, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := hy
    exact ⟨r + t, map_add _ r t⟩
  | ι_mul_ι_mul m₁ m₂ x _ _ =>
    exact ⟨0, by rw [ι_mul_ι_eq_zero_of_self, zero_mul, map_zero]⟩

/-- For `N = R`, `α = 0` and `β = id` the map `M⁰ → M¹` of `{α, β}` is zero: contraction kills
the scalars. (The map `M¹ → M⁰` is not zero, it sends the vector `1` to the scalar `1`.) -/
theorem exteriorKoszulFactorization_zero_id_d₀ :
    (exteriorKoszulFactorization (0 : R →ₗ[R] R) LinearMap.id).d₀ = 0 := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_mem_evenOddPart_zero x.1 x.2
  change (LinearMap.mulLeft R (ι (0 : QuadraticForm R R) ((0 : R →ₗ[R] R) 1)) +
    contractLeft (LinearMap.id : Module.Dual R R) :
      ExteriorAlgebra R R →ₗ[R] ExteriorAlgebra R R) x.1 = 0
  rw [← hr, LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply, map_zero, zero_mul,
    contractLeft_algebraMap, add_zero]

/-- A homomorphism of duplexes with bijective components is an isomorphism. -/
theorem nonempty_iso_of_bijective {w : R} {M N : Duplex.{u} R w} (f : M ⟶ N)
    (h₀ : Function.Bijective f.f₀) (h₁ : Function.Bijective f.f₁) : Nonempty (M ≅ N) := by
  let e₀ : M.X₀ ≃ₗ[R] N.X₀ := LinearEquiv.ofBijective f.f₀ h₀
  let e₁ : M.X₁ ≃ₗ[R] N.X₁ := LinearEquiv.ofBijective f.f₁ h₁
  have c₀ : ∀ x, e₁.symm (N.d₀ x) = M.d₀ (e₀.symm x) := fun x =>
    e₁.injective ((e₁.apply_symm_apply _).trans ((congrArg N.d₀ (e₀.apply_symm_apply x)).symm.trans
      (LinearMap.congr_fun f.comm₀ (e₀.symm x)).symm))
  have c₁ : ∀ y, e₀.symm (N.d₁ y) = M.d₁ (e₁.symm y) := fun y =>
    e₀.injective ((e₀.apply_symm_apply _).trans ((congrArg N.d₁ (e₁.apply_symm_apply y)).symm.trans
      (LinearMap.congr_fun f.comm₁ (e₁.symm y)).symm))
  exact ⟨{  hom := f
            inv := ⟨e₀.symm.toLinearMap, e₁.symm.toLinearMap, LinearMap.ext c₀, LinearMap.ext c₁⟩
            hom_inv_id := Hom.ext (LinearMap.ext e₀.symm_apply_apply)
              (LinearMap.ext e₁.symm_apply_apply)
            inv_hom_id := Hom.ext (LinearMap.ext e₀.apply_symm_apply)
              (LinearMap.ext e₁.apply_symm_apply) }⟩

/-- The source's comparison for `m = 1`: with `N = R`, `α = (a)` and `β = (b)`, the factorization
`{α, β}` is isomorphic to `{a, b} = (R --a--> R --b--> R)`. -/
theorem nonempty_exteriorKoszulFactorization_iso_rankOne (a b : R) :
    Nonempty (exteriorKoszulFactorization (LinearMap.toSpanSingleton R R a) (b • LinearMap.id) ≅
      rankOne a b (by simp [mul_comm])) := by
  let g₀ : R →ₗ[R] ExteriorAlgebra.evenOddPart R R 0 :=
    (Algebra.linearMap R (ExteriorAlgebra R R)).codRestrict _ fun r =>
      one_le_evenOdd_zero _ (Submodule.algebraMap_mem r)
  let g₁ : R →ₗ[R] ExteriorAlgebra.evenOddPart R R 1 :=
    (ι (0 : QuadraticForm R R)).codRestrict _ fun r => ι_mem_evenOdd_one _ r
  have bij₀ : Function.Bijective g₀ :=
    ⟨fun r t h => (ExteriorAlgebra.algebraMap_inj R r t).1 (congrArg Subtype.val h), fun x => by
      obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_mem_evenOddPart_zero x.1 x.2
      exact ⟨r, Subtype.ext hr⟩⟩
  have bij₁ : Function.Bijective g₁ :=
    ⟨fun r t h => (ExteriorAlgebra.ι_inj R r t).1 (congrArg Subtype.val h), fun x => by
      obtain ⟨r, hr⟩ := exists_ι_eq_of_mem_evenOddPart_one x.1 x.2
      exact ⟨r, Subtype.ext hr⟩⟩
  have c₀ (r : R) : ι (0 : QuadraticForm R R) (a * r) =
      (LinearMap.mulLeft R (ι (0 : QuadraticForm R R) (LinearMap.toSpanSingleton R R a 1)) +
        contractLeft (b • LinearMap.id : Module.Dual R R) :
          ExteriorAlgebra R R →ₗ[R] ExteriorAlgebra R R) (algebraMap R _ r) := by
    rw [LinearMap.add_apply, LinearMap.mulLeft_apply, contractLeft_algebraMap, add_zero,
      ← Algebra.commutes, ← Algebra.smul_def, ← map_smul, LinearMap.toSpanSingleton_apply, one_smul,
      smul_eq_mul, mul_comm]
  have c₁ (r : R) : algebraMap R (ExteriorAlgebra R R) (b * r) =
      (LinearMap.mulLeft R (ι (0 : QuadraticForm R R) (LinearMap.toSpanSingleton R R a 1)) +
        contractLeft (b • LinearMap.id : Module.Dual R R) :
          ExteriorAlgebra R R →ₗ[R] ExteriorAlgebra R R) (ι (0 : QuadraticForm R R) r) := by
    rw [LinearMap.add_apply, LinearMap.mulLeft_apply, contractLeft_ι, ι_mul_ι_eq_zero_of_self,
      zero_add, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  obtain ⟨e⟩ := nonempty_iso_of_bijective (M := rankOne a b (by simp [mul_comm]))
    (N := exteriorKoszulFactorization (LinearMap.toSpanSingleton R R a) (b • LinearMap.id))
    ⟨g₀, g₁, LinearMap.ext fun r => Subtype.ext (c₀ r), LinearMap.ext fun r => Subtype.ext (c₁ r)⟩
    bij₀ bij₁
  exact ⟨e.symm⟩

/-- Over `ℤ`, with `N = ℤ`, `α = 2` and `β = 3`, the factorization `{α, β}` has potential `6` and
is not a 2-complex. -/
theorem exteriorKoszulFactorization_int_d₁_comp_d₀_ne_zero :
    (exteriorKoszulFactorization (LinearMap.toSpanSingleton ℤ ℤ 2) ((3 : ℤ) • LinearMap.id)).d₁ ∘ₗ
      (exteriorKoszulFactorization (LinearMap.toSpanSingleton ℤ ℤ 2) ((3 : ℤ) • LinearMap.id)).d₀ ≠
        0 := fun h =>
  absurd ((exteriorKoszulFactorization_d₁_comp_d₀_eq_zero_iff _ _).1 h) (by decide)

end RankOne

end Duplex
