/-
The Euler characteristic of an associated bundle of determinant one on a two-chart curve.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.ChartLattice
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.Coordinates
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.FunctionField

/-!
# The Euler characteristic of a bundle with trivial determinant

For a torsor on a two-chart curve over an algebraically closed field and a representation of
determinant one, such as the adjoint representation of a connected reductive group, the Čech
complex of the associated bundle has Euler characteristic `n (1 - g)`, where `g` is the dimension
of the cokernel of that of the structure sheaf.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.genus_eq_finrank_quotient`.
* `ClassicalLanglands.BunG.TwoChartTorsor.finrank_sections_sub_finrank_quotient`.
-/

open scoped TensorProduct
open Function CurveField AlgebraicSet
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (AffineTorsor)

universe u

/-- The cokernel of two maps, carried by an injection to a larger space. -/
theorem LinearMap.finrank_quotient_range_sup {k M M₀ M₁ V : Type*} [Field k] [AddCommGroup M]
    [Module k M] [AddCommGroup M₀] [Module k M₀] [AddCommGroup M₁] [Module k M₁] [AddCommGroup V]
    [Module k V] (g : M →ₗ[k] V) (hg : Function.Injective g) (a : M₀ →ₗ[k] M) (b : M₁ →ₗ[k] M) :
    Module.finrank k (LinearMap.range g ⧸
        (LinearMap.range (g ∘ₗ a) ⊔ LinearMap.range (g ∘ₗ b)).comap (LinearMap.range g).subtype) =
      Module.finrank k (M ⧸ (LinearMap.range a ⊔ LinearMap.range b)) := by
  refine (Submodule.Quotient.equiv _ _ (LinearEquiv.ofInjective g hg) ?_).finrank_eq.symm
  ext ⟨_, x, rfl⟩
  rw [Submodule.mem_map_equiv, Submodule.mem_comap, LinearMap.range_comp a g,
    LinearMap.range_comp b g, ← Submodule.map_sup, Submodule.coe_subtype]
  have hx : (LinearEquiv.ofInjective g hg).symm ⟨g x, LinearMap.mem_range_self g x⟩ = x :=
    (LinearEquiv.ofInjective g hg).symm_apply_apply x
  rw [hx]
  exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, he⟩ => hg he ▸ hy⟩

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] [IsAlgClosed k] (C : TwoChartCurve k) (K : Type u) [Field K]
  [Algebra k K] [Algebra C.A K] [IsScalarTower k C.A K] [IsFractionRing C.A K]
  [IsCurveField k K]

omit [IsAlgClosed k] [IsCurveField k K] in
/-- The coordinate is not zero. -/
theorem coordField_ne_zero : C.coordField K ≠ 0 := fun h =>
  C.transcendental_coordField K (h.symm ▸ isAlgebraic_zero)

/-- A function on the overlap is regular away from the poles of `t` after a power of `t`. -/
theorem exists_isRegularAway_pow_mul₀ (a : C.A) :
    ∃ N : ℕ, IsRegularAway k (C.coordField K) (C.coordField K ^ N * algebraMap C.A K a) := by
  obtain ⟨N, b, hb⟩ := C.exists_pow₀ a
  refine ⟨N, (C.mem_range_iff₀ K _).1 ⟨b, ?_⟩⟩
  change algebraMap C.A K (C.i₀ b) = _
  rw [show C.i₀ b = C.i₀ C.t ^ N * a from hb, map_mul, map_pow]

/-- A function on the overlap is regular away from the zeros of `t` after a power of `t⁻¹`. -/
theorem exists_isRegularAway_pow_mul₁ (a : C.A) :
    ∃ N : ℕ,
      IsRegularAway k (C.coordField K)⁻¹ ((C.coordField K)⁻¹ ^ N * algebraMap C.A K a) := by
  obtain ⟨N, b, hb⟩ := C.exists_pow₁ a
  refine ⟨N, (C.mem_range_iff₁ K _).1 ⟨b, ?_⟩⟩
  change algebraMap C.A K (C.i₁ b) = _
  rw [C.coordField_inv, show C.i₁ b = C.i₁ C.s ^ N * a from hb, map_mul, map_pow]

omit [IsAlgClosed k] [IsCurveField k K] in
/-- The structure sheaf on a chart is unimodular. -/
theorem isUnimodular_range {t : K} {B : Type u} [AddCommGroup B] [Module k B] (l : B →ₗ[k] K)
    (hl : ∀ z, z ∈ LinearMap.range l ↔ IsRegularAway k t z) :
    IsUnimodular t (AlternatingMap.ofSubsingleton K K K (0 : Fin 1) LinearMap.id)
      (LinearMap.range l) where
  smul_mem f hf w hw := (hl _).2 fun x hx => mul_mem (hf x hx) ((hl w).1 hw x hx)
  volume_mem v hv := (hl _).1 (hv 0)
  exists_sum := ⟨1, fun _ => 1, fun _ _ => 1, fun _ x _ => one_mem x.ring,
    fun _ _ => (hl _).2 fun x _ => one_mem x.ring, by simp⟩

/-- The genus of the function field is the cokernel of the Čech map of the structure sheaf. -/
theorem genus_eq_finrank_quotient :
    genus k K = Module.finrank k
      (C.A ⧸ (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)) := by
  let l : C.A →ₗ[k] K := (IsScalarTower.toAlgHom k C.A K).toLinearMap
  have hl : Function.Injective l := IsFractionRing.injective C.A K
  have h₀ : ∀ z, z ∈ LinearMap.range (l ∘ₗ C.i₀.toLinearMap) ↔
      IsRegularAway k (C.coordField K) z := fun z => C.mem_range_iff₀ K z
  have h₁ : ∀ z, z ∈ LinearMap.range (l ∘ₗ C.i₁.toLinearMap) ↔
      IsRegularAway k (C.coordField K)⁻¹ z := fun z => C.mem_range_iff₁ K z
  have h := finrank_inf_sub_finrank_quotient (Module.finrank_self K)
    (C.transcendental_coordField K) (E := LinearMap.range l)
    (isUnimodular_range K _ h₀) (isUnimodular_range K _ h₁) (fun e => ⟨?_, ?_⟩)
    (fun e => ⟨?_, ?_⟩)
  rotate_left
  · rintro ⟨a, rfl⟩
    obtain ⟨N, hN⟩ := C.exists_isRegularAway_pow_mul₀ K a
    exact ⟨N, (h₀ _).2 hN⟩
  · rintro ⟨N, b, hb⟩
    refine ⟨C.i₁ C.s ^ N * C.i₀ b, ?_⟩
    change algebraMap C.A K (C.i₁ C.s ^ N * C.i₀ b) = e
    rw [map_mul, map_pow, ← C.coordField_inv,
      show algebraMap C.A K (C.i₀ b) = C.coordField K ^ N • e from hb, smul_eq_mul, ← mul_assoc,
      ← mul_pow, inv_mul_cancel₀ (C.coordField_ne_zero K), one_pow, one_mul]
  · rintro ⟨a, rfl⟩
    obtain ⟨N, hN⟩ := C.exists_isRegularAway_pow_mul₁ K a
    exact ⟨N, (h₁ _).2 hN⟩
  · rintro ⟨N, b, hb⟩
    refine ⟨C.i₀ C.t ^ N * C.i₁ b, ?_⟩
    change algebraMap C.A K (C.i₀ C.t ^ N * C.i₁ b) = e
    rw [map_mul, map_pow,
      show algebraMap C.A K (C.i₁ b) = (C.coordField K)⁻¹ ^ N • e from hb, smul_eq_mul,
      ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (C.coordField_ne_zero K), one_pow, one_mul]
  have hinf : LinearMap.range (l ∘ₗ C.i₀.toLinearMap) ⊓ LinearMap.range (l ∘ₗ C.i₁.toLinearMap) =
      H0 (regular : Place k K → Submodule k K) := by
    ext z
    rw [Submodule.mem_inf, h₀, h₁, mem_H0]
    exact ⟨fun h x => (x.ring.mem_or_inv_mem _).elim (h.1 x) (h.2 x),
      fun h => ⟨fun x _ => h x, fun x _ => h x⟩⟩
  rw [hinf, finrank_H0_regular, LinearMap.finrank_quotient_range_sup l hl] at h
  push_cast at h
  omega

end ClassicalLanglands.Picard.TwoChartCurve

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : TwoChartCurve k} (T : TwoChartTorsor H C k) {n : ℕ} {c : Fin n → Fin n → H}

/-- **The Euler characteristic of a bundle of determinant one on a two-chart curve.** -/
theorem finrank_sections_sub_finrank_quotient (hc : FDComod.IsComatrix (k := k) c)
    (hdet : (Matrix.of c).det = 1) :
    (Module.finrank k (T.sections c 0) : ℤ) -
        Module.finrank k (T.P.rows c ⧸ LinearMap.range (T.cech c 0)) =
      n * (1 - Module.finrank k
        (C.A ⧸ (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)) : ℤ) := by
  let K := FractionRing C.A
  have := C.isCurveField K
  rw [← C.genus_eq_finrank_quotient K]
  let lid := Algebra.TensorProduct.lid k C.A
  let ψ : k ⊗[k] C.A →ₐ[k] K := (IsScalarTower.toAlgHom k C.A K).comp lid.toAlgHom
  have hψ : Function.Injective ψ := (IsFractionRing.injective C.A K).comp lid.injective
  have hψ₀ : ∀ b, ψ ((C.res₀ k).restrictScalars k b) =
      algebraMap C.A K (C.i₀ (Algebra.TensorProduct.lid k C.A₀ b)) := fun b ↦ by
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r a => simp [ψ, lid, Algebra.smul_def]
  have hψ₁ : ∀ b, ψ ((C.res₁ k).restrictScalars k b) =
      algebraMap C.A K (C.i₁ (Algebra.TensorProduct.lid k C.A₁ b)) := fun b ↦ by
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r a => simp [ψ, lid, Algebra.smul_def]
  have hreg₀ : ∀ z, z ∈ Set.range (fun b ↦ ψ ((C.res₀ k).restrictScalars k b)) ↔
      IsRegularAway k (C.coordField K) z := fun z ↦ by
    simp_rw [hψ₀]
    rw [← C.mem_range_iff₀ K, Set.mem_range, Set.mem_range]
    exact (Algebra.TensorProduct.lid k C.A₀).surjective.exists
      (p := fun a ↦ algebraMap C.A K (C.i₀ a) = z) |>.symm
  have hreg₁ : ∀ z, z ∈ Set.range (fun b ↦ ψ ((C.res₁ k).restrictScalars k b)) ↔
      IsRegularAway k (C.coordField K)⁻¹ z := fun z ↦ by
    simp_rw [hψ₁]
    rw [← C.mem_range_iff₁ K, Set.mem_range, Set.mem_range]
    exact (Algebra.TensorProduct.lid k C.A₁).surjective.exists
      (p := fun a ↦ algebraMap C.A K (C.i₁ a) = z) |>.symm
  -- rows of non-zero volume on the first chart
  obtain ⟨m, b, u, hsum⟩ := T.P₀.exists_sum_volume hdet hc
  obtain ⟨j, hj⟩ : ∃ j, ψ ((C.res₀ k).restrictScalars k (T.P₀.volume hdet (u j))) ≠ 0 := by
    by_contra! hne
    have h := congrArg (fun a ↦ ψ ((C.res₀ k).restrictScalars k a)) hsum
    simp only [map_sum, map_mul, map_one, hne, mul_zero, Finset.sum_const_zero] at h
    exact zero_ne_one h
  let v : Fin n → T.P.rows c := fun i ↦ T.ι₀.mapRows (u j i)
  have hv : ψ (T.P.volume hdet v) ≠ 0 := by
    rw [AffineTorsor.Hom.volume_mapRows]
    exact hj
  let Φ := T.P.coords hdet v ψ
  have hΦ : Function.Injective Φ := T.P.coords_injective hdet v ψ hv hc hψ
  have ht : C.coordField K ≠ 0 := C.coordField_ne_zero K
  have hψone : ∀ a, ψ (1 ⊗ₜ a) = algebraMap C.A K a := fun a ↦ by simp [ψ, lid]
  obtain ⟨hu₀, hE₀⟩ := AffineTorsor.isUnimodular_range_mapRows hdet v ψ hv T.ι₀ hc hreg₀
    (fun a ↦ C.exists_isRegularAway_pow_mul₀ K (lid a))
    ⟨1 ⊗ₜ C.i₁ C.s, by rw [hψone, ← C.coordField_inv, inv_mul_cancel₀ ht]⟩
  obtain ⟨hu₁, hE₁⟩ := AffineTorsor.isUnimodular_range_mapRows hdet v ψ hv T.ι₁ hc hreg₁
    (fun a ↦ C.exists_isRegularAway_pow_mul₁ K (lid a))
    ⟨1 ⊗ₜ C.i₀ C.t, by rw [hψone, mul_inv_cancel₀ ht]⟩
  have h := finrank_inf_sub_finrank_quotient (Module.finrank_fin_fun K)
    (C.transcendental_coordField K) hu₀ hu₁ hE₀ hE₁
  rw [LinearMap.finrank_quotient_range_sup Φ hΦ] at h
  have hcech : ∀ x, T.cech c 0 x = T.ι₀.mapRows x.1 - T.ι₁.mapRows x.2 := fun x ↦ by
    simp [cech]
  have hrange : LinearMap.range (T.cech c 0) =
      LinearMap.range T.ι₀.mapRows ⊔ LinearMap.range T.ι₁.mapRows := by
    rw [show T.cech c 0 = LinearMap.coprod T.ι₀.mapRows (-T.ι₁.mapRows) from
      LinearMap.ext fun x ↦ by rw [hcech, LinearMap.coprod_apply, LinearMap.neg_apply,
        sub_eq_add_neg], LinearMap.range_coprod, LinearMap.range_neg]
  let F : T.sections c 0 →ₗ[k] Fin n → K :=
    Φ ∘ₗ T.ι₀.mapRows ∘ₗ LinearMap.fst k _ _ ∘ₗ (T.sections c 0).subtype
  have hι₀ := T.ι₀.injective_mapRows hdet hc (C.res₀_injective k)
  have hι₁ := T.ι₁.injective_mapRows hdet hc (C.res₁_injective k)
  have hF : Function.Injective F := fun x y hxy ↦ by
    have h₀ : x.1.1 = y.1.1 := hι₀ (hΦ hxy)
    have hx := (hcech x.1).symm.trans x.2
    have hy := (hcech y.1).symm.trans y.2
    rw [sub_eq_zero] at hx hy
    exact Subtype.ext (Prod.ext h₀ (hι₁ (by rw [← hx, ← hy, h₀])))
  have hrangeF : LinearMap.range F =
      LinearMap.range (Φ ∘ₗ T.ι₀.mapRows) ⊓ LinearMap.range (Φ ∘ₗ T.ι₁.mapRows) := by
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨x.1.1, rfl⟩, x.1.2, ?_⟩
      exact congrArg Φ (sub_eq_zero.1 ((hcech x.1).symm.trans x.2)).symm
    · rintro ⟨⟨p, rfl⟩, q, hq⟩
      exact ⟨⟨(p, q), LinearMap.mem_ker.2 (by rw [hcech, sub_eq_zero, hΦ hq])⟩, rfl⟩
  rw [(LinearEquiv.ofInjective F hF).finrank_eq, hrangeF, hrange]
  exact h

end ClassicalLanglands.BunG.TwoChartTorsor
