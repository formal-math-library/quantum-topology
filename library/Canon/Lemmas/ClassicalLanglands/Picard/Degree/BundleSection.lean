import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Rescale
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Sections

/-!
# Euler characteristic of a bundle from a rational section

A non-zero element `m` of the overlap module of a bundle becomes a section after multiplying the
restriction maps by powers of the coordinate. So the Euler characteristic of the bundle differs
from that of the structure bundle by dimensions of quotients by multiples of `m`.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.euler_sub_euler_trivial`.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

/-- Multiplying the generator by `c` raises the dimension of the quotient by that of the cokernel
of multiplication by `c`. -/
theorem finrank_quotient_span_smul {K : Type*} [Field K] {D : Type*} [CommRing D] [IsDomain D]
    [Algebra K D] {M : Type*} [AddCommGroup M] [Module D M] [Module.Invertible D M] [Module K M]
    [IsScalarTower K D M] {c : D} (hc : c ≠ 0) (p : M)
    [Module.Finite K (M ⧸ (Submodule.span D {c • p}).restrictScalars K)] :
    Module.finrank K (M ⧸ (Submodule.span D {c • p}).restrictScalars K) =
      Module.finrank K (M ⧸ (Submodule.span D {p}).restrictScalars K) +
        Module.finrank K (M ⧸ LinearMap.range ((LinearMap.lsmul D M c).restrictScalars K)) := by
  set N := (Submodule.span D {p}).restrictScalars K with hN
  set N' := (Submodule.span D {c • p}).restrictScalars K with hN'
  set R := LinearMap.range ((LinearMap.lsmul D M c).restrictScalars K)
  have hle : N' ≤ R := fun x hx ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨a • p, smul_comm c a p⟩
  let π : (M ⧸ N') →ₗ[K] M ⧸ R := Submodule.factor hle
  let μ : (M ⧸ N) →ₗ[K] M ⧸ N' :=
    N.mapQ N' ((LinearMap.lsmul D M c).restrictScalars K) fun x hx ↦ by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      exact Submodule.mem_span_singleton.2 ⟨a, smul_comm a c p⟩
  have hμ : Function.Injective μ := (injective_iff_map_eq_zero μ).2 fun z hz ↦ by
    obtain ⟨x, rfl⟩ := N.mkQ_surjective z
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero N').1 hz)
    refine (Submodule.Quotient.mk_eq_zero N).2 (Submodule.mem_span_singleton.2 ⟨a, ?_⟩)
    rw [← sub_eq_zero]
    refine eq_zero_of_smul_eq_zero hc ?_
    rw [smul_sub, smul_comm c a p, ha]
    exact sub_self _
  have hker : LinearMap.ker π = LinearMap.range μ := by
    refine le_antisymm (fun z hz ↦ ?_) ?_
    · obtain ⟨x, rfl⟩ := N'.mkQ_surjective z
      obtain ⟨y, rfl⟩ := (Submodule.Quotient.mk_eq_zero R).1 hz
      exact ⟨Submodule.Quotient.mk y, rfl⟩
    · rintro _ ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := N.mkQ_surjective z
      exact (Submodule.Quotient.mk_eq_zero R).2 ⟨x, rfl⟩
  rw [← LinearMap.finrank_range_add_finrank_ker π, hker, LinearMap.finrank_range_of_inj hμ,
    LinearMap.range_eq_top.2 (Submodule.factor_surjective hle), finrank_top, add_comm]

namespace TwoChartCurve.Bundle

variable {k : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k} {K : Type u} [Field K]
  [Algebra k K] (L : C.Bundle K)

/-- The quotient of the sections on the first chart by a non-zero one is finite dimensional. -/
theorem finite_quotient_span₀ {p : L.M₀} (hp : p ≠ 0) :
    Module.Finite K (L.M₀ ⧸ (Submodule.span (K ⊗[k] C.A₀) {p}).restrictScalars K) := by
  have := C.isDomain₀ (K := K)
  obtain ⟨a, ha, h⟩ := exists_ne_zero_forall_smul_mem_span (B := K ⊗[k] C.A₀) hp
  have := C.finite_quotient₀ ha
  exact finite_quotient_of_forall_smul_mem _ a h

/-- The quotient of the sections on the second chart by a non-zero one is finite dimensional. -/
theorem finite_quotient_span₁ {p : L.M₁} (hp : p ≠ 0) :
    Module.Finite K (L.M₁ ⧸ (Submodule.span (K ⊗[k] C.A₁) {p}).restrictScalars K) := by
  have := C.isDomain₁ (K := K)
  obtain ⟨a, ha, h⟩ := exists_ne_zero_forall_smul_mem_span (B := K ⊗[k] C.A₁) hp
  have := C.finite_quotient₁ ha
  exact finite_quotient_of_forall_smul_mem _ a h

/-- The quotient of the sections on the overlap by a non-zero one is finite dimensional. -/
theorem finite_quotient_span {m : L.M} (hm : m ≠ 0) :
    Module.Finite K (L.M ⧸ (Submodule.span (K ⊗[k] C.A) {m}).restrictScalars K) := by
  have := C.isDomain (K := K)
  obtain ⟨a, ha, h⟩ := exists_ne_zero_forall_smul_mem_span (B := K ⊗[k] C.A) hm
  have := C.finite_quotient ha
  exact finite_quotient_of_forall_smul_mem _ a h

private theorem sub_eq_of_eq {x y z : ℤ} {a b c d e a' b' c' d' e' p q : ℕ}
    (ef : z = x + a + b - (0 : ℕ)) (eg : z = y + c + d - e) (e₀ : p = c' + a') (e₁ : q = d' + b')
    (r₀ : c = c') (r₁ : d = d') (r : e = e') (s₀ : a = a') (s₁ : b = b') :
    x - y = (2 * (c' : ℤ) - p) + (2 * (d' : ℤ) - q) - e' := by
  omega

/-- The Euler characteristic relative to the structure bundle, from an element of the overlap and
multiples of it on the charts. -/
theorem euler_sub_euler_trivial {m : L.M} (hm : m ≠ 0) {n n' : ℕ} {m₀ : L.M₀} {m₁ : L.M₁}
    (h₀ : L.ι₀ m₀ = (C.coord K : K ⊗[k] C.A) ^ n • m)
    (h₁ : L.ι₁ m₁ = (↑(C.coord K)⁻¹ : K ⊗[k] C.A) ^ n' • m) :
    L.euler - (trivial C K).euler =
      (2 * (Module.finrank K (L.M₀ ⧸ (Submodule.span (K ⊗[k] C.A₀) {m₀}).restrictScalars K) : ℤ) -
        Module.finrank K (L.M₀ ⧸ (Submodule.span (K ⊗[k] C.A₀)
          {((1 : K) ⊗ₜ[k] C.t) ^ n • m₀}).restrictScalars K)) +
      (2 * (Module.finrank K (L.M₁ ⧸ (Submodule.span (K ⊗[k] C.A₁) {m₁}).restrictScalars K) : ℤ) -
        Module.finrank K (L.M₁ ⧸ (Submodule.span (K ⊗[k] C.A₁)
          {((1 : K) ⊗ₜ[k] C.s) ^ n' • m₁}).restrictScalars K)) -
      Module.finrank K (L.M ⧸ (Submodule.span (K ⊗[k] C.A) {m}).restrictScalars K) := by
  have := C.isDomain (K := K)
  have := C.isDomain₀ (K := K)
  have := C.isDomain₁ (K := K)
  set v : (K ⊗[k] C.A)ˣ := (C.coord K)⁻¹ ^ n with hv
  set w : (K ⊗[k] C.A)ˣ := C.coord K ^ n' with hw
  have hvn : (v : K ⊗[k] C.A) * (C.coord K : K ⊗[k] C.A) ^ n = 1 := by
    rw [hv, Units.val_pow_eq_pow_val, ← mul_pow, Units.inv_mul, one_pow]
  have hwn : (w : K ⊗[k] C.A) * (↑(C.coord K)⁻¹ : K ⊗[k] C.A) ^ n' = 1 := by
    rw [hw, Units.val_pow_eq_pow_val, ← mul_pow, Units.mul_inv, one_pow]
  let f : Hom L (L.rescale v w) :=
    { map₀ := LinearMap.lsmul (K ⊗[k] C.A₀) L.M₀ (((1 : K) ⊗ₜ[k] C.t) ^ n)
      map₁ := LinearMap.lsmul (K ⊗[k] C.A₁) L.M₁ (((1 : K) ⊗ₜ[k] C.s) ^ n')
      map := LinearMap.id
      map_ι₀ := fun p ↦ by
        change L.ι₀ p = (v : K ⊗[k] C.A) • L.ι₀ (((1 : K) ⊗ₜ[k] C.t) ^ n • p)
        rw [L.map_smul₀, map_pow, C.res₀_tmul_t, smul_smul, hvn, one_smul]
      map_ι₁ := fun p ↦ by
        change L.ι₁ p = (w : K ⊗[k] C.A) • L.ι₁ (((1 : K) ⊗ₜ[k] C.s) ^ n' • p)
        rw [L.map_smul₁, map_pow, C.res₁_tmul_s, smul_smul, hwn, one_smul] }
  let g : Hom (trivial C K) (L.rescale v w) :=
    { map₀ := LinearMap.toSpanSingleton (K ⊗[k] C.A₀) L.M₀ m₀
      map₁ := LinearMap.toSpanSingleton (K ⊗[k] C.A₁) L.M₁ m₁
      map := LinearMap.toSpanSingleton (K ⊗[k] C.A) L.M m
      map_ι₀ := fun (a : K ⊗[k] C.A₀) ↦ by
        change C.res₀ K a • m = (v : K ⊗[k] C.A) • L.ι₀ (a • m₀)
        rw [L.map_smul₀, h₀, smul_comm (v : K ⊗[k] C.A), smul_smul (v : K ⊗[k] C.A), hvn, one_smul]
      map_ι₁ := fun (a : K ⊗[k] C.A₁) ↦ by
        change C.res₁ K a • m = (w : K ⊗[k] C.A) • L.ι₁ (a • m₁)
        rw [L.map_smul₁, h₁, smul_comm (w : K ⊗[k] C.A), smul_smul (w : K ⊗[k] C.A), hwn,
          one_smul] }
  have hf : Function.Injective f.map := fun _ _ h ↦ h
  have hg : Function.Injective g.map := (injective_iff_map_eq_zero g.map).2
    fun (a : K ⊗[k] C.A) ha ↦ by_contra fun ha0 ↦ hm (eq_zero_of_smul_eq_zero ha0 ha)
  have := f.finite_coker_map hf
  have := f.finite_coker_map₀ hf
  have := f.finite_coker_map₁ hf
  have := g.finite_coker_map hg
  have := g.finite_coker_map₀ hg
  have := g.finite_coker_map₁ hg
  have ef := euler_eq_add L (L.rescale v w) f hf
  have eg := euler_eq_add (trivial C K) (L.rescale v w) g hg
  have hu : ∀ (j : ℕ), (C.coord K : K ⊗[k] C.A) ^ j ≠ 0 := fun j ↦
    pow_ne_zero j (C.coord K).ne_zero
  have hu' : ∀ (j : ℕ), (↑(C.coord K)⁻¹ : K ⊗[k] C.A) ^ j ≠ 0 := fun j ↦
    pow_ne_zero j (C.coord K)⁻¹.ne_zero
  have ht : ((1 : K) ⊗ₜ[k] C.t) ^ n ≠ 0 := fun h ↦ hu n <| by
    rw [← C.res₀_tmul_t, ← map_pow, h, map_zero]
  have hs : ((1 : K) ⊗ₜ[k] C.s) ^ n' ≠ 0 := fun h ↦ hu' n' <| by
    rw [← C.res₁_tmul_s, ← map_pow, h, map_zero]
  have hm₀ : m₀ ≠ 0 := fun h ↦ by
    rw [h, map_zero] at h₀
    exact hu n (by_contra fun hne ↦ hm (eq_zero_of_smul_eq_zero hne h₀.symm))
  have hm₁ : m₁ ≠ 0 := fun h ↦ by
    rw [h, map_zero] at h₁
    exact hu' n' (by_contra fun hne ↦ hm (eq_zero_of_smul_eq_zero hne h₁.symm))
  have := L.finite_quotient_span₀ (p := ((1 : K) ⊗ₜ[k] C.t) ^ n • m₀)
    fun h ↦ hm₀ (eq_zero_of_smul_eq_zero ht h)
  have := L.finite_quotient_span₁ (p := ((1 : K) ⊗ₜ[k] C.s) ^ n' • m₁)
    fun h ↦ hm₁ (eq_zero_of_smul_eq_zero hs h)
  have e₀ := finrank_quotient_span_smul (K := K) ht m₀
  have e₁ := finrank_quotient_span_smul (K := K) hs m₁
  have hid : Module.finrank K ((L.rescale v w).M ⧸
      LinearMap.range (f.map.restrictScalars K)) = 0 := by
    have := Submodule.Quotient.subsingleton_iff.2
      (LinearMap.range_eq_top.2 fun x ↦ ⟨x, rfl⟩ :
        LinearMap.range (f.map.restrictScalars K) = ⊤)
    exact Module.finrank_zero_of_subsingleton
  rw [hid] at ef
  refine sub_eq_of_eq ef eg e₀ e₁ ?_ ?_ ?_ rfl rfl
  · exact (rfl : _ = Module.finrank K (L.M₀ ⧸ LinearMap.range
      ((LinearMap.toSpanSingleton (K ⊗[k] C.A₀) L.M₀ m₀).restrictScalars K))).trans
      (by rw [LinearMap.range_restrictScalars, LinearMap.range_toSpanSingleton])
  · exact (rfl : _ = Module.finrank K (L.M₁ ⧸ LinearMap.range
      ((LinearMap.toSpanSingleton (K ⊗[k] C.A₁) L.M₁ m₁).restrictScalars K))).trans
      (by rw [LinearMap.range_restrictScalars, LinearMap.range_toSpanSingleton])
  · exact (rfl : _ = Module.finrank K (L.M ⧸ LinearMap.range
      ((LinearMap.toSpanSingleton (K ⊗[k] C.A) L.M m).restrictScalars K))).trans
      (by rw [LinearMap.range_restrictScalars, LinearMap.range_toSpanSingleton])

end TwoChartCurve.Bundle

end ClassicalLanglands.Picard
