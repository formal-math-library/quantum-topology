import Canon.Lemmas.ClassicalLanglands.Picard.Infinitesimal.Universal
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.SemilinearMap
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.TensorIso

/-!
# Maps of bundles on two charts and pullbacks

A map of bundles over a change of parameters identifies its target with the pullback of its source.
Invertible modules on the charts and the overlap are a bundle as soon as they have restrictions
whose images generate.

## Main definitions

* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.ofRestrictions`: the bundle of such modules.
* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.toPullback`: the map of a bundle to its pullback.

## Main result

* `TwoChartCurve.Bundle.SemilinearMap.nonempty_iso`: the target of a map is the pullback.
-/

open scoped TensorProduct

noncomputable section

universe u

namespace ClassicalLanglands.Picard

variable {A B M N : Type u} [CommRing A] [CommRing B] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module B N]

/-- If all functions on the overlap extend to the chart after powers of a coordinate, then so do
the elements of a module that is spanned by the image of a module on the chart. -/
theorem exists_eq_pow_smul {r : A →+* B} {v : B} (hv : v ∈ r.range)
    (hpow : ∀ c, ∃ n : ℕ, v ^ n * c ∈ r.range) {f : M →+ N} (hf : ∀ a x, f (a • x) = r a • f x)
    (hspan : Submodule.span B (Set.range f) = ⊤) (x : N) : ∃ (n : ℕ) (y : M), f y = v ^ n • x := by
  have hx : x ∈ Submodule.span B (Set.range f) := hspan ▸ Submodule.mem_top
  obtain ⟨t, rfl⟩ := hv
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    exact ⟨0, y, by rw [pow_zero, one_smul]⟩
  | zero => exact ⟨0, 0, by rw [smul_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, x', hx⟩ := hx
    obtain ⟨m, y', hy⟩ := hy
    exact ⟨n + m, t ^ m • x' + t ^ n • y', by
      rw [map_add, hf, hf, hx, hy, map_pow, map_pow, smul_smul, smul_smul, ← pow_add, ← pow_add,
        add_comm m, smul_add]⟩
  | smul c x _ hx =>
    obtain ⟨n, y, hy⟩ := hx
    obtain ⟨m, a, ha⟩ := hpow c
    exact ⟨m + n, a • y, by rw [hf, ha, hy, smul_smul, smul_smul, pow_add, mul_right_comm]⟩

variable [Algebra A B]

/-- A semilinear map of invertible modules with spanning image identifies its target with the
extension of scalars of its source. -/
theorem exists_equiv_of_semilinear [Module.Invertible A M] [Module.Invertible B N] (f : M →+ N)
    (hf : ∀ a x, f (a • x) = algebraMap A B a • f x)
    (hspan : Submodule.span B (Set.range f) = ⊤) :
    ∃ e : B ⊗[A] M ≃ₗ[B] N, ∀ b x, e (b ⊗ₜ x) = b • f x := by
  let _ : Module A N := Module.compHom N (algebraMap A B)
  have : IsScalarTower A B N := .of_algebraMap_smul fun _ _ ↦ rfl
  let g : B ⊗[A] M →ₗ[B] N := TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton B _ { toFun := f, map_add' := map_add f, map_smul' := hf })
  have hg (b x) : g (b ⊗ₜ x) = b • f x := rfl
  refine ⟨.ofBijective g (Module.Invertible.bijective_of_surjective (LinearMap.range_eq_top.1
    (top_unique (hspan.ge.trans (Submodule.span_le.2 ?_))))), hg⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨1 ⊗ₜ x, (hg 1 x).trans (one_smul _ _)⟩

/-- Scalars move out of an extension of scalars. -/
theorem one_tmul_smul (a : A) (x : M) :
    (1 : B) ⊗ₜ[A] (a • x) = algebraMap A B a • ((1 : B) ⊗ₜ[A] x) :=
  (TensorProduct.tmul_smul a 1 x).trans (algebraMap_smul B a _).symm

/-- An extension of scalars is spanned by the module. -/
theorem span_range_one_tmul : Submodule.span B (Set.range (TensorProduct.mk A B M 1)) = ⊤ := by
  rw [← Submodule.baseChange_top, Submodule.baseChange_eq_span, Submodule.map_top,
    LinearMap.coe_range]

namespace TwoChartCurve.Bundle

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R R' : Type u} [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R']

section Restrictions

variable {M₀ M₁ M : Type u} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup M]
  [Module (R ⊗[k] C.A₀) M₀] [Module (R ⊗[k] C.A₁) M₁] [Module (R ⊗[k] C.A) M]
  [Module.Invertible (R ⊗[k] C.A₀) M₀] [Module.Invertible (R ⊗[k] C.A₁) M₁]
  [Module.Invertible (R ⊗[k] C.A) M]

/-- The bundle of invertible modules on the charts and the overlap and of restrictions whose images
generate. -/
def ofRestrictions (f₀ : M₀ →+ M) (f₁ : M₁ →+ M) (h₀ : ∀ a x, f₀ (a • x) = C.res₀ R a • f₀ x)
    (h₁ : ∀ a x, f₁ (a • x) = C.res₁ R a • f₁ x)
    (s₀ : Submodule.span (R ⊗[k] C.A) (Set.range f₀) = ⊤)
    (s₁ : Submodule.span (R ⊗[k] C.A) (Set.range f₁) = ⊤) : C.Bundle R :=
  letI := Module.compHom M₀ (algebraMap R (R ⊗[k] C.A₀))
  letI := Module.compHom M₁ (algebraMap R (R ⊗[k] C.A₁))
  letI := Module.compHom M (algebraMap R (R ⊗[k] C.A))
  haveI : IsScalarTower R (R ⊗[k] C.A₀) M₀ := .of_algebraMap_smul fun _ _ ↦ rfl
  haveI : IsScalarTower R (R ⊗[k] C.A₁) M₁ := .of_algebraMap_smul fun _ _ ↦ rfl
  haveI : IsScalarTower R (R ⊗[k] C.A) M := .of_algebraMap_smul fun _ _ ↦ rfl
  { M₀ := M₀
    M₁ := M₁
    M := M
    ι₀.toFun := f₀
    ι₀.map_add' := map_add f₀
    ι₀.map_smul' r x := (h₀ _ x).trans (congrArg (· • f₀ x) ((C.res₀ R).commutes r))
    ι₁.toFun := f₁
    ι₁.map_add' := map_add f₁
    ι₁.map_smul' r x := (h₁ _ x).trans (congrArg (· • f₁ x) ((C.res₁ R).commutes r))
    map_smul₀ := h₀
    map_smul₁ := h₁
    injective₀ := Module.Invertible.injective_of_semilinear (σ := (C.res₀ R).toRingHom)
      (C.res₀_injective R) f₀ h₀ s₀
    injective₁ := Module.Invertible.injective_of_semilinear (σ := (C.res₁ R).toRingHom)
      (C.res₁_injective R) f₁ h₁ s₁
    exists_pow₀ := exists_eq_pow_smul (r := (C.res₀ R).toRingHom) ⟨_, C.res₀_tmul_t R⟩
      (C.exists_pow_res₀ R) h₀ s₀
    exists_pow₁ := exists_eq_pow_smul (r := (C.res₁ R).toRingHom) ⟨_, C.res₁_tmul_s R⟩
      (C.exists_pow_res₁ R) h₁ s₁ }

end Restrictions

/-- The map from a bundle to its pullback. -/
def toPullback (σ : R →ₐ[k] R') (L : C.Bundle R) : SemilinearMap σ L (L.pullback σ) :=
  letI := σ.toRingHom.toAlgebra
  haveI : IsScalarTower k R R' := .of_algebraMap_eq fun a ↦ (σ.commutes a).symm
  letI := chartAlgebra (k := k) (R := R) R' C.A₀
  letI := chartAlgebra (k := k) (R := R) R' C.A₁
  letI := chartAlgebra (k := k) (R := R) R' C.A
  { map₀ := (TensorProduct.mk (R ⊗[k] C.A₀) (R' ⊗[k] C.A₀) L.M₀ 1).toAddMonoidHom
    map₁ := (TensorProduct.mk (R ⊗[k] C.A₁) (R' ⊗[k] C.A₁) L.M₁ 1).toAddMonoidHom
    map := (TensorProduct.mk (R ⊗[k] C.A) (R' ⊗[k] C.A) L.M 1).toAddMonoidHom
    map_smul₀ := one_tmul_smul
    map_smul₁ := one_tmul_smul
    map_smul := one_tmul_smul
    map_ι₀ p := (congrArg (· ⊗ₜ[R ⊗[k] C.A] L.ι₀ p) (map_one (C.res₀ R'))).symm
    map_ι₁ p := (congrArg (· ⊗ₜ[R ⊗[k] C.A] L.ι₁ p) (map_one (C.res₁ R'))).symm
    span₀ := span_range_one_tmul
    span₁ := span_range_one_tmul }

/-- **A map of bundles identifies its target with the pullback of its source.** -/
theorem SemilinearMap.nonempty_iso {σ : R →ₐ[k] R'} {L : C.Bundle R} {L' : C.Bundle R'}
    (G : SemilinearMap σ L L') : Nonempty (Iso (L.pullback σ) L') := by
  let := σ.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun a ↦ (σ.commutes a).symm
  let := chartAlgebra (k := k) (R := R) R' C.A₀
  let := chartAlgebra (k := k) (R := R) R' C.A₁
  let := chartAlgebra (k := k) (R := R) R' C.A
  obtain ⟨e₀, h₀⟩ := exists_equiv_of_semilinear (B := R' ⊗[k] C.A₀) G.map₀ G.map_smul₀ G.span₀
  obtain ⟨e₁, h₁⟩ := exists_equiv_of_semilinear (B := R' ⊗[k] C.A₁) G.map₁ G.map_smul₁ G.span₁
  obtain ⟨e, h⟩ := exists_equiv_of_semilinear (B := R' ⊗[k] C.A) G.map G.map_smul G.span_range
  exact ⟨⟨e₀, e₁, e,
    forall_apply_eq_of_tmul (e.toLinearMap.toAddMonoidHom.comp (L.pullback σ).ι₀.toAddMonoidHom)
      (L'.ι₀.toAddMonoidHom.comp e₀.toLinearMap.toAddMonoidHom) fun c m ↦ (h _ _).trans
        ((congrArg _ (G.map_ι₀ m)).trans ((L'.map_smul₀ c _).symm.trans
          (congrArg L'.ι₀ (h₀ c m).symm))),
    forall_apply_eq_of_tmul (e.toLinearMap.toAddMonoidHom.comp (L.pullback σ).ι₁.toAddMonoidHom)
      (L'.ι₁.toAddMonoidHom.comp e₁.toLinearMap.toAddMonoidHom) fun c m ↦ (h _ _).trans
        ((congrArg _ (G.map_ι₁ m)).trans ((L'.map_smul₁ c _).symm.trans
          (congrArg L'.ι₁ (h₁ c m).symm)))⟩⟩

end TwoChartCurve.Bundle

end ClassicalLanglands.Picard
