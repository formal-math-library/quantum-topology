import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Cosection
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Morphism
import Mathlib.Algebra.Module.LinearMap.Index

/-!
# Euler characteristics of bundles on a curve over a field

The Čech complex of a bundle has finite-dimensional cohomology; its index is additive in
injective morphisms, so a family of divisors of degree `g` lowers it by `g`.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] {C : TwoChartCurve k}

namespace Bundle

/-- The cokernel of the Čech complex of a bundle is finite over the base. -/
theorem finite_coker {R : Type u} [CommRing R] [Algebra k R] (L : C.Bundle R) :
    Module.Finite R (L.M ⧸ LinearMap.range L.cech) := by
  obtain ⟨n, ψ, hψ⟩ := L.exists_surjective_coprod
  refine Module.Finite.of_surjective ((LinearMap.range L.cech).mkQ.comp ψ) fun q ↦ ?_
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ q
  obtain ⟨⟨p, c⟩, rfl⟩ := hψ m
  refine ⟨c, ?_⟩
  rw [LinearMap.comp_apply, LinearMap.coprod_apply, map_add,
    show (LinearMap.range L.cech).mkQ (L.cech p) = 0 from
      (Submodule.Quotient.mk_eq_zero _).2 ⟨p, rfl⟩, zero_add]

/-- The sections of a bundle are finite over a Noetherian base. -/
theorem finite_ker {R : Type u} [CommRing R] [Algebra k R] [IsNoetherianRing R] (L : C.Bundle R) :
    Module.Finite R (LinearMap.ker L.cech) := by
  obtain ⟨n, ψ, hψ⟩ := L.exists_surjective_coprod
  have := (L.finite_projective_ker ψ hψ).1
  let e : LinearMap.ker L.cech →ₗ[R] LinearMap.ker (L.cech.coprod ψ) :=
    LinearMap.codRestrict _ ((LinearMap.inl R _ _).comp (LinearMap.ker L.cech).subtype)
      fun p ↦ by simp
  exact Module.Finite.of_injective e fun p q h ↦
    Subtype.ext (congrArg (fun z ↦ (Subtype.val z).1) h)

variable {K : Type u} [Field K] [Algebra k K] (L L' : C.Bundle K)

/-- The dimension of the space of sections. -/
noncomputable def h0 : ℕ :=
  Module.finrank K (LinearMap.ker L.cech)

/-- The dimension of the cokernel of the Čech complex. -/
noncomputable def h1 : ℕ :=
  Module.finrank K (L.M ⧸ LinearMap.range L.cech)

/-- The Euler characteristic of a bundle. -/
noncomputable def euler : ℤ :=
  L.cech.index

theorem euler_eq : L.euler = L.h0 - L.h1 :=
  LinearMap.index_eq_finrank_sub

/-- An injective morphism with finite cokernels raises the Euler characteristic by the cokernels
on the two charts less that on the overlap. -/
theorem euler_eq_add (f : Hom L L') (hf : Function.Injective f.map)
    [Module.Finite K (L'.M₀ ⧸ LinearMap.range (f.map₀.restrictScalars K))]
    [Module.Finite K (L'.M₁ ⧸ LinearMap.range (f.map₁.restrictScalars K))]
    [Module.Finite K (L'.M ⧸ LinearMap.range (f.map.restrictScalars K))] :
    L'.euler = L.euler + Module.finrank K (L'.M₀ ⧸ LinearMap.range (f.map₀.restrictScalars K)) +
      Module.finrank K (L'.M₁ ⧸ LinearMap.range (f.map₁.restrictScalars K)) -
      Module.finrank K (L'.M ⧸ LinearMap.range (f.map.restrictScalars K)) := by
  set a := f.map₀.restrictScalars K
  set b := f.map₁.restrictScalars K
  set c := f.map.restrictScalars K
  have hc : Function.Injective c := hf
  have hab : Function.Injective (a.prodMap b) := fun p q h ↦
    Prod.ext (f.injective_map₀ hf (congrArg Prod.fst h))
      (f.injective_map₁ hf (congrArg Prod.snd h))
  let e : ((L'.M₀ × L'.M₁) ⧸ LinearMap.range (a.prodMap b)) ≃ₗ[K]
      (L'.M₀ ⧸ LinearMap.range a) × (L'.M₁ ⧸ LinearMap.range b) :=
    (Submodule.quotEquivOfEq _ _ (by
      rw [LinearMap.range_prodMap, LinearMap.ker_prodMap, Submodule.ker_mkQ,
        Submodule.ker_mkQ])) ≪≫ₗ
      ((LinearMap.range a).mkQ.prodMap (LinearMap.range b).mkQ).quotKerEquivOfSurjective
        ((Submodule.mkQ_surjective _).prodMap (Submodule.mkQ_surjective _))
  have := Module.Finite.equiv e.symm
  have hkc : LinearMap.ker c = ⊥ := LinearMap.ker_eq_bot.2 hc
  have hkab : LinearMap.ker (a.prodMap b) = ⊥ := LinearMap.ker_eq_bot.2 hab
  have : Module.Finite K (LinearMap.ker c) := by rw [hkc]; infer_instance
  have : Module.Finite K (LinearMap.ker (a.prodMap b)) := by rw [hkab]; infer_instance
  have := L.finite_ker
  have := L.finite_coker
  have := L'.finite_ker
  have := L'.finite_coker
  have hcomp : c.comp L.cech = L'.cech.comp (a.prodMap b) := f.cech_comp
  have h := congrArg LinearMap.index hcomp
  rw [LinearMap.index_comp, LinearMap.index_comp, LinearMap.index_of_injective hc,
    LinearMap.index_of_injective hab, e.finrank_eq, Module.finrank_prod] at h
  simp only [euler]
  push_cast at h
  omega

end Bundle

namespace Cosection

variable {R : Type u} [CommRing R] [Algebra k R] {N : C.Bundle R}

/-- A cosection as a morphism to the structure bundle. -/
noncomputable def toHom (ψ : Cosection N) : Bundle.Hom N (Bundle.trivial C R) where
  map₀ := ψ.map₀
  map₁ := ψ.map₁
  map := ψ.map
  map_ι₀ := ψ.map_ι₀
  map_ι₁ := ψ.map_ι₁

end Cosection

/-- A cosection whose images are the ideals of tables on families of `d` elements lowers the Euler
characteristic by `d`. -/
theorem Cosection.euler_trivial {K : Type u} [Field K] [Algebra k K] {N : C.Bundle K}
    (ψ : Cosection N) (hψ : Function.Injective ψ.map)
    {ι : Type u} [Fintype ι] [DecidableEq ι] {b₀ : ι → C.A₀}
    {b₁ : ι → C.A₁} {b : ι → C.A} (φ₀ : CoordTable (k := k) b₀ K) (φ₁ : CoordTable (k := k) b₁ K)
    (φ : CoordTable (k := k) b K) (h₀ : φ₀.ideal = LinearMap.range ψ.map₀)
    (h₁ : φ₁.ideal = LinearMap.range ψ.map₁) (h : φ.ideal = LinearMap.range ψ.map) :
    (Bundle.trivial C K).euler = N.euler + Fintype.card ι := by
  have key : ∀ {A : Type u} [CommRing A] [Algebra k A] {b : ι → A}
      (φ : CoordTable (k := k) b K) (S : Submodule K (K ⊗[k] A)),
      S = φ.ideal.restrictScalars K →
      Module.Finite K ((K ⊗[k] A) ⧸ S) ∧
        Module.finrank K ((K ⊗[k] A) ⧸ S) = Fintype.card ι := by
    intro A _ _ b φ S hS
    let e := (FreeQuotient.tableEquiv b φ).equiv ≪≫ₗ
      (Submodule.Quotient.restrictScalarsEquiv K φ.ideal).symm ≪≫ₗ
      Submodule.quotEquivOfEq _ _ hS.symm
    exact ⟨Module.Finite.equiv e, by rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card]⟩
  have k₀ := key φ₀ (LinearMap.range (ψ.map₀.restrictScalars K))
    (by rw [h₀]; exact Submodule.ext fun _ ↦ Iff.rfl)
  have k₁ := key φ₁ (LinearMap.range (ψ.map₁.restrictScalars K))
    (by rw [h₁]; exact Submodule.ext fun _ ↦ Iff.rfl)
  have k₂ := key φ (LinearMap.range (ψ.map.restrictScalars K))
    (by rw [h]; exact Submodule.ext fun _ ↦ Iff.rfl)
  have e : (Bundle.trivial C K).euler = N.euler +
      Module.finrank K ((K ⊗[k] C.A₀) ⧸ LinearMap.range (ψ.map₀.restrictScalars K)) +
      Module.finrank K ((K ⊗[k] C.A₁) ⧸ LinearMap.range (ψ.map₁.restrictScalars K)) -
      Module.finrank K ((K ⊗[k] C.A) ⧸ LinearMap.range (ψ.map.restrictScalars K)) :=
    @Bundle.euler_eq_add k _ C K _ _ N (Bundle.trivial C K) ψ.toHom hψ k₀.1 k₁.1 k₂.1
  rw [e, k₀.2, k₁.2, k₂.2]
  omega

end ClassicalLanglands.Picard.TwoChartCurve
