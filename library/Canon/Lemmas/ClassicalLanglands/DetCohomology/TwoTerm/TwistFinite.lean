import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.TwistScalar
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Finiteness of the cokernel of a twist

When both complexes of an inclusion have resolutions, the cohomology of the cokernel is a finite
module: it is a quotient of a direct summand of a finite free module, the cycles of the cone of a
map of the resolutions.

## Main statements

* `DetCohomology.Inclusion.Classes.finite`.
-/

open Matrix

namespace DetCohomology

universe u v

variable {R : Type u} [CommRing R] {M₀ M₁ N₀ N₁ : Type v} [AddCommGroup M₀] [AddCommGroup M₁]
  [AddCommGroup N₀] [AddCommGroup N₁] [Module R M₀] [Module R M₁] [Module R N₀] [Module R N₁]
  {d : M₀ →ₗ[R] M₁} {d' : N₀ →ₗ[R] N₁} {I : Inclusion d d'} {T : Type*} [AddCommGroup T]
  [Module R T]

/-- The cohomology of the cokernel of an inclusion of complexes with resolutions is finite. -/
theorem Inclusion.Classes.finite (P : I.Classes T) (a : Res d) (b : Res d') :
    Module.Finite R T := by
  let a' : Approx d' := ⟨a.1.cx, I.i₀.comp a.1.ψ₀, I.i₁.comp a.1.ψ₁, fun x ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, I.comm, a.1.comm]⟩
  obtain ⟨f, h, hf⟩ := Approx.exists_lift a' b.1 b.2
  have hf' : ∀ y, b.1.ψ₁ (f.f₁ *ᵥ y) = I.i₁ (a.1.ψ₁ y) + d' (h y) := hf.2
  let π : (Fin a.1.cx.rk₁ → R) × (Fin b.1.cx.rk₀ → R) →ₗ[R] Fin b.1.cx.rk₁ → R :=
    (-(toLin' f.f₁)).coprod (toLin' b.1.cx.d)
  have hπ : Function.Surjective π := by
    intro e
    obtain ⟨m, n, hmn⟩ := I.surjective₁ (b.1.ψ₁ e)
    obtain ⟨y, z, rfl⟩ := a.2.surj₁ m
    obtain ⟨u, hu⟩ := b.2.inj₁ (e - f.f₁ *ᵥ y) (I.i₀ z + n - h y) (by
      rw [map_sub, hmn, hf', map_sub, map_add, map_add, I.comm]
      abel)
    exact ⟨(-y, u), by simp [π, hu, toLin'_apply, mulVec_neg]⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let W := LinearMap.ker π
  have : Module.Finite R W := Module.Finite.of_surjective (M := (Fin a.1.cx.rk₁ → R) × (Fin b.1.cx.rk₀ → R))
    ((LinearMap.id - s.comp π).codRestrict W fun x ↦ by
      simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.comp_apply, map_sub]
      rw [show π (s (π x)) = π x from LinearMap.congr_fun hs (π x), sub_self])
    fun x ↦ ⟨x, Subtype.ext (by simp [LinearMap.mem_ker.1 x.2])⟩
  let g : (Fin a.1.cx.rk₁ → R) × (Fin b.1.cx.rk₀ → R) →ₗ[R] N₀ := (-h).coprod b.1.ψ₀
  have hg : ∀ x : W, g x ∈ Submodule.comap d' (LinearMap.range I.i₁) := by
    rintro ⟨⟨y, u⟩, hx⟩
    have hx' : b.1.cx.d *ᵥ u = f.f₁ *ᵥ y := by
      simpa [W, π, toLin'_apply, neg_add_eq_zero, eq_comm] using hx
    exact ⟨a.1.ψ₁ y, by simp [g, b.1.comm, hx', hf']⟩
  refine Module.Finite.of_surjective (P.cls.comp ((g.comp W.subtype).codRestrict _ hg)) fun t ↦ ?_
  obtain ⟨⟨x, m, hm⟩, rfl⟩ := P.surjective t
  obtain ⟨y, z, rfl⟩ := a.2.surj₁ m
  obtain ⟨u, hu⟩ := b.2.inj₁ (f.f₁ *ᵥ y) (x - I.i₀ z + h y) (by
    rw [hf', map_add, map_sub, ← hm, I.comm, map_add]
    abel)
  obtain ⟨w, hw, hw'⟩ := b.2.surj₀ (x - I.i₀ z + h y - b.1.ψ₀ u) (by
    rw [map_sub, b.1.comm, hu, hf', map_add, map_sub, ← hm, I.comm, map_add]
    abel)
  refine ⟨⟨(y, u + w), by simp [W, π, toLin'_apply, mulVec_add, hu, hw]⟩, ?_⟩
  rw [← sub_eq_zero, LinearMap.comp_apply, ← map_sub]
  refine (P.ker _).2 ⟨-z, ?_⟩
  show I.i₀ (-z) = g (y, u + w) - x
  simp only [g, LinearMap.coprod_apply, LinearMap.neg_apply, map_add, map_neg, hw']
  abel

end DetCohomology
