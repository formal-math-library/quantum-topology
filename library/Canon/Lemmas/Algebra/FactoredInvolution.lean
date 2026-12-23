/-
Exactness of an endomorphism from a factorisation of `1 + τ` for a free involution `τ`.
-/
import Canon.Lemmas.Algebra.FreeTwoGroupExact
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Free involutions that factor through an exact complex

Let `τ` be an involution without fixed points of a set `X`, and let `d` be an endomorphism of the
vector space over the field with two elements with the basis `X` which commutes with `τ`.  If
`1 + τ` factors, up to a homotopy, through a space with an exact endomorphism, then `d` is exact.

## Main results

* `FurtherProofs.FreeTwoGroup.ker_le_range_of_factors`
-/

open Finsupp

namespace FurtherProofs.FreeTwoGroup

/-- An invariant vector is the sum of a vector and its image. -/
theorem exists_eq_add_of_eq_mapDomain {X : Type*} {τ : X → X} (hτ : Function.Involutive τ)
    (hτ' : ∀ x, τ x ≠ x) {v : X →₀ ZMod 2} (hv : v = v.mapDomain τ) :
    ∃ w, v = w + w.mapDomain τ := by
  let r : Setoid X :=
    { r x x' := x' = x ∨ x' = τ x
      iseqv := ⟨fun _ ↦ .inl rfl, fun {x y} h ↦ h.elim (.inl ∘ Eq.symm) fun h ↦ .inr (by
        rw [h, hτ x]), fun {x y z} h h' ↦ by
          rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp [hτ _]⟩ }
  have hp : ∀ x x', (Quotient.mk r x) = Quotient.mk r x' ↔ x' = x ∨ x' = τ x :=
    fun x x' ↦ Quotient.eq
  exact exists_eq_add_of_involution hτ hτ' hp Quotient.mk_surjective v
    ((mapDomain_eq_zero_iff_of_involution hτ hτ' hp Quotient.mk_surjective v).2 hv)

/-- **Exactness from a factorisation of `1 + τ`.**  The maps `f` and `g` are chain maps between `d`
and the exact endomorphism `e`, and they do not see the involution `τ`. -/
theorem ker_le_range_of_factors {X V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {τ : X → X}
    (hτ : Function.Involutive τ) (hτ' : ∀ x, τ x ≠ x)
    {d h : (X →₀ ZMod 2) →ₗ[ZMod 2] X →₀ ZMod 2} {e : V →ₗ[ZMod 2] V}
    {f : (X →₀ ZMod 2) →ₗ[ZMod 2] V} {g : V →ₗ[ZMod 2] X →₀ ZMod 2}
    (hd : ∀ v, d (v.mapDomain τ) = (d v).mapDomain τ)
    (hdd : ∀ x, ∃ c : ZMod 2, d (d (single x 1)) = single x c) (hf : ∀ v, f (d v) = e (f v))
    (hg : ∀ w, g (e w) = d (g w)) (hfτ : ∀ v, f (v.mapDomain τ) = f v)
    (hgτ : ∀ w, (g w).mapDomain τ = g w) (hhτ : ∀ v, h (v.mapDomain τ) = h v)
    (hhτ' : ∀ v, (h v).mapDomain τ = h v)
    (hgf : ∀ v, g (f v) = v + v.mapDomain τ + (d (h v) + h (d v))) (he : e.ker ≤ e.range) :
    d.ker ≤ d.range := by
  let T : (X →₀ ZMod 2) →ₗ[ZMod 2] X →₀ ZMod 2 := lmapDomain _ (ZMod 2) τ
  let K : Submodule (ZMod 2) (X →₀ ZMod 2) := LinearMap.ker (LinearMap.id - T)
  have hKm : ∀ v, K.mkQ v = 0 ↔ v = v.mapDomain τ := fun v ↦
    (Submodule.Quotient.mk_eq_zero K).trans sub_eq_zero
  have hK := fun v ↦ exists_eq_add_of_eq_mapDomain hτ hτ' (v := v)
  have hdK : K ≤ K.comap d := fun v hv ↦
    sub_eq_zero.2 ((congrArg d (sub_eq_zero.1 hv)).trans (hd v))
  refine ker_le_range_of_involution K.mkQ_surjective hKm (fun v hv ↦ hK v ((hKm v).1 hv)) hd
    (sq_apply_sq_of_single hdd) (fun v ↦ K.mapQ_apply K d v)
    (K.mkQ_surjective.forall.2 fun v hv ↦ ?_) (T := T) (e := K.mapQ K d hdK)
  -- `f` and `h` vanish on `d v`
  obtain ⟨w, hw⟩ := hK (d v) ((hKm _).1 hv)
  have h1 : e (f v) = 0 := by rw [← hf, hw, map_add, hfτ, ZModModule.add_self]
  have h2 : h (d v) = 0 := by rw [hw, map_add, hhτ, ZModModule.add_self]
  obtain ⟨u, hu⟩ := he h1
  obtain ⟨s, hs⟩ := hK (g u + h v) (by rw [mapDomain_add, hgτ, hhτ'])
  have h3 : v + v.mapDomain τ = d s + (d s).mapDomain τ := by
    have h4 := hgf v
    rw [← hu, hg, h2, add_zero] at h4
    rw [← hd, ← map_add, ← hs, map_add, h4, add_assoc, ZModModule.add_self, add_zero]
  refine ⟨K.mkQ s, (sub_eq_zero.1 ?_).symm⟩
  refine (map_sub K.mkQ v (d s)).symm.trans ((hKm _).2 ?_)
  have h5 : (v - d s).mapDomain τ = v.mapDomain τ - (d s).mapDomain τ := map_sub T v (d s)
  rw [h5, sub_eq_sub_iff_add_eq_add]
  nth_rw 1 [eq_sub_of_add_eq h3]
  rw [ZModModule.sub_eq_add, add_right_comm, add_assoc (d s), ZModModule.add_self, add_zero,
    add_comm]

end FurtherProofs.FreeTwoGroup
