/-
Path transports determined by loops and by one path to every point.
-/
import Canon.Lemmas.Covering.GaugeClassesFinite
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Comparing two path transports on loops

Two path transports on a space agree when they agree on the loops at one point and on one path
from that point to each point.  The classes of loops on which they agree form a subgroup of the
fundamental group.

## Main results

* `PathTransport.eq_of_apply_loop_eq_of_apply_path_eq`
* `PathTransport.exists_equalizer`
-/

universe u v

namespace PathTransport

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

/-- Agreement on the loops at a point and on one path to every point is equality. -/
theorem eq_of_apply_loop_eq_of_apply_path_eq (τ τ' : PathTransport X G) (x₀ : X)
    (h : ∀ γ : Path x₀ x₀, τ.toFun γ = τ'.toFun γ)
    (hp : ∀ y, ∃ p : Path x₀ y, τ.toFun p = τ'.toFun p) : τ = τ' := by
  refine ext' fun {a b} γ => ?_
  obtain ⟨p, hp'⟩ := hp a
  obtain ⟨q, hq'⟩ := hp b
  have h1 := h ((p.trans γ).trans q.symm)
  rw [τ.map_trans, τ.map_trans, τ'.map_trans, τ'.map_trans, toFun_symm, toFun_symm, hp', hq',
    mul_left_inj, mul_right_inj] at h1
  exact h1

/-- The classes of the loops on which two transports agree form a subgroup. -/
theorem exists_equalizer (τ τ' : PathTransport X G) (x₀ : X) :
    ∃ H : Subgroup (FundamentalGroup X x₀), ∀ γ : Path x₀ x₀,
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∈ H ↔
        τ.toFun γ = τ'.toFun γ := by
  let f : PathTransport X G → FundamentalGroup X x₀ → G := fun σ g =>
    Quotient.lift (fun γ : Path x₀ x₀ => σ.toFun γ) (fun _ _ hγ => σ.map_homotopic hγ)
      (FundamentalGroup.toPath g)
  have hf : ∀ (σ : PathTransport X G) (γ : Path x₀ x₀),
      f σ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = σ.toFun γ :=
    fun _ _ => rfl
  have hmul : ∀ (σ : PathTransport X G) g g', f σ (g * g') = f σ g' * f σ g := by
    intro σ g g'
    obtain ⟨α, hα⟩ := Path.Homotopic.Quotient.mk_surjective g
    obtain ⟨β, hβ⟩ := Path.Homotopic.Quotient.mk_surjective g'
    subst hα hβ
    exact σ.map_trans β α
  have hone : ∀ σ : PathTransport X G, f σ 1 = 1 := fun σ => σ.map_refl x₀
  refine ⟨{ carrier := {g | f τ g = f τ' g}
            mul_mem' := fun {g g'} hg hg' => by
              show f τ (g * g') = f τ' (g * g')
              rw [hmul, hmul, hg, hg']
            one_mem' := (hone τ).trans (hone τ').symm
            inv_mem' := fun {g} hg => by
              show f τ g⁻¹ = f τ' g⁻¹
              have h1 : ∀ σ : PathTransport X G, f σ g⁻¹ = (f σ g)⁻¹ := fun σ =>
                eq_inv_of_mul_eq_one_right (by rw [← hmul, inv_mul_cancel, hone])
              rw [h1, h1, hg] }, fun γ => ?_⟩
  rw [← hf τ γ, ← hf τ' γ]
  rfl

end PathTransport
