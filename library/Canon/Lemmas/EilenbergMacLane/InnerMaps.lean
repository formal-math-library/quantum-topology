/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.EilenbergMacLane.PointedMaps

/-!
# Self-maps of a `K(G, 1)` that conjugate the fundamental group

A pointed self-map of a `K(G, 1)` that acts on the fundamental group by a conjugation moves no map
from a compact manifold, up to homotopies that may move the base point.

## Main results

* `IsEilenbergMacLaneOneB.homotopic_comp_of_conj`
-/

open FundamentalGroup HomotopyFinite

namespace IsEilenbergMacLaneOneB

variable {X G M : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace M]

/-- **Inner self-maps.**  A pointed self-map that acts on the fundamental group by a conjugation
carries every map from a compact manifold to a homotopic one. -/
theorem homotopic_comp_of_conj (hX : IsEilenbergMacLaneOneB G X) [T2Space M] [CompactSpace M]
    {n : ℕ} [NeZero n] [ChartedSpace (EuclideanHalfSpace n) M] {x : X} {h : C(X, X)} (hx : h x = x)
    (c : Concat X x) (hc : ∀ α, Concat.map h hx α = c * α * c⁻¹) (f : C(M, X)) :
    f.Homotopic (h.comp f) := by
  have key : ∀ {A B a b c d d' : G}, A * d' * B⁻¹ = c * (a * d * b⁻¹) * c⁻¹ →
      d' = (a⁻¹ * c⁻¹ * A)⁻¹ * d * (b⁻¹ * c⁻¹ * B) := fun {A B a b c d d'} h => by
    rw [mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq] at h
    rw [h]
    group
  have := hX.1
  obtain ⟨U, -, hsurj, hinj⟩ := exists_transport_of_mulEquiv x (hX.2 x).1.some
  obtain ⟨N, C, hC, e, r, hr⟩ := exists_retract_gridComplex_halfSpace M n
  obtain ⟨γ, rfl⟩ := c.exists_mk_eq
  have hU : ∀ q : Path x x, U.toFun ((q.map h.continuous).cast hx.symm hx.symm) =
      U.toFun γ * U.toFun q * (U.toFun γ)⁻¹ := fun q => by
    have h₁ := (Concat.map_mk hx q).symm.trans (hc (.mk q))
    rw [Concat.mk_mul_mk, Concat.inv_mk, Concat.mk_mul_mk] at h₁
    rw [U.map_homotopic (Path.Homotopic.Quotient.eq.1
      (congrArg (fun c => FundamentalGroup.toPath c.unop) h₁)), U.map_trans, U.map_trans,
      U.toFun_symm]
  let p : ∀ y, Path x y := PathConnectedSpace.somePath x
  let k : X → G := fun y => (U.toFun (p y))⁻¹ * (U.toFun γ)⁻¹ *
    U.toFun (((p y).map h.continuous).cast hx.symm rfl)
  obtain ⟨H, -⟩ := exists_homotopy_evalAt hsurj hinj (fun y => (hX.2 y).2) hC e r hr f (h.comp f)
    (fun m => k (f m)) (PathTransport.ext' fun {y z} δ => by
      have h₁ := hU (((p (f y)).trans (δ.map f.continuous)).trans (p (f z)).symm)
      have h₂ : U.toFun ((((p (f y)).trans (δ.map f.continuous)).trans (p (f z)).symm).map
          h.continuous |>.cast hx.symm hx.symm) =
          U.toFun ((((p (f y)).map h.continuous).cast hx.symm rfl).trans
            (δ.map (h.comp f).continuous) |>.trans
              (((p (f z)).map h.continuous).cast hx.symm rfl).symm) :=
        U.toFun_congr _ _ fun t => by
          simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
          split_ifs <;> rfl
      rw [h₂, U.map_trans, U.map_trans, U.toFun_symm, U.map_trans, U.map_trans, U.toFun_symm] at h₁
      rw [PathTransport.gauge_toFun]
      change U.toFun (δ.map (h.comp f).continuous) =
        (k (f y))⁻¹ * U.toFun (δ.map f.continuous) * k (f z)
      exact key h₁)
  exact ⟨H⟩

end IsEilenbergMacLaneOneB
