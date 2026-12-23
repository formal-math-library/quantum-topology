/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Covering.GaugeClassesFinite

/-!
# Families of path transports that become constant on a set

Path transports which are conjugate on the loops inside a set become equal on all paths inside it
after gauge transformations.

## Main result

* `PathTransport.exists_gauge_eq_on`
-/

open Set

namespace PathTransport

variable {X G : Type*} [TopologicalSpace X] [Group G]

/-- Let every point of `N` be joined in `N` to exactly one of the points `x c`, and let `m v c`
conjugate `τ₀` to the transport `τ v` on the loops in `N` at `x c`.  Gauge functions `h v` then
carry the transports `τ v` to transports equal to `τ₀` on the paths in `N`.  They are products of
values of `τ`, `m` and `τ₀`. -/
theorem exists_gauge_eq_on {V C : Type*} {τ : V → PathTransport X G} {τ₀ : PathTransport X G}
    {N : Set X} {x : C → X} (hN : ∀ y ∈ N, ∃! c, JoinedIn N (x c) y) {m : V → C → G}
    (hm : ∀ v c (p : Path (x c) (x c)), (∀ t, p t ∈ N) →
      (τ v).toFun p = m v c * τ₀.toFun p * (m v c)⁻¹) :
    ∃ h : V → X → G, (∀ v a b (p : Path a b), (∀ t, p t ∈ N) →
        ((τ v).gauge (h v)).toFun p = τ₀.toFun p) ∧
      ∀ y, (∀ v, h v y = 1) ∨ ∃ c, ∃ r : Path (x c) y, ∀ v,
        h v y = ((τ v).toFun r)⁻¹ * m v c * τ₀.toFun r := by
  classical
  choose c hc huniq using hN
  let F : V → ∀ c y, JoinedIn N (x c) y → G := fun v c y h =>
    ((τ v).toFun h.somePath)⁻¹ * m v c * τ₀.toFun h.somePath
  refine ⟨fun v y => if hy : y ∈ N then F v (c y hy) y (hc y hy) else 1, fun v a b p hp => ?_,
    fun y => ?_⟩
  · have ha : a ∈ N := by simpa using hp 0
    have hb : b ∈ N := by simpa using hp 1
    have key : ∀ d (hd : JoinedIn N (x d) b), c a ha = d →
        (F v (c a ha) a (hc a ha))⁻¹ * (τ v).toFun p * F v d b hd = τ₀.toFun p := by
      rintro d hd rfl
      have e := hm v _ (((hc a ha).somePath.trans p).trans hd.somePath.symm) fun t => by
        have ht := mem_range_self (f := ((hc a ha).somePath.trans p).trans hd.somePath.symm) t
        rw [Path.trans_range, Path.trans_range, Path.symm_range] at ht
        rcases ht with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
        exacts [hs ▸ (hc a ha).somePath_mem s, hs ▸ hp s, hs ▸ hd.somePath_mem s]
      simp only [map_trans, toFun_symm] at e
      refine Eq.trans ?_ (show (τ₀.toFun (hc a ha).somePath)⁻¹ * (m v (c a ha))⁻¹ *
        ((τ v).toFun (hc a ha).somePath * (τ v).toFun p * ((τ v).toFun hd.somePath)⁻¹) *
          m v (c a ha) * τ₀.toFun hd.somePath = _ by rw [e]; group)
      simp only [F]
      group
    rw [gauge_toFun]
    simp only [dif_pos ha, dif_pos hb]
    exact key _ _ (huniq b hb _ ((hc a ha).trans ⟨p, hp⟩))
  · by_cases hy : y ∈ N
    · exact .inr ⟨_, _, fun v => dif_pos hy⟩
    · exact .inl fun v => dif_neg hy

end PathTransport
