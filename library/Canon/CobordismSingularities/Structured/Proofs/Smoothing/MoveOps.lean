import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothFamilies
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.StandardSequences

/-!
# Operations on moves

A move restricts to fewer parameters, is again one in more coordinates, and depends only on its
values on the doubles.

## Main results

* `IsMove.mono`, `IsMove.mono_dim`, `IsMove.congr`.
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {n k l : ℕ} {X : StructuredSingularityDatum n (k + 1)}
  {u : ExtSimplex l → X.topBundle.Base} {C C' : Set (ExtSimplex l)} {N N' : ℕ}
  {σ σ' : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ}

/-- A move restricts to fewer parameters. -/
theorem IsMove.mono (h : IsMove X u C N σ) (hC : C' ⊆ C) : IsMove X u C' N σ where
  le := h.le
  smooth j s₀ hs₀ := by
    obtain ⟨U, hU, hsU, M, Ψ, hkM, hΨ, hr⟩ := h.smooth j s₀ (hC hs₀)
    exact ⟨U, hU, hsU, M, Ψ, hkM, hΨ.mono (inter_subset_inter_right _ hC),
      fun s hs ↦ hr s ⟨hs.1, hC hs.2⟩⟩
  injOn j s hs := h.injOn j s (hC hs)
  support j s hs := h.support j s (hC hs)
  bounded := by
    obtain ⟨R, hR⟩ := h.bounded
    exact ⟨R, fun j s hs ↦ hR j s (hC hs)⟩
  flip j s hs := h.flip j s (hC hs)
  sign j s hs := h.sign j s (hC hs)
  bands := by
    obtain ⟨ε, hc, hpos, hb⟩ := h.bands
    exact ⟨ε, hc.mono hC, fun s hs ↦ hpos s (hC hs), fun s hs ↦ hb s (hC hs)⟩

/-- A move is one in more coordinates. -/
theorem IsMove.mono_dim (h : IsMove X u C N σ) (hN : N ≤ N') : IsMove X u C N' σ where
  le := h.le.trans hN
  smooth j s₀ hs₀ := by
    obtain ⟨U, hU, hsU, M, Ψ, hkM, hΨ, hr⟩ := h.smooth j s₀ hs₀
    refine ⟨U, hU, hsU, M, fun s e ↦ padTo N N' (Ψ s e), hkM, hΨ.comp_left _,
      fun s hs ↦ ⟨(hr s hs).1, fun e he ↦ ?_⟩⟩
    obtain ⟨hv, hinj⟩ := (hr s hs).2 e he
    refine ⟨hv.trans (extendZero_padTo_of_le hN _).symm, fun v hv' hd ↦ hinj v hv' ?_⟩
    have hd' := ((padTo N N').hasFDerivAt.comp e
      ((((hΨ.1 s hs).differentiable (by simp)) e).hasFDerivAt)).fderiv
    change fderiv ℝ (padTo N N' ∘ Ψ s) e v = 0 at hd
    rw [hd'] at hd
    exact (padTo_padTo hN _).symm.trans ((congrArg (padTo N' N) hd).trans (map_zero _))
  injOn := h.injOn
  support j s hs e he p hp :=
    h.support j s hs e he p (hp.imp_right fun hp ↦ hN.trans hp)
  bounded := h.bounded
  flip := h.flip
  sign := h.sign
  bands := h.bands

/-- A move depends only on its values on the doubles. -/
theorem IsMove.congr (h : IsMove X u C N σ)
    (he : ∀ j, ∀ s ∈ C, EqOn (σ' j s) (σ j s) (doublePoints X j (u s))) :
    IsMove X u C N σ' where
  le := h.le
  smooth j s₀ hs₀ := by
    obtain ⟨U, hU, hsU, M, Ψ, hkM, hΨ, hr⟩ := h.smooth j s₀ hs₀
    exact ⟨U, hU, hsU, M, Ψ, hkM, hΨ, fun s hs ↦ ⟨(hr s hs).1, fun e hm ↦
      ⟨(he j s hs.2 hm).trans ((hr s hs).2 e hm).1, ((hr s hs).2 e hm).2⟩⟩⟩
  injOn j s hs := (h.injOn j s hs).congr (he j s hs).symm
  support j s hs e hm p hp := by rw [he j s hs hm]; exact h.support j s hs e hm p hp
  bounded := by
    obtain ⟨R, hR⟩ := h.bounded
    exact ⟨R, fun j s hs e hm p ↦ by rw [he j s hs hm]; exact hR j s hs e hm p⟩
  flip j s hs e hm p hp := by
    rw [he j s hs (update_neg_mem_doublePoints X hp hm), he j s hs hm]
    exact h.flip j s hs e hm p hp
  sign j s hs e hm p hp h0 := by rw [he j s hs hm]; exact h.sign j s hs e hm p hp h0
  bands := by
    obtain ⟨ε, hc, hpos, hb⟩ := h.bands
    refine ⟨ε, hc, hpos, fun s hs i j hij e hm ↦ ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩⟩
    · obtain ⟨⟨hm', hv⟩, hs'⟩ := (hb s hs i j hij e hm).1 hlt
      rw [he i.succ s hs hm', he j s hs hm]
      refine ⟨⟨hm', hv⟩, fun a ha ↦ ?_⟩
      obtain ⟨hma, hva⟩ := hs' a ha
      rw [he j s hs hma]
      exact ⟨hma, hva⟩
    · rw [he j s hs hm]
      exact (hb s hs i j hij e hm).2 hle

end CobordismSingularities.StrataSmoothing
