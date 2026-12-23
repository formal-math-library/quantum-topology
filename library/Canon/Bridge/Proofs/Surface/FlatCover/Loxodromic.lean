/-
Pseudo-Anosov mapping classes move the curve graph linearly.
-/
import Canon.Bridge.Proofs.Surface.FlatCover.Universal
import Canon.Lemmas.Surface.FlatCover.Anchor
import Canon.Lemmas.Surface.FlatCover.Crossing.Assembly
import Canon.Lemmas.Surface.FlatCover.Growth
import Canon.Lemmas.Surface.FlatCover.Minimal
import Canon.Surface.CurveGraph.MappingClassAction
import Canon.Surface.PseudoAnosovClass

/-!
# Pseudo-Anosov classes act loxodromically

The square of a pseudo-Anosov homeomorphism lifts to a stretch map of an irreducible flat cover
whose deck transformations of curves fix no cusp.  Such deck transformations are long or anchored,
long ones cross anchored ones, and none is arbitrarily long, so the curve graph is moved
linearly.

* `Surface.IsPseudoAnosovClass.exists_linear_le_dist`: the linear growth.
-/

open Filter Topology Set
open scoped Manifold

namespace Surface

variable {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {ι : S → Sbar} {g n : ℕ}

/-- **A pseudo-Anosov class moves a vertex linearly.** -/
theorem IsPseudoAnosovClass.exists_linear_le_dist [IsManifold (𝓡 2) 1 S]
    {o : Manifold.Orientation (𝓡 2) S} {f : HomeoMod o (∅ : Set S)}
    (hf : IsPseudoAnosovClass ι f) (hS : IsPuncturedSurface ι g n) (hgn : 5 ≤ 3 * g + n)
    (hG : (curveGraph S).Connected) :
    ∃ (α : EssentialCurveClass S) (a b : ℝ), 0 < a ∧
      ∀ k : ℕ, a * k - b ≤ (curveGraph S).dist α (curveGraphAction o (f ^ (2 * k)) α) := by
  obtain ⟨-, φ', rfl, -, c, F, hc, hφ⟩ := hf
  set φ : S ≃ₜ S := φ'.1
  suffices ∃ (α : EssentialCurveClass S) (a b : ℝ), 0 < a ∧
      ∀ k : ℕ, a * k - b ≤ (curveGraph S).dist α ((curveGraphMap S (φ * φ) ^ k) α) by
    obtain ⟨α, a, b, ha, h⟩ := this
    refine ⟨α, a, b, ha, fun k => ?_⟩
    rw [pow_mul, map_pow, map_pow, pow_two,
      show curveGraphAction o φ' = curveGraphMap S φ from rfl, ← map_mul]
    exact h k
  obtain ⟨X, tX, G, gG, act, p, hp, hsc, hlpc, ht2, htf, D, Φ, θ, hΦ, hst, hst', hns, hns', hnl,
    hnl', hne, hcusp⟩ := hS.exists_flatCover_stretch hgn hc hφ
  have := hS.1.t2Space
  have : T2Space S := hS.2.1.isEmbedding.t2Space
  have := hp.toContinuousConstSMul
  have P : D.IsIrreducible := ⟨hns, hnl, FlatCover.isMinimal_of_noSaddle hns hnl, hns', hnl',
    FlatCover.isMinimal_of_noSaddle hns' hnl'⟩
  have h1 : ∀ v, ∀ γ ∈ deckSet G p v, γ ≠ 1 := fun v γ hγ e =>
    not_isOfFinOrder_of_mem_deckSet hp hS hγ (e ▸ IsOfFinOrder.one)
  have hfix : ∀ v, ∀ γ ∈ deckSet G p v, ∀ q, D.point q = none → ¬ D.Fixes γ q :=
    fun v γ hγ q hq => not_fixes_of_mem_deckSet hp hS (by omega) (hcusp q hq) hγ
  -- the two structures
  have hboth : ∀ D' : FlatCover G X, D' = D ∨ D' = D.rotate → Nonempty D'.Special ∧
      D'.IsIrreducible ∧ ∀ v, ∀ γ ∈ deckSet G p v, ∀ q, D'.point q = none → ¬ D'.Fixes γ q := by
    rintro D' (rfl | rfl)
    exacts [⟨hne, P, hfix⟩,
      ⟨hne, P.rotate, fun v γ hγ q hq h => hfix v γ hγ q hq (FlatCover.fixes_rotate.1 h)⟩]
  refine FlatCover.exists_linear_le_dist_of_dichotomy (decks := deckSet G p) hG
    (curveGraphMap S (φ * φ)) (one_lt_pow₀ hc two_ne_zero) hst hst' (deckSet_nonempty hp)
    (fun v γ hγ => map_mem_deckSet (φ := φ * φ) hΦ hst.1 hγ)
    (fun v γ hγ => symm_map_mem_deckSet (φ := φ * φ) hΦ hst.1 hγ)
    (fun v w hvw α hα β hβ => exists_disjoint_lines hp hvw hα hβ)
    (fun v γ hγ δ hδ => exists_conj_eq_of_mem_deckSet hp hγ hδ)
    (fun D' hD' => ?_)
    (fun ε hε => FlatCover.exists_inter_nonempty_of_hLong_vAnchor P hε) (fun D' hD' v γ _ => ?_)
  · obtain ⟨-, P', hfix'⟩ := hboth D' hD'
    obtain ⟨ε₀, hε₀, h⟩ :=
      FlatCover.exists_anchor_threshold P' fun γ hγ => not_isOfFinOrder_of_isMulTorsionFree hγ
    refine ⟨ε₀, hε₀, fun ε hε v γ hγ => ?_⟩
    rcases h ε hε γ (h1 v γ hγ) with h | h | ⟨q, hq, hf⟩
    exacts [Or.inl h, Or.inr h, absurd hf (hfix' v γ hγ q hq)]
  · obtain ⟨hne', P', -⟩ := hboth D' hD'
    exact FlatCover.exists_not_hLong P' γ

end Surface
