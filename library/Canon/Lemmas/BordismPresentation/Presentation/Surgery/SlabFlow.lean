/-
The lines of a slab from above the critical value to the top end.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Field
import Canon.Lemmas.BordismPresentation.Generation.Handle.Continuity
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.UpperDisc

/-!
# From above the critical value to the top end

In a slab with one critical point the lines of the field carry every point above the critical
value to the top end, continuously, and move every circle there onto a circle of the end without
lowering the function.

## Main results

* `BordismPresentation.Surgery.exists_flowLine_outEnd`: the map to the top end.
* `BordismPresentation.Surgery.sameCircleOn_outEnd_of_flowLine`: circles and their images.
-/

open scoped Manifold ContDiff Topology
open Set Filter BordismB

noncomputable section

namespace BordismPresentation.Surgery

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
  {p : W.carrier} {X : (x : W.carrier) → TangentSpace (𝓡∂ (m + 1)) x}

/-- The inclusion of the outgoing end is an embedding. -/
theorem isClosedEmbedding_outEnd (W : BordismB M N) : Topology.IsClosedEmbedding W.outEnd :=
  W.outEnd.continuous.isClosedEmbedding fun _ _ h =>
    congrArg Prod.snd (W.injective_outCollar h)

/-- A point at the highest level of a slab is on the outgoing end. -/
theorem exists_outEnd_eq
    (hS : Handle.IsSlab (𝓡∂ (m + 1)) (𝓡 m) f X p a b W.inCollar W.outCollar) {x : W.carrier}
    (hx : f x = b) : ∃ y, W.outEnd y = x := by
  obtain ⟨ε, hε, -, -, hcov, -⟩ := hS.top
  obtain ⟨y, hy⟩ := hcov x (by linarith)
  refine ⟨y, ?_⟩
  rw [← hy, show b - f x = 0 by linarith]
  rfl

/-- The points above the critical value of a slab flow, continuously, to the outgoing end. -/
theorem exists_flowLine_outEnd
    (hS : Handle.IsSlab (𝓡∂ (m + 1)) (𝓡 m) f X p a b W.inCollar W.outCollar) :
    ∃ r : C({x : W.carrier // f p < f x}, N.carrier), ∀ x : {x : W.carrier // f p < f x},
      Handle.FlowLine (𝓡∂ (m + 1)) X p (b - f x.1) x.1 (W.outEnd (r x)) := by
  have hend : ∀ x : {x : W.carrier // f p < f x}, ∃ y : N.carrier,
      Handle.FlowLine (𝓡∂ (m + 1)) X p (b - f x) (x : W.carrier) (W.outEnd y) := fun x => by
    obtain ⟨x', hx'⟩ := hS.exists_flowLine_of_apply_gt x.2 (σ := b - f x)
      (by linarith [(hS.mem_Icc x).2]) (by linarith)
    obtain ⟨y, rfl⟩ := exists_outEnd_eq hS (x := x') (by linarith [hS.apply_eq hx'])
    exact ⟨y, hx'⟩
  choose r hr using hend
  exact ⟨⟨r, (isClosedEmbedding_outEnd W).isInducing.continuous_iff.2
    (continuous_iff_continuousAt.2 fun x => hS.continuousAt_end
      (g := fun x : {x : W.carrier // f p < f x} => (x : W.carrier)) (τ := fun x => b - f x)
      continuous_subtype_val.continuousAt
      (continuous_const.sub (hS.continuous.comp continuous_subtype_val)).continuousAt hr)⟩, hr⟩

/-- A circle above the critical value and the circle of the outgoing end to which it flows are
the same above every level below it. -/
theorem sameCircleOn_outEnd_of_flowLine
    (hS : Handle.IsSlab (𝓡∂ (m + 1)) (𝓡 m) f X p a b W.inCollar W.outCollar)
    {σ : C(Circle, W.carrier)} {c : ℝ} (hc : ∀ u, c ≤ f (σ u)) {γ : C(Circle, N.carrier)}
    (hγ : ∀ u, Handle.FlowLine (𝓡∂ (m + 1)) X p (b - f (σ u)) (σ u) (W.outEnd (γ u))) :
    SameCircleOn {x | c ≤ f x} σ (W.outEnd.comp γ) := by
  have hsplit : ∀ q : unitInterval × Circle, ∃ y, Handle.FlowLine (𝓡∂ (m + 1)) X p
      ((q.1 : ℝ) * (b - f (σ q.2))) (σ q.2) y := fun q =>
    let ⟨y, hy, _⟩ := (hγ q.2).exists_split (σ := (q.1 : ℝ) * (b - f (σ q.2)))
      ⟨mul_nonneg q.1.2.1 (hγ q.2).nonneg, mul_le_of_le_one_left (hγ q.2).nonneg q.1.2.2⟩
    ⟨y, hy⟩
  choose Y hY using hsplit
  have hmem : ∀ q, c ≤ f (Y q) := fun q => by
    rw [hS.apply_eq (hY q)]
    linarith [hc q.2, (hY q).nonneg]
  have hYc : Continuous Y := continuous_iff_continuousAt.2 fun q => hS.continuousAt_end
    (g := fun q : unitInterval × Circle => σ q.2)
    (τ := fun q : unitInterval × Circle => (q.1 : ℝ) * (b - f (σ q.2)))
    (σ.continuous.comp continuous_snd).continuousAt
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.sub
        (hS.continuous.comp (σ.continuous.comp continuous_snd)))).continuousAt hY
  have h0 : ∀ u, Y (0, u) = σ u := fun u =>
    hS.unique_right (hY (0, u)) ((Handle.FlowLine.refl (hγ u).ne_left).congr_time (by simp))
  have h1 : ∀ u, Y (1, u) = W.outEnd (γ u) := fun u =>
    hS.unique_right (hY (1, u)) ((hγ u).congr_time (by simp))
  let α : C(Circle, {x | c ≤ f x}) := ⟨fun u => ⟨σ u, hc u⟩, σ.continuous.subtype_mk _⟩
  have hβ : ∀ u, c ≤ f (W.outEnd (γ u)) := fun u => h1 u ▸ hmem (1, u)
  let β : C(Circle, {x | c ≤ f x}) :=
    ⟨fun u => ⟨W.outEnd (γ u), hβ u⟩, (W.outEnd.continuous.comp γ.continuous).subtype_mk hβ⟩
  refine ⟨α, β, fun _ => rfl, fun _ => rfl, .inl ⟨⟨⟨fun q => ⟨Y q, hmem q⟩,
    hYc.subtype_mk _⟩, fun u => Subtype.ext (h0 u), fun u => Subtype.ext (h1 u)⟩⟩⟩

end BordismPresentation.Surgery
