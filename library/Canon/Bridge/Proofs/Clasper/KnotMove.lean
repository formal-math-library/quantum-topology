/-
Simple moves of knot types as simple moves of knots of space, from the two chart models.
-/
import Canon.Bridge.Proofs.Clasper.Assemble.For
import Canon.Bridge.Proofs.Clasper.Model.ForthTame

/-!
# Simple moves of knot types from the models of the maps

The translations which `Clasper.Link.exists_isSimpleCMove_of_models` asks for follow from maps of
the models in both directions.

## Main results

* `Clasper.Link.exists_isSimpleCMove_of_starModel`: simple moves of knot types are simple moves of
  knots of space, given maps of the models.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Clasper.Link

open Canon.Clasper (Constituent)

variable {P₀ : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}

/-- A simple move between knot types is realised by simple strict tree surgery in star charts,
given maps of the models in both directions, the one on disk-leaves keeping the axis. -/
theorem exists_isSimpleCMove_of_starModel {m : StarModel}
    {ψ : Constituent → SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)} (hm : m.IsCarrying ψ)
    (haxis : ∀ p ∈ m.body .diskLeaf,
      (m.bodyMap .diskLeaf p 0 = 0 ∧ m.bodyMap .diskLeaf p 1 = 0) ↔ p.2 = 0)
    (fm : ForthModel) {k : ℕ} {κ κ' : Canon.KnotType} (h : Canon.IsSimpleCkMove k κ κ') :
    ∃ L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      L.toPeriodOneKnot.type = κ ∧ L'.toPeriodOneKnot.type = κ' ∧
        (ofLink L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P₀ 1).IsSimpleCMove
          (Manifold.Orientation.euclidean 3) k (ofLink L') := by
  refine exists_isSimpleCMove_of_models (fun L G hT hS hs => ?_)
    (fun γ G₁ U τ hT hS hU hl => fm.exists_gluing_id_off hT hS.1 hU hl) h
  have hc : (ofLink L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P₀ 1).carrier = L.carrier := by
    rw [carrier_eq_toLink_carrier, toLink_ofLink]
  obtain ⟨G₁, U, τ, D, e, h1, -, h2, -, h3, h4, -, h5, -, h6, h7⟩ :=
    m.exists_starTree (γ := (ofLink L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P₀ 1).carrier)
      hm haxis G hT hS.1 (hc ▸ hs)
  exact ⟨G₁, U, τ, D, e, h1, (h3 hS).1, h2, (h3 hS).2, h4, h5, h7, hc ▸ h6⟩

end Clasper.Link

end
