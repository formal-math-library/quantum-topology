/-
The chain maps of a move are one homotopy class.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelLoops

/-!
# The homotopy class of a move

Generic choices change the counts that give the chain maps of an elementary move, and so
`FloerAnalysis.ElementaryMove.IsChainMap` assigns to a move all the maps homotopic to one of these
counts.  By the naturality theorem they make up a single homotopy class.

## Main results

* `FloerAnalysis.ElementaryMove.IsChainMap.congr`: a map homotopic to a chain map of a move is one.
* `FloerAnalysis.ElementaryMove.IsChainMap.iff_areHomotopic`: the chain maps of a move are the maps
  homotopic to any one of them, for every move but a deformation of the data.
-/

open HeegaardFloer StatementNotions FurtherProofs.FloerNaturality
open scoped Manifold ContDiff

namespace FloerAnalysis.ElementaryMove.IsChainMap

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {n n' : FloerVertex X f s} {μ : ElementaryMove n n'} {φ ψ : n.Chains →ₗ[ZMod 2] n'.Chains}

/-- A map homotopic to a chain map of a move is one. -/
theorem congr (h : μ.IsChainMap φ) (e : n.AreHomotopic n' ψ φ) : μ.IsChainMap ψ := by
  cases μ with
  | tautological =>
    obtain ⟨g, hg, hφ⟩ := h
    exact ⟨g, hg, e.trans hφ⟩
  | continuation =>
    obtain ⟨U, hU, T, K, hK, hr, hφ⟩ := h
    exact ⟨U, hU, T, K, hK, hr, e.trans hφ⟩
  | deformation =>
    obtain ⟨T, E, F, F', K, hK, hφ⟩ := h
    exact ⟨T, E, F, F', K, hK, e.trans hφ⟩
  | upper =>
    obtain ⟨G, hG, hd, h⟩ := h
    refine ⟨G, hG, hd, fun J hJ => ⟨(h J hJ).1, fun θ hθ T hT => ?_⟩⟩
    obtain ⟨hK, G', hG', hd', h⟩ := (h J hJ).2 θ hθ T hT
    exact ⟨hK, G', hG', hd', fun K hK => e.trans (h K hK)⟩
  | lower =>
    obtain ⟨G, hG, hd, h⟩ := h
    refine ⟨G, hG, hd, fun J hJ => ⟨(h J hJ).1, fun θ hθ T hT => ?_⟩⟩
    obtain ⟨hK, G', hG', hd', h⟩ := (h J hJ).2 θ hθ T hT
    exact ⟨hK, G', hG', hd', fun K hK => e.trans (h K hK)⟩
  | stabilisation =>
    obtain ⟨hε, g, χ, σ, hp, hχ, hσ, T, F, hF, hr, hφ⟩ := h
    exact ⟨hε, g, χ, σ, hp, hχ, hσ, T, F, hF, hr, e.trans hφ⟩
  | destabilisation =>
    obtain ⟨χ, hχ, h₁, -, h₃, h₄⟩ := h
    exact ⟨χ, hχ, h₁, e.1, (e.comp_right h₁).trans h₃, (e.comp_left h₁).trans h₄⟩

/-- The chain maps of a move are naturality maps, unless the move is a deformation of the data. -/
theorem isNaturalityMap (h : μ.IsChainMap φ) (hμ : ∀ d, μ ≠ .deformation n n' d) :
    IsNaturalityMap n n' φ := by
  cases μ with
  | tautological _ _ d hd =>
    obtain ⟨g, hg, hφ⟩ := h
    exact .diffeomorphism d hd g hg φ hφ
  | continuation => exact .continuation φ h
  | deformation _ _ d => exact (hμ d rfl).elim
  | upper _ _ σ => exact .upper σ φ h
  | lower _ _ σ => exact .lower σ φ h
  | stabilisation _ _ K hs hK ε J' hst hl => exact .stabilisation K hs hK ε J' hst hl φ h
  | destabilisation _ _ K hs hK ε J' hst hl =>
    obtain ⟨χ, hχ, hi⟩ := h
    exact (IsNaturalityMap.stabilisation K hs hK ε J' hst hl χ hχ).symm φ hi

/-- **The class of a move**: the chain maps of a move, unless it is a deformation of the data, are
the maps equivariantly homotopic to any one of them. -/
theorem iff_areHomotopic (h : μ.IsChainMap φ) (hμ : ∀ d, μ ≠ .deformation n n' d) :
    μ.IsChainMap ψ ↔ n.AreHomotopic n' ψ φ :=
  ⟨fun h' => (hasNaturalityMaps s).areHomotopic n n' ψ φ (h'.isNaturalityMap hμ)
    (h.isNaturalityMap hμ), h.congr⟩

end FloerAnalysis.ElementaryMove.IsChainMap
