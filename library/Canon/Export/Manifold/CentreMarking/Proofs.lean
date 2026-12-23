/-
Proof of the marking of a once-punctured closed surface.
-/
import Canon.Export.Manifold.CentreMarking.Statements
import Canon.Bridge.Proofs.Export.Manifold.PuncturedMarking
import Canon.Bridge.Proofs.Export.Manifold.SurfaceType
import Canon.Lemmas.Export.Manifold.LoopWords
import Canon.Lemmas.Export.Manifold.SurfaceRelator

/-!
# Marking a once-punctured surface, proved

The marking exists on a copy of the surface in the lowest universe and is carried back along the
homeomorphism, the letters being relabelled.
-/

noncomputable section

universe u

namespace Export.Manifold

section

-- the statement's path to the ring of complex numbers
attribute [local instance 0] CommCStarAlgebra.toNormedCommRing

open FundamentalGroup
open scoped commutatorElement

/-- Off a suitable puncture the loop about it is the product of commutators of a free basis.

Route: `Export.exists_homeomorph_surface_type` for a copy in `Type`;
`Export.exists_centreMarking_concat`, which is the older
`Canon.CassonHeegaard.exists_centreMarking` on a component, read in concatenation order with the
plane turned over; `Export.concatCongr` carries it back and
`Export.map_pairLetters_prod_commutator` relabels the letters. -/
theorem exists_centreMarking_proved {S : Type u} [TopologicalSpace S] [Nonempty S]
    (hS : TopManifold.IsClosedManifold 2 S) (ho : Nonempty (TopManifold.Orientation 2 S))
    (hπ : ∀ z : S, Nontrivial (FundamentalGroup S z)) :
    ∃ (g : ℕ) (y : S) (φ : ℂ → S), Topology.IsOpenEmbedding φ ∧ φ 0 = y ∧
      ∃ (x b : ({y}ᶜ : Set S)) (θ : FreeGroup (Fin g ⊕ Fin g) ≃* Concat ({y}ᶜ : Set S) x)
        (w : Path x b) (l : Path b b),
        (b : S) = φ 1 ∧
        (∀ t : unitInterval,
          (l t : S) = φ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((t : ℝ) : ℂ)))) ∧
        θ (List.ofFn fun i : Fin g =>
          ⁅(FreeGroup.of (Sum.inl i) : FreeGroup (Fin g ⊕ Fin g)),
            FreeGroup.of (Sum.inr i)⁆).prod = Concat.mk (w.trans (l.trans w.symm)) := by
  obtain ⟨T, _, ⟨e⟩, hT, hoT⟩ := Export.exists_homeomorph_surface_type hS ho
  have : Nonempty T := (inferInstance : Nonempty S).map e
  have hπT : ∀ z : T, Nontrivial (FundamentalGroup T z) := fun z => by
    have := hπ (e.symm z)
    exact (MulEquiv.ofBijective _
      (Export.bijective_map_homeomorph e.symm z)).toEquiv.nontrivial
  obtain ⟨g, y, φ, x, b, θ, w, ℓ, hφ, h0, hb, hℓ, hθ⟩ :=
    Export.exists_centreMarking_concat hT hoT hπT
  let k : ({y}ᶜ : Set T) ≃ₜ ({e.symm y}ᶜ : Set S) := e.symm.subtype fun z => by simp
  refine ⟨g, e.symm y, e.symm ∘ φ, e.symm.isOpenEmbedding.comp hφ, congrArg e.symm h0, k x, k b,
    ((FreeGroup.freeGroupCongr (Export.pairLetters g)).trans θ).trans
      (Export.concatCongr k x),
    w.map k.continuous, ℓ.map k.continuous, congrArg e.symm hb, fun t => ?_, ?_⟩
  · exact congrArg e.symm
      ((hℓ t).trans (congrArg φ (Export.coe_circle_exp_two_pi t)))
  · show Export.concatCongr k x (θ (FreeGroup.map (Export.pairLetters g) _)) = _
    rw [Export.map_pairLetters_prod_commutator,
      show θ (List.ofFn fun i : Fin g => ⁅FreeGroup.of (i, (0 : Fin 2)),
        FreeGroup.of (i, (1 : Fin 2))⁆).prod = _ from hθ,
      Export.concatCongr_mk, Export.concatMk_tie_assoc, Path.map_trans, Path.map_trans,
      ← Path.map_symm]

end

end Export.Manifold

end
