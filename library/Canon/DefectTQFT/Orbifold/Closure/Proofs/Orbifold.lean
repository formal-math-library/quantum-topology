/-
The orbifold of a theory of a modular category, from dual graphs and weighted balls.
-/
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Removal
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGluing.HalfSurface
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGluing.Values
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Independence
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.OwnerWeights

/-!
# The orbifold of a theory

For a theory of a modular category weightings of triangulations do not change the maps, so the
orbifold exists once dual graphs exist, read their systems and the elementary changes of
triangulations have weighted balls.

## Main results

* `FieldTheoryResults.Orbifold.nonempty_orbifoldRTTheory_of_weightedBalls`: the existence.
-/

open CategoryTheory MonoidalCategory DGGPR DefectTQFT DefectTQFT.SpecialOrbifoldDatum

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

/-- **The orbifold of a theory exists** when dual graphs exist and have the figures of their
systems, and pillows and the balls of the elementary changes have weights. -/
theorem nonempty_orbifoldRTTheory_of_weightedBalls (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (D : SpecialOrbifoldDatum k θ)
    (Z : RTTheory k θ r)
    (hG : ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB S.surface S'.surface)
      (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
      (t : BordismTriangulation W τ τ'), t.IsFull →
      ∃ G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W,
        D.IsDualGraph t G)
    (hfig : ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
      (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
      (t : BordismTriangulation W.toBordismB τ τ')
      (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W.toBordismB),
      D.IsDualGraph t G → ∃ (n : t.toTriangulation.Simplex 3 → Fin 4 → Fin 4 → ℕ)
        (G₀ : CobordismGraph (S := halfDualSurface D S τ) (S' := halfDualSurface D S' τ')
          W.toBordismB), HasDualWeights t n ∧ G.figure = G₀.figure ∧
        (orbifoldData D t n).IsGraphMap (S := halfDualSurface D S τ)
          (S' := halfDualSurface D S' τ') Z.map W.weight
          (Z.map (⟨W.toBordismB, G₀, W.weight⟩ : DecoratedCobordism (halfDualSurface D S τ)
            (halfDualSurface D S' τ'))))
    (hpillow : ∀ σ, HasWeightedPillow D hθ.1.2 σ)
    (hball₀₁ : ∀ σ, HasWeightedBall D hθ.1.2 σ {0, 1})
    (hball₁₄ : ∀ σ, HasWeightedBall D hθ.1.2 σ {1, 4})
    (hball₃₄ : ∀ σ, HasWeightedBall D hθ.1.2 σ {3, 4}) :
    Nonempty (OrbifoldRTTheory D Z) := by
  obtain ⟨Θ, hΘ⟩ := exists_readsSystem D Z hfig
  exact nonempty_orbifoldRTTheory_of_stateSet hθ (FurtherNotions.DualGraph.reducesFoams hθ hr Z) hG hΘ
    (isWeightFree hθ hr Z D)
    fun W τ τ' t t' => stateSet_reversed_eq (hθ := hθ) hr (isWeightFree hθ hr Z D) hpillow
      hball₀₁ hball₁₄ hball₃₄ W τ τ' t t'

end FieldTheoryResults.Orbifold

end
