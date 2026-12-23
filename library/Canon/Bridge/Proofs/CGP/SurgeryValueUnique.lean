/-
Two values of the invariant of a compatible triple agree.
-/
import Canon.Bridge.Proofs.CGP.SurgeryReading
import Canon.Bridge.Proofs.CGP.SurgeryValue

/-!
# One value of the invariant

Two computable presentations of one triple, read in space, give one quotient of a value of `F'`
by the normalisation.

## Main results

* `CGP.IsSurgeryValue.eq_of_hasValue`
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace CGP

open AlgebraicTopology QuantumGroup UnrolledSl2 Metric
open RibbonGraphB (isEmbeddingOn_ofCoords3)

universe u

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {T : RibbonGraphB.InManifold (WeightModuleB r) o}

/-- **Two values of the invariant agree.** -/
theorem IsSurgeryValue.eq_of_hasValue [T2Space M] [CompactSpace M] (hval : FiguresHaveValues r)
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x x' : ℂ}
    (hx : IsSurgeryValue r T w x) (hx' : IsSurgeryValue r T w x') : x = x' := by
  obtain ⟨h4, hc, n, L, Tb, φ, Λ, κ, g, α, v, h, hα, hv, rfl⟩ := hx
  obtain ⟨-, -, n', L', Tb', φ', Λ', κ', g', α', v', h', hα', hv', rfl⟩ := hx'
  obtain ⟨X₀, e, he⟩ := exists_smallModel o
  suffices H : ∀ P : RibbonGraphB.InManifold.Drawing (WeightModuleB r) o, P.graph = T →
      v / surgeryNormalization r
          (L.linkingMatrix fun i => (Tb.corePair i).sphereLinkingNumber 0 1) =
        v' / surgeryNormalization r
          (L'.linkingMatrix fun i => (Tb'.corePair i).sphereLinkingNumber 0 1) from
    H _ h.1.1.drawing_graph
  rintro P rfl
  obtain ⟨RP⟩ := P.diagram.exists_realisation
  obtain ⟨θ, hK, hθ, hY⟩ := exists_compatible_colouredTriple he P RP
    (weightLabelling P.diagram.colouring) (fun _ => rfl) hc
  obtain ⟨R⟩ := Λ.exists_realisation
  obtain ⟨R'⟩ := Λ'.exists_realisation
  rw [h.1.1.normalizedValue_eq, h'.1.1.normalizedValue_eq,
    eq_valueWithLoops_of_isColouredValue hval h.1.1 R _ hv,
    eq_valueWithLoops_of_isColouredValue hval h'.1.1 R' _ hv']
  have hG := h.1.1.isReadingGraph (R.withoutAnnuli h.1.1.annular_of_mem) P rfl RP
    (Y := ⟨X₀, _, (RP.embedded (weightLabelling P.diagram.colouring) (P.isEmbeddingOn_comp e.symm)
      P.support_subset_nhd P.diagram.not_isFree_empty).2, θ⟩) e rfl
  have hG' := h'.1.1.isReadingGraph (R'.withoutAnnuli h'.1.1.annular_of_mem) P rfl RP
    (Y := ⟨X₀, _, (RP.embedded (weightLabelling P.diagram.colouring) (P.isEmbeddingOn_comp e.symm)
      P.support_subset_nhd P.diagram.not_isFree_empty).2, θ⟩) e rfl
  refine normalizedValue_eq_of_isReadingGraph h4 he hY hK hθ h hG ?_ h' hG' ?_ hα hα'
  · intro hn
    obtain ⟨ρ, hρ⟩ := (h.2.resolve_left fun hh => hh.1 hn).2
    exact h.1.1.hasProjectiveStrand _ hn hρ
  · intro hn
    obtain ⟨ρ, hρ⟩ := (h'.2.resolve_left fun hh => hh.1 hn).2
    exact h'.1.1.hasProjectiveStrand _ hn hρ

end CGP
