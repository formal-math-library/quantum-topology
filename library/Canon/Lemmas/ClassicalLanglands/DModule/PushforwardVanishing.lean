import Canon.ClassicalLanglands.DModule.PushforwardModule
import Canon.Lemmas.ClassicalLanglands.DModule.TransferCharts
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.Translation

/-!
# Vanishing of pushforwards along closed immersions

Near a point of a closed subscheme the pushforward of a D-module contains a copy of the module. So
the module vanishes wherever its pushforward does.

## Main results

* `ClassicalLanglands.isZeroOn_of_isZeroOn_pushforwardDModule`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left]

/-- **A module vanishes where its pushforward along a closed immersion does.** -/
theorem isZeroOn_of_isZeroOn_pushforwardDModule
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)} {W : Y.left.Opens}
    (h : IsZeroOn ((pushforwardDModule g).obj N) W) : IsZeroOn N (g.left ⁻¹ᵁ W) := by
  refine fun V hV => subsingleton_of_forall_eq (0 : DSections N V) fun s =>
    dSections_ext_nhds fun z hz => ?_
  have hcoborder : ⊤ ≤ g.left.coborderRange := fun y _ =>
    (coborder_eq_univ_iff.2 g.left.isClosedEmbedding.isClosed_range).ge (Set.mem_univ y)
  obtain ⟨O, hO, hOV⟩ := g.left.isEmbedding.isInducing.isOpen_iff.1 V.isOpen
  obtain ⟨U, hU, hzU, hUO, hbot | ⟨hA, -, r, d, c, hker⟩⟩ :=
    exists_adapted_affineOpen g (W := W ⊓ ⟨O, hO⟩) (le_top.trans hcoborder)
      ⟨hV hz, hOV.ge hz⟩
  · exact absurd (show z ∈ g.left ⁻¹ᵁ U from hzU) (hbot ▸ id)
  · obtain ⟨j, hj, -⟩ :=
      isGeneratedAlong_pushforwardModules g N hU hA (le_top.trans hcoborder) c hker
    exact ⟨_, fun y hy => hOV.le (hUO hy).2, hzU,
      hj ((h U fun y hy => (hUO hy).1).elim _ _)⟩

end ClassicalLanglands

end
