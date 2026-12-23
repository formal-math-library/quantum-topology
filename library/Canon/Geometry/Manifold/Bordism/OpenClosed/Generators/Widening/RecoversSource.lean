import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Canon.Geometry.Manifold.Bordism.OpenClosed.Generators.Sanity

open Set Topology Manifold
open scoped ContDiff
noncomputable section
universe u v
local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
open OpenClosedGeneratorsSanity

namespace OpenClosedGeneratorsSanity

/-- Under the source's hypotheses (any colour set `S`, any `S`-coloured open-closed cobordism),
`windowNumber` is the count of the components of `∂₁C` coloured `s` homeomorphic to `Circle`
whenever those components are finitely many: it is then their count `encard`; the junk value `0`
of `Set.ncard` is read only when they are infinitely many, which the print never meets (a compact
`⟨2⟩`-manifold has finitely many boundary components; that proof is not had here). This theorem unfolds
the definition by two facts of `Set.ncard`; it compares nothing with the source's count.
See more: Lauda–Pfeiffer, Open-closed strings, Definition 3.4(2).
Catalogue: qt-def-window-number. -/
theorem windowNumber_guard {S : Type v} (C : OpenClosedCobordism.{u} S) (s : S) :
    let W := {c : ConnectedComponents (C.faces.face 1) | C.colouring c = s ∧
      ∃ x, ConnectedComponents.mk x = c ∧ Nonempty (connectedComponent x ≃ₜ Circle)}
    (W.Finite → (C.windowNumber s : ℕ∞) = W.encard) ∧ (W.Infinite → C.windowNumber s = 0) :=
  ⟨fun h => h.cast_ncard_eq, fun h => h.ncard⟩

/-- Under the source's hypotheses, every component of `∂₁C` coloured `s` that is diffeomorphic to
`S¹` (the image of a smooth embedding of Mathlib's `Circle`, an immersion and a topological
embedding) is counted by `windowNumber`: their number is at most `ω(C)(s)`, unless `∂₁C` has
infinitely many circle components coloured `s` (the junk case of `windowNumber_guard`). The
converse, that a component homeomorphic to a circle is a smoothly embedded circle, is not shown
here (a theorem of the literature: the classification of compact `1`-manifolds).
See more: Lauda–Pfeiffer, Open-closed strings, Definition 3.4(2).
Catalogue: qt-def-window-number. -/
theorem encard_smoothCircles_le_windowNumber {S : Type v} (C : OpenClosedCobordism.{u} S)
    (s : S) :
    {c : ConnectedComponents (C.faces.face 1) | C.colouring c = s ∧
      ∃ φ : Circle → C.carrier, IsSmoothEmbedding (𝓡 1) (𝓠 2) ∞ φ ∧
        ∃ x, ConnectedComponents.mk x = c ∧ range φ = Subtype.val '' connectedComponent x}.encard ≤
      C.windowNumber s ∨
    {c : ConnectedComponents (C.faces.face 1) | C.colouring c = s ∧
      ∃ x, ConnectedComponents.mk x = c ∧ Nonempty (connectedComponent x ≃ₜ Circle)}.Infinite := by
  have hsub : {c : ConnectedComponents (C.faces.face 1) | C.colouring c = s ∧
      ∃ φ : Circle → C.carrier, IsSmoothEmbedding (𝓡 1) (𝓠 2) ∞ φ ∧
        ∃ x, ConnectedComponents.mk x = c ∧ range φ = Subtype.val '' connectedComponent x} ⊆
      {c : ConnectedComponents (C.faces.face 1) | C.colouring c = s ∧
      ∃ x, ConnectedComponents.mk x = c ∧ Nonempty (connectedComponent x ≃ₜ Circle)} := by
    rintro c ⟨hc, φ, hφ, x, hx, hr⟩
    refine ⟨hc, x, hx, ⟨?_⟩⟩
    let g : connectedComponent x → C.carrier := fun p => (p.1 : C.carrier)
    have hg : IsEmbedding g := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    have hrg : range g = range φ := by
      rw [hr]
      ext q
      simp [g]
    exact hg.toHomeomorph.trans ((Homeomorph.setCongr hrg).trans
      hφ.isEmbedding.toHomeomorph.symm)
  by_cases hW : {c : ConnectedComponents (C.faces.face 1) | C.colouring c = s ∧
      ∃ x, ConnectedComponents.mk x = c ∧ Nonempty (connectedComponent x ≃ₜ Circle)}.Finite
  · left
    rw [(windowNumber_guard C s).1 hW]
    exact encard_le_encard hsub
  · exact Or.inr hW

end OpenClosedGeneratorsSanity

end
