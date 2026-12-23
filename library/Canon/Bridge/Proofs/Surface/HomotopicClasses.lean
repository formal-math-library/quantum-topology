/-
Homotopic homeomorphisms of a closed oriented surface.
-/
import Canon.Bridge.Proofs.Manifold.HomotopicOrientation
import Canon.Bridge.Proofs.Surface.HomeoComparison

/-!
# Homotopic homeomorphisms of a closed oriented surface

Preserving the orientation depends only on the homotopy class of a homeomorphism, and so does the
mapping class, in positive genus.

## Main results

* `Manifold.Orientation.homeomorphPreserves_of_homotopic`
* `Surface.ClosedOriented.homeoMod_mk_eq_mk_of_homotopic`
-/

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold.Orientation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- A homeomorphism of a closed surface homotopic to one preserving the orientation preserves
it. -/
theorem homeomorphPreserves_of_homotopic {o : Orientation (𝓡 2) M} {h k : M ≃ₜ M}
    (hh : o.HomeomorphPreserves o h) (hom : (h : C(M, M)).Homotopic (k : C(M, M))) :
    o.HomeomorphPreserves o k :=
  hh.of_homotopic (m := 1) le_rfl hom

end Manifold.Orientation

namespace Surface.ClosedOriented

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ}

/-- Homotopic orientation-preserving homeomorphisms of a closed surface of positive genus have
the same mapping class. -/
theorem homeoMod_mk_eq_mk_of_homotopic (Sg : ClosedOriented S g) (hg : 1 ≤ g)
    {f f' : homeoGroup Sg.orientation (∅ : Set S)}
    (hom : ((f : S ≃ₜ S) : C(S, S)).Homotopic ((f' : S ≃ₜ S) : C(S, S))) :
    (QuotientGroup.mk f : HomeoMod Sg.orientation (∅ : Set S)) = QuotientGroup.mk f' := by
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.connectedSpace
  obtain ⟨d, hd, hfd⟩ := exists_mem_diffeoGroup_isotopicThrough Sg.orientation f.2
  obtain ⟨d', hd', hfd'⟩ := exists_mem_diffeoGroup_isotopicThrough Sg.orientation f'.2
  have h1 : (QuotientGroup.mk f : HomeoMod Sg.orientation (∅ : Set S)) =
      toHomeoMod _ (QuotientGroup.mk ⟨d, hd⟩) := HomeoMod.mk_eq_mk_iff.2 hfd
  have h2 : (QuotientGroup.mk f' : HomeoMod Sg.orientation (∅ : Set S)) =
      toHomeoMod _ (QuotientGroup.mk ⟨d', hd'⟩) := HomeoMod.mk_eq_mk_iff.2 hfd'
  rw [h1, h2]
  refine congrArg _ ?_
  obtain ⟨T, Φ, hΦ, hT⟩ := Sg.exists_model_other
  apply (modEquivOtherOfDiffeomorph Φ hΦ).injective
  refine Canon.MappingClassGroup.mk_eq_mk_of_homotopic hg hT ?_
  have h := ((ContinuousMap.Homotopic.refl (Φ.toHomeomorph : C(S, T.carrier))).comp
    ((hfd.homotopic.symm.trans hom).trans hfd'.homotopic)).comp
      (ContinuousMap.Homotopic.refl (Φ.toHomeomorph.symm : C(T.carrier, S)))
  exact h

end Surface.ClosedOriented

end
