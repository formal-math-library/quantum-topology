/-
The chambers of a pattern on an irreducible manifold.
-/
import Canon.Bridge.Proofs.Manifold3.ColourCover.HalfSpaces
import Canon.Bridge.Proofs.Manifold3.ColourCover.InteriorBall
import Canon.Lemmas.Manifold3.ColourCover.Chambers.Absorption
import Canon.Lemmas.Port.Topology.CoveringLocallyCompact

/-!
# The chambers of a pattern on an irreducible manifold

For a pattern on a compact orientable irreducible manifold the chambers over a simply connected
cover are simply connected, their interior is space, and the interior of the manifold covers
that of the colour cover homotopically to the first copy.

## Main results

* `Manifold3.ColourPattern.simplyConnectedSpace_chambers_of_irreducible`
* `Manifold3.ColourPattern.nonempty_homeomorph_interior_chambers_of_irreducible`
* `Manifold3.ColourPattern.exists_coveringMap_interior_of_irreducible`
-/

noncomputable section

open Set Topology TopManifold

namespace Manifold3.ColourPattern

variable {N W : Type} [TopologicalSpace N] [CompactSpace N] [ConnectedSpace N] [TopologicalSpace W]
  [SimplyConnectedSpace W] [LocallyPathConnectedSpace W] {P : ColourPattern N} {p : W → N}

/-- Absorption for a pattern on an irreducible manifold. -/
theorem exists_homeomorph_interior_of_irreducible (hN : IsTopologicalManifold 3 N)
    (hor : Canon.IsOrientableManifold 3 N) (hirr : IsIrreducible N) (hp : IsCoveringMap p)
    (hps : Function.Surjective p) (hcol : ∀ b, ∃ f, P.colour f = b) (K : Set N) (hK : IsCompact K)
    (hKd : Disjoint K (boundary 3 N)) :
    ∃ T : ↥(boundary 3 N)ᶜ ≃ₜ ↥(P.rootCover p ⁻¹' (boundary 3 P.Cover)ᶜ),
      ∀ w (h : p w ∉ boundary 3 N), p w ∈ K →
        (T ⟨p w, h⟩).1 = P.toRoot p (P.chamber p 1 w) := by
  have := hN.t2Space
  have := hN.secondCountableTopology
  have := IsCoveringMap.t2Space hp
  have := Port.secondCountableTopology_of_isCoveringMap hp
  have := Port.locallyCompactSpace_of_isCoveringMap hp
  exact exists_homeomorph_interior_of_halfSpaces hp hps hcol hN
    (hasHalfSpaces hN hor hirr hp hps hcol) K hK hKd

/-- **The chambers over an irreducible manifold are simply connected.** -/
theorem simplyConnectedSpace_chambers_of_irreducible (hN : IsTopologicalManifold 3 N)
    (hor : Canon.IsOrientableManifold 3 N) (hirr : IsIrreducible N) (hp : IsCoveringMap p)
    (hps : Function.Surjective p) (hcol : ∀ b, ∃ f, P.colour f = b) :
    SimplyConnectedSpace (P.Chambers p) :=
  have := hN.t2Space
  have := IsCoveringMap.t2Space hp
  simplyConnectedSpace_chambers hN hp hps hcol
    (exists_homeomorph_interior_of_irreducible hN hor hirr hp hps hcol)

/-- **The interior of the chambers over an irreducible manifold is space.** -/
theorem nonempty_homeomorph_interior_chambers_of_irreducible (hN : IsTopologicalManifold 3 N)
    (hor : Canon.IsOrientableManifold 3 N) (hirr : IsIrreducible N) (hp : IsCoveringMap p)
    (hps : Function.Surjective p) (hcol : ∀ b, ∃ f, P.colour f = b) :
    Nonempty (EuclideanSpace ℝ (Fin 3) ≃ₜ ↥(P.toCover p ⁻¹' (boundary 3 P.Cover)ᶜ)) := by
  have := hN.t2Space
  have := IsCoveringMap.t2Space hp
  obtain ⟨f, -⟩ := hcol true
  obtain ⟨e, -, hef⟩ := P.exists_disc f
  exact nonempty_homeomorph_interior_chambers hN hor hirr
    ⟨e ⟨0, by simp⟩, P.face_subset f (hef ▸ mem_range_self _)⟩ hp hps hcol
    (exists_homeomorph_interior_of_irreducible hN hor hirr hp hps hcol)

/-- **The interior of an irreducible manifold covers the interior of its colour cover.** -/
theorem exists_coveringMap_interior_of_irreducible (hN : IsTopologicalManifold 3 N)
    (hor : Canon.IsOrientableManifold 3 N) (hirr : IsIrreducible N) (hp : IsCoveringMap p)
    (hps : Function.Surjective p) (hcol : ∀ b, ∃ f, P.colour f = b) :
    ∃ c : C(↥(boundary 3 N)ᶜ, ↥(boundary 3 P.Cover)ᶜ), IsCoveringMap c ∧
      ((⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(boundary 3 P.Cover)ᶜ, P.Cover)).comp c).Homotopic
        ⟨fun x => Cover.mk P x.1 fun _ => false,
          P.continuous_mk.comp (continuous_subtype_val.prodMk continuous_const)⟩ :=
  have := hN.t2Space
  have := IsCoveringMap.t2Space hp
  exists_coveringMap_interior hN hp hps hcol
    (exists_homeomorph_interior_of_irreducible hN hor hirr hp hps hcol)

end Manifold3.ColourPattern

end
