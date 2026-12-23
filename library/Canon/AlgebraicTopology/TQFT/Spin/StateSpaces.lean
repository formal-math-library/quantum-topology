import Canon.AlgebraicTopology.TQFT.Spin

open scoped Manifold ContDiff

/-- A closed spin surface `(Σ, α)`: a closed oriented surface with a spin structure `P → TΣ \ 0`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §8.4, prose, p. 167.
Catalogue: qt-def-hilbert-space-of-a-topological-spin-theory-associated-to-a-s. -/
structure ClosedSpinSurface.{u} where
  /-- The surface `Σ`. -/
  surface : ClosedOrientedManifold.{u} 2
  /-- The total space `P` of the spin structure `α`. -/
  cover : Type u
  [topologicalSpace : TopologicalSpace cover]
  /-- The double covering `P → TΣ \ 0`. -/
  proj : cover → {v : TangentBundle (𝓡 2) surface // v.2 ≠ 0}
  /-- `proj` is a spin structure: a double covering, connected over each `T_x Σ \ 0`. -/
  isSpinStructure : IsSpinStructure (𝓡 2) proj

attribute [instance] ClosedSpinSurface.topologicalSpace
/-- The Hilbert spaces `H_{Σ,α}` of a topological spin theory: finite-dimensional, `ℂ` on the
empty surface, carried unitarily and functorially along orientation-preserving spin
diffeomorphisms (orientation-preserving diffeomorphisms lifted to `P`).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §8.4, prose, p. 167.
Catalogue: qt-def-hilbert-space-of-a-topological-spin-theory-associated-to-a-s. -/
structure SpinStateSpaces.{u} where
  /-- The Hilbert space `H_{Σ,α}`. -/
  space : ClosedSpinSurface.{u} → Type u
  [normedAddCommGroup : ∀ S, NormedAddCommGroup (space S)]
  [innerProductSpace : ∀ S, InnerProductSpace ℂ (space S)]
  /-- Each `H_{Σ,α}` is finite-dimensional. -/
  finiteDimensional : ∀ S, FiniteDimensional ℂ (space S)
  /-- The empty surface gets a line, `H_∅ ≅ ℂ`. -/
  finrank_of_isEmpty : ∀ S : ClosedSpinSurface.{u}, IsEmpty S.surface →
    Module.finrank ℂ (space S) = 1
  /-- The unitary of an orientation-preserving spin diffeomorphism `(f, f')`. -/
  transport : ∀ {S S' : ClosedSpinSurface.{u}} (f : S.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ S'.surface)
    (f' : S.cover ≃ₜ S'.cover), (∀ q, (S'.proj (f' q)).1 = tangentMap (𝓡 2) (𝓡 2) f (S.proj q)) →
      S.surface.orientation.IsPreservedBy S'.surface.orientation f → space S ≃ₗᵢ[ℂ] space S'
  transport_refl : ∀ (S : ClosedSpinSurface.{u}) (h ho),
    transport (Diffeomorph.refl (𝓡 2) S.surface ∞) (Homeomorph.refl S.cover) h ho =
      LinearIsometryEquiv.refl ℂ (space S)
  transport_trans : ∀ {S S' S'' : ClosedSpinSurface.{u}} (f : S.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ S'.surface)
    (f' : S.cover ≃ₜ S'.cover) (g : S'.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ S''.surface)
    (g' : S'.cover ≃ₜ S''.cover) (hf hfo hg hgo h ho),
    transport (f.trans g) (f'.trans g') h ho = (transport f f' hf hfo).trans (transport g g' hg hgo)

attribute [instance] SpinStateSpaces.normedAddCommGroup SpinStateSpaces.innerProductSpace
