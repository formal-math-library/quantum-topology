/-
Tests for the systems that a surface diagram induces on its decomposed diagram.
-/
import Canon.Models.FurtherNotions.SuturedFloer.StripDiagram
import Canon.FurtherNotions.InducedSystem
import Canon.Sutured.Floer.DecomposedDiagram.Sanity
import Canon.Sutured.Floer.InducedOrientation.Sanity

/-!
# Tests for induced systems of orientations

For the empty region a system induces itself, and systems induced by one system agree on all rigid
disks with a holomorphic image.  When the counted disks of the two diagrams correspond, as in the
source, an induced system counts them with the same signs.  For balanced diagrams the systems are
those induced through the projection.

On a diagram with two rigid disks a system that changes one of the signs is not induced.  For the
same diagram cut along a strip, which has two copies in the decomposed diagram, every system induces
one, and not every system is induced.  One of the disks crosses the strip, and it is not enough that
the disks that miss the strip have the signs of their images.
-/

namespace FurtherNotions.InducedSystemSanity

open scoped Manifold ContDiff
open Function Set Metric HeegaardFloer SymmetricProductSpace Sutured

noncomputable section

section General

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d d' : ℕ}
  {α β : Fin d → Set S} {α' β' : Fin d' → Set S'} {T : SurfaceFloerData α β}
  {T' : SurfaceFloerData α' β'} {Q : DecomposedDiagram α β α' β'}

/-- For the empty region every system is induced by itself. -/
theorem isInducedSystem_ofEmpty (or : CoherentOrientation T.paths (torus α) (torus β)) :
    (DecomposedDiagramSanity.ofEmpty α β).IsInducedSystem or or := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨x', hx'⟩ ⟨y', hy'⟩ φ φ' - u hu u' hu' huu' ε
  obtain rfl : u = u' := ContinuousMap.ext fun z =>
    SymmetricProductSpace.ext ((huu' z).trans (Multiset.map_id _))
  obtain ⟨-, hW, rfl, -⟩ := hu
  obtain ⟨-, hW', rfl, -⟩ := hu'
  obtain rfl : x = x' := (hW.1 ⟨-Complex.I, by simp⟩ rfl).symm.trans (hW'.1 _ rfl)
  obtain rfl : y = y' := (hW.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans (hW'.2.1 _ rfl)
  rfl

/-- Systems induced by one system agree on every rigid disk with a holomorphic image. -/
theorem hasDiskSign_iff {or : CoherentOrientation T.paths (torus α) (torus β)}
    {or₁ or₂ : CoherentOrientation T'.paths (torus α') (torus β')}
    (h₁ : Q.IsInducedSystem or or₁) (h₂ : Q.IsInducedSystem or or₂) {x y : ↥(torus α ∩ torus β)}
    {x' y' : ↥(torus α' ∩ torus β')}
    {φ : WhitneyClass (torus α) (torus β) (x : SymmetricProductSpace S d) y}
    {φ' : WhitneyClass (torus α') (torus β') (x' : SymmetricProductSpace S' d') y'}
    (hφ' : IsMaslovIndex α' β' φ' 1) {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) _ _ _ _ φ)
    {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' d')}
    (hu' : u' ∈ moduliSpace 𝓘(ℝ, Fin d' → ℂ) (complexStructurePath _) _ _ _ _ φ')
    (huu' : ∀ z, points (u z) = (points (u' z)).map Q.proj) (ε : ℤ) :
    or₁.HasDiskSign (complexStructurePath _) φ' {v | IsTranslate u' v} ε ↔
      or₂.HasDiskSign (complexStructurePath _) φ' {v | IsTranslate u' v} ε :=
  (h₁ x y x' y' φ φ' hφ' u hu u' hu' huu' ε).trans (h₂ x y x' y' φ φ' hφ' u hu u' hu' huu' ε).symm

/-- A disk has under an induced system the sign of its image. -/
theorem diskSign_eq {or : CoherentOrientation T.paths (torus α) (torus β)}
    {or' : CoherentOrientation T'.paths (torus α') (torus β')} (h : Q.IsInducedSystem or or')
    {x y : ↥(torus α ∩ torus β)} {x' y' : ↥(torus α' ∩ torus β')}
    {φ : WhitneyClass (torus α) (torus β) (x : SymmetricProductSpace S d) y}
    {φ' : WhitneyClass (torus α') (torus β') (x' : SymmetricProductSpace S' d') y'}
    (hφ' : IsMaslovIndex α' β' φ' 1) {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) _ _ _ _ φ)
    {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' d')}
    (hu' : u' ∈ moduliSpace 𝓘(ℝ, Fin d' → ℂ) (complexStructurePath _) _ _ _ _ φ')
    (huu' : ∀ z, points (u z) = (points (u' z)).map Q.proj) :
    or'.diskSign (complexStructurePath _) φ' {v | IsTranslate u' v} =
      or.diskSign (complexStructurePath _) φ {v | IsTranslate u v} := by
  classical
  have key := h x y x' y' φ φ' hφ' u hu u' hu' huu'
  exact if_congr (key 1) rfl (if_congr (key (-1)) rfl rfl)

/-- A signed count is a sum over the classes with rigid disks. -/
theorem signedCount_eq_finsum_mem (or : CoherentOrientation T.paths (torus α) (torus β))
    (x y : ↥(torus α ∩ torus β))
    (P : WhitneyClass (torus α) (torus β) (x : SymmetricProductSpace S d) y → Prop) :
    or.signedCount (complexStructurePath _) x y P =
      ∑ᶠ φ ∈ {φ | P φ ∧
        (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) _ _ _ _ φ).Nonempty},
        ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) _ _ _ _ φ,
          or.diskSign (complexStructurePath _) φ O := by
  refine finsum_congr fun φ => ?_
  by_cases hc : P φ
  · rcases (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) (torus α) (torus β)
      (x : SymmetricProductSpace S d) y φ).eq_empty_or_nonempty with h | h <;> simp [hc, h]
  · simp [hc]

/-- **The source's setting**: when the projection carries the rigid disks of the decomposed diagram
between two generators one to one to those between their images, one disk in each class, an induced
system counts them with the same signs. -/
theorem signedCount_eq {or : CoherentOrientation T.paths (torus α) (torus β)}
    {or' : CoherentOrientation T'.paths (torus α') (torus β')} (h : Q.IsInducedSystem or or')
    {x y : ↥(torus α ∩ torus β)} {x' y' : ↥(torus α' ∩ torus β')}
    {P : WhitneyClass (torus α) (torus β) (x : SymmetricProductSpace S d) y → Prop}
    {P' : WhitneyClass (torus α') (torus β') (x' : SymmetricProductSpace S' d') y' → Prop}
    {F : WhitneyClass (torus α') (torus β') (x' : SymmetricProductSpace S' d') y' →
      WhitneyClass (torus α) (torus β) (x : SymmetricProductSpace S d) y}
    (hF : BijOn F
      {φ | P' φ ∧
        (unparametrizedModuli 𝓘(ℝ, Fin d' → ℂ) (complexStructurePath _) _ _ _ _ φ).Nonempty}
      {φ | P φ ∧
        (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) _ _ _ _ φ).Nonempty})
    (h₁ : ∀ φ, P φ →
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) _ _ _ _ φ).Subsingleton)
    (h₁' : ∀ φ, P' φ →
      (unparametrizedModuli 𝓘(ℝ, Fin d' → ℂ) (complexStructurePath _) _ _ _ _ φ).Subsingleton)
    (hp : ∀ φ, P' φ → IsMaslovIndex α' β' φ 1 ∧
      ∀ u' ∈ moduliSpace 𝓘(ℝ, Fin d' → ℂ) (complexStructurePath _) _ _ _ _ φ,
      ∃ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) _ _ _ _ (F φ),
        ∀ z, points (u z) = (points (u' z)).map Q.proj) :
    or'.signedCount (complexStructurePath _) x' y' P' =
      or.signedCount (complexStructurePath _) x y P := by
  rw [signedCount_eq_finsum_mem, signedCount_eq_finsum_mem]
  refine finsum_mem_eq_of_bijOn F hF ?_
  rintro φ ⟨hφ, O, u', hu', rfl⟩
  obtain ⟨hμ, hi⟩ := hp φ hφ
  obtain ⟨u, hu, huu'⟩ := hi u' hu'
  rw [(h₁' φ hφ).eq_singleton_of_mem ⟨u', hu', rfl⟩,
    (h₁ _ (hF.mapsTo ⟨hφ, _, u', hu', rfl⟩).1).eq_singleton_of_mem ⟨u, hu, rfl⟩,
    finsum_mem_singleton, finsum_mem_singleton]
  exact diskSign_eq h hμ hu hu' huu'

end General

/-! ### Balanced diagrams -/

section Balanced

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o : Manifold.Orientation (𝓡∂ 3) M} {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {D' : BalancedDiagram γ'} [Nonempty D'.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
  {T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)}
  {Q : DecomposedDiagram (range ∘ D.lower) (range ∘ D.upper) (range ∘ D'.lower)
    (range ∘ D'.upper)} {or : T.Orientations} {or' : T'.Orientations}

/-- An induced system is one that the given system induces through the projection. -/
theorem isInducedOrientation (h : Q.IsInducedSystem or or') :
    IsInducedOrientation Q.proj or or' := fun x y x' y' φ φ' hφ' u hu u' hu' huu' ε =>
  (h x y x' y' φ φ' hφ' u hu u' hu' huu' ε).1

/-- Conversely a system that is induced through the projection is induced, if the rigid disks of the
decomposed diagram have signs. -/
theorem isInducedSystem_iff
    (hs : ∀ (x' y' : D'.Generator)
      (φ' : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper))
        (x' : D'.SymProduct) y'), IsMaslovIndex (range ∘ D'.lower) (range ∘ D'.upper) φ' 1 →
      ∀ u' ∈ moduliSpace 𝓘(ℝ, Fin D'.size → ℂ) (complexStructurePath D'.SymProduct) _ _ _ _ φ',
        ∃ ε, or'.HasDiskSign (complexStructurePath D'.SymProduct) φ' {v | IsTranslate u' v} ε) :
    Q.IsInducedSystem or or' ↔ IsInducedOrientation Q.proj or or' := by
  refine ⟨isInducedOrientation, fun h x y x' y' φ φ' hφ' u hu u' hu' huu' ε =>
    ⟨h x y x' y' φ φ' hφ' u hu u' hu' huu' ε, fun hε => ?_⟩⟩
  obtain ⟨δ, hδ⟩ := hs x' y' φ' hφ' u' hu'
  rwa [FloerAnalysis.Orientation.hasDiskSign_unique or hε
    (h x y x' y' φ φ' hφ' u hu u' hu' huu' δ hδ)]

end Balanced

/-! ### The round diagram -/

/-- **Opposite signs**: a system induced by itself may give rigid disks between the same corners
both signs. -/
theorem exists_opposite_signs :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (d : ℕ) (α β : Fin d → Set S) (T : SurfaceFloerData α β)
      (Q : DecomposedDiagram α β α β) (or : CoherentOrientation T.paths (torus α) (torus β))
      (x y : ↥(torus α ∩ torus β))
      (φ : ℤˣ → WhitneyClass (torus α) (torus β) (x : SymmetricProductSpace S d) y),
      Q.proj = id ∧ Q.IsInducedSystem or or ∧ ∀ ε, IsMaslovIndex α β (φ ε) 1 ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) _ _ _ _ (φ ε),
          or.HasDiskSign (complexStructurePath _) (φ ε) {v | IsTranslate u v} ε := by
  obtain ⟨_, _, _, _, _, _, _, _, D, _, T, or, x, y, φ, -, h⟩ :=
    InducedOrientationSanity.exists_opposite_signs
  exact ⟨D.Surface, _, _, _, _, D.size, _, _, T, DecomposedDiagramSanity.ofEmpty _ _, or, x, y, φ,
    rfl, isInducedSystem_ofEmpty or, h⟩

/-- **Not every system is induced**, already for the empty region. -/
theorem exists_not_isInducedSystem :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (d : ℕ) (α β : Fin d → Set S) (T : SurfaceFloerData α β)
      (Q : DecomposedDiagram α β α β) (or or' : CoherentOrientation T.paths (torus α) (torus β)),
      Q.proj = id ∧ ¬ Q.IsInducedSystem or or' := by
  obtain ⟨_, _, _, _, _, _, _, _, D, _, T, or, or', h⟩ :=
    InducedOrientationSanity.exists_systems_not_isInducedOrientation
  exact ⟨D.Surface, _, _, _, _, D.size, _, _, T, DecomposedDiagramSanity.ofEmpty _ _, or, or', rfl,
    fun hi => h (isInducedOrientation hi)⟩

/-! ### The round diagram cut along a strip -/

open StripDiagram

/-- **Every system induces one** when the round diagram is cut along a strip. -/
theorem exists_isInducedSystem_decomposed
    {T : SurfaceFloerData RoundDiagram.lower RoundDiagram.upper}
    (T' : SurfaceFloerData (range ∘ lowerCurve) (range ∘ upperCurve))
    (or : CoherentOrientation T.paths (torus RoundDiagram.lower) (torus RoundDiagram.upper)) :
    ∃ or' : CoherentOrientation T'.paths (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve)),
      decomposed.IsInducedSystem or or' := by
  obtain ⟨or', h⟩ := exists_induced T' or
  exact ⟨or', fun x y x' y' φ φ' _ u hu u' hu' => h x y x' y' φ φ' u hu u' hu'⟩

/-- **A region with interior points**: one system of the decomposed diagram is induced and another
is not. -/
theorem exists_isInducedSystem_and_not :
    ∃ (S S' : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (_ : TopologicalSpace S') (_ : ChartedSpace ℂ S') (_ : RiemannSurface S')
      (_ : Nonempty S') (d d' : ℕ) (α β : Fin d → Set S) (α' β' : Fin d' → Set S')
      (T : SurfaceFloerData α β) (T' : SurfaceFloerData α' β') (Q : DecomposedDiagram α β α' β')
      (or : CoherentOrientation T.paths (torus α) (torus β))
      (or₁ or₂ : CoherentOrientation T'.paths (torus α') (torus β')),
      (interior Q.region).Nonempty ∧ ¬ Injective Q.proj ∧ Q.IsInducedSystem or or₁ ∧
        ¬ Q.IsInducedSystem or or₂ := by
  obtain ⟨T⟩ := RoundDiagram.diagram.nonempty_surfaceFloerData
  obtain ⟨T'⟩ := nonempty_surfaceFloerData
  obtain ⟨or⟩ := T.nonempty_orientations
  obtain ⟨or₁, h₁⟩ := exists_isInducedSystem_decomposed T' or
  obtain ⟨or₂, -, x, y, x', y', φ, φ', hφ', u, hu, u', hu', huu', ε, hn⟩ :=
    exists_not_induced T' or
  exact ⟨_, _, _, _, _, inferInstance, _, _, _, inferInstance, 1, 1, _, _, _, _, T, T',
    decomposed, or, or₁, or₂, nonempty_interior_region, not_injective_proj, h₁,
    fun h => hn (h x y x' y' φ φ' hφ' u hu u' hu' huu' ε)⟩

/-- **Disks across the region** count: a system need not be induced when the disks that miss the
region have the signs of their images. -/
theorem exists_agree_off_region :
    ∃ (S S' : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (_ : TopologicalSpace S') (_ : ChartedSpace ℂ S') (_ : RiemannSurface S')
      (_ : Nonempty S') (d d' : ℕ) (α β : Fin d → Set S) (α' β' : Fin d' → Set S')
      (T : SurfaceFloerData α β) (T' : SurfaceFloerData α' β') (Q : DecomposedDiagram α β α' β')
      (or : CoherentOrientation T.paths (torus α) (torus β))
      (or' : CoherentOrientation T'.paths (torus α') (torus β')),
      (∀ (x y : ↥(torus α ∩ torus β)) (x' y' : ↥(torus α' ∩ torus β'))
        (φ : WhitneyClass (torus α) (torus β) (x : SymmetricProductSpace S d) y)
        (φ' : WhitneyClass (torus α') (torus β') (x' : SymmetricProductSpace S' d') y'),
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) _ _ _ _ φ,
        ∀ u' ∈ moduliSpace 𝓘(ℝ, Fin d' → ℂ) (complexStructurePath _) _ _ _ _ φ',
          (∀ z, ∀ p ∈ points (u z), p ∉ Q.region) →
          (∀ z, points (u z) = (points (u' z)).map Q.proj) → ∀ ε,
            or'.HasDiskSign (complexStructurePath _) φ' {v | IsTranslate u' v} ε ↔
              or.HasDiskSign (complexStructurePath _) φ {v | IsTranslate u v} ε) ∧
      ¬ Q.IsInducedSystem or or' := by
  obtain ⟨T⟩ := RoundDiagram.diagram.nonempty_surfaceFloerData
  obtain ⟨T'⟩ := nonempty_surfaceFloerData
  obtain ⟨or⟩ := T.nonempty_orientations
  obtain ⟨or', h, x, y, x', y', φ, φ', hφ', u, hu, u', hu', huu', ε, hn⟩ :=
    exists_not_induced T' or
  exact ⟨_, _, _, _, _, inferInstance, _, _, _, inferInstance, 1, 1, _, _, _, _, T, T',
    decomposed, or, or', h, fun hi => hn (hi x y x' y' φ φ' hφ' u hu u' hu' huu' ε)⟩

end

end FurtherNotions.InducedSystemSanity
