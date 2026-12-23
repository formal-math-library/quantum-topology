import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Hyperbolic.DevelopingMapExistence
import Canon.Lemmas.Links3.Covering.DeckGroup

/-!
# Universal coverings of spaces with hyperbolic charts, developing maps and holonomy

Let `X` be a connected space covered by charts into hyperbolic 3-space `H³`. It has a universal
covering `p : E → X`, whose group of covering transformations is transitive on the fibres. If the
changes of charts are isometries, there is, for every chart `φ` and every point `e` over its
domain, exactly one developing map `dev : E → H³` that is `φ ∘ p` near `e`, and the covering
transformations act on it through isometries: this is the holonomy. Two developing maps, for two
universal coverings of `X`, differ by a homeomorphism over `X` and an isometry of `H³`; so one of
them is a covering map if and only if the other is.

## Main results

* `ComparisonTheorems.CompleteStructure.exists_universalCovering`: the universal covering exists.
* `ComparisonTheorems.CompleteStructure.isQuotientCoveringMap_deck`: it is the quotient by its deck
  group.
* `ComparisonTheorems.CompleteStructure.existsUnique_dev`: the developing map with a prescribed germ.
* `ComparisonTheorems.CompleteStructure.existsUnique_hol`: the holonomy on the deck group.
* `ComparisonTheorems.CompleteStructure.exists_homeomorph_forall_dev_eq`,
  `ComparisonTheorems.CompleteStructure.isCoveringMap_dev_iff`: the choices are harmless.
-/

open Hyperbolic Topology Filter

namespace ComparisonTheorems.CompleteStructure

universe u

section Covering

variable {X : Type u} [TopologicalSpace X] {atlas : Set (OpenPartialHomeomorph X UpperHalfSpace)}

/-- A space covered by charts into hyperbolic 3-space is semilocally simply connected. -/
theorem semilocallySimplyConnected (hcov : ∀ x, ∃ φ ∈ atlas, x ∈ φ.source) :
    SemilocallySimplyConnected X := by
  choose φ hφ using hcov
  have : Nonempty UpperHalfSpace := ⟨UpperHalfSpace.mk 0 1 one_pos⟩
  let _ : ChartedSpace (ℂ × ℝ) X :=
    { atlas := Set.range fun x => (φ x).trans
        (UpperHalfSpace.isOpenEmbedding_coords.toOpenPartialHomeomorph _)
      chartAt := fun x => (φ x).trans
        (UpperHalfSpace.isOpenEmbedding_coords.toOpenPartialHomeomorph _)
      mem_chart_source := fun x => ⟨(hφ x).2, trivial⟩
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  exact ChartedSpace.semilocallySimplyConnected (ℂ × ℝ) X

/-- A space covered by charts into hyperbolic 3-space is locally path-connected. -/
theorem locallyPathConnectedSpace (hcov : ∀ x, ∃ φ ∈ atlas, x ∈ φ.source) :
    LocallyPathConnectedSpace X :=
  locallyPathConnectedSpace_of_isLocalHomeomorph (Homeomorph.refl X).isLocalHomeomorph hcov

/-- **The universal covering.** A connected space covered by charts into hyperbolic 3-space has a
universal covering: a covering map onto it from a simply connected space. -/
theorem exists_universalCovering [ConnectedSpace X]
    (hcov : ∀ x, ∃ φ ∈ atlas, x ∈ φ.source) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → X),
      IsCoveringMap p ∧ Function.Surjective p ∧ SimplyConnectedSpace E := by
  have := locallyPathConnectedSpace hcov
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exact (semilocallySimplyConnected hcov).exists_isCoveringMap_simplyConnectedSpace

end Covering

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {p : E → X}
  {atlas : Set (OpenPartialHomeomorph X UpperHalfSpace)}

/-- A covering map from a simply connected space to a connected space covered by charts into
hyperbolic 3-space is onto. -/
theorem surjective_of_isCoveringMap [ConnectedSpace X] [SimplyConnectedSpace E]
    (hp : IsCoveringMap p) (hcov : ∀ x, ∃ φ ∈ atlas, x ∈ φ.source) : Function.Surjective p := by
  have := locallyPathConnectedSpace hcov
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exact hp.surjective_of_pathConnectedSpace

/-- The universal covering of a connected space covered by charts into hyperbolic 3-space is the
quotient by its group of covering transformations. -/
theorem isQuotientCoveringMap_deck [ConnectedSpace X] [SimplyConnectedSpace E]
    (hp : IsCoveringMap p) (hcov : ∀ x, ∃ φ ∈ atlas, x ∈ φ.source) :
    IsQuotientCoveringMap p (deckTransformations p) := by
  have := locallyPathConnectedSpace_of_isLocalHomeomorph hp.isLocalHomeomorph hcov
  refine Published3.isQuotientCoveringMap_deck ⟨hp, fun e e' h => ?_⟩
    (surjective_of_isCoveringMap hp hcov)
  obtain ⟨f, hf, hfe⟩ := hp.exists_homeomorph_of_simplyConnected hp e e' h
  exact ⟨f, hf, hfe⟩

/-- **The developing map with a prescribed germ.** Let `p : E → X` be a local homeomorphism from a
simply connected space to a space with a hyperbolic atlas, `φ₀` a chart and `e₀` a point over its
domain. Exactly one map `dev : E → H³` is near each point a chart composed with `p` and followed by
an isometry, and is `φ₀ ∘ p` near `e₀`. -/
theorem existsUnique_dev [SimplyConnectedSpace E] (hp : IsLocalHomeomorph p)
    (hcov : ∀ x, ∃ φ ∈ atlas, x ∈ φ.source)
    (hcompat : ∀ φ ∈ atlas, ∀ ψ ∈ atlas, ∀ x ∈ φ.source ∩ ψ.source,
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ y in 𝓝 x, ψ y = g (φ y))
    {φ₀ : OpenPartialHomeomorph X UpperHalfSpace} (hφ₀ : φ₀ ∈ atlas) {e₀ : E}
    (he₀ : p e₀ ∈ φ₀.source) :
    ∃! dev : E → UpperHalfSpace, (∀ φ ∈ atlas, ∀ e : E, p e ∈ φ.source →
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ q in 𝓝 e, dev q = g (φ (p q))) ∧
        ∀ᶠ q in 𝓝 e₀, dev q = φ₀ (p q) := by
  obtain ⟨dev, hdev⟩ := exists_dev_of_isLocalHomeomorph hp atlas hcov hcompat
  obtain ⟨g₀, hg₀⟩ := hdev φ₀ hφ₀ e₀ he₀
  have h0 : ∀ᶠ q in 𝓝 e₀, g₀⁻¹ (dev q) = φ₀ (p q) := hg₀.mono fun q hq => by
    rw [hq, IsometryEquiv.inv_apply_self]
  refine ⟨fun q => g₀⁻¹ (dev q), ⟨fun φ hφ e he => ?_, h0⟩, fun dev' hdev' => ?_⟩
  · obtain ⟨g, hg⟩ := hdev φ hφ e he
    exact ⟨g₀⁻¹ * g, hg.mono fun q hq => congrArg (⇑g₀⁻¹) hq⟩
  · obtain ⟨g, hg⟩ := exists_isometry_forall_dev_eq hp hcov hdev hdev'.1
    have h1 : g = g₀⁻¹ := by
      refine eq_of_eventually_apply_dev_eq hp hcov hdev (p := e₀) ?_
      filter_upwards [hdev'.2, h0] with q h h'
      rw [← hg, h, h']
    exact funext fun q => (hg q).trans (by rw [h1])

/-- **The holonomy.** Let `p : E → X` be the universal covering of a connected space with a
hyperbolic atlas and `dev : E → H³` a developing map. There is exactly one map `hol` from the group
of covering transformations to the group of isometries with `dev ∘ T = hol T ∘ dev` for all `T`, and
it is a homomorphism. -/
theorem existsUnique_hol [ConnectedSpace X] [SimplyConnectedSpace E] (hp : IsCoveringMap p)
    (hcov : ∀ x, ∃ φ ∈ atlas, x ∈ φ.source) {dev : E → UpperHalfSpace}
    (hdev : ∀ φ ∈ atlas, ∀ e : E, p e ∈ φ.source →
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ q in 𝓝 e, dev q = g (φ (p q))) :
    ∃! hol : deckTransformations p →* (UpperHalfSpace ≃ᵢ UpperHalfSpace),
      ∀ (T : deckTransformations p) (e : E), dev ((T : E ≃ₜ E) e) = hol T (dev e) := by
  obtain ⟨hol, hhol⟩ := exists_hol_of_dev (isQuotientCoveringMap_deck hp hcov) hcov hdev
  refine ⟨hol, hhol, fun hol' hhol' => MonoidHom.ext fun T => ?_⟩
  exact eq_of_forall_apply_dev_eq hp.isLocalHomeomorph hcov hdev fun e =>
    (hhol' T e).symm.trans (hhol T e)

section Choices

variable {E' : Type*} [TopologicalSpace E'] {p' : E' → X}

/-- **The choices are harmless.** Two developing maps of one hyperbolic atlas, defined on two
universal coverings of `X`, differ by a homeomorphism over `X` and an isometry. -/
theorem exists_homeomorph_forall_dev_eq [ConnectedSpace X] [SimplyConnectedSpace E]
    [SimplyConnectedSpace E'] (hp : IsCoveringMap p) (hp' : IsCoveringMap p')
    (hcov : ∀ x, ∃ φ ∈ atlas, x ∈ φ.source) {dev : E → UpperHalfSpace} {dev' : E' → UpperHalfSpace}
    (hdev : ∀ φ ∈ atlas, ∀ e : E, p e ∈ φ.source →
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ q in 𝓝 e, dev q = g (φ (p q)))
    (hdev' : ∀ φ ∈ atlas, ∀ e : E', p' e ∈ φ.source →
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ q in 𝓝 e, dev' q = g (φ (p' q))) :
    ∃ (f : E ≃ₜ E') (g : UpperHalfSpace ≃ᵢ UpperHalfSpace),
      (∀ e, p' (f e) = p e) ∧ ∀ e, dev' (f e) = g (dev e) := by
  have := locallyPathConnectedSpace_of_isLocalHomeomorph hp.isLocalHomeomorph hcov
  have := locallyPathConnectedSpace_of_isLocalHomeomorph hp'.isLocalHomeomorph hcov
  obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
  obtain ⟨e₀', h0⟩ := surjective_of_isCoveringMap hp' hcov (p e₀)
  obtain ⟨f, hf, -⟩ := hp.exists_homeomorph_of_simplyConnected hp' e₀ e₀' h0.symm
  have hf' : ∀ e, p' (f e) = p e := congrFun hf
  obtain ⟨g, hg⟩ := exists_isometry_forall_dev_eq (dev' := fun e => dev' (f e))
    hp.isLocalHomeomorph hcov hdev (fun φ hφ e he => by
      obtain ⟨g, hg⟩ := hdev' φ hφ (f e) (by rwa [hf' e])
      refine ⟨g, (f.continuous.continuousAt.eventually hg).mono fun q hq => ?_⟩
      rw [hq, hf' q])
  exact ⟨f, g, hf', hg⟩

/-- Whether the developing map of a hyperbolic atlas is a covering map depends neither on the
universal covering nor on the developing map. -/
theorem isCoveringMap_dev_iff [ConnectedSpace X] [SimplyConnectedSpace E]
    [SimplyConnectedSpace E'] (hp : IsCoveringMap p) (hp' : IsCoveringMap p')
    (hcov : ∀ x, ∃ φ ∈ atlas, x ∈ φ.source) {dev : E → UpperHalfSpace} {dev' : E' → UpperHalfSpace}
    (hdev : ∀ φ ∈ atlas, ∀ e : E, p e ∈ φ.source →
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ q in 𝓝 e, dev q = g (φ (p q)))
    (hdev' : ∀ φ ∈ atlas, ∀ e : E', p' e ∈ φ.source →
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ q in 𝓝 e, dev' q = g (φ (p' q))) :
    IsCoveringMap dev ↔ IsCoveringMap dev' := by
  obtain ⟨f, g, -, hg⟩ := exists_homeomorph_forall_dev_eq hp hp' hcov hdev hdev'
  have h1 : dev' = g.toHomeomorph ∘ dev ∘ f.symm := funext fun e => by
    have := hg (f.symm e)
    rwa [f.apply_symm_apply] at this
  have h2 : dev = g.toHomeomorph.symm ∘ dev' ∘ f := funext fun e => by
    change _ = g.toHomeomorph.symm (dev' (f e))
    rw [hg e]
    exact (g.toHomeomorph.symm_apply_apply _).symm
  constructor
  · intro h
    rw [h1]
    exact (h.comp_homeomorph f.symm).homeomorph_comp g.toHomeomorph
  · intro h
    rw [h2]
    exact (h.comp_homeomorph f).homeomorph_comp g.toHomeomorph.symm

end Choices

end ComparisonTheorems.CompleteStructure
