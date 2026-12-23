import Canon.Lemmas.Bordism.HaloedSum
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Representatives of maps of halations

## Main results

* `exists_germ`: along a compact manifold, a partial map that is a local diffeomorphism of
  halations over an injective map is an embedding of some neighbourhood.
-/

open CategoryTheory Set Topology Manifold Module TopologicalSpace SmoothManifoldCat
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas

variable {X X' : SmoothManifoldCat} {k n : ℕ} {h : X.CoorientedHalation k}
  {h' : X'.CoorientedHalation k} {f : X.M → X'.M} {F : Option h.Y.M → Option h'.Y.M}

/-- Over an injective map of a compact manifold, a local diffeomorphism of halations has a partial
inverse. -/
theorem exists_partialInverse [CompactSpace X.M] (hF : ∀ x, IsHaloMapAt h h' F x (f x))
    (hf : Function.Injective f) : ∃ K : Option h'.Y.M → Option h.Y.M,
      ∀ x, ∀ᶠ y in 𝓝 (h.emb.toFun x), K (F (some y)) = some y := by
  rcases isEmpty_or_nonempty X.M with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ => none, isEmptyElim⟩
  have := Nonempty.intro (h.emb.toFun x₀)
  let g (y : h.Y.M) : h'.Y.M := (F (some y)).getD (h'.emb.toFun (f x₀))
  have hg x : IsLocalDiffeomorphAt h.Y.I h'.Y.I ∞ g (h.emb.toFun x) ∧
      ∀ᶠ y in 𝓝 (h.emb.toFun x), F (some y) = some (g y) := by
    obtain ⟨g', hg', -, hF', -⟩ := hF x
    refine ⟨isLocalDiffeomorphAt_congr_of_eventuallyEq hg' ?_, ?_⟩ <;>
      filter_upwards [hF'] with y hy
    · exact (congrArg (Option.getD · _) hy).symm
    · rw [hy]
      exact congrArg some (congrArg (Option.getD · _) hy).symm
  have hgx x : g (h.emb.toFun x) = h'.emb.toFun (f x) :=
    Option.some_inj.1 ((hg x).2.self_of_nhds.symm.trans (hF x).apply_emb)
  have hi : InjOn g (range h.emb.toFun) := by
    rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ hx
    rw [hgx, hgx] at hx
    exact congrArg _ (hf (h'.emb.isSmoothEmbedding.isEmbedding.injective hx))
  obtain ⟨t, ht, hi⟩ := hi.exists_mem_nhdsSet
    (isCompact_range h.emb.isSmoothEmbedding.isEmbedding.continuous)
    (forall_mem_range.2 fun x => (hg x).1.contMDiffAt.continuousAt)
    (forall_mem_range.2 fun x => (hg x).1.elim fun Φ hΦ =>
      ⟨_, Φ.open_source.mem_nhds hΦ.1, Φ.toPartialEquiv.injOn.congr hΦ.2.symm⟩)
  refine ⟨Option.map (Function.invFunOn g t), fun x => ?_⟩
  filter_upwards [(hg x).2, mem_nhdsSet_iff_forall.1 ht _ ⟨x, rfl⟩] with y hy hy'
  rw [hy]
  exact congrArg some (hi.leftInvOn_invFunOn hy')

/-- Over an injective map of a compact manifold, a partial map that is a local diffeomorphism of
halations is an embedding of some neighbourhood on which `P` holds. -/
theorem exists_germ [CompactSpace X.M] (hF : ∀ x, IsHaloMapAt h h' F x (f x))
    (hf : Function.Injective f) {P : h.Y.M → Prop}
    (hP : ∀ x, ∀ᶠ y in 𝓝 (h.emb.toFun x), P y) : ∃ ψ : h.Germ h'.Y (h'.emb.toFun ∘ f),
      ∀ y (hy : y ∈ ψ.nbhd.1), F (some y) = some (ψ.toEmb.toFun ⟨y, hy⟩) ∧ P y := by
  obtain ⟨K, hK⟩ := exists_partialInverse hF hf
  let S : Set h.Y.M := {y | ∃ g : h.Y.M → h'.Y.M, IsLocalDiffeomorphAt h.Y.I h'.Y.I ∞ g y ∧
    (∀ᶠ z in 𝓝 y, F (some z) = some (g z)) ∧ h'.Y.I.IsInteriorPoint (g y) ∧
    K (F (some y)) = some y ∧ P y ∧ h.Y.I.IsInteriorPoint y}
  have hS x : h.emb.toFun x ∈ interior S := by
    obtain ⟨g, hg, hx, hFg, -⟩ := hF x
    have hi : ∀ᶠ y in 𝓝 (h.emb.toFun x), h.Y.I.IsInteriorPoint y :=
      (interiorNbhd h.emb).1.isOpen.mem_nhds ((interiorNbhd h.emb).2.1 ⟨x, rfl⟩)
    have hi' : ∀ᶠ y in 𝓝 (h.emb.toFun x), h'.Y.I.IsInteriorPoint (g y) :=
      hg.contMDiffAt.continuousAt.eventually (hx ▸
        (interiorNbhd h'.emb).1.isOpen.mem_nhds ((interiorNbhd h'.emb).2.1 ⟨f x, rfl⟩))
    obtain ⟨Φ, hΦ, hgΦ⟩ := hg
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hi, hi', Φ.open_source.mem_nhds hΦ, hFg.eventually_nhds, hK x, hP x]
      with y h₁ h₂ h₃ h₄ h₅ h₆ using ⟨g, ⟨Φ, h₃, hgΦ⟩, h₄, h₂, h₅, h₆, h₁⟩
  let U : h.emb.NbhdIndex := ⟨⟨interior S, isOpen_interior⟩, range_subset_iff.2 hS, fun y hy =>
    (interior_subset hy).choose_spec.2.2.2.2.2⟩
  let φ (y : U.1) : h'.Y.M := (interior_subset y.2).choose y
  have hφ (y : U.1) : F (some y) = some (φ y) :=
    (interior_subset y.2).choose_spec.2.1.self_of_nhds
  have hi : Function.Injective φ := fun y z hyz => by
    have hy := (interior_subset y.2).choose_spec.2.2.2.1
    have hz := (interior_subset z.2).choose_spec.2.2.2.1
    rw [hφ, hyz, ← hφ, hz] at hy
    exact Subtype.ext (Option.some_inj.1 hy).symm
  have hl : IsLocalDiffeomorph h.Y.I h'.Y.I ∞ φ := fun y => by
    have hg := (interior_subset y.2).choose_spec
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((Manifold.isLocalDiffeomorph_subtype_val U.1 y).comp h'.Y.I h'.Y.M hg.1) ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually hg.2.1] with z hz
    exact Option.some_inj.1 (hz.symm.trans (hφ z))
  exact ⟨germOfPiece U hl hi h'.dim_eq (fun y => (interior_subset y.2).choose_spec.2.2.1) fun x =>
    Option.some_inj.1 ((hφ _).symm.trans (hF x).apply_emb),
    fun y hy => ⟨hφ ⟨y, hy⟩, (interior_subset hy).choose_spec.2.2.2.2.1⟩⟩

end AdditionalLemmas
