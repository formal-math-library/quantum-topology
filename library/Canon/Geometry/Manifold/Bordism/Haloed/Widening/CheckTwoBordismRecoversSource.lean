import Canon.Geometry.Manifold.Bordism.Haloed
import Canon.Geometry.Manifold.Bordism.Haloed.Sanity
import Canon.Geometry.Manifold.Bordism.TwoBordism.Core.Sanity

open Set Topology Manifold TopologicalSpace SmoothManifoldCat
open scoped ContDiff

noncomputable section

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m

namespace HaloedTwoBordismCheck

/-- A `⟨2⟩`-structure on `X` whose face `0` is `range gV ∪ range gW` and whose face `1` is
`range fA ∪ range fB` covers the boundary by these four ranges: the equation of the field
`HaloedBordism.TwoBordism.union_eq`, the model of `S` read as the quadrant model `𝓠 m`.
Catalogue: qt-def-haloed-2-bordism. -/
theorem union_eq_of_janichStructure {m : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant m) X] (J : ChartedSpace.JanichStructure (m := m) X 2)
    {V W P Q : Type*} (gV : V → X) (gW : W → X) (fA : P → X) (fB : Q → X)
    (h₀ : J.face 0 = range gV ∪ range gW) (h₁ : J.face 1 = range fA ∪ range fB) :
    range gV ∪ range gW ∪ (range fA ∪ range fB) = (𝓠 m).boundary X := by
  rw [← J.iUnion_face, ← h₀, ← h₁]
  ext x
  simp only [mem_union, mem_iUnion, Fin.exists_fin_two]

/-- The faces of a `⟨2⟩`-structure alone do not give the equation of the field
`HaloedBordism.TwoBordism.inter_eq`: on `ℝ²₊` with `∂ᵢ = {xᵢ = 0}`, the faces are the ranges of
the rays `t ↦ max t 0 • e₁` and `t ↦ max t 0 • e₀` out of the boundaryless line `ℝ`; they meet
in the origin, while the images of the boundary of `ℝ` are empty.
Catalogue: qt-def-haloed-2-bordism. -/
theorem not_forall_inter_eq_of_janichStructure :
    ¬ ∀ (gV gW fA fB : ℝ → EuclideanQuadrant 2),
      ChartedSpace.janichStructureQuadrantTwo.face 0 = range gV ∪ range gW →
      ChartedSpace.janichStructureQuadrantTwo.face 1 = range fA ∪ range fB →
      (range gV ∪ range gW) ∩ (range fA ∪ range fB) =
        gV '' 𝓘(ℝ, ℝ).boundary ℝ ∪ gW '' 𝓘(ℝ, ℝ).boundary ℝ := by
  intro h
  have hr : ∀ {k l : Fin 2}, k ≠ l →
      range (ChartedSpace.quadrantTwoRay k) = ChartedSpace.quadrantTwoFace l := by
    intro k l hkl
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ChartedSpace.quadrantTwoRay_apply_of_ne hkl t
    · intro hy
      exact ⟨y.1 k, ChartedSpace.quadrantTwoRay_eq hkl hy⟩
  have he := h (ChartedSpace.quadrantTwoRay 1) (ChartedSpace.quadrantTwoRay 1)
    (ChartedSpace.quadrantTwoRay 0) (ChartedSpace.quadrantTwoRay 0)
    (by
      show ChartedSpace.quadrantTwoFace 0 = _
      rw [union_self, hr (k := 1) (l := 0) (by decide)])
    (by
      show ChartedSpace.quadrantTwoFace 1 = _
      rw [union_self, hr (k := 0) (l := 1) (by decide)])
  have h₀ : ChartedSpace.quadrantTwoRay 0 0 ∈
      (range (ChartedSpace.quadrantTwoRay 1) ∪ range (ChartedSpace.quadrantTwoRay 1)) ∩
        (range (ChartedSpace.quadrantTwoRay 0) ∪ range (ChartedSpace.quadrantTwoRay 0)) := by
    refine ⟨Or.inl ?_, Or.inl ⟨0, rfl⟩⟩
    rw [hr (k := 1) (l := 0) (by decide)]
    show (ChartedSpace.quadrantTwoRay 0 0).1 0 = 0
    rw [ChartedSpace.quadrantTwoRay_apply_self, max_self]
  rw [he, ModelWithCorners.Boundaryless.boundary_eq_empty, image_empty, union_empty] at h₀
  exact h₀

/-- `GermCompEq K f χ g` is eventual pointwise equality of the composite `χ ∘ f` and `g` along
`𝓝ˢ K`, wherever both are defined.
Catalogue: qt-def-haloed-2-bordism. -/
theorem germCompEq_iff_eventually {P Q Z : Type} [TopologicalSpace P] [TopologicalSpace Q]
    (K : Set P) {U : Opens P} (f : U → Q) {U' : Opens Q} (χ : U' → Z) {U'' : Opens P}
    (g : U'' → Z) :
    GermCompEq K f χ g ↔ ∀ᶠ y in 𝓝ˢ K, ∀ (h₁ : y ∈ U) (h₂ : f ⟨y, h₁⟩ ∈ U') (h₃ : y ∈ U''),
      χ ⟨_, h₂⟩ = g ⟨y, h₃⟩ :=
  Filter.eventually_iff_exists_mem.symm

/-- `GermCompEq K f χ g` holds iff `χ ∘ f` and `g` agree, wherever both are defined, on some open
set containing `K`.
Catalogue: qt-def-haloed-2-bordism. -/
theorem germCompEq_iff_exists_isOpen {P Q Z : Type} [TopologicalSpace P] [TopologicalSpace Q]
    (K : Set P) {U : Opens P} (f : U → Q) {U' : Opens Q} (χ : U' → Z) {U'' : Opens P}
    (g : U'' → Z) :
    GermCompEq K f χ g ↔ ∃ O : Set P, IsOpen O ∧ K ⊆ O ∧ ∀ y ∈ O,
      ∀ (h₁ : y ∈ U) (h₂ : f ⟨y, h₁⟩ ∈ U') (h₃ : y ∈ U''), χ ⟨_, h₂⟩ = g ⟨y, h₃⟩ := by
  constructor
  · rintro ⟨O, hO, h⟩
    obtain ⟨O', hO', hKO', hO'O⟩ := mem_nhdsSet_iff_exists.1 hO
    exact ⟨O', hO', hKO', fun y hy => h y (hO'O hy)⟩
  · rintro ⟨O, hO, hK, h⟩
    exact ⟨O, hO.mem_nhdsSet.2 hK, h⟩

/-- `GermChainEq K f χ g g' ψ` is eventual pointwise equality of the composites `χ ∘ f` and
`ψ ∘ g' ∘ g` along `𝓝ˢ K`, wherever both are defined.
Catalogue: qt-def-haloed-2-bordism. -/
theorem germChainEq_iff_eventually {P Q R R' Z : Type} [TopologicalSpace P]
    [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace R'] (K : Set P) {U : Opens P}
    (f : U → Q) {U' : Opens Q} (χ : U' → Z) {V : Opens P} (g : V → R) {V' : Opens R}
    (g' : V' → R') {V'' : Opens R'} (ψ : V'' → Z) :
    GermChainEq K f χ g g' ψ ↔ ∀ᶠ y in 𝓝ˢ K, ∀ (h₁ : y ∈ U) (h₂ : f ⟨y, h₁⟩ ∈ U') (h₃ : y ∈ V)
      (h₄ : g ⟨y, h₃⟩ ∈ V') (h₅ : g' ⟨_, h₄⟩ ∈ V''), χ ⟨_, h₂⟩ = ψ ⟨_, h₅⟩ :=
  Filter.eventually_iff_exists_mem.symm

/-- `GermChainEq K f χ g g' ψ` holds iff `χ ∘ f` and `ψ ∘ g' ∘ g` agree, wherever both are
defined, on some open set containing `K`.
Catalogue: qt-def-haloed-2-bordism. -/
theorem germChainEq_iff_exists_isOpen {P Q R R' Z : Type} [TopologicalSpace P]
    [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace R'] (K : Set P) {U : Opens P}
    (f : U → Q) {U' : Opens Q} (χ : U' → Z) {V : Opens P} (g : V → R) {V' : Opens R}
    (g' : V' → R') {V'' : Opens R'} (ψ : V'' → Z) :
    GermChainEq K f χ g g' ψ ↔ ∃ O : Set P, IsOpen O ∧ K ⊆ O ∧ ∀ y ∈ O,
      ∀ (h₁ : y ∈ U) (h₂ : f ⟨y, h₁⟩ ∈ U') (h₃ : y ∈ V) (h₄ : g ⟨y, h₃⟩ ∈ V')
        (h₅ : g' ⟨_, h₄⟩ ∈ V''), χ ⟨_, h₂⟩ = ψ ⟨_, h₅⟩ := by
  constructor
  · rintro ⟨O, hO, h⟩
    obtain ⟨O', hO', hKO', hO'O⟩ := mem_nhdsSet_iff_exists.1 hO
    exact ⟨O', hO', hKO', fun y hy => h y (hO'O hy)⟩
  · rintro ⟨O, hO, hK, h⟩
    exact ⟨O, hO.mem_nhdsSet.2 hK, h⟩

/-- The empty haloed 2-bordism from the empty haloed 1-bordism to itself, untwisted: 
 `HaloedBordism.TwoBordism` is inhabited there, by the degenerate witness in which every
space is empty.
Catalogue: qt-def-haloed-2-bordism. -/
theorem nonempty_twoBordism_emptyBord :
    Nonempty (HaloedBordism.EmptyBordism.emptyBord.TwoBordism
      HaloedBordism.EmptyBordism.emptyBord
      (HaloedObject.HaloDiffeo.refl HaloedBordism.EmptyBordism.emptyObj)
      (HaloedObject.HaloDiffeo.refl HaloedBordism.EmptyBordism.emptyObj)) :=
  ⟨HaloedBordism.EmptyBordism.emptyTwoBordism⟩

end HaloedTwoBordismCheck
