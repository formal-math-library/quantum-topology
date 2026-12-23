import Canon.Geometry.GX.Structure
import Canon.Geometry.Manifold.GeometricStructure.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Algebra.Group.Action.TypeTags
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Canon.Lemmas.Topology.TwoPieceChart

/-!
# Tests for `(G, X)`-structures

Properties: a structure is determined by any atlas inside it; two atlases define the same
structure exactly when their union is an atlas; restrictions of charts and charts followed by an
element of `G` are charts. The charts of a structure form an atlas in the sense of `GXStructure`
(atlases that need not be maximal), and such an atlas with open images defines a structure.
Examples: the model space itself, whose charts are the local
homeomorphisms of `X` that agree near each point with an element of `G`; the real line with the
group of translations, where a chart may be a different translation on each piece of its domain;
quotients of `X`, such as the circle as a quotient of the line by translations, which no single
chart covers. Non-examples: a one-point space carries no structure modelled on the real
line; the doubling map is not a chart of the translation structure of the line.
-/

namespace GX

open Topology Set

section Properties

variable {G X M : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace M]

/-- Two structures with the same charts are equal. -/
theorem Structure.ext_atlas {S T : Structure G X M} (h : S.atlas = T.atlas) : S = T := by
  cases S
  cases T
  congr

/-- The atlas of a structure is a `(G, X)`-atlas. -/
theorem Structure.isAtlas (S : Structure G X M) : IsAtlas G S.atlas :=
  ⟨S.exists_mem_atlas, S.compatible⟩

/-- A structure is determined by any of its subatlases that is again maximal: a structure whose
charts all belong to another structure is equal to it. -/
theorem Structure.eq_of_atlas_subset {S T : Structure G X M} (h : S.atlas ⊆ T.atlas) : S = T := by
  refine Structure.ext_atlas (Subset.antisymm h fun φ hφ => ?_)
  exact S.maximal φ fun ψ hψ x hx => T.compatible ψ (h hψ) φ hφ x ⟨hx.2, hx.1⟩

/-- The charts of an atlas are charts of the structure that the atlas defines. -/
theorem Structure.subset_atlas_ofAtlas {A : Set (OpenPartialHomeomorph M X)} (hA : IsAtlas G A) :
    A ⊆ (Structure.ofAtlas hA).atlas :=
  fun φ hφ ψ hψ x hx => hA.2 ψ hψ φ hφ x ⟨hx.2, hx.1⟩

/-- A structure is the structure defined by its own atlas. -/
theorem Structure.ofAtlas_isAtlas (S : Structure G X M) : Structure.ofAtlas S.isAtlas = S :=
  (Structure.eq_of_atlas_subset (Structure.subset_atlas_ofAtlas S.isAtlas)).symm

/-- A structure is the structure defined by any atlas that consists of charts of it. -/
theorem Structure.ofAtlas_eq_of_subset (S : Structure G X M)
    {A : Set (OpenPartialHomeomorph M X)} (hA : IsAtlas G A) (h : A ⊆ S.atlas) :
    Structure.ofAtlas hA = S := by
  have hsub : S.atlas ⊆ (Structure.ofAtlas hA).atlas := fun φ hφ ψ hψ x hx =>
    S.compatible ψ (h hψ) φ hφ x ⟨hx.2, hx.1⟩
  exact (Structure.eq_of_atlas_subset hsub).symm

/-- Two atlases define the same structure exactly when their union is an atlas. -/
theorem Structure.ofAtlas_eq_ofAtlas_iff {A B : Set (OpenPartialHomeomorph M X)}
    (hA : IsAtlas G A) (hB : IsAtlas G B) :
    Structure.ofAtlas hA = Structure.ofAtlas hB ↔ IsAtlas G (A ∪ B) := by
  constructor
  · intro h
    have hAB : A ∪ B ⊆ (Structure.ofAtlas hB).atlas :=
      union_subset (h ▸ Structure.subset_atlas_ofAtlas hA) (Structure.subset_atlas_ofAtlas hB)
    exact ⟨fun x => (hA.1 x).imp fun φ hφ => ⟨Or.inl hφ.1, hφ.2⟩, fun φ hφ ψ hψ =>
      (Structure.ofAtlas hB).compatible φ (hAB hφ) ψ (hAB hψ)⟩
  · intro h
    rw [Structure.ofAtlas_eq_of_subset (Structure.ofAtlas h) hA
      (subset_union_left.trans (Structure.subset_atlas_ofAtlas h)),
      Structure.ofAtlas_eq_of_subset (Structure.ofAtlas h) hB
      (subset_union_right.trans (Structure.subset_atlas_ofAtlas h))]

/-- Two structures are equal exactly when the union of their atlases is an atlas. -/
theorem Structure.eq_iff_isAtlas_union (S T : Structure G X M) :
    S = T ↔ IsAtlas G (S.atlas ∪ T.atlas) := by
  rw [← Structure.ofAtlas_eq_ofAtlas_iff S.isAtlas T.isAtlas, Structure.ofAtlas_isAtlas,
    Structure.ofAtlas_isAtlas]

/-- A chart of a structure is compatible in both directions with the other charts: the element
of `G` that takes `φ` to `ψ` has an inverse that takes `ψ` to `φ`. -/
theorem Structure.compatible_symm (S : Structure G X M) {φ ψ : OpenPartialHomeomorph M X}
    (hφ : φ ∈ S.atlas) (hψ : ψ ∈ S.atlas) {x : M} (hx : x ∈ φ.source ∩ ψ.source) :
    ∃ g : G, (∀ᶠ y in 𝓝 x, ψ y = g • φ y) ∧ ∀ᶠ y in 𝓝 x, φ y = g⁻¹ • ψ y := by
  obtain ⟨g, hg⟩ := S.compatible φ hφ ψ hψ x hx
  exact ⟨g, hg, hg.mono fun y hy => by rw [hy, inv_smul_smul]⟩

/-- The restriction of a chart of a structure to an open set is a chart of the structure. -/
theorem Structure.restrOpen_mem_atlas (S : Structure G X M) {φ : OpenPartialHomeomorph M X}
    (hφ : φ ∈ S.atlas) {U : Set M} (hU : IsOpen U) : φ.restrOpen U hU ∈ S.atlas :=
  S.maximal _ fun ψ hψ x hx =>
    S.compatible ψ hψ φ hφ x ⟨hx.2, (hx.1 : x ∈ φ.source ∩ U).1⟩

/-- A chart of a structure followed by the action of an element of `G` is a chart of the
structure. -/
theorem Structure.trans_smul_mem_atlas [ContinuousConstSMul G X] (S : Structure G X M) (g : G)
    {φ : OpenPartialHomeomorph M X} (hφ : φ ∈ S.atlas) :
    φ.trans (Homeomorph.smul g).toOpenPartialHomeomorph ∈ S.atlas := by
  refine S.maximal _ fun ψ hψ x hx => ?_
  have hxφ : x ∈ φ.source := by
    have := hx.1
    rw [OpenPartialHomeomorph.trans_source] at this
    exact this.1
  obtain ⟨h, hh⟩ := S.compatible ψ hψ φ hφ x ⟨hx.2, hxφ⟩
  refine ⟨g * h, hh.mono fun y hy => ?_⟩
  change g • φ y = (g * h) • ψ y
  rw [hy, mul_smul]

end Properties

section Atlases

variable {G X M : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace M]

/-- The charts of a structure form an atlas in the sense of `GXStructure`, the notion of a
`(G, X)`-atlas that need not be maximal and whose charts may have images that are not open. -/
def Structure.toGXStructure (S : Structure G X M) : GXStructure G X M where
  atlas := OpenPartialHomeomorph.toPartialHomeomorph '' S.atlas
  isOpen_source := by
    rintro _ ⟨φ, -, rfl⟩
    exact φ.open_source
  target_subset_closure_interior := by
    rintro _ ⟨φ, -, rfl⟩
    rw [φ.open_target.interior_eq]
    exact subset_closure
  exists_mem_source x := by
    obtain ⟨φ, hφ, hx⟩ := S.exists_mem_atlas x
    exact ⟨_, ⟨φ, hφ, rfl⟩, hx⟩
  transition := by
    rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩ x hx
    exact S.compatible φ hφ ψ hψ x hx

/-- The charts with open image of an atlas in the sense of `GXStructure` whose charts all have
open images form a `(G, X)`-atlas, so they define a `(G, X)`-structure. -/
theorem isAtlas_of_gxStructure (T : GXStructure G X M) (hT : ∀ φ ∈ T.atlas, IsOpen φ.target) :
    IsAtlas G {φ : OpenPartialHomeomorph M X | φ.toPartialHomeomorph ∈ T.atlas} := by
  refine ⟨fun x => ?_, fun φ hφ ψ hψ x hx => T.transition _ hφ _ hψ x hx⟩
  obtain ⟨φ, hφ, hx⟩ := T.exists_mem_source x
  exact ⟨⟨φ, T.isOpen_source φ hφ, hT φ hφ⟩, hφ, hx⟩

/-- Passing from a structure to its atlas in the sense of `GXStructure` and back to the structure
that this atlas defines gives the structure back. -/
theorem Structure.ofAtlas_isAtlas_of_gxStructure (S : Structure G X M)
    (hT : ∀ φ ∈ S.toGXStructure.atlas, IsOpen φ.target) :
    Structure.ofAtlas (isAtlas_of_gxStructure S.toGXStructure hT) = S := by
  refine Structure.ofAtlas_eq_of_subset S _ ?_
  rintro φ ⟨ψ, hψ, h⟩
  rwa [← OpenPartialHomeomorph.toPartialHomeomorph_injective h]

end Atlases

section Model

variable (G X : Type*) [Group G] [MulAction G X] [TopologicalSpace X]

/-- The identity chart alone is a `(G, X)`-atlas of `X`. -/
theorem isAtlas_singleton_refl : IsAtlas G ({OpenPartialHomeomorph.refl X} : Set _) := by
  refine ⟨fun x => ⟨_, rfl, mem_univ x⟩, ?_⟩
  rintro φ rfl ψ rfl x -
  exact ⟨1, Filter.Eventually.of_forall fun y => (one_smul G y).symm⟩

/-- The structure of the model space: the `(G, X)`-structure on `X` itself defined by the
identity chart. -/
def Structure.model : Structure G X X :=
  Structure.ofAtlas (isAtlas_singleton_refl G X)

/-- The charts of the model structure are the local homeomorphisms between open subsets of `X`
that agree near each point of their domain with the action of an element of `G`: the members of
the pseudogroup generated by `G`. -/
theorem Structure.mem_atlas_model_iff (φ : OpenPartialHomeomorph X X) :
    φ ∈ (Structure.model G X).atlas ↔ ∀ x ∈ φ.source, ∃ g : G, ∀ᶠ y in 𝓝 x, φ y = g • y := by
  constructor
  · intro h x hx
    exact h _ rfl x ⟨hx, mem_univ x⟩
  · rintro h ψ rfl x hx
    exact h x hx.1

/-- The identity is a chart of the model structure. -/
theorem Structure.refl_mem_atlas_model :
    OpenPartialHomeomorph.refl X ∈ (Structure.model G X).atlas :=
  Structure.subset_atlas_ofAtlas (isAtlas_singleton_refl G X) rfl

/-- The action of each element of `G` is a chart of the model structure. -/
theorem Structure.smul_mem_atlas_model [ContinuousConstSMul G X] (g : G) :
    (Homeomorph.smul g).toOpenPartialHomeomorph ∈ (Structure.model G X).atlas :=
  (Structure.mem_atlas_model_iff G X _).2 fun _ _ => ⟨g, Filter.Eventually.of_forall fun _ => rfl⟩

/-- The identity of each open subset of `X` is a chart of the model structure. -/
theorem Structure.ofSet_mem_atlas_model {U : Set X} (hU : IsOpen U) :
    OpenPartialHomeomorph.ofSet U hU ∈ (Structure.model G X).atlas :=
  (Structure.mem_atlas_model_iff G X _).2 fun _ _ =>
    ⟨1, Filter.Eventually.of_forall fun y => (one_smul G y).symm⟩

end Model

section Line

/-- The doubling map of the real line. -/
noncomputable def doubling : OpenPartialHomeomorph ℝ ℝ :=
  (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).toOpenPartialHomeomorph

/-- Every translation of the real line is a chart of the structure of the line modelled on the
line with its group of translations. -/
theorem Structure.addLeft_mem_atlas_model (a : ℝ) :
    (Homeomorph.addLeft a).toOpenPartialHomeomorph ∈
      (Structure.model (Multiplicative ℝ) ℝ).atlas :=
  (Structure.mem_atlas_model_iff _ _ _).2 fun _ _ =>
    ⟨Multiplicative.ofAdd a, Filter.Eventually.of_forall fun _ => rfl⟩

/-- The doubling map is not a chart of the structure of the real line modelled on the line with
its group of translations: it is not a translation near any point. -/
theorem Structure.doubling_notMem_atlas_model :
    doubling ∉ (Structure.model (Multiplicative ℝ) ℝ).atlas := by
  intro h
  obtain ⟨g, hg⟩ := (Structure.mem_atlas_model_iff _ _ _).1 h 0 (mem_univ _)
  have h0 : (2 : ℝ) * 0 = g.toAdd + 0 := hg.self_of_nhds
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hg
  have h1 : (2 : ℝ) * (ε / 2) = g.toAdd + ε / 2 :=
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
  linarith

/-- The doubling map is a chart of the structure of the real line modelled on the line with the
group of dilations, the action of the nonzero real numbers by multiplication. -/
theorem Structure.doubling_mem_atlas_model_units :
    doubling ∈ (Structure.model ℝˣ ℝ).atlas :=
  (Structure.mem_atlas_model_iff _ _ _).2 fun _ _ =>
    ⟨Units.mk0 2 two_ne_zero, Filter.Eventually.of_forall fun _ => rfl⟩

/-- The structures of the real line defined by the identity chart and by the doubling map are
different for the group of translations. -/
theorem Structure.ofAtlas_doubling_ne_model
    (h : IsAtlas (Multiplicative ℝ) ({doubling} : Set (OpenPartialHomeomorph ℝ ℝ))) :
    Structure.ofAtlas h ≠ Structure.model (Multiplicative ℝ) ℝ := fun he =>
  Structure.doubling_notMem_atlas_model (he ▸ Structure.subset_atlas_ofAtlas h rfl)

/-- The doubling map alone is an atlas of the real line for the group of translations. -/
theorem isAtlas_singleton_doubling :
    IsAtlas (Multiplicative ℝ) ({doubling} : Set (OpenPartialHomeomorph ℝ ℝ)) := by
  refine ⟨fun x => ⟨_, rfl, mem_univ x⟩, ?_⟩
  rintro φ rfl ψ rfl x -
  exact ⟨1, Filter.Eventually.of_forall fun y => (one_smul _ _).symm⟩

/-- The two-piece chart of the line, the identity on `(0, 1)` and the translation by `1` on
`(2, 3)`, is a chart of the structure of the real line modelled on the line with its group of
translations: near each point of its domain it is a translation. -/
theorem Structure.twoPieceChart_mem_atlas_model :
    Real.twoPieceChart ∈ (Structure.model (Multiplicative ℝ) ℝ).atlas := by
  refine (Structure.mem_atlas_model_iff _ _ _).2 fun x hx => ?_
  obtain ⟨a, ha⟩ := Real.exists_eventually_twoPieceChart_eq_add hx
  exact ⟨Multiplicative.ofAdd a, ha⟩

/-- The element of the group varies from point to point: the two-piece chart and the identity
chart are charts of the same structure, but no single translation carries the identity to the
two-piece chart on the whole common part of their domains. -/
theorem not_exists_forall_twoPieceChart_eq_smul :
    ¬ ∃ g : Multiplicative ℝ,
      ∀ y ∈ Real.twoPieceChart.source ∩ (OpenPartialHomeomorph.refl ℝ).source,
        Real.twoPieceChart y = g • y := by
  rintro ⟨g, hg⟩
  exact Real.not_exists_forall_twoPieceChart_eq_add
    ⟨g.toAdd, fun y hy => hg y ⟨hy, mem_univ y⟩⟩

end Line

section Quotients

variable {G X M : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace M]

/-- **Quotients are `(G, X)`-manifolds.** Let `π : X → M` be a surjective local homeomorphism
such that two points with the same image differ by an element of `G` that commutes with `π`, as
for the projection onto the orbit space of a subgroup of `G` that acts freely and properly
discontinuously. Then the local inverses of `π`, the charts `φ` with `π (φ x) = x`, form a
`(G, X)`-atlas of `M`. -/
theorem isAtlas_setOf_section [ContinuousConstSMul G X] {π : X → M} (hπ : IsLocalHomeomorph π)
    (hs : Function.Surjective π)
    (hfib : ∀ x y, π x = π y → ∃ g : G, g • x = y ∧ ∀ z, π (g • z) = π z) :
    IsAtlas G {φ : OpenPartialHomeomorph M X | ∀ x ∈ φ.source, π (φ x) = x} := by
  refine ⟨fun x => ?_, fun φ hφ ψ hψ x hx => ?_⟩
  · obtain ⟨p, rfl⟩ := hs x
    obtain ⟨e, hp, he⟩ := hπ p
    refine ⟨e.symm, fun y hy => ?_, ?_⟩
    · rw [he]
      exact e.right_inv hy
    · rw [he]
      exact e.map_source hp
  · obtain ⟨g, hg, hgπ⟩ := hfib (φ x) (ψ x) ((hφ x hx.1).trans (hψ x hx.2).symm)
    obtain ⟨e, hp, he⟩ := hπ (ψ x)
    refine ⟨g, ?_⟩
    have h1 : ∀ᶠ y in 𝓝 x, ψ y ∈ e.source :=
      (ψ.continuousAt hx.2).preimage_mem_nhds (e.open_source.mem_nhds hp)
    have h2 : ∀ᶠ y in 𝓝 x, g • φ y ∈ e.source := by
      have hc : ContinuousAt (fun y => g • φ y) x :=
        (continuous_const_smul g).continuousAt.comp (φ.continuousAt hx.1)
      exact hc.preimage_mem_nhds (e.open_source.mem_nhds (by rw [hg]; exact hp))
    have h3 : ∀ᶠ y in 𝓝 x, y ∈ φ.source ∩ ψ.source :=
      (φ.open_source.inter ψ.open_source).mem_nhds hx
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
    apply e.injOn hy1 hy2
    rw [← he, hψ y hy3.2, hgπ, hφ y hy3.1]

/-- The structure of a quotient: the `(G, X)`-structure on `M` defined by the local inverses of
a surjective local homeomorphism `π : X → M` whose fibres are orbits of elements of `G` that
commute with `π`. -/
def Structure.ofSections [ContinuousConstSMul G X] {π : X → M} (hπ : IsLocalHomeomorph π)
    (hs : Function.Surjective π)
    (hfib : ∀ x y, π x = π y → ∃ g : G, g • x = y ∧ ∀ z, π (g • z) = π z) : Structure G X M :=
  Structure.ofAtlas (isAtlas_setOf_section hπ hs hfib)

/-- Every local inverse of the projection is a chart of the structure of a quotient. -/
theorem Structure.mem_atlas_ofSections [ContinuousConstSMul G X] {π : X → M}
    (hπ : IsLocalHomeomorph π) (hs : Function.Surjective π)
    (hfib : ∀ x y, π x = π y → ∃ g : G, g • x = y ∧ ∀ z, π (g • z) = π z)
    {φ : OpenPartialHomeomorph M X} (hφ : ∀ x ∈ φ.source, π (φ x) = x) :
    φ ∈ (Structure.ofSections hπ hs hfib).atlas :=
  Structure.subset_atlas_ofAtlas (isAtlas_setOf_section hπ hs hfib) hφ

/-- The charts of the structure of a quotient are local inverses of the projection up to the
group: near each point of its domain a chart `φ` is a local inverse of `π` followed by an
element of `G`. -/
theorem Structure.exists_eventually_of_mem_atlas_ofSections [ContinuousConstSMul G X] {π : X → M}
    (hπ : IsLocalHomeomorph π) (hs : Function.Surjective π)
    (hfib : ∀ x y, π x = π y → ∃ g : G, g • x = y ∧ ∀ z, π (g • z) = π z)
    {φ : OpenPartialHomeomorph M X} (hφ : φ ∈ (Structure.ofSections hπ hs hfib).atlas) {x : M}
    (hx : x ∈ φ.source) : ∃ g : G, ∀ᶠ y in 𝓝 x, π (g • φ y) = y := by
  obtain ⟨ψ, hψ, hxψ⟩ := (isAtlas_setOf_section hπ hs hfib).1 x
  obtain ⟨g, hg⟩ := hφ ψ hψ x ⟨hx, hxψ⟩
  refine ⟨g⁻¹, ?_⟩
  filter_upwards [hg, ψ.open_source.mem_nhds hxψ] with y hy hy'
  rw [hy, inv_smul_smul, hψ y hy']

/-- **Example: the circle.** The circle is a manifold modelled on the real line with its group
of translations: the local inverses of `x ↦ e^{ix}` form an atlas. -/
theorem isAtlas_circle :
    IsAtlas (Multiplicative ℝ)
      {φ : OpenPartialHomeomorph Circle ℝ | ∀ u ∈ φ.source, Circle.exp (φ u) = u} := by
  refine isAtlas_setOf_section Circle.isCoveringMap_exp.isLocalHomeomorph Circle.exp_surjective
    fun x y h => ⟨Multiplicative.ofAdd (y - x), ?_, fun z => ?_⟩
  · change y - x + x = y
    ring
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    change Circle.exp (y - x + z) = Circle.exp z
    exact Circle.exp_eq_exp.2 ⟨-m, by push_cast; linarith⟩

/-- The structure of the circle as the quotient of the real line by the translations by the
multiples of `2π`, modelled on the line with its group of translations. -/
noncomputable def Structure.circle : Structure (Multiplicative ℝ) ℝ Circle :=
  Structure.ofAtlas isAtlas_circle

/-- Every local inverse of `x ↦ e^{ix}` is a chart of the circle. -/
theorem Structure.mem_atlas_circle {φ : OpenPartialHomeomorph Circle ℝ}
    (hφ : ∀ u ∈ φ.source, Circle.exp (φ u) = u) : φ ∈ Structure.circle.atlas :=
  Structure.subset_atlas_ofAtlas isAtlas_circle hφ

/-- Every point of the circle lies in the domain of a chart that is a local inverse of
`x ↦ e^{ix}`: a branch of the angle. -/
theorem Structure.exists_mem_atlas_circle (u : Circle) :
    ∃ φ ∈ Structure.circle.atlas, u ∈ φ.source ∧ ∀ v ∈ φ.source, Circle.exp (φ v) = v := by
  obtain ⟨φ, hφ, hu⟩ := isAtlas_circle.1 u
  exact ⟨φ, Structure.mem_atlas_circle hφ, hu, hφ⟩

/-- A chart of the circle measures the angle up to a constant near each point of its domain:
`e^{i φ(v)}` is `v` times a constant. -/
theorem Structure.exists_eventually_of_mem_atlas_circle {φ : OpenPartialHomeomorph Circle ℝ}
    (hφ : φ ∈ Structure.circle.atlas) {u : Circle} (hu : u ∈ φ.source) :
    ∃ a : ℝ, ∀ᶠ v in 𝓝 u, Circle.exp (a + φ v) = v := by
  obtain ⟨ψ, hψ, huψ⟩ := isAtlas_circle.1 u
  obtain ⟨g, hg⟩ := hφ ψ hψ u ⟨hu, huψ⟩
  refine ⟨-g.toAdd, ?_⟩
  filter_upwards [hg, ψ.open_source.mem_nhds huψ] with v hv hv'
  rw [hv]
  change Circle.exp (-g.toAdd + (g.toAdd + ψ v)) = v
  rw [neg_add_cancel_left, hψ v hv']

/-- No chart of a compact nonempty space into the real line is defined everywhere: its image
would be a compact open subset of the line. -/
theorem source_ne_univ_of_compactSpace [CompactSpace M] [Nonempty M]
    (φ : OpenPartialHomeomorph M ℝ) : φ.source ≠ univ := by
  intro h
  have hc : IsCompact φ.target := by
    rw [← φ.image_source_eq_target, h]
    exact isCompact_univ.image_of_continuousOn (by rw [← h]; exact φ.continuousOn)
  have hne : φ.target.Nonempty :=
    ⟨φ (Classical.arbitrary M), φ.map_source (h ▸ mem_univ _)⟩
  have huniv : φ.target = univ := IsClopen.eq_univ ⟨hc.isClosed, φ.open_target⟩ hne
  exact noncompact_univ ℝ (huniv ▸ hc)

/-- The circle needs several charts: no chart of its structure is defined on the whole
circle. -/
theorem Structure.source_ne_univ_of_mem_atlas_circle {φ : OpenPartialHomeomorph Circle ℝ}
    (_hφ : φ ∈ Structure.circle.atlas) : φ.source ≠ univ :=
  source_ne_univ_of_compactSpace φ

/-- Two charts of the circle differ, near each point of the overlap of their domains, by a
translation by a multiple of `2π` when both are local inverses of `x ↦ e^{ix}`. -/
theorem Structure.exists_int_eventually_of_section_circle {φ ψ : OpenPartialHomeomorph Circle ℝ}
    (hφ : ∀ u ∈ φ.source, Circle.exp (φ u) = u) (hψ : ∀ u ∈ ψ.source, Circle.exp (ψ u) = u)
    {u : Circle} (hu : u ∈ φ.source ∩ ψ.source) :
    ∃ m : ℤ, ∀ᶠ v in 𝓝 u, ψ v = m * (2 * Real.pi) + φ v := by
  obtain ⟨g, hg⟩ := Structure.circle.compatible φ (Structure.mem_atlas_circle hφ) ψ
    (Structure.mem_atlas_circle hψ) u hu
  have h0 : ψ u = g.toAdd + φ u := hg.self_of_nhds
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hψ u hu.2).trans (hφ u hu.1).symm)
  refine ⟨m, ?_⟩
  filter_upwards [hg] with v hv
  rw [hv]
  change g.toAdd + φ v = _
  have : g.toAdd = m * (2 * Real.pi) := by linarith
  rw [this]

end Quotients

section NonExamples

variable (G : Type*) [Group G] [MulAction G ℝ]

/-- A one-point space carries no structure modelled on the real line, whatever the group: the
image of a chart would be an open subset of the line with one point. -/
theorem Structure.isEmpty_punit : IsEmpty (Structure G ℝ PUnit) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨φ, -, hx⟩ := S.exists_mem_atlas PUnit.unit
  have htarget : φ.target = {φ PUnit.unit} := by
    refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 (φ.map_source hx))
    rw [mem_singleton_iff, ← φ.right_inv hy]
  have hopen : IsOpen ({φ PUnit.unit} : Set ℝ) := htarget ▸ φ.open_target
  exact not_isOpen_singleton _ hopen

end NonExamples

end GX
