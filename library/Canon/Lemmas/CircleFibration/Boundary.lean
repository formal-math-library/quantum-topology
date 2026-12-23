/-
The boundary of the total space of a surface bundle over the circle.
-/
import Canon.Surface.Basic
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# The boundary of a surface bundle over the circle

Let `f : N → S¹` be a locally trivial map on a connected 3-manifold with boundary, and suppose
that the connected component `C₀` of a point `x₀` in its fibre is a compact surface of genus `g`
with `n` boundary circles (`Surface.IsOfType C₀ g n 0`).  Then `N` has no boundary exactly when
`n = 0`.

The total space is locally the product of an open subset of the circle with the fibre.  So a
boundary point of the fibre gives a boundary point of `N`, and a point at which the fibre is
planar has a neighbourhood in `N` homeomorphic to an open subset of `ℝ³`.  That all points of
the fibre through a point `x` are planar on the component of `x` is a property of `x` that does
not change under small moves of `x`, because the components of the fibres are open in them; on
the connected space `N` it holds everywhere once it holds at `x₀`.

## Main statements

* `Bundle.Trivialization.locallyConnectedSpace_fiber`: a fibre of a locally trivial map on a
  locally connected space is locally connected.
* `Bundle.Trivialization.forall_isPlanarAt_fiber`: if the component of one point in its fibre is
  planar at all its points, every fibre is planar at all its points.
* `Bundle.Trivialization.exists_mem_boundary_of_mem_boundary_fiber`: a boundary point of a fibre
  over the circle gives a boundary point of the total space.
* `Manifold3.boundary_eq_empty_iff_of_isOfType_of_iff`: the boundary of `N` is empty exactly when
  `n = 0`, given that the boundary of `C₀` is empty exactly when `n = 0`.
* `Manifold3.boundary_eq_empty_iff_of_isOfType`: the boundary of `N` is empty exactly when
  `n = 0`.
-/

open Set Topology Bundle

open scoped Manifold ContDiff

namespace Bundle.Trivialization

variable {Z B F : Type*} [TopologicalSpace Z] [TopologicalSpace B] [TopologicalSpace F]
  {proj : Z → B}

/-- The fibre of a local trivialisation of a map on a locally connected space is locally
connected, if the base set is not empty: it is the image of an open subset of the total space
under the open map `x ↦ (e x).2`. -/
theorem locallyConnectedSpace_fiber [LocallyConnectedSpace Z] (e : Trivialization F proj) {b : B}
    (hb : b ∈ e.baseSet) : LocallyConnectedSpace F := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro y U hU
  have hmem : (b, y) ∈ e.target := e.mem_target.2 hb
  have hx : e.toOpenPartialHomeomorph.symm (b, y) ∈ e.source :=
    e.toOpenPartialHomeomorph.map_target hmem
  have hex : e (e.toOpenPartialHomeomorph.symm (b, y)) = (b, y) :=
    e.toOpenPartialHomeomorph.right_inv hmem
  have hW : e.source ∩ e ⁻¹' (univ ×ˢ interior U) ∈ 𝓝 (e.toOpenPartialHomeomorph.symm (b, y)) := by
    refine (e.toOpenPartialHomeomorph.isOpen_inter_preimage
      (isOpen_univ.prod isOpen_interior)).mem_nhds ⟨hx, ?_⟩
    rw [mem_preimage]
    change e (e.toOpenPartialHomeomorph.symm (b, y)) ∈ _
    rw [hex]
    exact ⟨mem_univ _, mem_interior_iff_mem_nhds.2 hU⟩
  obtain ⟨V, hVW, hVo, hxV, hVc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› _ _ hW
  have hVs : V ⊆ e.source := fun v hv => (hVW hv).1
  refine ⟨(fun v => (e v).2) '' V, ?_, ?_, ⟨_, hxV, congrArg Prod.snd hex⟩, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact interior_subset (hVW hv).2.2
  · have h1 : IsOpen (e '' V) :=
      e.toOpenPartialHomeomorph.isOpen_image_of_subset_source hVo hVs
    have h2 : (fun v => (e v).2) '' V = Prod.snd '' (e '' V) := by
      rw [image_image]
    rw [h2]
    exact isOpenMap_snd _ h1
  · exact hVc.image _ (continuous_snd.comp_continuousOn
      (e.toOpenPartialHomeomorph.continuousOn.mono hVs))

end Bundle.Trivialization

namespace Surface

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism carries the statement that a space is planar at all points of the component
of `p` to the same statement for the component of the image of `p`. -/
theorem forall_mem_connectedComponent_isPlanarAt_homeomorph_iff (h : X ≃ₜ Y) (p : X) :
    (∀ k ∈ connectedComponent (h p), IsPlanarAt k) ↔ ∀ z ∈ connectedComponent p, IsPlanarAt z := by
  constructor
  · intro H z hz
    rw [← isPlanarAt_homeomorph_iff h]
    exact H _ (h.continuous.image_connectedComponent_subset p (mem_image_of_mem _ hz))
  · intro H k hk
    have hk' : h.symm k ∈ connectedComponent p := by
      have := h.symm.continuous.image_connectedComponent_subset (h p) (mem_image_of_mem _ hk)
      rwa [h.symm_apply_apply] at this
    have := H _ hk'
    rwa [← isPlanarAt_homeomorph_iff h, h.apply_symm_apply] at this

end Surface

namespace Bundle.Trivialization

variable {Z B : Type*} [TopologicalSpace Z] [TopologicalSpace B] {proj : Z → B}

/-- For a trivialisation `e` with fibre `F` and a point `x` over its base set, the fibre through
`x` is planar at all points of the component of `x` exactly when `F` is planar at all points of
the component of `(e x).2`. -/
theorem forall_isPlanarAt_component_iff {F : Type*} [TopologicalSpace F]
    (e : Trivialization F proj) {x : Z} (hx : proj x ∈ e.baseSet) :
    (∀ z ∈ connectedComponent (⟨x, rfl⟩ : proj ⁻¹' {proj x}), Surface.IsPlanarAt z) ↔
      ∀ k ∈ connectedComponent (e x).2, Surface.IsPlanarAt k := by
  rw [← Surface.forall_mem_connectedComponent_isPlanarAt_homeomorph_iff
    (e.preimageSingletonHomeomorph hx) ⟨x, rfl⟩, e.preimageSingletonHomeomorph_apply]

/-- Let `proj` be a locally trivial map on a connected and locally connected space.  If the fibre
through one point `x₀` is planar at all points of the component of `x₀`, then every fibre is
planar at all its points. -/
theorem forall_isPlanarAt_fiber [LocallyConnectedSpace Z] [PreconnectedSpace Z]
    (h : ∀ b : B, ∃ e : Trivialization (proj ⁻¹' {b}) proj, b ∈ e.baseSet) (x₀ : Z)
    (h₀ : ∀ z ∈ connectedComponent (⟨x₀, rfl⟩ : proj ⁻¹' {proj x₀}), Surface.IsPlanarAt z)
    (x : Z) : Surface.IsPlanarAt (⟨x, rfl⟩ : proj ⁻¹' {proj x}) := by
  have key : ∀ x : Z, ∃ W : Set Z, IsOpen W ∧ x ∈ W ∧ ∀ w ∈ W,
      ((∀ z ∈ connectedComponent (⟨w, rfl⟩ : proj ⁻¹' {proj w}), Surface.IsPlanarAt z) ↔
        ∀ z ∈ connectedComponent (⟨x, rfl⟩ : proj ⁻¹' {proj x}), Surface.IsPlanarAt z) := by
    intro x
    obtain ⟨e, hb⟩ := h (proj x)
    have : LocallyConnectedSpace (proj ⁻¹' {proj x}) := e.locallyConnectedSpace_fiber hb
    have hxs : x ∈ e.source := e.mem_source.2 hb
    refine ⟨e.source ∩ e ⁻¹' (univ ×ˢ connectedComponent (e x).2),
      e.toOpenPartialHomeomorph.isOpen_inter_preimage (isOpen_univ.prod isOpen_connectedComponent),
      ⟨hxs, mem_univ _, mem_connectedComponent⟩, ?_⟩
    rintro w ⟨hws, -, hwK⟩
    rw [e.forall_isPlanarAt_component_iff (e.mem_source.1 hws),
      e.forall_isPlanarAt_component_iff hb, connectedComponent_eq hwK]
  have hclopen : IsClopen {x : Z | ∀ z ∈ connectedComponent (⟨x, rfl⟩ : proj ⁻¹' {proj x}),
      Surface.IsPlanarAt z} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro x hx
      obtain ⟨W, hW, hxW, hWx⟩ := key x
      exact ⟨W, fun w hw hmem => hx ((hWx w hw).1 hmem), hW, hxW⟩
    · rw [isOpen_iff_forall_mem_open]
      intro x hx
      obtain ⟨W, hW, hxW, hWx⟩ := key x
      exact ⟨W, fun w hw => (hWx w hw).2 hx, hW, hxW⟩
  have huniv := hclopen.eq_univ ⟨x₀, h₀⟩
  have hx : x ∈ {x : Z | ∀ z ∈ connectedComponent (⟨x, rfl⟩ : proj ⁻¹' {proj x}),
      Surface.IsPlanarAt z} := by
    rw [huniv]
    exact mem_univ _
  exact hx _ mem_connectedComponent

variable {f : Z → Circle}

/-- A point of the total space of a locally trivial map to the circle at which the fibre is planar
has a neighbourhood homeomorphic to an open subset of `ℝ³`. -/
theorem exists_chart_of_isPlanarAt_fiber
    (h : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) {x : Z}
    (hx : Surface.IsPlanarAt (⟨x, rfl⟩ : f ⁻¹' {f x})) :
    ∃ Ψ : OpenPartialHomeomorph Z (EuclideanSpace ℝ (Fin (1 + 2))), x ∈ Ψ.source := by
  obtain ⟨e, hb⟩ := h (f x)
  have hxs : x ∈ e.source := e.mem_source.2 hb
  have hpl : Surface.IsPlanarAt (e x).2 := by
    have := (Surface.isPlanarAt_homeomorph_iff (e.preimageSingletonHomeomorph hb)).2 hx
    rwa [e.preimageSingletonHomeomorph_apply] at this
  obtain ⟨Θ, hΘ⟩ := TopManifold.exists_chart_prod (k := 1) (m := 2)
    (TopManifold.exists_chart_circle (f x)) hpl
  refine ⟨e.toOpenPartialHomeomorph.trans Θ, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨hxs, ?_⟩
  rw [mem_preimage]
  have hex : e x = (f x, (e x).2) := Prod.ext (e.coe_fst hxs) rfl
  change e x ∈ Θ.source
  rw [hex]
  exact hΘ

/-- A boundary point of a fibre of a locally trivial map to the circle gives a boundary point of
the total space. -/
theorem exists_mem_boundary_of_mem_boundary_fiber {b : Circle}
    (e : Trivialization (f ⁻¹' {b}) f) (hb : b ∈ e.baseSet) {y : f ⁻¹' {b}}
    (hy : y ∈ TopManifold.boundary 2 (f ⁻¹' {b})) :
    ∃ x : Z, x ∈ TopManifold.boundary (2 + 1) Z := by
  have hy' : ∃ ψ : OpenPartialHomeomorph (f ⁻¹' {b}) (EuclideanHalfSpace 2), y ∈ ψ.source := by
    obtain ⟨Φ, hΦ, -⟩ := hy
    exact ⟨Φ, hΦ⟩
  obtain ⟨Φ, hΦ, h0⟩ := (TopManifold.mem_boundary_prod_iff' (k := 2) (m := 1)
    (TopManifold.exists_chart_circle b) hy').2 hy
  have hmem : (b, y) ∈ e.target := e.mem_target.2 hb
  have hex : e (e.toOpenPartialHomeomorph.symm (b, y)) = (b, y) :=
    e.toOpenPartialHomeomorph.right_inv hmem
  refine ⟨e.toOpenPartialHomeomorph.symm (b, y), e.toOpenPartialHomeomorph.trans Φ, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨e.toOpenPartialHomeomorph.map_target hmem, ?_⟩
    change e (e.toOpenPartialHomeomorph.symm (b, y)) ∈ Φ.source
    rw [hex]
    exact hΦ
  · change (Φ (e (e.toOpenPartialHomeomorph.symm (b, y)))).1 0 = 0
    rw [hex]
    exact h0

end Bundle.Trivialization

/-- In a locally connected subspace `A`, the component of a point, as a subspace of the ambient
space, is an open subspace of `A`. -/
theorem isOpenEmbedding_inclusion_connectedComponentIn {Z : Type*} [TopologicalSpace Z]
    {A : Set Z} [LocallyConnectedSpace A] {x : Z} (hx : x ∈ A) :
    IsOpenEmbedding (inclusion (connectedComponentIn_subset A x)) := by
  refine ⟨IsEmbedding.inclusion _, ?_⟩
  have hr : range (inclusion (connectedComponentIn_subset A x)) =
      connectedComponent (⟨x, hx⟩ : A) := by
    rw [range_inclusion, connectedComponentIn_eq_image hx]
    ext p
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨q, hq, hqp⟩
      rwa [← Subtype.ext hqp]
    · exact fun hp => ⟨p, hp, rfl⟩
  rw [hr]
  exact isOpen_connectedComponent

namespace Manifold3

variable {N : Type*} [TopologicalSpace N] [PreconnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N]

/-- **The boundary of a surface bundle over the circle**, given the boundary of the fibre.  Let
`f` be a locally trivial map from a connected 3-manifold with boundary `N` to the circle, such
that the connected component `C₀` of `x₀` in its fibre has type `(g, n, 0)`.  If the boundary of
`C₀` is empty exactly when `n = 0`, then so is the boundary of `N`. -/
theorem boundary_eq_empty_iff_of_isOfType_of_iff (f : C(N, Circle))
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) (x₀ : N) {g n : ℕ}
    (hF : Surface.IsOfType ↥(connectedComponentIn (f ⁻¹' {f x₀}) x₀) g n 0)
    (hsurf : TopManifold.boundary 2 ↥(connectedComponentIn (f ⁻¹' {f x₀}) x₀) = ∅ ↔ n = 0) :
    (𝓡∂ 3).boundary N = ∅ ↔ n = 0 := by
  have : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) N
  obtain ⟨e₀, hb₀⟩ := hf (f x₀)
  have : LocallyConnectedSpace (f ⁻¹' {f x₀}) := e₀.locallyConnectedSpace_fiber hb₀
  have hι := isOpenEmbedding_inclusion_connectedComponentIn (A := f ⁻¹' {f x₀}) (x := x₀) rfl
  rw [← TopManifold.boundary_eq_modelBoundary]
  constructor
  · intro hN
    by_contra hn
    obtain ⟨s, hs⟩ := nonempty_iff_ne_empty.2 (fun h => hn (hsurf.1 h))
    have hs' := (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 2) hι s).2 hs
    obtain ⟨x, hx⟩ := e₀.exists_mem_boundary_of_mem_boundary_fiber hb₀ hs'
    have hx' : x ∈ TopManifold.boundary 3 N := hx
    rw [hN] at hx'
    exact hx'
  · intro hn
    obtain ⟨D, P, hD, hdisj, hDP, -, ⟨E⟩⟩ := hF
    have hM : ∀ x : Surface.standard g, Surface.IsPlanarAt x := fun x =>
      Surface.StandardModel.exists_chart g x
    have hpl : ∀ s : ↥(connectedComponentIn (f ⁻¹' {f x₀}) x₀), Surface.IsPlanarAt s :=
      (Surface.forall_isPlanarAt_iff_of_homeomorph D (P : Set (Surface.standard g)) hM
        (fun j => (hD j).continuous) (fun j => (hD j).injective) hdisj P.finite_toSet hDP E).2 hn
    have h₀ : ∀ z ∈ connectedComponent (⟨x₀, rfl⟩ : f ⁻¹' {f x₀}), Surface.IsPlanarAt z := by
      intro z hz
      have hz' : (z : N) ∈ connectedComponentIn (f ⁻¹' {f x₀}) x₀ := by
        rw [connectedComponentIn_eq_image (show x₀ ∈ f ⁻¹' {f x₀} from rfl)]
        exact mem_image_of_mem _ hz
      exact (hpl ⟨z, hz'⟩).map hι
    refine TopManifold.boundary_eq_empty_of_forall_exists_chart (n := 3) fun x => ?_
    exact Trivialization.exists_chart_of_isPlanarAt_fiber hf
      (Trivialization.forall_isPlanarAt_fiber hf x₀ h₀ x)

/-- **The boundary of a surface bundle over the circle.**  Let `f` be a locally trivial map from
a connected 3-manifold with boundary `N` to the circle, such that the connected component of `x₀`
in its fibre has type `(g, n, 0)`.  Then the boundary of `N` is empty exactly when `n = 0`. -/
theorem boundary_eq_empty_iff_of_isOfType (f : C(N, Circle))
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) (x₀ : N) {g n : ℕ}
    (hF : Surface.IsOfType ↥(connectedComponentIn (f ⁻¹' {f x₀}) x₀) g n 0) :
    (𝓡∂ 3).boundary N = ∅ ↔ n = 0 :=
  boundary_eq_empty_iff_of_isOfType_of_iff f hf x₀ hF hF.topManifold_boundary_eq_empty_iff

end Manifold3
