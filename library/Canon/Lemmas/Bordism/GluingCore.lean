/-
The core of a component of a gluing of two-dimensional bordisms, and its thickening by annuli.
-/
import Canon.Lemmas.Bordism.GluingSeam
import Canon.Lemmas.Surface.TypeUnion

/-!
# The core of a component of a gluing

Let `W` be a gluing of the two-dimensional bordisms `E` and `W'` along `j₁` and `j₂`, and let
`uP` be a component of `E`.  The *core* of a component `c` of `W` is the union of the images of
the components of `W'` in `c` and of the image of `uP`, if it lies in `c`.  When all the other
components of `E` are annuli attached along one circle each, the component `c` is the core with
collars attached, and has the type of the core.

## Main definitions

* `BordismB.IsGluing.core h uP c`: the core of the component `c`.

## Main results

* `BordismB.IsGluing.isOfType_fibre_of_isOfType_core`: a component has the type of its core.
* `BordismB.IsGluing.core_eq_of_not_mem`, `BordismB.IsGluing.core_eq_of_forall_ne`,
  `BordismB.IsGluing.core_eq_union`: the core as a union of one or two pieces.
* `BordismB.IsGluing.exists_isOfType_core_of_one_circle`,
  `BordismB.IsGluing.exists_isOfType_core_of_two_components`: the type of a core whose pieces are
  joined along single circles; the genera add.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

namespace Surface

/-- A surface with a point that has no planar neighbourhood has a boundary circle. -/
theorem IsOfType.exists_eq_add_one_of_not_isPlanarAt {S : Type*} [TopologicalSpace S]
    {g n p : ℕ} (h : IsOfType S g n p) {x : S} (hx : ¬ IsPlanarAt x) : ∃ n', n = n' + 1 := by
  refine Nat.exists_eq_succ_of_ne_zero fun hn => ?_
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := h
  have hM : ∀ x : ↥(standard g), IsPlanarAt x := fun x => StandardModel.exists_chart g x
  exact hx ((forall_isPlanarAt_iff_of_homeomorph D (P : Set (standard g)) hM
    (fun j => (hD j).continuous) (fun j => (hD j).injective) hdisj P.finite_toSet hDP e).2 hn x)

/-- A point of `A` off the closed set `B` without planar neighbourhood in `A` has no planar
neighbourhood in a set `C = A ∪ B`. -/
theorem not_isPlanarAt_of_eq_union {X : Type*} [TopologicalSpace X] {A B C : Set X}
    (hC : C = A ∪ B) (hB : IsClosed B) {x : X} (hxA : x ∈ A) (hxB : x ∉ B)
    (hx : ¬ IsPlanarAt (⟨x, hxA⟩ : ↥A)) (hxC : x ∈ C) : ¬ IsPlanarAt (⟨x, hxC⟩ : ↥C) := by
  subst hC
  rwa [isPlanarAt_union_iff hB hxA hxB]

end Surface

namespace BordismB

namespace IsGluing

open ClosedOrientedManifold

variable {M N L : ClosedOrientedManifold 1} {E : BordismB M L} {W' : BordismB L N}
  {W : BordismB M N} {j₁ : E.carrier → W.carrier} {j₂ : W'.carrier → W.carrier}

/-- The fibres of the projection to the connected components are closed. -/
theorem _root_.ConnectedComponents.isClosed_mk_preimage_singleton {α : Type*}
    [TopologicalSpace α] (c : ConnectedComponents α) :
    IsClosed (ConnectedComponents.mk ⁻¹' {c}) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [connectedComponents_preimage_singleton]
  exact isClosed_connectedComponent

/-- The image of a component of the first piece is closed in a gluing. -/
theorem isClosed_image_fibre_left (h : IsGluing E W' W j₁ j₂)
    (u : ConnectedComponents E.carrier) : IsClosed (j₁ '' (ConnectedComponents.mk ⁻¹' {u})) :=
  h.isClosedEmbedding_left.isClosedMap _ u.isClosed_mk_preimage_singleton

/-- The image of a component of the second piece is closed in a gluing. -/
theorem isClosed_image_fibre_right (h : IsGluing E W' W j₁ j₂)
    (v : ConnectedComponents W'.carrier) : IsClosed (j₂ '' (ConnectedComponents.mk ⁻¹' {v})) :=
  h.isClosedEmbedding_right.isClosedMap _ v.isClosed_mk_preimage_singleton

/-- A seam circle is injective. -/
theorem injective_seamCircle_apply (h : IsGluing E W' W j₁ j₂)
    (e : ConnectedComponents L.carrier) : Injective (h.seamCircle e) := fun z z' hzz' =>
  (Prod.ext_iff.1 (h.injective_seamCircle (a₁ := (e, z)) (a₂ := (e, z')) hzz')).2

/-- The core of a component `c` of a gluing with respect to a component `uP` of the first
piece: the union of the images of the components of the second piece in `c` and of the image of
`uP`, if it lies in `c`. -/
def core (h : IsGluing E W' W j₁ j₂) (uP : ConnectedComponents E.carrier)
    (c : ConnectedComponents W.carrier) : Set W.carrier :=
  (⋃ v ∈ {v : ConnectedComponents W'.carrier | h.compMap (Sum.inr v) = c},
      j₂ '' (ConnectedComponents.mk ⁻¹' {v})) ∪
    ⋃ u ∈ {u : ConnectedComponents E.carrier | u = uP ∧ h.compMap (Sum.inl u) = c},
      j₁ '' (ConnectedComponents.mk ⁻¹' {u})

/-- The core of a component that contains one component `v` of the second piece and not `uP`
is the image of `v`. -/
theorem core_eq_of_not_mem (h : IsGluing E W' W j₁ j₂) (uP : ConnectedComponents E.carrier)
    (c : ConnectedComponents W.carrier) (v : ConnectedComponents W'.carrier)
    (hP : h.compMap (Sum.inl uP) ≠ c) (hv : ∀ v', h.compMap (Sum.inr v') = c ↔ v' = v) :
    h.core uP c = j₂ '' (ConnectedComponents.mk ⁻¹' {v}) := by
  ext x
  simp only [core, mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · rintro (⟨v', hv', hx⟩ | ⟨u, ⟨rfl, hu⟩, hx⟩)
    · rwa [(hv v').1 hv'] at hx
    · exact absurd hu hP
  · intro hx
    exact Or.inl ⟨v, (hv v).2 rfl, hx⟩

/-- The core of a component that contains `uP` and no component of the second piece is the
image of `uP`. -/
theorem core_eq_of_forall_ne (h : IsGluing E W' W j₁ j₂) (uP : ConnectedComponents E.carrier)
    (c : ConnectedComponents W.carrier) (hP : h.compMap (Sum.inl uP) = c)
    (hv : ∀ v, h.compMap (Sum.inr v) ≠ c) :
    h.core uP c = j₁ '' (ConnectedComponents.mk ⁻¹' {uP}) := by
  ext x
  simp only [core, mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · rintro (⟨v', hv', hx⟩ | ⟨u, ⟨rfl, hu⟩, hx⟩)
    · exact absurd hv' (hv v')
    · exact hx
  · intro hx
    exact Or.inr ⟨uP, ⟨rfl, hP⟩, hx⟩

/-- The core of a component that contains `uP` and exactly one component `v` of the second
piece is the union of the images of `v` and of `uP`. -/
theorem core_eq_union (h : IsGluing E W' W j₁ j₂) (uP : ConnectedComponents E.carrier)
    (c : ConnectedComponents W.carrier) (v : ConnectedComponents W'.carrier)
    (hP : h.compMap (Sum.inl uP) = c) (hv : ∀ v', h.compMap (Sum.inr v') = c ↔ v' = v) :
    h.core uP c = j₂ '' (ConnectedComponents.mk ⁻¹' {v}) ∪
      j₁ '' (ConnectedComponents.mk ⁻¹' {uP}) := by
  ext x
  simp only [core, mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · rintro (⟨v', hv', hx⟩ | ⟨u, ⟨rfl, hu⟩, hx⟩)
    · rw [(hv v').1 hv'] at hx
      exact Or.inl hx
    · exact Or.inr hx
  · rintro (hx | hx)
    · exact Or.inl ⟨v, (hv v).2 rfl, hx⟩
    · exact Or.inr ⟨uP, ⟨rfl, hP⟩, hx⟩

/-- **Thickening.**  If every component of the first piece other than `uP` is an annulus that
contains exactly one circle of the middle manifold, then a component of the gluing has the type
of its core: the annuli are collars attached to the core along one circle each. -/
theorem isOfType_fibre_of_isOfType_core (h : IsGluing E W' W j₁ j₂)
    (uP : ConnectedComponents E.carrier)
    (hcyl : ∀ u : ConnectedComponents E.carrier, u ≠ uP →
      Surface.IsOfType ↥(ConnectedComponents.mk ⁻¹' {u} : Set E.carrier) 0 2 0 ∧
        ∃! e, E.compOut e = u)
    (c : ConnectedComponents W.carrier) {g n : ℕ} (hc : Surface.IsOfType ↥(h.core uP c) g n 0) :
    Surface.IsOfType ↥(ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) g n 0 := by
  classical
  -- the annuli of the component and their seam circles
  let ι := {u : ConnectedComponents E.carrier // u ≠ uP ∧ h.compMap (Sum.inl u) = c}
  let Z : ι → Set W.carrier := fun i => j₁ '' (ConnectedComponents.mk ⁻¹' {i.1})
  choose e he heu using fun i : ι => (hcyl i.1 i.2.1).2
  let γ : ι → Circle → W.carrier := fun i => h.seamCircle (e i)
  have hZ : ∀ i, Surface.IsOfType ↥(Z i) 0 2 0 := fun i =>
    (h.isOfType_image_fibre_left_iff i.1).2 (hcyl i.1 i.2.1).1
  have hZd : Pairwise fun i j => Disjoint (Z i) (Z j) := fun i j hij =>
    h.disjoint_image_fibre_left fun hh => hij (Subtype.ext hh)
  have hγ : ∀ i, Continuous (γ i) := fun i => (h.seamCircle (e i)).continuous
  have hγi : ∀ i, Injective (γ i) := fun i => h.injective_seamCircle_apply (e i)
  -- the seam circle of an annulus lies in the image of a component of the second piece
  have hvi : ∀ i : ι, h.compMap (Sum.inr (W'.compIn (e i))) = c := fun i => by
    rw [← h.compMap_edge, he i, i.2.2]
  have hseam : ∀ i : ι, range (γ i) ⊆
      j₁ '' (ConnectedComponents.mk ⁻¹' {i.1}) ∩
        j₂ '' (ConnectedComponents.mk ⁻¹' {W'.compIn (e i)}) := by
    intro i x hx
    rw [h.image_fibre_inter_image_fibre]
    exact mem_iUnion₂.2 ⟨e i, ⟨he i, rfl⟩, hx⟩
  have hAZ : ∀ i, h.core uP c ∩ Z i = range (γ i) := by
    intro i
    apply subset_antisymm
    · rintro x ⟨hxc, hxZ⟩
      simp only [core, mem_union, mem_iUnion, mem_ofPred_eq, exists_prop] at hxc
      rcases hxc with ⟨v, -, hxv⟩ | ⟨u, ⟨rfl, -⟩, hxu⟩
      · have hx : x ∈ j₁ '' (ConnectedComponents.mk ⁻¹' {i.1}) ∩
            j₂ '' (ConnectedComponents.mk ⁻¹' {v}) := ⟨hxZ, hxv⟩
        rw [h.image_fibre_inter_image_fibre] at hx
        obtain ⟨e', ⟨he', -⟩, hxe'⟩ := mem_iUnion₂.1 hx
        rwa [heu i e' he'] at hxe'
      · exact absurd hxu (disjoint_left.1 (h.disjoint_image_fibre_left i.2.1) hxZ)
    · intro x hx
      obtain ⟨hx1, hx2⟩ := hseam i hx
      refine ⟨?_, hx1⟩
      simp only [core, mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
      exact Or.inl ⟨_, hvi i, hx2⟩
  have hγA : ∀ i, ∀ x : ↥(h.core uP c), (x : W.carrier) ∈ range (γ i) →
      ¬ Surface.IsPlanarAt x := by
    rintro i ⟨x, hxc⟩ hx
    obtain ⟨hx1, hx2⟩ := hseam i hx
    -- the rest of the core is closed and does not contain the point
    have hclosed : IsClosed ((⋃ v ∈ {v : ConnectedComponents W'.carrier |
          h.compMap (Sum.inr v) = c ∧ v ≠ W'.compIn (e i)},
          j₂ '' (ConnectedComponents.mk ⁻¹' {v})) ∪
        ⋃ u ∈ {u : ConnectedComponents E.carrier | u = uP ∧ h.compMap (Sum.inl u) = c},
          j₁ '' (ConnectedComponents.mk ⁻¹' {u})) :=
      ((toFinite _).isClosed_biUnion fun v _ => h.isClosed_image_fibre_right v).union
        ((toFinite _).isClosed_biUnion fun u _ => h.isClosed_image_fibre_left u)
    refine Surface.not_isPlanarAt_of_eq_union (B := (⋃ v ∈ {v : ConnectedComponents W'.carrier |
          h.compMap (Sum.inr v) = c ∧ v ≠ W'.compIn (e i)},
          j₂ '' (ConnectedComponents.mk ⁻¹' {v})) ∪
        ⋃ u ∈ {u : ConnectedComponents E.carrier | u = uP ∧ h.compMap (Sum.inl u) = c},
          j₁ '' (ConnectedComponents.mk ⁻¹' {u})) ?_ hclosed hx2 ?_
      (h.not_isPlanarAt_seamCircle_right _ ⟨x, hx2⟩ (e i) hx) hxc
    · ext y
      simp only [core, mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · rintro (⟨v, hv, hy⟩ | hy)
        · by_cases hvv : v = W'.compIn (e i)
          · exact Or.inl (hvv ▸ hy)
          · exact Or.inr (Or.inl ⟨v, ⟨hv, hvv⟩, hy⟩)
        · exact Or.inr (Or.inr hy)
      · rintro (hy | ⟨v, ⟨hv, -⟩, hy⟩ | hy)
        · exact Or.inl ⟨_, hvi i, hy⟩
        · exact Or.inl ⟨v, hv, hy⟩
        · exact Or.inr hy
    · simp only [mem_union, mem_iUnion, mem_ofPred_eq, exists_prop, not_or, not_exists, not_and]
      refine ⟨fun v hv hxv => ?_, fun u hu hxu => ?_⟩
      · exact disjoint_left.1 (h.disjoint_image_fibre_right hv.2) hxv hx2
      · exact disjoint_left.1 (h.disjoint_image_fibre_left (hu.1 ▸ i.2.1)) hx1 hxu
  have hγZ : ∀ i, ∀ x : ↥(Z i), (x : W.carrier) ∈ range (γ i) → ¬ Surface.IsPlanarAt x :=
    fun i x hx => h.not_isPlanarAt_seamCircle_left i.1 x (e i) hx
  refine (Surface.IsOfType.union_collars hc hZ hZd hγ hγi hAZ hγA hγZ).of_homeomorph
    (Homeomorph.setCongr ?_)
  rw [h.fibre_eq c]
  ext x
  simp only [core, mem_union, mem_iUnion, mem_ofPred_eq, exists_prop, Z, ι, Subtype.exists]
  constructor
  · rintro ((⟨v, hv, hx⟩ | ⟨u, hu, hx⟩) | ⟨u, hu, hx⟩)
    · exact Or.inr ⟨v, hv, hx⟩
    · exact Or.inl ⟨u, hu.2, hx⟩
    · exact Or.inl ⟨u, hu.2, hx⟩
  · rintro (⟨u, hu, hx⟩ | ⟨v, hv, hx⟩)
    · by_cases huP : u = uP
      · exact Or.inl (Or.inr ⟨u, ⟨huP, hu⟩, hx⟩)
      · exact Or.inr ⟨u, ⟨huP, hu⟩, hx⟩
    · exact Or.inl (Or.inl ⟨v, hv, hx⟩)

/-- **One circle.**  The core of a component that contains `uP` and one component `v` of the
second piece, joined by exactly one circle of the middle manifold: the genera add. -/
theorem exists_isOfType_core_of_one_circle (h : IsGluing E W' W j₁ j₂)
    (uP : ConnectedComponents E.carrier) (c : ConnectedComponents W.carrier)
    (v : ConnectedComponents W'.carrier) (e₀ : ConnectedComponents L.carrier)
    (hP : h.compMap (Sum.inl uP) = c) (hv : ∀ v', h.compMap (Sum.inr v') = c ↔ v' = v)
    (he : ∀ e, E.compOut e = uP ↔ e = e₀) {g n k : ℕ}
    (hA : Surface.IsOfType ↥(ConnectedComponents.mk ⁻¹' {v} : Set W'.carrier) g n 0)
    (hB : Surface.IsOfType ↥(ConnectedComponents.mk ⁻¹' {uP} : Set E.carrier) 0 k 0) :
    ∃ n', Surface.IsOfType ↥(h.core uP c) g n' 0 := by
  have hve : W'.compIn e₀ = v := (hv _).1 (by rw [← h.compMap_edge, (he e₀).2 rfl, hP])
  have hinter : j₂ '' (ConnectedComponents.mk ⁻¹' {v}) ∩
      j₁ '' (ConnectedComponents.mk ⁻¹' {uP}) = range (h.seamCircle e₀) := by
    rw [inter_comm, h.image_fibre_inter_image_fibre]
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨e, ⟨he', -⟩, hx⟩
      rwa [(he e).1 he'] at hx
    · intro hx
      exact ⟨e₀, ⟨(he e₀).2 rfl, hve⟩, hx⟩
  have hA' := (h.isOfType_image_fibre_right_iff v).2 hA
  have hB' := (h.isOfType_image_fibre_left_iff uP).2 hB
  have hmem : h.seamCircle e₀ 1 ∈ j₂ '' (ConnectedComponents.mk ⁻¹' {v}) ∩
      j₁ '' (ConnectedComponents.mk ⁻¹' {uP}) := hinter ▸ mem_range_self 1
  obtain ⟨n₁, rfl⟩ := hA'.exists_eq_add_one_of_not_isPlanarAt
    (h.not_isPlanarAt_seamCircle_right v ⟨_, hmem.1⟩ e₀ (mem_range_self 1))
  obtain ⟨k₁, rfl⟩ := hB'.exists_eq_add_one_of_not_isPlanarAt
    (h.not_isPlanarAt_seamCircle_left uP ⟨_, hmem.2⟩ e₀ (mem_range_self 1))
  have key := Surface.IsOfType.union_of_inter_eq_range hA' hB' (h.seamCircle e₀).continuous
    (h.injective_seamCircle_apply e₀) hinter
    (fun x hx => h.not_isPlanarAt_seamCircle_right v x e₀ hx)
    (fun x hx => h.not_isPlanarAt_seamCircle_left uP x e₀ hx)
  refine ⟨n₁ + k₁, ?_⟩
  rw [h.core_eq_union uP c v hP hv]
  simpa using key

/-- **Two circles to two components.**  The core of a component that contains `uP` and two
different components of the second piece, each joined to `uP` by one circle of the middle
manifold: the genera add. -/
theorem exists_isOfType_core_of_two_components (h : IsGluing E W' W j₁ j₂)
    (uP : ConnectedComponents E.carrier) (c : ConnectedComponents W.carrier)
    (e₁ e₂ : ConnectedComponents L.carrier) (hne : W'.compIn e₁ ≠ W'.compIn e₂)
    (hP : h.compMap (Sum.inl uP) = c)
    (hv : ∀ v', h.compMap (Sum.inr v') = c ↔ v' = W'.compIn e₁ ∨ v' = W'.compIn e₂)
    (he : ∀ e, E.compOut e = uP ↔ e = e₁ ∨ e = e₂) {g₁ n₁ g₂ n₂ k : ℕ}
    (hA₁ : Surface.IsOfType
      ↥(ConnectedComponents.mk ⁻¹' {W'.compIn e₁} : Set W'.carrier) g₁ n₁ 0)
    (hA₂ : Surface.IsOfType
      ↥(ConnectedComponents.mk ⁻¹' {W'.compIn e₂} : Set W'.carrier) g₂ n₂ 0)
    (hB : Surface.IsOfType ↥(ConnectedComponents.mk ⁻¹' {uP} : Set E.carrier) 0 k 0) :
    ∃ n', Surface.IsOfType ↥(h.core uP c) (g₁ + g₂) n' 0 := by
  -- the three pieces of the core
  have hcore : h.core uP c = (j₁ '' (ConnectedComponents.mk ⁻¹' {uP}) ∪
      j₂ '' (ConnectedComponents.mk ⁻¹' {W'.compIn e₁})) ∪
      j₂ '' (ConnectedComponents.mk ⁻¹' {W'.compIn e₂}) := by
    ext x
    simp only [core, mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro (⟨v', hv', hx⟩ | ⟨u, ⟨rfl, hu⟩, hx⟩)
      · rcases (hv v').1 hv' with rfl | rfl
        · exact Or.inl (Or.inr hx)
        · exact Or.inr hx
      · exact Or.inl (Or.inl hx)
    · rintro ((hx | hx) | hx)
      · exact Or.inr ⟨uP, ⟨rfl, hP⟩, hx⟩
      · exact Or.inl ⟨_, (hv _).2 (Or.inl rfl), hx⟩
      · exact Or.inl ⟨_, (hv _).2 (Or.inr rfl), hx⟩
  -- the intersections of the pieces
  have hinter₁ : j₁ '' (ConnectedComponents.mk ⁻¹' {uP}) ∩
      j₂ '' (ConnectedComponents.mk ⁻¹' {W'.compIn e₁}) = range (h.seamCircle e₁) := by
    rw [h.image_fibre_inter_image_fibre]
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨e, ⟨he', hev⟩, hx⟩
      rcases (he e).1 he' with rfl | rfl
      · exact hx
      · exact absurd hev.symm hne
    · intro hx
      exact ⟨e₁, ⟨(he e₁).2 (Or.inl rfl), rfl⟩, hx⟩
  have hinter₂ : j₁ '' (ConnectedComponents.mk ⁻¹' {uP}) ∩
      j₂ '' (ConnectedComponents.mk ⁻¹' {W'.compIn e₂}) = range (h.seamCircle e₂) := by
    rw [h.image_fibre_inter_image_fibre]
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨e, ⟨he', hev⟩, hx⟩
      rcases (he e).1 he' with rfl | rfl
      · exact absurd hev hne
      · exact hx
    · intro hx
      exact ⟨e₂, ⟨(he e₂).2 (Or.inr rfl), rfl⟩, hx⟩
  have hdisj := h.disjoint_image_fibre_right hne
  have hA₁' := (h.isOfType_image_fibre_right_iff (W'.compIn e₁)).2 hA₁
  have hA₂' := (h.isOfType_image_fibre_right_iff (W'.compIn e₂)).2 hA₂
  have hB' := (h.isOfType_image_fibre_left_iff uP).2 hB
  have hmem₁ : h.seamCircle e₁ 1 ∈ j₁ '' (ConnectedComponents.mk ⁻¹' {uP}) ∩
      j₂ '' (ConnectedComponents.mk ⁻¹' {W'.compIn e₁}) := hinter₁ ▸ mem_range_self 1
  have hmem₂ : h.seamCircle e₂ 1 ∈ j₁ '' (ConnectedComponents.mk ⁻¹' {uP}) ∩
      j₂ '' (ConnectedComponents.mk ⁻¹' {W'.compIn e₂}) := hinter₂ ▸ mem_range_self 1
  obtain ⟨n₁', rfl⟩ := hA₁'.exists_eq_add_one_of_not_isPlanarAt
    (h.not_isPlanarAt_seamCircle_right _ ⟨_, hmem₁.2⟩ e₁ (mem_range_self 1))
  obtain ⟨n₂', rfl⟩ := hA₂'.exists_eq_add_one_of_not_isPlanarAt
    (h.not_isPlanarAt_seamCircle_right _ ⟨_, hmem₂.2⟩ e₂ (mem_range_self 1))
  obtain ⟨k', rfl⟩ := hB'.exists_eq_add_one_of_not_isPlanarAt
    (h.not_isPlanarAt_seamCircle_left uP ⟨_, hmem₁.1⟩ e₁ (mem_range_self 1))
  -- first union: the image of `uP` and the first component
  have step₁ := Surface.IsOfType.union_of_inter_eq_range hB' hA₁' (h.seamCircle e₁).continuous
    (h.injective_seamCircle_apply e₁) hinter₁
    (fun x hx => h.not_isPlanarAt_seamCircle_left uP x e₁ hx)
    (fun x hx => h.not_isPlanarAt_seamCircle_right _ x e₁ hx)
  -- the second seam circle in the first union
  have hinter : (j₁ '' (ConnectedComponents.mk ⁻¹' {uP}) ∪
      j₂ '' (ConnectedComponents.mk ⁻¹' {W'.compIn e₁})) ∩
      j₂ '' (ConnectedComponents.mk ⁻¹' {W'.compIn e₂}) = range (h.seamCircle e₂) := by
    rw [← hinter₂, union_inter_distrib_right, hdisj.inter_eq, union_empty]
  have hnp : ∀ x : ↥(j₁ '' (ConnectedComponents.mk ⁻¹' {uP}) ∪
      j₂ '' (ConnectedComponents.mk ⁻¹' {W'.compIn e₁})),
      (x : W.carrier) ∈ range (h.seamCircle e₂) → ¬ Surface.IsPlanarAt x := by
    rintro ⟨x, hxc⟩ hx
    have hx' : x ∈ j₁ '' (ConnectedComponents.mk ⁻¹' {uP}) ∩
        j₂ '' (ConnectedComponents.mk ⁻¹' {W'.compIn e₂}) := hinter₂ ▸ hx
    exact Surface.not_isPlanarAt_of_eq_union rfl (h.isClosed_image_fibre_right _) hx'.1
      (fun hx₁ => disjoint_left.1 hdisj hx₁ hx'.2)
      (h.not_isPlanarAt_seamCircle_left uP ⟨x, hx'.1⟩ e₂ hx) hxc
  obtain ⟨m, hm⟩ := step₁.exists_eq_add_one_of_not_isPlanarAt
    (hnp ⟨_, Or.inl hmem₂.1⟩ (mem_range_self 1))
  rw [hm] at step₁
  have step₂ := Surface.IsOfType.union_of_inter_eq_range step₁ hA₂' (h.seamCircle e₂).continuous
    (h.injective_seamCircle_apply e₂) hinter hnp
    (fun x hx => h.not_isPlanarAt_seamCircle_right _ x e₂ hx)
  refine ⟨m + n₂', ?_⟩
  rw [hcore]
  simpa using step₂

end IsGluing

end BordismB
