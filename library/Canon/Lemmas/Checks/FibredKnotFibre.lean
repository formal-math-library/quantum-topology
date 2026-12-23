/-
The fibre of a fibred knot is not assumed connected.
-/
import Canon.Knot.Complement
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Connected
import Canon.Lemmas.Knot.FibredSurfaceBundle

/-!
# Fibred knots whose fibre is not assumed connected

Ni's definition of fibred links in a connected 3-manifold asks for a bundle structure of the
complement, with base a circle, whose fibre is a surface bounded by the link.  It leaves open
whether this surface is connected, and it speaks of one surface, the model of all fibres.
`Knot.IsFibred` asks instead that the closure of every fibre be a Seifert surface, hence connected.
For knots the two definitions agree (`Checks.FibredKnotFibre.isFibred_iff`): a closed component of
one fibre spreads to an open and closed subset of the complement, which keeps away from the knot.
Orientations are no further condition for a knot: of the two orientations of the component that
has a boundary, one induces the direction of the knot.

## Main definitions

* `Checks.FibredKnotFibre.IsBoundedBy F K`: the set `F` is a compact orientable surface, connected
  or not, with boundary the knot `K`.
* `Checks.FibredKnotFibre.closedPart S`: the points of `S` that lie in a compact open subset.

## Main results

* `Checks.FibredKnotFibre.isFibred_iff`: the definition of Ni.
-/

open Set Metric Topology Bundle
open scoped Manifold ContDiff

namespace Checks.FibredKnotFibre

open Knot

/-! ### Closed components of the fibres of a bundle -/

section Bundle

variable {S T X B : Type*} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace X]
  [TopologicalSpace B]

/-- The points of the space `S` that lie in a compact open subset of `S`.  In a surface with
finitely many components these are the points of the compact components. -/
def closedPart (S : Type*) [TopologicalSpace S] : Set S :=
  {s | ∃ Q : Set S, s ∈ Q ∧ IsCompact Q ∧ IsOpen Q}

/-- A homeomorphism respects the points that lie in compact open subsets. -/
theorem apply_mem_closedPart_iff (h : S ≃ₜ T) {s : S} :
    h s ∈ closedPart T ↔ s ∈ closedPart S := by
  constructor
  · rintro ⟨Q, hs, hQ, hQo⟩
    exact ⟨h ⁻¹' Q, hs, h.isCompact_preimage.2 hQ, hQo.preimage h.continuous⟩
  · rintro ⟨Q, hs, hQ, hQo⟩
    exact ⟨h '' Q, mem_image_of_mem h hs, hQ.image h.continuous, h.isOpenMap _ hQo⟩

/-- In the total space of a locally trivial bundle with fibre `S`, the points that lie in a compact
open subset of their fibre form an open and closed subset, when they do so in `S`. -/
theorem isClopen_setOf_mem_closedPart {p : X → B}
    (he : ∀ z, ∃ e : Trivialization S p, z ∈ e.baseSet) (hS : IsClopen (closedPart S)) :
    IsClopen {x : X | (⟨x, rfl⟩ : p ⁻¹' {p x}) ∈ closedPart (p ⁻¹' {p x})} := by
  have key : ∀ (e : Trivialization S p) (x : X), p x ∈ e.baseSet →
      ((⟨x, rfl⟩ : p ⁻¹' {p x}) ∈ closedPart (p ⁻¹' {p x}) ↔ (e x).2 ∈ closedPart S) :=
    fun e x hx => (apply_mem_closedPart_iff (e.preimageSingletonHomeomorph hx)).symm
  have hopen : ∀ (U : Set S) (A : Set X), IsOpen U →
      (∀ (e : Trivialization S p) (x : X), p x ∈ e.baseSet → (x ∈ A ↔ (e x).2 ∈ U)) →
        IsOpen A := by
    intro U A hU hA
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨e, hxe⟩ := he (p x)
    filter_upwards [(e.toOpenPartialHomeomorph.isOpen_inter_preimage
      (isOpen_univ.prod hU)).mem_nhds ⟨e.mem_source.2 hxe, mem_univ _, (hA e x hxe).1 hx⟩] with y hy
    exact (hA e y (e.mem_source.1 hy.1)).2 hy.2.2
  exact ⟨isOpen_compl_iff.1 (hopen (closedPart S)ᶜ _ hS.compl.isOpen fun e x hx =>
    not_congr (key e x hx)), hopen _ _ hS.isOpen key⟩

end Bundle

/-! ### Surfaces bounded by a knot -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Link (𝓡 3) M 1} {F : Set M}

/-- The subset `F` of the 3-manifold `M` is a compact orientable surface with boundary the knot
`K`, connected or not: it is the union of finitely many disjoint compact connected orientable
surfaces that have one boundary circle in all; it is a smooth surface in `M`, without boundary near
its points off the knot and with boundary curve `K` near the points of the knot. -/
def IsBoundedBy (F : Set M) (K : Link (𝓡 3) M 1) : Prop :=
  (∃ (n : ℕ) (A : Fin n → Set M) (g b : Fin n → ℕ), ⋃ i, A i = F ∧
      Pairwise (Function.onFun Disjoint A) ∧ (∀ i, Surface.IsOfType (A i) (g i) (b i) 0) ∧
        ∑ i, b i = 1) ∧
    (∀ p ∈ F \ K.carrier, IsSurfaceAt F p) ∧ ∀ p ∈ K.carrier, IsSurfaceWithEdgeAt F K.carrier p

/-- A Seifert surface is a surface bounded by its knot. -/
theorem isBoundedBy_of_isSeifertSurface (h : IsSeifertSurface K F) : IsBoundedBy F K := by
  obtain ⟨⟨g, hg⟩, h1, h2⟩ := h
  exact ⟨⟨1, fun _ => F, fun _ => g, fun _ => 1, iUnion_const F,
    fun i j hij => (hij (Subsingleton.elim i j)).elim, fun _ => hg, by simp⟩, h1, h2⟩

/-- A point of a curve in a 3-manifold that is the boundary curve of a surface has a neighbourhood
which the curve does not separate. -/
theorem exists_isOpen_isPreconnected_diff {C : Set M} {k : M} (h : IsSurfaceWithEdgeAt F C k) :
    ∃ V : Set M, IsOpen V ∧ k ∈ V ∧ IsPreconnected (V \ C) := by
  obtain ⟨φ, -, hkφ, -, hC⟩ := h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ k) (φ.map_source hkφ)
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ k) ε, φ.isOpen_inter_preimage isOpen_ball,
    ⟨hkφ, mem_ball_self hε⟩, ?_⟩
  have hline : ∀ y : EuclideanSpace ℝ (Fin 3),
      y ∈ (Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)} : Set _) ↔
        y 0 = 0 ∧ y 1 = 0 := by
    intro y
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      simp
    · rintro ⟨h0, h1⟩
      refine ⟨y 2, ?_⟩
      ext i
      fin_cases i <;> simp [h0, h1]
  have himg : (φ.source ∩ φ ⁻¹' ball (φ k) ε) \ C = φ.symm '' (ball (φ k) ε \
      (Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)} : Set _)) := by
    ext x
    constructor
    · rintro ⟨⟨hx, hxb⟩, hxC⟩
      refine ⟨φ x, ⟨hxb, fun hl => hxC ?_⟩, φ.left_inv hx⟩
      obtain ⟨x', ⟨hx', hx'C⟩, he⟩ := hC.ge ⟨φ.map_source hx, (hline _).1 hl⟩
      rwa [← φ.injOn hx' hx he]
    · rintro ⟨y, ⟨hyb, hyl⟩, rfl⟩
      refine ⟨⟨φ.map_target (hball hyb), ?_⟩, fun hyC => hyl ((hline y).2 ?_)⟩
      · rwa [mem_preimage, φ.right_inv (hball hyb)]
      · have h1 := (hC.le (mem_image_of_mem φ ⟨φ.map_target (hball hyb), hyC⟩)).2
        rwa [φ.right_inv (hball hyb)] at h1
  rw [himg]
  exact (LowDimensionalTopology.Polyhedron.isPreconnected_ball_diff_line _ _ _).image _
    (φ.continuousOn_symm.mono fun y hy => hball hy.1)

/-! ### The components of a fibre -/

section Pieces

variable {n : ℕ} {A : Fin n → Set M} {g b : Fin n → ℕ} {i₀ : Fin n}
  {p : ↥(K.carrierᶜ) → Circle} {z : Circle}

/-- One of the components of a surface that contains the knot contains all of it. -/
theorem exists_carrier_subset (hd : Pairwise (Function.onFun Disjoint A))
    (hA : ∀ i, Surface.IsOfType (A i) (g i) (b i) 0) (hK : K.carrier ⊆ ⋃ i, A i) :
    ∃ i, K.carrier ⊆ A i := by
  have := K.t2Space
  have hcl : ∀ i, IsClosed (A i) := fun i =>
    (isCompact_iff_compactSpace.2 (hA i).compactSpace).isClosed
  have hpre : IsPreconnected K.carrier := by
    rw [show K.carrier = range (K 0) by
      ext x
      simp only [Link.carrier, mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => by rwa [Subsingleton.elim i 0] at hi, fun h => ⟨0, h⟩⟩]
    exact isPreconnected_range (K.contMDiff 0).continuous
  obtain ⟨x, hx⟩ := carrier_nonempty K
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hK hx)
  refine ⟨i, (isPreconnected_iff_subset_of_disjoint_closed.1 hpre (A i) (⋃ j ≠ i, A j) (hcl i)
    (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => hcl j)
    ?_ ?_).resolve_right fun h => ?_⟩
  · intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hK hy)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩)
  · refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 hy.2.2
    exact disjoint_left.1 (hd hji) hj hy.2.1
  · obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 (h hx)
    exact disjoint_left.1 (hd hji) hj hi

/-- A point of the closure of a fibre that is not on the knot is a point of the fibre. -/
theorem exists_eq_of_mem_closure (hp : Continuous p) {x : M}
    (hx : x ∈ closure (Subtype.val '' (p ⁻¹' {z}))) (hxK : x ∉ K.carrier) :
    p ⟨x, hxK⟩ = z := by
  have h1 : (⟨x, hxK⟩ : ↥(K.carrierᶜ)) ∈ closure (p ⁻¹' {z}) := closure_subtype.2 hx
  rwa [(isClosed_singleton.preimage hp).closure_eq] at h1

/-- The part of a fibre in one component of its closure is open and closed in the fibre. -/
theorem isClopen_preimage_piece (hAF : ⋃ i, A i = closure (Subtype.val '' (p ⁻¹' {z})))
    (hd : Pairwise (Function.onFun Disjoint A))
    (hA : ∀ i, Surface.IsOfType (A i) (g i) (b i) 0) (j : Fin n) :
    IsClopen {y : p ⁻¹' {z} | ((y : ↥(K.carrierᶜ)) : M) ∈ A j} := by
  have := K.t2Space
  have hcl : ∀ i, IsClosed (A i) := fun i =>
    (isCompact_iff_compactSpace.2 (hA i).compactSpace).isClosed
  have hc : Continuous fun y : p ⁻¹' {z} => ((y : ↥(K.carrierᶜ)) : M) :=
    continuous_subtype_val.comp continuous_subtype_val
  refine ⟨(hcl j).preimage hc, ?_⟩
  have h1 : {y : p ⁻¹' {z} | ((y : ↥(K.carrierᶜ)) : M) ∈ A j} =
      (fun y : p ⁻¹' {z} => ((y : ↥(K.carrierᶜ)) : M)) ⁻¹' (⋃ i ≠ j, A i)ᶜ := by
    ext y
    constructor
    · intro hy hy'
      obtain ⟨i, hij, hi⟩ := mem_iUnion₂.1 hy'
      exact disjoint_left.1 (hd hij) hi hy
    · intro hy
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hAF.ge (subset_closure (mem_image_of_mem _ y.2)))
      by_cases hij : i = j
      · exact hij ▸ hi
      · exact (hy (mem_iUnion₂.2 ⟨i, hij, hi⟩)).elim
  rw [h1]
  exact (isClosed_iUnion_of_finite fun i =>
    isClosed_iUnion_of_finite fun _ => hcl i).isOpen_compl.preimage hc

/-- The points of a fibre that lie in a compact open subset of it are those off the component of
the knot. -/
theorem mem_closedPart_iff (hp : Continuous p)
    (hAF : ⋃ i, A i = closure (Subtype.val '' (p ⁻¹' {z})))
    (hd : Pairwise (Function.onFun Disjoint A))
    (hA : ∀ i, Surface.IsOfType (A i) (g i) (b i) 0) (hK : K.carrier ⊆ A i₀) (y : p ⁻¹' {z}) :
    y ∈ closedPart (p ⁻¹' {z}) ↔ ((y : ↥(K.carrierᶜ)) : M) ∉ A i₀ := by
  have := K.t2Space
  have hι : IsEmbedding fun y : p ⁻¹' {z} => ((y : ↥(K.carrierᶜ)) : M) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  constructor
  · rintro ⟨Q, hyQ, hQ, hQo⟩ hy
    obtain ⟨O, hO, rfl⟩ := hι.isInducing.isOpen_iff.1 hQo
    have hpre : IsPreconnected (A i₀) :=
      (isConnected_iff_connectedSpace.2 (hA i₀).connectedSpace).isPreconnected
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hpre _ (Oᶜ ∪ K.carrier)
      (hQ.image hι.continuous).isClosed (hO.isClosed_compl.union K.isClosed_carrier) ?_ ?_).elim
        (fun h => ?_) fun h => (h hy).elim (fun h' => h' hyQ) y.1.2
    · intro x hx
      by_cases hxK : x ∈ K.carrier
      · exact Or.inr (Or.inr hxK)
      · by_cases hxO : x ∈ O
        · exact Or.inl ⟨⟨⟨x, hxK⟩, exists_eq_of_mem_closure hp
            (hAF.le (mem_iUnion.2 ⟨i₀, hx⟩)) hxK⟩, hxO, rfl⟩
        · exact Or.inr (Or.inl hxO)
    · refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨-, ⟨y', hy', rfl⟩, h | h⟩
      exacts [h hy', y'.1.2 h]
    · obtain ⟨x, hx⟩ := carrier_nonempty K
      obtain ⟨y', -, rfl⟩ := h (hK hx)
      exact y'.1.2 hx
  · intro hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hAF.ge (subset_closure (mem_image_of_mem _ y.2)))
    have hji : j ≠ i₀ := by
      rintro rfl
      exact hy hj
    refine ⟨_, hj, hι.isCompact_iff.2 ?_, (isClopen_preimage_piece hAF hd hA j).isOpen⟩
    rw [show (fun y : p ⁻¹' {z} => ((y : ↥(K.carrierᶜ)) : M)) ''
        {y : p ⁻¹' {z} | ((y : ↥(K.carrierᶜ)) : M) ∈ A j} = A j from ?_]
    · exact isCompact_iff_compactSpace.2 (hA j).compactSpace
    · refine Subset.antisymm (image_subset_iff.2 fun _ h => h) fun x hx => ?_
      have hxK : x ∉ K.carrier := fun h => disjoint_left.1 (hd hji) hx (hK h)
      exact ⟨⟨⟨x, hxK⟩, exists_eq_of_mem_closure hp (hAF.le (mem_iUnion.2 ⟨j, hx⟩)) hxK⟩, hx, rfl⟩

end Pieces

/-! ### The definition of Ni -/

universe u

/-- **Fibred knots by bundles whose fibre need not be connected.**  A knot `K` in a connected
3-manifold `M` is fibred in the sense of `Knot.IsFibred` exactly when its complement carries a
locally trivial bundle over the circle with some model fibre `S` such that the closures of the
fibres are compact orientable surfaces, connected or not, with boundary `K`. -/
theorem isFibred_iff {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [ConnectedSpace M] {K : Link (𝓡 3) M 1} :
    IsFibred K ↔ ∃ (S : Type u) (_ : TopologicalSpace S) (p : ↥(K.carrierᶜ) → Circle),
      (∀ z, ∃ e : Trivialization S p, z ∈ e.baseSet) ∧
        ∀ z, IsBoundedBy (closure (Subtype.val '' (p ⁻¹' {z}))) K := by
  have := K.t2Space
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p ⁻¹' {1}, inferInstance, p, hp.exists_trivialization_fibre 1, fun z =>
      isBoundedBy_of_isSeifertSurface (hp.2 z)⟩
  rintro ⟨S, _, p, he, hF⟩
  have hp : Continuous p := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨e, hxe⟩ := he (p x)
    exact e.continuousAt_proj (e.mem_source.2 hxe)
  -- the closed components of the fibres fill an open and closed subset of the complement
  have hKF : ∀ z, K.carrier ⊆ closure (Subtype.val '' (p ⁻¹' {z})) := fun z k hk =>
    ((hF z).2.2 k hk).mem hk
  obtain ⟨⟨n, A, g, b, hAF, hd, hA, -⟩, -, hedge⟩ := hF 1
  obtain ⟨i₀, hK⟩ := exists_carrier_subset hd hA ((hKF 1).trans hAF.ge)
  have hpart := mem_closedPart_iff hp hAF hd hA hK
  have hS : IsClopen (closedPart S) := by
    obtain ⟨e, h1e⟩ := he 1
    let h := e.preimageSingletonHomeomorph h1e
    have h1 : closedPart S = h.symm ⁻¹' {y | ((y : ↥(K.carrierᶜ)) : M) ∈ A i₀}ᶜ := by
      ext s
      rw [← apply_mem_closedPart_iff h.symm, hpart]
      rfl
    rw [h1]
    exact (isClopen_preimage_piece hAF hd hA i₀).compl.preimage h.symm.continuous
  have hC := isClopen_setOf_mem_closedPart he hS
  set C := {x : ↥(K.carrierᶜ) | (⟨x, rfl⟩ : p ⁻¹' {p x}) ∈ closedPart (p ⁻¹' {p x})} with hCdef
  have hCmem : ∀ (x : ↥(K.carrierᶜ)) (z : Circle) (h : p x = z),
      x ∈ C ↔ (⟨x, h⟩ : p ⁻¹' {z}) ∈ closedPart (p ⁻¹' {z}) := by
    rintro x _ rfl
    rfl
  -- this subset keeps away from the knot
  have hfar : ∀ k ∈ K.carrier, ∃ V : Set M, IsOpen V ∧ k ∈ V ∧ ∀ x ∈ C, ↑x ∉ V := by
    intro k hk
    obtain ⟨V, hV, hkV, hVc⟩ := exists_isOpen_isPreconnected_diff (hedge k hk)
    refine ⟨V, hV, hkV, fun x hxC hx => ?_⟩
    have hVC : (Subtype.val ⁻¹' V : Set ↥(K.carrierᶜ)) ⊆ C :=
      (IsInducing.subtypeVal.isPreconnected_image.1 (by
        rwa [Subtype.image_preimage_coe, inter_comm, ← sdiff_eq])).subset_isClopen hC ⟨x, hx, hxC⟩
    obtain ⟨U, -, -, -, hcl⟩ := (hedge k hk).exists_isOpen_isPreconnected_diff hk
    have hW : IsClosed (⋃ i ≠ i₀, A i) := isClosed_iUnion_of_finite fun i =>
      isClosed_iUnion_of_finite fun _ =>
        (isCompact_iff_compactSpace.2 (hA i).compactSpace).isClosed
    obtain ⟨y, ⟨hyV, hyW⟩, -, hyF, hyK⟩ := mem_closure_iff.1 hcl (V ∩ (⋃ i ≠ i₀, A i)ᶜ)
      (hV.inter hW.isOpen_compl) ⟨hkV, fun h => by
        obtain ⟨i, hi, hki⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hd hi) hki (hK hk)⟩
    have hyC := (hCmem ⟨y, hyK⟩ 1 (exists_eq_of_mem_closure hp hyF hyK)).1 (hVC hyV)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hAF.ge hyF)
    refine (hpart _).1 hyC ?_
    by_cases hii : i = i₀
    · exact hii ▸ hi
    · exact (hyW (mem_iUnion₂.2 ⟨i, hii, hi⟩)).elim
  -- so it is empty
  have hCM : IsClopen (Subtype.val '' C) := by
    have hKo := K.isClosed_carrier.isOpen_compl
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_),
      hKo.isOpenMap_subtype_val _ hC.isOpen⟩
    by_cases hxK : x ∈ K.carrier
    · obtain ⟨V, hV, hxV, hVC⟩ := hfar x hxK
      filter_upwards [hV.mem_nhds hxV]
      rintro _ hy ⟨y, hyC, rfl⟩
      exact hVC y hyC hy
    · filter_upwards [(hKo.isOpenMap_subtype_val _ hC.compl.isOpen).mem_nhds
        ⟨⟨x, hxK⟩, fun h => hx ⟨_, h, rfl⟩, rfl⟩]
      rintro _ ⟨y, hyC, rfl⟩ ⟨y', hy'C, h⟩
      exact hyC (Subtype.val_injective h ▸ hy'C)
  have hCe : C = ∅ := by
    rcases isClopen_iff.1 hCM with h | h
    · exact image_eq_empty.1 h
    · obtain ⟨k, hk⟩ := carrier_nonempty K
      obtain ⟨x, -, rfl⟩ := h.ge (mem_univ k)
      exact (x.2 hk).elim
  refine ⟨p, fun z => ?_, fun z => ⟨?_, (hF z).2⟩⟩
  · obtain ⟨e, hze⟩ := he z
    exact ⟨e.transFiberHomeomorph (e.preimageSingletonHomeomorph hze).symm, hze⟩
  -- a fibre without closed components has one component
  obtain ⟨⟨m, A, g, b, hAF, hd, hA, hb⟩, -⟩ := hF z
  obtain ⟨i₀, hK⟩ := exists_carrier_subset hd hA ((hKF z).trans hAF.ge)
  have hi : ∀ i, i = i₀ := by
    intro i
    by_contra hii
    have := (hA i).connectedSpace
    obtain ⟨x, hx⟩ : (A i).Nonempty := nonempty_coe_sort.1 inferInstance
    have hx₀ : x ∉ A i₀ := disjoint_left.1 (hd hii) hx
    have hxC : (⟨x, fun h => hx₀ (hK h)⟩ : ↥(K.carrierᶜ)) ∈ C :=
      (hCmem _ z (exists_eq_of_mem_closure hp (hAF.le (mem_iUnion.2 ⟨i, hx⟩)) _)).2
        ((mem_closedPart_iff hp hAF hd hA hK _).2 hx₀)
    exact notMem_empty _ (hCe ▸ hxC)
  have hAi : A i₀ = closure (Subtype.val '' (p ⁻¹' {z})) := by
    rw [← hAF]
    exact Subset.antisymm (subset_iUnion A i₀) (iUnion_subset fun i => hi i ▸ Subset.rfl)
  have hbi : b i₀ = 1 := by
    rw [← hb, Finset.sum_eq_single i₀ (fun i _ h => (h (hi i)).elim)
      fun h => (h (Finset.mem_univ _)).elim]
  exact ⟨g i₀, hAi ▸ hbi ▸ hA i₀⟩

end Checks.FibredKnotFibre
