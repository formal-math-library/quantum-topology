/-
The bands that meet the edge.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Diagram.MoveBound.Proofs.Tower.Depth.Basic
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BandFamily
import Canon.Lemmas.LowDimensionalTopology.Tower.BoundedClass
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The bands that meet the edge

The components of the surface of a band family that miss the edge may be dropped when the space
embeds in space: the map to the circle that runs once across their bands extends to space, so it
has a real lift, and the class of the family is carried by the bands that remain.

## Main results

* `LowDimensionalTopology.Tower.IsBandFamily.exists_edge_part`: **the family of the components that meet
  the edge**.

This file contains auxiliary lemmas only.
-/

open Set Function Metric Topology Real Manifold3 TopManifold Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A space covered by open embedded manifolds is one. -/
theorem isTopologicalManifold_of_forall_isOpenEmbedding {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [T2Space X]
    (h : ∀ x : X, ∃ (Z : Set X), IsOpen Z ∧ x ∈ Z ∧ IsTopologicalManifold 3 Z) :
    IsTopologicalManifold 3 X := by
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  obtain ⟨Z, hZo, hxZ, hZ⟩ := h x
  have : Nonempty Z := ⟨⟨x, hxZ⟩⟩
  let ι := hZo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  have hsrc : x ∈ ι.symm.source := by simpa [ι] using hxZ
  have hι : ι.symm x = ⟨x, hxZ⟩ :=
    hZo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv (x := ⟨x, hxZ⟩)
  rcases hZ.2.2 ⟨x, hxZ⟩ with ⟨Φ, hΦ⟩ | ⟨_, Φ, hΦ, h0⟩
  · exact .inl ⟨ι.symm.trans Φ, hsrc, by simpa [hι] using hΦ⟩
  · refine .inr ⟨inferInstance, ι.symm.trans Φ, ⟨hsrc, by simpa [hι] using hΦ⟩, ?_⟩
    show (Φ (ι.symm x)).1 0 = 0
    rw [hι]
    exact h0

/-- An injective image in space of an open set of inner points is open. -/
theorem isOpen_image_of_disjoint_boundary {Y : Type*} [TopologicalSpace Y]
    (hman : IsTopologicalManifold 3 Y) {e : Y → EuclideanSpace ℝ (Fin 3)} (he : Continuous e)
    (hinj : Injective e) {U : Set Y} (hU : IsOpen U) (hUb : Disjoint U (boundary 3 Y)) :
    IsOpen (e '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3)), z ∈ Φ.source := by
    by_contra hno
    exact disjoint_left.1 hUb hz ((hman.mem_boundary_iff z).2 hno)
  have hopen := Canon.isOpen_image_of_injOn_of_chartedSpace
    (M := EuclideanSpace ℝ (Fin 3)) (n := 3) finrank_euclideanSpace_fin
    (Φ.isOpen_inter_preimage_symm hU) (f := e ∘ Φ.symm)
    ((he.comp_continuousOn Φ.continuousOn_symm).mono inter_subset_left)
    fun a ha b hb h => Φ.symm.injOn ha.1 hb.1 (hinj h)
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨Φ z, ⟨Φ.map_source hΦ, ?_⟩, ?_⟩) ?_
  · rwa [mem_preimage, Φ.left_inv hΦ]
  · rw [comp_apply, Φ.left_inv hΦ]
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, hv.2, rfl⟩

/-- The components of a factor of an open product in a manifold are open. -/
theorem isOpen_component_of_prod {Y S : Type*} [TopologicalSpace Y] [TopologicalSpace S]
    (hman : IsTopologicalManifold 3 Y) {c : S × ℝ → Y} (hc : IsOpenEmbedding c) (x : S) :
    IsOpen (connectedComponent x) := by
  have := (hman.of_isOpenEmbedding hc).toOther.locallyPathConnectedSpace
  suffices connectedComponent x = Prod.fst '' connectedComponent (x, (0 : ℝ)) from
    this ▸ isOpenMap_fst _ isOpen_connectedComponent
  refine subset_antisymm (fun y hy => ⟨(y, 0), ?_, rfl⟩)
    ((isPreconnected_connectedComponent.image _
      continuous_fst.continuousOn).subset_connectedComponent ⟨(x, 0), mem_connectedComponent, rfl⟩)
  exact (isPreconnected_connectedComponent.image (fun w : S => (w, (0 : ℝ)))
    (by fun_prop)).subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩ ⟨y, hy, rfl⟩

variable {N K : ℕ} {Y : Set (Fin N → ℝ)} {S : Set Y} {c : S × ℝ → Y}

/-- The band over a point of the surface runs in the boundary or misses it. -/
theorem IsBandFamily.mem_boundary_iff (hb : IsBandFamily K S c) (x : S) (r : ℝ) :
    c (x, r) ∈ boundary 3 Y ↔ (x : Y) ∈ boundary 3 Y := by
  rw [mem_boundary_iff_of_isOpenEmbedding hb.isOpenEmbedding, ← hb.apply_zero x,
    mem_boundary_iff_of_isOpenEmbedding hb.isOpenEmbedding,
    ← mem_boundary_iff_of_isOpenEmbedding
      ((Homeomorph.refl S).prodCongr (Homeomorph.addRight r)).isOpenEmbedding (x, (0 : ℝ))]
  simp

/-- **The family of the components that meet the edge.**  The class stays, with a lift corrected
on the bands that are dropped. -/
theorem IsBandFamily.exists_edge_part (hman : IsTopologicalManifold 3 Y)
    (hemb : ∃ e : Y → EuclideanSpace ℝ (Fin 3), IsEmbedding e) (hb : IsBandFamily K S c)
    (hcut : IsTopologicalManifold 3 ↥(c '' {p | |p.2| < 1})ᶜ)
    (hinj : DiscsRetreat univ S) {G : Y → Circle} (θ : C(Y, ℝ))
    (hoff : ∀ x ∈ (c '' {p | |p.2| < 1})ᶜ, G x = Circle.exp (θ x))
    (hon : ∀ p : S × ℝ, |p.2| ≤ 1 → G (c p) = Circle.exp (θ (c p) + π * (p.2 + 1))) :
    ∃ (S' : Set Y) (c' : S' × ℝ → Y), IsBandFamily K S' c' ∧
      IsTopologicalManifold 3 ↥(c' '' {p | |p.2| < 1})ᶜ ∧ DiscsRetreat univ S' ∧
      (∀ x : S', ∃ w ∈ connectedComponent x, (w : Y) ∈ edgeSet (univ : Set Y)) ∧
      (∀ w ∈ edgeSet (univ : Set Y), w ∈ S' ↔ w ∈ S) ∧
      ∃ θ' : C(Y, ℝ), (∀ x ∈ (c' '' {p | |p.2| < 1})ᶜ, G x = Circle.exp (θ' x)) ∧
        ∀ p : S' × ℝ, |p.2| ≤ 1 → G (c' p) = Circle.exp (θ' (c' p) + π * (p.2 + 1)) := by
  classical
  have := hman.secondCountableTopology
  have := hman.t2Space
  have hedge : edgeSet (univ : Set Y) = boundary 3 Y := image_boundary (Homeomorph.Set.univ Y)
  rw [hedge]
  have hc := hb.isOpenEmbedding
  have : CompactSpace S := isCompact_iff_compactSpace.1 hb.isCompact
  -- the components that miss the edge
  set A : Set S := {x | ∀ w ∈ connectedComponent x, (w : Y) ∉ boundary 3 Y} with hA
  have hAc : ∀ x : S, ∀ y ∈ connectedComponent x, y ∈ A ↔ x ∈ A := fun x y hy => by
    simp only [hA, mem_ofPred_eq, connectedComponent_eq hy]
  have hAclopen : IsClopen A := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩, isOpen_iff_mem_nhds.2 fun x hx => ?_⟩ <;>
      refine Filter.mem_of_superset ((isOpen_component_of_prod hman hc x).mem_nhds
        mem_connectedComponent) fun y hy => ?_
    · exact fun hy' => hx ((hAc x y hy).1 hy')
    · exact (hAc x y hy).2 hx
  set S' : Set Y := Subtype.val '' Aᶜ with hS'
  have hsub : S' ⊆ S := fun _ ⟨x, _, h⟩ => h ▸ x.2
  let j : S' → S := inclusion hsub
  have hjr : range j = Aᶜ := by
    rw [range_inclusion]
    ext x
    simp only [hS', mem_ofPred_eq]
    exact ⟨fun ⟨x', hx', h⟩ => Subtype.ext h ▸ hx', fun h => ⟨x, h, rfl⟩⟩
  have hj : IsOpenEmbedding j :=
    ⟨IsEmbedding.inclusion hsub, hjr ▸ hAclopen.compl.isOpen⟩
  set c' : S' × ℝ → Y := fun p => c (j p.1, p.2) with hc'
  have himage : ∀ P : ℝ → Prop, c' '' {p | P p.2} = c '' {p | p.1 ∉ A ∧ P p.2} := by
    intro P
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(j p.1, p.2), ⟨hjr.subset (mem_range_self p.1), hp⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hP⟩, rfl⟩
      obtain ⟨w, hw⟩ := hjr.symm.subset hp
      exact ⟨(w, p.2), hP, show c (j w, p.2) = c p by rw [hw]⟩
  -- the cut along the bands that remain
  set U : Set Y := c '' {p | p.1 ∈ A}
  have hUo : IsOpen U := hc.isOpenMap _ (hAclopen.isOpen.preimage continuous_fst)
  set B : Set Y := c '' {p | p.1 ∈ A ∧ |p.2| ≤ 1}
  have hBc : IsCompact B := by
    refine (IsCompact.image ?_ hc.continuous)
    have : {p : S × ℝ | p.1 ∈ A ∧ |p.2| ≤ 1} = A ×ˢ Icc (-1 : ℝ) 1 := by
      ext p
      simp [abs_le]
    exact this ▸ hAclopen.isClosed.isCompact.prod isCompact_Icc
  have hsubU : U ⊆ (c' '' {p | |p.2| < 1})ᶜ := by
    rintro _ ⟨p, hp, rfl⟩ hm
    rw [himage fun r => |r| < 1] at hm
    obtain ⟨q, hq, he⟩ := hm
    exact hq.1 (hc.injective he ▸ hp)
  have hcut' : IsTopologicalManifold 3 ↥(c' '' {p | |p.2| < 1})ᶜ := by
    refine isTopologicalManifold_of_forall_isOpenEmbedding fun z => ?_
    by_cases hzU : (z : Y) ∈ U
    · refine ⟨Subtype.val ⁻¹' U, hUo.preimage continuous_subtype_val, hzU, ?_⟩
      exact (hman.of_isOpen hUo).of_isOpenEmbedding
        (f := fun w : (Subtype.val ⁻¹' U : Set ↥(c' '' {p | |p.2| < 1})ᶜ) => (⟨w.1.1, w.2⟩ : U))
        (Homeomorph.isOpenEmbedding
          ({ toFun := fun w => ⟨w.1.1, w.2⟩
             invFun := fun w => ⟨⟨w.1, hsubU w.2⟩, w.2⟩
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl } :
            (Subtype.val ⁻¹' U : Set ↥(c' '' {p | |p.2| < 1})ᶜ) ≃ₜ U))
    have hzB : (z : Y) ∉ B := fun ⟨p, hp, he⟩ => hzU ⟨p, hp.1, he⟩
    refine ⟨Subtype.val ⁻¹' Bᶜ, hBc.isClosed.isOpen_compl.preimage continuous_subtype_val, hzB, ?_⟩
    have hmem : ∀ w : Y, w ∉ B → (w ∈ (c' '' {p | |p.2| < 1})ᶜ ↔
        w ∈ (c '' {p | |p.2| < 1})ᶜ) := by
      intro w hw
      rw [himage fun r => |r| < 1, mem_compl_iff, mem_compl_iff, not_iff_not]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp.2, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, ⟨fun hpA => hw ⟨p, ⟨hpA, le_of_lt hp⟩, rfl⟩, hp⟩, rfl⟩
    refine (hcut.of_isOpen (hBc.isClosed.isOpen_compl.preimage
      continuous_subtype_val)).of_homeomorph
      ({ toFun := fun w => ⟨⟨w.1.1, (hmem _ w.2).2 w.1.2⟩, w.2⟩
         invFun := fun w => ⟨⟨w.1.1, (hmem _ w.2).1 w.1.2⟩, w.2⟩
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } : _ ≃ₜ _)
  -- the map across the bands that are dropped lifts in space
  obtain ⟨e, he⟩ := hemb
  have hinn : ∀ p : S × ℝ, p.1 ∈ A → c p ∉ boundary 3 Y := fun p hp =>
    (hb.mem_boundary_iff p.1 p.2).not.2 (hp p.1 mem_connectedComponent)
  set O : Set (EuclideanSpace ℝ (Fin 3)) := e '' (c '' {p | p.1 ∈ A ∧ |p.2| < 1})
  have hOo : IsOpen O := isOpen_image_of_disjoint_boundary hman he.continuous he.injective
    (hc.isOpenMap _ ((hAclopen.isOpen.preimage continuous_fst).inter
      (isOpen_lt (by fun_prop : Continuous fun p : S × ℝ => |p.2|) continuous_const)))
    (disjoint_left.2 fun _ ⟨p, hp, he⟩ => he ▸ hinn p hp.1)
  set D : Set (S × ℝ) := {p | p.1 ∈ A ∧ |p.2| ≤ 1}
  have hDc : IsCompact D := by
    have : D = A ×ˢ Icc (-1 : ℝ) 1 := by
      ext p
      simp [D, abs_le]
    exact this ▸ hAclopen.isClosed.isCompact.prod isCompact_Icc
  have hec : Injective (e ∘ c) := he.injective.comp hc.injective
  have hecc : Continuous (e ∘ c) := he.continuous.comp hc.continuous
  let Ψ : EuclideanSpace ℝ (Fin 3) → Circle := fun y =>
    if h : y ∈ O then Circle.exp (π * ((h.choose_spec.1.choose).2 + 1)) else 1
  have hΨO : ∀ p : S × ℝ, p.1 ∈ A → |p.2| < 1 → Ψ (e (c p)) = Circle.exp (π * (p.2 + 1)) := by
    intro p hpA hp
    have h : e (c p) ∈ O := mem_image_of_mem e (mem_image_of_mem c ⟨hpA, hp⟩)
    have h1 := h.choose_spec.1.choose_spec.2
    have h2 := h.choose_spec.2
    have h3 : h.choose_spec.1.choose = p := hec (show e (c _) = e (c p) by rw [h1, h2])
    simp only [Ψ, dif_pos h, h3]
  have hΨout : ∀ y ∉ O, Ψ y = 1 := fun y hy => dif_neg hy
  have hΨD : ∀ p ∈ D, Ψ (e (c p)) = Circle.exp (π * (p.2 + 1)) := by
    rintro p ⟨hpA, hp⟩
    rcases hp.lt_or_eq with hp | hp
    · exact hΨO p hpA hp
    rw [hΨout]
    · rcases (abs_eq zero_le_one).1 hp with h | h <;> rw [h]
      · rw [show π * ((1 : ℝ) + 1) = 2 * π by ring, Circle.exp_two_pi]
      · simp
    · rintro ⟨_, ⟨q, hq, rfl⟩, hqp⟩
      exact absurd (hec hqp ▸ hq.2 : |p.2| < 1) (by rw [hp]; exact lt_irrefl 1)
  have hΨ : Continuous Ψ := by
    rw [← continuousOn_univ, show univ = (e ∘ c) '' D ∪ Oᶜ from (eq_univ_of_forall fun y =>
      or_iff_not_imp_right.2 fun hy => by
        obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := not_not.1 hy
        exact ⟨q, ⟨hq.1, hq.2.le⟩, rfl⟩).symm]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr fun y hy => hΨout y hy)
      (hDc.image hecc).isClosed hOo.isClosed_compl
    refine continuousOn_iff_isClosed.2 fun t ht => ?_
    have hcl : IsClosed ((fun p : S × ℝ => Circle.exp (π * (p.2 + 1))) ⁻¹' t) :=
      ht.preimage (by fun_prop)
    refine ⟨(e ∘ c) '' (D ∩ (fun p : S × ℝ => Circle.exp (π * (p.2 + 1))) ⁻¹' t),
      ((hDc.inter_right hcl).image hecc).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, p, hp, rfl⟩
      rw [mem_preimage, comp_apply, hΨD p hp] at hy
      exact ⟨⟨p, ⟨hp, hy⟩, rfl⟩, p, hp, rfl⟩
    · rintro ⟨⟨p, ⟨hp, hpt⟩, rfl⟩, -⟩
      refine ⟨?_, p, hp, rfl⟩
      rw [mem_preimage, comp_apply, hΨD p hp]
      exact hpt
  obtain ⟨a, ha⟩ := Circle.exp_surjective (Ψ 0)
  obtain ⟨L, hLc, -, hL⟩ := exists_circle_lift_of_convex convex_univ hΨ.continuousOn
    (mem_univ (0 : EuclideanSpace ℝ (Fin 3))) ha
  let θ' : C(Y, ℝ) := ⟨fun z => θ z + L (e z),
    θ.continuous.add ((continuousOn_univ.1 hLc).comp he.continuous)⟩
  have hθ' : ∀ z, Circle.exp (θ' z) = Circle.exp (θ z) * Ψ (e z) := fun z => by
    show Circle.exp (θ z + L (e z)) = _
    rw [Circle.exp_add, hL _ (mem_univ _)]
  refine ⟨S', c', ⟨hc.comp (hj.prodMap IsOpenEmbedding.id), fun x => hb.apply_zero (j x), ?_, ?_⟩,
    hcut', ?_, fun x => ?_, fun w hw => ⟨fun h => hsub h, fun h => ⟨⟨w, h⟩, fun hw' => ?_, rfl⟩⟩,
    θ', fun z hz => ?_, fun p hp => ?_⟩
  · exact hAclopen.compl.isClosed.isCompact.image continuous_subtype_val
  · obtain ⟨F, hF, hF4, hcover, hh⟩ := hb.exists_hulls
    set F' := F.filter fun C : Finset (Fin N → ℝ) =>
      (convexHull ℝ (C : Set (Fin N → ℝ)) ∩ Subtype.val '' (c' '' {p | |p.2| ≤ 1})).Nonempty
    have hwhole : ∀ C ∈ F', convexHull ℝ (C : Set (Fin N → ℝ)) ⊆
        Subtype.val '' (c' '' {p | |p.2| ≤ 1}) := by
      intro C hC
      obtain ⟨hC, _, hzC, _, ⟨q, hq, rfl⟩, rfl⟩ := Finset.mem_filter.1 hC
      let g : S × ℝ → Fin N → ℝ := fun p => (c p : Fin N → ℝ)
      have hg : IsInducing g := (IsEmbedding.subtypeVal.comp hc.isEmbedding).isInducing
      set Z : Set (S × ℝ) := {p | |p.2| ≤ 1 ∧ g p ∈ convexHull ℝ (C : Set (Fin N → ℝ))}
      have hgZ : g '' Z = convexHull ℝ (C : Set (Fin N → ℝ)) := by
        refine subset_antisymm (fun _ ⟨p, hp, h⟩ => h ▸ hp.2) fun z hz => ?_
        obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hcover.symm.subset (mem_iUnion₂.2 ⟨C, hC, hz⟩)
        exact ⟨p, ⟨hp, hz⟩, rfl⟩
      have hZ : IsPreconnected (Prod.fst '' Z) := (hg.isPreconnected_image.1
        (hgZ ▸ (convex_convexHull ℝ _).isPreconnected)).image _ continuous_fst.continuousOn
      have hZA : Prod.fst '' Z ⊆ Aᶜ := hZ.subset_isClopen hAclopen.compl
        ⟨j q.1, ⟨(j q.1, q.2), ⟨hq, hzC⟩, rfl⟩, hjr.subset (mem_range_self q.1)⟩
      intro z hz
      obtain ⟨p, hp, rfl⟩ := hgZ.symm.subset hz
      exact mem_image_of_mem _ ((himage fun r => |r| ≤ 1).symm.subset
        ⟨p, ⟨hZA ⟨p, hp, rfl⟩, hp.1⟩, rfl⟩)
    refine ⟨F', (Finset.card_filter_le _ _).trans hF, fun C hC =>
      hF4 C (Finset.mem_filter.1 hC).1, ?_, fun C hC =>
        (hh C (Finset.mem_filter.1 hC).1).imp fun A' hA' p hp hpC => hA' (j p.1, p.2) hp hpC⟩
    refine subset_antisymm ?_ (iUnion₂_subset hwhole)
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨C, hC, hz⟩ := mem_iUnion₂.1
      (hcover.subset (mem_image_of_mem _
        (mem_image_of_mem c (show |(j q.1, q.2).2| ≤ 1 from hq))))
    exact mem_iUnion₂.2 ⟨C, Finset.mem_filter.2
      ⟨hC, _, hz, mem_image_of_mem _ (mem_image_of_mem c' hq)⟩, hz⟩
  · -- discs retreat
    intro f hf hfO hfS
    obtain ⟨f', hf', hf'S, heq⟩ := hinj f hf hfO fun z hz => hsub (hfS hz)
    refine ⟨f', hf', fun z hz => ?_, heq⟩
    let φ : closedBall (0 : ℂ) 1 → S := fun w => ⟨f' w, hf'S w.2⟩
    have hφ : Continuous φ :=
      (continuousOn_iff_continuous_domRestrict.1 hf').subtype_mk _
    have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 norm_one
    have : ConnectedSpace (closedBall (0 : ℂ) 1) := isConnected_iff_connectedSpace.1
      ((convex_closedBall (0 : ℂ) 1).isConnected (nonempty_closedBall.2 zero_le_one))
    have hall : range φ ⊆ Aᶜ := (isPreconnected_range hφ).subset_isClopen hAclopen.compl
      ⟨φ ⟨1, sphere_subset_closedBall h1⟩, mem_range_self _, by
        obtain ⟨y, hy, hy1⟩ := hfS h1
        rwa [show φ ⟨1, sphere_subset_closedBall h1⟩ = y from
          Subtype.ext ((heq h1).trans hy1.symm)]⟩
    exact ⟨φ ⟨z, hz⟩, hall (mem_range_self _), rfl⟩
  · obtain ⟨w, hw, hwb⟩ : ∃ w ∈ connectedComponent (j x), (w : Y) ∈ boundary 3 Y := by
      have := hjr.subset (mem_range_self x)
      simpa [hA] using this
    obtain ⟨w', rfl⟩ : w ∈ range j := hjr.symm.subset fun hwA =>
      hjr.subset (mem_range_self x) ((hAc _ _ hw).1 hwA)
    refine ⟨w', ?_, hwb⟩
    refine IsPreconnected.subset_connectedComponent
      (isPreconnected_connectedComponent.preimage_of_isOpenMap (inclusion_injective hsub)
        hj.isOpenMap fun y hy => ?_) (mem_connectedComponent (x := j x)) hw
    exact hjr.symm.subset fun hyA => hjr.subset (mem_range_self x) ((hAc _ _ hy).1 hyA)
  · exact hw' ⟨w, h⟩ mem_connectedComponent hw
  · rw [himage fun r => |r| < 1] at hz
    by_cases hzO : z ∈ c '' {p | |p.2| < 1}
    · obtain ⟨p, hp, rfl⟩ := hzO
      have hpA : p.1 ∈ A := by_contra fun h => hz ⟨p, ⟨h, hp⟩, rfl⟩
      rw [hθ', hΨO p hpA hp, hon p (le_of_lt hp), Circle.exp_add]
    · rw [hθ', hΨout, mul_one, hoff z hzO]
      rintro ⟨_, ⟨q, hq, rfl⟩, hqz⟩
      exact hzO ⟨q, hq.2, he.injective hqz⟩
  · have hpA : j p.1 ∉ A := hjr.subset (mem_range_self p.1)
    show G (c (j p.1, p.2)) = Circle.exp (θ' (c (j p.1, p.2)) + π * (p.2 + 1))
    rw [Circle.exp_add, hθ', hΨout, mul_one, ← Circle.exp_add, hon (j p.1, p.2) hp]
    rintro ⟨_, ⟨q, hq, rfl⟩, hqp⟩
    exact hpA (hec hqp ▸ hq.1 :)

end LowDimensionalTopology.Tower
