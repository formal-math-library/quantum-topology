/-
One simplicial level of a tower as a cut of marked manifolds.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.CutTower
import Canon.Bridge.Proofs.PiecewiseLinear.FullSubcomplex
import Canon.Lemmas.TopManifold.SubmanifoldBasic

/-!
# Simplicial cuts of marked manifolds

The space of a finite complex is marked by a cusp part, sides and a union of edges, whose vertices
are the vertices of the complex in it. A simplicial splitting along a full surface whose rim lies
in the edge union is a cut of the marked manifold, once the surface meets the lifted cusp parts
as it should: the cusp part and the edges off the surface are pulled back, and chosen inner edges
of the surface are added on both sides.  The left sides after the cut are given, with the
pullback off the surface and the rule of an orientation of the surface on it.

## Main definitions

* `Manifold3.Pattern.complexMarking`: the marking.
* `Manifold3.Pattern.cutTraces`, `Manifold3.Pattern.cutSides`: the edges and sides after the cut.

## Main results

* `Manifold3.Pattern.exists_cut`: the cut.
-/

noncomputable section

open Set Geometry TopManifold Filter
open scoped Pointwise Topology

namespace Manifold3.Pattern

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- The space of a complex marked by a cusp part, sides, a graph with its vertices, and left
sides. -/
def complexMarking (K : SimplicialComplex ℝ E) (cusp sides G : Set E)
    (left : Set ((unitInterval → E) × (unitInterval → E))) : Marking K.space :=
  ⟨Subtype.val ⁻¹' cusp, Subtype.val ⁻¹' sides, Subtype.val ⁻¹' G,
    Subtype.val ⁻¹' {v | v ∈ G ∧ {v} ∈ K.faces},
    {σ | (Subtype.val ∘ σ.1, Subtype.val ∘ σ.2) ∈ left}⟩

/-- The graph after a cut: the old one off the surface, closed up, and the edges on the surface. -/
def cutTraces (K' : SimplicialComplex ℝ E') (q : E' →ₗ[ℝ] E) (S G : Set E) (T : Set (Finset E)) :
    Set E' :=
  closure (K'.space ∩ q ⁻¹' (G \ S)) ∪ (K'.space ∩ q ⁻¹' ⋃ t ∈ T, convexHull ℝ (t : Set E))

/-- The sides after a cut: the old ones and the pieces of the rim in the cusps that miss them. -/
def cutSides (K' : SimplicialComplex ℝ E') (q : E' →ₗ[ℝ] E) (S cusp sides : Set E) : Set E' :=
  K'.space ∩ q ⁻¹' (sides ∪ {x ∈ S ∩ cusp | Disjoint (connectedComponentIn (S ∩ cusp) x) sides})

/-- Components in a subspace. -/
theorem connectedComponentIn_preimage_val {X : Type*} [TopologicalSpace X] {U F : Set X}
    (hF : F ⊆ U) {x : U} (hx : (x : X) ∈ F) :
    connectedComponentIn (Subtype.val ⁻¹' F) x =
      (Subtype.val ⁻¹' connectedComponentIn F (x : X) : Set U) := by
  have himg : Subtype.val '' (Subtype.val ⁻¹' connectedComponentIn F (x : X) : Set U) =
      connectedComponentIn F (x : X) := by
    rw [Subtype.image_preimage_coe, inter_eq_right]
    exact (connectedComponentIn_subset _ _).trans hF
  refine Subset.antisymm ?_ ?_
  · refine image_subset_iff.1 (IsPreconnected.subset_connectedComponentIn
      (isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn)
      ⟨x, mem_connectedComponentIn hx, rfl⟩ ?_)
    exact image_subset_iff.2 (connectedComponentIn_subset _ _)
  · refine IsPreconnected.subset_connectedComponentIn ?_ (mem_connectedComponentIn hx)
      (preimage_mono (connectedComponentIn_subset _ _))
    exact Topology.IsInducing.subtypeVal.isPreconnected_image.1
      (himg.symm ▸ isPreconnected_connectedComponentIn)

/-- Every point of the rim of a proper surface is an accumulation point of the rim. -/
theorem mem_closure_rim_diff {X : Type*} [TopologicalSpace X] {F₀ : Set X}
    (h : IsProperSubmanifold 3 2 F₀) {x : X} (hx : x ∈ F₀ ∩ boundary 3 X) :
    x ∈ closure ((F₀ ∩ boundary 3 X) \ {x}) := by
  obtain ⟨-, Φ, hxΦ, h0, himg⟩ := (h.hasBoundaryChartAt_iff_mem_boundary hx.1).2 hx.2
  have hplane : (Φ x).1 ∈ coordPlane 3 2 :=
    (himg.subset (mem_image_of_mem Φ ⟨hxΦ, hx.1⟩)).2
  let v : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => (Φ x).1 + t • EuclideanSpace.single 1 1
  have hv0 : ∀ t, v t 0 = 0 := fun t => by simp [v, h0]
  let g : ℝ → EuclideanHalfSpace 3 := fun t => ⟨v t, (hv0 t).ge⟩
  have hg : Continuous g :=
    (continuous_const.add (continuous_id.smul continuous_const)).subtype_mk _
  have hg0 : g 0 = Φ x := Subtype.ext (by simp [g, v])
  have htend : Tendsto (fun t => Φ.symm (g t)) (𝓝[≠] (0 : ℝ)) (𝓝 x) := by
    have h1 : ContinuousAt Φ.symm (g 0) := Φ.continuousAt_symm (hg0 ▸ Φ.map_source hxΦ)
    have h2 := h1.comp hg.continuousAt
    rw [ContinuousAt, Function.comp_apply, hg0, Φ.left_inv hxΦ] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), g t ∈ Φ.target :=
    eventually_nhdsWithin_of_eventually_nhds
      (hg.continuousAt.eventually_mem (Φ.open_target.mem_nhds (hg0 ▸ Φ.map_source hxΦ)))
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [hev, eventually_mem_nhdsWithin] with t ht ht0
  have hmem : g t ∈ Φ.target ∩ {y | y.1 ∈ coordPlane 3 2} := by
    refine ⟨ht, fun i hi => ?_⟩
    have hi1 : i ≠ 1 := by rintro rfl; simp at hi
    simp [g, v, hplane i hi, hi1]
  obtain ⟨z, ⟨hz, hzS⟩, hzt⟩ := himg.symm.subset hmem
  have hzsymm : Φ.symm (g t) = z := by rw [← hzt, Φ.left_inv hz]
  rw [hzsymm]
  refine ⟨⟨hzS, (mem_boundary_iff_of_mem_source Φ hz).2 (by rw [hzt]; exact hv0 t)⟩, ?_⟩
  rintro rfl
  have h1 := congrArg (fun y : EuclideanHalfSpace 3 => y.1 1) hzt
  simp [g, v] at h1
  exact ht0 h1

variable {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ E'} {q : E' →ₗ[ℝ] E} {S : Set E}
  {A B : Set E'} {G : Set E} {T : Set (Finset E)}

/-- The boundary of the cut space. -/
theorem mem_spaceBoundary_iff (hq : IsSimplicialSplitting K K' q S A B) {y : E'}
    (hy : y ∈ K'.space) : y ∈ spaceBoundary K' ↔ q y ∈ spaceBoundary K ∨ q y ∈ S := by
  have hb := Set.ext_iff.1 hq.isSplitting.boundary_eq ⟨y, hy⟩
  have hs := Set.ext_iff.1 hq.isSplitting.preimage_eq ⟨y, hy⟩
  simp only [mem_union, mem_preimage] at hb hs
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases hb.1 hz with (h | h) | h
    · exact .inl ⟨_, h, rfl⟩
    · exact .inr (hs.2 (.inl h))
    · exact .inr (hs.2 (.inr h))
  · rintro (⟨z, hz, hzy⟩ | h)
    · have : z = (⟨q y, hq.mapsTo hy⟩ : K.space) := Subtype.ext hzy
      subst this; exact ⟨⟨y, hy⟩, hb.2 (.inl (.inl hz)), rfl⟩
    · rcases hs.1 h with h | h
      exacts [⟨⟨y, hy⟩, hb.2 (.inl (.inr h)), rfl⟩, ⟨⟨y, hy⟩, hb.2 (.inr h), rfl⟩]

/-- The old graph off the surface, closed up, lies in small faces over it with a vertex off the
surface. -/
theorem closure_subset_faces (hq : IsSimplicialSplitting K K' q S A B) (hG : IsEdgeUnion K G)
    {y : E'} (hy : y ∈ closure (K'.space ∩ q ⁻¹' (G \ S))) :
    ∃ c ∈ K'.faces, c.card ≤ 2 ∧ q '' convexHull ℝ (c : Set E') ⊆ G ∧
      ¬ q '' (c : Set E') ⊆ S ∧ y ∈ convexHull ℝ (c : Set E') := by
  classical
  let U := ⋃ c ∈ {c ∈ K'.faces | c.card ≤ 2 ∧ q '' convexHull ℝ (c : Set E') ⊆ G ∧
    ¬ q '' (c : Set E') ⊆ S}, convexHull ℝ (c : Set E')
  have hclosed : IsClosed U :=
    (hq.finite_faces.sep _).isClosed_biUnion fun c _ => c.finite_toSet.isClosed_convexHull ℝ
  have hsub : K'.space ∩ q ⁻¹' (G \ S) ⊆ U := by
    rintro z ⟨hz, hzG, hzS⟩
    obtain ⟨c, hc, hzc⟩ := Canon.exists_face_mem_openFace K' hz
    obtain ⟨hqc, hcard⟩ := hq.image_mem_faces hc
    have hzqc := hq.mem_openFace hc hzc
    obtain ⟨h2, hcG⟩ := hG.carrier hqc hzqc hzG
    refine mem_biUnion (x := c) ⟨hc, hcard ▸ h2, (hq.image_convexHull c).symm ▸ hcG, fun h => ?_⟩
      (Canon.openFace_subset_convexHull c hzc)
    exact hzS (hq.isFullIn_surface.convexHull_subset hqc (by rw [Finset.coe_image]; exact h)
      (Canon.openFace_subset_convexHull _ hzqc))
  obtain ⟨c, ⟨hc, h1, h2, h3⟩, hyc⟩ := mem_iUnion₂.1 (closure_minimal hsub hclosed hy)
  exact ⟨c, hc, h1, h2, h3, hyc⟩

/-- A small face over the graph with a vertex off the surface is in the closure. -/
theorem convexHull_subset_closure (hq : IsSimplicialSplitting K K' q S A B) {c : Finset E'}
    (hc : c ∈ K'.faces) (hcG : q '' convexHull ℝ (c : Set E') ⊆ G)
    (hcS : ¬ q '' (c : Set E') ⊆ S) :
    convexHull ℝ (c : Set E') ⊆ closure (K'.space ∩ q ⁻¹' (G \ S)) := by
  classical
  have hopen : Canon.openFace c ⊆ K'.space ∩ q ⁻¹' (G \ S) := fun z hz => by
    have hzc := Canon.openFace_subset_convexHull c hz
    refine ⟨K'.convexHull_subset_space hc hzc, hcG (mem_image_of_mem q hzc), fun hzS => hcS ?_⟩
    have h := hq.isFullIn_surface.subset_of_mem (hq.image_mem_faces hc).1 (hq.mem_openFace hc hz)
      hzS
    rwa [Finset.coe_image] at h
  refine (fun x hx => closure_mono hopen ?_)
  obtain ⟨b, hb⟩ := Canon.openFace_nonempty (K'.nonempty_of_mem_faces hc)
  have hlim : Tendsto (fun t : ℝ => (1 - t) • x + t • b) (𝓝[>] 0) (𝓝 x) := by
    have hcont : Continuous fun t : ℝ => (1 - t) • x + t • b := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  obtain ⟨w, hw, hw1, rfl⟩ := hb
  obtain ⟨u, hu, hu1, rfl⟩ := Finset.mem_convexHull'.1 hx
  refine ⟨fun z => (1 - t) * u z + t * w z, fun z hz => ?_, ?_, ?_⟩
  · nlinarith [hu z hz, hw z hz, ht.1, ht.2]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu1, hw1]
    ring
  · simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

/-- The graph after the cut is a union of edges in the boundary. -/
theorem isEdgeUnion_cutTraces (hq : IsSimplicialSplitting K K' q S A B) (hG : IsEdgeUnion K G)
    (hGbd : G ⊆ spaceBoundary K)
    (hT : ∀ t ∈ T, t ∈ K.faces ∧ t.card = 2 ∧ convexHull ℝ (t : Set E) ⊆ S) :
    IsEdgeUnion K' (cutTraces K' q S G T) ∧ cutTraces K' q S G T ⊆ spaceBoundary K' := by
  classical
  refine ⟨IsEdgeUnion.of_forall_exists fun y hy => ?_, fun y hy => ?_⟩
  · rcases hy with hy | ⟨hy, hyT⟩
    · obtain ⟨c, hc, h2, hcG, hcS, hyc⟩ := closure_subset_faces hq hG hy
      exact ⟨c, hc, h2, (convexHull_subset_closure hq hc hcG hcS).trans subset_union_left, hyc⟩
    · obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hyT
      obtain ⟨htK, ht2, -⟩ := hT t ht
      obtain ⟨c, hc, hyc⟩ := Canon.exists_face_mem_openFace K' hy
      obtain ⟨hqc, hcard⟩ := hq.image_mem_faces hc
      have hsub := Canon.face_subset_of_mem hqc htK (hq.mem_openFace hc hyc) hyt
      refine ⟨c, hc, hcard ▸ (Finset.card_le_card hsub).trans ht2.le, fun z hz => ?_,
        Canon.openFace_subset_convexHull c hyc⟩
      exact .inr ⟨K'.convexHull_subset_space hc hz, mem_biUnion ht
        (convexHull_mono (Finset.coe_subset.2 hsub) ((hq.image_convexHull c).subset
          (mem_image_of_mem q hz)))⟩
  · rcases hy with hy | ⟨hy, hyT⟩
    · obtain ⟨c, hc, -, hcG, -, hyc⟩ := closure_subset_faces hq hG hy
      exact (mem_spaceBoundary_iff hq (K'.convexHull_subset_space hc hyc)).2
        (.inl (hGbd (hcG (mem_image_of_mem q hyc))))
    · obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hyT
      exact (mem_spaceBoundary_iff hq hy).2 (.inr ((hT t ht).2.2 hyt))

/-- The graph after the cut meets the preimage of the rim at vertices only. -/
theorem singleton_mem_faces_of_rim (hbd : IsFullIn K (spaceBoundary K))
    (hq : IsSimplicialSplitting K K' q S A B) (hG : IsEdgeUnion K G)
    (hT : ∀ t ∈ T, t ∈ K.faces ∧ t.card = 2 ∧ convexHull ℝ (t : Set E) ⊆ S ∧
      ¬ convexHull ℝ (t : Set E) ⊆ spaceBoundary K) {y : E'}
    (hy : y ∈ cutTraces K' q S G T) (hyr : q y ∈ S ∩ spaceBoundary K) :
    {y} ∈ K'.faces := by
  classical
  suffices h : y ∈ K'.space ∧ {q y} ∈ K.faces from hq.singleton_mem_faces h.1 h.2
  rcases hy with hy | ⟨hy, hyT⟩
  · obtain ⟨c, hc, h2, -, hcS, hyc⟩ := closure_subset_faces hq hG hy
    obtain ⟨hqc, hcard⟩ := hq.image_mem_faces hc
    obtain ⟨d, hdc, hdne, hyd⟩ :=
      Canon.exists_mem_openFace ((hq.image_convexHull c).subset (mem_image_of_mem q hyc))
    have hd := K.down_closed hqc hdc hdne
    have hdS := hq.isFullIn_surface.subset_of_mem hd hyd hyr.1
    have hlt : d.card < (c.image q).card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.2
        ⟨hdc, fun e => hcS (by rw [← Finset.coe_image, ← e]; exact hdS)⟩)
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1
      (le_antisymm (by omega) hdne.card_pos : d.card = 1)
    rw [Canon.openFace_singleton, mem_singleton_iff] at hyd
    exact ⟨K'.convexHull_subset_space hc hyc, hyd ▸ hd⟩
  · obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hyT
    obtain ⟨htK, ht2, -, htbd⟩ := hT t ht
    obtain ⟨d, hdt, hdne, hyd⟩ := Canon.exists_mem_openFace hyt
    have hd := K.down_closed htK hdt hdne
    have hne : d ≠ t := fun e => htbd (hbd.convexHull_subset htK
      (e ▸ hbd.subset_of_mem hd hyd hyr.2))
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hdt, hne⟩)
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1
      (le_antisymm (by omega) hdne.card_pos : d.card = 1)
    rw [Canon.openFace_singleton, mem_singleton_iff] at hyd
    exact ⟨hy, hyd ▸ hd⟩

/-- The piece of the graph without its vertices about a point of a full set stays in the set. -/
theorem connectedComponentIn_subset_of_full (hK : K.faces.Finite) (hS : IsFullIn K S)
    (hG : IsEdgeUnion K G) {x : E} (hxS : x ∈ S) :
    connectedComponentIn (G \ {v | {v} ∈ K.faces}) x ⊆ S := by
  classical
  by_cases hxG : x ∈ G \ {v | {v} ∈ K.faces}
  swap
  · rw [connectedComponentIn_eq_empty hxG]
    exact empty_subset _
  obtain ⟨c, hc, hxc⟩ := Canon.exists_face_mem_openFace K (hG.subset_space hxG.1)
  obtain ⟨-, hcG⟩ := hG.carrier hc hxc hxG.1
  have hcS := hS.convexHull_subset hc (hS.subset_of_mem hc hxc hxS)
  refine Subset.trans ?_ hcS
  let W := ⋃ d ∈ {d ∈ K.faces | (d.card ≤ 2 ∧ convexHull ℝ (d : Set E) ⊆ G) ∧ d ≠ c},
    convexHull ℝ (d : Set E)
  have hW : IsClosed W :=
    (hK.sep _).isClosed_biUnion fun d _ => d.finite_toSet.isClosed_convexHull ℝ
  have hcover : G \ {v | {v} ∈ K.faces} ⊆ convexHull ℝ (c : Set E) ∪ W := fun z hz => by
    obtain ⟨d, ⟨hd, hd2, hdG⟩, hzd⟩ := mem_iUnion₂.1 (hG.symm.subset hz.1)
    by_cases hdc : d = c
    · exact .inl (hdc ▸ hzd)
    · exact .inr (mem_biUnion (x := d) ⟨hd, ⟨hd2, hdG⟩, hdc⟩ hzd)
  have hcard := (hG.carrier hc hxc hxG.1).1
  have hdisj : (G \ {v | {v} ∈ K.faces}) ∩ (convexHull ℝ (c : Set E) ∩ W) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun z ⟨hz, hzc, hzW⟩ => ?_
    obtain ⟨d, ⟨hd, ⟨hd2, -⟩, hdc⟩, hzd⟩ := mem_iUnion₂.1 hzW
    have hzi := K.inter_subset_convexHull hc hd ⟨hzc, hzd⟩
    rw [← Finset.coe_inter] at hzi
    have hne : (c ∩ d).Nonempty := Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨z, hzi⟩)
    have hle : (c ∩ d).card ≤ 1 := by
      by_contra! h
      have h1 : c ∩ d = c := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have h2 : c ∩ d = d := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hdc (h2.symm.trans h1)
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (le_antisymm hle hne.card_pos)
    rw [ha, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hzi
    exact hz.2 (hzi ▸
      K.down_closed hc (ha ▸ Finset.inter_subset_left) (Finset.singleton_nonempty a))
  have hsub := connectedComponentIn_subset (G \ {v | {v} ∈ K.faces}) x
  refine ((isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn) _ W
    (c.finite_toSet.isClosed_convexHull ℝ) hW (hsub.trans hcover) ?_).resolve_right fun h => ?_
  · exact subset_empty_iff.1 ((inter_subset_inter_left _ hsub).trans hdisj.subset)
  · exact hdisj.subset ⟨hxG, Canon.openFace_subset_convexHull c hxc,
      h (mem_connectedComponentIn hxG)⟩

/-- **One simplicial level is a cut of marked manifolds.** -/
theorem exists_cut {cusp sides : Set E} {left : Set ((unitInterval → E) × (unitInterval → E))}
    {left' : Set ((unitInterval → E') × (unitInterval → E'))} (hK : K.faces.Finite)
    (hbd : IsFullIn K (spaceBoundary K)) (hX' : IsTopologicalManifold 3 K'.space)
    (hq : IsSimplicialSplitting K K' q S A B) (C : Canon.TwoSidedCut K.space)
    (hC : C.surface = Subtype.val ⁻¹' S) (hwit : IsTopologicalHaken.IsWitness C.surface)
    (hinj : IsPi1Injective C.surface)
    (hmeet : ∀ x ∈ C.surface,
      (connectedComponentIn C.surface x ∩ boundary 3 K.space).Nonempty)
    (hcusp : IsCompact cusp) (hcuspbd : cusp ⊆ spaceBoundary K) (hG : IsEdgeUnion K G)
    (hGbd : G ⊆ spaceBoundary K) (hrim : S ∩ spaceBoundary K ⊆ G)
    (hsides : IsClosed sides)
    (hsidesconn : LocallyConnectedSpace (complexMarking K cusp sides G left).sides)
    (hsidescusp : sides ⊆ cusp)
    (hpatconn : LocallyConnectedSpace (complexMarking K cusp sides G left).patterned)
    (rim_frontier : C.surface ∩ (complexMarking K cusp sides G left).cusp ∩
      (complexMarking K cusp sides G left).patterned ⊆ (complexMarking K cusp sides G left).sides)
    (hT : ∀ t ∈ T, t ∈ K.faces ∧ t.card = 2 ∧ convexHull ℝ (t : Set E) ⊆ S ∧
      ¬ convexHull ℝ (t : Set E) ⊆ spaceBoundary K)
    (left_eq : ∀ α γ : unitInterval → K'.space, Continuous α → Continuous γ →
      (α midTime : E') ∉ A ∪ B → range γ ⊆ boundary 3 K'.space →
      ((Subtype.val ∘ α, Subtype.val ∘ γ) ∈ left' ↔
        (q ∘ Subtype.val ∘ α, q ∘ Subtype.val ∘ γ) ∈ left))
    (left_rule : ∀ (ι : Type) [Fintype ι] (p : ι → E) (L : AbstractSimplicialComplex ι)
      (e : L.stdRealization ≃ₜ C.surface), Function.Injective p → range p ⊆ S →
      (∀ s ∈ L.faces, ∃ t ∈ K.faces, (t : Set E) = p '' (s : Set ι)) →
      (∀ x, ((e x : K.space) : E) = ∑ i, (x : ι → ℝ) i • p i) →
      ∀ R T', IsLeftRule (complexMarking K cusp sides G left).left
        (complexMarking K' (K'.space ∩ q ⁻¹' cusp) (cutSides K' q S cusp sides)
          (cutTraces K' q S G T) left').left hq.mapsTo.restrict
        (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) e R T')
    (once : ∀ (W : Type) [TopologicalSpace W] (p : W → K.space), Canon.IsUniversalCover p →
      ∀ u v : W, IsPreconnected (connectedComponentIn (p ⁻¹' C.surface) u ∩
        connectedComponentIn (p ⁻¹' (complexMarking K cusp sides G left).cusp) v))
    (span : ∀ (W : Type) [TopologicalSpace W] (p : W → K.space), Canon.IsUniversalCover p →
      ∀ w ∈ p ⁻¹' (C.surface ∩ (complexMarking K cusp sides G left).cusp),
        Disjoint (connectedComponentIn (p ⁻¹' (C.surface ∩ (complexMarking K cusp sides G left).cusp)) w)
            (p ⁻¹' ((complexMarking K cusp sides G left).sides ∪
              (complexMarking K cusp sides G left).patterned)) ∨
          ∃ a b, connectedComponentIn
                (p ⁻¹' (C.surface ∩ (complexMarking K cusp sides G left).cusp)) w ∩
              p ⁻¹' (complexMarking K cusp sides G left).sides = {a, b} ∧
            connectedComponentIn (p ⁻¹' (complexMarking K cusp sides G left).sides) a ≠
              connectedComponentIn (p ⁻¹' (complexMarking K cusp sides G left).sides) b)
    (rim_arc : ∀ (W : Type) [TopologicalSpace W] (p : W → K.space), Canon.IsUniversalCover p →
      ∀ w ∈ p ⁻¹' (C.surface ∩ (complexMarking K cusp sides G left).cusp),
        let Z := connectedComponentIn (p ⁻¹' (C.surface ∩ (complexMarking K cusp sides G left).cusp)) w
        IsPreconnected (Z \ p ⁻¹' (complexMarking K cusp sides G left).sides) ∧
          (Disjoint Z (p ⁻¹' (complexMarking K cusp sides G left).sides) →
            Disjoint (connectedComponentIn (C.surface ∩ (complexMarking K cusp sides G left).cusp) (p w))
              (complexMarking K cusp sides G left).sides ∧ ¬ IsCompact Z))
    (crossing : ∀ (W : Type) [TopologicalSpace W] (p : W → K.space), Canon.IsUniversalCover p →
      ∀ u w : W, p u ∉ C.surface → p w ∈ (complexMarking K cusp sides G left).cusp →
        let P := connectedComponentIn (p ⁻¹' (complexMarking K cusp sides G left).cusp) w
        let R := connectedComponentIn (p ⁻¹' C.surfaceᶜ) u
        let Q := (P ∩ R) \ p ⁻¹' (complexMarking K cusp sides G left).patterned
        let E' := P ∩ closure R ∩ p ⁻¹' C.surface
        let T := P ∩ closure R ∩ p ⁻¹' (complexMarking K cusp sides G left).sides
        IsPreconnected Q ∧
          ((T ∩ p ⁻¹' C.surface).Nonempty →
            IsCompact (P ∩ closure R) ∧
            (∀ z ∈ E', ¬ Disjoint
              (connectedComponentIn (p ⁻¹' (C.surface ∩ (complexMarking K cusp sides G left).cusp)) z)
              (p ⁻¹' (complexMarking K cusp sides G left).sides)) ∧
            (∀ a ∈ E', ∀ b ∈ E', ∀ z ∈ E', b ∈ connectedComponentIn (p ⁻¹' C.surface) a ∨
              z ∈ connectedComponentIn (p ⁻¹' C.surface) a ∨
                z ∈ connectedComponentIn (p ⁻¹' C.surface) b) ∧
            (∀ a ∈ E', E' ⊆ connectedComponentIn (p ⁻¹' C.surface) a →
              (closure Q ∩ p ⁻¹' ((complexMarking K cusp sides G left).patterned \
                ((complexMarking K cusp sides G left).sides ∪ C.surface))).Nonempty) ∧
            ∀ a ∈ T, ∀ b ∈ T, ∀ z ∈ T, b ∈ connectedComponentIn (p ⁻¹'
              (complexMarking K cusp sides G left).sides) a ∨
              z ∈ connectedComponentIn (p ⁻¹' (complexMarking K cusp sides G left).sides) a ∨
                z ∈ connectedComponentIn (p ⁻¹' (complexMarking K cusp sides G left).sides) b))
    (outside_connected : ∀ x ∈ (complexMarking K cusp sides G left).cusp ∩
      (complexMarking K cusp sides G left).patterned, ∀ U ∈ 𝓝 x, ∃ N ∈ 𝓝 x, N ⊆ U ∧
      IsPreconnected (N ∩ (boundary 3 K.space \ (complexMarking K cusp sides G left).cusp)))
    (cusp_sides : ∀ (W : Type) [TopologicalSpace W] (p : W → K.space), Canon.IsUniversalCover p →
      ∀ w ∈ p ⁻¹' (complexMarking K cusp sides G left).cusp, ¬ IsCompact (connectedComponentIn (p ⁻¹'
        (complexMarking K cusp sides G left).cusp) w) →
        connectedComponentIn (p ⁻¹' (complexMarking K cusp sides G left).cusp) w ∩ p ⁻¹'
          (complexMarking K cusp sides G left).patterned ⊆ p ⁻¹' (complexMarking K cusp sides G left).sides)
    (noAnnulus : ∀ (W : Type) [TopologicalSpace W] (p : W → K.space), Canon.IsUniversalCover p →
      ∀ g : Canon.deckTransformations p, g ≠ 1 → ∀ e v : W, p e ∈ C.surface →
        p v ∈ (complexMarking K cusp sides G left).cusp →
        g • connectedComponentIn (p ⁻¹' C.surface) e = connectedComponentIn (p ⁻¹' C.surface) e →
        g • connectedComponentIn (p ⁻¹' (complexMarking K cusp sides G left).cusp) v =
          connectedComponentIn (p ⁻¹' (complexMarking K cusp sides G left).cusp) v →
        (connectedComponentIn (p ⁻¹' C.surface) e ∩
          connectedComponentIn (p ⁻¹' (complexMarking K cusp sides G left).cusp) v).Nonempty)
    (vertices_old_rim :
      (complexMarking K' (K'.space ∩ q ⁻¹' cusp) (cutSides K' q S cusp sides)
          (cutTraces K' q S G T) left').vertices ∩
          hq.mapsTo.restrict ⁻¹' (C.surface ∩ boundary 3 K.space) ⊆
        hq.mapsTo.restrict ⁻¹' ((complexMarking K cusp sides G left).vertices ∩
          (complexMarking K cusp sides G left).patterned) ∪
          (complexMarking K' (K'.space ∩ q ⁻¹' cusp) (cutSides K' q S cusp sides)
            (cutTraces K' q S G T) left').sides)
    (strips : ∀ (W : Type) [TopologicalSpace W] (p : W → K.space), Canon.IsUniversalCover p →
      ∀ g : Canon.deckTransformations p, g ≠ 1 → ∀ v w : W, p v ∉ C.surface →
        p w ∈ (complexMarking K cusp sides G left).cusp →
        w ∈ closure (connectedComponentIn (p ⁻¹' C.surfaceᶜ) v) →
        g • connectedComponentIn (p ⁻¹' C.surfaceᶜ) v =
          connectedComponentIn (p ⁻¹' C.surfaceᶜ) v →
        g • connectedComponentIn (p ⁻¹' (complexMarking K cusp sides G left).cusp) w =
          connectedComponentIn (p ⁻¹' (complexMarking K cusp sides G left).cusp) w →
        let P := connectedComponentIn (p ⁻¹' (complexMarking K cusp sides G left).cusp) w
        let R := connectedComponentIn (p ⁻¹' C.surfaceᶜ) v
        let s := P ∩ closure R ∩ p ⁻¹' (hq.mapsTo.restrict ''
          (complexMarking K' (K'.space ∩ q ⁻¹' cusp) (cutSides K' q S cusp sides)
            (cutTraces K' q S G T) left').sides)
        (s = ∅ ∧ P ⊆ closure R) ∨
          ∃ a ∈ s, ∃ b ∈ s, connectedComponentIn s a ≠ connectedComponentIn s b ∧
            s = connectedComponentIn s a ∪ connectedComponentIn s b ∧
            MulAction.stabilizer (Canon.deckTransformations p) R ⊓
                MulAction.stabilizer (Canon.deckTransformations p) P ≤
              MulAction.stabilizer (Canon.deckTransformations p) (connectedComponentIn s a) ⊓
                MulAction.stabilizer (Canon.deckTransformations p) (connectedComponentIn s b) ∧
            IsCyclic ↥(MulAction.stabilizer (Canon.deckTransformations p) R ⊓
                MulAction.stabilizer (Canon.deckTransformations p) P))
    (hyperbolic : ∀ (W : Type) [TopologicalSpace W] (p : W → K.space),
      Canon.IsUniversalCover p → ∀ e : W, p e ∈ C.surface →
        let P := connectedComponentIn (p ⁻¹' C.surface) e
        (∃ a b : Canon.deckTransformations p, a • P = P ∧ b • P = P ∧
          ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → ¬ Commute (a ^ m) (b ^ n)) ∨
        3 ≤ (P ∩ p ⁻¹' ((complexMarking K cusp sides G left).vertices ∩
          (complexMarking K cusp sides G left).patterned)).encard)
    (noProduct : ∀ (W : Type) [TopologicalSpace W] (p : W → K.space), Canon.IsUniversalCover p →
      ∀ e v : W, p e ∈ C.surface → p v ∉ C.surface →
        (closure (connectedComponentIn (p ⁻¹' C.surfaceᶜ) v) ∩
          connectedComponentIn (p ⁻¹' C.surface) e).Nonempty →
        (MulAction.stabilizer (Canon.deckTransformations p)
            (connectedComponentIn (p ⁻¹' C.surface) e)).relIndex
            (MulAction.stabilizer (Canon.deckTransformations p)
              (connectedComponentIn (p ⁻¹' C.surfaceᶜ) v)) = 0 ∨
          (closure (connectedComponentIn (p ⁻¹' C.surfaceᶜ) v) ∩
            p ⁻¹' ((complexMarking K cusp sides G left).patterned \ Subtype.val ⁻¹' G)).Nonempty) :
    IsEdgeUnion K' (cutTraces K' q S G T) ∧ cutTraces K' q S G T ⊆ spaceBoundary K' ∧
      Nonempty (Cut (complexMarking K cusp sides G left)
        (complexMarking K' (K'.space ∩ q ⁻¹' cusp) (cutSides K' q S cusp sides)
          (cutTraces K' q S G T) left')) := by
  classical
  obtain ⟨hedge, hsubbd⟩ := isEdgeUnion_cutTraces hq hG hGbd fun t ht =>
    ⟨(hT t ht).1, (hT t ht).2.1, (hT t ht).2.2.1⟩
  have hbdpre : Subtype.val ⁻¹' spaceBoundary K = boundary 3 K.space :=
    preimage_image_eq _ Subtype.val_injective
  have hrimpre : C.surface ∩ boundary 3 K.space = Subtype.val ⁻¹' (S ∩ spaceBoundary K) := by
    rw [preimage_inter, hbdpre, hC]
  have hGc : IsClosed G := (hG.isCompact hK).isClosed
  have hG'space : cutTraces K' q S G T ⊆ K'.space := hedge.subset_space
  have hfinV : ∀ Z : Set E, (Subtype.val ⁻¹' {v | v ∈ Z ∧ {v} ∈ K.faces} : Set K.space).Finite :=
    fun Z => ((finite_singleton_faces hK).subset fun v hv => hv.2).preimage
      Subtype.val_injective.injOn
  have hnot : ∀ x : K.space, (x : E) ∈ S ∩ spaceBoundary K → {(x : E)} ∉ K.faces →
      ∃ c ∈ K.faces, c.card = 2 ∧ (c : Set E) ⊆ S ∩ spaceBoundary K ∧
        (x : E) ∈ convexHull ℝ (c : Set E) := by
    intro x hx hxv
    obtain ⟨c, hc, hxc⟩ := Canon.exists_face_mem_openFace K x.2
    refine ⟨c, hc, le_antisymm (hG.carrier hc hxc (hrim hx)).1 ?_, fun v hv =>
      ⟨hq.isFullIn_surface.subset_of_mem hc hxc hx.1 hv, hbd.subset_of_mem hc hxc hx.2 hv⟩,
      Canon.openFace_subset_convexHull c hxc⟩
    by_contra! h
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1
      (le_antisymm (by omega) (K.nonempty_of_mem_faces hc).card_pos)
    rw [Canon.openFace_singleton, mem_singleton_iff] at hxc
    exact hxv (hxc ▸ hc)
  obtain ⟨ι, hι, p, L, e, hpinj, hprange, hfaces, hvert, hsum, himg⟩ :=
    exists_realisation hK hq.isFullIn_surface
  let R : Set (Finset ι) := {s ∈ L.faces | s.card = 2 ∧ p '' s ⊆ spaceBoundary K}
  let T' : Set (Finset ι) := {s ∈ L.faces | s.card = 2 ∧ ∃ t ∈ T, (t : Set E) = p '' s}
  have hlift : ∀ t ∈ K.faces, (t : Set E) ⊆ S →
      ∃ s ∈ L.faces, s.card = t.card ∧ p '' (s : Set ι) = t := by
    intro t ht htS
    have hr : (t : Set E) ⊆ range p := fun v hv => by
      rw [hprange]
      exact ⟨K.down_closed ht (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v),
        htS hv⟩
    have hs : p '' ((t.preimage p hpinj.injOn : Finset ι) : Set ι) = t := by
      rw [Finset.coe_preimage, image_preimage_eq_of_subset hr]
    refine ⟨_, (hfaces _).2 ⟨t, ht, hs.symm⟩, ?_, hs⟩
    rw [← Finset.card_image_of_injective _ hpinj]
    exact congrArg Finset.card (Finset.coe_inj.1 (by rw [Finset.coe_image, hs]))
  have hTimg : (⋃ s ∈ T', convexHull ℝ (p '' (s : Set ι))) =
      ⋃ t ∈ T, convexHull ℝ (t : Set E) := by
    refine Subset.antisymm (iUnion₂_subset fun s ⟨_, _, t, ht, heq⟩ => ?_)
      (iUnion₂_subset fun t ht => ?_)
    · rw [← heq]
      exact subset_biUnion_of_mem (u := fun u : Finset E => convexHull ℝ (u : Set E)) ht
    · obtain ⟨htK, ht2, htS, -⟩ := hT t ht
      obtain ⟨s, hs, hcard, heq⟩ := hlift t htK ((subset_convexHull ℝ _).trans htS)
      rw [← heq]
      exact subset_biUnion_of_mem (u := fun u : Finset ι => convexHull ℝ (p '' (u : Set ι)))
        (show s ∈ T' from ⟨hs, hcard.trans ht2, t, ht, heq.symm⟩)
  have hRimg : (⋃ s ∈ R, convexHull ℝ (p '' (s : Set ι))) = S ∩ spaceBoundary K := by
    refine Subset.antisymm (iUnion₂_subset fun s hs => ?_) fun x hx => ?_
    · obtain ⟨t, ht, heq⟩ := (hfaces s).1 hs.1
      rw [← heq]
      refine subset_inter (hq.isFullIn_surface.convexHull_subset ht ?_)
        (hbd.convexHull_subset ht (heq ▸ hs.2.2))
      rw [heq]
      rintro _ ⟨i, -, rfl⟩
      exact (hprange.subset (mem_range_self i)).2
    · have hclosed : IsClosed (⋃ s ∈ R, convexHull ℝ (p '' (s : Set ι))) :=
        (toFinite R).isClosed_biUnion fun s _ =>
          (s.finite_toSet.image p).isClosed_convexHull ℝ
      let y : K.space := ⟨x, hq.subset_space hx.1⟩
      have hy := mem_closure_rim_diff hwit.1 (x := y) (by rw [hrimpre]; exact hx)
      rw [hrimpre] at hy
      let V : Set K.space := Subtype.val ⁻¹' {v | v ∈ G ∧ {v} ∈ K.faces} \ {y}
      have hsub : (Subtype.val ⁻¹' (S ∩ spaceBoundary K) : Set K.space) \ {y} ⊆
          Subtype.val ⁻¹' (⋃ s ∈ R, convexHull ℝ (p '' (s : Set ι))) ∪ V := by
        rintro z ⟨hz, hzy⟩
        by_cases hzv : {(z : E)} ∈ K.faces
        · exact .inr ⟨⟨hrim hz, hzv⟩, hzy⟩
        obtain ⟨c, hc, hc2, hcr, hzc⟩ := hnot z hz hzv
        obtain ⟨s, hs, hcard, heq⟩ := hlift c hc (hcr.trans inter_subset_left)
        exact .inl (mem_biUnion (x := s)
          ⟨hs, hcard.trans hc2, heq ▸ hcr.trans inter_subset_right⟩ (heq ▸ hzc))
      have hVc : IsClosed V := ((hfinV G).sdiff).isClosed
      rcases closure_minimal hsub ((hclosed.preimage continuous_subtype_val).union hVc) hy with
        h | h
      exacts [h, absurd rfl h.2]
  have heC : ∀ x : K.space, x ∈ C.surface ↔ (x : E) ∈ S := fun x => by rw [hC]; rfl
  let e' : L.stdRealization ≃ₜ C.surface := e.trans
    { toFun := fun x => ⟨⟨x, hq.subset_space x.2⟩, (heC _).2 x.2⟩
      invFun := fun x => ⟨x.1, (heC _).1 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have himg' : ∀ P : Set (Finset ι), P ⊆ L.faces →
      Subtype.val '' (e' '' complexPart P) =
        (Subtype.val ⁻¹' ⋃ s ∈ P, convexHull ℝ (p '' (s : Set ι)) : Set K.space) := by
    intro P hP
    ext y
    rw [mem_preimage, ← himg P hP]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, hxy⟩
      exact ⟨e' x, ⟨x, hx, rfl⟩, Subtype.ext hxy⟩
  refine ⟨hedge, hsubbd, ⟨?_⟩⟩
  refine
    { C := C
      q := hq.mapsTo.restrict
      A := Subtype.val ⁻¹' A
      B := Subtype.val ⁻¹' B
      splitting := hC.symm ▸ hq.isSplitting
      isManifold := hX'
      witness := hwit
      meets_boundary := hmeet
      injective := hinj
      isClosed_cusp := hcusp.isClosed.preimage continuous_subtype_val
      cusp_subset := hbdpre ▸ preimage_mono hcuspbd
      isClosed_sides := hsides.preimage continuous_subtype_val
      locallyConnectedSpace_sides := hsidesconn
      sides_subset := preimage_mono hsidescusp
      rim_frontier := rim_frontier
      locallyConnectedSpace_patterned := hpatconn
      rim_arc := rim_arc
      crossing := crossing
      outside_connected := outside_connected
      cusp_sides := cusp_sides
      noAnnulus := noAnnulus
      vertices_old_rim := vertices_old_rim
      strips := strips
      hyperbolic := hyperbolic
      isClosed_trace := hGc.preimage continuous_subtype_val
      trace_subset := hbdpre ▸ preimage_mono hGbd
      finite_vertices := hfinV G
      rim_subset := hrimpre.trans_subset (preimage_mono hrim)
      rim_branch := ?_
      cusp_eq := ?_
      sides_eq := ?_
      left_eq := fun α γ hα hγ hA hb => left_eq α γ hα hγ hA hb
      exists_triangulation := ⟨ι, hι, L, e', R, T', ?_, ?_, ?_, ?_, ?_, ?_,
        left_rule ι p L e' hpinj (hprange ▸ fun _ h => h.2) (fun s => (hfaces s).1) hsum R T'⟩
      vertices_subset := ?_
      vertices_old := ?_
      vertices_rim := ?_
      once := once
      span := span
      noProduct := noProduct }
  · rintro x hx -
    rw [hC] at hx ⊢
    refine fun z hz => connectedComponentIn_subset_of_full hK hq.isFullIn_surface hG
      (x := (x : E)) hx.1 ?_
    have hxmem := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨z, hz⟩)
    have himg' : Subtype.val '' ((complexMarking K cusp sides G left).3 \
        (complexMarking K cusp sides G left).4) ⊆ G \ {v | {v} ∈ K.faces} := by
      rintro _ ⟨w, ⟨hw, hwv⟩, rfl⟩
      exact ⟨hw, fun h => hwv ⟨hw, h⟩⟩
    exact (IsPreconnected.subset_connectedComponentIn
      (isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn)
      ⟨x, hxmem, rfl⟩ ((image_mono (connectedComponentIn_subset _ _)).trans himg'))
      ⟨z, hz, rfl⟩
  · ext y
    exact ⟨fun h => h.2, fun h => ⟨y.2, h⟩⟩
  · have hset : ∀ x : K.space, x ∈ C.surface ∩ (complexMarking K cusp sides G left).cusp →
        (Disjoint (connectedComponentIn (C.surface ∩ (complexMarking K cusp sides G left).cusp) x)
          (complexMarking K cusp sides G left).sides ↔
          Disjoint (connectedComponentIn (S ∩ cusp) (x : E)) sides) := by
      intro x hx
      rw [hC] at hx ⊢
      show Disjoint (connectedComponentIn (Subtype.val ⁻¹' (S ∩ cusp)) x)
        (Subtype.val ⁻¹' sides) ↔ _
      have hF : S ∩ cusp ⊆ K.space := inter_subset_left.trans hq.subset_space
      rw [connectedComponentIn_preimage_val hF hx]
      refine ⟨fun h => Set.disjoint_left.2 fun z hz hzs => ?_, fun h => h.preimage _⟩
      have hzU : z ∈ K.space := hF (connectedComponentIn_subset _ _ hz)
      have := Set.disjoint_left.1 h (show (⟨z, hzU⟩ : K.space) ∈ Subtype.val ⁻¹' _ from hz)
      exact this hzs
    ext y
    constructor
    · rintro ⟨-, h | ⟨h, hd⟩⟩
      · exact .inl h
      · have hm : (⟨q y, hq.mapsTo y.2⟩ : K.space) ∈
            C.surface ∩ (complexMarking K cusp sides G left).cusp := ⟨(heC _).2 h.1, h.2⟩
        exact .inr ⟨hm, (hset _ hm).2 hd⟩
    · rintro (h | ⟨h, hd⟩)
      · exact ⟨y.2, .inl h⟩
      · refine ⟨y.2, .inr ⟨⟨?_, h.2⟩, (hset _ h).1 hd⟩⟩
        exact (heC _).1 h.1
  · rintro s (hs | hs) <;> exact ⟨hs.1, hs.2.1⟩
  · refine Set.disjoint_left.2 fun s hR ⟨_, _, t, ht, heq⟩ => (hT t ht).2.2.2 ?_
    exact hbd.convexHull_subset (hT t ht).1 (heq ▸ hR.2.2)
  · rw [himg' R fun s hs => hs.1, hRimg, hrimpre]
  · have hd : (complexMarking K cusp sides G left).3 \ C.surface =
        (Subtype.val ⁻¹' (G \ S) : Set K.space) := by
      ext z
      exact and_congr_right fun _ => not_congr (heC z)
    show Subtype.val ⁻¹' cutTraces K' q S G T = _
    simp only [complexMarking] at hd ⊢
    rw [hd, cutTraces, preimage_union,
      Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      himg' T' fun s hs => hs.1, hTimg]
    congr 1
    · congr 2
      ext y
      exact ⟨fun h => ⟨⟨y, h.1⟩, h.2, rfl⟩, fun ⟨z, hz, hzy⟩ => hzy ▸ ⟨z.2, hz⟩⟩
    · ext y
      exact ⟨fun h => h.2, fun h => ⟨y.2, h⟩⟩
  · rintro _ ⟨y, ⟨⟨-, hv⟩, hAB⟩, rfl⟩
    have hyS : q y ∈ S := hq.isSplitting.preimage_eq.symm.subset hAB
    obtain ⟨i, hi⟩ : (q y : E) ∈ range p :=
      hprange.symm.subset ⟨hq.singleton_image_mem_faces hv, hyS⟩
    exact ⟨i, Subtype.ext ((hvert i).trans hi)⟩
  · intro s hs i hi
    have hv : p i ∈ {v | {v} ∈ K.faces ∧ v ∈ S} := hprange.subset (mem_range_self i)
    show ((e' (L.vertex i) : K.space) : E) ∈ {v | v ∈ G ∧ {v} ∈ K.faces}
    rw [show ((e' (L.vertex i) : K.space) : E) = p i from hvert i]
    exact ⟨hrim ⟨hv.2, hs.2.2 ⟨i, hi, rfl⟩⟩, hv.1⟩
  · rintro y ⟨hy, hv⟩
    by_cases hyS : q y ∈ S
    · exact .inr ((heC _).2 hyS)
    refine .inl ⟨?_, hq.singleton_image_mem_faces hv⟩
    rcases hy with hy | ⟨-, hy⟩
    · obtain ⟨c, -, -, hcG, -, hyc⟩ := closure_subset_faces hq hG hy
      exact hcG (mem_image_of_mem q hyc)
    · obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
      exact absurd ((hT t ht).2.2.1 hyt) hyS
  · rintro y ⟨⟨-, hv⟩, hy⟩
    exact ⟨hy, hq.singleton_mem_faces y.2 hv⟩
  · rintro y ⟨hy, hyr⟩
    exact ⟨hy, singleton_mem_faces_of_rim hbd hq hG hT hy (hrimpre.subset hyr)⟩

end Manifold3.Pattern
