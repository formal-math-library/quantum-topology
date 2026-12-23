/-
Tests for isotopy and homotopy of claspers with respect to a link.
-/
import Canon.Clasper.RelativeHomotopy
import Canon.Lemmas.Clasper.ShiftedEdges
import Canon.Lemmas.Clasper.CarriedOnto
import Canon.Lemmas.Clasper.PeriodicLinesIsotopy
import Canon.Lemmas.Clasper.HomotopyWitness
import Canon.Lemmas.Clasper.PushedEdge
import Canon.Lemmas.Clasper.HairpinEdge
import Canon.Lemmas.Clasper.HairpinInverse
import Canon.Lemmas.Clasper.FlattenedDisc
import Canon.Lemmas.Clasper.FoldedBand
import Canon.Lemmas.Clasper.FoldedHomotopy
import Canon.Lemmas.Clasper.FullTwistedEdge
import Canon.Lemmas.Clasper.PieceComponents
import Canon.Lemmas.Clasper.CrossingOrder
import Canon.Lemmas.Clasper.SlidingCrossing
import Canon.Lemmas.ComplementaryLemmas.Clasper.HalfTwistSign
import Canon.Clasper.ForestClasper.Sanity

/-!
# Tests for isotopy and homotopy of claspers with respect to a link

* Transverse crossings: the plane of height `0` crosses the vertical axis transversely, but not
  a curve that is tangent to it; diffeomorphisms preserve transverse crossings; a disk-leaf of a
  clasper for `γ` crosses `γ` transversely wherever it meets it, in points of its interior.
* Isotopy with respect to `γ` is an equivalence relation.
* Homotopy with respect to `γ`: homotopic claspers are simple, a clasper is homotopic to itself
  exactly when it is simple, and isotopic simple claspers are homotopic.  Homotopy is symmetric
  and transitive, so that it is an equivalence relation on the simple claspers.
* Isotopic or homotopic claspers have equally many leaves, disk-leaves, nodes and boxes
  together, and edges, and either both have a box or none has.
* Examples for the vertical lines over the integer multiples of `26/5` in `ℝ × ℂ`: a tree
  clasper is isotopic to its vertical translates, along which the lines are invariant, and
  homotopic to them if it is simple; the edge between two disk-leaves is neither isotopic nor
  homotopic to its translate by two periods to the side.
* Sliding a disk-leaf over a disk-leaf of another component: two simple strict forest claspers
  of degree `1`, an edge below and above a translate of itself, are homotopic by a homotopy
  during which a disk-leaf of one component passes through a disk-leaf of the other, on the line
  that crosses both, so that at one time the two meet the line in the same point; they are not
  isotopic.
* Passing an edge across `γ`: two simple strict edges for three vertical lines, whose bands pass
  the middle line on different sides, are homotopic by a homotopy that keeps the disk-leaves
  fixed and during which the band meets the middle line.
* The crossing points of two disk-leaves of one component: a family of maps of a simple strict
  edge for the vertical axis that satisfies all other conditions on a homotopy, but lets the
  two disk-leaves meet the axis in one point at some time, is not a homotopy; and no homotopy
  of this edge onto itself exchanges its two disk-leaves, since the two crossing points keep
  their order on the axis.
* The transverse crossing of a disk-leaf: a family of maps of the same edge that satisfies all
  other conditions on a homotopy, and during which each disk-leaf meets the axis in one point
  of its interior, but is tangent to the axis there at one time, is not a homotopy.
* Half-twists: the edge between two disk-leaves is not homotopic to the same two disk-leaves joined
  by a band with one half-twist, since a homotopy keeps the sides from which the lines cross the
  disk-leaves; it is homotopic to the edge with two half-twists.
* The diffeomorphism at the end of a homotopy: a family of maps of the edge between two
  disk-leaves that satisfies all other conditions on a homotopy onto itself, but ends at a map
  that folds the band, is not a homotopy.
* An example for a link: the edge for the link of two loops in the 3-sphere is isotopic and
  homotopic to itself.
* Further examples: the edge for the empty set and the edge with a disk-leaf crossed twice are
  isotopic to themselves but not homotopic to themselves; the simple Y-tree is not related to
  the clasper with the same surface whose disc is a box, which is related to itself.
-/

namespace Clasper

open Set
open ComplementaryLemmas.Clasper
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-! ### Transverse crossings -/

/-- In `ℝ × ℂ` the plane of height `0` crosses the vertical axis transversely at the origin. -/
theorem crossesTransverselyAt_plane_axis :
    CrossesTransverselyAt (I := 𝓘(ℝ, ℝ × ℂ)) {p : ℝ × ℂ | p.1 = 0} {p | p.2 = 0} 0 := by
  refine ⟨id, contMDiffOn_id, injOn_id _, fun q _ => ?_, rfl, fun q _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  rw [mfderiv_id]
  exact Function.bijective_id

omit [IsManifold I 1 M] in
/-- A point at which a set crosses `γ` transversely lies on the set and on `γ`. -/
theorem CrossesTransverselyAt.mem_inter {S γ : Set M} {p : M}
    (h : CrossesTransverselyAt (I := I) S γ p) : p ∈ S ∩ γ := by
  obtain ⟨κ, -, -, -, rfl, h⟩ := h
  have h0 : (0 : ℝ × ℂ) ∈ Metric.ball (0 : ℝ × ℂ) 1 := Metric.mem_ball_self one_pos
  exact ⟨(h 0 h0).1.2 rfl, (h 0 h0).2.2 rfl⟩

omit [IsManifold I 1 M] in
/-- Transverse crossings are preserved by diffeomorphisms: if `S` crosses `γ` transversely at
`p`, then the image of `S` crosses the image of `γ` transversely at the image of `p`. -/
theorem CrossesTransverselyAt.image {S γ : Set M} {p : M}
    (h : CrossesTransverselyAt (I := I) S γ p) (ψ : M ≃ₘ⟮I, I⟯ M) :
    CrossesTransverselyAt (I := I) (ψ '' S) (ψ '' γ) (ψ p) := by
  obtain ⟨κ, hκ, hinj, hbij, rfl, hκS⟩ := h
  have hψi : Function.Injective (ψ : M → M) := ψ.injective
  refine ⟨ψ ∘ κ, ψ.contMDiff.comp_contMDiffOn hκ, hψi.comp_injOn hinj, fun q hq => ?_,
    rfl, fun q hq => ⟨?_, ?_⟩⟩
  · have hκd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I κ q :=
      (hκ.contMDiffAt (Metric.isOpen_ball.mem_nhds hq)).mdifferentiableAt (by simp)
    have hψd : MDifferentiableAt I I ψ (κ q) :=
      ψ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    rw [mfderiv_comp q hψd hκd, ContinuousLinearMap.coe_comp]
    exact (ψ.mfderivToContinuousLinearEquiv (by simp) (κ q)).bijective.comp (hbij q hq)
  · rw [Function.comp_apply, hψi.mem_set_image]
    exact (hκS q hq).1
  · rw [Function.comp_apply, hψi.mem_set_image]
    exact (hκS q hq).2

/-- In `ℝ × ℂ` the plane of height `0` does not cross transversely the curve of the points
`(x ^ 3, x)`, for real `x`, which meets it in the origin only but is tangent to it there. -/
theorem not_crossesTransverselyAt_tangent :
    ¬ CrossesTransverselyAt (I := 𝓘(ℝ, ℝ × ℂ)) {p : ℝ × ℂ | p.1 = 0}
      {p | p.2.im = 0 ∧ p.1 = p.2.re ^ 3} 0 := by
  rintro ⟨κ, hκ, -, hbij, h0, hS⟩
  have hball : Metric.ball (0 : ℝ × ℂ) 1 ∈ 𝓝 (0 : ℝ × ℂ) := Metric.ball_mem_nhds 0 one_pos
  have hL : HasFDerivAt κ (fderiv ℝ κ 0) 0 :=
    (((hκ.contMDiffAt hball).mdifferentiableAt (by simp)).differentiableAt).hasFDerivAt
  have hbij0 := hbij 0 (Metric.mem_ball_self one_pos)
  rw [mfderiv_eq_fderiv] at hbij0
  generalize fderiv ℝ κ 0 = L at hL hbij0
  -- the curves through the origin in the directions of the plane and of the axis
  have hcurve : ∀ v : ℝ × ℂ, HasDerivAt (fun s : ℝ => κ (s • v)) (L v) 0 ∧
      ∀ᶠ s : ℝ in 𝓝 0, s • v ∈ Metric.ball (0 : ℝ × ℂ) 1 := by
    intro v
    have h1 : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have h2 : HasFDerivAt κ L ((0 : ℝ) • v) := by rwa [zero_smul]
    refine ⟨h2.comp_hasDerivAt (0 : ℝ) h1, ?_⟩
    have hc : ContinuousAt (fun s : ℝ => s • v) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    exact hc.preimage_mem_nhds (by simpa using hball)
  have hplane : ∀ w : ℂ, (L (0, w)).1 = 0 := by
    intro w
    obtain ⟨hc, hev⟩ := hcurve (0, w)
    have h1 : HasDerivAt (fun s : ℝ => (κ (s • ((0 : ℝ), w))).1) (L (0, w)).1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
    have h2 : HasDerivAt (fun s : ℝ => (κ (s • ((0 : ℝ), w))).1) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with s hs
      exact (hS _ hs).1.2 (by simp)
    exact h1.unique h2
  have haxis : (L (1, 0)).1 = 0 := by
    obtain ⟨hc, hev⟩ := hcurve (1, 0)
    have h1 : HasDerivAt (fun s : ℝ => (κ (s • ((1 : ℝ), (0 : ℂ)))).1) (L (1, 0)).1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
    have h2 : HasDerivAt (fun s : ℝ => (κ (s • ((1 : ℝ), (0 : ℂ)))).2.re) (L (1, 0)).2.re 0 :=
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
    have h3 := h2.pow 3
    have h4 : HasDerivAt (fun s : ℝ => (κ (s • ((1 : ℝ), (0 : ℂ)))).1) 0 0 := by
      have e : ((3 : ℕ) : ℝ) * (κ ((0 : ℝ) • ((1 : ℝ), (0 : ℂ)))).2.re ^ (3 - 1) *
          (L (1, 0)).2.re = 0 := by
        rw [zero_smul, h0]
        simp
      rw [e] at h3
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [hev] with s hs
      exact ((hS _ hs).2.2 (by simp)).2
    exact h1.unique h4
  obtain ⟨v, hv⟩ := hbij0.2 ((1 : ℝ), (0 : ℂ))
  have hv' : v = v.1 • ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), v.2) := by
    refine Prod.ext ?_ ?_ <;> simp
  have h5 : (L v).1 = 0 := by
    rw [hv', map_add, map_smul]
    show v.1 * (L (1, 0)).1 + (L (0, v.2)).1 = 0
    rw [haxis, hplane]
    simp
  have h6 : (L v).1 = 1 := by
    have := congrArg Prod.fst hv
    exact this
  rw [h5] at h6
  exact zero_ne_one h6

namespace BoxedClasper

/-! ### The two relations -/

/-- For the flag `true` the relation is isotopy with respect to `γ`: a smooth family of
diffeomorphisms `ψ t` of the manifold, the identity at time `0`, each mapping `γ` onto itself,
whose member at time `1` carries the first clasper onto the second. -/
theorem isDeformationRel_true_iff (G G' : BoxedClasper o γ) :
    G.IsDeformationRel true G' ↔ ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl I M ∞ ∧ (∀ t, ψ t '' γ = γ) ∧ G.IsCarriedOnto G' (ψ 1) :=
  Iff.rfl

/-- For the flag `false` the relation is homotopy with respect to `γ`. -/
theorem isDeformationRel_false_iff (G G' : BoxedClasper o γ) :
    G.IsDeformationRel false G' ↔ G.IsHomotopicRel G' :=
  Iff.rfl

/-- For claspers without boxes, isotopy with respect to `γ` is isotopy of graph claspers: the
member at time `1` of an isotopy of the manifold that keeps `γ` invariant carries the leaves
onto the leaves, the disk-leaves onto the disk-leaves, the nodes onto the nodes and the edges
onto the edges. -/
theorem isDeformationRel_true_toBoxedClasper_iff (G G' : GraphClasper o γ) :
    G.toBoxedClasper.IsDeformationRel true G'.toBoxedClasper ↔ ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl I M ∞ ∧ (∀ t, ψ t '' γ = γ) ∧
      Set.image (ψ 1) '' range G.leaf = range G'.leaf ∧
      Set.image (ψ 1) '' range G.diskLeaf = range G'.diskLeaf ∧
      Set.image (ψ 1) '' range G.node = range G'.node ∧
      Set.image (ψ 1) '' range G.edge = range G'.edge := by
  constructor
  · rintro ⟨ψ, h1, h2, h3, hl, hd, hn, he, -⟩
    refine ⟨ψ, h1, h2, h3, hl, hd, ?_, he⟩
    have hn' : Set.image (ψ 1) '' (G.node '' (∅ : Set (Fin G.numNodes))ᶜ) =
        G'.node '' (∅ : Set (Fin G'.numNodes))ᶜ := hn
    rwa [compl_empty, compl_empty, image_univ, image_univ] at hn'
  · rintro ⟨ψ, h1, h2, h3, hl, hd, hn, he⟩
    exact ⟨ψ, h1, h2, h3, isCarriedOnto_toBoxedClasper hl hd hn he⟩

/-! ### Disk-leaves and `γ` -/

/-- A disk-leaf of a clasper for `γ` crosses `γ` transversely at every point in which it meets
`γ`. -/
theorem crossesTransverselyAt_diskLeaf (G : BoxedClasper o γ) (d : Fin G.numDiskLeaves) {x : M}
    (hx : x ∈ G.diskLeaf d ∩ γ) : CrossesTransverselyAt (I := I) (G.diskLeaf d) γ x :=
  G.toGraphClasper.exists_crossing_coordinates d hx

/-- The interior of a disk-leaf is a part of the disk-leaf. -/
theorem diskLeafInterior_subset (G : BoxedClasper o γ) (d : Fin G.numDiskLeaves) :
    G.diskLeafInterior d ⊆ G.diskLeaf d :=
  fun _ hx => hx.1

/-- The points in which a disk-leaf of a clasper for `γ` meets `γ` lie in its interior. -/
theorem inter_subset_diskLeafInterior (G : BoxedClasper o γ) (d : Fin G.numDiskLeaves) :
    G.diskLeaf d ∩ γ ⊆ G.diskLeafInterior d := fun _ hx =>
  ⟨hx.1, G.toGraphClasper.exists_openPartialHomeomorph_of_mem_inter d hx⟩

/-! ### Isotopy with respect to `γ` is an equivalence relation -/

/-- Every clasper is isotopic to itself. -/
theorem isDeformationRel_true_refl (G : BoxedClasper o γ) : G.IsDeformationRel true G :=
  IsIsotopicRel.refl G

/-- Isotopy with respect to `γ` is symmetric. -/
theorem isDeformationRel_true_symm {G G' : BoxedClasper o γ} (h : G.IsDeformationRel true G') :
    G'.IsDeformationRel true G :=
  IsIsotopicRel.symm h

/-- Isotopy with respect to `γ` is transitive. -/
theorem isDeformationRel_true_trans {G G' G'' : BoxedClasper o γ}
    (h : G.IsDeformationRel true G') (h' : G'.IsDeformationRel true G'') :
    G.IsDeformationRel true G'' :=
  IsIsotopicRel.trans h h'

/-! ### Homotopy with respect to `γ` -/

/-- Claspers that are homotopic with respect to `γ` are simple: each disk-leaf of either meets
`γ` in exactly one point. -/
theorem isSimple_of_isDeformationRel_false {G G' : BoxedClasper o γ}
    (h : G.IsDeformationRel false G') :
    G.toGraphClasper.IsSimple ∧ G'.toGraphClasper.IsSimple := by
  refine ⟨IsHomotopicRel.isSimple_left h, fun d' => ?_⟩
  obtain ⟨f, -, -, ⟨hc, -⟩, h3, -⟩ := h
  obtain ⟨d, hd⟩ := hc.exists_image_eq_diskLeaf d'
  obtain ⟨x, hx, hD⟩ := h3 1 ⟨zero_le_one, le_refl _⟩ d
  exact ⟨_, hd ▸ hD.image_inter hx.1⟩

/-- A clasper is homotopic to itself with respect to `γ` exactly when it is simple: the
homotopy that does not move has to satisfy the conditions on the disk-leaves. -/
theorem isDeformationRel_false_self_iff (G : BoxedClasper o γ) :
    G.IsDeformationRel false G ↔ G.toGraphClasper.IsSimple := by
  refine ⟨fun h => (isSimple_of_isDeformationRel_false h).1, fun h => ?_⟩
  refine ⟨fun _ => id, contMDiff_snd.contMDiffOn, fun x _ => rfl,
    ⟨G.isCarriedOnto_id, id, contMDiffOn_id, fun x _ => rfl⟩, fun t _ d => ?_,
    fun t _ d d' hne _ => ?_⟩
  · obtain ⟨x, hx⟩ := h d
    have hxm : x ∈ G.diskLeaf d ∩ γ := by
      rw [hx]
      exact mem_singleton x
    refine ⟨x, G.inter_subset_diskLeafInterior d hxm,
      .of_leftInvOn (g := id) hxm.1 ?_ ?_ contMDiffOn_id fun y _ => rfl⟩
    · show id '' G.diskLeaf d ∩ γ = {x}
      rw [Set.image_id]
      exact hx
    · show CrossesTransverselyAt (I := I) (id '' G.diskLeaf d) γ x
      rw [Set.image_id]
      exact G.crossesTransverselyAt_diskLeaf d hxm
  · show Disjoint (id '' G.diskLeaf d ∩ γ) (id '' G.diskLeaf d' ∩ γ)
    rw [Set.image_id, Set.image_id]
    exact (G.toGraphClasper.disjoint_diskLeaf hne).mono inter_subset_left inter_subset_left

/-- Isotopic simple claspers are homotopic: an isotopy of the manifold that keeps `γ` invariant
restricts to a homotopy of the surface. -/
theorem isDeformationRel_false_of_true {G G' : BoxedClasper o γ}
    (h : G.IsDeformationRel true G') (hs : G.toGraphClasper.IsSimple) :
    G.IsDeformationRel false G' := by
  obtain ⟨ψ, hψ, h0, hγ, hc⟩ := h
  refine ⟨fun t => ψ t, hψ.contMDiffOn, fun x _ => by show ψ 0 x = x; rw [h0]; rfl,
    ⟨hc, (ψ 1).symm, (ψ 1).symm.contMDiff.contMDiffOn, fun x _ => (ψ 1).symm_apply_apply x⟩,
    fun t _ d => ?_, fun t _ d d' hne _ => ?_⟩
  · obtain ⟨x, hx⟩ := hs d
    have hxm : x ∈ G.diskLeaf d ∩ γ := by
      rw [hx]
      exact mem_singleton x
    have hi : Function.Injective (ψ t : M → M) := (ψ t).injective
    refine ⟨x, G.inter_subset_diskLeafInterior d hxm,
      .of_leftInvOn (g := (ψ t).symm) hxm.1 ?_ ?_ (ψ t).symm.contMDiff.contMDiffOn
        fun y _ => (ψ t).symm_apply_apply y⟩
    · have e : ψ t '' G.diskLeaf d ∩ γ = ψ t '' (G.diskLeaf d ∩ γ) := by
        rw [Set.image_inter hi, hγ t]
      rw [e, hx, Set.image_singleton]
    · have := (G.crossesTransverselyAt_diskLeaf d hxm).image (ψ t)
      rwa [hγ t] at this
  · have hi : Function.Injective (ψ t : M → M) := (ψ t).injective
    exact ((Set.disjoint_image_iff hi).2 (G.toGraphClasper.disjoint_diskLeaf hne)).mono
      inter_subset_left inter_subset_left

/-! ### Homotopy with respect to `γ` is symmetric and transitive -/

/-- A homeomorphism of a disk-leaf onto another one, given by a continuous map with a continuous
inverse, maps the interior of the first into the interior of the second. -/
theorem mem_diskLeafInterior_image {G G' : BoxedClasper o γ} {d : Fin G.numDiskLeaves}
    {d' : Fin G'.numDiskLeaves} {φ ψ : M → M} (hφ : ContinuousOn φ (G.diskLeaf d))
    (hψ : ContinuousOn ψ (G'.diskLeaf d')) (himg : φ '' G.diskLeaf d = G'.diskLeaf d')
    (hψφ : ∀ x ∈ G.diskLeaf d, ψ (φ x) = x) {x : M} (hx : x ∈ G.diskLeafInterior d) :
    φ x ∈ G'.diskLeafInterior d' := by
  obtain ⟨hxD, e, he⟩ := hx
  have hφmem : ∀ y : G.diskLeaf d, φ y ∈ G'.diskLeaf d' := fun y =>
    himg ▸ mem_image_of_mem φ y.2
  have hpre : ∀ y' : G'.diskLeaf d', ∃ y ∈ G.diskLeaf d, φ y = y' := fun y' =>
    (Set.ext_iff.1 himg y').2 y'.2
  have hψmem : ∀ y' : G'.diskLeaf d', ψ y' ∈ G.diskLeaf d := by
    intro y'
    obtain ⟨y, hy, hyy'⟩ := hpre y'
    rw [← hyy', hψφ y hy]
    exact hy
  let Φ : G.diskLeaf d ≃ₜ G'.diskLeaf d' :=
    { toFun := fun y => ⟨φ y, hφmem y⟩
      invFun := fun y' => ⟨ψ y', hψmem y'⟩
      left_inv := fun y => Subtype.ext (hψφ y y.2)
      right_inv := fun y' => Subtype.ext (by
        obtain ⟨y, hy, hyy'⟩ := hpre y'
        show φ (ψ y') = y'
        rw [← hyy', hψφ y hy])
      continuous_toFun := hφ.domRestrict.subtype_mk _
      continuous_invFun := hψ.domRestrict.subtype_mk _ }
  refine ⟨hφmem ⟨x, hxD⟩, Φ.symm.toOpenPartialHomeomorph.trans e, ?_⟩
  have h1 : Φ.symm ⟨φ x, hφmem ⟨x, hxD⟩⟩ = ⟨x, hxD⟩ := Φ.symm_apply_apply ⟨x, hxD⟩
  simp [h1, he]

/-- A continuous map of the surface of `G` into the surface of `G'` takes two sets that lie in
one component of the first surface to two sets that lie in one component of the second. -/
theorem exists_image_subset_connectedComponentIn {G G' : BoxedClasper o γ} {φ : M → M}
    (hφ : ContinuousOn φ G.carrier) (hmaps : ∀ x ∈ G.carrier, φ x ∈ G'.carrier) {A B : Set M}
    (hA : A.Nonempty) (h : ∃ x, A ∪ B ⊆ connectedComponentIn G.carrier x) :
    ∃ x', φ '' A ∪ φ '' B ⊆ connectedComponentIn G'.carrier x' := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨a, ha⟩ := hA
  have hsub := connectedComponentIn_subset G.carrier x
  have hxC : x ∈ G.carrier := by
    by_contra hne
    rw [connectedComponentIn_eq_empty hne] at hx
    exact hx (Or.inl ha)
  refine ⟨φ x, ?_⟩
  rw [← Set.image_union]
  refine (Set.image_mono hx).trans ?_
  exact (isPreconnected_connectedComponentIn.image φ (hφ.mono hsub)).subset_connectedComponentIn
    (mem_image_of_mem φ (mem_connectedComponentIn hxC))
    (Set.image_subset_iff.2 fun y hy => hmaps y (hsub hy))


/-- Homotopy with respect to `γ` is symmetric: the homotopy run backwards, read on the surface of
the second clasper through the diffeomorphism of the surfaces at time `1`. -/
theorem isDeformationRel_false_symm {G G' : BoxedClasper o γ}
    (h : G.IsDeformationRel false G') : G'.IsDeformationRel false G := by
  obtain ⟨f, hf, h0, ⟨hc, g, hg, hgf⟩, h3, h4⟩ := h
  have hback : ∀ x ∈ G'.carrier, g x ∈ G.carrier ∧ f 1 (g x) = x := fun x hx =>
    hc.apply_mem_carrier hgf hx
  have hf1 : ContMDiffOn I I ∞ (f 1) G.carrier := by
    have h1 : ContMDiffOn I (𝓘(ℝ, ℝ).prod I) ∞ (fun x : M => ((1 : ℝ), x)) G.carrier :=
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    exact hf.comp h1 fun x hx => ⟨⟨zero_le_one, le_refl _⟩, hx⟩
  have hgD : ∀ d' d, f 1 '' G.diskLeaf d = G'.diskLeaf d' → g '' G'.diskLeaf d' = G.diskLeaf d := by
    intro d' d hd
    rw [← hd, Set.image_image]
    conv_rhs => rw [← Set.image_id (G.diskLeaf d)]
    exact Set.image_congr fun y hy => hgf y (G.toGraphClasper.diskLeaf_subset_carrier d hy)
  have himg : ∀ t d' d, f 1 '' G.diskLeaf d = G'.diskLeaf d' →
      (fun x => f (1 - t) (g x)) '' G'.diskLeaf d' = f (1 - t) '' G.diskLeaf d := by
    intro t d' d hd
    rw [← hgD d' d hd, Set.image_image]
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - t ∈ Set.Icc (0 : ℝ) 1 := fun t ht =>
    ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  refine ⟨fun t x => f (1 - t) (g x), ?_, fun x hx => ?_, ⟨?_, f 1, hf1, fun x hx => ?_⟩,
    fun t ht d' => ?_, fun t ht d₁' d₂' hne hcomp => ?_⟩
  · have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × M => (1 - p.1, g p.2)) (Set.Icc (0 : ℝ) 1 ×ˢ G'.carrier) := by
      refine ContMDiffOn.prodMk ?_ ?_
      · exact (contMDiff_const.sub contMDiff_fst).contMDiffOn
      · exact hg.comp contMDiff_snd.contMDiffOn fun p hp => hp.2
    exact hf.comp h1 fun p hp => ⟨hmem _ hp.1, (hback _ hp.2).1⟩
  · show f (1 - 0) (g x) = x
    rw [sub_zero]
    exact (hback x hx).2
  · refine (hc.symm hgf).congr fun x hx => ?_
    show g x = f (1 - 1) (g x)
    rw [sub_self, h0 _ (hback x hx).1]
  · show f 1 (f (1 - 1) (g x)) = x
    rw [sub_self, h0 _ (hback x hx).1]
    exact (hback x hx).2
  · obtain ⟨d, hd⟩ := hc.exists_image_eq_diskLeaf d'
    obtain ⟨x, hx, hx1⟩ := h3 (1 - t) (hmem t ht) d
    have hD := G.toGraphClasper.diskLeaf_subset_carrier d
    have hD' := G'.toGraphClasper.diskLeaf_subset_carrier d'
    exact ⟨f 1 x, mem_diskLeafInterior_image (hf1.continuousOn.mono hD) (hg.continuousOn.mono hD')
        hd (fun y hy => hgf y (hD hy)) hx,
      hx1.comp hx.1 (hg.continuousOn.mono hD') (hgD d' d hd) (hf1.mono hD)
        fun y hy => (hback y (hD' hy)).2⟩
  · obtain ⟨d₁, hd₁⟩ := hc.exists_image_eq_diskLeaf d₁'
    obtain ⟨d₂, hd₂⟩ := hc.exists_image_eq_diskLeaf d₂'
    have hne' : d₁ ≠ d₂ := by
      rintro rfl
      exact hne (G'.toGraphClasper.injective_diskLeaf (hd₁.symm.trans hd₂))
    have hcomp' : ∃ x, G.diskLeaf d₁ ∪ G.diskLeaf d₂ ⊆ connectedComponentIn G.carrier x := by
      have := exists_image_subset_connectedComponentIn (G := G') (G' := G) hg.continuousOn
        (fun x hx => (hback x hx).1) (G'.toGraphClasper.diskLeaf_nonempty d₁') hcomp
      rwa [hgD d₁' d₁ hd₁, hgD d₂' d₂ hd₂] at this
    show Disjoint ((fun x => f (1 - t) (g x)) '' G'.diskLeaf d₁' ∩ γ)
      ((fun x => f (1 - t) (g x)) '' G'.diskLeaf d₂' ∩ γ)
    rw [himg t d₁' d₁ hd₁, himg t d₂' d₂ hd₂]
    exact h4 (1 - t) (hmem t ht) d₁ d₂ hne' hcomp'


/-- Homotopy with respect to `γ` is transitive: run the first homotopy and then the second one,
read through the first at time `1`, each reparametrised so as to stand still near the middle. -/
theorem isDeformationRel_false_trans {G G' G'' : BoxedClasper o γ}
    (h : G.IsDeformationRel false G') (h' : G'.IsDeformationRel false G'') :
    G.IsDeformationRel false G'' := by
  obtain ⟨f, hf, h0, ⟨hc, g, hg, hgf⟩, h3, h4⟩ := h
  obtain ⟨f', hf', h0', ⟨hc', g', hg', hgf'⟩, h3', h4'⟩ := h'
  have hmaps : ∀ x ∈ G.carrier, f 1 x ∈ G'.carrier := fun x hx =>
    hc.image_carrier ▸ mem_image_of_mem (f 1) hx
  have hf1 : ContMDiffOn I I ∞ (f 1) G.carrier := by
    have h1 : ContMDiffOn I (𝓘(ℝ, ℝ).prod I) ∞ (fun x : M => ((1 : ℝ), x)) G.carrier :=
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    exact hf.comp h1 fun x hx => ⟨⟨zero_le_one, le_refl _⟩, hx⟩
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσmem : ∀ s, σ s ∈ Set.Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hA : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => f (σ (3 * p.1)) p.2)
      (Set.univ ×ˢ G.carrier) := by
    have hσ3 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => σ (3 * t)) :=
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).contMDiff
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × M => (σ (3 * p.1), p.2)) (Set.univ ×ˢ G.carrier) :=
      ((hσ3.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
    exact hf.comp h1 fun p hp => ⟨hσmem _, hp.2⟩
  have hB : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => f' (σ (3 * p.1 - 2)) (f 1 p.2)) (Set.univ ×ˢ G.carrier) := by
    have hσ3 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => σ (3 * t - 2)) :=
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × M => (σ (3 * p.1 - 2), f 1 p.2)) (Set.univ ×ˢ G.carrier) :=
      ContMDiffOn.prodMk (hσ3.comp contMDiff_fst).contMDiffOn
        (hf1.comp contMDiff_snd.contMDiffOn fun p hp => hp.2)
    exact hf'.comp h1 fun p hp => ⟨hσmem _, hmaps _ hp.2⟩
  let F : ℝ → M → M := fun t x =>
    if t < 1 / 2 then f (σ (3 * t)) x else f' (σ (3 * t - 2)) (f 1 x)
  have hFlt : ∀ t : ℝ, t < 1 / 2 → F t = f (σ (3 * t)) := fun t ht =>
    funext fun x => if_pos ht
  have hFge : ∀ t : ℝ, 1 / 2 ≤ t → F t = fun x => f' (σ (3 * t - 2)) (f 1 x) := fun t ht =>
    funext fun x => if_neg (not_lt.2 ht)
  have hgD : ∀ d d', f 1 '' G.diskLeaf d = G'.diskLeaf d' → g '' G'.diskLeaf d' = G.diskLeaf d :=
    fun d d' hd => hd ▸ Set.LeftInvOn.image_image fun y hy =>
      hgf y (G.toGraphClasper.diskLeaf_subset_carrier d hy)
  have himg : ∀ (s : ℝ) d d', f 1 '' G.diskLeaf d = G'.diskLeaf d' →
      (fun x => f' s (f 1 x)) '' G.diskLeaf d = f' s '' G'.diskLeaf d' := by
    intro s d d' hd
    rw [← hd, Set.image_image]
  refine ⟨F, ?_, fun x hx => ?_, ⟨?_, g ∘ g', ?_, fun x hx => ?_⟩, fun t ht d => ?_,
    fun t ht d₁ d₂ hne hcomp => ?_⟩
  · intro p hp
    rcases lt_or_ge p.1 (1 / 2) with hlt | hge
    · have hAp := (hA p ⟨mem_univ _, hp.2⟩).mono
        (Set.prod_mono (subset_univ (Set.Icc (0 : ℝ) 1)) (subset_refl G.carrier))
      refine hAp.congr_of_eventuallyEq ?_ ?_
      · have : {q : ℝ × M | q.1 < 1 / 2} ∈ 𝓝 p :=
          (isOpen_lt continuous_fst continuous_const).mem_nhds hlt
        filter_upwards [mem_nhdsWithin_of_mem_nhds this] with q hq
        exact if_pos hq
      · exact if_pos hlt
    · have hBp := (hB p ⟨mem_univ _, hp.2⟩).mono
        (Set.prod_mono (subset_univ (Set.Icc (0 : ℝ) 1)) (subset_refl G.carrier))
      refine hBp.congr_of_eventuallyEq ?_ ?_
      · have : {q : ℝ × M | 1 / 3 < q.1} ∈ 𝓝 p :=
          (isOpen_lt continuous_const continuous_fst).mem_nhds
            (show (1 : ℝ) / 3 < p.1 by linarith)
        filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with q hq hqS
        show (if q.1 < 1 / 2 then f (σ (3 * q.1)) q.2 else f' (σ (3 * q.1 - 2)) (f 1 q.2)) =
          f' (σ (3 * q.1 - 2)) (f 1 q.2)
        have hq' : (1 : ℝ) / 3 < q.1 := hq
        split_ifs with hq2
        · have e1 : σ (3 * q.1) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
          have e0 : σ (3 * q.1 - 2) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
          rw [e1, e0, h0' _ (hmaps _ hqS.2)]
        · rfl
      · exact if_neg (not_lt.2 hge)
  · have e0 : σ (3 * 0) = 0 := by
      rw [mul_zero]
      exact Real.smoothTransition.zero
    rw [hFlt 0 (by norm_num), e0]
    exact h0 x hx
  · refine (hc.comp hc').congr fun x hx => ?_
    have e1 : σ (3 * 1 - 2) = 1 := by
      rw [show (3 : ℝ) * 1 - 2 = 1 by norm_num]
      exact Real.smoothTransition.one
    rw [hFge 1 (by norm_num), e1]
    rfl
  · exact hg.comp hg' fun x hx => (hc'.apply_mem_carrier hgf' hx).1
  · have e1 : σ (3 * 1 - 2) = 1 := by
      rw [show (3 : ℝ) * 1 - 2 = 1 by norm_num]
      exact Real.smoothTransition.one
    rw [hFge 1 (by norm_num), e1]
    show g (g' (f' 1 (f 1 x))) = x
    rw [hgf' _ (hmaps x hx), hgf x hx]
  · rcases lt_or_ge t (1 / 2) with hlt | hge
    · rw [hFlt t hlt]
      exact h3 (σ (3 * t)) (hσmem _) d
    · obtain ⟨d', hd'⟩ := hc.exists_diskLeaf_eq d
      obtain ⟨x', hx', hx1⟩ := h3' (σ (3 * t - 2)) (hσmem _) d'
      have hD := G.toGraphClasper.diskLeaf_subset_carrier d
      have hD' := G'.toGraphClasper.diskLeaf_subset_carrier d'
      rw [hFge t hge]
      exact ⟨g x', mem_diskLeafInterior_image (hg.continuousOn.mono hD')
          (hf1.continuousOn.mono hD) (hgD d d' hd')
          (fun y hy => (hc.apply_mem_carrier hgf (hD' hy)).2) hx',
        hx1.comp hx'.1 (hf1.continuousOn.mono hD) hd' (hg.mono hD') fun y hy => hgf y (hD hy)⟩
  · rcases lt_or_ge t (1 / 2) with hlt | hge
    · rw [hFlt t hlt]
      exact h4 (σ (3 * t)) (hσmem _) d₁ d₂ hne hcomp
    · obtain ⟨d₁', hd₁⟩ := hc.exists_diskLeaf_eq d₁
      obtain ⟨d₂', hd₂⟩ := hc.exists_diskLeaf_eq d₂
      have hne' : d₁' ≠ d₂' := by
        rintro rfl
        exact hne (G.toGraphClasper.injective_diskLeaf
          ((hgD d₁ d₁' hd₁).symm.trans (hgD d₂ d₁' hd₂)))
      have hcomp' : ∃ x, G'.diskLeaf d₁' ∪ G'.diskLeaf d₂' ⊆
          connectedComponentIn G'.carrier x := by
        have := exists_image_subset_connectedComponentIn (G := G) (G' := G') hf1.continuousOn
          hmaps (G.toGraphClasper.diskLeaf_nonempty d₁) hcomp
        rwa [hd₁, hd₂] at this
      rw [hFge t hge, himg _ d₁ d₁' hd₁, himg _ d₂ d₂' hd₂]
      exact h4' (σ (3 * t - 2)) (hσmem _) d₁' d₂' hne' hcomp'

/-! ### What the two relations preserve -/

/-- Claspers that are isotopic or homotopic with respect to `γ` are related by a map that
carries the first onto the second and is injective on its surface. -/
theorem exists_isCarriedOnto_of_isDeformationRel {b : Bool} {G G' : BoxedClasper o γ}
    (h : G.IsDeformationRel b G') : ∃ f : M → M, G.IsCarriedOnto G' f ∧ InjOn f G.carrier := by
  cases b
  · obtain ⟨f, -, -, ⟨hc, g, -, hg⟩, -⟩ := h
    exact ⟨f 1, hc, (show Set.LeftInvOn g (f 1) G.carrier from hg).injOn⟩
  · obtain ⟨ψ, -, -, -, hc⟩ := h
    exact ⟨ψ 1, hc, (ψ 1).injective.injOn⟩

/-- A map that carries `G` onto `G'` maps the discs with three ends of `G`, nodes and boxes
together, onto those of `G'`. -/
theorem IsCarriedOnto.image_range_node {G G' : BoxedClasper o γ} {f : M → M}
    (h : G.IsCarriedOnto G' f) : Set.image f '' Set.range G.node = Set.range G'.node := by
  obtain ⟨-, -, h3, -, h5⟩ := h
  have e : ∀ G : BoxedClasper o γ, Set.range G.node = G.node '' G.boxesᶜ ∪
      Prod.fst '' Set.range fun v : G.boxes => (G.node v, G.outputEnd v) := by
    intro G
    ext A
    constructor
    · rintro ⟨v, rfl⟩
      by_cases hv : v ∈ G.boxes
      · exact Or.inr ⟨_, ⟨⟨v, hv⟩, rfl⟩, rfl⟩
      · exact Or.inl ⟨v, hv, rfl⟩
    · rintro (⟨v, -, rfl⟩ | ⟨_, ⟨v, rfl⟩, rfl⟩)
      · exact ⟨v, rfl⟩
      · exact ⟨v, rfl⟩
  rw [e G, e G', Set.image_union, h3, ← h5]
  congr 1
  rw [Set.image_image, Set.image_image]
  rfl

/-- A family of `n` different sets and a family of `n'` different sets, the second consisting
of the images of the members of the first under a map that is injective on a set containing
them, have equally many members. -/
theorem eq_of_image_range_eq {α : Type*} {n n' : ℕ} {p : Fin n → Set α} {p' : Fin n' → Set α}
    {f : α → α} {K : Set α} (hf : InjOn f K) (hp : Function.Injective p)
    (hp' : Function.Injective p') (hK : ∀ i, p i ⊆ K)
    (h : Set.image f '' Set.range p = Set.range p') : n = n' := by
  have hinj : InjOn (Set.image f) (Set.range p) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact (hf.image_eq_image_iff (hK i) (hK j)).1 hij
  have h1 := hinj.ncard_image
  rw [h, Set.ncard_range_of_injective hp', Set.ncard_range_of_injective hp, Nat.card_fin,
    Nat.card_fin] at h1
  exact h1.symm

/-- Claspers that are isotopic or homotopic with respect to `γ` have equally many leaves,
disk-leaves, edges, and nodes and boxes together. -/
theorem card_eq_of_isDeformationRel {b : Bool} {G G' : BoxedClasper o γ}
    (h : G.IsDeformationRel b G') :
    G.numLeaves = G'.numLeaves ∧ G.numDiskLeaves = G'.numDiskLeaves ∧
      G.numNodes = G'.numNodes ∧ G.numEdges = G'.numEdges := by
  obtain ⟨f, hc, hf⟩ := exists_isCarriedOnto_of_isDeformationRel h
  exact ⟨eq_of_image_range_eq hf G.toGraphClasper.injective_leaf G'.toGraphClasper.injective_leaf
      G.toGraphClasper.leaf_subset_carrier hc.1,
    eq_of_image_range_eq hf G.toGraphClasper.injective_diskLeaf
      G'.toGraphClasper.injective_diskLeaf G.toGraphClasper.diskLeaf_subset_carrier hc.2.1,
    eq_of_image_range_eq hf G.toGraphClasper.injective_node G'.toGraphClasper.injective_node
      G.toGraphClasper.node_subset_carrier hc.image_range_node,
    eq_of_image_range_eq hf G.toGraphClasper.injective_edge G'.toGraphClasper.injective_edge
      G.toGraphClasper.edge_subset_carrier hc.2.2.2.1⟩

/-- Of two claspers that are isotopic or homotopic with respect to `γ`, either both have a box
or none has. -/
theorem boxes_eq_empty_iff_of_isDeformationRel {b : Bool} {G G' : BoxedClasper o γ}
    (h : G.IsDeformationRel b G') : G.boxes = ∅ ↔ G'.boxes = ∅ := by
  obtain ⟨f, hc, -⟩ := exists_isCarriedOnto_of_isDeformationRel h
  have h5 := hc.2.2.2.2
  constructor
  · intro hG
    by_contra hG'
    obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.2 hG'
    have : (G'.node v, G'.outputEnd ⟨v, hv⟩) ∈
        Set.range fun v : G'.boxes => (G'.node v, G'.outputEnd v) := ⟨⟨v, hv⟩, rfl⟩
    rw [← h5] at this
    obtain ⟨_, ⟨w, -⟩, -⟩ := this
    exact Set.eq_empty_iff_forall_notMem.1 hG w.1 w.2
  · intro hG'
    by_contra hG
    obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.2 hG
    have : Prod.map (Set.image f) (Set.image f) (G.node v, G.outputEnd ⟨v, hv⟩) ∈
        Set.range fun v : G'.boxes => (G'.node v, G'.outputEnd v) := by
      rw [← h5]
      exact ⟨_, ⟨⟨v, hv⟩, rfl⟩, rfl⟩
    obtain ⟨w, -⟩ := this
    exact Set.eq_empty_iff_forall_notMem.1 hG' w.1 w.2

end BoxedClasper

/-! ### Examples in `ℝ × ℂ` -/

open BoxedClasper TreeClasper ForestClasper

/-- A tree clasper for the periodic lines is isotopic to each of its vertical translates: the
translations upwards form an isotopy which keeps the lines invariant. -/
theorem isDeformationRel_true_shift (T : TreeClasper stdOr periodicLines) (a : ℝ) :
    T.toBoxedClasper.IsDeformationRel true (T.shift a 0).toBoxedClasper := by
  refine ⟨shiftDiffeo (periodVec a 0), contMDiff_shiftDiffeo _, shiftDiffeo_zero _,
    shiftDiffeo_image_periodicLines a, ?_⟩
  rw [shiftDiffeo_one]
  exact T.toGraphClasper.carriedOnto_map (contMDiff_shiftMap _) (injective_shiftMap _)
    (preserves_shiftMap _) (shiftMap_mem_interior _) (shiftMap_mem_periodicLines a 0)

/-- The edge between two disk-leaves, for the periodic lines, is isotopic and homotopic to each
of its vertical translates. -/
theorem isDeformationRel_periodicEdge_shift (b : Bool) (a : ℝ) :
    periodicEdge.toBoxedClasper.IsDeformationRel b (periodicEdge.shift a 0).toBoxedClasper := by
  cases b
  · exact isDeformationRel_false_of_true (isDeformationRel_true_shift _ a)
      isSimple_periodicEdge.2
  · exact isDeformationRel_true_shift _ a

/-- The edge between two disk-leaves, for the periodic lines, is neither isotopic nor homotopic
to its translates by two periods to the side, whose disk-leaves are crossed by other lines:
during a homotopy the point in which a disk-leaf meets the lines cannot leave its line. -/
theorem not_isDeformationRel_periodicEdge_shift_two (b : Bool) (a : ℝ) :
    ¬ periodicEdge.toBoxedClasper.IsDeformationRel b
      (periodicEdge.shift a 2).toBoxedClasper := by
  suffices hh : ¬ periodicEdge.toBoxedClasper.IsDeformationRel false
      (periodicEdge.shift a 2).toBoxedClasper by
    cases b
    · exact hh
    · exact fun h => hh (isDeformationRel_false_of_true h isSimple_periodicEdge.2)
  rintro ⟨f, hf, h0, ⟨hc, -⟩, h3, -⟩
  have hD : periodicEdge.toBoxedClasper.diskLeaf (0 : Fin 2) = stdDisc := Set.image_id _
  have hsub : periodicEdge.toBoxedClasper.diskLeaf (0 : Fin 2) ⊆ periodicEdge.carrier :=
    periodicEdge.toGraphClasper.diskLeaf_subset_carrier (0 : Fin 2)
  have hcont : ContinuousOn (fun p : ℝ × (ℝ × ℂ) => f p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ periodicEdge.toBoxedClasper.diskLeaf (0 : Fin 2)) :=
    hf.continuousOn.mono (Set.prod_mono subset_rfl hsub)
  have hA : IsClosed {p : ℝ × ℂ | p.2 = 0} := isClosed_eq continuous_snd continuous_const
  have hB : IsClosed (periodicLines ∩ {p : ℝ × ℂ | 1 ≤ |p.2.re|}) :=
    isClosed_periodicLines.inter (isClosed_le continuous_const
      (continuous_abs.comp (Complex.continuous_re.comp continuous_snd)))
  have hdisj : Disjoint {p : ℝ × ℂ | p.2 = 0} (periodicLines ∩ {p : ℝ × ℂ | 1 ≤ |p.2.re|}) := by
    rw [Set.disjoint_left]
    rintro p (hp : p.2 = 0) ⟨-, hp' : 1 ≤ |p.2.re|⟩
    rw [hp] at hp'
    norm_num at hp'
  have hun : {p : ℝ × ℂ | p.2 = 0} ∪ (periodicLines ∩ {p : ℝ × ℂ | 1 ≤ |p.2.re|}) =
      periodicLines := by
    ext p
    constructor
    · rintro (hp | hp)
      · exact ⟨0, by rw [show p.2 = 0 from hp]; simp⟩
      · exact hp.1
    · rintro ⟨n, hn⟩
      by_cases h : n = 0
      · left
        show p.2 = 0
        rw [hn, h]
        simp
      · right
        refine ⟨⟨n, hn⟩, ?_⟩
        show 1 ≤ |p.2.re|
        have h1 : p.2.re = 26 / 5 * n := by
          rw [hn]
          simp
        have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h
        rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 26 / 5)]
        linarith
  have h00 : ((0 : ℝ), (0 : ℂ)) ∈ periodicEdge.toBoxedClasper.diskLeaf (0 : Fin 2) := by
    rw [hD]
    exact zero_mem_stdDisc
  obtain ⟨y, ⟨x, hxD, rfl⟩, hyA⟩ := exists_mem_of_forall_inter_eq_singleton
    (periodicEdge.toGraphClasper.isCompact_diskLeaf (0 : Fin 2)) hcont hA hB hdisj
    (fun t ht => by
      obtain ⟨x, hxD, hx⟩ := h3 t ht (0 : Fin 2)
      exact ⟨_, by rw [hun]; exact hx.image_inter hxD.1⟩)
    ⟨(0, 0), ⟨(0, 0), h00, h0 _ (hsub h00)⟩, rfl⟩
  obtain ⟨d', hd'⟩ := hc.exists_diskLeaf_eq (0 : Fin 2)
  have hmem : f 1 x ∈ (periodicEdge.shift a 2).toBoxedClasper.diskLeaf d' := by
    rw [← hd']
    exact mem_image_of_mem _ hxD
  obtain ⟨z, hz, hzx⟩ := hmem
  have h1 := (periodicEdge_carrier_subset
    (periodicEdge.toGraphClasper.diskLeaf_subset_carrier d' hz)).2
  have h2 : (f 1 x).2.re = z.2.re + 52 / 5 := by
    rw [← hzx]
    show (z.2 + (26 / 5 : ℂ) * ((2 : ℤ) : ℂ)).re = _
    simp
    norm_num
  have h3' : (f 1 x).2 = 0 := hyA
  rw [h3'] at h2
  simp at h2
  linarith

/-- The edge between two disk-leaves for the empty set is isotopic to itself. -/
theorem isDeformationRel_true_freeEdge :
    freeEdge.toBoxedClasper.IsDeformationRel true freeEdge.toBoxedClasper :=
  isDeformationRel_true_refl _

/-- The edge between two disk-leaves for the empty set is not homotopic to itself: its
disk-leaves do not meet the empty set in a point. -/
theorem not_isDeformationRel_false_freeEdge :
    ¬ freeEdge.toBoxedClasper.IsDeformationRel false freeEdge.toBoxedClasper := by
  intro h
  obtain ⟨x, hx⟩ := (isSimple_of_isDeformationRel_false h).1 (0 : Fin 2)
  have hx' : x ∈ freeEdge.toBoxedClasper.diskLeaf (0 : Fin 2) ∩ (∅ : Set (ℝ × ℂ)) := by
    rw [hx]
    exact mem_singleton x
  exact hx'.2

/-- The edge with a disk-leaf that two lines cross is isotopic to itself. -/
theorem isDeformationRel_true_doubleCrossedEdge :
    doubleCrossedEdge.toBoxedClasper.IsDeformationRel true doubleCrossedEdge.toBoxedClasper :=
  isDeformationRel_true_refl _

/-- The edge with a disk-leaf that two lines cross is not homotopic to itself: a disk-leaf has
to meet the lines in exactly one point. -/
theorem not_isDeformationRel_false_doubleCrossedEdge :
    ¬ doubleCrossedEdge.toBoxedClasper.IsDeformationRel false
      doubleCrossedEdge.toBoxedClasper := fun h =>
  not_isSimple_doubleCrossedEdge (isSimple_of_isDeformationRel_false h).1

/-- The simple Y-tree is neither isotopic nor homotopic to the clasper with the same surface
whose disc with three ends is a box: a map that respects the decompositions carries nodes onto
nodes and boxes onto boxes. -/
theorem not_isDeformationRel_brokenY_yBox (b : Bool) (k : Fin 3) :
    ¬ brokenY.toBoxedClasper.IsDeformationRel b
      (yBox _ raiseMap_notMem_brokenLines slotRot_stdFlip_mem_brokenLines k) := by
  intro h
  have h1 := (boxes_eq_empty_iff_of_isDeformationRel h).1 rfl
  rw [yBox_boxes] at h1
  exact Set.eq_empty_iff_forall_notMem.1 h1 (0 : Fin 1) (Set.mem_univ _)

/-- The simple Y-tree whose disc is a box is isotopic and homotopic to itself. -/
theorem isDeformationRel_yBox_self (b : Bool) (k : Fin 3) :
    (yBox _ raiseMap_notMem_brokenLines slotRot_stdFlip_mem_brokenLines k).IsDeformationRel b
      (yBox _ raiseMap_notMem_brokenLines slotRot_stdFlip_mem_brokenLines k) := by
  cases b
  · exact (isDeformationRel_false_self_iff _).2 isSimple_brokenY.2
  · exact isDeformationRel_true_refl _

/-! ### Sliding a component through another one -/

/-- If a map sends the members of two families of sets onto the members of two other families,
then it sends the members of the two families put together onto the members of the other two
put together. -/
theorem image_range_append {α : Type*} {m n : ℕ} {u u' : Fin m → Set α} {v v' : Fin n → Set α}
    {f : α → α} (hu : ∀ i, f '' u i = u' i) (hv : ∀ j, f '' v j = v' j) :
    Set.image f '' Set.range (Fin.append u v) = Set.range (Fin.append u' v') := by
  ext A
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    induction i using Fin.addCases with
    | left i => exact ⟨Fin.castAdd n i, by rw [Fin.append_left, Fin.append_left, hu]⟩
    | right j => exact ⟨Fin.natAdd m j, by rw [Fin.append_right, Fin.append_right, hv]⟩
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i =>
      exact ⟨_, ⟨Fin.castAdd n i, rfl⟩, by rw [Fin.append_left, Fin.append_left, hu]⟩
    | right j =>
      exact ⟨_, ⟨Fin.natAdd m j, rfl⟩, by rw [Fin.append_right, Fin.append_right, hv]⟩

/-- **Sliding a disk-leaf over a disk-leaf of another component.**  The maps that move the lower
component of the edge below a translate of itself upwards, through the other component, form a
homotopy with respect to the periodic lines onto the same edge above that translate.  At the time
`1/2` the second disk-leaf of the moving component passes through the first disk-leaf of the
other component, which the same line crosses: the two disk-leaves then meet the line in the same
point, and they lie in different components. -/
theorem isHomotopyRel_slideMap_edgeBelowEdge :
    edgeBelowEdge.toBoxedClasper.IsHomotopyRel edgeAboveEdge.toBoxedClasper slideMap := by
  have hcar : ∀ (a : ℝ) (ha : 2 ≤ |a - 3|) (x : ℝ × ℂ), x ∈ (slidEdges a ha).carrier →
      x.1 = a ∨ x.1 = 3 := by
    intro a ha x hx
    rw [carrier_slidEdges] at hx
    exact hx.imp fst_eq_of_mem_carrier_shift fst_eq_of_mem_carrier_shift
  have h0 : ∀ x ∈ edgeBelowEdge.carrier, x.1 = 0 ∨ x.1 = 3 := hcar 0 _
  have h6 : ∀ x ∈ edgeAboveEdge.carrier, x.1 = 6 ∨ x.1 = 3 := hcar 6 _
  -- the pieces of the first component lie at height `0`, those of the second at height `3`
  have hQ : ∀ {S : Set (ℝ × ℂ)}, S ⊆ periodicEdge.carrier → ∀ x ∈ S, x.1 = 0 := fun hS x hx =>
    (periodicEdge_carrier_subset (hS hx)).1
  have hP : ∀ {S : Set (ℝ × ℂ)}, S ⊆ (periodicEdge.shift 3 1).carrier → ∀ x ∈ S, 3 / 2 ≤ x.1 :=
    fun hS x hx => by
      rw [fst_eq_of_mem_carrier_shift (hS hx)]
      norm_num
  have hD1 : ∀ (t : ℝ) (i : Fin (periodicEdge.shift 0 0).numDiskLeaves),
      slideMap t '' (periodicEdge.shift 0 0).diskLeaf i =
      (periodicEdge.shift (6 * t) 0).diskLeaf i := fun t i =>
    slideMap_image_shift t (hQ (periodicEdge.toGraphClasper.diskLeaf_subset_carrier i))
  have hD2 : ∀ (t : ℝ) (j : Fin (periodicEdge.shift 3 1).numDiskLeaves),
      slideMap t '' (periodicEdge.shift 3 1).diskLeaf j =
      (periodicEdge.shift 3 1).diskLeaf j := fun t j =>
    slideMap_image_of_le t (hP ((periodicEdge.shift 3 1).toGraphClasper.diskLeaf_subset_carrier j))
  have hL : ∀ i : Fin (periodicEdge.shift 0 0).numDiskLeaves,
      edgeBelowEdge.toBoxedClasper.diskLeaf
        (Fin.castAdd (periodicEdge.shift 3 1).numDiskLeaves i) =
      (periodicEdge.shift 0 0).diskLeaf i := fun i => Fin.append_left _ _ i
  have hR : ∀ j : Fin (periodicEdge.shift 3 1).numDiskLeaves,
      edgeBelowEdge.toBoxedClasper.diskLeaf
        (Fin.natAdd (periodicEdge.shift 0 0).numDiskLeaves j) =
      (periodicEdge.shift 3 1).diskLeaf j := fun j => Fin.append_right _ _ j
  have hb : edgeBelowEdge.toBoxedClasper.boxes = ∅ := rfl
  have hb' : edgeAboveEdge.toBoxedClasper.boxes = ∅ := rfl
  refine ⟨fun p hp => (contMDiffAt_slideMap ?_).contMDiffWithinAt, fun x _ => ?_,
    ⟨⟨?_, ?_, ?_, ?_, ?_⟩, slideBack, fun x hx => (contMDiffAt_slideBack ?_).contMDiffWithinAt,
      fun x hx => ?_⟩, fun t _ d => ?_, fun t _ d d' hne hcomp => ?_⟩
  · rcases h0 _ hp.2 with h | h <;> rw [h] <;> norm_num
  · show (if x.1 < 3 / 2 then shiftDiffeo (periodVec 6 0) 0 x else x) = x
    split_ifs
    · rw [shiftDiffeo_apply, zero_smul, add_zero]
    · rfl
  · exact image_range_append (u := (periodicEdge.shift 0 0).leaf)
      (u' := (periodicEdge.shift 6 0).leaf) (v := (periodicEdge.shift 3 1).leaf)
      (v' := (periodicEdge.shift 3 1).leaf) (fun i => i.elim0) (fun j => j.elim0)
  · refine image_range_append (u := (periodicEdge.shift 0 0).diskLeaf)
      (u' := (periodicEdge.shift 6 0).diskLeaf) (v := (periodicEdge.shift 3 1).diskLeaf)
      (v' := (periodicEdge.shift 3 1).diskLeaf) (fun i => ?_) (fun j => hD2 1 j)
    have := hD1 1 i
    rwa [mul_one] at this
  · rw [hb, hb', Set.compl_empty, Set.compl_empty, Set.image_univ, Set.image_univ]
    exact image_range_append (u := (periodicEdge.shift 0 0).node)
      (u' := (periodicEdge.shift 6 0).node) (v := (periodicEdge.shift 3 1).node)
      (v' := (periodicEdge.shift 3 1).node) (fun i => i.elim0) (fun j => j.elim0)
  · refine image_range_append (u := (periodicEdge.shift 0 0).edge)
      (u' := (periodicEdge.shift 6 0).edge) (v := (periodicEdge.shift 3 1).edge)
      (v' := (periodicEdge.shift 3 1).edge) (fun e => ?_) (fun e =>
      slideMap_image_of_le 1 (hP ((periodicEdge.shift 3 1).toGraphClasper.edge_subset_carrier e)))
    have := slideMap_image_shift 1 (hQ (periodicEdge.toGraphClasper.edge_subset_carrier e))
    rwa [mul_one] at this
  · have h1 : IsEmpty edgeBelowEdge.toBoxedClasper.boxes := ⟨fun v => v.2⟩
    have h2 : IsEmpty edgeAboveEdge.toBoxedClasper.boxes := ⟨fun v => v.2⟩
    rw [Set.range_eq_empty, Set.range_eq_empty, Set.image_empty]
  · rcases h6 _ hx with h | h <;> rw [h] <;> norm_num
  · show slideBack (if x.1 < 3 / 2 then shiftDiffeo (periodVec 6 0) 1 x else x) = x
    rcases h0 _ hx with h | h
    · rw [if_pos (by rw [h]; norm_num), shiftDiffeo_apply, one_smul]
      have h1 : ¬ (x + periodVec 6 0).1 < 9 / 2 := by
        show ¬ x.1 + 6 < 9 / 2
        rw [h]
        norm_num
      show (if (x + periodVec 6 0).1 < 9 / 2 then _ else
        x + periodVec 6 0 + -(periodVec 6 0)) = x
      rw [if_neg h1, add_neg_cancel_right]
    · rw [if_neg (by rw [h]; norm_num)]
      show (if x.1 < 9 / 2 then x else _) = x
      rw [if_pos (by rw [h]; norm_num)]
  · induction d using Fin.addCases with
    | left i =>
      obtain ⟨x₀, hx₀⟩ := isSimple_periodicEdge.2 i
      have hx₀m : x₀ ∈ periodicEdge.diskLeaf i := by
        have : x₀ ∈ periodicEdge.diskLeaf i ∩ periodicLines := by
          rw [hx₀]
          exact mem_singleton x₀
        exact this.1
      have hi0 : (periodicEdge.shift 0 0).diskLeaf i ∩ periodicLines =
          {shiftMap (periodVec 0 0) x₀} := by
        rw [periodicEdge.diskLeaf_shift_inter 0 0 i, hx₀, Set.image_singleton]
      have hit : (periodicEdge.shift (6 * t) 0).diskLeaf i ∩ periodicLines =
          {shiftMap (periodVec (6 * t) 0) x₀} := by
        rw [periodicEdge.diskLeaf_shift_inter (6 * t) 0 i, hx₀, Set.image_singleton]
      have hpt : slideMap t (shiftMap (periodVec 0 0) x₀) = shiftMap (periodVec (6 * t) 0) x₀ := by
        have := slideMap_image_shift t (Q := {x₀}) (fun x hx => by
          rw [mem_singleton_iff.1 hx]
          exact hQ (periodicEdge.toGraphClasper.diskLeaf_subset_carrier i) _ hx₀m)
        rw [Set.image_singleton, Set.image_singleton, Set.image_singleton] at this
        exact singleton_eq_singleton_iff.1 this
      refine ⟨shiftMap (periodVec 0 0) x₀,
        edgeBelowEdge.toBoxedClasper.inter_subset_diskLeafInterior _ ?_,
        .of_leftInvOn (g := (shiftDiffeo (periodVec 6 0) t).symm) ?_ ?_ ?_
          (shiftDiffeo (periodVec 6 0) t).symm.contMDiff.contMDiffOn fun y hy => ?_⟩
      · rw [hL, hi0]
        exact mem_singleton _
      · rw [hL]
        exact ⟨x₀, hx₀m, rfl⟩
      · rw [hL, hD1, hit, hpt]
      · rw [hL, hD1, hpt]
        exact (periodicEdge.shift (6 * t) 0).toBoxedClasper.crossesTransverselyAt_diskLeaf i
          (show _ ∈ (periodicEdge.shift (6 * t) 0).diskLeaf i ∩ periodicLines by
            rw [hit]
            exact mem_singleton _)
      · rw [hL] at hy
        have hy0 : y.1 = 0 := fst_eq_of_mem_carrier_shift
          ((periodicEdge.shift 0 0).toGraphClasper.diskLeaf_subset_carrier i hy)
        have e : slideMap t y = shiftDiffeo (periodVec 6 0) t y := if_pos (by rw [hy0]; norm_num)
        rw [e]
        exact (shiftDiffeo (periodVec 6 0) t).symm_apply_apply y
    | right j =>
      obtain ⟨x, hx⟩ := (isSimple_periodicEdge.shift 3 1).2 j
      have hxm : x ∈ (periodicEdge.shift 3 1).diskLeaf j ∩ periodicLines := by
        rw [hx]
        exact mem_singleton x
      have hfix : ∀ y ∈ (periodicEdge.shift 3 1).diskLeaf j, slideMap t y = y := fun y hy =>
        if_neg (not_lt.2
          (hP ((periodicEdge.shift 3 1).toGraphClasper.diskLeaf_subset_carrier j) y hy))
      have hpt : slideMap t x = x := hfix x hxm.1
      refine ⟨x, edgeBelowEdge.toBoxedClasper.inter_subset_diskLeafInterior _ ?_,
        .of_leftInvOn (g := id) ?_ ?_ ?_ contMDiffOn_id fun y hy => hfix y (hR j ▸ hy)⟩
      · rw [hR]
        exact hxm
      · rw [hR]
        exact hxm.1
      · rw [hR, hD2, hpt]
        exact hx
      · rw [hR, hD2, hpt]
        exact (periodicEdge.shift 3 1).toBoxedClasper.crossesTransverselyAt_diskLeaf j hxm
  · -- two disk-leaves of different components do not lie in one component of the surface
    have hsep : ∀ i j : Fin 2, ¬ ∃ x, (periodicEdge.shift 0 0).diskLeaf i ∪
        (periodicEdge.shift 3 1).diskLeaf j ⊆ connectedComponentIn edgeBelowEdge.carrier x := by
      rintro i j ⟨x, hx⟩
      obtain ⟨y, hy⟩ := (periodicEdge.shift 0 0).toGraphClasper.diskLeaf_nonempty i
      obtain ⟨y', hy'⟩ := (periodicEdge.shift 3 1).toGraphClasper.diskLeaf_nonempty j
      have hpre : IsPreconnected (Prod.fst '' connectedComponentIn edgeBelowEdge.carrier x) :=
        isPreconnected_connectedComponentIn.image _ continuous_fst.continuousOn
      have hy0 : y.1 = 0 := fst_eq_of_mem_carrier_shift
        ((periodicEdge.shift 0 0).toGraphClasper.diskLeaf_subset_carrier i hy)
      have hy3 : y'.1 = 3 := fst_eq_of_mem_carrier_shift
        ((periodicEdge.shift 3 1).toGraphClasper.diskLeaf_subset_carrier j hy')
      have hmem : (3 / 2 : ℝ) ∈ Prod.fst '' connectedComponentIn edgeBelowEdge.carrier x :=
        hpre.Icc_subset ⟨y, hx (Or.inl hy), hy0⟩ ⟨y', hx (Or.inr hy'), hy3⟩
          ⟨by norm_num, by norm_num⟩
      obtain ⟨z, hz, hz1⟩ := hmem
      rcases h0 z (connectedComponentIn_subset _ _ hz) with h | h <;> rw [h] at hz1 <;>
        norm_num at hz1
    induction d using Fin.addCases with
    | left i =>
      induction d' using Fin.addCases with
      | left i' =>
        rw [hL, hL, hD1, hD1]
        exact ((periodicEdge.shift (6 * t) 0).toGraphClasper.disjoint_diskLeaf
          (fun h => hne (congrArg _ h))).mono inter_subset_left inter_subset_left
      | right j =>
        rw [hL, hR] at hcomp
        exact (hsep i j hcomp).elim
    | right j =>
      induction d' using Fin.addCases with
      | left i =>
        rw [hL, hR, Set.union_comm] at hcomp
        exact (hsep i j hcomp).elim
      | right j' =>
        rw [hR, hR, hD2, hD2]
        exact ((periodicEdge.shift 3 1).toGraphClasper.disjoint_diskLeaf
          (fun h => hne (congrArg _ h))).mono inter_subset_left inter_subset_left

/-- The edge between two disk-leaves below a translate of itself is homotopic, with respect to
the periodic lines, to the same edge above that translate. -/
theorem isDeformationRel_false_edgeBelowEdge :
    edgeBelowEdge.toBoxedClasper.IsDeformationRel false edgeAboveEdge.toBoxedClasper :=
  ⟨slideMap, isHomotopyRel_slideMap_edgeBelowEdge⟩

/-- Half way through the sliding the second disk-leaf of the moving component and the first
disk-leaf of the other component meet the periodic lines in the same point. -/
theorem slideMap_half_image_diskLeaf_inter_nonempty :
    (slideMap (1 / 2) '' (periodicEdge.shift 0 0).diskLeaf (1 : Fin 2) ∩
      slideMap (1 / 2) '' (periodicEdge.shift 3 1).diskLeaf (0 : Fin 2) ∩
        periodicLines).Nonempty :=
  ⟨_, ⟨three_mem_slideMap_image_diskLeaf_shift_zero,
    three_mem_slideMap_image_diskLeaf_shift_three⟩, three_mem_periodicLines⟩

/-- Sliding a disk-leaf of one component over a disk-leaf of another component: the edge below a
translate of itself is homotopic to the same edge above that translate, with respect to the
periodic lines; the slides form a homotopy between them; and half way through it two disk-leaves
of the two components meet the lines in the same point. -/
theorem isDeformationRel_false_edgeBelowEdge_slideMap :
    edgeBelowEdge.toBoxedClasper.IsDeformationRel false edgeAboveEdge.toBoxedClasper ∧
      edgeBelowEdge.toBoxedClasper.IsHomotopyRel edgeAboveEdge.toBoxedClasper slideMap ∧
      (slideMap (1 / 2) '' (periodicEdge.shift 0 0).diskLeaf (1 : Fin 2) ∩
        slideMap (1 / 2) '' (periodicEdge.shift 3 1).diskLeaf (0 : Fin 2) ∩
          periodicLines).Nonempty :=
  ⟨isDeformationRel_false_edgeBelowEdge, isHomotopyRel_slideMap_edgeBelowEdge,
    slideMap_half_image_diskLeaf_inter_nonempty⟩

/-- Two simple strict forest claspers related by sliding a disk-leaf of one component over a
disk-leaf of another component: the edge below a translate of itself and the same edge above
that translate are simple strict forest claspers of degree `1` for the periodic lines, with
different surfaces, and they are homotopic with respect to the lines. -/
theorem isDeformationRel_false_edgeBelowEdge_of_mem_simpleOfDegree :
    edgeBelowEdge ∈ ForestClasper.simpleOfDegree stdOr periodicLines 1 ∧
      edgeAboveEdge ∈ ForestClasper.simpleOfDegree stdOr periodicLines 1 ∧
      edgeBelowEdge.carrier ≠ edgeAboveEdge.carrier ∧
      edgeBelowEdge.toBoxedClasper.IsDeformationRel false edgeAboveEdge.toBoxedClasper :=
  ⟨ForestClasper.slidEdges_mem_simpleOfDegree _ _, ForestClasper.slidEdges_mem_simpleOfDegree _ _,
    ForestClasper.carrier_edgeBelowEdge_ne, isDeformationRel_false_edgeBelowEdge⟩

/-- The two forest claspers that sliding relates are not isotopic with respect to the periodic
lines: an isotopy that keeps the lines invariant preserves the order in which the two components
meet the line crossing both.  So homotopy with respect to a link is coarser than isotopy, also
among simple strict forest claspers. -/
theorem not_isDeformationRel_true_edgeBelowEdge :
    ¬ edgeBelowEdge.toBoxedClasper.IsDeformationRel true edgeAboveEdge.toBoxedClasper :=
  not_isIsotopicRel_edgeBelowEdge

/-! ### Passing an edge across `γ` -/

/-- The pushes by `-6 t` form a homotopy, with respect to three vertical lines, from the edge
whose band passes the middle line on one side to the edge whose band passes it on the other
side: the disk-leaves do not move, and the band passes across the middle line. -/
theorem isHomotopyRel_edgeBehindLine :
    edgeBehindLine.toBoxedClasper.IsHomotopyRel edgeBeforeLine.toBoxedClasper
      fun t => pushMap (-6 * t) := by
  have hcomp : ∀ X : Set (ℝ × ℂ), pushMap (-6 * 1) '' (pushMap 3 '' X) = pushMap (-3) '' X := by
    intro X
    rw [Set.image_image]
    refine Set.image_congr fun p _ => ?_
    rw [pushMap_pushMap]
    norm_num
  refine isHomotopyRel_of_fixes_diskLeaves (pushedEdge_spec 3 (by norm_num)).2.2 ?_ ?_ ?_ ?_ ?_
  · exact (contMDiff_pushMap_family (c := fun t => -6 * t)
      (contDiff_const.mul contDiff_id)).contMDiffOn
  · intro x _
    show pushMap (-6 * 0) x = x
    rw [mul_zero, pushMap_zero]
  · have e0 : IsEmpty (Fin edgeBehindLine.numLeaves) := inferInstanceAs (IsEmpty (Fin 0))
    have e0' : IsEmpty (Fin edgeBeforeLine.numLeaves) := inferInstanceAs (IsEmpty (Fin 0))
    have e1 : IsEmpty (Fin edgeBehindLine.numNodes) := inferInstanceAs (IsEmpty (Fin 0))
    have e1' : IsEmpty (Fin edgeBeforeLine.numNodes) := inferInstanceAs (IsEmpty (Fin 0))
    refine isCarriedOnto_toBoxedClasper ?_ ?_ ?_ ?_
    · rw [Set.range_eq_empty, Set.range_eq_empty, Set.image_empty]
    · rw [← Set.range_comp]
      exact congrArg Set.range (funext fun d => hcomp _)
    · rw [Set.range_eq_empty, Set.range_eq_empty, Set.image_empty]
    · rw [← Set.range_comp]
      exact congrArg Set.range (funext fun e => hcomp _)
  · refine ⟨pushMap 6, (contMDiff_pushMap 6).contMDiffOn, fun x _ => ?_⟩
    show pushMap 6 (pushMap (-6 * 1) x) = x
    rw [pushMap_pushMap]
    norm_num
    exact pushMap_zero x
  · intro t _ d x hx
    exact pushMap_eq_self_of_mem_diskLeaf 3 (by norm_num) (-6 * t) d hx

/-- Passing an edge across `γ`: the two edges for the three lines whose bands pass the middle
line on different sides are homotopic with respect to the lines. -/
theorem isDeformationRel_false_edgeBehindLine :
    edgeBehindLine.toBoxedClasper.IsDeformationRel false edgeBeforeLine.toBoxedClasper :=
  ⟨_, isHomotopyRel_edgeBehindLine⟩

/-- The two edges whose bands pass the middle line on different sides are strict and simple tree
claspers with different surfaces. -/
theorem edgeBehindLine_ne_edgeBeforeLine :
    (edgeBehindLine.IsTree ∧ edgeBehindLine.IsStrict ∧ edgeBehindLine.IsSimple) ∧
      (edgeBeforeLine.IsTree ∧ edgeBeforeLine.IsStrict ∧ edgeBeforeLine.IsSimple) ∧
      edgeBehindLine.carrier ≠ edgeBeforeLine.carrier := by
  refine ⟨pushedEdge_spec 3 _, pushedEdge_spec (-3) _, fun h => ?_⟩
  have h1 : ((0 : ℝ), (13 / 5 : ℂ) + ((3 : ℝ) : ℂ) * Complex.I) ∈ edgeBehindLine.carrier :=
    GraphClasper.edge_subset_carrier _ (0 : Fin 1) (mid_mem_edge_pushedEdge 3 (by norm_num))
  rw [h] at h1
  exact mid_notMem_carrier_pushedEdge_neg 3 (by norm_num) h1

/-- Half way through the homotopy between the two edges the image of the band meets the middle
line: the edge passes across the lines. -/
theorem edgeBehindLine_edge_inter_barLines_nonempty :
    (pushMap (-6 * (1 / 2)) '' edgeBehindLine.edge (0 : Fin 1) ∩ barLines).Nonempty := by
  refine ⟨((0 : ℝ), (13 / 5 : ℂ)), ⟨_, mid_mem_edge_pushedEdge 3 (by norm_num), ?_⟩,
    (pushMap_neg_mid 3).2⟩
  have e : (-6 * (1 / 2) : ℝ) = -3 := by norm_num
  rw [e]
  exact (pushMap_neg_mid 3).1

/-- Passing an edge across `γ`: the two edges whose bands pass the middle line on different
sides have different surfaces and are homotopic with respect to the three lines; the pushes by
`-6 t` form a homotopy between them; and half way through it the image of the band meets the
middle line. -/
theorem isDeformationRel_false_edgeBehindLine_pushMap :
    edgeBehindLine.carrier ≠ edgeBeforeLine.carrier ∧
      edgeBehindLine.toBoxedClasper.IsDeformationRel false edgeBeforeLine.toBoxedClasper ∧
      edgeBehindLine.toBoxedClasper.IsHomotopyRel edgeBeforeLine.toBoxedClasper
        (fun t => pushMap (-6 * t)) ∧
      (pushMap (-6 * (1 / 2)) '' edgeBehindLine.edge (0 : Fin 1) ∩ barLines).Nonempty :=
  ⟨edgeBehindLine_ne_edgeBeforeLine.2.2, isDeformationRel_false_edgeBehindLine,
    isHomotopyRel_edgeBehindLine, edgeBehindLine_edge_inter_barLines_nonempty⟩

/-- Two simple strict tree claspers related by passing an edge across `γ`: the two edges for the
three lines whose bands pass the middle line on different sides are strict and simple tree
claspers, and they are homotopic with respect to the lines. -/
theorem isDeformationRel_false_edgeBehindLine_of_isSimple :
    (edgeBehindLine.IsTree ∧ edgeBehindLine.IsStrict ∧ edgeBehindLine.IsSimple) ∧
      (edgeBeforeLine.IsTree ∧ edgeBeforeLine.IsStrict ∧ edgeBeforeLine.IsSimple) ∧
      edgeBehindLine.toBoxedClasper.IsDeformationRel false edgeBeforeLine.toBoxedClasper :=
  ⟨edgeBehindLine_ne_edgeBeforeLine.1, edgeBehindLine_ne_edgeBeforeLine.2.1,
    isDeformationRel_false_edgeBehindLine⟩

/-! ### The crossing points of two disk-leaves of one component -/

/-- The hairpin edge, whose two disk-leaves lie above each other on the vertical axis, is a
strict and simple tree clasper for the axis, and it is homotopic to itself with respect to the
axis. -/
theorem isDeformationRel_false_hairpinEdge :
    (hairpinEdge.IsTree ∧ hairpinEdge.IsStrict ∧ hairpinEdge.IsSimple) ∧
      hairpinEdge.toBoxedClasper.IsDeformationRel false hairpinEdge.toBoxedClasper :=
  ⟨hairpinEdge_spec, (isDeformationRel_false_self_iff _).2 hairpinEdge_spec.2.2⟩

/-- The squeezes of the heights satisfy the other conditions on a homotopy of the hairpin edge
onto itself: they depend smoothly on the time and the point, they start and end at the identity,
and at every time the map of each of the two disk-leaves crosses the axis transversely in exactly
one point of the disk-leaf, which lies in its interior. -/
theorem hairpinSqueeze_spec :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
        (fun q : ℝ × (ℝ × ℂ) => hairpinSqueeze q.1 q.2) ∧
      hairpinSqueeze 0 = id ∧ hairpinSqueeze 1 = id ∧
      ∀ (t : ℝ) (d : Fin 2), ∃ x ∈ hairpinEdge.toBoxedClasper.diskLeafInterior d,
        CrossesOnceAt (I := 𝓘(ℝ, ℝ × ℂ)) (hairpinSqueeze t) (hairpinEdge.diskLeaf d) vertAxis x := by
  refine ⟨contMDiff_hairpinSqueeze, funext hairpinSqueeze_zero, funext hairpinSqueeze_one,
    fun t d => ?_⟩
  obtain ⟨x, hx, h1, h2⟩ := exists_crossing_hairpinSqueeze t d
  obtain ⟨g, hg, hgf⟩ := exists_leftInverse_hairpinSqueeze t d
  exact ⟨x, hx, .of_leftInvOn hx.1 h1 h2 hg.contMDiffOn hgf⟩

/-- The two disk-leaves of the hairpin edge lie in one component of its surface. -/
theorem exists_diskLeaf_union_subset_connectedComponentIn_hairpinEdge :
    ∃ x, hairpinEdge.diskLeaf (0 : Fin 2) ∪ hairpinEdge.diskLeaf (1 : Fin 2) ⊆
      connectedComponentIn hairpinEdge.carrier x := by
  refine ⟨(0, 0), ?_⟩
  have h0 : ((0 : ℝ), (0 : ℂ)) ∈ hairpinEdge.carrier :=
    hairpinEdge.diskLeaf_subset_carrier (0 : Fin 2) zero_mem_diskLeaf_hairpinEdge
  refine (Set.union_subset (hairpinEdge.diskLeaf_subset_carrier _)
    (hairpinEdge.diskLeaf_subset_carrier _)).trans ?_
  exact isConnected_carrier_hairpinEdge.isPreconnected.subset_connectedComponentIn h0
    subset_rfl

/-- The squeezes of the heights do not form a homotopy of the hairpin edge with respect to the
vertical axis: at the time `1/4` the images of its two disk-leaves, which lie in one component,
meet the axis in the same point. -/
theorem not_isHomotopyRel_hairpinSqueeze :
    ¬ hairpinEdge.toBoxedClasper.IsHomotopyRel hairpinEdge.toBoxedClasper hairpinSqueeze := by
  rintro ⟨-, -, -, -, h4⟩
  have ht : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hd := h4 (1 / 4) ht (0 : Fin 2) (1 : Fin 2) (show (0 : Fin 2) ≠ 1 by decide)
    exists_diskLeaf_union_subset_connectedComponentIn_hairpinEdge
  have hz : ((0 : ℝ), (0 : ℂ)) ∈ vertAxis := rfl
  exact Set.disjoint_left.1 hd
    ⟨⟨_, zero_mem_diskLeaf_hairpinEdge, hairpinSqueeze_of_fst_eq_zero _ rfl⟩, hz⟩
    ⟨⟨_, six_mem_diskLeaf_hairpinEdge, hairpinSqueeze_quarter_six⟩, hz⟩

/-- The hairpin edge is homotopic to itself with respect to the vertical axis, but not through
the squeezes of the heights, which satisfy the other conditions on a homotopy: they depend
smoothly on the time and the point, they start and end at the identity, and at every time the map
of each disk-leaf crosses the axis transversely in exactly one point of the disk-leaf, which lies
in its interior.  At the time `1/4` the images of the two disk-leaves meet the axis in the same
point. -/
theorem isDeformationRel_false_hairpinEdge_not_hairpinSqueeze :
    hairpinEdge.toBoxedClasper.IsDeformationRel false hairpinEdge.toBoxedClasper ∧
      (ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
          (fun q : ℝ × (ℝ × ℂ) => hairpinSqueeze q.1 q.2) ∧
        hairpinSqueeze 0 = id ∧ hairpinSqueeze 1 = id ∧
        ∀ (t : ℝ) (d : Fin 2), ∃ x ∈ hairpinEdge.toBoxedClasper.diskLeafInterior d,
          CrossesOnceAt (I := 𝓘(ℝ, ℝ × ℂ)) (hairpinSqueeze t) (hairpinEdge.diskLeaf d)
            vertAxis x) ∧
      ¬ hairpinEdge.toBoxedClasper.IsHomotopyRel hairpinEdge.toBoxedClasper hairpinSqueeze :=
  ⟨isDeformationRel_false_hairpinEdge.2, hairpinSqueeze_spec, not_isHomotopyRel_hairpinSqueeze⟩

/-- No homotopy of the hairpin edge onto itself with respect to the vertical axis exchanges its
two disk-leaves.  During a homotopy the points in which the images of the two disk-leaves meet
the axis stay apart, so that they keep their order on the axis: the lower disk-leaf is carried
onto the lower one. -/
theorem image_diskLeaf_zero_of_isHomotopyRel_hairpinEdge {f : ℝ → ℝ × ℂ → ℝ × ℂ}
    (h : hairpinEdge.toBoxedClasper.IsHomotopyRel hairpinEdge.toBoxedClasper f) :
    f 1 '' hairpinEdge.diskLeaf (0 : Fin 2) = hairpinEdge.diskLeaf (0 : Fin 2) := by
  obtain ⟨hf, h0, ⟨hc, -⟩, h3, h4⟩ := h
  obtain ⟨d', hd'⟩ : ∃ d' : Fin 2, f 1 '' hairpinEdge.diskLeaf (0 : Fin 2) =
      hairpinEdge.diskLeaf d' := hc.exists_diskLeaf_eq (0 : Fin 2)
  obtain ⟨d'', hd''⟩ : ∃ d'' : Fin 2, f 1 '' hairpinEdge.diskLeaf (1 : Fin 2) =
      hairpinEdge.diskLeaf d'' := hc.exists_diskLeaf_eq (1 : Fin 2)
  have htwo : ∀ d : Fin 2, d = 0 ∨ d = 1 := by decide
  have hd'0 : d' = 0 := by
    by_contra hne
    have hd'1 : d' = 1 := (htwo d').resolve_left hne
    rw [hd'1] at hd'
    have hcont : ∀ d : Fin 2, ContinuousOn (fun p : ℝ × (ℝ × ℂ) => f p.1 p.2)
        (Icc (0 : ℝ) 1 ×ˢ hairpinEdge.diskLeaf d) := fun d =>
      hf.continuousOn.mono (Set.prod_mono subset_rfl (hairpinEdge.diskLeaf_subset_carrier d))
    have hγ : IsClosed vertAxis := isClosed_eq continuous_snd continuous_const
    have hone : ∀ d : Fin 2, ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ p, f t '' hairpinEdge.diskLeaf d ∩ vertAxis = {p} := by
      intro d t ht
      obtain ⟨x, hxD, hx⟩ := h3 t ht d
      exact ⟨_, hx.image_inter hxD.1⟩
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
    have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
    have h6 : ((6 : ℝ), (0 : ℂ)) ∈ vertAxis := rfl
    have hz : ((0 : ℝ), (0 : ℂ)) ∈ vertAxis := rfl
    have key := lt_of_forall_inter_eq_singleton (hairpinEdge.isCompact_diskLeaf (0 : Fin 2))
      (hairpinEdge.isCompact_diskLeaf (1 : Fin 2)) (hcont 0) (hcont 1) hγ continuous_fst
      (hone 0) (hone 1)
      (fun t ht p hp q hq hpq => by
        have hd := h4 t ht (0 : Fin 2) (1 : Fin 2) (show (0 : Fin 2) ≠ 1 by decide)
          exists_diskLeaf_union_subset_connectedComponentIn_hairpinEdge
        have e : p = q :=
          Prod.ext hpq ((show p.2 = 0 from hp.2).trans (show q.2 = 0 from hq.2).symm)
        exact Set.disjoint_left.1 hd hp (e ▸ hq))
      ⟨(0, 0), ⟨⟨_, zero_mem_diskLeaf_hairpinEdge, h0 _ (hairpinEdge.diskLeaf_subset_carrier
          (0 : Fin 2) zero_mem_diskLeaf_hairpinEdge)⟩, hz⟩,
        (6, 0), ⟨⟨_, six_mem_diskLeaf_hairpinEdge, h0 _ (hairpinEdge.diskLeaf_subset_carrier
          (1 : Fin 2) six_mem_diskLeaf_hairpinEdge)⟩, h6⟩, by norm_num⟩
    obtain ⟨x, hxD, hx⟩ := h3 1 h11 (1 : Fin 2)
    have hq : f 1 x ∈ f 1 '' hairpinEdge.diskLeaf (1 : Fin 2) ∩ vertAxis :=
      ⟨mem_image_of_mem _ hxD.1, hx.apply_mem hxD.1⟩
    have hp : ((6 : ℝ), (0 : ℂ)) ∈ f 1 '' hairpinEdge.diskLeaf (0 : Fin 2) ∩ vertAxis :=
      ⟨hd'.symm ▸ six_mem_diskLeaf_hairpinEdge, h6⟩
    have hlt : (6 : ℝ) < (f 1 x).1 := key _ hp _ hq
    have hmem : f 1 x ∈ hairpinEdge.diskLeaf d'' := hd'' ▸ hq.1
    have hle : (f 1 x).1 ≤ 6 := by
      rcases htwo d'' with e | e
      · rw [e] at hmem
        rw [fst_eq_of_mem_diskLeaf_hairpinEdge.1 _ hmem]
        norm_num
      · rw [e] at hmem
        rw [fst_eq_of_mem_diskLeaf_hairpinEdge.2 _ hmem]
    linarith
  rw [hd', hd'0]

/-- The hairpin edge is homotopic to itself with respect to the vertical axis, and every
homotopy of it onto itself carries the lower disk-leaf onto itself: none exchanges the two
disk-leaves, whose crossing points keep their order on the axis. -/
theorem isDeformationRel_false_hairpinEdge_image_diskLeaf_zero :
    hairpinEdge.toBoxedClasper.IsDeformationRel false hairpinEdge.toBoxedClasper ∧
      ∀ f : ℝ → ℝ × ℂ → ℝ × ℂ,
        hairpinEdge.toBoxedClasper.IsHomotopyRel hairpinEdge.toBoxedClasper f →
          f 1 '' hairpinEdge.diskLeaf (0 : Fin 2) = hairpinEdge.diskLeaf (0 : Fin 2) :=
  ⟨isDeformationRel_false_hairpinEdge.2, fun _ h =>
    image_diskLeaf_zero_of_isHomotopyRel_hairpinEdge h⟩

/-! ### The transverse crossing of a disk-leaf during a homotopy -/

/-- In `ℝ × ℂ` a set on the surface of the points `(h, ζ)` with `Re ζ = h ^ 3`, which is tangent
to the vertical axis at the origin, does not cross the axis transversely there. -/
theorem not_crossesTransverselyAt_of_subset_cubic {S : Set (ℝ × ℂ)}
    (hS : S ⊆ {p | p.2.re = p.1 ^ 3}) :
    ¬ CrossesTransverselyAt (I := 𝓘(ℝ, ℝ × ℂ)) S {p | p.2 = 0} 0 := by
  rintro ⟨κ, hκ, -, hbij, h0, hκS⟩
  have hball : Metric.ball (0 : ℝ × ℂ) 1 ∈ 𝓝 (0 : ℝ × ℂ) := Metric.ball_mem_nhds 0 one_pos
  have hL : HasFDerivAt κ (fderiv ℝ κ 0) 0 :=
    (((hκ.contMDiffAt hball).mdifferentiableAt (by simp)).differentiableAt).hasFDerivAt
  have hbij0 := hbij 0 (Metric.mem_ball_self one_pos)
  rw [mfderiv_eq_fderiv] at hbij0
  generalize fderiv ℝ κ 0 = L at hL hbij0
  -- the curves through the origin in the directions of the plane and of the axis
  have hcurve : ∀ v : ℝ × ℂ, HasDerivAt (fun s : ℝ => (κ (s • v)).2.re) (L v).2.re 0 ∧
      HasDerivAt (fun s : ℝ => (κ (s • v)).1) (L v).1 0 ∧
      ∀ᶠ s : ℝ in 𝓝 0, s • v ∈ Metric.ball (0 : ℝ × ℂ) 1 := by
    intro v
    have h1 : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have h2 : HasFDerivAt κ L ((0 : ℝ) • v) := by rwa [zero_smul]
    have hc : HasDerivAt (fun s : ℝ => κ (s • v)) (L v) 0 := h2.comp_hasDerivAt (0 : ℝ) h1
    refine ⟨(Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hc, (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc, ?_⟩
    have hc : ContinuousAt (fun s : ℝ => s • v) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    exact hc.preimage_mem_nhds (by simpa using hball)
  have hplane : ∀ w : ℂ, (L (0, w)).2.re = 0 := by
    intro w
    obtain ⟨h1, h2, hev⟩ := hcurve (0, w)
    have h3 := h2.pow 3
    have h4 : HasDerivAt (fun s : ℝ => (κ (s • ((0 : ℝ), w))).2.re) 0 0 := by
      have e : ((3 : ℕ) : ℝ) * (κ ((0 : ℝ) • ((0 : ℝ), w))).1 ^ (3 - 1) * (L (0, w)).1 = 0 := by
        rw [zero_smul, h0]
        simp
      rw [e] at h3
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [hev] with s hs
      exact hS ((hκS _ hs).1.2 (by simp))
    exact h1.unique h4
  have haxis : (L (1, 0)).2.re = 0 := by
    obtain ⟨h1, -, hev⟩ := hcurve (1, 0)
    have h2 : HasDerivAt (fun s : ℝ => (κ (s • ((1 : ℝ), (0 : ℂ)))).2.re) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with s hs
      have h3 : (κ (s • ((1 : ℝ), (0 : ℂ)))).2 = 0 := (hκS _ hs).2.2 (by simp)
      rw [h3]
      rfl
    exact h1.unique h2
  obtain ⟨v, hv⟩ : ∃ v : ℝ × ℂ, L v = ((0 : ℝ), (1 : ℂ)) := hbij0.2 ((0 : ℝ), (1 : ℂ))
  have hv' : v = v.1 • ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), v.2) := by
    refine Prod.ext ?_ ?_ <;> simp
  have h5 : (L v).2.re = 0 := by
    rw [hv', map_add, map_smul]
    show (v.1 • (L (1, 0)).2 + (L (0, v.2)).2).re = 0
    rw [Complex.add_re, Complex.smul_re, haxis, hplane]
    simp
  have h6 : (L v).2.re = 1 := by
    rw [hv]
    rfl
  rw [h5] at h6
  exact zero_ne_one h6

/-- The bends satisfy the conditions on a homotopy of the hairpin edge onto itself that do not
concern transversality: they depend smoothly on the time and the point, they start and end at
the identity, and at every time they map exactly one point of each of the two disk-leaves to the
axis, a point of the interior; moreover each of them is injective. -/
theorem bendFamily_spec :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
        (fun q : ℝ × (ℝ × ℂ) => bendFamily q.1 q.2) ∧
      bendFamily 0 = id ∧ bendFamily 1 = id ∧ (∀ t, Function.Injective (bendFamily t)) ∧
      ∀ (t : ℝ) (d : Fin 2), ∃ x ∈ hairpinEdge.toBoxedClasper.diskLeafInterior d,
        ∀ y ∈ hairpinEdge.diskLeaf d, bendFamily t y ∈ vertAxis ↔ y = x := by
  have hinj : ∀ t, Function.Injective (bendFamily t) := fun t =>
    bendMap_injective (sin_sq_mem_Icc _).1 (sin_sq_mem_Icc _).2
  refine ⟨contMDiff_bendFamily, funext bendFamily_zero, funext bendFamily_one, hinj, fun t d => ?_⟩
  obtain ⟨x, hx, h⟩ := exists_crossing_bendFamily t d
  refine ⟨x, hx, fun y hy => ⟨fun hyγ => ?_, ?_⟩⟩
  · exact hinj t ((Set.ext_iff.1 h _).1 ⟨mem_image_of_mem _ hy, hyγ⟩)
  · rintro rfl
    exact ((Set.ext_iff.1 h _).2 rfl).2

/-- The bends do not form a homotopy of the hairpin edge with respect to the vertical axis: at
the time `1/2` the image of the first disk-leaf meets the axis in the origin only, but it is
tangent to the axis there, so that it does not cross the axis transversely. -/
theorem not_isHomotopyRel_bendFamily :
    ¬ hairpinEdge.toBoxedClasper.IsHomotopyRel hairpinEdge.toBoxedClasper bendFamily := by
  rintro ⟨-, -, -, h3, -⟩
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨x, -, hx, U, -, hcross, -⟩ := h3 (1 / 2) ht (0 : Fin 2)
  have hz : ((0 : ℝ), (0 : ℂ)) ∈ vertAxis := rfl
  have e0 : bendFamily (1 / 2) ((0 : ℝ), (0 : ℂ)) = 0 := bendMap_of_mem_vertAxis _ hz
  have e : x = ((0 : ℝ), (0 : ℂ)) :=
    ((hx _ zero_mem_diskLeaf_hairpinEdge).1 (by rw [e0]; exact hz)).symm
  rw [e, e0] at hcross
  refine not_crossesTransverselyAt_of_subset_cubic ?_ hcross
  rintro _ ⟨y, hy, rfl⟩
  exact bendFamily_half_mem_cubic hy.1

/-- The hairpin edge is homotopic to itself with respect to the vertical axis, but not through
the bends, which satisfy the conditions on a homotopy that do not concern transversality: they
depend smoothly on the time and the point, they start and end at the identity, and at every time
they are injective and map exactly one point of each disk-leaf to the axis, a point of the
interior.  At the time `1/2` the image of the first disk-leaf is tangent to the axis. -/
theorem isDeformationRel_false_hairpinEdge_not_bendFamily :
    hairpinEdge.toBoxedClasper.IsDeformationRel false hairpinEdge.toBoxedClasper ∧
      (ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
          (fun q : ℝ × (ℝ × ℂ) => bendFamily q.1 q.2) ∧
        bendFamily 0 = id ∧ bendFamily 1 = id ∧ (∀ t, Function.Injective (bendFamily t)) ∧
        ∀ (t : ℝ) (d : Fin 2), ∃ x ∈ hairpinEdge.toBoxedClasper.diskLeafInterior d,
          ∀ y ∈ hairpinEdge.diskLeaf d, bendFamily t y ∈ vertAxis ↔ y = x) ∧
      ¬ hairpinEdge.toBoxedClasper.IsHomotopyRel hairpinEdge.toBoxedClasper bendFamily :=
  ⟨isDeformationRel_false_hairpinEdge.2, bendFamily_spec, not_isHomotopyRel_bendFamily⟩

/-! ### The diffeomorphism at the end of a homotopy -/

/-- The folds of the band satisfy the other conditions on a homotopy of the edge between two
disk-leaves onto itself, for the periodic lines: they depend smoothly on the time and the point,
they start at the identity, the fold at the time `1` maps the edge onto itself, respecting the
decompositions, and at every time they fix the points of the two disk-leaves, which cross the
lines transversely in one point each. -/
theorem foldFamily_spec :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
        (fun q : ℝ × (ℝ × ℂ) => foldFamily q.1 q.2) ∧
      foldFamily 0 = id ∧
      periodicEdge.toBoxedClasper.IsCarriedOnto periodicEdge.toBoxedClasper (foldFamily 1) ∧
      ∀ (t : ℝ) (d : Fin 2), ∀ x ∈ periodicEdge.diskLeaf d, foldFamily t x = x :=
  ⟨contMDiff_foldFamily, funext foldFamily_zero,
    isCarriedOnto_toBoxedClasper foldFamily_one_image_periodicEdge.1
      foldFamily_one_image_periodicEdge.2.1 foldFamily_one_image_periodicEdge.2.2.1
      foldFamily_one_image_periodicEdge.2.2.2,
    fun t d _ hx => foldFamily_of_mem_diskLeaf_periodicEdge t d hx⟩

/-- The folds of the band do not form a homotopy of the edge between two disk-leaves with
respect to the periodic lines: the fold at the time `1` maps two different points of the band to
the same point, so that it is not a diffeomorphism of the surface and no map undoes it. -/
theorem not_isHomotopyRel_foldFamily :
    ¬ periodicEdge.toBoxedClasper.IsHomotopyRel periodicEdge.toBoxedClasper foldFamily := by
  rintro ⟨-, -, ⟨-, g, -, hg⟩, -, -⟩
  obtain ⟨p, hp, q, hq, hne, he⟩ := exists_foldFamily_one_eq
  have hB : stdBand ⊆ periodicEdge.carrier :=
    periodicEdge.toGraphClasper.edge_subset_carrier (0 : Fin 1)
  exact hne ((hg p (hB hp)).symm.trans ((congrArg g he).trans (hg q (hB hq))))

/-- The edge between two disk-leaves is homotopic to itself with respect to the periodic lines,
but not through the folds of its band, which satisfy the other conditions on a homotopy: they
depend smoothly on the time and the point, they start at the identity, the fold at the time `1`
maps the edge onto itself, respecting the decompositions, and at every time they fix the points
of the two disk-leaves.  The fold at the time `1` is not injective. -/
theorem isDeformationRel_false_periodicEdge_not_foldFamily :
    periodicEdge.toBoxedClasper.IsDeformationRel false periodicEdge.toBoxedClasper ∧
      (ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
          (fun q : ℝ × (ℝ × ℂ) => foldFamily q.1 q.2) ∧
        foldFamily 0 = id ∧
        periodicEdge.toBoxedClasper.IsCarriedOnto periodicEdge.toBoxedClasper (foldFamily 1) ∧
        ∀ (t : ℝ) (d : Fin 2), ∀ x ∈ periodicEdge.diskLeaf d, foldFamily t x = x) ∧
      ¬ periodicEdge.toBoxedClasper.IsHomotopyRel periodicEdge.toBoxedClasper foldFamily :=
  ⟨(isDeformationRel_false_self_iff _).2 isSimple_periodicEdge.2, foldFamily_spec,
    not_isHomotopyRel_foldFamily⟩

/-! ### The disk-leaf itself crosses `γ` during a homotopy -/

/-- The flattenings satisfy the conditions on a homotopy of the edge between two disk-leaves onto
itself, for the periodic lines, that do not concern the map of a disk-leaf near its crossing point:
they depend smoothly on the time and the point, they start and end at the identity, they are
injective, and at every time they map exactly one point of each of the two disk-leaves to the
lines, a point of the interior, and the image of the disk-leaf crosses the lines transversely in
the image of this point. -/
theorem flattening_spec :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
        (fun q : ℝ × (ℝ × ℂ) => flattening q.1 q.2) ∧
      flattening 0 = id ∧ flattening 1 = id ∧ (∀ t, Function.Injective (flattening t)) ∧
      ∀ (t : ℝ) (d : Fin 2), ∃ x ∈ periodicEdge.toBoxedClasper.diskLeafInterior d,
        (∀ y ∈ periodicEdge.diskLeaf d, flattening t y ∈ periodicLines ↔ y = x) ∧
          CrossesTransverselyAt (I := 𝓘(ℝ, ℝ × ℂ)) (flattening t '' periodicEdge.diskLeaf d)
            periodicLines (flattening t x) := by
  refine ⟨contMDiff_flattening, flattening_zero, flattening_one, flattening_injective,
    fun t d => ?_⟩
  obtain ⟨x, hx, h1, h2⟩ := exists_crossing_flattening t d
  refine ⟨x, hx, fun y hy => ⟨fun hyγ => ?_, ?_⟩, h2⟩
  · exact flattening_injective t ((Set.ext_iff.1 h1 _).1 ⟨mem_image_of_mem _ hy, hyγ⟩)
  · rintro rfl
    exact ((Set.ext_iff.1 h1 _).2 rfl).2

/-- The flattenings do not form a homotopy of the edge between two disk-leaves with respect to the
periodic lines: at the time `1/2` the map of the first disk-leaf is not an immersion at the centre,
which the line through `0` crosses, so that it is not transverse to the line. -/
theorem not_isHomotopyRel_flattening :
    ¬ periodicEdge.toBoxedClasper.IsHomotopyRel periodicEdge.toBoxedClasper flattening := by
  rintro ⟨-, -, -, h3, -⟩
  obtain ⟨x, -, hx, U, hU, -, hg⟩ := h3 (1 / 2) ⟨by norm_num, by norm_num⟩ (0 : Fin 2)
  have hmem : ∀ s : ℝ, |s| ≤ 2 →
      ((0 : ℝ), (s : ℂ) * Complex.I) ∈ periodicEdge.diskLeaf (0 : Fin 2) := fun s hs => by
    simpa [edgeCentre] using mem_diskLeaf_of_norm_le (0 : Fin 2) (z := (s : ℂ) * Complex.I)
      (by simpa using hs)
  have h0 : ((0 : ℝ), ((0 : ℝ) : ℂ) * Complex.I) = x := (hx _ (hmem 0 (by norm_num))).1
    ⟨0, by rw [flattening_half]; exact Complex.ext (by simp) (by simp)⟩
  refine not_exists_leftInverse_flattening ?_ hg
  have hc : ContinuousAt (fun s : ℝ => ((0 : ℝ), (s : ℂ) * Complex.I)) 0 := by fun_prop
  filter_upwards [hc.preimage_mem_nhds (by rw [h0]; exact hU),
    Metric.ball_mem_nhds (0 : ℝ) two_pos] with s hsU hs
  exact ⟨hmem s (by simpa using (mem_ball_zero_iff.1 hs).le), hsU⟩

/-- The edge between two disk-leaves is homotopic to itself with respect to the periodic lines,
but not through the flattenings, although these are injective, map exactly one point of each
disk-leaf to the lines at every time, a point of the interior, and the image of the disk-leaf
crosses the lines transversely there.  At the time `1/2` the map of a disk-leaf is not an immersion
at this point. -/
theorem isDeformationRel_false_periodicEdge_not_flattening :
    periodicEdge.toBoxedClasper.IsDeformationRel false periodicEdge.toBoxedClasper ∧
      (ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
          (fun q : ℝ × (ℝ × ℂ) => flattening q.1 q.2) ∧
        flattening 0 = id ∧ flattening 1 = id ∧ (∀ t, Function.Injective (flattening t)) ∧
        ∀ (t : ℝ) (d : Fin 2), ∃ x ∈ periodicEdge.toBoxedClasper.diskLeafInterior d,
          (∀ y ∈ periodicEdge.diskLeaf d, flattening t y ∈ periodicLines ↔ y = x) ∧
            CrossesTransverselyAt (I := 𝓘(ℝ, ℝ × ℂ)) (flattening t '' periodicEdge.diskLeaf d)
              periodicLines (flattening t x)) ∧
      ¬ periodicEdge.toBoxedClasper.IsHomotopyRel periodicEdge.toBoxedClasper flattening :=
  ⟨(isDeformationRel_false_self_iff _).2 isSimple_periodicEdge.2, flattening_spec,
    not_isHomotopyRel_flattening⟩

/-! ### Half-twists -/

/-- **An edge is not homotopic to its half-twist.** The edge between two disk-leaves for the periodic
lines is not homotopic, with respect to the lines, to the same two disk-leaves joined by a band with
one half-twist: a homotopy keeps the sides from which the lines cross the disk-leaves. -/
theorem not_isDeformationRel_false_periodicEdge_twistedEdge :
    ¬ periodicEdge.toBoxedClasper.IsDeformationRel false twistedEdge.toBoxedClasper :=
  not_isDeformationRel_periodicEdge_twistedEdge

/-- The maps `foldedTwist t`, which turn the second disk-leaf of the edge over within its plane, lead
from the edge to its half-twist, and at every time the image of each disk-leaf crosses the lines
transversely in one point.  They do not form a homotopy with respect to the lines: at some time the
disk-leaf is folded over the line that crosses it. -/
theorem not_isHomotopyRel_foldedTwist :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ d, ∃ x ∈ periodicEdge.toBoxedClasper.diskLeafInterior d,
        foldedTwist t '' periodicEdge.diskLeaf d ∩ periodicLines = {foldedTwist t x} ∧
          CrossesTransverselyAt (I := 𝓘(ℝ, ℝ × ℂ)) (foldedTwist t '' periodicEdge.diskLeaf d)
            periodicLines (foldedTwist t x)) ∧
      ¬ periodicEdge.toBoxedClasper.IsHomotopyRel twistedEdge.toBoxedClasper foldedTwist :=
  ⟨foldedTwist_spec.2.2.2.1, fun h => not_isDeformationRel_periodicEdge_twistedEdge ⟨_, h⟩⟩

/-- Two half-twists are undone by a homotopy: the edge between two disk-leaves is homotopic to the
same two disk-leaves joined by a band with a full twist. -/
theorem isHomotopicRel_periodicEdge_fullTwistedEdge :
    periodicEdge.toBoxedClasper.IsHomotopicRel fullTwistedEdge.toBoxedClasper :=
  isDeformationRel_false_periodicEdge_fullTwistedEdge

/-! ### An example for a link -/

/-- In the 3-sphere, the edge for the link of two loops, a strict and simple tree clasper, is
isotopic and homotopic to itself with respect to the link. -/
theorem isDeformationRel_sphereEdge_self (b : Bool) :
    (sphereEdge.IsTree ∧ sphereEdge.IsStrict ∧ sphereEdge.IsSimple) ∧
      sphereEdge.toBoxedClasper.IsDeformationRel b sphereEdge.toBoxedClasper := by
  refine ⟨⟨sphereEdge_spec.1, sphereEdge_spec.2.1, sphereEdge_spec.2.2.1⟩, ?_⟩
  cases b
  · exact (isDeformationRel_false_self_iff _).2 sphereEdge_spec.2.2.1
  · exact isDeformationRel_true_refl _

end Clasper
