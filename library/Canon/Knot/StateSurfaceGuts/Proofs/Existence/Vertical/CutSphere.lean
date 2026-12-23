/-
The spheres of the balls of a disc system.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Crossing
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.BoundaryCharts
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.SkeinStructure.Guts.BallSplit

/-!
# The sphere of a ball of a disc system

A ball of a disc system meets the sides of the discs and the boundary of the manifold in its
sphere, and by invariance of domain nothing else of it is on the sphere.  When there is a disc,
each ball holds a side, so there are finitely many balls.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.cutSphere`: the sides and the boundary.

## Main results

* `SkeinStructure.Guts.DiscSystem.isBallPair_cutSphere`
* `SkeinStructure.Guts.DiscSystem.exists_side_mem`
-/

open Set Metric Topology Filter BallCut

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ}

/-- The sides of the discs and the boundary of the manifold. -/
def cutSphere (D : DiscSystem P m) : Set X :=
  (⋃ i, ⋃ b, range (D.side i b)) ∪ TopManifold.boundary 3 X

variable {D : DiscSystem P m}

/-- A point of the cut off the sides is inside the cut. -/
theorem mem_interior_cut [T2Space X] {y : X} (hy : y ∈ D.cut)
    (hs : ∀ i b z, D.side i b z ≠ y) : y ∈ interior D.cut := by
  refine mem_interior.2 ⟨(⋃ i, D.slab i '' (univ ×ˢ Icc (-1 : ℝ) 1))ᶜ, ?_, ?_, ?_⟩
  · intro x hx i ⟨p, hp, e⟩
    exact hx (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, Ioo_subset_Icc_self hp⟩, e⟩)
  · exact (isClosed_iUnion_of_finite fun i => ((isCompact_univ.prod isCompact_Icc).image
      (D.isOpenEmbedding_slab i).continuous).isClosed).isOpen_compl
  · simp only [mem_compl_iff, mem_iUnion, not_exists]
    rintro i ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    have h := (slab_mem_cut_iff i (z, t)).1 hy
    simp only [mem_Ioo, not_and, not_lt] at h
    rcases eq_or_lt_of_le ht.1 with e | e
    · exact hs i false z (by rw [← show (-1 : ℝ) = t from e]; rfl)
    · exact hs i true z (by rw [show t = 1 from le_antisymm ht.2 (h e)]; rfl)

/-- A point of the cut off the sides and off the boundary has an open piece of the space in the
cut that maps one-to-one into space. -/
theorem exists_open_piece [T2Space X] (hX : TopManifold.IsTopologicalManifold 3 X) {y : X}
    (hy : y ∈ D.cut) (hs : y ∉ D.cutSphere) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → X)
      (v : EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ ContinuousOn f U ∧ InjOn f U ∧ v ∈ U ∧ f v = y ∧
      IsPreconnected (f '' U) ∧ f '' U ⊆ D.cut := by
  classical
  have hb : y ∉ TopManifold.boundary 3 X := fun h => hs (Or.inr h)
  obtain ⟨Φ, hΦ⟩ := hX.exists_halfSpace_chart y
  have h0 : (Φ y).1 0 ≠ 0 := fun h => hb ⟨Φ, hΦ, h⟩
  have hpos : 0 < (Φ y).1 0 := (Φ y).2.lt_of_ne (Ne.symm h0)
  have hcut : y ∈ interior D.cut := mem_interior_cut hy fun i b z e =>
    hs (Or.inl (mem_iUnion₂.2 ⟨i, b, z, e⟩))
  let f : EuclideanSpace ℝ (Fin 3) → X := fun v =>
    if h : 0 ≤ v 0 then Φ.symm ⟨v, h⟩ else y
  let O : Set (EuclideanHalfSpace 3) :=
    Φ.target ∩ Φ.symm ⁻¹' interior D.cut ∩ {w | 0 < w.1 0}
  have hO : IsOpen O :=
    (Φ.symm.isOpen_inter_preimage isOpen_interior).inter
      (isOpen_lt continuous_const
        ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)))
  have hO' : IsOpen (Subtype.val '' O : Set (EuclideanSpace ℝ (Fin 3))) := by
    obtain ⟨U, hU, hUO⟩ := isOpen_induced_iff.1 hO
    rw [show Subtype.val '' O = U ∩ {v | 0 < v 0} from ?_]
    · exact hU.inter (isOpen_lt continuous_const
        ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)))
    · ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(show w ∈ Subtype.val ⁻¹' U from hUO.symm ▸ hw), hw.2⟩
      · rintro ⟨hv, hv0⟩
        exact ⟨⟨v, (show (0 : ℝ) < v 0 from hv0).le⟩, hUO.subset hv, rfl⟩
  have hmem : (Φ y).1 ∈ Subtype.val '' O :=
    ⟨Φ y, ⟨⟨Φ.map_source hΦ, by rw [mem_preimage, Φ.left_inv hΦ]; exact hcut⟩, hpos⟩, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO' _ hmem
  have hf : ∀ v ∈ ball (Φ y).1 r, ∃ w ∈ O, w.1 = v ∧ f v = Φ.symm w := fun v hv => by
    obtain ⟨w, hw, rfl⟩ := hball hv
    exact ⟨w, hw, rfl, dif_pos w.2⟩
  have hfc : ContinuousOn f (ball (Φ y).1 r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hmem : ∀ v : ball (Φ y).1 r, 0 ≤ (v : EuclideanSpace ℝ (Fin 3)) 0 := fun v => by
      obtain ⟨w, -, e, -⟩ := hf v v.2
      rw [← e]
      exact w.2
    refine (Φ.symm.continuousOn.comp_continuous
      (f := fun v : ball (Φ y).1 r => (⟨v, hmem v⟩ : EuclideanHalfSpace 3))
      (continuous_subtype_val.subtype_mk _) fun v => ?_).congr fun v => ?_
    · obtain ⟨w, hw, e, -⟩ := hf v v.2
      rw [show (⟨(v : EuclideanSpace ℝ (Fin 3)), hmem v⟩ : EuclideanHalfSpace 3) = w from
        Subtype.ext e.symm]
      exact hw.1.1
    · simp only [domRestrict_apply, Function.comp_apply, f, dif_pos (hmem v)]
  refine ⟨ball (Φ y).1 r, f, (Φ y).1, isOpen_ball, hfc, ?_, mem_ball_self hr, ?_,
    ((convex_ball _ _).isPreconnected.image f hfc), ?_⟩
  · intro v hv v' hv' e
    obtain ⟨w, hw, rfl, ew⟩ := hf v hv
    obtain ⟨w', hw', rfl, ew'⟩ := hf v' hv'
    rw [ew, ew'] at e
    exact congrArg Subtype.val (Φ.symm.injOn hw.1.1 hw'.1.1 e)
  · obtain ⟨w, -, e, ew⟩ := hf _ (mem_ball_self hr)
    rw [ew, Subtype.ext e]
    exact Φ.left_inv hΦ
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, -, ew⟩ := hf v hv
    rw [ew]
    exact interior_subset hw.1.2

/-- **The sphere of a ball.** -/
theorem isBallPair_cutSphere [T2Space X] (hX : TopManifold.IsTopologicalManifold 3 X) {x₀ : X}
    (hx₀ : x₀ ∈ D.cut) :
    IsBallPair (ℂ × ℝ) (connectedComponentIn D.cut x₀) D.cutSphere := by
  classical
  obtain ⟨a⟩ := D.nonempty_homeomorph_ball x₀ hx₀
  obtain ⟨φ, hφ⟩ := Convex.exists_homeomorph_of_finrank_eq
    (E := EuclideanSpace ℝ (Fin 3)) (F := ℂ × ℝ) (by simp [Complex.finrank_real_complex])
    (convex_closedBall 0 1) (isCompact_closedBall 0 1)
    (by simp [interior_closedBall (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero])
    (convex_closedBall (0 : ℂ × ℝ) 1) (isCompact_closedBall 0 1)
    (by simp [interior_closedBall (0 : ℂ × ℝ) one_ne_zero])
  simp only [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm] at hφ
  change ↥(connectedComponentIn D.cut x₀) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 at a
  refine ⟨a.trans φ, fun y => ?_⟩
  rw [Homeomorph.trans_apply, ← hφ]
  constructor
  · rintro (h | h)
    · obtain ⟨i, b, z, e⟩ := mem_iUnion₂.1 h
      exact norm_eq_one_of_slab a y e.symm
    · exact norm_eq_one_of_mem_boundary a y h
  · intro hn
    by_contra hy
    obtain ⟨U, f, v, hU, hfc, hfi, hv, hfv, hpre, hfcut⟩ :=
      exists_open_piece hX (connectedComponentIn_subset _ _ y.2) hy
    have hsub : f '' U ⊆ connectedComponentIn D.cut x₀ := by
      rw [connectedComponentIn_eq y.2]
      exact hpre.subset_connectedComponentIn ⟨v, hv, hfv⟩ hfcut
    let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun w =>
      if h : w ∈ U then (a ⟨f w, hsub ⟨w, h, rfl⟩⟩ : EuclideanSpace ℝ (Fin 3)) else 0
    have hgc : ContinuousOn g U := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp (a.continuous.comp ((hfc.domRestrict).subtype_mk
        fun w : U => hsub ⟨w, w.2, rfl⟩))).congr fun w => ?_
      simp only [domRestrict_apply, Function.comp_apply, g, dif_pos w.2]
    have hgi : InjOn g U := fun w hw w' hw' e => by
      simp only [g, dif_pos hw, dif_pos hw'] at e
      exact hfi hw hw' (congrArg Subtype.val (a.injective (Subtype.ext e)))
    have himg : g '' U ⊆ closedBall 0 1 := by
      rintro _ ⟨w, hw, rfl⟩
      simp only [g, dif_pos hw]
      exact (a _).2
    have hmem : g v ∈ interior (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      interior_maximal himg (Brouwer.isOpen_image_of_injOn hU hgc hgi) ⟨v, hv, rfl⟩
    rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at hmem
    have : g v = (a y : EuclideanSpace ℝ (Fin 3)) := by
      simp only [g, dif_pos hv]
      exact congrArg (fun q => (a q : EuclideanSpace ℝ (Fin 3))) (Subtype.ext hfv)
    rw [this] at hmem
    exact hmem.ne hn

/-- **Every ball holds a side**, when there is a disc. -/
theorem exists_side_mem [T2Space X] [ConnectedSpace X]
    (hX : TopManifold.IsTopologicalManifold 3 X) (hm : 0 < m) {x₀ : X} (hx₀ : x₀ ∈ D.cut) :
    ∃ i b, range (D.side i b) ⊆ connectedComponentIn D.cut x₀ := by
  by_contra hno
  push Not at hno
  set B := connectedComponentIn D.cut x₀ with hB
  have hside : ∀ i b z, D.side i b z ∉ B := by
    intro i b z h
    refine hno i b ?_
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) := isPreconnected_iff_preconnectedSpace.1
      (convex_closedBall (0 : ℂ) 1).isPreconnected
    rw [hB, connectedComponentIn_eq h]
    exact (isPreconnected_range (continuous_side i b)).subset_connectedComponentIn
      (mem_range_self z) (range_subset_iff.2 fun _ => side_mem_cut i b _)
  have := TopManifold.IsTopologicalManifold.locallyPathConnectedSpace hX
  have hBo : IsOpen B := isOpen_iff_mem_nhds.2 fun y hy => by
    have hint : y ∈ interior D.cut := mem_interior_cut (connectedComponentIn_subset _ _ hy)
      fun i b z e => hside i b z (e ▸ hy)
    refine mem_of_superset (isOpen_interior.connectedComponentIn.mem_nhds
      (mem_connectedComponentIn hint)) ?_
    rw [hB, connectedComponentIn_eq hy]
    exact connectedComponentIn_mono _ interior_subset
  have hBc : IsClosed B := by
    rw [hB, connectedComponentIn_eq_image hx₀]
    exact isClosed_cut.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hBu : B = univ := IsClopen.eq_univ ⟨hBc, hBo⟩ ⟨x₀, mem_connectedComponentIn hx₀⟩
  exact hside ⟨0, hm⟩ true ⟨0, mem_closedBall_self zero_le_one⟩ (hBu ▸ mem_univ _)

/-- There are finitely many balls. -/
theorem finite_balls [T2Space X] [ConnectedSpace X]
    (hX : TopManifold.IsTopologicalManifold 3 X) (hm : 0 < m) :
    (connectedComponentIn D.cut '' D.cut).Finite := by
  refine (finite_range fun w : Fin m × Bool =>
    connectedComponentIn D.cut (D.side w.1 w.2 ⟨0, mem_closedBall_self zero_le_one⟩)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, b, hib⟩ := exists_side_mem hX hm hx
  exact ⟨(i, b), (connectedComponentIn_eq (hib (mem_range_self _))).symm⟩

end SkeinStructure.Guts.DiscSystem

end
