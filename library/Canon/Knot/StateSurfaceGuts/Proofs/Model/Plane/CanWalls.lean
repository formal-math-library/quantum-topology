/-
The walls of the cans beside the lower balls.
-/
import Canon.Knot.StateSurface.Proofs.Exterior
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.FaceTree
import Canon.Knot.StateSurfaceGuts.Proofs.Model.LiftCut
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.LowerCans
import Canon.Lemmas.SkeinStructure.StateSurface.ExteriorManifold

/-!
# The walls of the cans in the cut exterior

Beside a side `true` of a disc the inside of the cut exterior is under a can just when the face is
inside its circle. Under the levels of the slabs the wall of a can with a thin collar on one side
lifts to the cut exterior, and the lift of the wall is connected and off the open slabs. So the
edges of the sides `true` at the wall of one can on one side have one face.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem.vertProj_mem_openDisc_iff`
* `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem.openDisc_iff_of_sideBall_eq`
* `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem.face_side_eq_of_circle`
-/

open Set Topology Metric Filter Manifold3
open scoped Manifold

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} {X : BoxSystem D} {K : Set (EuclideanSpace ℝ (Fin 2))}
  {r R s : ℝ}

/-- The straight parts of the leaves are high. -/
theorem le_bend_height (hr : r ∈ Ioo 0 outer) {p t l : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1)
    (hl : l ∈ Icc (0 : ℝ) 1) : -(3 / 4) ≤ (bend bandProfile r crossingWidth p t l).2.2 := by
  set τ := innerParam crossingWidth p t
  set ρ := (1 - l) * innerRadius r τ + l * outer with hρdef
  obtain ⟨e1, e2⟩ := innerRadius_mem hr.2 τ
  have hρ : 0 ≤ ρ ∧ ρ ≤ outer := by
    constructor <;> simp only [hρdef] <;> nlinarith [hl.1, hl.2, hr.1]
  have h4 : ((bend bandProfile r crossingWidth p t l).2.1 + p) ^ 2 +
      ((bend bandProfile r crossingWidth p t l).2.2 + bandProfile p) ^ 2 =
      (ρ * halfLength (bandProfile p) p) ^ 2 := sectionPoint_dist_sq _ _ _ _
  have hL0 := (halfLength_pos (isHeight_bandProfile.ne_zero p)).le
  have h5 : (ρ * halfLength (bandProfile p) p) ^ 2 ≤ (5 / 16) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hρ.1 hL0) ((mul_le_mul hρ.2
      (isHeight_bandProfile.halfLength_le hp) hL0 (by norm_num [outer])).trans
        (by norm_num [outer])) 2
  obtain ⟨z1, -⟩ := abs_le.1 (abs_le_of_sq_le_sq (le_of_add_le_of_nonneg_right
    (h4.trans_le h5) (sq_nonneg _)) (by norm_num))
  linarith [isHeight_bandProfile.le_quarter p]

/-- Inside the box of its size a level is above its floor. -/
theorem floor_le_of_mem_levelSet (hr : r ∈ Ioo 0 outer) (hs : s ∈ Ioo (-1 : ℝ) 1)
    {P : EuclideanSpace ℝ (Fin 3)} (hP : P ∈ X.levelSet K r R s) (hq : ‖vertProj P‖ < R + s)
    (hz : -(R + s) < P 2) : SkeinStructure.Guts.BoxLeaf.floor (2 + s) ≤ P 2 := by
  have hlift : ∀ {a : EuclideanSpace ℝ (Fin 2)} {z : ℝ}, lift a z 2 = z := fun {a z} => by
    simp [lift]
  rcases hP with ⟨q, -, rfl⟩ | ⟨-, q, z, rfl, ⟨he, -⟩ | ⟨-, he⟩⟩
  rotate_left
  · rw [vertProj_lift] at hq
    exact absurd he hq.ne
  · rw [hlift] at hz
    exact absurd he hz.ne'
  by_cases h : ∃ P, X.IsCollar K q P
  swap
  · push Not at h
    rw [X.levelMap_of_forall_not h, hlift]
  obtain ⟨⟨x, p, t⟩, hP⟩ := h
  obtain ⟨-, hp, ht, -⟩ := id hP
  simp only at hp ht
  rw [X.levelMap_of_isCollar hP, boxSpace, hlift]
  rcases lt_or_ge 2 |t| with h2 | h2
  · rw [levelPoint_of_lt h2]
  rw [levelPoint_of_le h2]
  have hl0 : 0 ≤ leafParam t := by rw [leafParam_of_le h2]; linarith [ht.1]
  rcases le_or_gt (leafParam t) 1 with h1 | h1
  · rw [point_of_le_one h1]
    exact (floor_lt hs).le.trans (le_bend_height hr hp ⟨hl0, h1⟩)
  · rw [point_of_one_lt h1, ← floor_leafOf hs t]
    have hk := (knee_height_mem isHeight_bandProfile hp (leafOf_mem_width hs t)).1
    have hl2 : leafParam t ≤ 2 := min_le_left _ _
    nlinarith

variable {S : X.StateDiscs}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {Y : Type} [TopologicalSpace Y] {π : Y → E}
  {P : Set Y} {m : ℕ} {Ds : SkeinStructure.Guts.DiscSystem P m}
  {face : Fin m → Set (EuclideanSpace ℝ (Fin 2))}
  (hPS : X.IsPlaneSystem (fun v => (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) r R Ds face)
  (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' S.canSurface (1 / 4) one_pos) E)
  (hround : ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
    (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖))
  (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) π)
  (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R)
  (hfr : frontier (X.underBody r R 0) ⊆
    S.canSurface (1 / 4) one_pos ∪ X.plugs r ∪ ⋃ K, ⋃ (_ : X.IsFace K), X.levelSet K r R 0)

include hπ in
/-- A point of a ball beside a side is a limit of its points off the boundary, which form a
connected set. -/
theorem exists_connected_dense_sideBall (i : Fin m) (b : Bool) :
    IsPreconnected (Ds.sideBall i b \ TopManifold.boundary 3 Y) ∧
      Ds.sideBall i b ⊆ closure (Ds.sideBall i b \ TopManifold.boundary 3 Y) := by
  have := hπ.1
  obtain ⟨W, hWA, hW, hWb, hWd⟩ := Guts.exists_connected_dense_piece hπ.2.1
    Ds.isOpenEmbedding_slab Ds.disjoint_range (Ds.side_mem_cut i b 0)
  have hsub : W ⊆ Ds.sideBall i b \ TopManifold.boundary 3 Y := fun w hw => ⟨hWA hw, hWb w hw⟩
  exact ⟨hW.isPreconnected.subset_closure hsub (sdiff_subset.trans hWd),
    hWd.trans (closure_mono hsub)⟩

include hPS hE hround hπ hr hR hfr in
/-- Off the boundary a ball beside a side `true` is below the plane and off the surface. -/
theorem IsPlaneSystem.exists_neg_of_mem_sideBall (i : Fin m) {u : Y}
    (hu : u ∈ Ds.sideBall i true \ TopManifold.boundary 3 Y) :
    ∃ Q ∈ {Q : EuclideanSpace ℝ (Fin 3) | Q 2 < 0} \ S.canSurface (1 / 4) one_pos,
      Knot.stereoInv Q = (π u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨Q, hQ, hQu⟩ := (hPS.sideBall_over_or_outside hE hround hπ hr hR hfr i).1 u hu.1
  have hQF : Q ∉ S.canSurface (1 / 4) one_pos := fun h =>
    hu.2 (hπ.2.2.2.2.2.1 ⟨Q, h, hQu⟩)
  exact ⟨Q, ⟨X.underBody_neg S hr (by norm_num) hQ hQF, hQF⟩, hQu⟩

include hPS hE hround hπ hr hR hfr in
/-- **Beside a side `true` the points over the floors are inside a circle with the face.** -/
theorem IsPlaneSystem.vertProj_mem_openDisc_iff (i : Fin m) (j : Fin S.count) {u : Y}
    (hu : u ∈ Ds.sideBall i true \ TopManifold.boundary 3 Y) {Q : EuclideanSpace ℝ (Fin 3)}
    (hQ : Knot.stereoInv Q = (π u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hQz : -3 < Q 2) :
    vertProj Q ∈ S.openDisc j ↔ face i ⊆ S.openDisc j := by
  set g : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun v => π v
  have hgc : Continuous g := continuous_subtype_val.comp hπ.2.2.1
  obtain ⟨hV, hVd⟩ := exists_connected_dense_sideBall hπ i true (Ds := Ds)
  set V := Ds.sideBall i true \ TopManifold.boundary 3 Y
  obtain ⟨q, hqK, hqd, hqR⟩ := (hPS.isFace i).exists_mem_notMem_wideDiamonds S hR
  obtain ⟨w, hw⟩ := hPS.exists_side_point hqK hqd hqR true
  have hO : IsOpen {Q : EuclideanSpace ℝ (Fin 3) | vertProj Q ∈ face i ∧ -3 < Q 2} :=
    ((hPS.isFace i).isOpen.preimage continuous_vertProj).inter
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 2))
  obtain ⟨u₀, hu₀O, hu₀⟩ := _root_.mem_closure_iff.1
    (hVd (range_side_subset_sideBall hπ i true (mem_range_self w))) _
    ((Knot.isOpenEmbedding_stereoInv.isOpenMap _ hO).preimage hgc)
    ⟨_, ⟨by rw [vertProj_lift]; exact hqK, by
      simp [lift, SkeinStructure.Guts.BoxLeaf.floor, speed]; norm_num⟩, hw.symm⟩
  obtain ⟨Q₀, ⟨hQ₀K, hQ₀z⟩, hQ₀⟩ := hu₀O
  have hsub : g '' V ⊆ range Knot.stereoInv := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨Q', -, e⟩ := hPS.exists_neg_of_mem_sideBall hE hround hπ hr hR hfr i hv
    exact ⟨Q', e⟩
  have hA : IsPreconnected (Knot.stereoInv ⁻¹' (g '' V)) :=
    (hV.image g hgc.continuousOn).preimage_of_isOpenMap Knot.stereoInv_injective
      Knot.isOpenEmbedding_stereoInv.isOpenMap hsub
  have hAsub : Knot.stereoInv ⁻¹' (g '' V) ⊆
      {Q : EuclideanSpace ℝ (Fin 3) | Q 2 < 0} \ S.canSurface (1 / 4) one_pos := by
    rintro Q' ⟨v, hv, e⟩
    obtain ⟨Q'', h, e'⟩ := hPS.exists_neg_of_mem_sideBall hE hround hπ hr hR hfr i hv
    exact Knot.stereoInv_injective (e'.trans e) ▸ h
  have hiff := S.mem_underCan_iff_of_isPreconnected j hA hAsub
    (show Q ∈ Knot.stereoInv ⁻¹' (g '' V) from ⟨u, hu, hQ.symm⟩)
    (show Q₀ ∈ Knot.stereoInv ⁻¹' (g '' V) from ⟨u₀, hu₀, hQ₀.symm⟩)
  have habove : ∀ {Q : EuclideanSpace ℝ (Fin 3)}, -3 < Q 2 →
      (Q ∈ S.underCan j ↔ vertProj Q ∈ S.openDisc j) := fun {Q} h =>
    ⟨fun h' => h'.1, fun h' => ⟨h', by linarith [S.depth_nonneg j (vertProj Q)]⟩⟩
  rw [habove hQz, habove hQ₀z] at hiff
  refine hiff.trans ⟨fun h => ?_, fun h => h hQ₀K⟩
  -- the face is off the circle
  have hoff : face i ⊆ S.openDisc j ∪ (S.disc j)ᶜ := fun y hy => by
    by_cases hd : y ∈ S.disc j
    swap
    · exact Or.inr hd
    obtain ⟨v, hv, rfl⟩ := hd
    rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with hv' | hv'
    · exact Or.inl ⟨v, mem_ball_zero_iff.2 hv', rfl⟩
    · exact absurd (Or.inl (S.circle_subset j ⟨v, mem_sphere_zero_iff_norm.2 hv', rfl⟩))
        ((hPS.isFace i).subset_compl hy)
  refine ((hPS.isFace i).isConnected.isPreconnected.subset_or_subset
    ((S.param j).isOpenMap _ isOpen_ball) (S.isCompact_disc j).isClosed.isOpen_compl
    (disjoint_compl_right.mono_left (S.openDisc_subset_disc j)) hoff).resolve_right fun h' => ?_
  exact h' hQ₀K (S.openDisc_subset_disc j h)

include hPS hE hround hπ hr hR hfr in
/-- Faces whose sides `true` have one ball are inside the same circles. -/
theorem IsPlaneSystem.openDisc_iff_of_sideBall_eq {i i' : Fin m}
    (h : Ds.sideBall i true = Ds.sideBall i' true) (j : Fin S.count) :
    face i ⊆ S.openDisc j ↔ face i' ⊆ S.openDisc j := by
  set g : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun v => π v
  obtain ⟨-, hVd⟩ := exists_connected_dense_sideBall hπ i true (Ds := Ds)
  obtain ⟨q, hqK, hqd, hqR⟩ := (hPS.isFace i).exists_mem_notMem_wideDiamonds S hR
  obtain ⟨w, hw⟩ := hPS.exists_side_point hqK hqd hqR true
  have hO : IsOpen {Q : EuclideanSpace ℝ (Fin 3) | -3 < Q 2} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 2)
  obtain ⟨u, ⟨Q, hQz, hQu⟩, hu⟩ := _root_.mem_closure_iff.1
    (hVd (range_side_subset_sideBall hπ i true (mem_range_self w))) (g ⁻¹' (Knot.stereoInv '' _))
    ((Knot.isOpenEmbedding_stereoInv.isOpenMap _ hO).preimage
      (continuous_subtype_val.comp hπ.2.2.1))
    ⟨_, (by simp [lift, SkeinStructure.Guts.BoxLeaf.floor, speed]; norm_num :
      lift q (SkeinStructure.Guts.BoxLeaf.floor (2 + if (true : Bool) then -(1 / 2) else 1 / 2)) ∈
        {Q : EuclideanSpace ℝ (Fin 3) | -3 < Q 2}), hw.symm⟩
  exact (hPS.vertProj_mem_openDisc_iff hE hround hπ hr hR hfr i j hu hQu hQz).symm.trans
    (hPS.vertProj_mem_openDisc_iff hE hround hπ hr hR hfr i' j (h ▸ hu) hQu hQz)

/-- Near a state circle there is no other. -/
theorem StateDiscs.exists_collar (S : X.StateDiscs) (j : Fin S.count) :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 2), ∀ w : ℂ, ‖w‖ ∈ Icc (1 - η) (1 + η) → ‖w‖ ≠ 1 →
      S.param j w ∉ X.stateCurves := by
  set N : Set ℝ := (fun w : ℂ => ‖w‖) '' ⋃ k ∈ {k | k ≠ j}, (S.param j).symm '' S.circle k
  have hN : IsCompact N := ((Set.toFinite _).isCompact_biUnion fun k _ =>
    ((isCompact_sphere (0 : ℂ) 1).image (S.param k).continuous).image
      (S.param j).symm.continuous).image continuous_norm
  have h1 : (1 : ℝ) ∉ N := by
    rintro ⟨w, hw, h1⟩
    obtain ⟨k, hk, y, hy, rfl⟩ := mem_iUnion₂.1 hw
    exact disjoint_left.1 (S.disjoint hk) hy
      ⟨(S.param j).symm y, mem_sphere_zero_iff_norm.2 h1, (S.param j).apply_symm_apply y⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hN.isClosed.isOpen_compl.mem_nhds h1)
  refine ⟨min (ε / 2) (1 / 4), ⟨lt_min (by linarith) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩, fun w hw hw1 hc => ?_⟩
  rw [← S.iUnion_eq] at hc
  obtain ⟨k, v, hv, hvw⟩ := mem_iUnion.1 hc
  rcases eq_or_ne k j with rfl | hk
  · exact hw1 ((S.param k).injective hvw ▸ mem_sphere_zero_iff_norm.1 hv)
  refine hball (show ‖w‖ ∈ ball 1 ε from ?_)
    ⟨w, mem_biUnion hk ⟨_, ⟨v, hv, hvw⟩, (S.param j).symm_apply_apply w⟩, rfl⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hw.1, hw.2, min_le_left (ε / 2) (1 / 4)]

variable (hF : D.IsAllAStateSurface L (S.canSurface (1 / 4) one_pos)) (hclear : Eᶜ ⊆ X.clearNhd)

include hE hπ hF hclear in
/-- **A wall of a can with a collar on one side lifts to the cut exterior.** -/
theorem StateDiscs.exists_wallLift (j : Fin S.count) (inside : Bool) {η : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2))
    (hoff : ∀ w : ℂ, ‖w‖ ∈ Icc (1 - η) (1 + η) → ‖w‖ ≠ 1 → S.param j w ∉ X.stateCurves) :
    ∃ Λ : C(↥(Icc (0 : ℝ) η ×ˢ Icc (-Real.pi) Real.pi ×ˢ Icc (-2 : ℝ) (-(3 / 4))), Y), ∀ k,
      (π (Λ k) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.stereoInv (lift (S.param j
        (((1 + (if inside then -1 else 1) * k.1.1 : ℝ) : ℂ) * Complex.exp (k.1.2.1 * Complex.I)))
          k.1.2.2) := by
  set Dom : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) η ×ˢ Icc (-Real.pi) Real.pi ×ˢ Icc (-2 : ℝ) (-(3 / 4))
  set σ : ℝ := if inside then -1 else 1 with hσ
  set F := S.canSurface (1 / 4) one_pos
  set wof : ↥Dom → ℂ := fun k => ((1 + σ * k.1.1 : ℝ) : ℂ) * Complex.exp (k.1.2.1 * Complex.I)
    with hwof
  set Q : ↥Dom → EuclideanSpace ℝ (Fin 3) := fun k => lift (S.param j (wof k)) k.1.2.2
  have hQc : Continuous Q := liftHomeo.continuous.comp
    (((S.param j).continuous.comp (by fun_prop)).prodMk (by fun_prop))
  have hQE : ∀ k, Knot.stereoInv (Q k) ∈ E := fun k => by
    by_contra h
    obtain ⟨P, hP, e⟩ := hclear h
    refine hP (Knot.stereoInv_injective e ▸ Or.inl ?_)
    simpa [Q, lift] using k.2.2.2.2
  let Φ : ↥Dom → E := fun k => ⟨Knot.stereoInv (Q k), hQE k⟩
  have hΦ : Continuous Φ := (Knot.continuous_stereoInv.comp hQc).subtype_mk _
  have hnorm : ∀ k, ‖wof k‖ = 1 + σ * k.1.1 := fun k => by
    rw [hwof, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg]
    obtain ⟨h0, h1⟩ := k.2.1
    simp only [hσ]
    split_ifs <;> linarith [hη.2]
  set K₀ : Set ↥Dom := {k | 0 < k.1.1}
  have hoffΦ : ∀ k ∈ K₀, Φ k ∉ (Subtype.val ⁻¹' (Knot.stereoInv '' F) : Set E) := by
    rintro k (hk : 0 < k.1.1) ⟨P, hP, e⟩
    obtain rfl : P = Q k := Knot.stereoInv_injective e
    obtain ⟨⟨h0, h1⟩, -, h3, h4⟩ := k.2
    rcases (S.mem_canSurface_iff one_pos).1 hP with ⟨hc, -⟩ | ⟨l, -, hl⟩ | ⟨x, hx⟩
    · refine hoff _ ?_ ?_ hc <;> rw [hnorm] <;> simp only [hσ] <;> split_ifs <;>
        (try constructor) <;> linarith
    · linarith [S.depth_nonneg l (S.param j (wof k))]
    · obtain ⟨p, hp, u, hu, e'⟩ := X.exists_boxSpace_of_mem_band x hx
      obtain ⟨-, e2⟩ := lift_inj.1 e'
      simp only at e2
      nlinarith [isHeight_bandProfile.nonneg p, isHeight_bandProfile.le_quarter p, hu.1, hu.2]
  have hDom : Convex ℝ Dom := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have hd : Dense K₀ := by
    rw [Subtype.dense_iff]
    intro a ha
    have hseg : Tendsto (fun c : ℝ => ((1 - c) * a.1 + c * η, a.2)) (𝓝[>] 0) (𝓝 a) :=
      (Continuous.tendsto' (by fun_prop) 0 a (by simp)).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hseg ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with c hc
    have hpos : 0 < (1 - c) * a.1 + c * η := by nlinarith [ha.1.1, hc.1, hc.2, hη.1]
    exact ⟨⟨((1 - c) * a.1 + c * η, a.2), ⟨hpos.le, by nlinarith [ha.1.2, hc.1, hc.2]⟩, ha.2⟩,
      hpos, rfl⟩
  have hM := isTopologicalManifold_exterior hE
  have := hM.t2Space
  have := compactSpace_exterior hE
  obtain ⟨Λ, hΛ⟩ := exists_lift_cut_of_preconnected hM
    (((S.isCompact_canSurface one_pos).image Knot.continuous_stereoInv).isClosed.preimage
      continuous_subtype_val)
    (exists_sideChart_allAStateSurface hF hE) hπ hΦ hd hoffΦ fun k _ W hW => by
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hW
      refine ⟨ball k ε, ball_mem_nhds k hε, hsub, ?_⟩
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      have himg : Subtype.val '' (ball k ε ∩ K₀) =
          (ball (k : ℝ × ℝ × ℝ) ε ∩ Dom) ∩ {a | 0 < a.1} := by
        ext a
        constructor
        · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
          exact ⟨⟨h1, a.2⟩, h2⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨a, h2⟩, ⟨h1, h3⟩, rfl⟩
      rw [himg]
      exact (((convex_ball _ _).inter hDom).inter ((convex_Ioi (0 : ℝ)).linear_preimage
        (LinearMap.fst ℝ ℝ (ℝ × ℝ)))).isPreconnected
  exact ⟨Λ, fun k => congrArg Subtype.val (hΛ k)⟩

include hPS hE hround hπ hr hR hfr hF hclear in
/-- **The edges at the wall of one can on one side have one face.** -/
theorem IsPlaneSystem.face_side_eq_of_circle
    (hP : P = π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)))
    (j : Fin S.count) {i i' : Fin m} {w w' : closedBall (0 : ℂ) 1}
    {q q' : EuclideanSpace ℝ (Fin 2)} {z z' : ℝ} (hq : q ∈ S.circle j) (hq' : q' ∈ S.circle j)
    (hz : z ∈ Ioc (-2 : ℝ) (SkeinStructure.Guts.BoxLeaf.floor (3 / 2)))
    (hz' : z' ∈ Ioc (-2 : ℝ) (SkeinStructure.Guts.BoxLeaf.floor (3 / 2)))
    (hw : (π (Ds.side i true w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Knot.stereoInv (lift q z))
    (hw' : (π (Ds.side i' true w') : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Knot.stereoInv (lift q' z'))
    (hside : face i ⊆ S.openDisc j ↔ face i' ⊆ S.openDisc j) :
    Ds.face (Ds.side i true w) = Ds.face (Ds.side i' true w') := by
  classical
  obtain ⟨-, hY, hc, -, hinj, hsub, -, -⟩ := id hπ
  have := hY.t2Space
  set F := S.canSurface (1 / 4) one_pos
  set g : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun v => π v
  have hgc : Continuous g := continuous_subtype_val.comp hc
  set f₀ := SkeinStructure.Guts.BoxLeaf.floor (3 / 2) with hf₀
  have hf₀' : f₀ < -(3 / 4) ∧ -2 < f₀ := by
    constructor <;> simp only [hf₀, SkeinStructure.Guts.BoxLeaf.floor, speed] <;> norm_num
  set inside : Bool := decide (face i ⊆ S.openDisc j) with hin
  obtain ⟨η, hη, hoff⟩ := S.exists_collar j
  obtain ⟨Λ, hΛ⟩ := StateDiscs.exists_wallLift hE hπ hF hclear j inside hη hoff
  have : CompactSpace ↥(Icc (0 : ℝ) η ×ˢ Icc (-Real.pi) Real.pi ×ˢ Icc (-2 : ℝ) (-(3 / 4))) :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  -- the sheet at the circle
  set sheet : Set Y := Λ '' {k | k.1.1 = 0 ∧ k.1.2.2 ≤ f₀} with hsheet
  have hsheetc : IsPreconnected sheet := by
    refine IsPreconnected.image ?_ _ Λ.continuous.continuousOn
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert (isPreconnected_singleton (x := (0 : ℝ))).prod
      ((isPreconnected_Icc (a := -Real.pi) (b := Real.pi)).prod
        (isPreconnected_Icc (a := (-2 : ℝ)) (b := f₀)))
      using 1
    ext ⟨a, b, c⟩
    constructor
    · rintro ⟨k, ⟨h1, h2⟩, e⟩
      rw [← e]
      exact ⟨h1, k.2.2.1, k.2.2.2.1, h2⟩
    · rintro ⟨rfl : a = 0, hb, hc⟩
      exact ⟨⟨(0, b, c), ⟨le_rfl, hη.1.le⟩, hb, hc.1, hc.2.trans hf₀'.1.le⟩, ⟨rfl, hc.2⟩, rfl⟩
  have hsheet : sheet ⊆ P ∩ Ds.cut := by
    rintro _ ⟨k, ⟨hk0, hkz⟩, rfl⟩
    have hk := hΛ k
    simp only [hk0, mul_zero, add_zero, Complex.ofReal_one, one_mul] at hk
    set y := S.param j (Complex.exp (k.1.2.1 * Complex.I))
    have hy : y ∈ S.circle j :=
      ⟨_, mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I _), rfl⟩
    refine ⟨hP ▸ ⟨_, (S.mem_canSurface_iff one_pos).2 (Or.inl ⟨S.circle_subset j hy, ?_, ?_⟩),
      hk.symm⟩, ?_⟩
    · linarith [k.2.2.2.1]
    · linarith [k.2.2.2.2]
    rintro l ⟨⟨v, t⟩, ht, e⟩
    have hmem : g (Λ k) ∈ g '' (Ds.slab l '' {p | p.2 = t}) :=
      mem_image_of_mem _ ⟨(v, t), rfl, e⟩
    rw [hPS.image_level l t] at hmem
    obtain ⟨Q', hQ', e'⟩ := hmem
    obtain rfl := Knot.stereoInv_injective (e'.trans hk)
    obtain ⟨s1, s2⟩ := slabLevel_mem t
    have hs : -(1 / 2) < slabLevel t := by
      have ht' : |t| < 1 := abs_lt.2 ht
      rw [slabLevel, lt_div_iff₀ (by positivity)]
      linarith [le_abs_self t]
    have hyR : ‖y‖ ≤ R - 1 := mem_closedBall_zero_iff.1
      (hR.2.1 (S.stateCurves_subset_planeTrace (S.circle_subset j hy)))
    have hz2 : lift y k.1.2.2 2 = k.1.2.2 := by simp [lift]
    have h := floor_le_of_mem_levelSet hr (slabLevel_mem t) hQ' (by rw [vertProj_lift]; linarith)
      (by rw [hz2]; linarith [k.2.2.2.1, hR.1])
    rw [hz2] at h
    have : f₀ < SkeinStructure.Guts.BoxLeaf.floor (2 + slabLevel t) := by
      simp only [hf₀, SkeinStructure.Guts.BoxLeaf.floor, speed,
        abs_of_pos (show 0 < 2 + slabLevel t by linarith),
        abs_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)]
      linarith
    linarith
  -- the edge points are on the sheet
  have key : ∀ {i w q z}, q ∈ S.circle j → z ∈ Ioc (-2 : ℝ) f₀ →
      g (Ds.side i true w) = Knot.stereoInv (lift q z) →
      (face i ⊆ S.openDisc j ↔ inside = true) → Ds.side i true w ∈ sheet := by
    intro i w q z hq hz hw hins
    obtain ⟨-, hVd⟩ := exists_connected_dense_sideBall hπ i true (Ds := Ds)
    set O : Set (EuclideanSpace ℝ (Fin 3)) := {Q | ‖(S.param j).symm (vertProj Q)‖ ∈
      Ioo (1 - η) (1 + η) ∧ Q 2 ∈ Ioo (-2 : ℝ) (-(3 / 4))}
    have hO : IsOpen O := (isOpen_Ioo.preimage
      (((S.param j).symm.continuous.comp continuous_vertProj).norm)).inter
        (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 2))
    have hmem : Ds.side i true w ∈ g ⁻¹' (Knot.stereoInv '' O) := by
      refine ⟨_, ⟨?_, ?_⟩, hw.symm⟩
      · obtain ⟨v, hv, rfl⟩ := hq
        rw [vertProj_lift, Homeomorph.symm_apply_apply, mem_sphere_zero_iff_norm.1 hv]
        exact ⟨by linarith [hη.1], by linarith [hη.1]⟩
      · simp only [lift]
        exact ⟨hz.1, by simpa using hz.2.trans_lt hf₀'.1⟩
    have hcl : Ds.side i true w ∈ closure (range Λ) := by
      have hN := (Knot.isOpenEmbedding_stereoInv.isOpenMap _ hO).preimage hgc
      refine closure_mono ?_ (hN.inter_closure
        ⟨hmem, hVd (range_side_subset_sideBall hπ i true (mem_range_self w))⟩)
      rintro u ⟨⟨Q, ⟨hQn, hQz⟩, hQu⟩, hu⟩
      set v := (S.param j).symm (vertProj Q)
      have hiff := hPS.vertProj_mem_openDisc_iff hE hround hπ hr hR hfr i j hu hQu
        (by linarith [hQz.1])
      have hin' : ‖v‖ < 1 ↔ inside = true := by
        rw [← hins, ← hiff]
        exact ⟨fun h => ⟨v, mem_ball_zero_iff.2 h, (S.param j).apply_symm_apply _⟩,
          fun ⟨v', hv', e⟩ => by
            rw [show v = v' from (S.param j).symm_apply_eq.2 e.symm]
            exact mem_ball_zero_iff.1 hv'⟩
      have hne : ‖v‖ ≠ 1 := fun h => by
        refine hu.2 (hsub ⟨Q, ?_, hQu⟩)
        rw [show Q = lift (vertProj Q) (Q 2) from (liftHomeo.apply_symm_apply Q).symm]
        exact (S.mem_canSurface_iff one_pos).2 (Or.inl ⟨S.circle_subset j
          ⟨v, mem_sphere_zero_iff_norm.2 h, (S.param j).apply_symm_apply _⟩,
          by linarith [hQz.1], by linarith [hQz.2]⟩)
      set τ : ℝ := (if inside then -1 else 1) * (‖v‖ - 1) with hτ
      have hτI : τ ∈ Icc 0 η := by
        obtain ⟨n1, n2⟩ := hQn
        rcases lt_or_gt_of_ne hne with h | h
        · rw [hτ, if_pos (hin'.1 h)]
          constructor <;> linarith
        · have hfalse : ¬ inside = true := fun h' => (hin'.2 h').not_gt h
          rw [hτ, if_neg hfalse]
          constructor <;> linarith
      refine ⟨⟨(τ, Complex.arg v, Q 2),
        hτI, ⟨(Complex.neg_pi_lt_arg v).le, Complex.arg_le_pi v⟩, hQz.1.le, hQz.2.le⟩, ?_⟩
      have e : g (Λ ⟨(τ, Complex.arg v, Q 2), hτI,
          ⟨(Complex.neg_pi_lt_arg v).le, Complex.arg_le_pi v⟩, hQz.1.le, hQz.2.le⟩) = g u := by
        show (π _ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = g u
        rw [hΛ]
        refine Eq.trans ?_ hQu
        simp only
        have hn : 1 + (if inside then -1 else 1) * τ = ‖v‖ := by
          rw [hτ]; split_ifs <;> ring
        rw [hn, Complex.norm_mul_exp_arg_mul_I, (S.param j).apply_symm_apply]
        exact congrArg _ (liftHomeo.apply_symm_apply Q)
      have e' := Subtype.ext e
      refine hinj (fun h => hu.2 (hsub ?_)) (fun h => hu.2 (hsub h)) e'
      rw [mem_preimage] at h ⊢
      rwa [← e']
    obtain ⟨k, hk⟩ := (isCompact_range Λ.continuous).isClosed.closure_eq ▸ hcl
    obtain ⟨e1, e2⟩ := lift_inj.1 (Knot.stereoInv_injective ((hΛ k).symm.trans (hk ▸ hw)))
    refine ⟨k, ⟨?_, e2 ▸ hz.2⟩, hk⟩
    obtain ⟨v, hv, rfl⟩ := hq
    have hn := congrArg norm ((S.param j).injective e1)
    rw [mem_sphere_zero_iff_norm.1 hv, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs] at hn
    obtain ⟨h0, h1⟩ := k.2.1
    split_ifs at hn <;> rw [abs_of_nonneg (by linarith [hη.2])] at hn <;> linarith
  have h1 := key hq hz hw (by simp [hin])
  have h2 := key hq' hz' hw' (hside.symm.trans (by simp [hin]))
  exact connectedComponentIn_eq (hsheetc.subset_connectedComponentIn h1 hsheet h2)

end SkeinStructure.StateSurface.BoxSystem

end
