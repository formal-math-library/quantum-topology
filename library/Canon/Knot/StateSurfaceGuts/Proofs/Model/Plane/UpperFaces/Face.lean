/-
One upper face sees one node.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Crossing
import Canon.Knot.StateSurfaceGuts.Proofs.Model.CutBalls
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.System
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.UpperFaces.NearCorner
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.UpperFaces.Seen
import Canon.Lemmas.TopManifold.Double

/-!
# One upper face sees one node

Outside the body the node seen is locally constant next to the surface, and next to a boundary
point of a manifold the interior is connected.  So next to each point of an upper face one node is
seen, the same all along the face.  At the near corner `p = t / |t| = σ` of an entered strip it is
the corner `(σ, σ)` of the band.

## Main results

* `TopManifold.IsTopologicalManifold.exists_eventually_eq`
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.exists_seen_eq_on_face`
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.node_eq_of_upperFace_eq`
-/

open Set Filter Topology Metric
open scoped Manifold

noncomputable section

namespace TopManifold

variable {k : ℕ} [NeZero k] {X V : Type*} [TopologicalSpace X]

/-- A function that is locally constant off the boundary near a point takes one value there. -/
theorem IsTopologicalManifold.exists_eventually_eq (hX : IsTopologicalManifold k X) {v : X}
    {h : X → V} (hh : ∀ᶠ y in 𝓝 v, y ∉ TopManifold.boundary k X → ∀ᶠ y' in 𝓝 y, h y' = h y) :
    ∃ a, ∀ᶠ y in 𝓝 v, y ∉ TopManifold.boundary k X → h y = a := by
  obtain ⟨Φ, hv⟩ := hX.exists_halfSpace_chart v
  obtain ⟨G, hG, hGo, hGv⟩ := eventually_nhds_iff.1 hh
  have hO : IsOpen (Φ '' (G ∩ Φ.source)) :=
    Φ.isOpen_image_of_subset_source (hGo.inter Φ.open_source) inter_subset_right
  obtain ⟨O, hOo, hOΦ⟩ := isOpen_induced_iff.1 hO
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hOo (Φ v).1
    (hOΦ.ge (mem_image_of_mem Φ ⟨hGv, hv⟩) : (Φ v) ∈ Subtype.val ⁻¹' O)
  set U : Set (EuclideanSpace ℝ (Fin k)) := ball (Φ v).1 ε ∩ {w | 0 < w 0}
  have hUc : Convex ℝ U := by
    refine (convex_ball _ _).inter (convex_halfSpace_gt ?_ 0)
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have : PreconnectedSpace U := Subtype.preconnectedSpace hUc.isPreconnected
  let up : U → EuclideanHalfSpace k := fun w => ⟨w.1, le_of_lt w.2.2⟩
  have hup : ∀ w : U, up w ∈ Φ.target ∧ Φ.symm (up w) ∈ G ∧
      Φ.symm (up w) ∉ TopManifold.boundary k X := fun w => by
    obtain ⟨y, ⟨hyG, hys⟩, hy⟩ := hOΦ.le (show up w ∈ Subtype.val ⁻¹' O from hball w.2.1)
    rw [← hy, Φ.left_inv hys]
    refine ⟨Φ.map_source hys, hyG, fun hb => ?_⟩
    have h0 := (mem_boundary_iff_of_mem_source Φ hys).1 hb
    rw [hy] at h0
    exact (w.2.2 : (0 : ℝ) < w.1 0).ne' h0
  have hlc : IsLocallyConstant fun w => h (Φ.symm (up w)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_
    obtain ⟨h1, h2, h3⟩ := hup w
    have hc : ContinuousAt (fun w => Φ.symm (up w)) w :=
      (Φ.continuousAt_symm h1).comp (Continuous.subtype_mk continuous_subtype_val _).continuousAt
    exact hc.eventually (hG _ h2 h3)
  by_cases hne : Nonempty U
  swap
  · exact ⟨h v, mem_of_superset (Filter.inter_mem (Φ.open_source.mem_nhds hv)
      ((continuous_subtype_val.continuousAt.comp (Φ.continuousAt hv)).preimage_mem_nhds
        (ball_mem_nhds _ hε))) fun y ⟨hy, hyb⟩ hyI =>
        absurd ⟨⟨(Φ y).1, hyb, lt_of_le_of_ne (Φ y).2 fun e =>
          hyI ⟨Φ, hy, e.symm⟩⟩⟩ hne⟩
  obtain ⟨w₀⟩ := hne
  refine ⟨h (Φ.symm (up w₀)), mem_of_superset (Filter.inter_mem (Φ.open_source.mem_nhds hv)
    ((continuous_subtype_val.continuousAt.comp (Φ.continuousAt hv)).preimage_mem_nhds
        (ball_mem_nhds _ hε))) fun y ⟨hy, hyb⟩ hyI => ?_⟩
  let w : U := ⟨(Φ y).1, hyb, lt_of_le_of_ne (Φ y).2 fun e => hyI ⟨Φ, hy, e.symm⟩⟩
  have := hlc.apply_eq_of_preconnectedSpace w w₀
  rwa [show up w = Φ y from Subtype.ext rfl, Φ.left_inv hy] at this

end TopManifold

namespace SkeinStructure.StateSurface.BoxSystem.StateDiscs

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf SkeinStructure.Guts

variable {n : ℕ} {D : PlaneDiagram n} {X : BoxSystem D} (S : X.StateDiscs) {Q : Type*}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {r R : ℝ}
  {Φ : EuclideanSpace ℝ (Fin 2) → Q} {val : D.crossings → Bool × Bool → Q}
  {N : Set (EuclideanSpace ℝ (Fin 2))} {Y : Type} [TopologicalSpace Y] {P : Set Y}
  {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {m : ℕ} {Ds : DiscSystem P m}

/-- Off surface, plugs and body the node seen is locally constant next to a face that is outside
the body, so **all along such a face one node is seen**. -/
theorem exists_seen_eq_on_face
    (hflat : ∀ i ρ, (∀ x : D.crossings, D i ρ ∉ X.box x '' square) → L i ρ = lift (D i ρ) 0)
    (hbox : ∀ x : D.crossings, IsCrossingBox L.carrier x (X.box x) bandProfile
      fun u => -bandProfile u)
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' S.canSurface (1 / 4) one_pos) E)
    (hr : r ∈ Ioo 0 outer) (hR : S.IsDeep R)
    (hΦ : X.IsNodeReading Φ val N) (hY : TopManifold.IsTopologicalManifold 3 Y)
    (hπ : Continuous π) (hπE : ∀ y, π y ∈ E)
    (hP : ∀ y, y ∈ P → π y ∈ Knot.stereoInv '' S.canSurface (1 / 4) one_pos)
    {y₀ : Y}
    (hout : ∀ v ∈ connectedComponentIn Ds.cut y₀, v ∉ TopManifold.boundary 3 Y →
      π v ∉ Knot.stereoInv '' (S.canSurface (1 / 4) one_pos ∪ X.underBody r R 0 ∪ X.plugs r)) :
    ∃ a, ∀ v ∈ Ds.face y₀, ∀ᶠ y in 𝓝[Ds.cut] v, y ∉ TopManifold.boundary 3 Y →
      X.upperSeen r Φ val (Knot.stereoProj (π y)) = a := by
  set W := S.canSurface (1 / 4) one_pos ∪ X.underBody r R 0 ∪ X.plugs r
  rcases (Ds.face y₀).eq_empty_or_nonempty with h0 | ⟨v₀, hv₀⟩
  · exact ⟨X.upperSeen r Φ val 0, fun v hv => by rw [h0] at hv; exact hv.elim⟩
  have hy₀ : y₀ ∈ P ∩ Ds.cut := connectedComponentIn_nonempty_iff.1 ⟨v₀, hv₀⟩
  set Z := Ds.cut with hZdef
  have hZ : TopManifold.IsTopologicalManifold 3 Z :=
    isTopologicalManifold_compl_slabs hY Ds.isOpenEmbedding_slab Ds.disjoint_range
  have := hZ.t2Space
  have := hZ.locallyPathConnectedSpace
  set C := connectedComponent (⟨y₀, hy₀.2⟩ : Z) with hCdef
  have hCo : IsOpen C := isOpen_connectedComponent
  have hC : ∀ y ∈ C, (y : Y) ∈ connectedComponentIn Z y₀ := fun y hy => by
    rw [connectedComponentIn_eq_image (show y₀ ∈ Z from hy₀.2)]
    exact mem_image_of_mem _ hy
  let f : Z → EuclideanSpace ℝ (Fin 3) := fun y => Knot.stereoProj (π y)
  let g : Z → Q := fun y => X.upperSeen r Φ val (f y)
  have hbd : ∀ y : Z, y ∈ TopManifold.boundary 3 Z ↔
      (y : Y) ∈ TopManifold.boundary 3 Y ∨ ∃ i p, |p.2| = 1 ∧ Ds.slab i p = y :=
    mem_boundary_compl_slabs_iff hY Ds.isOpenEmbedding_slab Ds.disjoint_range
  -- near a point of the surface the node seen is locally constant off the boundary
  have hloc : ∀ v : Z, v ∈ C → (v : Y) ∈ P → ∀ᶠ y : Z in 𝓝 v, (y : Y) ∉ TopManifold.boundary 3 Y →
      ∀ᶠ y' in 𝓝 y, g y' = g y := by
    intro v hvC hvP
    obtain ⟨p, hp, hpv⟩ := hP _ hvP
    have hpL : p ∉ L.carrier := fun hpL => by
      obtain ⟨ν, -, hcore, -, -, hEeq⟩ := id hE
      have h := hπE (v : Y)
      rw [← hpv, hEeq] at h
      rw [Knot.Link.carrier, mem_iUnion] at hpL
      obtain ⟨i, t, rfl⟩ := hpL
      have hi : L.toSphere i t ∈ range (L.toSphere i) := mem_range_self t
      obtain ⟨⟨z, w⟩, (rfl : w = 0), hzw⟩ := (hcore i).symm ▸ hi
      exact h (mem_iUnion.2 ⟨i, (z, 0), by simp, hzw⟩)
    have hg := eventually_upperSeen hflat hbox hr hR hΦ hp hpL
    have hπv : ContinuousAt (fun y : Z => π (y : Y)) v := by fun_prop
    have hev : ∀ᶠ u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 in 𝓝 (π (v : Y)),
        ∃ q, u = Knot.stereoInv q ∧ (q ∈ W ∨
          ∀ᶠ q' in 𝓝 q, X.upperSeen r Φ val q' = X.upperSeen r Φ val q) := by
      rw [← hpv, ← Knot.isOpenEmbedding_stereoInv.map_nhds_eq, eventually_map]
      exact hg.mono fun q hq => ⟨q, rfl, hq⟩
    filter_upwards [hπv.eventually hev, hCo.mem_nhds hvC] with y ⟨q, hq, hq'⟩ hyC hyb
    rcases hq' with hW | hc
    · exact absurd ⟨q, hW, hq.symm⟩ (hout _ (hC y hyC) hyb)
    have hev' : ∀ᶠ u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 in 𝓝 (π (y : Y)),
        X.upperSeen r Φ val (Knot.stereoProj (u : EuclideanSpace ℝ (Fin 4))) =
          X.upperSeen r Φ val q := by
      rw [hq, ← Knot.isOpenEmbedding_stereoInv.map_nhds_eq, eventually_map]
      simpa only [Knot.stereoProj_stereoInv] using hc
    have hπy : ContinuousAt (fun y : Z => π (y : Y)) y := by fun_prop
    filter_upwards [hπy.eventually hev'] with y' hy'
    simp only [g, f]
    rw [hy', hq, Knot.stereoProj_stereoInv]
  -- so next to each such point one node is seen
  have hone : ∀ v : Z, v ∈ C → (v : Y) ∈ P →
      ∃ a, ∀ᶠ y : Z in 𝓝 v, (y : Y) ∉ TopManifold.boundary 3 Y → g y = a := by
    intro v hvC hvP
    obtain ⟨a, ha⟩ := hZ.exists_eventually_eq (v := v) (h := g)
      ((hloc v hvC hvP).mono fun y hy hyb => hy fun h => hyb ((hbd y).2 (Or.inl h)))
    refine ⟨a, ?_⟩
    filter_upwards [hloc v hvC hvP, ha.eventually_nhds] with y hy hya hyb
    obtain ⟨y', ⟨e1, e2⟩, hy'⟩ := mem_closure_iff_nhds.1
      ((TopManifold.dense_compl_boundary_of_forall_exists_chart hZ.exists_halfSpace_chart) y) _
        (Filter.inter_mem (hy hyb) hya)
    exact (e1 : g y' = g y).symm.trans (e2 hy')
  have huniq : ∀ (v : Z) (a b : Q),
      (∀ᶠ y : Z in 𝓝 v, (y : Y) ∉ TopManifold.boundary 3 Y → g y = a) →
      (∀ᶠ y : Z in 𝓝 v, (y : Y) ∉ TopManifold.boundary 3 Y → g y = b) → a = b :=
    fun v a b ha hb => by
    obtain ⟨y, ⟨e1, e2⟩, hy⟩ := mem_closure_iff_nhds.1
      ((TopManifold.dense_compl_boundary_of_forall_exists_chart hZ.exists_halfSpace_chart) v) _
        (Filter.inter_mem ha hb)
    have hy' : (y : Y) ∉ TopManifold.boundary 3 Y := fun h => hy ((hbd y).2 (Or.inl h))
    exact ((e1 hy').symm.trans (e2 hy'))
  -- and the same all along the face
  have hmem : ∀ v ∈ Ds.face y₀, ∃ hv : v ∈ Z, (⟨v, hv⟩ : Z) ∈ C ∧ v ∈ P := fun v hv => by
    obtain ⟨hvP, hvZ⟩ := connectedComponentIn_subset _ _ hv
    refine ⟨hvZ, ?_, hvP⟩
    have h : v ∈ connectedComponentIn Z y₀ :=
      connectedComponentIn_mono _ inter_subset_right hv
    rw [connectedComponentIn_eq_image (show y₀ ∈ Z from hy₀.2)] at h
    obtain ⟨w, hw, e⟩ := h
    rwa [show (⟨v, hvZ⟩ : Z) = w from Subtype.ext e.symm]
  choose hz hzC hzP using hmem
  choose a ha using fun v (hv : v ∈ Ds.face y₀) => hone ⟨v, hz v hv⟩ (hzC v hv) (hzP v hv)
  have : PreconnectedSpace (Ds.face y₀) :=
    Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have hlc : IsLocallyConstant fun v : Ds.face y₀ => a v v.2 := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun v => ?_
    have hc : ContinuousAt (fun u : Ds.face y₀ => (⟨(u : Y), hz u u.2⟩ : Z)) v :=
      (Continuous.subtype_mk continuous_subtype_val _).continuousAt
    filter_upwards [hc.eventually (ha v v.2).eventually_nhds] with u hu
    exact huniq _ _ _ (ha u u.2) hu
  refine ⟨a v₀ hv₀, fun v hv => ?_⟩
  rw [nhdsWithin_eq_map_subtype_coe (hz v hv), eventually_map]
  have e : a v hv = a v₀ hv₀ := hlc.apply_eq_of_preconnectedSpace ⟨v, hv⟩ ⟨v₀, hv₀⟩
  exact e ▸ ha v hv

/-- Next to a near corner of an entered strip an upper face sees the corner of that side. -/
theorem seen_eq_val {face : Fin m → Set (EuclideanSpace ℝ (Fin 2))}
    (hsys : X.IsPlaneSystem π r R Ds face) (hπ : Continuous π)
    (hP : ∀ y, y ∈ P → π y ∈ Knot.stereoInv '' S.canSurface (1 / 4) one_pos)
    (hr : r ∈ Ioo 0 outer) (hR : S.IsDeep R)
    {i : Fin m} {z : closedBall (0 : ℂ) 1}
    (hz : 0 < ((z : ℂ) ^ Ds.sides i).im) {x : D.crossings} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hcol : ∃ p ∈ Ioo (-1 : ℝ) 1, ∃ t, |t| ∈ Ioc (3 / 2) BoxLeaf.reach ∧ 0 < σ * t ∧
      X.stripPlane x (p, t) ∈ face i)
    (hzc : π (Ds.side i false z) =
      Knot.stereoInv
        (X.boxSpace x (levelPoint bandProfile r crossingWidth (1 / 2) σ (σ * (3 / 2)))))
    {a : Q} (ha : ∀ᶠ y in 𝓝[Ds.cut] (Ds.side i false z), y ∉ TopManifold.boundary 3 Y →
      X.upperSeen r Φ val (Knot.stereoProj (π y)) = a) :
    a = val x (decide (0 < σ), decide (0 < σ)) := by
  have hK := hsys.isFace i
  have hc4 : crossingWidth ≤ 1 / 4 := isHeight_bandProfile.le_quarter_self
  have hlev : slabLevel (DiscSystem.height false) = 1 / 2 := by
    simp [slabLevel, DiscSystem.height]
    norm_num
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  obtain ⟨p₀, hp₀, t₀, ht₀, hst, hmem⟩ := hcol
  -- the points of the level just inside the corner
  have hcorner : X.stripPlane x (σ, σ * (3 / 2)) ∈ X.stateCurves :=
    (X.stripPlane_mem_stateCurves_iff_of_mem x (by rw [hσ1]; norm_num)
      (by rw [abs_mul, hσ1]; norm_num)).2 hσ1
  have hnorm : ∀ᶠ e in 𝓝[>] (0 : ℝ), ‖X.stripPlane x (nearPath σ e)‖ < R + 1 / 2 := by
    have h0 : ‖X.stripPlane x (σ, σ * (3 / 2))‖ < R := by
      have h := hcorner
      rw [← S.iUnion_eq] at h
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      linarith [(hR j _ (image_mono sphere_subset_closedBall hj)).1]
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    refine ((X.continuous_stripPlane x).comp (show Continuous (nearPath σ) by
      unfold nearPath; fun_prop)).norm.continuousAt.eventually (eventually_lt_nhds ?_)
    simp only [Function.comp_apply, nearPath, sub_zero, mul_one, add_zero]
    linarith
  have hsmall : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < 1 / 8 ∧ 0 < e :=
    ((eventually_lt_nhds (show (0 : ℝ) < 1 / 8 by norm_num)).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin
  set pt : ℝ → ℝ × ℝ × ℝ := fun e =>
    levelPoint bandProfile r crossingWidth (1 / 2) (nearPath σ e).1 (nearPath σ e).2
  have hcol' : ∀ᶠ e in 𝓝[>] (0 : ℝ), X.boxSpace x (pt e) ∈ X.levelSet (face i) r R (1 / 2) := by
    filter_upwards [hsmall, hnorm] with e ⟨e1, e0⟩ hn
    have habs : |σ * (3 / 2 + e)| = 3 / 2 + e := by
      rw [abs_mul, hσ1, one_mul, abs_of_pos (by linarith)]
    have hp : (nearPath σ e).1 ∈ Ioo (-1 : ℝ) 1 := by
      rcases hσ with rfl | rfl <;> simp only [nearPath] <;> constructor <;> linarith
    have hK' : X.stripPlane x (nearPath σ e) ∈ face i := by
      refine hK.collar_subset hp₀ ⟨ht₀.1, ht₀.2.trans_lt (by norm_num [BoxLeaf.reach])⟩
        hmem hp ?_ ?_
      · simp only [habs]
        constructor <;> linarith
      · show 0 < t₀ * (σ * (3 / 2 + e))
        nlinarith [mul_pos hst (show (0 : ℝ) < 3 / 2 + e by linarith)]
    refine Or.inl ⟨_, ⟨subset_closure hK', mem_closedBall_zero_iff.2 hn.le⟩, ?_⟩
    refine X.levelMap_of_isCollar (x := x)
      ⟨⟨p₀, hp₀, t₀, ht₀, hmem⟩, Ioo_subset_Icc_self hp, ?_, rfl⟩
    simp only [nearPath, habs]
    constructor
    · linarith
    · simp only [BoxLeaf.reach]
      linarith
  -- their lifts to the side tend to the corner
  have himg : ∀ᶠ e in 𝓝[>] (0 : ℝ),
      ∃ w, π (Ds.side i false w) = Knot.stereoInv (X.boxSpace x (pt e)) := by
    filter_upwards [hcol'] with e he
    have h := mem_image_of_mem Knot.stereoInv he
    rw [← hlev, ← hsys.image_level i (DiscSystem.height false)] at h
    obtain ⟨_, ⟨⟨w, t⟩, (rfl : t = DiscSystem.height false), rfl⟩, he'⟩ := h
    exact ⟨w, he'⟩
  classical
  let w : ℝ → closedBall (0 : ℂ) 1 := fun e =>
    if h : ∃ w, π (Ds.side i false w) = Knot.stereoInv (X.boxSpace x (pt e)) then h.choose else z
  have hwspec : ∀ᶠ e in 𝓝[>] (0 : ℝ),
      π (Ds.side i false (w e)) = Knot.stereoInv (X.boxSpace x (pt e)) := by
    filter_upwards [himg] with e he
    simp only [w, dif_pos he]
    exact he.choose_spec
  have hside : Continuous fun u => Ds.side i false u :=
    (Ds.isOpenEmbedding_slab i).continuous.comp (Continuous.prodMk_left _)
  have hwlim : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    have hemb : IsEmbedding fun u => π (Ds.side i false u) :=
      ((hπ.comp hside).isClosedEmbedding fun u u' e =>
        hsys.injOn_level i (DiscSystem.height false) (mem_univ u) (mem_univ u') e).isEmbedding
    rw [hemb.tendsto_nhds_iff, Function.comp_def, hzc]
    have hev : (fun e => Knot.stereoInv (X.boxSpace x (pt e))) =ᶠ[𝓝[>] (0 : ℝ)]
        fun e => π (Ds.side i false (w e)) := by
      filter_upwards [hwspec] with e he using he.symm
    refine Tendsto.congr' hev ?_
    have hcont : ContinuousAt (fun e => point bandProfile r crossingWidth (nearPath σ e).1
        (leafOf (1 / 2) (σ * (3 / 2))) (4 * e)) 0 :=
      ((continuous_point (c := crossingWidth) isHeight_bandProfile r).comp
        (show Continuous fun e => ((nearPath σ e).1, leafOf (1 / 2) (σ * (3 / 2)), 4 * e) by
          unfold nearPath; fun_prop)).continuousAt
    have h0 : point bandProfile r crossingWidth (nearPath σ 0).1 (leafOf (1 / 2) (σ * (3 / 2)))
        (4 * 0) = levelPoint bandProfile r crossingWidth (1 / 2) σ (σ * (3 / 2)) := by
      rw [levelPoint_of_le (by rw [abs_mul, hσ1]; norm_num),
        leafParam_of_le (by rw [abs_mul, hσ1]; norm_num), abs_mul, hσ1]
      norm_num [nearPath]
    rw [← h0]
    refine ((Knot.continuous_stereoInv.comp (X.continuous_boxSpace x)).continuousAt.tendsto.comp
      (hcont.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [hsmall] with e ⟨e1, e0⟩
    have habs : |σ * (3 / 2 + e)| = 3 / 2 + e := by
      rw [abs_mul, hσ1, one_mul, abs_of_pos (by linarith)]
    simp only [Function.comp_apply, pt, nearPath]
    rw [levelPoint_of_le (by rw [habs]; linarith), leafParam_of_le (by rw [habs]; linarith), habs,
      show 4 * (3 / 2 + e - 3 / 2) = 4 * e by ring]
    have hleaf : leafOf (1 / 2) (σ * (3 / 2)) = leafOf (1 / 2) (σ * (3 / 2 + e)) := by
      rcases hσ with rfl | rfl <;> simp only [leafOf, one_mul, neg_one_mul]
      · rw [if_pos (by norm_num), if_pos (by linarith)]
      · rw [if_neg (by norm_num), if_neg (by linarith)]
    rw [hleaf]
  -- they are off the boundary
  have hint : ∀ᶠ e in 𝓝[>] (0 : ℝ), ‖(w e : ℂ)‖ ≠ 1 := by
    have hedge : ∀ᶠ u : closedBall (0 : ℂ) 1 in 𝓝 z, 0 < ((u : ℂ) ^ Ds.sides i).im :=
      (show ContinuousAt (fun u : closedBall (0 : ℂ) 1 => ((u : ℂ) ^ Ds.sides i).im) z by
        fun_prop).eventually (eventually_gt_nhds hz)
    have hnot : ∀ᶠ e in 𝓝[>] (0 : ℝ), X.boxSpace x (pt e) ∉ S.canSurface (1 / 4) one_pos := by
      filter_upwards [hsmall, hnorm] with e ⟨e1, e0⟩ hn
      have habs : |σ * (3 / 2 + e)| = 3 / 2 + e := by
        rw [abs_mul, hσ1, one_mul, abs_of_pos (by linarith)]
      have hp : (nearPath σ e).1 ∈ Ioo (-1 : ℝ) 1 := by
        rcases hσ with rfl | rfl <;> simp only [nearPath] <;> constructor <;> linarith
      have hK' : X.stripPlane x (nearPath σ e) ∈ face i := by
        refine hK.collar_subset hp₀ ⟨ht₀.1, ht₀.2.trans_lt (by norm_num [BoxLeaf.reach])⟩
          hmem hp ?_ ?_
        · simp only [habs]
          constructor <;> linarith
        · show 0 < t₀ * (σ * (3 / 2 + e))
          nlinarith [mul_pos hst (show (0 : ℝ) < 3 / 2 + e by linarith)]
      have h := hK.levelMap_notMem_canSurface S (r := r) (s := 1 / 2) hr (by norm_num) hK'
      rw [X.levelMap_of_isCollar (x := x) (p := (nearPath σ e).1) (t := (nearPath σ e).2)
        ⟨⟨p₀, hp₀, t₀, ht₀, hmem⟩, Ioo_subset_Icc_self hp,
          by
            simp only [nearPath, habs, BoxLeaf.reach]
            constructor <;> linarith,
          rfl⟩] at h
      exact h.1
    filter_upwards [hwspec, hwlim.eventually hedge, hnot] with e he hed hn h1
    obtain ⟨q, hq, hq'⟩ := hP _ ((Ds.slab_mem_iff i (w e, DiscSystem.height false)).2 ⟨h1, hed.le⟩)
    exact hn (Knot.stereoInv_injective (hq'.trans he) ▸ hq)
  have hlim : Tendsto (fun e => Ds.side i false (w e)) (𝓝[>] (0 : ℝ))
      (𝓝[Ds.cut] (Ds.side i false z)) :=
    tendsto_nhdsWithin_iff.2 ⟨hside.continuousAt.tendsto.comp hwlim,
      Eventually.of_forall fun e => Ds.side_mem_cut i false (w e)⟩
  -- they lie over the diamond
  have hq : ∀ᶠ e in 𝓝[>] (0 : ℝ), |(pt e).1| ≤ 1 ∧ |(pt e).2.1| < 1 := by
    set tl := leafOf (1 / 2) (σ * (3 / 2)) with htl
    have htw : tl ∈ Icc (-width) width := by
      rcases hσ with rfl | rfl <;> norm_num [htl, leafOf, width]
    have hlim : ∀ᶠ e in 𝓝 (0 : ℝ),
        |(point bandProfile r crossingWidth (nearPath σ e).1 tl (4 * e)).2.1| < 1 := by
      refine ((continuous_abs.comp (continuous_fst.comp continuous_snd)).comp
        ((continuous_point (c := crossingWidth) isHeight_bandProfile r).comp
          (show Continuous fun e => ((nearPath σ e).1, tl, 4 * e) by
            unfold nearPath; fun_prop))).continuousAt.eventually (eventually_lt_nhds ?_)
      obtain ⟨hρ0, hρ1⟩ := innerRadius_mem hr.2 (innerParam crossingWidth σ tl)
      have hcos : Real.cos (innerAngle (innerParam crossingWidth σ tl)) = 1 := by
        rcases hσ with hs | hs <;> rw [hs]
        · rw [innerAngle_of_ge (le_innerParam isHeight_bandProfile.pos (by linarith) htw),
            Real.cos_two_pi]
        · rw [innerAngle_of_nonpos (innerParam_nonpos isHeight_bandProfile.pos (by linarith) htw),
            Real.cos_zero]
      have hη : bandProfile σ = 0 := by
        rcases hσ with rfl | rfl <;> simp [bandProfile_sign.1]
      have h14 : outer = 1 / 4 := rfl
      simp only [Function.comp_apply, nearPath, mul_zero, sub_zero, mul_one, point_zero,
        SkeinStructure.Guts.BoxLeaf.sectionPoint, hη, hcos, zero_mul]
      rcases hσ with rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith [hr.1]
    filter_upwards [hlim.filter_mono nhdsWithin_le_nhds, hsmall] with e he ⟨e1, e0⟩
    have habs : |σ * (3 / 2 + e)| = 3 / 2 + e := by
      rw [abs_mul, hσ1, one_mul, abs_of_pos (by linarith)]
    have hleaf : leafOf (1 / 2) (σ * (3 / 2 + e)) = tl := by
      rcases hσ with rfl | rfl <;> simp only [htl, leafOf, one_mul, neg_one_mul]
      · rw [if_pos (by linarith), if_pos (by norm_num)]
      · rw [if_neg (by linarith), if_neg (by norm_num)]
    simp only [pt, nearPath]
    rw [levelPoint_of_le (by rw [habs]; linarith), leafParam_of_le (by rw [habs]; linarith), habs,
      show 4 * (3 / 2 + e - 3 / 2) = 4 * e by ring, hleaf]
    refine ⟨?_, he⟩
    show |σ * (1 - e)| ≤ 1
    rw [abs_mul, hσ1, one_mul, abs_le]
    constructor <;> linarith
  obtain ⟨e, he, hwe, hi, hc, hptp⟩ := ((hlim.eventually ha).and (hwspec.and (hint.and
    ((eventually_sideCorner_levelPoint (c := crossingWidth) (r := r) (s := 1 / 2)
      isHeight_bandProfile hr hc4 (by norm_num) hσ).and hq)))).exists
  have hb : Ds.side i false (w e) ∉ TopManifold.boundary 3 Y :=
    fun h => hi ((Ds.slab_mem_boundary_iff i _).1 h)
  rw [← he hb, hwe, Knot.stereoProj_stereoInv, ← hc]
  show X.upperSeen r Φ val (X.boxSpace x (pt e)) =
    val x (sideCorner bandProfile r crossingWidth (pt e))
  exact X.upperSeen_boxSpace x hptp.1 hptp.2

/-- **Two edges on one upper face have one node.** -/
theorem node_eq_of_upperFace_eq
    (hflat : ∀ i ρ, (∀ x : D.crossings, D i ρ ∉ X.box x '' square) → L i ρ = lift (D i ρ) 0)
    (hbox : ∀ x : D.crossings, IsCrossingBox L.carrier x (X.box x) bandProfile
      fun u => -bandProfile u)
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' S.canSurface (1 / 4) one_pos) E)
    (hr : r ∈ Ioo 0 outer) (hR : S.IsDeep R)
    (hΦ : X.IsNodeReading Φ val N) {face : Fin m → Set (EuclideanSpace ℝ (Fin 2))}
    (hsys : X.IsPlaneSystem π r R Ds face) (hY : TopManifold.IsTopologicalManifold 3 Y)
    (hπ : Continuous π) (hπE : ∀ y, π y ∈ E)
    (hP : ∀ y, y ∈ P → π y ∈ Knot.stereoInv '' S.canSurface (1 / 4) one_pos)
    {i i' : Fin m} {z z' : closedBall (0 : ℂ) 1} {x x' : D.crossings} {σ σ' : ℝ}
    (hz : ‖(z : ℂ)‖ = 1 ∧ 0 < ((z : ℂ) ^ Ds.sides i).im)
    (hz' : ‖(z' : ℂ)‖ = 1 ∧ 0 < ((z' : ℂ) ^ Ds.sides i').im)
    (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1)
    (hcol : ∃ p ∈ Ioo (-1 : ℝ) 1, ∃ t, |t| ∈ Ioc (3 / 2) BoxLeaf.reach ∧ 0 < σ * t ∧
      X.stripPlane x (p, t) ∈ face i)
    (hcol' : ∃ p ∈ Ioo (-1 : ℝ) 1, ∃ t, |t| ∈ Ioc (3 / 2) BoxLeaf.reach ∧ 0 < σ' * t ∧
      X.stripPlane x' (p, t) ∈ face i')
    (hzc : π (Ds.side i false z) =
      Knot.stereoInv
        (X.boxSpace x (levelPoint bandProfile r crossingWidth (1 / 2) σ (σ * (3 / 2)))))
    (hzc' : π (Ds.side i' false z') = Knot.stereoInv
      (X.boxSpace x' (levelPoint bandProfile r crossingWidth (1 / 2) σ' (σ' * (3 / 2)))))
    (hout : ∀ v ∈ connectedComponentIn Ds.cut (Ds.side i false z),
      v ∉ TopManifold.boundary 3 Y →
      π v ∉ Knot.stereoInv '' (S.canSurface (1 / 4) one_pos ∪ X.underBody r R 0 ∪ X.plugs r))
    (hface : Ds.face (Ds.side i false z) = Ds.face (Ds.side i' false z')) :
    val x (decide (0 < σ), decide (0 < σ)) = val x' (decide (0 < σ'), decide (0 < σ')) := by
  obtain ⟨a, ha⟩ := S.exists_seen_eq_on_face hflat hbox hE hr hR hΦ hY hπ hπE hP hout
  have hm : Ds.side i false z ∈ Ds.face (Ds.side i false z) :=
    mem_connectedComponentIn (DiscSystem.side_mem false ⟨hz.1, hz.2.le⟩)
  have hm' : Ds.side i' false z' ∈ Ds.face (Ds.side i false z) := hface ▸
    mem_connectedComponentIn (DiscSystem.side_mem false ⟨hz'.1, hz'.2.le⟩)
  rw [← S.seen_eq_val hsys hπ hP hr hR hz.2 hσ hcol hzc (ha _ hm),
    ← S.seen_eq_val hsys hπ hP hr hR hz'.2 hσ' hcol' hzc' (ha _ hm')]

end SkeinStructure.StateSurface.BoxSystem.StateDiscs

end
