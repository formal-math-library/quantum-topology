/-
Cones over maps of the bases of vertex cells, and their signs.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.BlockSigns
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.ChainSets
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Labels
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.PreservedBy

/-!
# Cones over the bases of vertex cells

The dual cell of a vertex is the cone from the vertex over its base, so bijections of bases give
bijections of cells, linear on the radii.  A chart of the base onto the boundary of the cube makes
the cell a combinatorial manifold.  A self-bijection fixed on the part of the cell in one top
simplex through the vertex keeps the orientation.

## Main results

* `HandleCalculus.exists_vertexCone`, `HandleCalculus.exists_radius`: the cones.
* `HandleCalculus.exists_chart_vertexCone`: the chart of a cell.
* `HandleCalculus.hasSign_one_of_eventuallyEq_piece`,
  `HandleCalculus.hasSign_one_of_fixed_topFace`: signs.
-/

noncomputable section

open Set Filter Topology Geometry Geometry.SimplicialComplex
  Geometry.SimplicialComplex.Orientation Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet space_restrict mem_chainSet_iff
  exists_chain_openFace exists_subdivision_restrict)

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]
  {T : SimplicialComplex ℝ E} {T' : SimplicialComplex ℝ F} {c : Finset E → E}
  {c' : Finset F → F} {hc : IsCentreMap T c} {hc' : IsCentreMap T' c'} {v : E} {v' : F}

omit [FiniteDimensional ℝ E] in
/-- The points of the cell of a vertex are the points of the radii to its base. -/
theorem exists_radius (hv : ({v} : Finset E) ∈ T.faces)
    (hne : (upperLink T c hc {v}).space.Nonempty) {x : E} (hx : x ∈ dualCell T c {v}) :
    ∃ y ∈ (upperLink T c hc {v}).space, ∃ t ∈ Icc (0 : ℝ) 1, x = v + t • (y - v) := by
  rw [dualCell_eq_coneOver (hc := hc) hv hne, hc.apply_singleton hv] at hx
  obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := hx
  exact ⟨y, hy, t, ht, rfl⟩

omit [FiniteDimensional ℝ F] in
/-- **Cones.**  A bijection of the bases extends to the cells, linearly on the radii. -/
theorem exists_vertexCone (hT : T.faces.Finite) (hv : ({v} : Finset E) ∈ T.faces)
    (hv' : ({v'} : Finset F) ∈ T'.faces) (hne : (upperLink T c hc {v}).space.Nonempty) {ψ : E → F}
    (hψ : IsPiecewiseAffineBijOn ψ (upperLink T c hc {v}).space
      (upperLink T' c' hc' {v'}).space) :
    ∃ H : E → F, IsPiecewiseAffineBijOn H (dualCell T c {v}) (dualCell T' c' {v'}) ∧
      EqOn H ψ (upperLink T c hc {v}).space ∧
      ∀ y ∈ (upperLink T c hc {v}).space, ∀ t ∈ Icc (0 : ℝ) 1,
        H (v + t • (y - v)) = v' + t • (ψ y - v') := by
  have hne' : (upperLink T' c' hc' {v'}).space.Nonempty :=
    hψ.bijOn.image_eq ▸ hne.image ψ
  obtain ⟨H, hH, hval⟩ := exists_bijOn_coneOver (finite_upperLink hT)
    (isRadialBase_upperLink (hc := hc) hv) (isRadialBase_upperLink (hc := hc') hv') hψ
  rw [← dualCell_eq_coneOver hv hne, ← dualCell_eq_coneOver hv' hne'] at hH
  simp only [hc.apply_singleton hv, hc'.apply_singleton hv'] at hval
  exact ⟨H, hH, fun y hy ↦ by simpa using hval y hy 1 (by simp), hval⟩

omit [FiniteDimensional ℝ F] [DecidableEq F] in
/-- **The chart of a cell.**  A chart of the base onto the boundary of the cube gives a chart of
the cell onto the cube, linear on the radii, and the cell is a connected manifold. -/
theorem exists_chart_vertexCone {m : ℕ} (hT : T.faces.Finite)
    (hv : ({v} : Finset E) ∈ T.faces) {q : E → Fin (m + 1) → ℝ}
    (hq : IsPiecewiseAffineBijOn q (upperLink T c hc {v}).space (Metric.sphere 0 1)) :
    ∃ (P₀ : SimplicialComplex ℝ E) (Q : E → Fin (m + 1) → ℝ),
      P₀.IsCombinatorialManifoldWithBoundary (m + 1) ∧ P₀.space = dualCell T c {v} ∧
      IsConnected P₀.space ∧ IsPiecewiseAffineBijOn Q P₀.space (plBall (m + 1)) ∧
      (upperLink T c hc {v}).space.Nonempty ∧
      ∀ y ∈ (upperLink T c hc {v}).space, ∀ t ∈ Icc (0 : ℝ) 1, Q (v + t • (y - v)) = t • q y := by
  have hsph : (univ ∩ Metric.sphere (0 : Fin (m + 1) → ℝ) 1).Nonempty :=
    inter_sphere_nonempty (.inl rfl)
  obtain ⟨y₀, hy₀, -⟩ := hq.bijOn.surjOn hsph.choose_spec.2
  obtain ⟨Q, hQ, hval⟩ := exists_bijOn_coneOver (finite_upperLink hT)
    (isRadialBase_upperLink (hc := hc) hv) (isRadialBase_of_subset_sphere subset_rfl) hq
  rw [← dualCell_eq_coneOver hv ⟨y₀, hy₀⟩,
    ← univ_inter (Metric.sphere (0 : Fin (m + 1) → ℝ) 1),
    coneOver_inter_sphere (R := univ) (fun _ _ _ _ ↦ mem_univ _) hsph, univ_inter,
    ← plBall_eq_closedBall] at hQ
  obtain ⟨P₀, hP₀, hP₀s⟩ := isCompactPolyhedron_dualCell (c := c) (s := {v}) hT
  obtain ⟨C, hC, hCs⟩ := exists_manifold_plBall m
  refine ⟨P₀, Q, isCombinatorialManifoldWithBoundary_of_bijOn hC hP₀
    (f := Q) (by rwa [hP₀s, hCs]), hP₀s, ?_, hP₀s.symm ▸ hQ, ⟨y₀, hy₀⟩, fun y hy t ht ↦ ?_⟩
  · rw [hP₀s]
    exact ((starConvex_dualCell (c := c) hv).isPathConnected
      (centre_mem_dualCell hv)).isConnected
  · simpa [hc.apply_singleton hv] using hval y hy t ht

variable {m : ℕ} {K : SimplicialComplex ℝ E}

omit [FiniteDimensional ℝ F] [DecidableEq F] in
/-- A self-bijection of a connected piece that is the identity near one point keeps the
orientation. -/
theorem hasSign_one_of_eventuallyEq_piece (hK : K.faces.Finite)
    (hKc : ∀ s ∈ K.faces, s.card ≤ m + 2) (ω : K.Orientation (m + 1))
    {P₀ : SimplicialComplex ℝ E} (hP₀ : P₀.IsCombinatorialManifoldWithBoundary (m + 1))
    (hconn : IsConnected P₀.space) (hPK : P₀.space ⊆ K.space) {g : E → E}
    (hg : IsPiecewiseAffineBijOn g P₀.space P₀.space) {y : E} (hy : y ∈ P₀.space)
    (hfix : ∀ᶠ z in 𝓝[P₀.space] y, g z = z) : HasSign ω ω g P₀.space 1 := by
  obtain ⟨K₀, hK₀, hsub₀, hfull₀, -⟩ := exists_subdivision_restrict hK hP₀.1 hPK
  have hsp : (restrict K₀ P₀.space).space = P₀.space := space_restrict.trans hfull₀
  have hTm : (restrict K₀ P₀.space).IsCombinatorialManifoldWithBoundary (m + 1) :=
    isCombinatorialManifoldWithBoundary_of_bijOn hP₀ (hK₀.subset fun s hs ↦ hs.1) (f := id)
      ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _,
        hsp.symm ▸ bijOn_id _⟩
  obtain ⟨s, hs, hys⟩ := mem_space_iff.1 (hsp.symm ▸ hy : y ∈ (restrict K₀ P₀.space).space)
  obtain ⟨t, ht, hst, htc⟩ := exists_topFace hTm hs
  obtain ⟨u, hu, hut⟩ := exists_listing htc
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hfix
  obtain ⟨μ, hμ, hμδ⟩ : ∃ μ ∈ Ioo (0 : ℝ) 1, ∀ i, μ * ‖u i - y‖ < δ := by
    have : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ i, μ * ‖u i - y‖ < δ := eventually_all.2 fun i ↦
      nhdsWithin_le_nhds <| ((continuous_id.mul continuous_const).tendsto' 0 0
        (by simp)).eventually_lt_const hδ
    exact (Filter.Eventually.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ)) this).exists
  let p : Fin (m + 2) → E := fun i ↦ AffineMap.homothety y μ (u i)
  have hpval : ∀ i, p i = μ • (u i - y) + y := fun i ↦ by simp [p, AffineMap.homothety_apply]
  have hyt : y ∈ convexHull ℝ (t : Set E) := convexHull_mono (Finset.coe_subset.2 hst) hys
  have hpt : convexHull ℝ (Set.range p) ⊆ convexHull ℝ (t : Set E) := by
    refine convexHull_min (range_subset_iff.2 fun i ↦ ?_) (convex_convexHull ℝ _)
    rw [hpval, add_comm]
    exact (convex_convexHull ℝ _).add_smul_sub_mem hyt (subset_convexHull ℝ _
      (hut ▸ Finset.mem_coe.2 (Finset.mem_image_of_mem u (Finset.mem_univ i))))
      ⟨hμ.1.le, hμ.2.le⟩
  have hpP : convexHull ℝ (Set.range p) ⊆ P₀.space :=
    hpt.trans (((restrict K₀ P₀.space).convexHull_subset_space ht).trans hsp.subset)
  have hid : ∀ x ∈ convexHull ℝ (Set.range p), g x = x := fun x hx ↦ by
    refine hball ⟨convexHull_min (range_subset_iff.2 fun i ↦ ?_) (convex_ball y δ) hx, hpP hx⟩
    rw [Metric.mem_ball, dist_eq_norm, hpval, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg hμ.1.le]
    exact hμδ i
  obtain ⟨r, hr, htr⟩ := hsub₀.exists_face t ht.1
  obtain ⟨t₀, ht₀, ht₀c, htt⟩ := exists_coarse_top hKc (K₀.indep ht.1) htc ⟨r, hr, htr⟩
  obtain ⟨d, hd⟩ := exists_hasSignedVolume ω ht₀ ht₀c fun i ↦
    convexHull_min htt (convex_convexHull ℝ _) (hpt (subset_convexHull ℝ _ (mem_range_self i)))
  have hind : AffineIndependent ℝ p := by
    refine AffineIndependent.map' ?_ (AffineMap.homothety y μ) fun a b h ↦ ?_
    · have := (K₀.indep ht.1).comp_embedding
        ⟨fun i ↦ (⟨u i, hut ▸ Finset.mem_image_of_mem u (Finset.mem_univ i)⟩ : t),
          fun i j h ↦ hu (congrArg Subtype.val h)⟩
      exact this
    · simpa [AffineMap.homothety_apply, hμ.1.ne'] using h
  have hgp : g ∘ p = p := funext fun i ↦ hid _ (subset_convexHull ℝ _ (mem_range_self i))
  refine hasSign_one_of_witness hK hK hKc hKc ω ω hP₀ hconn hPK hP₀.1 hPK hg hpP (fun w hw ↦ ?_)
    hd (hgp.symm ▸ hd) (mul_self_pos.2 (hd.ne_zero_iff.2 hind))
  rw [hid _ (combination_mem_convexHull hw p)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hid _ (subset_convexHull ℝ _ (mem_range_self i))]

omit [FiniteDimensional ℝ F] [DecidableEq F] in
/-- A self-bijection of the cell of a vertex fixed on its part in one top face keeps the
orientation. -/
theorem hasSign_one_of_fixed_topFace (hK : K.faces.Finite) (hKc : ∀ s ∈ K.faces, s.card ≤ m + 2)
    (ω : K.Orientation (m + 1)) (hT : T.faces.Finite) (hTc : ∀ s ∈ T.faces, s.card ≤ m + 2)
    (hc : IsCentreMap T c)
    {P₀ : SimplicialComplex ℝ E} (hP₀ : P₀.IsCombinatorialManifoldWithBoundary (m + 1))
    (hP₀s : P₀.space = dualCell T c {v}) (hconn : IsConnected P₀.space)
    (hPK : P₀.space ⊆ K.space) {g : E → E} (hg : IsPiecewiseAffineBijOn g P₀.space P₀.space)
    {u : Finset E} (hu : u ∈ T.faces) (hvu : v ∈ u) (huc : u.card = m + 2)
    (hfix : EqOn g id (chainSet T c {r | v ∈ r ∧ r ⊆ u})) : HasSign ω ω g P₀.space 1 := by
  have hv : ({v} : Finset E) ∈ T.faces :=
    T.down_closed hu (Finset.singleton_subset_iff.2 hvu) (Finset.singleton_nonempty v)
  have hC₀ : IsFaceChain T {{v}, u} := by
    refine ⟨by simp [hv, hu], fun a ha b hb ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hvu]
  have hd₀ : ({{v}, u} : Finset (Finset E)).image c ∈ (derived T c hc).faces :=
    mem_derived.2 ⟨_, hC₀, Finset.insert_nonempty _ _, rfl⟩
  obtain ⟨y, hy⟩ := openFace_nonempty ((derived T c hc).nonempty_of_mem_faces hd₀)
  have hsub : dualCell T c {v} ⊆ T.space := dualCell_subset_space hc
  obtain ⟨U, hU, hyU, hstar⟩ := exists_star_nhds (finite_derived hT) hd₀ hy
  refine hasSign_one_of_eventuallyEq_piece hK hKc ω hP₀ hconn hPK hg (y := y) ?_ ?_
  · rw [hP₀s, dualCell_eq_chainSet]
    exact mem_iUnion₂.2 ⟨_, ⟨hC₀, fun r hr ↦ by
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hr) with rfl | hr'
      · exact Finset.Subset.refl _
      · exact Finset.mem_singleton.1 hr' ▸ Finset.singleton_subset_iff.2 hvu⟩,
      openFace_subset_convexHull _ hy⟩
  filter_upwards [inter_mem_nhdsWithin _ (hU.mem_nhds hyU)] with z hz
  have hzT : z ∈ (derived T c hc).space :=
    (isSubdivision_derived hc).space_eq.symm ▸ hsub (hP₀s ▸ hz.1)
  obtain ⟨w, hw, hyw, hzw⟩ := hstar z ⟨hzT, hz.2⟩
  obtain ⟨C, hC, hne, rfl⟩ := mem_derived.1 hw
  have hmem : ∀ r ∈ ({{v}, u} : Finset (Finset E)), r ∈ C := fun r hr ↦ by
    obtain ⟨q, hq, he⟩ := Finset.mem_image.1 (hyw (Finset.mem_image_of_mem c hr))
    exact hc.injOn (hC.1 q hq) (hC₀.1 r hr) he ▸ hq
  refine hfix ((mem_chainSet_iff hc hC hne hzw).2 fun r hr ↦ ⟨?_, ?_⟩)
  · rcases hC.2 _ (hmem {v} (by simp)) r hr with h | h
    · exact Finset.singleton_subset_iff.1 h
    · obtain rfl := Finset.eq_of_subset_of_card_le h
        (by simpa using Finset.card_pos.2 (T.nonempty_of_mem_faces (hC.1 r hr)))
      exact Finset.mem_singleton_self v
  · rcases hC.2 _ (hmem u (by simp)) r hr with h | h
    · exact (Finset.eq_of_subset_of_card_le h ((hTc r (hC.1 r hr)).trans_eq huc.symm)).ge
    · exact h

end HandleCalculus
