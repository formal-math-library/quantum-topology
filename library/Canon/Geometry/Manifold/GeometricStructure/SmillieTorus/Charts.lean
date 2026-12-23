import Canon.Geometry.Manifold.GeometricStructure.SmillieTorus.Prelude
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace SmillieAffine

open Set Filter Topology

/-- A partial homeomorphism to `ℂ` followed by an affine equivalence of `ℂ`, with the same
source. -/
noncomputable def compAffine {X : Type*} [TopologicalSpace X] (φ : PartialHomeomorph X ℂ)
    (g : ℂ ≃ᵃ[ℝ] ℂ) : PartialHomeomorph X ℂ where
  toFun x := g (φ x)
  invFun y := φ.symm (g.symm y)
  source := φ.source
  target := g.symm ⁻¹' φ.target
  map_source' x hx := by
    show g.symm (g (φ x)) ∈ φ.target
    rw [AffineEquiv.symm_apply_apply]
    exact φ.map_source hx
  map_target' _ hy := φ.map_target hy
  left_inv' x hx := by
    show φ.symm (g.symm (g (φ x))) = x
    rw [AffineEquiv.symm_apply_apply]
    exact φ.left_inv hx
  right_inv' y hy := by
    show g (φ (φ.symm (g.symm y))) = y
    rw [φ.right_inv hy, AffineEquiv.apply_symm_apply]
  continuousOn_toFun :=
    g.continuous_of_finiteDimensional.comp_continuousOn φ.continuousOn
  continuousOn_invFun :=
    φ.continuousOn_symm.comp g.symm.continuous_of_finiteDimensional.continuousOn
      fun _ hy => hy

variable (v : Fin 4 → ℂ)

/-- A Smillie chart followed by an affine equivalence is a Smillie chart: the affine map at each
lift is followed by the same equivalence. -/
theorem isSmillieChart_compAffine {φ : PartialHomeomorph (SmillieTorus v) ℂ}
    (hφ : IsSmillieChart v φ) (g : ℂ ≃ᵃ[ℝ] ℂ) : IsSmillieChart v (compAffine φ g) := by
  obtain ⟨hs, ht, G, hG, hG1, hG2⟩ := hφ
  refine ⟨hs, ht.preimage g.symm.continuous_of_finiteDimensional, fun z => (G z).trans g,
    ?_, ?_, ?_⟩
  · intro z hz
    filter_upwards [hG z hz] with w hw
    show g (φ (proj v w)) = g (G z w)
    rw [hw]
  · intro z w hz hw hzs u
    show g (G w (σ₁ v u)) = g (G z u)
    rw [hG1 z w hz hw hzs u]
  · intro z w hz hw hzs u
    show g (G w (σ₂ v u)) = g (G z u)
    rw [hG2 z w hz hw hzs u]

/-- (H1c) A Smillie chart followed by an affine equivalence is a Smillie chart with the same
source that is the composite on it. -/
theorem chartComp : ChartComp v := fun φ hφ g =>
  ⟨compAffine φ g, isSmillieChart_compAffine v hφ g, rfl, fun _ _ => rfl⟩

/-- The region is closed: off it, a point lies in an unbounded component of the open complement
of the edge path, and that component is an open set off the region. -/
theorem isClosed_region : IsClosed (quadrilateralRegion v) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  have hzE : z ∉ edgePath v := fun h => hz (Or.inl h)
  have hub : ¬ Bornology.IsBounded (connectedComponentIn (edgePath v)ᶜ z) :=
    fun h => hz (Or.inr ⟨hzE, h⟩)
  have hC : IsOpen (connectedComponentIn (edgePath v)ᶜ z) :=
    (isClosed_edgePath v).isOpen_compl.connectedComponentIn
  refine Filter.mem_of_superset (hC.mem_nhds (mem_connectedComponentIn hzE)) fun y hy hyR => ?_
  have hyE : y ∉ edgePath v := connectedComponentIn_subset _ _ hy
  rcases hyR with h | h
  · exact hyE h
  · apply hub
    rw [connectedComponentIn_eq hy]
    exact h.2

/-- The edge `[v 0, v 1]` lies on the edge path. -/
theorem segment01_subset_edgePath : segment ℝ (v 0) (v 1) ⊆ edgePath v :=
  fun _ h => mem_iUnion.2 ⟨0, h⟩

/-- The edge `[v 0, v 3]` lies on the edge path. -/
theorem segment03_subset_edgePath : segment ℝ (v 0) (v 3) ⊆ edgePath v := fun _ h => by
  refine mem_iUnion.2 ⟨3, ?_⟩
  show _ ∈ segment ℝ (v 3) (v 0)
  rw [segment_symm]
  exact h

/-- `σ₁` sends the edge `[v 0, v 1]` into the edge path (onto `[v 3, v 2]`, or to `v 3` when the
edge is a point). -/
theorem σ₁_mem_edgePath {z : ℂ} (hz : z ∈ segment ℝ (v 0) (v 1)) : σ₁ v z ∈ edgePath v := by
  by_cases h : v 1 = v 0
  · rw [h, segment_same] at hz
    rw [mem_singleton_iff.1 hz, σ₁_v0]
    exact vertex_mem_edgePath 3
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    refine mem_iUnion.2 ⟨2, ?_⟩
    show _ ∈ segment ℝ (v 2) (v 3)
    rw [segment_symm]
    refine ⟨a, b, ha, hb, hab, ?_⟩
    have e : (a : ℂ) = 1 - b := by rw [show a = 1 - b by linarith]; push_cast; ring
    have h' : v 1 - v 0 ≠ 0 := sub_ne_zero.2 h
    simp only [σ₁, Complex.real_smul, e]
    field_simp
    ring

/-- `σ₂` sends the edge `[v 0, v 3]` into the edge path (onto `[v 1, v 2]`, or to `v 1` when the
edge is a point). -/
theorem σ₂_mem_edgePath {z : ℂ} (hz : z ∈ segment ℝ (v 0) (v 3)) : σ₂ v z ∈ edgePath v := by
  by_cases h : v 3 = v 0
  · rw [h, segment_same] at hz
    rw [mem_singleton_iff.1 hz, σ₂_v0]
    exact vertex_mem_edgePath 1
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    refine mem_iUnion.2 ⟨1, ?_⟩
    show _ ∈ segment ℝ (v 1) (v 2)
    refine ⟨a, b, ha, hb, hab, ?_⟩
    have e : (a : ℂ) = 1 - b := by rw [show a = 1 - b by linarith]; push_cast; ring
    have h' : v 3 - v 0 ≠ 0 := sub_ne_zero.2 h
    simp only [σ₂, Complex.real_smul, e]
    field_simp
    ring

/-- A point of the region off the edge path is one point of the torus with itself only. -/
theorem eq_of_proj_eq {z w : quadrilateralRegion v} (h : proj v z = proj v w)
    (hz : (z : ℂ) ∉ edgePath v) : z = w := by
  have key : ∀ a b, Relation.EqvGen (fun z w : quadrilateralRegion v => smillieGluing v z w) a b →
      ((a : ℂ) ∉ edgePath v → b = a) ∧ ((b : ℂ) ∉ edgePath v → a = b) := by
    intro a b hab
    induction hab with
    | rel a b h =>
      rcases h with ⟨hs, hw⟩ | ⟨hs, hw⟩
      · exact ⟨fun ha => absurd (segment01_subset_edgePath v hs) ha,
          fun hb => absurd (by rw [hw]; exact σ₁_mem_edgePath v hs) hb⟩
      · exact ⟨fun ha => absurd (segment03_subset_edgePath v hs) ha,
          fun hb => absurd (by rw [hw]; exact σ₂_mem_edgePath v hs) hb⟩
    | refl a => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | symm a b _ ih => exact ⟨ih.2, ih.1⟩
    | trans a b c _ _ ih1 ih2 =>
      exact ⟨fun ha => (ih2.1 (by rw [ih1.1 ha]; exact ha)).trans (ih1.1 ha),
        fun hc => (ih1.2 (by rw [ih2.2 hc]; exact hc)).trans (ih2.2 hc)⟩
  exact ((key z w (Quot.eqvGen_exact h)).1 hz).symm

section Developed

variable {v} {p : ℂ} {r : ℝ} {ι : Type} {τ : ι → (ℂ ≃ᵃ[ℝ] ℂ)}

/-- A point of the region is the piece of its own pull-back by `τ i`. -/
theorem mem_region_piece (i : ι) (z : quadrilateralRegion v) :
    τ i ((τ i).symm z) ∈ quadrilateralRegion v := by
  rw [AffineEquiv.apply_symm_apply]
  exact z.2

/-- The piece of the pull-back of `z` by `τ i` is `z`, as a point of the torus. -/
theorem proj_piece (i : ι) (z : quadrilateralRegion v) :
    proj v ⟨_, mem_region_piece (τ := τ) i z⟩ = proj v z :=
  congrArg _ (Subtype.ext (AffineEquiv.apply_symm_apply _ _))

/-- `ψ` at the pull-back of `z` by `τ i`, when it lies in the disc, is the class of `z`. -/
theorem disc_inv_symm {ψ : ℂ → SmillieTorus v}
    (hψ : ∀ i u (hu : τ i u ∈ quadrilateralRegion v), u ∈ Metric.ball p r →
      ψ u = proj v ⟨_, hu⟩)
    {i : ι} {z : quadrilateralRegion v} (hz : (τ i).symm z ∈ Metric.ball p r) :
    ψ ((τ i).symm z) = proj v z :=
  (hψ i _ (mem_region_piece i z) hz).trans (proj_piece i z)

/-- `ψ` is injective on the disc: the disc meets each point of the torus at most once. -/
theorem disc_injOn (hD : DevelopedDisc v p r τ) {ψ : ℂ → SmillieTorus v}
    (hψ : ∀ i u (hu : τ i u ∈ quadrilateralRegion v), u ∈ Metric.ball p r →
      ψ u = proj v ⟨_, hu⟩) :
    InjOn ψ (Metric.ball p r) := by
  intro u hu u' hu' h
  obtain ⟨i, hi⟩ := hD.1 u hu
  obtain ⟨j, hj⟩ := hD.1 u' hu'
  rw [hψ i u hi hu, hψ j u' hj hu'] at h
  exact hD.2.2.1 i j u u' hi hj hu hu' h

/-- The class of `z` is in the image of the disc exactly when some pull-back of `z` lies in the
disc (the pieces form a union of fibres). -/
theorem disc_mem_image (hD : DevelopedDisc v p r τ) {ψ : ℂ → SmillieTorus v}
    (hψ : ∀ i u (hu : τ i u ∈ quadrilateralRegion v), u ∈ Metric.ball p r →
      ψ u = proj v ⟨_, hu⟩) (z : quadrilateralRegion v) :
    proj v z ∈ ψ '' Metric.ball p r ↔ ∃ i, (τ i).symm z ∈ Metric.ball p r := by
  constructor
  · rintro ⟨u, hu, h⟩
    obtain ⟨i, hi⟩ := hD.1 u hu
    rw [hψ i u hi hu] at h
    obtain ⟨j, u', hu', e⟩ := hD.2.2.2.2.2 _ _ h ⟨i, u, hu, rfl⟩
    refine ⟨j, ?_⟩
    rw [e, AffineEquiv.symm_apply_apply]
    exact hu'
  · rintro ⟨i, hi⟩
    exact ⟨_, hi, disc_inv_symm hψ hi⟩

/-- The inverse of `ψ` on the disc sends the class of `z` to its pull-back by any `τ i` that
lands in the disc. -/
theorem disc_invFunOn (hD : DevelopedDisc v p r τ) {ψ : ℂ → SmillieTorus v}
    (hψ : ∀ i u (hu : τ i u ∈ quadrilateralRegion v), u ∈ Metric.ball p r →
      ψ u = proj v ⟨_, hu⟩)
    {i : ι} {z : quadrilateralRegion v} (hz : (τ i).symm z ∈ Metric.ball p r) :
    Function.invFunOn ψ (Metric.ball p r) (proj v z) = (τ i).symm z := by
  rw [← disc_inv_symm hψ hz]
  exact (disc_injOn hD hψ).leftInvOn_invFunOn hz

/-- The image of the disc is open in the torus: its preimage in the region is the union of the
pull-backs of the disc by the `τ i`. -/
theorem disc_isOpen (hD : DevelopedDisc v p r τ) {ψ : ℂ → SmillieTorus v}
    (hψ : ∀ i u (hu : τ i u ∈ quadrilateralRegion v), u ∈ Metric.ball p r →
      ψ u = proj v ⟨_, hu⟩) :
    IsOpen (ψ '' Metric.ball p r) := by
  have ho : IsOpen (⋃ i, (fun z : quadrilateralRegion v => (τ i).symm z) ⁻¹'
      Metric.ball p r) :=
    isOpen_iUnion fun i => Metric.isOpen_ball.preimage
      ((τ i).symm.continuous_of_finiteDimensional.comp continuous_subtype_val)
  refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
  convert ho using 1
  ext z
  simp only [mem_preimage, mem_iUnion]
  exact disc_mem_image hD hψ z

/-- The inverse of `ψ` is continuous on the image of the disc: near the class of `z` it is the
pull-back by one `τ i`. -/
theorem disc_continuousOn_inv (hD : DevelopedDisc v p r τ) {ψ : ℂ → SmillieTorus v}
    (hψ : ∀ i u (hu : τ i u ∈ quadrilateralRegion v), u ∈ Metric.ball p r →
      ψ u = proj v ⟨_, hu⟩) :
    ContinuousOn (Function.invFunOn ψ (Metric.ball p r)) (ψ '' Metric.ball p r) := by
  rw [continuousOn_open_iff (disc_isOpen hD hψ)]
  intro t ht
  have ho : IsOpen (⋃ i, (fun z : quadrilateralRegion v => (τ i).symm z) ⁻¹'
      (Metric.ball p r ∩ t)) :=
    isOpen_iUnion fun i => (Metric.isOpen_ball.inter ht).preimage
      ((τ i).symm.continuous_of_finiteDimensional.comp continuous_subtype_val)
  refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
  convert ho using 1
  ext z
  simp only [mem_preimage, mem_iUnion, mem_inter_iff]
  constructor
  · rintro ⟨hz, hzt⟩
    obtain ⟨i, hi⟩ := (disc_mem_image hD hψ z).1 hz
    exact ⟨i, hi, by rwa [disc_invFunOn hD hψ hi] at hzt⟩
  · rintro ⟨i, hi, hit⟩
    exact ⟨(disc_mem_image hD hψ z).2 ⟨i, hi⟩, by rwa [disc_invFunOn hD hψ hi]⟩

/-- `ψ` is continuous on the disc: the region is closed and the family finite, so near a point of
the disc each piece is off the region or near the pieces over that point. -/
theorem disc_continuousOn [Finite ι] (hD : DevelopedDisc v p r τ) {ψ : ℂ → SmillieTorus v}
    (hψ : ∀ i u (hu : τ i u ∈ quadrilateralRegion v), u ∈ Metric.ball p r →
      ψ u = proj v ⟨_, hu⟩) :
    ContinuousOn ψ (Metric.ball p r) := by
  rw [continuousOn_open_iff Metric.isOpen_ball]
  intro W hW
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.1 (hW.preimage continuous_quot_mk)
  rw [isOpen_iff_mem_nhds]
  rintro u₀ ⟨hu₀, hW₀⟩
  have hev : ∀ i, ∀ᶠ u in 𝓝 u₀, τ i u ∈ quadrilateralRegion v → τ i u ∈ O := by
    intro i
    have hc : Continuous (τ i) := (τ i).continuous_of_finiteDimensional
    by_cases hi : τ i u₀ ∈ quadrilateralRegion v
    · have h0 : (⟨τ i u₀, hi⟩ : quadrilateralRegion v) ∈ Subtype.val ⁻¹' O := by
        rw [hOW]
        show proj v ⟨τ i u₀, hi⟩ ∈ W
        rw [← hψ i u₀ hi hu₀]
        exact hW₀
      exact Filter.Eventually.mono (hc.continuousAt.preimage_mem_nhds (hO.mem_nhds h0))
        fun u hu _ => hu
    · exact Filter.Eventually.mono
        (hc.continuousAt.preimage_mem_nhds ((isClosed_region v).isOpen_compl.mem_nhds hi))
        fun u hu hu' => absurd hu' hu
  filter_upwards [Filter.eventually_all.2 hev, Metric.isOpen_ball.mem_nhds hu₀] with u h hu
  refine ⟨hu, ?_⟩
  obtain ⟨i, hi⟩ := hD.1 u hu
  show ψ u ∈ W
  rw [hψ i u hi hu]
  have hm : (⟨τ i u, hi⟩ : quadrilateralRegion v) ∈ Subtype.val ⁻¹' O := h i hi
  rw [hOW] at hm
  exact hm

end Developed

/-- (H1b) The generic chart lemma: a developed disc with a finite family gives a Smillie chart
onto the disc that sends each piece `τ i u` to `u`. -/
theorem chartOfDevelopedDisc : ChartOfDevelopedDisc v := by
  intro p r ι _ τ hr hD
  classical
  let ψ : ℂ → SmillieTorus v := fun u =>
    if h : ∃ i, τ i u ∈ quadrilateralRegion v then proj v ⟨_, h.choose_spec⟩
    else proj v ⟨v 0, vertex_mem_region 0⟩
  have hψ : ∀ i u (hu : τ i u ∈ quadrilateralRegion v), u ∈ Metric.ball p r →
      ψ u = proj v ⟨_, hu⟩ := by
    intro i u hu hub
    have h : ∃ i, τ i u ∈ quadrilateralRegion v := ⟨i, hu⟩
    have e : ψ u = proj v ⟨_, h.choose_spec⟩ := dif_pos h
    rw [e]
    exact hD.2.1 _ _ u _ _ hub
  let φ : PartialHomeomorph (SmillieTorus v) ℂ :=
    { toFun := Function.invFunOn ψ (Metric.ball p r)
      invFun := ψ
      source := ψ '' Metric.ball p r
      target := Metric.ball p r
      map_source' := fun _ hx => Function.invFunOn_mem hx
      map_target' := fun _ hu => mem_image_of_mem ψ hu
      left_inv' := fun _ hx => Function.invFunOn_eq hx
      right_inv' := fun _ hu => (disc_injOn hD hψ).leftInvOn_invFunOn hu
      continuousOn_toFun := disc_continuousOn_inv hD hψ
      continuousOn_invFun := disc_continuousOn hD hψ }
  have hG : ∀ z : quadrilateralRegion v, ∃ g : ℂ ≃ᵃ[ℝ] ℂ, proj v z ∈ φ.source →
      ∃ i, g = (τ i).symm ∧ (τ i).symm z ∈ Metric.ball p r := by
    intro z
    by_cases hz : proj v z ∈ φ.source
    · obtain ⟨i, hi⟩ := (disc_mem_image hD hψ z).1 hz
      exact ⟨(τ i).symm, fun _ => ⟨i, rfl, hi⟩⟩
    · exact ⟨AffineEquiv.refl ℝ ℂ, fun h => absurd h hz⟩
  choose G hG using hG
  have hφ : IsSmillieChart v φ := by
    refine ⟨disc_isOpen hD hψ, Metric.isOpen_ball, G, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨i, hGi, hi⟩ := hG z hz
      have hc : Continuous fun w : quadrilateralRegion v => (τ i).symm w :=
        (τ i).symm.continuous_of_finiteDimensional.comp continuous_subtype_val
      filter_upwards [hc.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hi)]
        with w hw
      rw [hGi]
      exact disc_invFunOn hD hψ hw
    · intro z w hz hw hzs u
      obtain ⟨i, hGi, hi⟩ := hG z hzs
      have hzw : proj v z = proj v w := Quot.sound (Or.inl ⟨hz, hw⟩)
      obtain ⟨j, hGj, hj⟩ := hG w (by rw [← hzw]; exact hzs)
      have e : (τ i).symm z = (τ j).symm w :=
        hD.2.2.1 i j _ _ (mem_region_piece i z) (mem_region_piece j w) hi hj
          ((proj_piece i z).trans (hzw.trans (proj_piece j w).symm))
      have hτ := hD.2.2.2.1 i j _ hi (by rw [AffineEquiv.apply_symm_apply]; exact hz)
        (by rw [AffineEquiv.apply_symm_apply, e, AffineEquiv.apply_symm_apply]; exact hw.symm)
      rw [hGi, hGj, AffineEquiv.symm_apply_eq, hτ, AffineEquiv.apply_symm_apply]
    · intro z w hz hw hzs u
      obtain ⟨i, hGi, hi⟩ := hG z hzs
      have hzw : proj v z = proj v w := Quot.sound (Or.inr ⟨hz, hw⟩)
      obtain ⟨j, hGj, hj⟩ := hG w (by rw [← hzw]; exact hzs)
      have e : (τ i).symm z = (τ j).symm w :=
        hD.2.2.1 i j _ _ (mem_region_piece i z) (mem_region_piece j w) hi hj
          ((proj_piece i z).trans (hzw.trans (proj_piece j w).symm))
      have hτ := hD.2.2.2.2.1 i j _ hi (by rw [AffineEquiv.apply_symm_apply]; exact hz)
        (by rw [AffineEquiv.apply_symm_apply, e, AffineEquiv.apply_symm_apply]; exact hw.symm)
      rw [hGi, hGj, AffineEquiv.symm_apply_eq, hτ, AffineEquiv.apply_symm_apply]
  refine ⟨φ, hφ, rfl, ?_⟩
  intro i u hu hub
  have e := hψ i u hu hub
  refine ⟨by rw [← e]; exact mem_image_of_mem ψ hub, ?_⟩
  show Function.invFunOn ψ (Metric.ball p r) (proj v ⟨_, hu⟩) = u
  rw [← e]
  exact (disc_injOn hD hψ).leftInvOn_invFunOn hub

/-- At a point `z` of the region off the edge path, a ball about `z` inside the region and off the
edge path is a developed disc for the one-element family `id`. -/
theorem developedDisc_interior {z : ℂ} (hz : z ∈ quadrilateralRegion v)
    (hzE : z ∉ edgePath v) :
    ∃ r > 0, DevelopedDisc v z r (fun _ : Unit => AffineEquiv.refl ℝ ℂ) := by
  have hN : quadrilateralRegion v ∩ (edgePath v)ᶜ ∈ 𝓝 z :=
    Filter.inter_mem (interiorNbhd v z hz hzE) ((isClosed_edgePath v).isOpen_compl.mem_nhds hzE)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨r, hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    exact ⟨(), (hsub hu).1⟩
  · intro _ _ u _ _ _
    rfl
  · intro _ _ u u' hi hj hu _ h
    exact congrArg Subtype.val (eq_of_proj_eq v h (hsub hu).2)
  · intro _ _ u hu h
    exact absurd (segment01_subset_edgePath v h) (hsub hu).2
  · intro _ _ u hu h
    exact absurd (segment03_subset_edgePath v h) (hsub hu).2
  · rintro a b h ⟨_, u, hu, e⟩
    refine ⟨(), u, hu, ?_⟩
    have hab := eq_of_proj_eq v h (by rw [e]; exact (hsub hu).2)
    rw [← hab]
    exact e

/-- The interior chart, from the chart lemma: a point of the region off the edge path has a
Smillie chart that is the inclusion near it; the edge clauses of `ChartAt` hold there vacuously. -/
theorem interiorChart_of (hB : ChartOfDevelopedDisc v) (z : quadrilateralRegion v)
    (hzE : (z : ℂ) ∉ edgePath v) :
    ∃ φ ∈ smillieAtlas v, proj v z ∈ φ.source ∧
      (∀ᶠ y in 𝓝 (z : ℂ), ∀ hy : y ∈ quadrilateralRegion v, φ (proj v ⟨y, hy⟩) = y) ∧
      ((z : ℂ) ∈ segment ℝ (v 0) (v 1) → ∀ᶠ u in 𝓝 (z : ℂ),
        ∀ hu : σ₁ v u ∈ quadrilateralRegion v, φ (proj v ⟨σ₁ v u, hu⟩) = u) ∧
      ((z : ℂ) ∈ segment ℝ (v 0) (v 3) → ∀ᶠ u in 𝓝 (z : ℂ),
        ∀ hu : σ₂ v u ∈ quadrilateralRegion v, φ (proj v ⟨σ₂ v u, hu⟩) = u) := by
  obtain ⟨r, hr, hD⟩ := developedDisc_interior v z.2 hzE
  obtain ⟨φ, hφ, -, hφz⟩ := hB z r Unit _ hr hD
  refine ⟨φ, hφ, (hφz () z z.2 (Metric.mem_ball_self hr)).1, ?_,
    fun h => absurd (segment01_subset_edgePath v h) hzE,
    fun h => absurd (segment03_subset_edgePath v h) hzE⟩
  filter_upwards [Metric.ball_mem_nhds (z : ℂ) hr] with y hy hyR
  exact (hφz () y hyR hy).2

/-- The interior chart: a point of the region off the edge path has a Smillie chart that is the
inclusion near it, in the form of `ChartAt` at that point. -/
theorem interiorChart (z : quadrilateralRegion v) (hzE : (z : ℂ) ∉ edgePath v) :
    ∃ φ ∈ smillieAtlas v, proj v z ∈ φ.source ∧
      (∀ᶠ y in 𝓝 (z : ℂ), ∀ hy : y ∈ quadrilateralRegion v, φ (proj v ⟨y, hy⟩) = y) ∧
      ((z : ℂ) ∈ segment ℝ (v 0) (v 1) → ∀ᶠ u in 𝓝 (z : ℂ),
        ∀ hu : σ₁ v u ∈ quadrilateralRegion v, φ (proj v ⟨σ₁ v u, hu⟩) = u) ∧
      ((z : ℂ) ∈ segment ℝ (v 0) (v 3) → ∀ᶠ u in 𝓝 (z : ℂ),
        ∀ hu : σ₂ v u ∈ quadrilateralRegion v, φ (proj v ⟨σ₂ v u, hu⟩) = u) :=
  interiorChart_of v (chartOfDevelopedDisc v) z hzE

end SmillieAffine
