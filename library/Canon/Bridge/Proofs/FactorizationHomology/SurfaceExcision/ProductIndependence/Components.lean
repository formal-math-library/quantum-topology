/-
The components of a surface without boundary that is the product of a curve and the line.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.ContractiblePlane
import Canon.FactorizationHomology.SurfaceExcision
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Topology.LineOrCircle

/-!
# Components of a product of a curve and the line

Let a surface be homeomorphic to `Y × ℝ`.  A point of the surface is in its interior exactly when
its coordinate in `Y` has a neighbourhood that is an open arc, for a curve `Y` with or without end
points.  If all points of `Y` have such neighbourhoods, every component of the surface is carried
onto the product with the line of a component of `Y`, which is a line or a circle.

## Main results

* `FactorizationHomology.exists_arc_of_isPlanarAt`: a point `y` of a curve such that `(y, t)` is
  planar lies in an open arc.
* `FactorizationHomology.isPlanarAt_prod_iff`: planarity of `(y, t)` does not depend on `t`.
* `FactorizationHomology.Surface.exists_product_coordinates`: the coordinates of a component.
-/

universe u

open Set Topology
open scoped NNReal Manifold ContDiff

noncomputable section

namespace FactorizationHomology

variable {Y : Type*} [TopologicalSpace Y]

/-- A point with a chart in the line lies in an open arc. -/
theorem exists_arc_of_chart {y : Y} (e : OpenPartialHomeomorph Y ℝ) (hy : y ∈ e.source) :
    ∃ g : ℝ → Y, IsOpenEmbedding g ∧ y ∈ range g := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hy)
  let f := (OpenPartialHomeomorph.univBall (e y) r).trans e.symm
  have hf : f.source = univ := by
    refine eq_univ_of_forall fun t => ⟨?_, hsub ?_⟩
    · simp
    · rw [← OpenPartialHomeomorph.univBall_target (e y) hr]
      exact OpenPartialHomeomorph.map_source _ (by simp)
  refine ⟨f, f.isOpenEmbedding hf, 0, ?_⟩
  show e.symm (OpenPartialHomeomorph.univBall (e y) r 0) = y
  rw [OpenPartialHomeomorph.univBall_apply_zero, e.left_inv hy]

/-- The origin is not a planar point of the closed half-plane. -/
theorem not_isPlanarAt_halfPlane : ¬ _root_.Surface.IsPlanarAt ((0, 0) : ℝ≥0 × ℝ) := by
  intro h
  let E := EuclideanSpace ℝ (Fin 2)
  have hR : ∀ v : ℝ × ℝ, _root_.Surface.IsPlanarAt v := fun v => by
    let L : E ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp [E])
    rw [← L.toHomeomorph.apply_symm_apply v, _root_.Surface.isPlanarAt_homeomorph_iff]
    exact _root_.Surface.isPlanarAt_euclideanSpace _
  let A : Set (ℝ × ℝ) := {p | 0 ≤ p.1}
  let ψ : ℝ≥0 × ℝ ≃ₜ A :=
    { toFun := fun q => ⟨((q.1 : ℝ), q.2), q.1.2⟩
      invFun := fun p => (⟨p.1.1, p.2⟩, p.1.2)
      left_inv := fun q => rfl
      right_inv := fun p => rfl
      continuous_toFun := ((NNReal.continuous_coe.comp continuous_fst).prodMk
        continuous_snd).subtype_mk _
      continuous_invFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val) }
  have hnhds : A ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
    _root_.Surface.IsPlanarAt.mem_nhds_of_subtype (A := A) (le_refl (0 : ℝ)) (hR _)
      ((_root_.Surface.isPlanarAt_homeomorph_iff ψ (x := (0, 0))).2 h)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  have : ((-(ε / 2), 0) : ℝ × ℝ) ∈ A := hball (by
    simp only [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_neg,
      abs_of_pos (half_pos hε), max_eq_left (half_pos hε).le]
    linarith)
  have : (0 : ℝ) ≤ -(ε / 2) := this
  linarith

/-- Planarity of a point of `Y × ℝ` depends only on its first coordinate. -/
theorem isPlanarAt_prod_iff (y : Y) (t t' : ℝ) :
    _root_.Surface.IsPlanarAt (y, t) ↔ _root_.Surface.IsPlanarAt (y, t') := by
  rw [← _root_.Surface.isPlanarAt_homeomorph_iff
    ((Homeomorph.refl Y).prodCongr (Homeomorph.addRight (t' - t))) (x := (y, t))]
  simp

/-- A point `y` of a curve with or without end points such that `(y, t)` is planar lies in an open
arc of the curve. -/
theorem exists_arc_of_isPlanarAt (hY : IsManifoldWithCorners 1 Y) {y : Y} {t : ℝ}
    (h : _root_.Surface.IsPlanarAt (y, t)) : ∃ g : ℝ → Y, IsOpenEmbedding g ∧ y ∈ range g := by
  obtain ⟨k, l, e, hkl, hy⟩ := hY.2.2 y
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain rfl : l = 1 := by omega
    exact exists_arc_of_chart (e.transHomeomorph ((Homeomorph.uniqueProd (Fin 0 → ℝ≥0)
      (Fin 1 → ℝ)).trans (Homeomorph.funUnique (Fin 1) ℝ))) hy
  · obtain rfl : k = 1 := by omega
    obtain rfl : l = 0 := by omega
    let e' : OpenPartialHomeomorph Y ℝ≥0 := e.transHomeomorph
      ((Homeomorph.prodUnique (Fin 1 → ℝ≥0) (Fin 0 → ℝ)).trans
        (Homeomorph.funUnique (Fin 1) ℝ≥0))
    rcases eq_or_ne (e' y) 0 with h0 | h0
    · exfalso
      let D : Set (Y × ℝ) := e'.source ×ˢ univ
      have hD : IsOpen D := e'.open_source.prod isOpen_univ
      let j : D → ℝ≥0 × ℝ := fun q => (e' q.1.1, q.1.2)
      have hj : IsOpenEmbedding j := by
        have h1 : IsOpenEmbedding fun q : e'.source × ℝ => (e' q.1, q.2) :=
          e'.isOpenEmbedding_restrict.prodMap IsOpenEmbedding.id
        let ι : D → e'.source × ℝ := fun q => (⟨q.1.1, q.2.1⟩, q.1.2)
        have hι : IsOpenEmbedding ι := by
          refine IsOpenEmbedding.of_comp ι
            (e'.open_source.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id) ?_
          exact hD.isOpenEmbedding_subtypeVal
        exact h1.comp hι
      have hD' : _root_.Surface.IsPlanarAt (⟨(y, 0), hy, trivial⟩ : D) :=
        (_root_.Surface.isPlanarAt_subtype_iff hD).1 ((isPlanarAt_prod_iff y t 0).1 h)
      have := hD'.map hj
      simp only [j, h0] at this
      exact not_isPlanarAt_halfPlane this
    · have hpos : 0 < e' y := pos_iff_ne_zero.2 h0
      let c : OpenPartialHomeomorph ℝ≥0 ℝ :=
        { toFun := (↑)
          invFun := Real.toNNReal
          source := Ioi 0
          target := Ioi 0
          map_source' := fun a ha => NNReal.coe_pos.2 ha
          map_target' := fun a ha => Real.toNNReal_pos.2 ha
          left_inv' := fun a _ => Real.toNNReal_coe
          right_inv' := fun a ha => Real.coe_toNNReal _ (le_of_lt ha)
          open_source := isOpen_Ioi
          open_target := isOpen_Ioi
          continuousOn_toFun := NNReal.continuous_coe.continuousOn
          continuousOn_invFun := continuous_real_toNNReal.continuousOn }
      exact exists_arc_of_chart (e'.trans c) ⟨hy, hpos⟩

/-- The component of `(y, t)` in a product with the line is the product of the component of `y`
with the line. -/
theorem connectedComponent_prod_real (y : Y) (t : ℝ) :
    connectedComponent (y, t) = connectedComponent y ×ˢ (univ : Set ℝ) := by
  refine Subset.antisymm (fun p hp => ⟨?_, trivial⟩) ?_
  · exact continuous_fst.image_connectedComponent_subset _ (mem_image_of_mem _ hp)
  · exact (isPreconnected_connectedComponent.prod isPreconnected_univ).subset_connectedComponent
      ⟨mem_connectedComponent, trivial⟩

/-- A space in which every point lies in an open arc is locally connected. -/
theorem locallyConnectedSpace_of_arcs (h : ∀ y : Y, ∃ g : ℝ → Y, IsOpenEmbedding g ∧ y ∈ range g) :
    LocallyConnectedSpace Y := by
  refine locallyConnectedSpace_iff_connected_subsets.2 fun y U hU => ?_
  obtain ⟨g, hg, t, rfl⟩ := h y
  obtain ⟨V, hV, hc, hsub⟩ :=
    locallyConnectedSpace_iff_connected_subsets.1 inferInstance t (g ⁻¹' U)
      (hg.continuous.continuousAt.preimage_mem_nhds hU)
  exact ⟨g '' V, hg.isOpenMap.image_mem_nhds hV, hc.image _ hg.continuous.continuousOn,
    image_subset_iff.2 hsub⟩

namespace Surface

variable {s : Bool}

/-- Every component of a surface homeomorphic to `Y × ℝ`, for a space `Y` of which every point
lies in an open arc, has coordinates in `ℝ × ℝ` or in `Circle × ℝ` with the same second
coordinate. -/
theorem exists_product_coordinates (N : Surface.{u} s) (h : N ≃ₜ Y × ℝ)
    (hY : ∀ y : Y, ∃ g : ℝ → Y, IsOpenEmbedding g ∧ y ∈ range g) (x : N) :
    (∃ c : connectedComponent x ≃ₜ ℝ × ℝ, ∀ z, (c z).2 = (h z).2) ∨
      ∃ c : connectedComponent x ≃ₜ Circle × ℝ, ∀ z, (c z).2 = (h z).2 := by
  have := locallyConnectedSpace_of_arcs hY
  have : LocallyConnectedSpace N := h.isOpenEmbedding.locallyConnectedSpace
  have : T2Space (Y × ℝ) := h.t2Space
  have : T2Space Y :=
    (isEmbedding_prodMkLeft (0 : ℝ) : Topology.IsEmbedding fun y : Y => (y, (0 : ℝ))).t2Space
  set Z : Set Y := connectedComponent (h x).1
  have himg : ∀ z, z ∈ connectedComponent x ↔ (h z).1 ∈ Z := fun z => by
    have h1 : h '' connectedComponent x = connectedComponent (h x) :=
      Subset.antisymm (h.continuous.image_connectedComponent_subset x) fun w hw =>
        ⟨h.symm w, by
          have := h.symm.continuous.image_connectedComponent_subset (h x) (mem_image_of_mem _ hw)
          rwa [h.symm_apply_apply] at this, h.apply_symm_apply w⟩
    rw [← h.injective.mem_set_image (s := connectedComponent x), h1]
    conv_lhs => rw [show h x = ((h x).1, (h x).2) from rfl, connectedComponent_prod_real]
    exact and_iff_left trivial
  let c₀ : connectedComponent x ≃ₜ Z × ℝ :=
    { toFun := fun z => (⟨(h z).1, (himg z).1 z.2⟩, (h z).2)
      invFun := fun p => ⟨h.symm (p.1, p.2), (himg _).2 (by simpa using p.1.2)⟩
      left_inv := fun z => Subtype.ext (by simp)
      right_inv := fun p => Prod.ext (Subtype.ext (by simp)) (by simp)
      continuous_toFun := ((continuous_fst.comp (h.continuous.comp
        continuous_subtype_val)).subtype_mk _).prodMk
          (continuous_snd.comp (h.continuous.comp continuous_subtype_val))
      continuous_invFun := (h.symm.continuous.comp ((continuous_subtype_val.comp
        continuous_fst).prodMk continuous_snd)).subtype_mk _ }
  -- the component is second countable
  have : SecondCountableTopology (connectedComponent x) := by
    let O : TopologicalSpace.Opens N := ⟨connectedComponent x, isOpen_connectedComponent⟩
    have : ConnectedSpace O := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    have : LocallyCompactSpace O := isOpen_connectedComponent.locallyCompactSpace
    have : SigmaCompactSpace O := sigmaCompactSpace_of_connectedSpace O
    have : SecondCountableTopology N.model := N.corners.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact N.model O
  have : SecondCountableTopology (Z × ℝ) := c₀.symm.isEmbedding.secondCountableTopology
  have : SecondCountableTopology Z :=
    (isEmbedding_prodMkLeft (0 : ℝ) :
      Topology.IsEmbedding fun y : Z => (y, (0 : ℝ))).secondCountableTopology
  have : ConnectedSpace Z := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have harcs : ∀ z : Z, ∃ g : ℝ → Z, IsOpenEmbedding g ∧ z ∈ range g := fun z => by
    obtain ⟨g, hg, t, ht⟩ := hY z
    have hgZ : ∀ r, g r ∈ Z := fun r => by
      show g r ∈ connectedComponent (h x).1
      rw [connectedComponent_eq z.2]
      exact (isPreconnected_range hg.continuous).subset_connectedComponent ⟨t, ht⟩ ⟨r, rfl⟩
    exact ⟨fun r => ⟨g r, hgZ r⟩, IsOpenEmbedding.of_comp (fun r => (⟨g r, hgZ r⟩ : Z))
      isOpen_connectedComponent.isOpenEmbedding_subtypeVal hg, t, Subtype.ext ht⟩
  rcases OpenArc.nonempty_homeomorph_real_or_circle harcs with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact .inl ⟨c₀.trans (e.prodCongr (Homeomorph.refl ℝ)), fun z => rfl⟩
  · exact .inr ⟨c₀.trans (e.prodCongr (Homeomorph.refl ℝ)), fun z => rfl⟩

end Surface

end FactorizationHomology

end
