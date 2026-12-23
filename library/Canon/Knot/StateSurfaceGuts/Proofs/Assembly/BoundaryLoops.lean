/-
Every boundary component of a pared manifold cut into balls by discs carries an essential loop.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Crossing
import Canon.Lemmas.SkeinStructure.Guts.GutsEuler

/-!
# Boundary components reach the parabolic locus

A boundary component that misses the slabs of a disc system is open and closed in the sphere of
its ball, so it is that sphere; then the ball has no side and is the whole manifold.  So when
there is a disc and the discs have edges, every boundary component meets a rim, hence the
parabolic locus, hence an annulus, whose core has infinite order in the manifold.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_mem_parabolic`.
* `SkeinStructure.Guts.DiscSystem.exists_loop_boundary`: the hypothesis on boundary loops of
  `SkeinStructure.Guts.negEulerCharacteristic_guts_eq`.
-/

open Set Metric Topology TopManifold
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ} (D : DiscSystem P m)

/-- The closed slabs of height one form a closed set. -/
theorem isClosed_closedSlabs :
    IsClosed (⋃ i, D.slab i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := by
  refine isClosed_iUnion_of_finite fun i => IsCompact.isClosed ?_
  refine IsCompact.image ?_ (D.isOpenEmbedding_slab i).continuous
  convert (isCompact_univ : IsCompact (univ : Set (closedBall (0 : ℂ) 1))).prod
    (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)) using 1
  ext p
  simp

/-- A point of the ball off the boundary and off the closed slabs is an inner point of the ball. -/
theorem norm_lt_one_of_notMem (hX : IsTopologicalManifold 3 X) {x₀ : X}
    (a : ↥(connectedComponentIn D.cut x₀) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (y : ↥(connectedComponentIn D.cut x₀)) (hy : (y : X) ∉ boundary 3 X)
    (hs : ∀ i, (y : X) ∉ D.slab i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) :
    ‖(a y : EuclideanSpace ℝ (Fin 3))‖ < 1 := by
  classical
  have := IsTopologicalManifold.locallyPathConnectedSpace hX
  set O : Set X := (⋃ i, D.slab i '' {p | p.2 ∈ Icc (-1 : ℝ) 1})ᶜ with hO
  have hOo : IsOpen O := D.isClosed_closedSlabs.isOpen_compl
  have hyO : (y : X) ∈ O := by simpa [hO] using hs
  have hOcut : O ⊆ D.cut := fun z hz i ⟨p, hp, hpz⟩ =>
    hz (mem_iUnion.2 ⟨i, p, Ioo_subset_Icc_self hp, hpz⟩)
  have hV : IsOpen (connectedComponentIn O y) := hOo.connectedComponentIn
  have hVB : connectedComponentIn O y ⊆ connectedComponentIn D.cut x₀ :=
    (connectedComponentIn_mono _ hOcut).trans (connectedComponentIn_eq y.2).symm.subset
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), (y : X) ∈ Φ.source :=
    (hX.2.2 (y : X)).resolve_right fun ⟨_, h⟩ => hy h
  set U : Set (EuclideanSpace ℝ (Fin 3)) :=
    Φ.target ∩ Φ.symm ⁻¹' connectedComponentIn O y with hUdef
  have hU : IsOpen U := Φ.isOpen_inter_preimage_symm hV
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v =>
    if h : Φ.symm v ∈ connectedComponentIn D.cut x₀ then (a ⟨_, h⟩ : EuclideanSpace ℝ (Fin 3))
    else 0
  have hf : ∀ v (hv : v ∈ U), f v = a ⟨Φ.symm v, hVB hv.2⟩ := fun v hv => dif_pos _
  have hopen : IsOpen (f '' U) := by
    refine Brouwer.isOpen_image_of_injOn hU ?_ fun v hv w hw h => ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp (a.continuous.comp
        (((Φ.continuousOn_symm.mono inter_subset_left).domRestrict).subtype_mk
          fun v => hVB v.2.2))).congr fun v => ?_
      exact (hf v v.2).symm
    · rw [hf v hv, hf w hw] at h
      exact Φ.symm.injOn hv.1 hw.1 (congrArg Subtype.val (a.injective (Subtype.ext h)))
  have hsub : f '' U ⊆ closedBall 0 1 := by
    rintro _ ⟨v, hv, rfl⟩
    rw [hf v hv]
    exact (a _).2
  have hmem : (a y : EuclideanSpace ℝ (Fin 3)) ∈ f '' U := by
    have hv : Φ y ∈ U := ⟨Φ.map_source hΦ, by
      rw [mem_preimage, Φ.left_inv hΦ]; exact mem_connectedComponentIn hyO⟩
    refine ⟨Φ y, hv, ?_⟩
    rw [hf _ hv]
    exact congrArg Subtype.val (congrArg a (Subtype.ext (Φ.left_inv hΦ)))
  have hball := interior_maximal hsub hopen hmem
  rwa [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at hball

/-- **Every boundary component meets the parabolic locus** when there is a disc and every disc
has an edge. -/
theorem exists_mem_parabolic (hX : IsPared P) (hD : ∀ i, D.sides i ≠ 0) (hm : 0 < m)
    (x : boundary 3 X) : ∃ y ∈ connectedComponent x, (y : X) ∈ parabolic P := by
  classical
  have := hX.connectedSpace
  have hXm := hX.isManifold
  have := IsTopologicalManifold.locallyPathConnectedSpace hXm
  by_cases hrim : ∃ y ∈ connectedComponent x, ∃ i, (y : X) ∈ range (D.slab i)
  · obtain ⟨y, hy, i, ⟨z, t⟩, hzt⟩ := hrim
    have hz : ‖(z : ℂ)‖ = 1 := (D.slab_mem_boundary_iff i (z, t)).1 (hzt ▸ y.2)
    let g : Circle → boundary 3 X := fun u =>
      ⟨D.slab i (⟨u, by simp [mem_closedBall, Circle.norm_coe]⟩, t),
        (D.slab_mem_boundary_iff i _).2 (Circle.norm_coe u)⟩
    have hg : Continuous g :=
      ((D.isOpenEmbedding_slab i).continuous.comp (by fun_prop)).subtype_mk _
    have hyg : y ∈ range g := by
      refine ⟨⟨(z : ℂ), by simpa [mem_sphere_zero_iff_norm, Submonoid.unitSphere] using hz⟩,
        Subtype.ext ?_⟩
      exact hzt
    obtain ⟨u, hu⟩ : ∃ u : Circle, ((u : ℂ) ^ D.sides i).im < 0 := by
      refine ⟨Circle.exp (-(Real.pi / (2 * D.sides i))), ?_⟩
      rw [Circle.coe_exp, ← Complex.exp_nat_mul]
      have : (D.sides i : ℂ) * ((-(Real.pi / (2 * D.sides i)) : ℝ) * Complex.I) =
          ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
        have := hD i
        push_cast
        field_simp
      rw [this, Complex.exp_ofReal_mul_I_im]
      simp
    refine ⟨g u, ?_, subset_closure ⟨(g u).2, fun h => not_lt.2 ?_ hu⟩⟩
    · rw [connectedComponent_eq hy]
      exact (isPreconnected_range hg).subset_connectedComponent hyg (mem_range_self u)
    · exact ((D.slab_mem_iff i _).1 h).2
  simp only [not_exists, not_and] at hrim
  exfalso
  have hxcut : (x : X) ∈ D.cut := fun i h =>
    hrim x mem_connectedComponent i (image_subset_range _ _ h)
  obtain ⟨a⟩ := D.nonempty_homeomorph_ball x hxcut
  set B := connectedComponentIn D.cut (x : X)
  set C : Set X := Subtype.val '' connectedComponent x with hCdef
  have hCB : C ⊆ B := (isPreconnected_connectedComponent.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
    ⟨x, mem_connectedComponent, rfl⟩ (by
      rintro _ ⟨y, hy, rfl⟩ i h
      exact hrim y hy i (image_subset_range _ _ h))
  let Sph : Set ↥B := a ⁻¹' {v | ‖(v : EuclideanSpace ℝ (Fin 3))‖ = 1}
  have hSph : IsPreconnected Sph := by
    rw [show Sph = a.symm '' {v | ‖(v : EuclideanSpace ℝ (Fin 3))‖ = 1} from
      (congrFun a.image_symm _).symm]
    refine (IsInducing.subtypeVal.isPreconnected_image.1 ?_).image _ a.symm.continuous.continuousOn
    have h : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [← Module.finrank_eq_rank]
      exact_mod_cast (by simp : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))
    show IsPreconnected (Subtype.val ''
      {v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 | ‖(v : EuclideanSpace ℝ (Fin 3))‖ = 1})
    rw [show Subtype.val '' {v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ‖(v : EuclideanSpace ℝ (Fin 3))‖ = 1} = sphere 0 1 from Set.ext fun v =>
      ⟨fun ⟨w, hw, h⟩ => h ▸ mem_sphere_zero_iff_norm.2 hw, fun hv => ⟨⟨v,
        sphere_subset_closedBall hv⟩, mem_sphere_zero_iff_norm.1 hv, rfl⟩⟩]
    exact isPreconnected_sphere h 0 1
  -- the component is open and closed in the sphere
  have hcl : IsClosed C := by
    have hb := isClosed_boundary_of_forall_exists_chart fun z => hXm.exists_halfSpace_chart z
    exact hb.isClosedMap_subtype_val _ isClosed_connectedComponent
  have : LocallyConnectedSpace (boundary 3 X) := by
    choose e he using fun z : boundary 3 X => exists_chart_boundary (n := 2) z
    let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (boundary 3 X) :=
      { atlas := range e, chartAt := e, mem_chart_source := he,
        chart_mem_atlas := mem_range_self }
    exact ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  obtain ⟨Q, hQ, hQx⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent (x := x))
  have hsplit : ∀ y ∈ Sph, (y : X) ∈ C ∨ (y : X) ∉ C ∧ ((y : X) ∈ boundary 3 X \ Q ∨
      ∃ i, (y : X) ∈ D.slab i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := by
    intro y hy
    by_cases hyC : (y : X) ∈ C
    · exact Or.inl hyC
    refine Or.inr ⟨hyC, ?_⟩
    by_contra h
    simp only [not_or, not_exists] at h
    by_cases hyb : (y : X) ∈ boundary 3 X
    · exact hyC ⟨⟨y, hyb⟩, hQx.subset (by by_contra hq; exact h.1 ⟨hyb, hq⟩), rfl⟩
    · exact (norm_lt_one_of_notMem D hXm a y hyb h.2).ne hy
  have hclosed : IsClosed (boundary 3 X \ Q ∪
      ⋃ i, D.slab i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) :=
    ((isClosed_boundary_of_forall_exists_chart fun z => hXm.exists_halfSpace_chart z).sdiff
      hQ).union D.isClosed_closedSlabs
  have hxS : (⟨x, mem_connectedComponentIn hxcut⟩ : ↥B) ∈ Sph :=
    D.norm_eq_one_of_mem_boundary a _ x.2
  have hall : ∀ y ∈ Sph, (y : X) ∈ C := by
    intro y hy
    by_contra hyC
    obtain ⟨z, hz, hzC, hzR⟩ := isPreconnected_closed_iff.1 hSph (Subtype.val ⁻¹' C)
      (Subtype.val ⁻¹' (boundary 3 X \ Q ∪ ⋃ i, D.slab i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}))
      (hcl.preimage continuous_subtype_val) (hclosed.preimage continuous_subtype_val)
      (fun z hz => (hsplit z hz).imp id fun h => h.2.imp id fun ⟨i, hi⟩ => mem_iUnion.2 ⟨i, hi⟩)
      ⟨_, hxS, ⟨x, mem_connectedComponent, rfl⟩⟩
      ⟨y, hy, (((hsplit y hy).resolve_left hyC).2).imp id fun ⟨i, hi⟩ => mem_iUnion.2 ⟨i, hi⟩⟩
    obtain ⟨w, hw, hwz⟩ := (hzC : (z : X) ∈ C)
    rcases hzR with hR | hR
    · exact hR.2 (hwz ▸ hQx.superset hw)
    · obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hR
      exact hrim w hw i ⟨p, hp.trans hwz.symm⟩
  -- so the ball has no side, and is open
  set O : Set X := (⋃ i, D.slab i '' {p | p.2 ∈ Icc (-1 : ℝ) 1})ᶜ
  have hBO : B ⊆ O := by
    intro z hz hzR
    obtain ⟨i, ⟨v, s⟩, hs, hp⟩ := mem_iUnion.1 hzR
    have hcut : D.slab i (v, s) ∈ D.cut := hp ▸ connectedComponentIn_subset _ _ hz
    have hns := (slab_mem_cut_iff i _).1 hcut
    obtain ⟨b, rfl⟩ : ∃ b, s = height b := by
      rcases hs.1.lt_or_eq with h1 | h1
      · rcases hs.2.lt_or_eq with h2 | h2
        · exact absurd ⟨h1, h2⟩ hns
        · exact ⟨true, h2⟩
      · exact ⟨false, h1.symm⟩
    obtain ⟨w, hw, hwz⟩ := hall ⟨z, hz⟩ (D.norm_eq_one_of_slab a _ hp.symm)
    exact hrim w hw i ⟨_, hp.trans hwz.symm⟩
  have hBo : IsOpen B := by
    refine isOpen_iff_mem_nhds.2 fun z hz => Filter.mem_of_superset
      (D.isClosed_closedSlabs.isOpen_compl.connectedComponentIn.mem_nhds
        (mem_connectedComponentIn (hBO hz))) ?_
    rw [show B = connectedComponentIn D.cut z from connectedComponentIn_eq hz]
    exact connectedComponentIn_mono z fun q hq i ⟨p, hp, hpq⟩ =>
      hq (mem_iUnion.2 ⟨i, p, Ioo_subset_Icc_self hp, hpq⟩)
  have hBc : IsCompact B := isCompact_iff_compactSpace.2 a.symm.compactSpace
  have hu : B = univ :=
    IsClopen.eq_univ ⟨hBc.isClosed, hBo⟩ ⟨x, mem_connectedComponentIn hxcut⟩
  let i₀ : Fin m := ⟨0, hm⟩
  let z₀ : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hc : D.slab i₀ (z₀, (0 : ℝ)) ∈ B := hu ▸ mem_univ _
  exact connectedComponentIn_subset _ _ hc i₀ ⟨_, by simp, rfl⟩

/-- **Every boundary component carries a loop of infinite order** in the manifold. -/
theorem exists_loop_boundary (hX : IsPared P) (hD : ∀ i, D.sides i ≠ 0) (hm : 0 < m)
    (x : boundary 3 X) : ∃ y ∈ connectedComponent x, ∃ γ : FundamentalGroup (boundary 3 X) y,
      ¬ IsOfFinOrder (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ y γ) := by
  obtain ⟨y, hy, hyp⟩ := D.exists_mem_parabolic hX hD hm x
  obtain ⟨k, A, hA, -, hpar, -, hinj, -⟩ := hX.exists_annuli
  obtain ⟨i, ⟨u, s⟩, hu⟩ := mem_iUnion.1 (hpar ▸ hyp)
  have hb := isClosed_boundary_of_forall_exists_chart fun z => hX.isManifold.exists_halfSpace_chart z
  have hAb : ∀ p, A i p ∈ boundary 3 X := fun p =>
    (closure_minimal sdiff_subset hb) (hpar.superset (mem_iUnion.2 ⟨i, p, rfl⟩))
  let f : C(Circle × I, boundary 3 X) :=
    ⟨fun p => ⟨A i p, hAb p⟩, (A i).continuous.subtype_mk _⟩
  refine ⟨f (Circle.exp 0, s), ?_, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (((Circle.loop 0 1).prod (Path.refl s)).map f.continuous)), ?_⟩
  · rw [connectedComponent_eq hy]
    exact (isPreconnected_range f.continuous).subset_connectedComponent
      ⟨(u, s), Subtype.ext hu⟩ (mem_range_self _)
  · exact not_isOfFinOrder_annulus_loop (hA i) (hinj i) s

end SkeinStructure.Guts.DiscSystem

end
