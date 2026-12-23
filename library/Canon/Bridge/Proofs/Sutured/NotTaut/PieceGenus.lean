/-
A planar piece bounded by separated circles would carry an essential sphere.
-/
import Canon.Bridge.Proofs.Manifold3.PiTwo
import Canon.Bridge.Proofs.Sutured.NotTaut.Depth
import Canon.Bridge.Proofs.Sutured.NotTaut.OrbitCollapse
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.HomotopyGroup.Sphere
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Lemmas.Topology.DiscCone
import Canon.Manifold.Orientation
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# The genus of a piece bounded by separated circles

Let some lower and some upper circles of a balanced diagram of an irreducible sutured manifold be
disjoint from each other, and map a compact surface into the diagram, injectively away from its
boundary, with the boundary going into those circles.  Its genus is positive.  Otherwise each
boundary loop contracts inside its side, along the orbits to a zero, so the surface closes to a
sphere in the interior.  The orbits through a small disc of the surface meet this sphere only in
that disc, so the collapse of the orbits shows that it is essential; but there is no essential
sphere in an irreducible manifold.

## Main results

* `Sutured.BalancedDiagram.pos_genus_of_piece`: the genus of such a piece is positive.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Function Metric Topology

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- A compact connected family of points of one circle contracts to its zero along the orbits,
and the zero is off the surface. -/
theorem Slides.IsSideFlow.exists_cone_circle {S : Type*} [TopologicalSpace S] {d : ℕ}
    {ι : S → M} {c : Fin d → Circle → S} {a : Fin d → M} {v : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    {g : M → ℝ} {Θ : ℝ → M → M} (H : IsSideFlow ι c a v g Θ) {Z : Type*} [TopologicalSpace Z]
    [CompactSpace Z] [PreconnectedSpace Z] [Nonempty Z] (l : C(Z, S)) (i : Fin d)
    (hl : ∀ z, l z ∈ range (c i)) :
    ∃ K : C(I × Z, M), (∀ z, K (0, z) = a i) ∧ (∀ z, K (1, z) = ι (l z)) ∧
      ∀ q, K q ∈ (𝓡∂ 3).interior M ∧
        ((∀ t, Θ t (K q) ∉ range ι) ∨ ∃ t, K q = Θ t (ι (l q.2))) := by
  have h := H.flow
  have hz : ∀ z, ι (l z) ∈ {q | q ∈ (𝓡∂ 3).interior M ∧ g q = 0 ∧
      Tendsto (fun t => Θ t q) atBot (𝓝 (a i))} := fun z =>
    (H.image_range i).subset (mem_image_of_mem ι (hl z))
  have hlow : -1 < g (a i) := (abs_lt.1 (h.abs_lt_one _ (H.mem_interior i))).1
  obtain ⟨K, hK0, hK1, hK⟩ := h.exists_cone
    (c := (⟨ι, H.isEmbedding.continuous⟩ : C(S, M)).comp l) (fun z => (hz z).2.2)
    ((finite_range a).subset fun q hq =>
      H.mem_range q hq.1 (hq.2 ▸ hlow) (hq.2 ▸ (H.height_neg i).le))
  refine ⟨K, hK0, hK1, fun q => ?_⟩
  rcases hK q with hq | ⟨t, -, hq⟩
  · have hfix : ∀ t, Θ t (a i) = a i := fun t => by
      obtain ⟨z⟩ := ‹Nonempty Z›
      refine tendsto_nhds_unique (((h.continuous_time t).tendsto _).comp (hz z).2.2) ?_
      simpa [comp_def, h.map_add] using
        (hz z).2.2.comp (tendsto_atBot_add_const_left atBot t tendsto_id)
    refine ⟨hq ▸ H.mem_interior i, .inl fun t ht => ?_⟩
    rw [hq, hfix] at ht
    exact (H.height_neg i).ne (H.range_eq.subset ht).2
  · exact ⟨hq ▸ (h.mem_interior_iff _ _).2 (hz q.2).1, .inr ⟨t, hq⟩⟩

namespace BalancedDiagram

variable (D : BalancedDiagram γ)

/-- A closed unit disc in the surface contains a smaller closed disc that misses all the
circles. -/
theorem exists_disc_off_circles (e : C(closedBall (0 : ℂ) 1, D.Surface)) (he : Injective e) :
    ∃ z₀ : ℂ, ∃ r > (0 : ℝ), ∃ hsub : closedBall z₀ r ⊆ closedBall (0 : ℂ) 1,
      ∀ z, ∀ hz : z ∈ closedBall z₀ r,
        e ⟨z, hsub hz⟩ ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper := by
  have himg : IsOpen (e '' {z | ‖(z : ℂ)‖ < 1}) :=
    Brouwer.isOpen_image_ball_of_continuous_of_injective (H := ℂ) (F := ℂ) rfl continuous_id
      injective_id (fun q => ⟨chartAt ℂ q, mem_chart_source ℂ q⟩) e.continuous he
  have hclosed : ∀ c : Fin D.size → Circle → D.Surface, (∀ i, Continuous (c i)) →
      IsClosed (Manifold3.circleSet c) := fun c hc =>
    isClosed_iUnion_of_finite fun i => (isCompact_range (hc i)).isClosed
  have hl := hclosed D.lower fun i => (D.lower_isSmoothEmbedding i).isEmbedding.continuous
  have hu := hclosed D.upper fun i => (D.upper_isSmoothEmbedding i).isEmbedding.continuous
  have hd : Dense ((⋃ i, range (D.lower i))ᶜ ∩ (⋃ j, range (D.upper j))ᶜ) :=
    (FloerAnalysis.dense_compl_iUnion_range D.isCurveFamily_lower).inter_of_isOpen_left
      (FloerAnalysis.dense_compl_iUnion_range D.isCurveFamily_upper) hl.isOpen_compl
  obtain ⟨_, ⟨⟨z₁, hz₁⟩, hn₁, rfl⟩, hoff⟩ := hd.inter_open_nonempty _ himg
    ⟨_, mem_image_of_mem e (show (⟨0, by simp⟩ : closedBall (0 : ℂ) 1) ∈ _ by simp)⟩
  obtain ⟨O, hO, hOe⟩ : ∃ O, IsOpen O ∧ Subtype.val ⁻¹' O =
      e ⁻¹' (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ :=
    isOpen_induced_iff.1 ((hl.union hu).isOpen_compl.preimage e.continuous)
  have hmem : z₁ ∈ O ∩ ball 0 1 := by
    refine ⟨(Set.ext_iff.1 hOe ⟨z₁, hz₁⟩).2 ?_, mem_ball_zero_iff.2 hn₁⟩
    rintro (h | h)
    · exact hoff.1 h
    · exact hoff.2 h
  obtain ⟨r, hr, hrO⟩ := nhds_basis_closedBall.mem_iff.1 ((hO.inter isOpen_ball).mem_nhds hmem)
  exact ⟨z₁, r, hr, fun z hz => ball_subset_closedBall (hrO hz).2,
    fun z hz => (Set.ext_iff.1 hOe ⟨z, _⟩).1 (hrO hz).1⟩

/-- **No essential sphere.**  In an irreducible manifold a sphere in the interior contracts
there. -/
theorem nullhomotopic_interior (hM : Manifold3.IsIrreducible M)
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (F : C(OnePoint ℂ, ↥((𝓡∂ 3).interior M))) : F.Nullhomotopic := by
  let φ : OnePoint ℂ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp)
  let val : C(↥((𝓡∂ 3).interior M), M) := ⟨Subtype.val, continuous_subtype_val⟩
  let φ' : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, OnePoint ℂ) := ⟨φ.symm, φ.symm.continuous⟩
  let φ'' : C(OnePoint ℂ, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨φ, φ.continuous⟩
  have hg : ((val.comp F).comp φ').Nullhomotopic := by
    by_contra h
    exact EuclideanSpace.not_subsingleton_homotopyGroup_of_not_nullhomotopic
      (k := 2) two_pos _ h (hM.subsingleton_piTwo hor _)
  have hF : (val.comp F).Nullhomotopic := by
    have h := hg.comp_left φ''
    rwa [ContinuousMap.comp_assoc, show φ'.comp φ'' = ContinuousMap.id _ from
      ContinuousMap.ext φ.symm_apply_apply, ContinuousMap.comp_id] at h
  obtain ⟨c, hc⟩ := NotTaut.exists_isCollar M
  obtain ⟨x₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (hc.contMDiff_depth.continuous.comp (val.comp F).continuous).continuousOn
  set b := min (NotTaut.depth c (val.comp F x₀)) 1
  have hb : 0 < b := lt_min ((hc.depth_pos_iff _).2 (F x₀).2) one_pos
  obtain ⟨-, ψ, hψ, -, -⟩ := hc.exists_deepHomeomorph (half_pos hb).le (half_lt_self hb)
    (min_le_right _ _)
  let push : C(M, ↥((𝓡∂ 3).interior M)) :=
    ⟨fun x => ⟨ψ x, (hc.depth_pos_iff _).1 ((half_pos hb).trans_le (ψ x).2)⟩,
      (continuous_subtype_val.comp ψ.continuous).subtype_mk _⟩
  have hpush : push.comp (val.comp F) = F := ContinuousMap.ext fun x => Subtype.ext
    (hψ _ ((min_le_left _ _).trans (hmin (mem_univ x))))
  exact hpush ▸ hF.comp_right push

/-- **The genus of a piece.**  In an irreducible manifold a compact surface that maps into the
diagram, one to one away from its boundary, with its boundary in lower and upper circles that
miss each other, has positive genus. -/
theorem pos_genus_of_piece (hM : Manifold3.IsIrreducible M) {Pl Pu : Finset (Fin D.size)}
    (hsep : ∀ i ∈ Pl, ∀ j ∈ Pu, Disjoint (range (D.lower i)) (range (D.upper j)))
    {Z : Type*} [TopologicalSpace Z] {g n : ℕ} (hZ : Surface.IsOfType Z g n 0)
    (G : C(Z, D.Surface)) (hinj : ∀ x y, Surface.IsPlanarAt x → G x = G y → x = y)
    (hbd : ∀ x, ¬ Surface.IsPlanarAt x →
      G x ∈ (⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j)) :
    0 < g := by
  classical
  refine Nat.pos_of_ne_zero fun hg => ?_
  subst hg
  obtain ⟨D₀, P, hD₀, hdisj₀, -, hP, ⟨ε⟩⟩ := hZ
  obtain rfl := Finset.card_eq_zero.1 hP
  -- the sphere, as the compactified plane
  have hsphere : Surface.standard 0 = sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Surface.standard_zero_eq_sphere
  let φ : OnePoint ℂ ≃ₜ Surface.standard 0 :=
    (onePointEquivSphereOfFinrankEq (by simp)).trans (Homeomorph.setCongr hsphere.symm)
  have : CompactSpace (Surface.standard 0) := φ.compactSpace
  have hall₀ : ∀ y : Surface.standard 0, Surface.IsPlanarAt y := fun y =>
    Surface.StandardModel.exists_chart 0 y
  have hS1 : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u =>
    mem_closedBall_zero_iff.2 u.norm_coe.le
  -- the discs in the complex coordinate
  let E : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let Δ : Fin n → ℂ → Surface.standard 0 := fun j => D₀ j ∘ E
  have hΔ : ∀ j, IsOpenEmbedding (Δ j) := fun j => (hD₀ j).comp E.toHomeomorph.isOpenEmbedding
  have hdisj : ∀ {i j x y}, x ∈ closedBall (0 : ℂ) 1 → y ∈ closedBall (0 : ℂ) 1 →
      Δ i x = Δ j y → i = j ∧ x = y := by
    intro i j x y hx hy hxy
    have hij : i = j := by
      by_contra hne
      exact (hdisj₀ hne).le_bot ⟨⟨E x, by simpa using hx, rfl⟩, ⟨E y, by simpa using hy, hxy.symm⟩⟩
    subst hij
    exact ⟨rfl, (hΔ i).injective hxy⟩
  let X : Set (Surface.standard 0) :=
    ((⋃ j, D₀ j '' ball 0 1) ∪ ((∅ : Finset (Surface.standard 0)) : Set (Surface.standard 0)))ᶜ
  have hX : ∀ x, x ∈ X ↔ ∀ j, ∀ u ∈ ball (0 : ℂ) 1, Δ j u ≠ x := fun x => by
    simp only [X, Finset.coe_empty, union_empty, mem_compl_iff, mem_iUnion, not_exists, mem_image,
      not_and]
    refine forall_congr' fun j => ⟨fun h u hu => h (E u) (by simpa using hu), fun h u hu => ?_⟩
    simpa [Δ] using h (E.symm u) (by simpa using hu)
  have hplanar : ∀ x (hx : x ∈ X), (∀ j, ∀ u ∈ closedBall (0 : ℂ) 1, Δ j u ≠ x) →
      Surface.IsPlanarAt (ε.symm ⟨x, hx⟩) := fun x hx hne => by
    have h : Surface.IsPlanarAt (⟨x, hx⟩ : X) := by
      by_contra h
      obtain ⟨j, u, hu, hux⟩ := mem_iUnion.1 ((Surface.not_isPlanarAt_compl_discs_iff D₀ _
        hall₀ (fun j => (hD₀ j).continuous)
        (Finset.finite_toSet _) _).1 h)
      exact hne j (E.symm u) (by simpa using (mem_sphere_zero_iff_norm.1 hu).le) (by simpa [Δ])
    exact h.map ε.symm.isOpenEmbedding
  have hedge : ∀ j (u : Circle) (hx : Δ j u ∈ X),
      ¬ Surface.IsPlanarAt (ε.symm ⟨Δ j u, hx⟩) := fun j u hx h =>
    (Surface.not_isPlanarAt_compl_discs_iff D₀ _
      hall₀ (fun j => (hD₀ j).continuous)
      (Finset.finite_toSet _) _).2 (mem_iUnion.2
        ⟨j, E (u : ℂ), mem_sphere_zero_iff_norm.2 ((E.norm_map _).trans u.norm_coe), rfl⟩)
      (by simpa using h.map ε.isOpenEmbedding)
  have hcircle : ∀ j (u : Circle), Δ j u ∈ X := fun j u => (hX _).2 fun i w hw he => by
    obtain ⟨rfl, rfl⟩ := hdisj (ball_subset_closedBall hw) (hS1 u) he
    exact (mem_ball_zero_iff.1 hw).ne u.norm_coe
  -- the part of the piece off the boundary
  set Wo : Set (Surface.standard 0) := {x | ∀ j, ∀ u ∈ closedBall (0 : ℂ) 1, Δ j u ≠ x}
  have hWo : IsOpen Wo := by
    have : Wo = (⋃ j, Δ j '' closedBall 0 1)ᶜ := by ext x; simp [Wo]
    rw [this]
    exact (isClosed_iUnion_of_finite fun j =>
      ((isCompact_closedBall _ _).image (hΔ j).continuous).isClosed).isOpen_compl
  have hWne : Wo.Nonempty := by
    rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨j⟩⟩
    · exact ⟨φ OnePoint.infty, fun j => isEmptyElim j⟩
    have hN : IsOpen (⋃ i ∈ {i | i ≠ j}, Δ i '' closedBall 0 1)ᶜ :=
      ((toFinite _).isClosed_biUnion fun i _ =>
        ((isCompact_closedBall _ _).image (hΔ i).continuous).isClosed).isOpen_compl
    have h1 : ∀ᶠ s : ℝ in 𝓝 (1 : ℝ), Δ j (s : ℂ) ∈ (⋃ i ∈ {i | i ≠ j}, Δ i '' closedBall 0 1)ᶜ := by
      refine ((hΔ j).continuous.comp Complex.continuous_ofReal).tendsto 1 (hN.mem_nhds ?_)
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      rintro i hij ⟨u, hu, hui⟩
      exact hij (hdisj hu (by simp) hui).1
    obtain ⟨s, hs, hs1⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1))).exists
    refine ⟨Δ j (s : ℂ), fun i u hu he => ?_⟩
    by_cases hij : i = j
    · subst hij
      rw [(hΔ i).injective he] at hu
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hu
      exact (mem_Ioi.1 hs1).not_ge ((le_abs_self s).trans hu)
    · exact hs (mem_biUnion hij ⟨u, hu, he⟩)
  have hWX : Wo ⊆ X := fun x hx => (hX x).2 fun j u hu => hx j u (ball_subset_closedBall hu)
  obtain ⟨z₀, hz₀⟩ : ∃ z : ℂ, φ z ∈ Wo := by
    obtain ⟨x, hx⟩ := hWne
    obtain ⟨z, hz⟩ := (OnePoint.denseRange_coe (X := ℂ)).exists_mem_open
      (hWo.preimage φ.continuous) ⟨φ.symm x, by simpa using hx⟩
    exact ⟨z, hz⟩
  obtain ⟨r, hr, hrW⟩ := nhds_basis_closedBall.mem_iff.1
    ((hWo.preimage (φ.continuous.comp OnePoint.continuous_coe)).mem_nhds hz₀)
  -- the surface on the piece
  let f : X → D.Surface := G ∘ ε.symm
  have hf : Continuous f := G.continuous.comp ε.symm.continuous
  let aff : ∀ (w : ℂ) (s : ℝ), s ≠ 0 → ℂ ≃ₜ ℂ := fun w s hs =>
    (Homeomorph.smulOfNeZero s hs).trans (Homeomorph.addLeft w)
  have haff : ∀ {w : ℂ} {s : ℝ} (hs : 0 < s) {z : ℂ}, ‖z‖ ≤ 1 →
      aff w s hs.ne' z ∈ closedBall w s := fun {w s} hs z hz => by
    simp only [aff, Homeomorph.trans_apply, Homeomorph.coe_addLeft, mem_closedBall_iff_norm,
      add_sub_cancel_left, Homeomorph.smulOfNeZero_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs]
    nlinarith
  let e₀ : C(closedBall (0 : ℂ) 1, D.Surface) :=
    ⟨fun z => f ⟨φ (aff z₀ r hr.ne' z : ℂ),
      hWX (hrW (haff hr (mem_closedBall_zero_iff.1 z.2)))⟩,
      hf.comp ((φ.continuous.comp (OnePoint.continuous_coe.comp
        ((aff z₀ r hr.ne').continuous.comp continuous_subtype_val))).subtype_mk _)⟩
  have hpl : ∀ z : closedBall (0 : ℂ) 1, Surface.IsPlanarAt (ε.symm
      ⟨φ (aff z₀ r hr.ne' z : ℂ), hWX (hrW (haff hr (mem_closedBall_zero_iff.1 z.2)))⟩) :=
    fun z => hplanar _ _ (hrW (haff hr (mem_closedBall_zero_iff.1 z.2)))
  have he₀ : Injective e₀ := fun z z' hzz => Subtype.ext <| (aff z₀ r hr.ne').injective <|
    OnePoint.coe_injective <| φ.injective <|
      congrArg Subtype.val (ε.symm.injective (hinj _ _ (hpl z) hzz))
  obtain ⟨z₁, r', hr', hsub, hoff⟩ := D.exists_disc_off_circles e₀ he₀
  let h : OnePoint ℂ ≃ₜ Surface.standard 0 :=
    (((aff z₁ r' hr'.ne').trans (aff z₀ r hr.ne')).onePointCongr).trans φ
  have hdisc : ∀ z : closedBall (0 : ℂ) 1, aff z₁ r' hr'.ne' z ∈ closedBall (0 : ℂ) 1 := fun z =>
    hsub (haff hr' (mem_closedBall_zero_iff.1 z.2))
  have hhW : ∀ z : closedBall (0 : ℂ) 1, h ((z : ℂ) : OnePoint ℂ) ∈ Wo := fun z =>
    hrW (haff hr (mem_closedBall_zero_iff.1 (hdisc z)))
  let e : C(closedBall (0 : ℂ) 1, D.Surface) :=
    ⟨fun z => f ⟨h ((z : ℂ) : OnePoint ℂ), hWX (hhW z)⟩,
      hf.comp ((h.continuous.comp (OnePoint.continuous_coe.comp
        continuous_subtype_val)).subtype_mk _)⟩
  have hplane : ∀ z : closedBall (0 : ℂ) 1, Surface.IsPlanarAt
      (ε.symm ⟨h ((z : ℂ) : OnePoint ℂ), hWX (hhW z)⟩) := fun z => hplanar _ _ (hhW z)
  have he : Injective e := fun z z' hzz => Subtype.ext <| OnePoint.coe_injective <| h.injective <|
    congrArg Subtype.val (ε.symm.injective (hinj _ _ (hplane z) hzz))
  have heoff : ∀ z, e z ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper := fun z =>
    hoff _ (haff hr' (mem_closedBall_zero_iff.1 z.2))
  -- the collapse of the orbits
  obtain ⟨v, Θ, -, -, -, -, -, Hl, Hu⟩ := D.exists_isSideFlow
  obtain ⟨κ, hκe, hκ⟩ := D.exists_orbitCollapse Hl Hu e he heoff
  have hint : ∀ y, D.inclusion y ∈ (𝓡∂ 3).interior M := fun y =>
    (Hl.range_eq.subset (mem_range_self y)).1
  have hcross : ∀ {t y y'}, Θ t (D.inclusion y) = D.inclusion y' → y = y' := by
    intro t y y' hty
    have h0 : ∀ y, D.height (D.inclusion y) = 0 := fun y =>
      (Hl.range_eq.subset (mem_range_self y)).2
    have hv : v (D.inclusion y) ≠ 0 := fun h0' => by
      obtain ⟨i, hi⟩ := Hl.mem_range _ h0' (by rw [h0]; norm_num) (h0 y).le
      exact (Hl.height_neg i).ne (hi ▸ h0 y)
    have ht : t = 0 := (Hl.flow.strictMono_height hv).injective
      (show D.height (Θ t (D.inclusion y)) = D.height (Θ 0 (D.inclusion y)) by
        rw [hty, Hl.flow.map_zero, h0, h0])
    subst ht
    exact D.isEmbedding.injective (by simpa [Hl.flow.map_zero] using hty)
  have hκsurf : ∀ (q : ↥((𝓡∂ 3).interior M)) (x : X) (t : ℝ),
      (q : M) = Θ t (D.inclusion (f x)) →
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 →
        h ((z : ℂ) : OnePoint ℂ) ≠ (x : Surface.standard 0)) →
      κ q = OnePoint.infty := by
    intro q x t hq hx
    by_contra hne
    obtain ⟨z, hz, s, hs⟩ := hκ q hne
    rw [hq, ← Hl.flow.map_add] at hs
    exact hx z hz (congrArg Subtype.val (ε.symm.injective
      (hinj _ _ (hplane z) (hcross hs).symm)))
  -- each boundary loop contracts off the collapsed orbits
  let A := {q : ↥((𝓡∂ 3).interior M) // κ q = OnePoint.infty}
  have hfar : ∀ j, ∀ u : Circle, ∀ z : closedBall (0 : ℂ) 1,
      h ((z : ℂ) : OnePoint ℂ) ≠ Δ j u := fun j u z he' => hhW z j u (hS1 u) he'.symm
  let loop : ∀ j, C(Circle, D.Surface) := fun j =>
    ⟨fun u => f ⟨Δ j u, hcircle j u⟩,
      hf.comp (((hΔ j).continuous.comp continuous_subtype_val).subtype_mk _)⟩
  let ℓ : ∀ j, C(Circle, A) := fun j =>
    ⟨fun u => ⟨⟨D.inclusion (loop j u), hint _⟩,
      hκsurf _ ⟨Δ j u, hcircle j u⟩ 0 (Hl.flow.map_zero _).symm fun z _ => hfar j u z⟩,
      ((D.isEmbedding.continuous.comp (loop j).continuous).subtype_mk _).subtype_mk _⟩
  have hcone : ∀ j (K : C(I × Circle, M)) (p : M), (∀ u, K (0, u) = p) →
      (∀ u, K (1, u) = D.inclusion (loop j u)) →
      (∀ q, K q ∈ (𝓡∂ 3).interior M ∧ ((∀ t, Θ t (K q) ∉ range D.inclusion) ∨
        ∃ t, K q = Θ t (D.inclusion (loop j q.2)))) → (ℓ j).Nullhomotopic := by
    intro j K p hK0 hK1 hK
    have hA : ∀ q, κ ⟨K q, (hK q).1⟩ = OnePoint.infty := fun q => by
      rcases (hK q).2 with hn | ⟨t, ht⟩
      · by_contra hne
        obtain ⟨z, -, s, hs⟩ := hκ _ hne
        exact hn s ⟨e z, hs.symm⟩
      · exact hκsurf _ ⟨Δ j q.2, hcircle j q.2⟩ t ht fun z _ => hfar j q.2 z
    let K' : C(I × Circle, A) := ⟨fun q => ⟨⟨K q, (hK q).1⟩, hA q⟩,
      (K.continuous.subtype_mk _).subtype_mk _⟩
    refine ⟨K' (0, 1), ⟨{ toFun := fun q => K' (unitInterval.symm q.1, q.2)
                          continuous_toFun := by fun_prop
                          map_zero_left := fun u => ?_
                          map_one_left := fun u => ?_ }⟩⟩
    · exact Subtype.ext (Subtype.ext (by simpa [K', ℓ] using hK1 u))
    · exact Subtype.ext (Subtype.ext (by simp [K', hK0]))
  have hnull : ∀ j, (ℓ j).Nullhomotopic := by
    intro j
    let C : {i // i ∈ Pl} ⊕ {i // i ∈ Pu} → Set D.Surface :=
      Sum.elim (fun i => range (D.lower i)) fun i => range (D.upper i)
    have hC : ∀ k, IsClosed (C k) := by
      rintro (i | i)
      · exact (isCompact_range (Hl.isEmbedding_circle i).continuous).isClosed
      · exact (isCompact_range (Hu.isEmbedding_circle i).continuous).isClosed
    have hCd : ∀ k k', k ≠ k' → Disjoint (C k) (C k') := by
      rintro (i | i) (k | k) hne
      · exact D.lower_pairwise_disjoint fun he => hne (by rw [Subtype.ext he])
      · exact hsep i i.2 k k.2
      · exact (hsep k k.2 i i.2).symm
      · exact D.upper_pairwise_disjoint fun he => hne (by rw [Subtype.ext he])
    have hmem : ∀ u, ∃ k, loop j u ∈ C k := fun u => by
      rcases hbd _ (hedge j u (hcircle j u)) with hu | hu
      · obtain ⟨i, hi, hu⟩ := mem_iUnion₂.1 hu
        exact ⟨.inl ⟨i, hi⟩, hu⟩
      · obtain ⟨i, hi, hu⟩ := mem_iUnion₂.1 hu
        exact ⟨.inr ⟨i, hi⟩, hu⟩
    obtain ⟨k, hk⟩ := hmem 1
    have hall : ∀ u, loop j u ∈ C k := by
      refine fun u => Set.eq_univ_iff_forall.1 (IsClopen.eq_univ (s := loop j ⁻¹' C k)
        ⟨(hC k).preimage (loop j).continuous, ?_⟩ ⟨1, hk⟩) u
      have : loop j ⁻¹' C k = (⋃ k' ∈ {k' | k' ≠ k}, loop j ⁻¹' C k')ᶜ := by
        ext u
        simp only [mem_preimage, mem_compl_iff, mem_iUnion, not_exists]
        refine ⟨fun hu k' hne hu' => (hCd k' k hne).le_bot ⟨hu', hu⟩, fun hu => ?_⟩
        obtain ⟨k', hk'⟩ := hmem u
        by_contra hn
        exact hu k' (fun he => hn (he ▸ hk')) hk'
      rw [this]
      exact ((toFinite _).isClosed_biUnion fun k' _ =>
        (hC k').preimage (loop j).continuous).isOpen_compl
    rcases k with i | i
    · obtain ⟨K, h0, h1, hK⟩ := Hl.exists_cone_circle (loop j) i hall
      exact hcone j K _ h0 h1 hK
    · obtain ⟨K, h0, h1, hK⟩ := Hu.exists_cone_circle (loop j) i hall
      refine hcone j K _ h0 h1 fun q => ⟨(hK q).1, (hK q).2.imp (fun hn t => ?_)
        fun ⟨t, ht⟩ => ⟨-t, ht⟩⟩
      simpa using hn (-t)
  choose ext hext using fun j => Circle.exists_extension_closedBall_of_nullhomotopic (hnull j)
  -- glue
  let F₁ : Surface.standard 0 → ↥((𝓡∂ 3).interior M) := fun x =>
    if hx : x ∈ X then ⟨D.inclusion (f ⟨x, hx⟩), hint _⟩
    else
      have hx' : ∃ j : Fin n, ∃ u : closedBall (0 : ℂ) 1, Δ j u = x := by
        by_contra hne
        exact hx ((hX x).2 fun j u hu he' => hne ⟨j, ⟨u, ball_subset_closedBall hu⟩, he'⟩)
      (ext hx'.choose hx'.choose_spec.choose).1
  have hF₁ : ∀ j (u : closedBall (0 : ℂ) 1), F₁ (Δ j u) = (ext j u).1 := by
    intro j u
    by_cases hx : Δ j u ∈ X
    · have hu : ‖(u : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 u.2)
        (not_lt.1 fun hlt => (hX _).1 hx j u (mem_ball_zero_iff.2 hlt) rfl)
      let w : Circle := ⟨u, mem_sphere_zero_iff_norm.2 hu⟩
      have hw : Circle.toClosedBall w = u := Subtype.ext rfl
      simp only [F₁, dif_pos hx]
      exact (congrArg Subtype.val ((congrArg (ext j) hw.symm).trans (hext j w))).symm
    · simp only [F₁, dif_neg hx]
      have hx' : ∃ j' : Fin n, ∃ u' : closedBall (0 : ℂ) 1, Δ j' u' = Δ j u := ⟨j, u, rfl⟩
      obtain ⟨hj, hu⟩ := hdisj hx'.choose_spec.choose.2 u.2 hx'.choose_spec.choose_spec
      have key : ∀ j' (u' : closedBall (0 : ℂ) 1), j' = j → (u' : ℂ) = u → ext j' u' = ext j u := by
        rintro j' u' rfl hu'
        rw [Subtype.ext hu']
      rw [key _ _ hj hu]
  have hF₁c : Continuous F₁ := by
    let piece : Option (Fin n) → Set (Surface.standard 0) := fun k =>
      k.elim X fun j => Δ j '' closedBall 0 1
    refine (locallyFinite_of_finite piece).continuous ?_ (fun k => ?_) fun k => ?_
    · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      by_cases hx : x ∈ X
      · exact ⟨none, hx⟩
      · by_contra hne
        exact hx ((hX x).2 fun j u hu he' =>
          hne ⟨some j, u, ball_subset_closedBall hu, he'⟩)
    · cases k with
      | none =>
        show IsClosed X
        have : X = ⋂ j, (Δ j '' ball 0 1)ᶜ := by ext x; simp [hX]
        rw [this]
        exact isClosed_iInter fun j => ((hΔ j).isOpenMap _ isOpen_ball).isClosed_compl
      | some j => exact ((isCompact_closedBall _ _).image (hΔ j).continuous).isClosed
    · cases k with
      | none =>
        show ContinuousOn F₁ X
        rw [continuousOn_iff_continuous_domRestrict]
        refine ((D.isEmbedding.continuous.comp hf).subtype_mk fun x => hint _).congr fun x => ?_
        simp [F₁, Set.domRestrict_apply, x.2]
      | some j =>
        show ContinuousOn F₁ (Δ j '' closedBall 0 1)
        have hemb := (hΔ j).isEmbedding.comp
          (IsEmbedding.subtypeVal (p := (· ∈ closedBall (0 : ℂ) 1)))
        have hr : range (Δ j ∘ Subtype.val (p := (· ∈ closedBall (0 : ℂ) 1))) =
            Δ j '' closedBall 0 1 := by rw [range_comp, Subtype.range_coe]
        rw [← hr, continuousOn_iff_continuous_domRestrict, ← hemb.toHomeomorph.comp_continuous_iff']
        exact (continuous_subtype_val.comp (ext j).continuous).congr fun u => (hF₁ j u).symm
  let F : C(OnePoint ℂ, ↥((𝓡∂ 3).interior M)) := ⟨F₁ ∘ h, hF₁c.comp h.continuous⟩
  -- it is essential
  have hκF : κ.comp F = discCollapse := by
    refine ContinuousMap.ext fun x => ?_
    show κ (F₁ (h x)) = _
    by_cases hx : ∃ z : closedBall (0 : ℂ) 1, x = ((z : ℂ) : OnePoint ℂ)
    · obtain ⟨z, rfl⟩ := hx
      exact hκe z _ (by simp only [F₁, dif_pos (hWX (hhW z))]; rfl)
    rw [discCollapse_eq_infty fun w hw => not_lt.1 fun hlt =>
      hx ⟨⟨w, mem_closedBall_zero_iff.2 hlt.le⟩, hw⟩]
    by_cases hxX : h x ∈ X
    · refine hκsurf _ ⟨h x, hxX⟩ 0 ?_ fun z hz he' => hx ⟨z, (h.injective he').symm⟩
      simp [F₁, dif_pos hxX, Hl.flow.map_zero]
    · obtain ⟨j, u, hu, hux⟩ : ∃ j, ∃ u ∈ ball (0 : ℂ) 1, Δ j u = h x := by
        by_contra hne
        exact hxX ((hX _).2 fun j u hu he' => hne ⟨j, u, hu, he'⟩)
      rw [← hux, hF₁ j ⟨u, ball_subset_closedBall hu⟩]
      exact (ext j _).2
  exact not_nullhomotopic_discCollapse (hκF ▸ (nullhomotopic_interior hM ⟨o⟩ F).comp_right κ)

end BalancedDiagram

end Sutured

end
