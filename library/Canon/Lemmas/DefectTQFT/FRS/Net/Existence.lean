/-
Decompositions of a surface into discs through given points exist.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.ChartCells
import Canon.Lemmas.DefectTQFT.FRS.Net.Pieces

/-!
# Decompositions into discs

A compact surface with finitely many marks has a family of circles which with the boundary make a
net whose faces are discs (`DefectTQFT.Net.exists_circleFamily`): the circles of a fine cover and
a circle through each interior mark, tangent there to a given direction.  In each disc of the
cover the others are crosscuts, as no circle stays inside another disc.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace DefectTQFT.Net

noncomputable section

section basic

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [T2Space X]

omit [T2Space X] in
/-- Every neighbourhood of a point of the circle leaves the disc. -/
theorem Disc.mem_closure_compl_carrier (D : Disc X) {y : X} (hy : y ∈ D.rim) :
    y ∈ closure D.carrierᶜ := by
  obtain ⟨t, ht⟩ := exists_polar_eq D.centre (D.coord y)
  rw [mem_sphere.1 hy.2] at ht
  have hyt : D.coord y ∈ D.coord.target := D.coord.map_source (by rw [D.coord_source]; exact hy.1)
  have hpol : Tendsto (fun ρ => polar D.centre ρ t) (𝓝[>] D.radius) (𝓝 (D.coord y)) := by
    rw [← ht]
    exact ((continuous_polar D.centre continuous_id continuous_const).tendsto _).mono_left
      nhdsWithin_le_nhds
  have hup : ∀ᶠ ρ in 𝓝[>] D.radius, polar D.centre ρ t ∈ upper := by
    have hval : ∀ ρ, polar D.centre ρ t 0 = D.centre 0 + ρ * Real.cos t := fun ρ => by
      simp [polar]
    rcases le_or_gt 0 (Real.cos t) with hc | hc
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      show 0 ≤ polar D.centre ρ t 0
      rw [hval]
      have : (0 : ℝ) ≤ ρ * Real.cos t := mul_nonneg (D.radius_pos.le.trans (le_of_lt hρ)) hc
      linarith [D.centre_mem]
    · have hlt : 0 < D.coord y 0 := by
        have h0 : 0 ≤ D.coord y 0 := D.coord_nonneg hy.1
        rw [← ht, hval] at h0 ⊢
        rcases D.centred with h | h
        · rw [h, zero_add] at h0
          nlinarith [D.radius_pos]
        · nlinarith [Real.neg_one_le_cos t, D.radius_pos]
      filter_upwards [hpol.eventually ((isOpen_lt continuous_const
        (by fun_prop : Continuous fun z : Plane => z 0)).mem_nhds hlt)] with ρ hρ
      exact le_of_lt hρ
  have hin : ∀ᶠ ρ in 𝓝[>] D.radius, polar D.centre ρ t ∈ D.coord.target := by
    obtain ⟨U, hU, hUsub⟩ : ∃ U, IsOpen U ∧ D.coord.target = U ∩ upper :=
      ⟨_, D.chart.open_target.preimage (𝓡∂ 2).continuous_symm,
        by rw [← range_model]; exact D.chart.extend_target⟩
    rw [hUsub] at hyt ⊢
    filter_upwards [hpol.eventually (hU.mem_nhds hyt.1), hup] with ρ h1 h2
    exact ⟨h1, h2⟩
  have hlim : Tendsto (fun ρ => D.coord.symm (polar D.centre ρ t)) (𝓝[>] D.radius) (𝓝 y) := by
    have h1 := (D.chart.continuousOn_extend_symm (I := 𝓡∂ 2) (D.coord y) hyt).tendsto
    have h2 : D.coord.symm (D.coord y) = y := D.coord.left_inv (by rw [D.coord_source]; exact hy.1)
    rw [show D.chart.extend (𝓡∂ 2) = D.coord from rfl, h2] at h1
    exact h1.comp (tendsto_nhdsWithin_iff.2 ⟨hpol, hin⟩)
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [hin, self_mem_nhdsWithin] with ρ hρt hρ hmem
  have hd := mem_closedBall.1 hmem.2
  rw [D.coord.right_inv hρt, dist_polar, abs_of_pos (D.radius_pos.trans hρ)] at hd
  exact absurd hρ (not_lt.2 hd)

/-- Adding to a net a circle which misses it gives a net. -/
theorem IsNet.union_rim_disjoint {G : Set X} {D : Disc X} (hG : IsNet G)
    (h : Disjoint G D.rim) : IsNet (G ∪ D.rim) := by
  have he : G ∩ D.rim = ∅ := h.inter_eq
  exact hG.union_rim (M := ∅) ⟨he ▸ finite_empty, fun p hp => absurd hp (he ▸ notMem_empty p),
    fun p hp => absurd hp (he ▸ notMem_empty p)⟩

omit [T2Space X] in
/-- An interior point lies on a small circle which misses the boundary and has there a given
direction in a given chart. -/
theorem exists_disc_through [IsManifold (𝓡∂ 2) ∞ X] {p : X}
    {φ : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X) (hpφ : p ∈ φ.source)
    (hp : ¬ (𝓡∂ 2).IsBoundaryPoint p) {U : Set X} (hU : U ∈ 𝓝 p) {v : Plane} (hv : v ≠ 0) :
    ∃ (D : Disc X) (t : ℝ), D.chart = φ ∧ D.carrier ⊆ U ∧
      (∀ x ∈ D.carrier, ¬ (𝓡∂ 2).IsBoundaryPoint x) ∧ p ∈ D.rim ∧ D.rimPoint t = p ∧
      (∃ a > (0 : ℝ), v = a • dir (t + Real.pi / 2)) ∧ ∃ q ∈ D.rim, q ≠ p := by
  obtain ⟨C, hCchart, -, hC⟩ := Disc.exists_centred hφ hpφ
  obtain ⟨r, hr, hrC, hsub⟩ := C.exists_shrink_subset (hC.symm ▸ hU)
  have hc0 : C.centre 0 ≠ 0 := fun h => hp (hC ▸ C.isBoundaryPoint_centrePt_iff.2 h)
  have hlt : r < C.centre 0 := (C.shrink r hr hrC).centred.resolve_left hc0
  obtain ⟨t₁, ht₁⟩ := exists_polar_eq (0 : Plane) v
  have hv1 : v = ‖v‖ • dir t₁ := by simpa [polar] using ht₁.symm
  set s := r / 2 with hs
  have hs0 : 0 < s := half_pos hr
  set c' : Plane := polar C.centre s (t₁ + Real.pi / 2) with hc'
  have hsc : s < c' 0 := by
    have hval : c' 0 = C.centre 0 + s * Real.cos (t₁ + Real.pi / 2) := by simp [hc', polar]
    have h1 := Real.neg_one_le_cos (t₁ + Real.pi / 2)
    have h2 : -s ≤ s * Real.cos (t₁ + Real.pi / 2) := by nlinarith
    linarith [hs]
  have hball : closedBall c' s ⊆ closedBall C.centre r := closedBall_subset_closedBall' (by
    rw [hc', dist_polar, abs_of_pos hs0, hs]
    linarith)
  let D : Disc X :=
    { chart := C.chart
      chart_mem := C.chart_mem
      centre := c'
      centre_mem := by linarith
      radius := s
      radius_pos := hs0
      subset_target := (inter_subset_inter_left _
        (hball.trans (closedBall_subset_closedBall hrC))).trans C.subset_target
      centred := Or.inr hsc }
  have hpc : D.coord p = C.centre := hC ▸ C.coord_centrePt
  set t := t₁ + Real.pi / 2 + Real.pi with ht
  have hback : polar c' s t = C.centre := by
    ext i
    fin_cases i <;> simp [hc', polar, ht, Real.cos_add_pi, Real.sin_add_pi]
  have hup : ∀ u, 0 ≤ polar c' s u 0 := fun u => by
    have hval : polar c' s u 0 = c' 0 + s * Real.cos u := by simp [polar]
    rw [hval]
    nlinarith [Real.neg_one_le_cos u]
  have hsubD : D.carrier ⊆ (C.shrink r hr hrC).carrier := fun x hx => ⟨hx.1, hball hx.2⟩
  refine ⟨D, t, hCchart, hsubD.trans (hsub r hr hrC le_rfl),
    fun x hx => D.not_isBoundaryPoint hsc hx, ?_, ?_, ⟨‖v‖, norm_pos_iff.2 hv, ?_⟩,
    D.rimPoint (t + Real.pi), (D.rimPoint_mem (hup _)).1, fun he => ?_⟩
  · refine ⟨hC ▸ C.centrePt_mem_source, ?_⟩
    rw [mem_preimage, hpc, mem_sphere, ← hback]
    exact (dist_polar _ _ _).trans (abs_of_pos hs0)
  · rw [Disc.rimPoint, show polar D.centre D.radius t = C.centre from hback,
      show D.coord.symm C.centre = C.centrePt from rfl, hC]
  · rw [show dir (t + Real.pi / 2) = dir t₁ from dir_eq_dir_iff.2 ⟨-1, by
      rw [ht]; push_cast; ring⟩]
    exact hv1
  · have h1 := (D.rimPoint_mem (hup (t + Real.pi))).2
    rw [he, hpc, ← hback] at h1
    have h2 := smul_right_injective Plane hs0.ne' (add_left_cancel h1)
    have hcs := Real.sin_sq_add_cos_sq t
    have hx := congrArg (fun z : Plane => z 0) h2
    have hy := congrArg (fun z : Plane => z 1) h2
    simp [Real.cos_add_pi, Real.sin_add_pi] at hx hy
    nlinarith

end basic

variable {X : Type*} [MetricSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {M : Set X} {𝒢 : Set (Set X)} {δ : ℝ}

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- **No circle stays inside another disc.** -/
theorem FineCover.exists_rim_notMem {K : Set X} (g : FineCover M K 𝒢 δ)
    {i j : Fin g.n} (hij : j ≠ i)
    (h0 : (g.disc j).centre 0 ≠ 0) : ∃ q ∈ (g.disc j).rim, q ∉ (g.disc i).carrier := by
  by_contra h
  push Not at h
  set D := g.disc i
  set E := g.disc j
  set W := g.big i
  have hmeet : (D.carrier ∩ E.carrier).Nonempty := by
    obtain ⟨q, hq⟩ := E.rim_nonempty
    exact ⟨q, h q hq, E.rim_subset_carrier hq⟩
  have hDW : D.carrier ⊆ W.carrier := (g.big_contains i i
    ⟨_, hmeet.some_mem.1, hmeet.some_mem.1⟩).trans W.openPart_subset_carrier
  have hEW : E.carrier ⊆ W.carrier :=
    (g.big_contains i j hmeet).trans W.openPart_subset_carrier
  set K := W.picture '' D.carrier with hK
  have hKc : IsCompact K := D.isCompact_carrier.image_of_continuousOn
    (W.continuousOn_picture.mono hDW)
  -- the plane off the picture of a disc is connected
  have hKconn : IsPreconnected Kᶜ := by
    have hconv : Convex ℝ (closedBall D.centre D.radius ∩ upper) :=
      (convex_closedBall _ _).inter fun x hx y hy s t hs ht _ => by
        show 0 ≤ (s • x + t • y) 0
        have hx' : 0 ≤ x 0 := hx
        have hy' : 0 ≤ y 0 := hy
        simpa using add_nonneg (mul_nonneg hs hx') (mul_nonneg ht hy')
    have heq : K = (W.picture ∘ D.coord.symm) '' (closedBall D.centre D.radius ∩ upper) := by
      rw [image_comp, ← D.carrier_eq_image]
    rw [heq]
    refine Jordan.IsLogTrivial.isPreconnected_compl (Jordan.isLogTrivial_image
      ((isCompact_closedBall _ _).inter_right isClosed_upper) hconv
      ((W.continuousOn_picture.mono hDW).comp D.continuousOn_coord_symm ?_) ?_) (heq ▸ hKc)
    · rw [D.carrier_eq_image]
      exact mapsTo_image _ _
    · refine (W.injOn_picture.mono hDW).comp
        (D.coord.symm.injOn.mono fun z hz => D.mem_target hz.1 hz.2) ?_
      rw [D.carrier_eq_image]
      exact mapsTo_image _ _
  -- the picture of the other open disc is open, bounded by a part of `K`
  set P := W.picture '' E.openPart with hP
  have hPopen : IsOpen P := by
    obtain ⟨V, hV, hVt⟩ : ∃ V, IsOpen V ∧ W.coord.target = V ∩ upper :=
      ⟨_, W.chart.open_target.preimage (𝓡∂ 2).continuous_symm,
        by rw [← range_model]; exact W.chart.extend_target⟩
    have hS : IsOpen (V ∩ {z : Plane | 0 < z 0}) :=
      hV.inter (isOpen_lt continuous_const (by fun_prop))
    have hsub : V ∩ {z : Plane | 0 < z 0} ⊆ W.coord.target :=
      hVt ▸ inter_subset_inter_right _ fun z hz => le_of_lt (α := ℝ) hz
    have heq : W.coord '' E.openPart =
        V ∩ {z : Plane | 0 < z 0} ∩ W.coord.symm ⁻¹' E.openPart := by
      refine Subset.antisymm ?_ fun z hz => ⟨_, hz.2, W.coord.right_inv (hsub hz.1)⟩
      rintro _ ⟨x, hx, rfl⟩
      have hxW := hEW (E.openPart_subset_carrier hx)
      have hxt : W.coord x ∈ V ∩ upper :=
        hVt ▸ W.coord.map_source (by rw [W.coord_source]; exact hxW.1)
      refine ⟨⟨hxt.1, lt_of_le_of_ne (α := ℝ) hxt.2 fun he => ?_⟩, ?_⟩
      · exact E.not_isBoundaryPoint (E.centred.resolve_left h0) (E.openPart_subset_carrier hx)
          ((isBoundaryPoint_iff_zero W.chart hxW.1).2 he.symm)
      · rw [mem_preimage, W.coord.left_inv (by rw [W.coord_source]; exact hxW.1)]
        exact hx
    rw [hP, show W.picture = toComplex.toHomeomorph ∘ W.coord from rfl, image_comp, heq]
    exact toComplex.toHomeomorph.isOpenMap _
      ((W.chart.continuousOn_extend_symm.mono hsub).isOpen_inter_preimage hS E.isOpen_openPart)
  have hPc : IsCompact (W.picture '' E.carrier) :=
    E.isCompact_carrier.image_of_continuousOn (W.continuousOn_picture.mono hEW)
  have hPK : P ⊆ K := by
    by_contra hne
    obtain ⟨w, hwP, hwK⟩ := not_subset.1 hne
    have hsub : Kᶜ ⊆ P := by
      refine hKconn.subset_of_closure_inter_subset hPopen ⟨w, hwK, hwP⟩ ?_
      rintro z ⟨hz, hzK⟩
      obtain ⟨x, hx, rfl⟩ :=
        closure_minimal (image_mono E.openPart_subset_carrier) hPc.isClosed hz
      rcases E.openPart_union_rim.symm ▸ hx with hxo | hxr
      · exact mem_image_of_mem _ hxo
      · exact absurd (mem_image_of_mem W.picture (h x hxr)) hzK
    have hb : Bornology.IsBounded (univ : Set ℂ) := by
      rw [← union_compl_self K]
      exact hKc.isBounded.union
        (hPc.isBounded.subset (hsub.trans (image_mono E.openPart_subset_carrier)))
    exact NormedSpace.unbounded_univ ℝ ℂ hb
  -- so the open disc lies in the closed one, hence in the open one
  have hED : E.openPart ⊆ D.carrier := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := hPK (mem_image_of_mem _ hx)
    exact W.injOn_picture (hDW hy) (hEW (E.openPart_subset_carrier hx)) hyx ▸ hy
  refine g.irredundant j i hij fun x hx => ?_
  refine (D.openPart_union_rim.symm ▸ hED hx).resolve_right fun hr => ?_
  obtain ⟨z, hzE, hzD⟩ := mem_closure_iff.1 (D.mem_closure_compl_carrier hr) _ E.isOpen_openPart hx
  exact hzD (hED hzE)

end

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] [CompactSpace X]

/-- A family of circles decomposing the surface into discs, through the interior marks `P` in the
directions `germ` of the charts `chart` and avoiding the boundary marks `Q`. -/
structure CircleFamily (P Q : Set X) (germ : X → Plane)
    (chart : X → OpenPartialHomeomorph X (EuclideanHalfSpace 2)) where
  /-- The number of circles. -/
  n : ℕ
  /-- The discs of the circles. -/
  disc : Fin n → Disc X
  net : IsNet ((𝓡∂ 2).boundary X ∪ ⋃ i, (disc i).rim)
  crossings : ∀ i j, i ≠ j → ((disc i).rim ∩ (disc j).rim).Finite
  ends : ∀ i, ((disc i).rim ∩ (𝓡∂ 2).boundary X).Finite
  ends_apart : ∀ i j, i ≠ j → Disjoint ((disc i).rim ∩ (𝓡∂ 2).boundary X) (disc j).rim
  meets : ∀ i,
    ((disc i).rim ∩ ((𝓡∂ 2).boundary X ∪ ⋃ j ∈ {j | j ≠ i}, (disc j).rim)).Nonempty
  cells : ∀ x, ∃ i, x ∈ (disc i).openPart ∧
    CutIntoCells (interior (disc i).drawnDisc)
      ((disc i).picture '' (((𝓡∂ 2).boundary X ∪ ⋃ j, (disc j).rim) ∩ (disc i).carrier))
  through : ∀ p ∈ P, ∃ i t, (disc i).chart = chart p ∧
    (p ∈ (disc i).rim ∧ (disc i).coord p = polar (disc i).centre (disc i).radius t) ∧
      (∃ a > (0 : ℝ), germ p = a • dir (t + Real.pi / 2)) ∧
    ∀ j ≠ i, p ∉ (disc j).rim
  avoid : ∀ q ∈ Q, ∀ i, q ∉ (disc i).rim

/-- **Decompositions into discs exist.** -/
theorem exists_circleFamily {P Q : Set X} (hPfin : P.Finite) (hQfin : Q.Finite)
    (hP : ∀ p ∈ P, ¬ (𝓡∂ 2).IsBoundaryPoint p) (hQ : Q ⊆ (𝓡∂ 2).boundary X) {germ : X → Plane}
    (hgerm : ∀ p ∈ P, germ p ≠ 0) {chart : X → OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (hchartP : ∀ p ∈ P, chart p ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X ∧ p ∈ (chart p).source) :
    Nonempty (CircleFamily P Q germ chart) := by
  classical
  have := Manifold.metrizableSpace (𝓡∂ 2) X
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  set B := (𝓡∂ 2).boundary X with hB
  have hBn : IsNet B := isNet_boundary
  -- small disjoint circles through the interior marks
  have := hPfin.fintype
  obtain ⟨U, hU, hUd⟩ := hPfin.t2_separation
  choose C t₀ hchart hCU hCb hCp hCt hCv q hqC hqp using fun p : P =>
    exists_disc_through (p := (p : X)) (hchartP p p.2).1 (hchartP p p.2).2 (hP p p.2)
      ((hU p).2.mem_nhds (hU p).1) (hgerm p p.2)
  have hdis : ∀ p p' : P, p ≠ p' → Disjoint (C p).rim (C p').rim :=
    fun p p' hne => (hUd p.2 p'.2 fun h => hne (Subtype.ext h)).mono
      ((C p).rim_subset_carrier.trans (hCU p)) ((C p').rim_subset_carrier.trans (hCU p'))
  have hT₀ : ∀ S : Finset P, IsNet (B ∪ ⋃ p ∈ S, (C p).rim) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hBn
    | insert a S haS ih =>
      rw [Finset.set_biUnion_insert, union_comm (C a).rim, ← union_assoc]
      refine ih.union_rim_disjoint (disjoint_left.2 fun x hx hxa => ?_)
      rcases hx with hx | hx
      · exact hCb a x ((C a).rim_subset_carrier hxa) hx
      · obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hx
        exact disjoint_left.1 (hdis a b fun e => haS (e ▸ hb)) hxa hxb
  set T₀ := B ∪ ⋃ p, (C p).rim with hT₀def
  have hT₀n : IsNet T₀ := by
    have h := hT₀ Finset.univ
    simp only [Finset.mem_univ, iUnion_true] at h
    exact h
  -- discs too small to hold one of these circles
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ > 0, ∀ p : P, δ ≤ dist (q p) p := by
    refine ⟨(insert 1 (Finset.univ.image fun p : P => dist (q p) p)).min'
      (Finset.insert_nonempty _ _), ?_, fun p => Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ p)))⟩
    refine (Finset.lt_min'_iff _ _).2 fun y hy => ?_
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact one_pos
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy
      exact dist_pos.2 (hqp p)
  obtain ⟨g⟩ := exists_fineCover (M := P ∪ Q) (hPfin.union hQfin) isCompact_univ (𝒢 := {T₀})
    (toFinite _) (fun G hG => hG.symm ▸ hT₀n) hδ
  have hT₀mem : T₀ ∈ ({T₀} : Set (Set X)) := rfl
  set F : Fin g.n ⊕ P → Disc X := Sum.elim g.disc C with hF
  set e := Fintype.equivFin (Fin g.n ⊕ P)
  set T := B ∪ ⋃ a, (F a).rim with hT
  have hre : B ∪ ⋃ i, (F (e.symm i)).rim = T :=
    congrArg (B ∪ ·) (e.symm.surjective.iUnion_comp fun a => (F a).rim)
  have hTeq : T = T₀ ∪ g.circlesAll := by
    simp only [hT, hT₀def, hF, iUnion_sum, Sum.elim_inl, Sum.elim_inr, FineCover.circlesAll]
    rw [union_comm (⋃ i, (g.disc i).rim), ← union_assoc]
  have hCT : ∀ p, (C p).rim ⊆ T₀ := fun p y hy => Or.inr (mem_iUnion.2 ⟨p, hy⟩)
  have hBC : ∀ p, Disjoint (C p).rim B := fun p =>
    disjoint_left.2 fun y hy hyB => hCb p y ((C p).rim_subset_carrier hy) hyB
  have hpair : ∀ a b, a ≠ b → ((F a).rim ∩ (F b).rim).Finite := by
    intro a b hab
    cases a with
    | inl j =>
      cases b with
      | inl j' => exact g.crossings T₀ hT₀mem j j' fun h => hab (h ▸ rfl)
      | inr p => exact (g.cuts T₀ hT₀mem j).finite.subset fun y hy => ⟨hCT p hy.2, hy.1⟩
    | inr p =>
      cases b with
      | inl j => exact (g.cuts T₀ hT₀mem j).finite.subset fun y hy => ⟨hCT p hy.1, hy.2⟩
      | inr p' =>
        refine finite_empty.subset fun y hy => disjoint_left.1
          (hdis p p' fun h => hab (h ▸ rfl)) hy.1 hy.2
  have hends : ∀ a, ((F a).rim ∩ B).Finite := by
    rintro (j | p)
    · exact (g.cuts T₀ hT₀mem j).finite.subset fun y hy => ⟨Or.inl hy.2, hy.1⟩
    · exact finite_empty.subset fun y hy => disjoint_left.1 (hBC p) hy.1 hy.2
  have hapart : ∀ a b, a ≠ b → ∀ y ∈ (F a).rim, y ∈ B → y ∉ (F b).rim := by
    rintro (j | p) (j' | p') hab y hy hyB hy'
    · exact (g.separated T₀ hT₀mem j j' fun h => hab (h ▸ rfl)).le ⟨⟨Or.inl hyB, hy⟩, hy'⟩
    · exact disjoint_left.1 (hBC p') hy' hyB
    · exact disjoint_left.1 (hBC p) hy hyB
    · exact disjoint_left.1 (hBC p) hy hyB
  have hout : ∀ i a, a ≠ Sum.inl i →
      (F a).centre 0 = 0 ∨ ∃ z ∈ (F a).rim, z ∉ (g.disc i).carrier := by
    rintro i (j | p) ha
    · exact (em _).imp id fun h0 => g.exists_rim_notMem (fun h => ha (h ▸ rfl)) h0
    · refine Or.inr ?_
      by_contra hc
      push Not at hc
      have hd := g.small i (q p) (hc _ (hqC p)) p (hc _ (hCp p))
      linarith [hδle p]
  have hmeet : ∀ a, ∃ z ∈ (F a).rim, z ∈ B ∨ ∃ b ≠ a, z ∈ (F b).rim := by
    intro a
    by_cases h0 : (F a).centre 0 = 0
    · have hup : 0 ≤ polar (F a).centre (F a).radius (Real.pi / 2) 0 := by simp [polar, h0]
      obtain ⟨hm, he⟩ := (F a).rimPoint_mem hup
      refine ⟨_, hm, Or.inl ((isBoundaryPoint_iff_zero (F a).chart hm.1).2 ?_)⟩
      rw [show (F a).chart.extend (𝓡∂ 2) _ = _ from he]
      simp [polar, h0]
    obtain ⟨x, hx⟩ := (F a).rim_nonempty
    obtain ⟨i, hi⟩ := g.cover x (mem_univ x)
    have hai : a ≠ Sum.inl i := fun h => by
      subst h
      exact (mem_ball.1 hi.2).ne (mem_sphere.1 hx.2)
    obtain ⟨z, hz, hzi⟩ := (hout i a hai).resolve_left h0
    by_contra hne
    push Not at hne
    exact hzi ((g.disc i).openPart_subset_carrier <|
      (F a).isPreconnected_rim.subset_left_of_subset_union (g.disc i).isOpen_openPart
        (g.disc i).isClosed_carrier.isOpen_compl
        (disjoint_compl_right.mono_left (g.disc i).openPart_subset_carrier) (fun y hy => by
          by_cases hyi : y ∈ (g.disc i).carrier
          · exact Or.inl (((g.disc i).openPart_union_rim.symm ▸ hyi).resolve_right
              ((hne y hy).2 (Sum.inl i) hai.symm))
          · exact Or.inr hyi) ⟨x, hx, hi⟩ hz)
  have hcells : ∀ i, CutIntoCells (interior (g.disc i).drawnDisc)
      ((g.disc i).picture '' (T ∩ (g.disc i).carrier)) := by
    intro i
    set e' := Fintype.equivFin {a : Fin g.n ⊕ P // a ≠ Sum.inl i}
    refine (g.disc i).cutIntoCells_family (fun k => F (e'.symm k).1) ?_ (fun k => ?_)
      (fun k l hkl => hpair _ _ fun h => hkl (e'.symm.injective (Subtype.ext h)))
      (fun k => hout i _ (e'.symm k).2)
    · congr 1
      refine Subset.antisymm ?_ ?_
      · rintro y (hy | hy)
        · exact Or.inl (Or.inr hy)
        · obtain ⟨a, hya⟩ := mem_iUnion.1 hy
          by_cases ha : a = Sum.inl i
          · exact Or.inl (Or.inl (ha ▸ hya : y ∈ (F (Sum.inl i)).rim))
          · exact Or.inr (mem_iUnion.2 ⟨e' ⟨a, ha⟩, by rw [e'.symm_apply_apply]; exact hya⟩)
      · rintro y ((hy | hy) | hy)
        · exact Or.inr (mem_iUnion.2 ⟨Sum.inl i, hy⟩)
        · exact Or.inl hy
        · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
          exact Or.inr (mem_iUnion.2 ⟨_, hk⟩)
    · exact ((hpair _ _ (e'.symm k).2).union (hends _)).subset fun y hy =>
        hy.2.imp (fun h => ⟨hy.1, h⟩) (fun h => ⟨hy.1, h⟩)
  refine ⟨⟨Fintype.card (Fin g.n ⊕ P), fun k => F (e.symm k), ?_,
    fun k l hkl => hpair _ _ fun h => hkl (e.symm.injective h), fun k => hends _,
    fun k l hkl => disjoint_left.2 fun y hy =>
      hapart _ _ (fun h => hkl (e.symm.injective h)) y hy.1 hy.2,
    fun k => ?_, fun x => ?_, fun p hp => ?_, fun y hy k => ?_⟩⟩
  · rw [hre, hTeq]
    have hnet := g.nets T₀ hT₀mem Finset.univ
    simp only [Finset.mem_univ, iUnion_true] at hnet
    exact hnet
  · obtain ⟨z, hz, h⟩ := hmeet (e.symm k)
    exact ⟨z, hz, h.imp_right fun ⟨b, hb, hzb⟩ =>
      mem_iUnion₂.2 ⟨e b, fun h => hb (by rw [← h, e.symm_apply_apply]),
        by rw [e.symm_apply_apply]; exact hzb⟩⟩
  · obtain ⟨i, hi⟩ := g.cover x (mem_univ x)
    refine ⟨e (Sum.inl i), ?_⟩
    rw [hre, e.symm_apply_apply]
    exact ⟨hi, hcells i⟩
  · refine ⟨e (Sum.inr ⟨p, hp⟩), t₀ ⟨p, hp⟩, ?_⟩
    rw [e.symm_apply_apply]
    have hrim : ∀ p, (p : X) ∈ (C p).rim ∧
        (C p).coord p = polar (C p).centre (C p).radius (t₀ p) := fun p => by
      have hlt : (C p).radius < (C p).centre 0 := (C p).centred.resolve_left fun h =>
        hCb p _ ((C p).openPart_subset_carrier (C p).centrePt_mem_openPart)
          ((C p).isBoundaryPoint_centrePt_iff.2 h)
      have h1 := PiLp.dist_apply_le (p := 2) (polar (C p).centre (C p).radius (t₀ p))
        (C p).centre 0
      rw [dist_polar, abs_of_pos (C p).radius_pos, Real.dist_eq] at h1
      have h := (C p).rimPoint_mem (t := t₀ p) (by
        linarith [(abs_le.1 h1).1] : 0 ≤ polar (C p).centre (C p).radius (t₀ p) 0)
      rwa [hCt p] at h
    refine ⟨hchart ⟨p, hp⟩, hrim ⟨p, hp⟩, hCv ⟨p, hp⟩, fun k hk hpk => ?_⟩
    cases h : e.symm k with
    | inl j =>
      rw [h] at hpk
      exact (g.cuts T₀ hT₀mem j).notMem_marks p ⟨hCT _ (hCp ⟨p, hp⟩), hpk⟩ (Or.inl hp)
    | inr p' =>
      rw [h] at hpk
      refine disjoint_left.1 (hdis p' ⟨p, hp⟩ fun e' => hk ?_) hpk (hCp _)
      rw [← e', ← h, e.apply_symm_apply]
  · intro hyk
    cases h : e.symm k with
    | inl j =>
      rw [h] at hyk
      exact (g.cuts T₀ hT₀mem j).notMem_marks y ⟨Or.inl (hQ hy), hyk⟩ (Or.inr hy)
    | inr p =>
      rw [h] at hyk
      exact disjoint_left.1 (hBC p) hyk (hQ hy)

end

end DefectTQFT.Net
