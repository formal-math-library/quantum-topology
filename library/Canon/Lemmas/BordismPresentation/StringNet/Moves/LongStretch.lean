import Canon.Lemmas.BordismPresentation.StringNet.Cells.DualGraph
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Subdivide

/-!
# Long straight stretches

Where an edge runs straight in a disc over an interval of times, a thin disc around a smaller
interval holds nothing else of the graph.  An edge of a straight dual graph that crosses its edge
of the decomposition in the middle is straight over every interval inside, in the coordinates of
the two polygons.

## Main results

* `BordismPresentation.StringNets.exists_isStraightStretch_Icc`: the thin disc.
* `BordismPresentation.StringNets.exists_isStraightStretch_dualGraph`: long stretches of a dual
  graph.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}

/-- **A thin disc around a straight piece of an edge.** -/
theorem exists_isStraightStretch_Icc (G : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ U h)
    {e : Fin G.numEdges} {p q : ℂ} (hq : q ≠ 0) {a₁ a b b₁ : ℝ} (h0 : 0 ≤ a₁) (ha : a₁ < a)
    (hab : a < b) (hb : b < b₁) (h1 : b₁ ≤ 1)
    (hz : ∀ t ∈ Icc a₁ b₁, p + t • q ∈ openUnitSquare)
    (hline : ∀ t ∈ Icc a₁ b₁, G.edge e t = h (p + t • q)) :
    ∃ g : ℂ → S, IsEmbeddedDisc σ U g ∧ IsStraightStretch G.toGraphData g e a b := by
  -- the graph away from the piece
  set J : Fin G.numEdges → Set ℝ := fun i =>
    if i = e then Icc 0 a₁ ∪ Icc b₁ 1 else Icc 0 1 with hJ
  set K : Set S := range G.vertex ∪ ⋃ i, G.edge i '' J i with hK
  have hJI : ∀ i, J i ⊆ Icc 0 1 := fun i => by
    simp only [hJ]
    split_ifs
    · exact union_subset (Icc_subset_Icc_right (by linarith)) (Icc_subset_Icc_left (by linarith))
    · exact subset_rfl
  have hKc : IsCompact K := (finite_range _).isCompact.union (isCompact_iUnion fun i =>
    IsCompact.image_of_continuousOn (by simp only [hJ]; split_ifs
                                        · exact isCompact_Icc.union isCompact_Icc
                                        · exact isCompact_Icc)
      ((continuousOn_graph_edge G i).mono (hJI i)))
  have hin : ∀ t ∈ Icc a b, t ∈ Icc a₁ b₁ ∧ t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith [ht.1], by linarith [ht.2]⟩
  have hline' : ∀ t ∈ Icc a b, h (p + t • q) ∉ K := by
    intro t ht hx
    rw [← hline t (hin t ht).1] at hx
    rcases hx with ⟨v, hv⟩ | hx
    · exact (G.edge_mem e t (hin t ht).2).2 ⟨v, hv⟩
    · obtain ⟨i, r, hr, he⟩ := mem_iUnion.1 hx
      obtain ⟨rfl, rfl⟩ := eq_of_edge_eq G (hin t ht).2 (hJI i hr) he.symm
      simp only [hJ, if_true, mem_union, mem_Icc] at hr
      rcases hr with hr | hr <;> linarith [hr.1, hr.2, ht.1, ht.2]
  -- a thin parallelogram
  set W : ℝ × ℝ → ℂ := fun x => p + x.2 • q + x.1 • (-(Complex.I * q))
  have hW : Continuous W := by fun_prop
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b,
      W (x, t) ∈ openUnitSquare ∧ h (W (x, t)) ∉ K := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have h0 : W (0, t) = p + t • q := by simp [W]
    have hopen : IsOpen (openUnitSquare ∩ h ⁻¹' Kᶜ) :=
      ((continuousOn_disc hd).mono openUnitSquare_subset).isOpen_inter_preimage
        isOpen_openUnitSquare hKc.isClosed.isOpen_compl
    exact hW.continuousAt.eventually_mem (hopen.mem_nhds
      ⟨h0 ▸ hz t (hin t ht).1, show h (W (0, t)) ∉ K from h0 ▸ hline' t ht⟩)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set k : ℝ := r / 2 with hk'
  have hk : 0 < k := half_pos hr
  set M : ℂ →ₗ[ℝ] ℂ := (LinearMap.mul ℝ ℂ (-(Complex.I * q))).comp
    (k • (Complex.ofRealCLM.toLinearMap ∘ₗ Complex.reLm) +
      (b - a) • (LinearMap.mul ℝ ℂ Complex.I ∘ₗ Complex.ofRealCLM.toLinearMap ∘ₗ Complex.imLm))
  set R : ℂ →ᵃ[ℝ] ℂ := M.toAffineMap +
    AffineMap.const ℝ ℂ (p + a • q - (k / 2) • (-(Complex.I * q)))
  have hRz : ∀ w : ℂ, R w = W (k * (w.re - 1 / 2), a + (b - a) * w.im) := fun w => by
    apply Complex.ext <;> simp [R, M, W] <;> ring
  have hq2 : 0 < Complex.normSq q := Complex.normSq_pos.2 hq
  have hdet : 0 < LinearMap.det R.linear := by
    have e : R.linear = M := by simp [R]
    rw [e, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, M, Complex.coe_basisOneI_repr]
    rw [Complex.normSq_apply] at hq2
    nlinarith [mul_pos (mul_pos hk (sub_pos.2 hab)) hq2]
  have hRs : ∀ w ∈ unitSquare, R w ∈ openUnitSquare ∧ h (R w) ∉ K := fun w hw => by
    rw [hRz]
    refine hball ?_ _ ⟨by nlinarith [hw.2.1], by nlinarith [hw.2.2]⟩
    rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
    constructor <;> nlinarith [hw.1.1, hw.1.2]
  have hRi : Function.Injective R :=
    (AffineMap.linear_injective_iff R).1
      (LinearMap.equivOfDetNeZero R.linear hdet.ne').injective
  have hg : IsEmbeddedDisc σ U (h ∘ R) := isEmbeddedDisc_comp hd
    R.continuous_of_finiteDimensional hRi (fun w hw => openUnitSquare_subset (hRs w hw).1)
    (fun w hw => (hRs w (openUnitSquare_subset hw)).1)
    fun w => ⟨univ, univ_mem, {R}, fun b hb => by
      rw [Finset.mem_singleton.1 hb]
      simpa using hdet, fun y _ => ⟨R, Finset.mem_singleton_self R, rfl⟩⟩
  have hRline : ∀ s : ℝ, R ⟨1 / 2, s⟩ = p + (a + (b - a) * s) • q := fun s => by
    simp [hRz, W]
  refine ⟨h ∘ R, hg, ⟨by linarith, hab, by linarith, fun s hs => ?_, fun v hv => ?_,
    fun i t ht hit => ?_⟩⟩
  · rw [Function.comp_apply, hRline, hline _ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩]
  · obtain ⟨w, hw, hwv⟩ := hv
    exact (hRs w hw).2 (.inl ⟨v, hwv.symm⟩)
  · obtain ⟨w, hw, hwt⟩ := hit
    have hn : G.edge i t ∉ K := hwt ▸ (hRs w hw).2
    obtain rfl : i = e := by
      by_contra hne
      exact hn (.inr (mem_iUnion.2 ⟨i, t, by simpa [hJ, hne] using ht, rfl⟩))
    have ht' : t ∈ Icc a₁ b₁ := by
      by_contra hout
      refine hn (.inr (mem_iUnion.2 ⟨i, t, ?_, rfl⟩))
      simp only [hJ, if_true, mem_union, mem_Icc]
      simp only [mem_Icc, not_and_or, not_le] at hout
      rcases hout with h' | h'
      · exact .inl ⟨ht.1, h'.le⟩
      · exact .inr ⟨h'.le, ht.2⟩
    set s := (t - a) / (b - a) with hs
    have hts : a + (b - a) * s = t := by
      rw [hs, mul_div_cancel₀ _ (sub_pos.2 hab).ne', add_sub_cancel]
    have hws : w = ⟨1 / 2, s⟩ := by
      refine hRi ?_
      rw [hRline, hts]
      exact hd.injOn (openUnitSquare_subset (hRs w hw).1) (openUnitSquare_subset (hz t ht'))
        (hwt.trans (hline t ht'))
    exact ⟨s, by simpa [hws] using hw.2, by rw [← hwt, hws]⟩

section Dual

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} (P : DualPlaces M)
  (Δ : CellDecomposition σ M base)

omit [T2Space S] in
/-- A path that crosses its edge in the middle runs straight in the coordinates of the two
polygons. -/
theorem DualPlaces.crossPath_eq_edgeMap {d : D} (hd : P.time d = 1 / 2) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    P.crossPath Δ d t = edgeMap Δ (sideIndex base d) (sideIndex base (M.flip d)) (P.apex (M.face d))
      (P.apex (M.face (M.flip d))) ⟨1 / 2, 1 / 2 - t⟩ := by
  have hmem : (⟨1 / 2, 1 / 2 - t⟩ : ℂ) ∈ edgeRhombus := by
    have h : |1 / 2 - t| < 1 / 2 := abs_lt.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
    constructor <;> simp only <;> linarith
  rcases le_or_gt t (1 / 2) with h | h
  · have he : (⟨1 / 2, 1 / 2 - t⟩ : ℂ) =
        (1 - (1 - 2 * t)) • ((1 / 2 : ℝ) : ℂ) + (1 - 2 * t) • (⟨1 / 2, 1 / 2⟩ : ℂ) := by
      apply Complex.ext <;> simp <;> ring
    rw [edgeMap, if_pos (show (0 : ℝ) ≤ 1 / 2 - t by linarith), he,
      rimCone_ray _ _ _ _ (by linarith [ht.1]), DualPlaces.crossPath, if_pos h,
      DualPlaces.halfPath, DualPlaces.sidePoint, hd, sub_sub_cancel, add_comm]
    congr 3
    congr 1
    field_simp
    ring
  · have he : similarity (-1) 1 (⟨1 / 2, 1 / 2 - t⟩ : ℂ) =
        (1 - (2 * t - 1)) • ((1 / 2 : ℝ) : ℂ) + (2 * t - 1) • (⟨1 / 2, 1 / 2⟩ : ℂ) := by
      apply Complex.ext <;> simp <;> ring
    rw [edgeMap_of_im_nonpos Δ (get_sideIndex d) (get_sideIndex (M.flip d)) hmem
        (show 1 / 2 - t ≤ 0 by linarith), he, rimCone_ray _ _ _ _ (by linarith [ht.2]),
      DualPlaces.crossPath, if_neg (not_le.2 h), DualPlaces.halfPath, DualPlaces.sidePoint,
      P.time_flip, hd, show (2 : ℝ) - 2 * t = 1 - (2 * t - 1) by ring, sub_sub_cancel, add_comm]
    congr 3
    congr 1
    field_simp
    ring

variable (o : _root_.StringNet.Orientation M) (X : E → C)
  (ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f)

/-- **An edge of a dual graph crossing in the middle has long straight stretches.** -/
theorem exists_isStraightStretch_dualGraph (i : Fin (P.dualGraph Δ o X ψ).numEdges)
    (hi : P.time (positiveDart o ((edgeNumber M).symm i)) = 1 / 2) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < 1) :
    ∃ (h : ℂ → S) (a' b' : ℝ), IsEmbeddedDisc σ (range Δ.point)ᶜ h ∧
      IsStraightStretch (P.dualGraph Δ o X ψ).toGraphData h i a' b' ∧ a' < a ∧ b < b' := by
  set d := positiveDart o ((edgeNumber M).symm i)
  set m := min a (1 - b)
  have hm : 0 < m := lt_min ha (sub_pos.2 hb)
  have hma : m ≤ a := min_le_left _ _
  have hmb : m ≤ 1 - b := min_le_right _ _
  set Y : ℝ := 1 / 2 - m / 4 with hY
  have hY0 : 0 < Y := by linarith
  set Θ := edgeMap Δ (sideIndex base d) (sideIndex base (M.flip d)) (P.apex (M.face d))
    (P.apex (M.face (M.flip d)))
  have hchart : IsPlaneChart σ Θ edgeRhombus :=
    isPlaneChart_edgeMap Δ (get_sideIndex d) (get_sideIndex (M.flip d)) (P.apex_mem _)
      (P.apex_mem _) fun h => congrArg P.apex h
  -- a high parallelogram on the middle of the rhombus
  set L : ℂ →ₗ[ℝ] ℂ := (m / 4) • (Complex.ofRealCLM.toLinearMap ∘ₗ Complex.reLm) +
    (2 * Y) • (LinearMap.mul ℝ ℂ Complex.I ∘ₗ Complex.ofRealCLM.toLinearMap ∘ₗ Complex.imLm)
  set A : ℂ →ᵃ[ℝ] ℂ := L.toAffineMap + AffineMap.const ℝ ℂ ⟨1 / 2 - m / 8, -Y⟩
  have hAz : ∀ z : ℂ, A z = ⟨1 / 2 + m / 4 * (z.re - 1 / 2), 2 * Y * (z.im - 1 / 2)⟩ := fun z => by
    apply Complex.ext <;> simp [A, L] <;> ring
  have hdet : 0 < LinearMap.det A.linear := by
    have e : A.linear = L := by simp [A]
    rw [e, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, L, Complex.coe_basisOneI_repr]
    positivity
  have hAO : A '' unitSquare ⊆ edgeRhombus := by
    rintro _ ⟨z, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    have h5 : |2 * Y * (z.im - 1 / 2)| ≤ Y := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    rw [hAz]
    constructor <;> simp only <;> nlinarith
  have hd : IsEmbeddedDisc σ (range Δ.point)ᶜ (Θ ∘ A) := (hchart.disc A hdet hAO).mono (by
    rintro _ ⟨z, hz, rfl⟩
    exact edgeMap_notMem_point Δ (get_sideIndex d) (P.apex_mem _) (P.apex_mem _) hz)
  set p : ℂ := ⟨1 / 2, 1 / 2 + 1 / (4 * Y)⟩ with hp
  set q : ℂ := ⟨0, -1 / (2 * Y)⟩ with hq'
  have hpt : ∀ t : ℝ, p + t • q = ⟨1 / 2, 1 / 2 + (1 / 2 - t) / (2 * Y)⟩ := fun t => by
    apply Complex.ext <;> simp [hp, hq']
    field_simp
    ring
  obtain ⟨g, hg, hs⟩ := exists_isStraightStretch_Icc (P.dualGraph Δ o X ψ) hd (e := i) (p := p)
    (q := q) (fun h0 => by
      have h2 : -1 / (2 * Y) = 0 := congrArg Complex.im h0
      rw [div_eq_zero_iff] at h2
      rcases h2 with h2 | h2 <;> linarith)
    (a₁ := m / 2) (a := 3 * m / 4) (b := 1 - 3 * m / 4) (b₁ := 1 - m / 2) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (fun t ht => by
      rw [hpt]
      have h' : |(1 / 2 - t) / (2 * Y)| < 1 / 2 := by
        rw [abs_div, abs_of_pos (by linarith : 0 < 2 * Y), div_lt_iff₀ (by linarith), abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      obtain ⟨h1, h2⟩ := abs_lt.1 h'
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith)
    (fun t ht => by
      rw [hpt]
      show P.crossPath Δ d t = Θ (A _)
      rw [P.crossPath_eq_edgeMap Δ hi ⟨by linarith [ht.1], by linarith [ht.2]⟩, hAz]
      congr 1
      apply Complex.ext <;> simp
      field_simp)
  exact ⟨g, 3 * m / 4, 1 - 3 * m / 4, hg, hs, by linarith, by linarith⟩

end Dual

end BordismPresentation.StringNets
