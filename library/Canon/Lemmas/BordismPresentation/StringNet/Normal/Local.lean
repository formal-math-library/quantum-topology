import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Null
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Germ
import Canon.Lemmas.BordismPresentation.StringNet.Normal.LocalCell
import Canon.Lemmas.BordismPresentation.StringNet.Normal.LocalEdge
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Replace

/-!
# The germ of the normal forms is locally null

Round a point of an open polygon the parallelograms of the polygon, and round a point of an edge
those of a box in the kite of the edge, are discs in which the germ depends only on the value.  They
meet an open polygon, so the part of a graph there may be replaced by one vertex off the edges, in
whose colour the germ is linear.

## Main results

* `BordismPresentation.StringNets.killsNullGraphs_of_value`: linearity in the value.
* `BordismPresentation.StringNets.exists_cell_chart`: the discs round a point.
* `BordismPresentation.StringNets.isLocallyNull_normalGerm`: the germ is locally null.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w z s v u t

section Charts

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

/-- A plane chart on a smaller open convex set. -/
theorem IsPlaneChart.mono {Ψ : ℂ → S} {O O' : Set ℂ} (hΨ : IsPlaneChart σ Ψ O) (hO : IsOpen O')
    (hconv : Convex ℝ O') (hsub : O' ⊆ O) : IsPlaneChart σ Ψ O' := by
  refine ⟨hO, hconv, hΨ.injOn.mono hsub, isOpen_iff_mem_nhds.2 ?_, fun A hA hAO => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO z hz
    let A : ℂ →ᵃ[ℝ] ℂ := AffineMap.const ℝ ℂ (z - (r / 2) • squareCentre) +
      ((r / 2) • LinearMap.id (R := ℝ) (M := ℂ)).toAffineMap
    have hA : ∀ w, A w = z + (r / 2) • (w - squareCentre) := fun w => by simp [A, smul_sub]; ring
    have hdet : 0 < LinearMap.det A.linear := by
      simp [A, LinearMap.det_smul]
      positivity
    have hAO : A '' unitSquare ⊆ O' := by
      rintro _ ⟨w, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, hA, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]
      have h5 : ‖w - squareCentre‖ ≤ 1 := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        have : |(w - squareCentre).re| ≤ 1 / 2 :=
          abs_le.2 ⟨by simp [squareCentre]; linarith, by simp [squareCentre]; linarith⟩
        have : |(w - squareCentre).im| ≤ 1 / 2 :=
          abs_le.2 ⟨by simp [squareCentre]; linarith, by simp [squareCentre]; linarith⟩
        linarith
      nlinarith
    refine mem_of_superset ((isOpen_image_disc (hΨ.disc A hdet (hAO.trans hsub))
      isOpen_openUnitSquare Subset.rfl).mem_nhds
        ⟨squareCentre, squareCentre_mem, congrArg Ψ (by simp [hA])⟩) ?_
    rw [image_comp]
    exact image_mono ((image_mono openUnitSquare_subset).trans hAO)
  · have h := hΨ.disc A hA (hAO.trans hsub)
    refine ⟨h.isPLMap, h.injOn, fun z hz => ?_, h.positive⟩
    exact mem_image_of_mem Ψ (hAO (mem_image_of_mem A hz))

/-- An affine map of positive determinant carries a point of the open square off the axis. -/
theorem exists_im_ne_zero {A : ℂ →ᵃ[ℝ] ℂ} (hA : 0 < LinearMap.det A.linear) :
    ∃ z ∈ openUnitSquare, (A z).im ≠ 0 := by
  by_contra! h
  have key : ∀ p : ℂ, p = (1 / 4 : ℝ) • (1 : ℂ) ∨ p = (1 / 4 : ℝ) • Complex.I →
      (A.linear p).im = 0 := fun p hp => by
    have h1 := h squareCentre squareCentre_mem
    have h2 := h (p +ᵥ squareCentre) (by
      rcases hp with rfl | rfl <;>
        exact ⟨⟨by norm_num [squareCentre], by norm_num [squareCentre]⟩,
          by norm_num [squareCentre], by norm_num [squareCentre]⟩)
    rw [A.map_vadd, vadd_eq_add, Complex.add_im, h1, add_zero] at h2
    exact h2
  have a := key _ (.inl rfl)
  have b := key _ (.inr rfl)
  rw [map_smul, Complex.smul_im, smul_eq_mul, mul_eq_zero] at a b
  rw [det_eq_cross, cross] at hA
  norm_num at a b
  simp [a, b] at hA

end Charts

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {Δ : CellDecomposition σ M base} {o : _root_.StringNet.Orientation M}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **Replacement by a vertex off the edges**: a function of graphs that is linear in the colours of
the vertices in the polygons is linear in the value, where it depends only on the value. -/
theorem killsNullGraphs_of_value {U : Set S} {N : Type z} [AddCommGroup N] [Module k N]
    {φ : ColouredGraph C σ U → N}
    (hrec : ∀ (G : ColouredGraph C σ U) (v : Fin G.numVertices) (f : F),
      G.vertex v ∈ Δ.cell f '' openUnitSquare → ∀ {n : ℕ} (a : Fin n → k)
        (α : Fin n → (𝟙_ C ⟶ lineObj (G.ends v))), ∑ i, a i • α i = 0 →
          ∑ i, a i • φ (recolourGraph G v (α i)) = 0)
    {g : ℂ → S} (hd : IsEmbeddedDisc σ U g)
    (hcell : ∃ z ∈ openUnitSquare, ∃ f, g z ∈ Δ.cell f '' openUnitSquare)
    (hlocal : ∀ (G G' : ColouredGraph C σ U) (L : List (Leg C)) (y : 𝟙_ C ⟶ legsObj L),
      G.AgreeOutside G'.toGraphData (g '' unitSquare) → HasValue G.toGraphData g unitSquare L y →
        HasValue G'.toGraphData g unitSquare L y → φ G = φ G') :
    KillsNullGraphs k φ g := by
  intro n a G L y hagree hval hsum
  rcases n with _ | n
  · simp
  obtain ⟨z, hz, f, hzf⟩ := hcell
  obtain ⟨G', v, E, hR, ha, hs⟩ := exists_replacement (G 0) hd isPiece_unitSquare
    (hasLegs_of_hasValue (G 0) hd (hval 0) isPiece_unitSquare)
    (interior_unitSquare.symm ▸ hz) (y 0)
  obtain ⟨he, -⟩ := hR.colour_new
  have hvz : G'.vertex v = g z := hs.2.2.2.1
  have hmem : G'.vertex v ∈ g '' unitSquare := ⟨z, openUnitSquare_subset hz, hvz.symm⟩
  let α : Fin (n + 1) → (𝟙_ C ⟶ lineObj (G'.ends v)) := fun i => y i ≫ castLine he.symm
  have hα : ∀ i, HasValue (recolour G'.toGraphData v (α i)) g unitSquare L (y i) := fun i => by
    have := HasValue.vertex (G := recolour G'.toGraphData v (α i)) v z he hs
    simpa [α, castLine, recolour] using this
  have key : ∀ i, φ (G i) = φ (recolourGraph G' v (α i)) := fun i => by
    refine hlocal _ _ L (y i) (AgreeOutside.trans (AgreeOutside.trans (hagree i 0) ha) ?_) (hval i)
      (hα i)
    have := agreeOutside_recolour G' v (G'.vertexColour v) (α i) (.inl hmem)
    rwa [recolour_self] at this
  rw [Finset.sum_congr rfl fun i _ => congrArg (a i • ·) (key i)]
  refine hrec G' v f (hvz ▸ hzf) a α ?_
  simp only [α, ← Linear.smul_comp, ← Preadditive.sum_comp, hsum, Limits.zero_comp]

omit [T2Space S] in
/-- Round every point that is no vertex there is a plane chart whose parallelograms meet an open
polygon and lie in the polygon, or in a box in the kite of an edge. -/
theorem exists_cell_chart (Δ : CellDecomposition σ M base) {x : S} (hx : x ∉ range Δ.point) :
    ∃ Ψ O, IsPlaneChart σ Ψ O ∧ x ∈ Ψ '' O ∧ Disjoint (Ψ '' O) (range Δ.point) ∧
      ∀ A : ℂ →ᵃ[ℝ] ℂ, 0 < LinearMap.det A.linear → A '' unitSquare ⊆ O →
        (∃ z ∈ openUnitSquare, ∃ f, (Ψ ∘ A) z ∈ Δ.cell f '' openUnitSquare) ∧
          ((∃ f, Ψ = Δ.cell f ∧ A '' unitSquare ⊆ openUnitSquare) ∨
            ∃ d a b h, Ψ = edgeKite Δ d ∧ Icc a b ×ℂ Icc (-h) h ⊆ edgeRhombus ∧
              A '' unitSquare ⊆ Ioo a b ×ℂ Ioo (-h) h) := by
  rcases Δ.cover x with (hp | he) | hc
  · exact absurd hp hx
  · obtain ⟨d, t, ht, htz⟩ := mem_iUnion.1 he
    have h0 : 0 < t := ht.1.lt_of_ne (by rintro rfl; exact hx ⟨_, (Δ.arc_zero d).symm.trans htz⟩)
    have h1 : t < 1 := ht.2.lt_of_ne (by
      rintro rfl
      refine hx ⟨M.vert (M.flip d), ?_⟩
      rw [← htz, ← Δ.arc_zero, Δ.arc_flip d 0 ⟨le_rfl, zero_le_one⟩, sub_zero])
    obtain ⟨r, hr, h1, h2⟩ : ∃ r > 0, 3 * r ≤ t ∧ 3 * r ≤ 1 - t :=
      ⟨min t (1 - t) / 3, div_pos (lt_min h0 (sub_pos.2 h1)) three_pos,
        by linarith [min_le_left t (1 - t)], by linarith [min_le_right t (1 - t)]⟩
    have hbox : Icc (t - r) (t + r) ×ℂ Icc (-r) r ⊆ edgeRhombus := by
      rintro w ⟨⟨a, b⟩, c, e⟩
      have := abs_le.2 ⟨c, e⟩
      exact ⟨by linarith, by linarith⟩
    have hO : Ioo (t - r) (t + r) ×ℂ Ioo (-r) r ⊆ edgeRhombus :=
      (inter_subset_inter (preimage_mono Ioo_subset_Icc_self)
        (preimage_mono Ioo_subset_Icc_self)).trans hbox
    refine ⟨edgeKite Δ d, Ioo (t - r) (t + r) ×ℂ Ioo (-r) r,
      (isPlaneChart_edgeKite Δ d).mono (isOpen_Ioo.reProdIm isOpen_Ioo)
        (((convex_Ioo _ _).linear_preimage Complex.reLm).inter
          ((convex_Ioo _ _).linear_preimage Complex.imLm)) hO,
      ⟨(t : ℂ), ⟨⟨by simp; linarith, by simp; linarith⟩, by simp [hr], by simp [hr]⟩, ?_⟩,
      disjoint_left.2 ?_, fun A hA hAO => ⟨?_, .inr ⟨d, _, _, _, rfl, hbox, hAO⟩⟩⟩
    · rw [edgeKite, edgeMap_real Δ (get_sideIndex d) ht, htz]
    · rintro _ ⟨w, hw, rfl⟩
      exact edgeKite_notMem_point Δ d (hO hw)
    · obtain ⟨q, hq, hne⟩ := exists_im_ne_zero hA
      have hqR := hO (hAO (mem_image_of_mem A (openUnitSquare_subset hq)))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨q, hq, _, edgeMap_mem_right (j := sideIndex base d) (q := squareCentre)
          (j' := sideIndex base (M.flip d)) Δ squareCentre_mem hqR hlt⟩
      · exact ⟨q, hq, _, edgeMap_mem_left (j' := sideIndex base (M.flip d)) (q' := squareCentre)
          (j := sideIndex base d) Δ squareCentre_mem hqR hgt⟩
  · obtain ⟨f, q, hq, hqz⟩ := mem_iUnion.1 hc
    refine ⟨Δ.cell f, openUnitSquare, isPlaneChart_cell Δ f, ⟨q, hq, hqz⟩, disjoint_left.2 ?_,
      fun A hA hAO => ⟨⟨squareCentre, squareCentre_mem, f, mem_image_of_mem _ (hAO
        (mem_image_of_mem A (openUnitSquare_subset squareCentre_mem)))⟩, .inl ⟨f, rfl, hAO⟩⟩⟩
    rintro _ ⟨w, hw, rfl⟩ hp
    exact Δ.cell_notMem f w hw (.inl hp)

/-- **The germ of the normal forms is locally null.** -/
theorem isLocallyNull_normalGerm (hC : IsUnitCentral C) {h : ℂ → S}
    (hd : IsEmbeddedDisc σ (range Δ.point)ᶜ h) :
    IsLocallyNull k (range Δ.point) h
      (fun G : ColouredGraph C σ (range Δ.point)ᶜ => normalGerm k Δ o G.toGraphData) := by
  refine ⟨fun z hz hzP => ?_, fun z hz hzP => absurd hzP (hd.mapsTo hz)⟩
  obtain ⟨Ψ, O, hΨ, hx, hdis, H⟩ := exists_cell_chart Δ hzP
  refine ⟨Ψ, O, hΨ, hx, hdis, fun A hA hAO => killsNullGraphs_of_value
    (fun G v _ hv _ => sum_normalGerm_recolour hC G v hv)
    ((hΨ.disc A hA hAO).mono hdis.subset_compl_right) (H A hA hAO).1
    fun G G' L y hag hy hy' => normalGerm_congr hC G G' ?_⟩
  obtain ⟨f, rfl, hsub⟩ | ⟨d, a, b, h, rfl, hbox, hsub⟩ := (H A hA hAO).2
  exacts [eventually_isNormalAt_of_cell hC G G' hA hsub hag hy hy',
    eventually_isNormalAt_of_kite hC d hbox G G' hA hsub hag hy hy']

end BordismPresentation.StringNets
