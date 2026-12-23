import Canon.Lemmas.BordismPresentation.StringNet.Invariance.ValueBox
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.ValueMove
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Null
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Affine

/-!
# Locally null functions are invariant under small moves

A small move is inside a small box in general position in which the graph and the moved graph are
forests with the same legs, hence the same value, and outside which they agree.

## Main results

* `BordismPresentation.StringNets.agreeOutside_mapData`: a move of a set is agreement outside it.
* `BordismPresentation.StringNets.isMoveInvariant_of_isLocallyNull`: invariance under small
  moves.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w z s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {g : ℂ → S}

/-- A graph and its image under a move of a closed set agree outside it. -/
theorem agreeOutside_mapData (G : ColouredGraph C σ U) {φ : S → S} {K : Set S} (hK : IsClosed K)
    (hfix : ∀ x ∉ K, φ x = x) (hkeep : ∀ x, φ x ∈ K ↔ x ∈ K) :
    G.AgreeOutside (mapData φ G.toGraphData) K := by
  have hgerm : ∀ v, G.vertex v ∉ K → ∀ a ∈ G.halfEdges v,
      ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 ε, G.germ a t ∉ K := by
    intro v hv a ha
    have hat := (G.mem_halfEdges v a).1 ha
    have hc : ContinuousWithinAt (G.germ a) (Icc 0 1) 0 := by
      refine ((continuousOn_graph_edge G a.1).comp (f := fun t => cond a.2 t (1 - t))
        (by cases a.2 <;> simp only [cond_true, cond_false] <;> fun_prop) ?_) 0
        (left_mem_Icc.2 zero_le_one)
      intro t ht
      cases a.2 <;> simp only [cond_true, cond_false]
      · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      · exact ht
    have h0 : G.germ a 0 = G.vertex v := by
      obtain ⟨e, β⟩ := a
      cases β
      · simpa [GraphData.germ, G.edge_one] using congrArg G.vertex hat
      · simpa [GraphData.germ, G.edge_zero] using congrArg G.vertex hat
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
      (hc.preimage_mem_nhdsWithin (hK.isOpen_compl.mem_nhds (h0 ▸ hv)))
    refine ⟨min 1 (δ / 2), ⟨lt_min one_pos (half_pos hδ), min_le_left _ _⟩, fun t ht =>
      hball ⟨?_, ht.1, ht.2.trans (min_le_left _ _)⟩⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2, min_le_right (1 : ℝ) (δ / 2)]
  constructor
  · refine ⟨fun e a ha b hb _ hout => ⟨e, id, rfl, strictMono_id.strictMonoOn _, continuousOn_id,
      fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩, fun t ht => hfix _ (hout t ht)⟩,
      fun v hv => ⟨v, hfix _ hv, rfl, Category.comp_id _, fun i a ha => ?_⟩⟩
    obtain ⟨ε, hε, hεK⟩ := hgerm v hv a (List.mem_of_getElem? ha)
    exact ⟨a, ha, ε, hε, id, rfl, strictMono_id.strictMonoOn _, continuousOn_id,
      fun t ht => ⟨ht.1, ht.2.trans hε.2⟩, fun t ht => hfix _ (hεK t ht)⟩
  · refine ⟨fun e a ha b hb _ hout => ⟨e, id, rfl, strictMono_id.strictMonoOn _, continuousOn_id,
      fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩,
      fun t ht => (hfix _ fun hm => hout t ht ((hkeep _).2 hm)).symm⟩,
      fun v hv => ⟨v, (hfix _ fun hm => hv ((hkeep _).2 hm)).symm, rfl, Category.comp_id _,
        fun i a ha => ?_⟩⟩
    obtain ⟨ε, hε, hεK⟩ := hgerm v (fun hm => hv ((hkeep _).2 hm)) a (List.mem_of_getElem? ha)
    exact ⟨a, ha, ε, hε, id, rfl, strictMono_id.strictMonoOn _, continuousOn_id,
      fun t ht => ⟨ht.1, ht.2.trans hε.2⟩, fun t ht => (hfix _ (hεK t ht)).symm⟩

variable [T2Space S] [PivotalCategoryB C] [Preadditive C] {k : Type z} [Ring k] [Linear k C]
  {M : Type w} [AddCommGroup M] [Module k M]

/-- A function that kills the null combinations of a disc is equal on two graphs with one value
there that agree outside. -/
theorem KillsNullGraphs.eq {f : ColouredGraph C σ U → M} (hkill : KillsNullGraphs k f g)
    (hg : IsEmbeddedDisc σ univ g) {G G' : ColouredGraph C σ U}
    (hag : G.AgreeOutside G'.toGraphData (g '' unitSquare)) (L : List (Leg C))
    (c : 𝟙_ C ⟶ legsObj L) (hc : HasValue G.toGraphData g unitSquare L c)
    (hc' : HasValue G'.toGraphData g unitSquare L c) : f G = f G' := by
  have hself : ∀ H : ColouredGraph C σ U, H.AgreeOutside H.toGraphData (g '' unitSquare) := fun H =>
    agreeOutside_mapData H (φ := id) (isCompact_unitSquare.image_of_continuousOn
      (continuousOn_disc hg)).isClosed (fun _ _ => rfl) fun _ => Iff.rfl
  have key := hkill ![(1 : k), -1] ![G, G'] L ![c, c]
    (fun i j => by
      fin_cases i <;> fin_cases j
      exacts [hself G, hag, ⟨hag.2, hag.1⟩, hself G'])
    (fun i => by fin_cases i <;> assumption) (by simp [Fin.sum_univ_two])
  simpa [Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] using key

omit [Preadditive C] [AddCommGroup M] in
/-- **A move inside a disc that holds a forest keeps a function that is equal on graphs with one
value there.** -/
theorem eq_of_move (hC : IsUnitCentral C) {V : Set S} (hg : IsEmbeddedDisc σ univ g)
    {f : ColouredGraph C σ U → M} {φ : S ≃ₜ S}
    (hφ : IsSurfaceAut σ φ) (hfix : ∀ x ∉ g '' openUnitSquare, φ x = x)
    (G G' : ColouredGraph C σ U) (hG' : G'.toGraphData = mapData φ G.toGraphData)
    (hkill : G.AgreeOutside G'.toGraphData (g '' unitSquare) → ∀ L c,
      HasValue G.toGraphData g unitSquare L c → HasValue G'.toGraphData g unitSquare L c →
        f G = f G')
    (hgV : g '' unitSquare ⊆ V) (hsub : (markers G.toGraphData ∩ V).Subsingleton)
    {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L}
    (hc : HasValue G.toGraphData g unitSquare L c) : f G = f G' := by
  have hsq : g '' openUnitSquare ⊆ g '' unitSquare := image_mono openUnitSquare_subset
  have hkeep := mem_iff_of_fix φ.injective hfix hsq
  have hmk : ∀ {x y}, x ∈ markers G.toGraphData → y ∈ markers G.toGraphData →
      x ∈ g '' unitSquare → y ∈ g '' unitSquare → x = y :=
    fun hx hy hxg hyg => hsub ⟨hx, hgV hxg⟩ ⟨hy, hgV hyg⟩
  have hc' : HasValue G'.toGraphData g unitSquare L c := by
    refine hG' ▸ hasValue_mapData_of_small (R := unitSquare) (W := openUnitSquare) (z := 0)
      (r₁ := 0) (r₂ := 1) hC G hg hφ hfix
      ⟨squareCentre, interior_unitSquare ▸ squareCentre_mem_interior⟩ one_pos
      (fun v w hv hw => G.vertex_injective (hmk (.inl ⟨v, rfl⟩) (.inl ⟨w, rfl⟩) hv hw))
      (fun e he => ?_) [] (by simp) isPiece_unitSquare interior_unitSquare.ge
      (fun w hw _ => hw) hc
    have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have h0 : G.vertex (G.source e) ∈ g '' unitSquare :=
      G.edge_zero e ▸ he ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
    exact (G.edge_mem e _ h2).2 ⟨G.source e, hmk (.inl ⟨_, rfl⟩) (.inr ⟨e, rfl⟩) h0
      (he ⟨_, Ioo_subset_Icc_self h2, rfl⟩)⟩
  exact hkill (hG' ▸ agreeOutside_mapData G (isCompact_unitSquare.image_of_continuousOn
    (continuousOn_disc hg)).isClosed (fun x hx => hfix x fun h => hx (hsq h)) hkeep) L c hc hc'

/-- In small boxes of a disc round a point a small move keeps `f`, when `f` kills the null
combinations of the parallelograms in these boxes. -/
theorem eq_of_move_box (hC : IsUnitCentral C) (hd : IsEmbeddedDisc σ univ g)
    {f : ColouredGraph C σ U → M} {m : ℂ} {s : ℝ} (hs : 0 < s)
    (hsub : centredBox m (3 * s) ⊆ openUnitSquare)
    (hkill : ∀ A : ℂ →ᵃ[ℝ] ℂ, 0 < LinearMap.det A.linear →
      A '' unitSquare ⊆ centredBox m (3 * s) →
      IsEmbeddedDisc σ univ (g ∘ A) → KillsNullGraphs k f (g ∘ A))
    {φ : S ≃ₜ S} (hφ : IsSurfaceAut σ φ) (hfix : ∀ x ∉ g '' centredBox m s, φ x = x)
    (G G' : ColouredGraph C σ U) (hG' : G'.toGraphData = mapData φ G.toGraphData)
    (hone : (markers G.toGraphData ∩ g '' centredBox m (3 * s)).Subsingleton) : f G = f G' := by
  obtain ⟨A, hA, hbig, hopen, hdisc, L, y, hy⟩ := exists_valueBox hd G hs hsub
  refine eq_of_move hC hdisc hφ (fun x hx => hfix x fun ⟨w, hw, hwx⟩ => ?_) G G' hG'
    (KillsNullGraphs.eq (hkill A hA hbig hdisc) hdisc)
    (V := g '' centredBox m (3 * s)) ?_ hone hy
  · obtain ⟨u, hu, rfl⟩ := hopen hw
    exact hx ⟨u, hu, hwx⟩
  · rw [image_comp]
    exact image_mono hbig

variable {P : Set S} {h : ℂ → S}

/-- **A locally null function is invariant under small moves.** -/
theorem isMoveInvariant_of_isLocallyNull (hC : IsUnitCentral C) (hd : IsEmbeddedDisc σ univ h)
    (hP : P.Finite) (hrim : ∀ z ∈ unitSquare, h z ∈ P → z ∈ openUnitSquare)
    {f : ColouredGraph C σ Pᶜ → M} (hf : IsLocallyNull k P h f) : IsMoveInvariant σ P h f := by
  intro z hz O hO
  by_cases hzP : h z ∈ P
  · have hzo := hrim z hz hzP
    obtain ⟨N, hN, hkill⟩ := hf.puncture z hz hzP
    have hW : O ∩ N ∩ (P \ {h z})ᶜ ∈ 𝓝 (h z) :=
      inter_mem (inter_mem hO hN) (hP.sdiff.isClosed.isOpen_compl.mem_nhds fun hm => hm.2 rfl)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (isOpen_openUnitSquare.mem_nhds hzo)
      (((continuousOn_disc hd).continuousAt (Filter.mem_of_superset
        (isOpen_openUnitSquare.mem_nhds hzo) openUnitSquare_subset)).preimage_mem_nhds hW))
    have hbox : centredBox z (3 * (ε / 8)) ⊆ openUnitSquare ∩ h ⁻¹' (O ∩ N ∩ (P \ {h z})ᶜ) := by
      refine fun y hy => hball ?_
      rw [Metric.mem_ball, dist_eq_norm]
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hy
      have h5 : |(y - z).re| ≤ 3 * (ε / 8) := abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
      have h6 : |(y - z).im| ≤ 3 * (ε / 8) := abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
      linarith [Complex.norm_le_abs_re_add_abs_im (y - z)]
    have hs : (0 : ℝ) < ε / 8 := by positivity
    have hsub : centredBox z (3 * (ε / 8)) ⊆ openUnitSquare := fun y hy => (hbox hy).1
    have hK : ∀ r : ℝ, 0 < r → centredBox z r ⊆ openUnitSquare → h '' centredBox z r ∈ 𝓝 (h z) :=
      fun r hr hr' => Filter.mem_of_superset
        ((isOpen_image_disc hd isOpen_interior (interior_subset.trans hr')).mem_nhds
          (mem_image_of_mem h (mem_interior_centredBox hr))) (image_mono interior_subset)
    have hKV : centredBox z (ε / 8) ⊆ centredBox z (3 * (ε / 8)) :=
      centredBox_subset (by simp; linarith) (by simp; linarith)
    refine ⟨_, hK _ hs (hKV.trans hsub), _, hK _ (by linarith) hsub, image_mono hKV,
      image_subset_iff.2 fun y hy => (hbox hy).2.1.1, fun hn => absurd hzP hn,
      fun φ hφ hfix _ G G' hone _ hG' => ?_⟩
    obtain ⟨B, hB, hBm, hbig, hopen, htr⟩ := exists_isTransverse_halves ![G, G'] hd hs hsub
      fun i hmem => (disjoint_support_of_compl (![G, G'] i)).le_bot ⟨hmem, hzP⟩
    have hBsub : B '' unitSquare ⊆ openUnitSquare := hbig.trans hsub
    have hdisc := isEmbeddedDisc_comp_affineEquiv hd B hB hBsub
    obtain ⟨L, y, hy⟩ := exists_hasValue G hd (Q := B '' unitSquare)
      ⟨(isCompact_unitSquare.image (B : ℂ →ᵃ[ℝ] ℂ).continuous_of_finiteDimensional).isClosed,
        isPiece_unitSquare.convex.affine_image (B : ℂ →ᵃ[ℝ] ℂ),
        hBsub.trans openUnitSquare_subset⟩ (htr 0).1
    refine eq_of_move hC hdisc hφ (fun x hx => hfix x fun ⟨w, hw, hwx⟩ => ?_) G G' hG'
      (fun hag => hkill _ hdisc ?_ (congrArg h hBm) ?_ G G' hag ?_)
      (V := h '' centredBox z (3 * (ε / 8))) ?_ hone (hasValue_of_image_affine B hB hy)
    · obtain ⟨u, hu, rfl⟩ := hopen hw
      exact hx ⟨u, hu, hwx⟩
    · rw [image_comp]
      exact image_subset_iff.2 fun y hy => (hbox (hbig hy)).2.1.2
    · ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hx⟩
        by_contra hne
        exact (hbox (hbig (mem_image_of_mem B hy))).2.2 ⟨hx, hne⟩
      · rintro rfl
        exact ⟨⟨squareCentre, interior_subset squareCentre_mem_interior, congrArg h hBm⟩, hzP⟩
    · rintro H (rfl | rfl)
      · exact (htr 0).2
      · exact (htr 1).2
    · rw [image_comp]
      exact image_mono hbig
  · obtain ⟨Ψ, O₁, hchart, ⟨w₀, hw₀, hΨ⟩, hdisj, hkill⟩ := hf.chart z hz hzP
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hchart.isOpen.mem_nhds hw₀)
    -- coordinates of the chart centred at the point
    let A₀ : ℂ →ᵃ[ℝ] ℂ := ((ε / 2) • LinearMap.id).toAffineMap +
      AffineMap.const ℝ ℂ (w₀ - (ε / 2) • squareCentre)
    have hA₀ : ∀ y, A₀ y = w₀ + (ε / 2) • (y - squareCentre) := fun y => by simp [A₀]; ring
    have hA₀det : 0 < LinearMap.det A₀.linear := by simp [A₀]; positivity
    have hA₀O : A₀ '' unitSquare ⊆ O₁ := by
      rintro _ ⟨y, hy, rfl⟩
      refine hball ?_
      rw [hA₀, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hε)]
      have h1 : |(y - squareCentre).re| ≤ 1 / 2 := abs_le.2
        ⟨by simp [squareCentre]; linarith [hy.1.1], by simp [squareCentre]; linarith [hy.1.2]⟩
      have h2 : |(y - squareCentre).im| ≤ 1 / 2 := abs_le.2
        ⟨by simp [squareCentre]; linarith [hy.2.1], by simp [squareCentre]; linarith [hy.2.2]⟩
      nlinarith [Complex.norm_le_abs_re_add_abs_im (y - squareCentre)]
    set g₀ : ℂ → S := Ψ ∘ A₀
    have hd₀ : IsEmbeddedDisc σ univ g₀ := (hchart.disc A₀ hA₀det hA₀O).mono (subset_univ _)
    have hg₀ : g₀ squareCentre = h z := by simp [g₀, hA₀, hΨ]
    have hco : squareCentre ∈ openUnitSquare := interior_unitSquare ▸ squareCentre_mem_interior
    obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.1 (inter_mem (isOpen_openUnitSquare.mem_nhds hco)
      (((continuousOn_disc hd₀).continuousAt (Filter.mem_of_superset
        (isOpen_openUnitSquare.mem_nhds hco) openUnitSquare_subset)).preimage_mem_nhds (hg₀ ▸ hO)))
    set m := squareCentre
    have hbox : centredBox m (3 * (δ / 8)) ⊆ openUnitSquare ∩ g₀ ⁻¹' O := by
      refine fun y hy => hδball ?_
      rw [Metric.mem_ball, dist_eq_norm]
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hy
      have h5 : |(y - m).re| ≤ 3 * (δ / 8) := abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
      have h6 : |(y - m).im| ≤ 3 * (δ / 8) := abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
      linarith [Complex.norm_le_abs_re_add_abs_im (y - m)]
    have hs : (0 : ℝ) < δ / 8 := by positivity
    have hsub : centredBox m (3 * (δ / 8)) ⊆ openUnitSquare := fun y hy => (hbox hy).1
    have hK : ∀ r : ℝ, 0 < r → centredBox m r ⊆ openUnitSquare →
        g₀ '' centredBox m r ∈ 𝓝 (h z) := fun r hr hr' => hg₀ ▸ Filter.mem_of_superset
        ((isOpen_image_disc hd₀ isOpen_interior (interior_subset.trans hr')).mem_nhds
          (mem_image_of_mem g₀ (mem_interior_centredBox hr))) (image_mono interior_subset)
    have hKV : centredBox m (δ / 8) ⊆ centredBox m (3 * (δ / 8)) :=
      centredBox_subset (by simp; linarith) (by simp; linarith)
    refine ⟨_, hK _ hs (hKV.trans hsub), _, hK _ (by linarith) hsub, image_mono hKV,
      image_subset_iff.2 fun y hy => (hbox hy).2, fun _ => hdisj.mono_left ?_,
      fun φ hφ hfix _ G G' hone _ hG' => ?_⟩
    · rw [image_comp]
      exact image_mono ((image_mono (hsub.trans openUnitSquare_subset)).trans hA₀O)
    refine eq_of_move_box (k := k) hC hd₀ hs hsub (fun A hA hAsub _ => ?_) hφ hfix G G' hG' hone
    exact hkill (A₀.comp A) (by rw [AffineMap.comp_linear, LinearMap.det_comp]; positivity)
      (by
        rw [AffineMap.coe_comp, image_comp]
        exact (image_mono ((hAsub.trans hsub).trans openUnitSquare_subset)).trans hA₀O)

end BordismPresentation.StringNets
