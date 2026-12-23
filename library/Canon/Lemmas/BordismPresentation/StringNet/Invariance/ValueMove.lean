import Canon.Lemmas.BordismPresentation.StringNet.Forest.Uniqueness
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Link
import Canon.Lemmas.BordismPresentation.StringNet.Value.Congr
import Canon.Lemmas.BordismPresentation.StringNet.Value.Split

/-!
# Small moves keep values

A motion of a small place of a disc in which the graph has at most one marker keeps the values of
the graph in the disc. Lines round the place cut the disc into the place, where the graph is a
forest, and sides on which the motion is the identity.

## Main results

* `BordismPresentation.StringNets.hasValue_mapData_of_small`: a small motion keeps values.
* `BordismPresentation.StringNets.isMoveInvariant_hasValue`: the set of values is invariant under
  small moves.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} {h : ℂ → S} {Q W : Set ℂ}

/-- An injective map that moves only points of `A` keeps every set around `A`. -/
theorem mem_iff_of_fix {φ : S → S} (hφ : Function.Injective φ) {A B : Set S}
    (hfix : ∀ x ∉ A, φ x = x) (hAB : A ⊆ B) (y : S) : φ y ∈ B ↔ y ∈ B := by
  by_cases hy : y ∈ A
  · refine ⟨fun _ => hAB hy, fun _ => hAB ?_⟩
    by_contra hn
    exact hn ((hφ (hfix _ hn)).symm ▸ hy)
  · rw [hfix y hy]

omit [PivotalCategoryB C] in
/-- A motion of the inside of a piece keeps the legs. -/
theorem HasLegs.mapData {φ : S → S} (hφ : Function.Injective φ) {G : GraphData C S}
    (hinj : InjOn h unitSquare) (hQ : IsPiece Q) (hfix : ∀ x ∉ h '' W, φ x = x)
    (hW : W ⊆ interior Q) {L : List (Leg C)} (H : HasLegs G h Q L) :
    HasLegs (StringNets.mapData φ G) h Q L := by
  have hout : ∀ z ∈ frontier Q, φ (h z) = h z := fun z hz => hfix _ fun ⟨w, hw, he⟩ =>
    hz.2 (hinj (hQ.subset (interior_subset (hW hw))) (hQ.subset (hQ.frontier_subset hz)) he ▸
      hW hw)
  refine ⟨H.mem_frontier, fun x hx => ?_, H.nodup, H.isCcw,
    fun z hz hs => H.exists_leg z hz ?_,
    fun z hz v hv => H.vertex_ne z hz v (hφ (hv.trans (hout z hz).symm))⟩
  · obtain ⟨e, τ, hτ, he, hc, hev⟩ := H.isLegAt x hx
    refine ⟨e, τ, hτ, ?_, hc, hev.mono fun t ht =>
      (mem_iff_of_fix hφ hfix (image_mono (hW.trans interior_subset)) _).trans ht⟩
    show φ (G.edge e τ) = h x.point
    rw [he, hout _ (H.mem_frontier x hx)]
  · rw [support_mapData] at hs
    obtain ⟨y, hy, hye⟩ := hs
    rwa [← hφ (hye.trans (hout z hz).symm)]

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' P : Set S}
  {φ : S ≃ₜ S} {R : Set ℂ} {z : ℂ} {r₁ r₂ : ℝ}

/-- **A small motion keeps values.** The motion moves points over `W` alone, `W` lies below the
lines with normals `ns` at distance `r₁` from `z`, and the part of the piece below those at
distance `r₂` lies in `R`, which has at most one vertex and no whole edge of the graph. -/
theorem hasValue_mapData_of_small (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (hφ : IsSurfaceAut σ φ) (hfix : ∀ x ∉ h '' W, φ x = x)
    (hne : W.Nonempty) (hr : r₁ < r₂)
    (hone : ∀ v w, G.vertex v ∈ h '' R → G.vertex w ∈ h '' R → v = w)
    (hwhole : ∀ e, ¬ G.edge e '' Icc 0 1 ⊆ h '' R) (ns : List ℂ)
    (hns : ∀ n ∈ ns, n ≠ 0 ∧ ∀ w ∈ W, (conj n * w).re < (conj n * z).re + r₁)
    (hQ : IsPiece Q) (hW : W ⊆ interior Q)
    (hR : ∀ w ∈ Q, (∀ n ∈ ns, (conj n * w).re < (conj n * z).re + r₂) → w ∈ R)
    {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData h Q L c) :
    HasValue (mapData φ G.toGraphData) h Q L c := by
  induction ns generalizing Q L with
  | nil =>
    have hQR : h '' Q ⊆ h '' R := image_mono fun w hw => hR w hw (by simp)
    let G' : ColouredGraph C σ (φ '' U') := mapGraph hφ (mapsTo_image φ U') G
    have H' : HasLegs G'.toGraphData h Q L :=
      HasLegs.mapData φ.injective hd.injOn hQ hfix hW (hasLegs_of_hasValue G hd hv hQ)
    have hi := hne.mono hW
    obtain ⟨L', c', hv'⟩ := exists_hasValue G' hd hQ (isTransverse_of_hasLegs G' hd hQ hi H')
    obtain ⟨a, ht⟩ := exists_turned ((hasLegs_of_hasValue G' hd hv' hQ).isRotated G' hi H') c'
    have ha := ht.hasValue hv'
    rwa [hasValue_mapData_forest_unique hC G hd hQ hφ
      (fun x hx => hfix x fun h' => hx (image_mono hW h'))
      (fun v w hv hw => hone v w (hQR hv) (hQR hw)) (fun e he => hwhole e (he.trans hQR)) hv ha]
  | cons n ns ih =>
    obtain ⟨⟨hn, hWn⟩, hns'⟩ := List.forall_mem_cons.1 hns
    by_cases hall : ∀ w ∈ Q, (conj n * w).re < (conj n * z).re + r₂
    · exact ih hns' hQ hW (fun w hw hw' => hR w hw (List.forall_mem_cons.2 ⟨hall w hw, hw'⟩)) hv
    push Not at hall
    obtain ⟨w₀, hw₀, hge⟩ := hall
    obtain ⟨B, hB, hsplit⟩ := exists_split hC G hd hQ hv
    obtain ⟨b, hb, hbB⟩ := ((Ioo_infinite (add_lt_add_right hr (conj n * z).re)).sdiff
      (hB.image fun w => (conj n * w).re)).nonempty
    obtain ⟨m, hm⟩ := hne
    obtain ⟨p, hp, hpb, -⟩ := exists_mem_interior_line (n' := 0) (b' := 0) hQ (hW hm) hw₀
      ((hWn m hm).trans hb.1) (hb.2.trans_le hge) (by simp) (by simp)
    obtain ⟨V, X, V', a₁, a₂, hc, h₁, h₂, ht⟩ :=
      hsplit n b hn ⟨p, hp, hpb⟩ fun w hw e => hbB ⟨w, hw, e⟩
    have h₁' := ih hns' (hQ.inter_lowerSide n b) (fun w hw => by
      rw [interior_inter, interior_lowerSide hn]
      exact ⟨hW hw, (hWn w hw).trans hb.1⟩)
      (fun w hw hw' => hR w hw.1 (List.forall_mem_cons.2 ⟨hw.2.trans_lt hb.2, hw'⟩)) h₁
    have heq : EqOn (φ ∘ h) h (Q ∩ upperSide n b) := fun w hw => hfix _ fun ⟨u, hu, he⟩ => by
      obtain rfl := hd.injOn (hQ.subset (interior_subset (hW hu))) (hQ.subset hw.1) he
      have h1 : b ≤ (conj n * u).re := hw.2
      exact (((hWn u hu).trans hb.1).trans_le h1).false
    exact ht.hasValue (hc.hasValue_glue h₁'
      (hasValue_congr_map (HasValue.mapData φ.injective h₂) (hQ.inter_upperSide n b) heq))

/-- **Small moves keep the set of values in a disc.** -/
theorem isMoveInvariant_hasValue (hC : IsUnitCentral C) (hd : IsEmbeddedDisc σ univ h)
    (hP : P.Finite) :
    IsMoveInvariant σ P h (fun G : ColouredGraph C σ Pᶜ =>
      {x : Σ L : List (Leg C), (𝟙_ C ⟶ legsObj L) |
        HasValue G.toGraphData h unitSquare x.1 x.2}) := by
  intro z hz O hO
  set O₀ := interior O \ (P \ {h z}) with hO₀
  have hO₀o : IsOpen O₀ := isOpen_interior.sdiff (hP.sdiff).isClosed
  have hzO₀ : h z ∈ O₀ := ⟨mem_interior_iff_mem_nhds.2 hO, fun hc => hc.2 rfl⟩
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhdsWithin_iff.1 (continuousOn_disc hd z hz (hO₀o.mem_nhds hzO₀))
  set far : ℝ → Set S := fun r => h '' (unitSquare ∩ {w | r ≤ boxDist z w})
  have hfar : ∀ r, IsClosed (far r) := fun r =>
    ((isCompact_unitSquare.inter_right
      (isClosed_le continuous_const (isTameFun_boxDist z).continuous)).image_of_continuousOn
        ((continuousOn_disc hd).mono inter_subset_left)).isClosed
  have hr : δ / 6 < δ / 3 := by linarith
  have hK : O₀ \ far (δ / 6) ∈ 𝓝 (h z) := by
    refine (hO₀o.sdiff (hfar _)).mem_nhds ⟨hzO₀, ?_⟩
    rintro ⟨w, ⟨hw, hwd⟩, hwz⟩
    rw [mem_ofPred_eq, hd.injOn hw hz hwz] at hwd
    simp only [boxDist, sub_self, abs_zero, max_self] at hwd
    linarith
  have hKV : O₀ \ far (δ / 6) ⊆ O₀ \ far (δ / 3) := sdiff_subset_sdiff_right
    (image_mono fun w hw => ⟨hw.1, hr.le.trans hw.2⟩)
  refine ⟨_, hK, _, Filter.mem_of_superset hK hKV, hKV,
    sdiff_subset.trans (sdiff_subset.trans interior_subset), fun hzP => ?_, ?_⟩
  · exact disjoint_left.2 fun x hx hxP => hx.1.2 ⟨hxP, fun e => hzP (e ▸ hxP)⟩
  intro φ hφ hfixK hfixD G G' hsub _ hG'
  set V := O₀ \ far (δ / 3)
  let W : Set ℂ := openUnitSquare ∩ {w | boxDist z w < δ / 6}
  let R : Set ℂ := unitSquare ∩ {w | boxDist z w < δ / 3}
  have hWR : W ⊆ R := fun w hw => ⟨openUnitSquare_subset hw.1, hw.2.trans hr⟩
  have hRV : h '' R ⊆ V := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨hball ⟨Metric.mem_ball.2 ((dist_le_two_mul_boxDist z w).trans_lt ?_), hw.1⟩, ?_⟩
    · have h1 : boxDist z w < δ / 3 := hw.2
      linarith
    · rintro ⟨u, ⟨hu, hud⟩, hue⟩
      rw [mem_ofPred_eq, hd.injOn hu hw.1 hue] at hud
      exact hud.not_gt hw.2
  have hfix : ∀ x ∉ h '' W, φ x = x := by
    intro x hx
    by_cases hxD : x ∈ h '' openUnitSquare
    · obtain ⟨w, hw, rfl⟩ := hxD
      exact hfixK _ fun hmem => hmem.2 ⟨w, ⟨openUnitSquare_subset hw,
        (not_lt.1 fun hlt => hx ⟨w, ⟨hw, hlt⟩, rfl⟩ : δ / 6 ≤ boxDist z w)⟩, rfl⟩
    · exact hfixD x hxD
  have hfix' : ∀ x ∉ h '' W, φ.symm x = x := fun x hx =>
    φ.symm_apply_eq.2 (hfix x hx).symm
  have hne : W.Nonempty := by
    obtain ⟨w, hw, hwd⟩ := Metric.mem_closure_iff.1
      (show z ∈ closure openUnitSquare by
        rw [← interior_unitSquare,
          isPiece_unitSquare.convex.closure_interior_eq_closure_of_nonempty_interior
            ⟨_, squareCentre_mem_interior⟩]
        exact subset_closure hz) (δ / 6) (by linarith)
    exact ⟨w, hw, (boxDist_le_dist z w).trans_lt (by rwa [dist_comm])⟩
  have key : ∀ (H : ColouredGraph C σ Pᶜ) (ψ : S ≃ₜ S), IsSurfaceAut σ ψ →
      (∀ x ∉ h '' W, ψ x = x) → (markers H.toGraphData ∩ V).Subsingleton →
      ∀ (L : List (Leg C)) (c : 𝟙_ C ⟶ legsObj L), HasValue H.toGraphData h unitSquare L c →
        HasValue (mapData ψ H.toGraphData) h unitSquare L c := by
    intro H ψ hψ hψfix hH L c hv
    refine hasValue_mapData_of_small (R := R) (z := z) hC H hd hψ hψfix hne hr
      (fun v w hv hw => H.vertex_injective
        (hH ⟨.inl (mem_range_self v), hRV hv⟩ ⟨.inl (mem_range_self w), hRV hw⟩))
      (fun e he => ?_) [1, -1, Complex.I, -Complex.I] (fun n hn => ?_) isPiece_unitSquare
      (fun w hw => interior_unitSquare ▸ hw.1) (fun w hw hlt => ⟨hw, ?_⟩) hv
    · have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
      refine (H.edge_mem e _ hhalf).2 ⟨H.source e, ?_⟩
      rw [← H.edge_zero e]
      exact hH ⟨.inl ⟨_, (H.edge_zero e).symm⟩, hRV (he ⟨0, by simp, rfl⟩)⟩
        ⟨.inr ⟨e, rfl⟩, hRV (he ⟨_, Ioo_subset_Icc_self hhalf, rfl⟩)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      refine ⟨by rcases hn with rfl | rfl | rfl | rfl <;> simp, fun w hw => ?_⟩
      have h1 : boxDist z w < δ / 6 := hw.2
      rw [boxDist, max_lt_iff, abs_lt, abs_lt] at h1
      rcases hn with rfl | rfl | rfl | rfl <;> simp <;> linarith
    · simp at hlt
      simp only [mem_ofPred_eq, boxDist, max_lt_iff, abs_lt]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  ext ⟨L, c⟩
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · show HasValue G'.toGraphData h unitSquare L c
    rw [hG']
    exact key G φ hφ hfix hsub L c hv
  · show HasValue G.toGraphData h unitSquare L c
    have hsub' : (markers G'.toGraphData ∩ V).Subsingleton := by
      rw [hG', markers_mapData]
      rintro _ ⟨⟨x, hx, rfl⟩, hxV⟩ _ ⟨⟨y, hy, rfl⟩, hyV⟩
      have hV := mem_iff_of_fix φ.injective hfix ((image_mono hWR).trans hRV)
      rw [hsub ⟨hx, (hV x).1 hxV⟩ ⟨hy, (hV y).1 hyV⟩]
    have hk := key G' φ.symm hφ.symm hfix' hsub' L c hv
    rw [hG'] at hk
    have e : mapData φ.symm (mapData φ G.toGraphData) = G.toGraphData := by
      simp [mapData, Function.comp_def]
    rwa [e] at hk

end BordismPresentation.StringNets
