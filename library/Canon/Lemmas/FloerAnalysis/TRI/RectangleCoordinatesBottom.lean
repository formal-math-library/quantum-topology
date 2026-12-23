/-
Static coordinates along a rectangle, prescribed at the lower end.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCoordinates

/-!
# Coordinates prescribed at the lower end

The map `(s, t) ↦ (s, h - t)` exchanges the two ends, the two punctures and the edges below and
above them, so frames prescribed at the upper end give frames prescribed at the lower one.

## Main results

* `FloerAnalysis.IsRectangleFrame.reflect`: a frame read with the time reversed about `h / 2`.
* `FloerAnalysis.exists_rectangleFrame_bottom`: a frame prescribed at the lower end.
* `FloerAnalysis.IsRectangleData.exists_coordinates_bottom`: coordinates prescribed there.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FloerAnalysis

variable {h : ℝ}

/-- The reflection about `h / 2` of a point of the rectangle lies there. -/
theorem reflect_mem_rectangleStrip {p : ℝ × ℝ} (hp : p ∈ rectangleStrip h) :
    ((p.1, h - p.2) : ℝ × ℝ) ∈ rectangleStrip h := by
  refine ⟨⟨hp.1.1, mem_univ _⟩, fun he => hp.2 ?_⟩
  simp only [mem_insert_iff, mem_singleton_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    at he ⊢
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h1, by linarith⟩
  · exact Or.inl ⟨h1, by linarith⟩

variable {d : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {N : ℝ × ℝ → V →L[ℝ] V} {Px Py Pz Pv : V →L[ℝ] V} {Wa Wb Wc Wd : Submodule ℝ V}
  {κ : ℝ × ℝ → ℝ} {R : ℝ}

/-- A frame read with the time reversed about `h / 2`. -/
theorem IsRectangleFrame.reflect (hh : 0 < h) {δ ε : ℝ} {Ω : Set (ℝ × ℝ)}
    {Λ : ℝ × ℝ → V →L[ℝ] (Fin d → ℂ)}
    (H : IsRectangleFrame h N Px Py Pz Pv Wa Wb Wc Wd κ R δ ε Ω Λ) :
    IsRectangleFrame h (fun p => N (p.1, h - p.2)) Pv Pz Py Px Wa Wd Wc Wb
      (fun p => 1 - κ (p.1, -p.2)) (R + h) δ ε ((fun p : ℝ × ℝ => (p.1, h - p.2)) ⁻¹' Ω)
      (fun p => Λ (p.1, h - p.2)) := by
  have e₁ : ∀ p : ℝ × ℝ, (((p.1, -p.2) : ℝ × ℝ) + (0, h)) = (p.1, h - p.2) := fun p => by
    ext <;> simp; ring
  have e₂ : ∀ p : ℝ × ℝ, (((p + (0, h)).1, h - (p + (0, h)).2) : ℝ × ℝ) = (p.1, -p.2) :=
    fun p => by ext <;> simp
  exact
  { delta_pos := H.delta_pos
    eps_pos := H.eps_pos
    isOpen := H.isOpen.preimage (by fun_prop)
    subset_domain := fun p hp => H.subset_domain (reflect_mem_rectangleStrip hp)
    mem_of_far := fun p hp => H.mem_of_far (p.1, h - p.2) (lt_abs.2 ((lt_abs.1 hp).symm.imp
      (fun e => show R < h - p.2 by linarith) fun e => show R < -(h - p.2) by linarith))
    contDiffOn := H.contDiffOn.comp
      (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contDiffOn fun _ hp => hp
    injective := fun p hp => H.injective _ (reflect_mem_rectangleStrip hp)
    static_pos := fun s t t' ht ht' => H.static_neg s (h - t) (h - t') (by linarith) (by linarith)
    static_neg := fun s t t' ht ht' => H.static_pos s (h - t) (h - t') (by linarith) (by linarith)
    injective_pos := fun s hs t ht => H.injective_neg s hs (h - t) (by linarith)
    injective_neg := fun s hs t ht => H.injective_pos s hs (h - t) (by linarith)
    injective_first := fun p hp v hv h' => H.injective_second (p.1, -p.2)
      (by rwa [norm_reflect]) v hv (by rwa [e₁])
    injective_second := fun p hp v hv h' => H.injective_first (p.1, -p.2)
      (by rwa [norm_reflect]) v hv (by rwa [e₂] at h')
    static_first := fun p q hp hq he => by
      show Λ (p.1, h - p.2) = Λ (q.1, h - q.2)
      rw [← e₁ p, ← e₁ q]
      exact H.static_second _ _ (by rwa [norm_reflect]) (by rwa [norm_reflect])
        (sub_right_injective he)
    static_second := fun p q hp hq he => by
      show Λ ((p + (0, h)).1, h - (p + (0, h)).2) = Λ ((q + (0, h)).1, h - (q + (0, h)).2)
      rw [e₂, e₂]
      exact H.static_first _ _ (by rwa [norm_reflect]) (by rwa [norm_reflect])
        (sub_right_injective he)
    mapsTo_one := fun t => H.mapsTo_one (h - t)
    mapsTo_lower := fun t ht => H.mapsTo_upper (h - t) (by linarith)
    mapsTo_middle := fun t ht ht' => H.mapsTo_middle (h - t) (by linarith) (by linarith)
    mapsTo_upper := fun t ht => H.mapsTo_lower (h - t) (by linarith) }

variable [FiniteDimensional ℝ V]

/-- **A frame along a rectangle, prescribed at the lower end**: it is `L` below `-(R + 2 h + 1)`,
and the subspaces below the punctures contain the fixed copies of `ℝ^d`. -/
theorem exists_rectangleFrame_bottom (hh : 0 < h) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hOsub : triangleStrip ⊆ O) (hκ : ContDiffOn ℝ ∞ κ O) (hlow : ∀ t < (0 : ℝ), κ (0, t) = 1)
    (hup : ∀ t > (0 : ℝ), κ (0, t) = 0) (hN : ContDiffOn ℝ ∞ N strip)
    (hid : ∀ p ∈ strip, ∀ v, N p (N p v) = N p v) (hR : h + 1 ≤ R) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (hrh : r ≤ h / 4) (hpos : ∀ p ∈ strip, R ≤ p.2 → N p = Pv)
    (hneg : ∀ p ∈ strip, p.2 ≤ -R → N p = Px) (hfirst : ∀ p ∈ strip, ‖p‖ < r → N p = Py)
    (hsecond : ∀ p ∈ strip, ‖p‖ < r → N (p + (0, h)) = Pz)
    (hWa : ∀ t, MapsTo (N (1, t)) Wa Wa) (hWb : ∀ t ≤ 0, MapsTo (N (0, t)) Wb Wb)
    (hWc : ∀ t : ℝ, 0 ≤ t → t ≤ h → MapsTo (N (0, t)) Wc Wc)
    (hWd : ∀ t : ℝ, h ≤ t → MapsTo (N (0, t)) Wd Wd)
    {L : ℝ → V →L[ℝ] (Fin d → ℂ)} (hL : ContDiff ℝ ∞ L)
    (hLinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, Px v = v → L s v = 0 → v = 0)
    (hLa : MapsTo (L 1) Wa (CR.realSubspace d)) (hLb : MapsTo (L 0) Wb (CR.realSubspace d))
    {jy : (Fin d → ℝ) →ₗ[ℝ] V} (hjy : Function.Injective jy)
    (hjyb : ∀ a, jy a ∈ Wb ∧ Py (jy a) = jy a) (hbc : ∀ v ∈ Wb, v ∈ Wc → Py v = v → v = 0)
    {jz : (Fin d → ℝ) →ₗ[ℝ] V} (hjz : Function.Injective jz)
    (hjzc : ∀ a, jz a ∈ Wc ∧ Pz (jz a) = jz a) (hcd : ∀ v ∈ Wc, v ∈ Wd → Pz v = v → v = 0) :
    ∃ (Λ : ℝ × ℝ → V →L[ℝ] (Fin d → ℂ)) (Ω : Set (ℝ × ℝ)) (δ ε : ℝ), ε ≤ r ∧
      IsRectangleFrame h N Px Py Pz Pv Wa Wb Wc Wd κ (R + h + h) δ ε Ω Λ ∧
      ∀ s t : ℝ, t ≤ -(R + h + h + 1) → Λ (s, t) = (L s).comp Px := by
  have hm : MapsTo (fun p : ℝ × ℝ => (p.1, h - p.2)) strip strip := fun p hp => ⟨hp.1, mem_univ _⟩
  have hr' : MapsTo (fun p : ℝ × ℝ => (p.1, -p.2)) strip strip := fun p hp => ⟨hp.1, mem_univ _⟩
  have hneg' : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, -p.2) := contDiff_fst.prodMk contDiff_snd.neg
  obtain ⟨Λ, Ω, δ, ε, hεr, hΛ, htop⟩ := exists_rectangleFrame
    (O := (fun p : ℝ × ℝ => (p.1, -p.2)) ⁻¹' O) (κ := fun p => 1 - κ (p.1, -p.2))
    (N := fun p => N (p.1, h - p.2)) (Px := Pv) (Py := Pz) (Pz := Py) (Pv := Px)
    (R := R + h) (Wb := Wd) (Wc := Wc) (Wd := Wb) hh (hO.preimage hneg'.continuous)
    (fun p hp => hOsub (reflect_mem_triangleStrip hp))
    (contDiffOn_const.sub (hκ.comp hneg'.contDiffOn fun _ hp => hp))
    (fun t ht => by simp [hup (-t) (neg_pos.2 ht)])
    (fun t ht => by simp [hlow (-t) (neg_lt_zero.2 ht)])
    (hN.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contDiffOn hm)
    (fun p hp => hid _ (hm hp)) (by linarith) hr hr1 hrh
    (fun p hp hpR => hneg _ (hm hp) (show h - p.2 ≤ -R by linarith))
    (fun p hp hpR => hpos _ (hm hp) (show R ≤ h - p.2 by linarith))
    (fun p hp hpn => by
      rw [show ((p.1, h - p.2) : ℝ × ℝ) = (p.1, -p.2) + (0, h) by ext <;> simp; ring]
      exact hsecond _ (hr' hp) (by rwa [norm_reflect]))
    (fun p hp hpn => by
      refine (congrArg N ?_).trans (hfirst _ (hr' hp) (by rwa [norm_reflect]))
      ext <;> simp)
    (fun t => hWa (h - t)) (fun t ht => hWd (h - t) (by linarith))
    (fun t ht ht' => hWc (h - t) (by linarith) (by linarith))
    (fun t ht => hWb (h - t) (by linarith)) hL hLinj hLa hLb hjz hjzc
    (fun v hd hc => hcd v hc hd) hjy hjyb fun v hc hb => hbc v hb hc
  have H := hΛ.reflect hh
  simp only [sub_sub_cancel, neg_neg] at H
  exact ⟨_, _, δ, ε, hεr, H, fun s t ht => htop s (h - t) (by linarith)⟩

namespace IsRectangleData

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {T : Fin 4 → Set X} {vert : Fin 4 → X} {g : ℝ × ℝ → X}
  {e : Fin 4 → OpenPartialHomeomorph X (Fin d → ℂ)}
  {S : Fin 4 → Fin 4 → Submodule ℝ (Fin d → ℂ)}
include S

/-- **Coordinates exist, prescribed at the lower end**: there they are `A`, which carries the two
subspaces to the real vectors, followed by the chart. -/
theorem exists_coordinates_bottom (H : IsRectangleData h T vert g e S)
    {A : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : ContDiff ℝ ∞ A)
    (hAinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (A s))
    (hA₁ : MapsTo (A 1) (S 0 0) (realVectors d)) (hA₀ : MapsTo (A 0) (S 0 1) (realVectors d)) :
    ∃ Ω κ Γ F O R δ ε, IsRectangleCoordinates h T g e Ω κ Γ F O R δ ε ∧
      ∀ p : ℝ × ℝ, p.2 ≤ -R → Γ 0 p = A p.1 := by
  have hh := H.height_pos
  obtain ⟨ι, _, c, w, C, R, ε, ha⟩ := exists_rectangleAtlas hh H.continuousOn H.map_zero
    H.map_height H.mem_edge H.tendsto_bottom H.tendsto_top H.flattened H.smooth_charts
    H.mem_source (S := S) H.chart_edge
  obtain ⟨U, κ₂, hU, hUs, hκ₂, hκe⟩ := exists_extension_cornerCoord
  set κ : ℝ × ℝ → ℝ := fun p => (κ₂ p).1
  have hκ : ∀ p ∈ triangleStrip, κ p = (cornerCoord p).1 := fun p hp => congrArg Prod.fst (hκe hp)
  have hside : ∀ t : ℝ, t ≠ 0 → ((0, t) : ℝ × ℝ) ∈ triangleStrip := fun t ht =>
    ⟨⟨by simp, mem_univ _⟩, by simpa [Prod.ext_iff] using ht⟩
  have hcl := fun a (p : ℝ × ℝ) (hp : p ∈ rectangleClosedEdge h a) => H.mem_closedEdge a hp
  have hwt := fun {k a : Fin 4} (hka : a ∈ rectangleVertexEdges k) =>
    ha.exists_weight_ne_zero hh hka
  obtain ⟨jy, hjy, hjyb⟩ := H.exists_puncture_copy (k := 1) (a := 1) (by decide) w
  obtain ⟨jz, hjz, hjzc⟩ := H.exists_puncture_copy (k := 2) (a := 2) (by decide) w
  set R₀ := max R (h + 1)
  have hR₀ : R ≤ R₀ := le_max_left _ _
  have hend : ∀ {a}, a ∈ rectangleVertexEdges 0 → ∀ η ∈ rectangleEdgeSubspace h w
      (fun a => Sum.elim (fun _ => CR.realSubspace d) fun k => S k a) a,
        η (Sum.inr 0) ∈ S 0 a := fun hne η hη =>
    mem_rectangleEdgeSubspace.1 hη _ (hwt hne)
  obtain ⟨Λ, Ω, δ, εΛ, -, hΛ, hbot⟩ := exists_rectangleFrame_bottom (κ := κ) (R := R₀) hh hU hUs
    hκ₂.fst (fun t ht => by rw [hκ _ (hside t ht.ne)]; exact cornerCoord_fst_lower ht)
    (fun t ht => by rw [hκ _ (hside t ht.ne')]; exact cornerCoord_fst_upper ht)
    (N := GLUA.tangentProjector (Sum.elim c e) w g)
    (ha.contDiffOn_tangentProjector H.contMDiffOn)
    (fun p hp v => GLUA.tangentProjector_idem ha.smooth_charts ha.tsupport_subset ha.graph_mem
      ha.sum_eq_one hp v) (le_max_right _ _) ha.eps_pos (ha.eps_le.trans (by norm_num))
    ha.eps_le_height
    (fun p hp hR => ha.tangentProjector_eq (k := 3) hp (show R ≤ p.2 by linarith))
    (fun p hp hR => ha.tangentProjector_eq (k := 0) hp (show p.2 ≤ -R by linarith))
    (fun p hp hn => ha.tangentProjector_eq (k := 1) hp (mem_closedBall_zero_iff.2 hn.le))
    (fun p hp hn => ha.tangentProjector_eq (k := 2) ⟨by simpa using hp.1, mem_univ _⟩
      (show dist (p + (0, h)) (0, h) ≤ ε by simpa [dist_eq_norm] using hn.le))
    (fun t => ha.mapsTo_edgeSubspace hcl 0 (by simp [rectangleClosedEdge]))
    (fun t ht => ha.mapsTo_edgeSubspace hcl 1 (by simp [rectangleClosedEdge, ht]))
    (fun t ht ht' => ha.mapsTo_edgeSubspace hcl 2 (by simp [rectangleClosedEdge, ht, ht']))
    (fun t ht => ha.mapsTo_edgeSubspace hcl 3 (by simp [rectangleClosedEdge, ht]))
    (L := fun s => (A s).comp (ContinuousLinearMap.proj (Sum.inr 0)))
    (hA.clm_comp contDiff_const)
    (fun s hs v hv h0 => (eq_rectangleComponent hv).trans (by
      rw [show v (Sum.inr 0) = 0 from (map_eq_zero_iff _ (hAinj s hs)).1 h0, _root_.map_zero]))
    (fun η hη => hA₁ (hend (by decide) η hη))
    (fun η hη => hA₀ (hend (by decide) η hη)) hjy hjyb
    (fun v hb hc hv => puncture_eq_zero H.disjoint_first (hwt (by decide)) (hwt (by decide))
      v hb hc hv) hjz hjzc
    (fun v hc hd hv => puncture_eq_zero H.disjoint_second (hwt (by decide)) (hwt (by decide))
      v hc hd hv)
  have hR' : R ≤ R₀ + h + h := by linarith
  have ha' : IsRectangleAtlas h T g (Sum.elim c e) w C
      (fun a => Sum.elim (fun _ => CR.realSubspace d) fun k => S k a) (R₀ + h + h) ε :=
    { ha with
      one_le_time := ha.one_le_time.trans hR'
      height_lt_time := ha.height_lt_time.trans_le hR'
      region := fun k p hp => ha.region k p (by
        fin_cases k
        exacts [le_trans (show p.2 ≤ -(R₀ + h + h) from hp) (by linarith),
          show p ∈ closedBall 0 ε from hp, show p ∈ closedBall (0, h) ε from hp,
          hR'.trans (show R₀ + h + h ≤ p.2 from hp)]) }
  obtain ⟨F, O, hF⟩ := ha'.exists_coordinates_of_frame hh
    (fun k a hne => H.le_finrank k a hne) hκ hΛ
  refine ⟨Ω, κ, _, F, O, _, δ, _, hF, fun p hp => ?_⟩
  refine ContinuousLinearMap.ext fun u => ?_
  show Λ (p.1, p.2) (rectangleComponent 0 u) = _
  rw [hbot p.1 p.2 hp]
  simp [rectangleProjection, rectangleComponent]

end IsRectangleData

end FloerAnalysis
