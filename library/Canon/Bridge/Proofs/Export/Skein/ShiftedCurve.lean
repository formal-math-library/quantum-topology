/-
The colour of one curve, read off any curve in normal position that shifts it.
-/
import Canon.Bridge.Proofs.Export.Skein.NormalArc
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Homotopic.Shadows

/-!
# The colour of a curve from a shift in normal position

A path between boundary sides, prolonged by tails that run along the sides to their head
vertices, has the cusp pairs of the prolonged arc.  So when the prolonged arc is homotopic to an
arc and the path is in normal position, its numbers of points on the edges are those of the
colour of that arc.  A loop in normal position homotopic to a loop counts in the same way.

## Main results

* `Export.endCusps_eq_arcCusps_of_tails`
* `Export.corner_eq_of_isNormalArc`, `Export.corner_eq_of_isNormalLoop`
-/

noncomputable section

open Set Filter Topology

namespace Export

open Canon Canon.IdealTriangulation Canon.Skein Canon.MarkedSurface

variable {S : Canon.MarkedSurface} {T : Canon.IdealTriangulation S}

/-- The time `r` from the start or from the finish. -/
def tailTime (e : Bool) (r : ℝ) : ℝ := bif e then 1 - r else r

variable (T) in
/-- Both ends of the arc run along boundary sides to their head vertices. -/
def HasHeadTails (y : ℝ → S.carrier) : Prop :=
  ∀ e : Bool, ∃ s : Fin T.numFaces × Fin 3, (T.edge (T.side s.1 s.2)).IsBoundary ∧
    (∀ r ∈ Ioc (0 : ℝ) (1 / 3), y (tailTime e r) ∈ (T.edge (T.side s.1 s.2)).inner) ∧
    T.IsTail (fun r => y (tailTime e r)) (𝓝[>] 0) s (s.2 + 1)

variable [TopologicalSpace (FreeGroup (Fin T.numEdges))]
  [DiscreteTopology (FreeGroup (Fin T.numEdges))] {y : ℝ → S.carrier}

/-- The cusps of a lift of an arc with tails follow the sides of the tails. -/
lemma exists_sides_of_liftJoins (ht : HasHeadTails T y) {Γ : ℝ → T.CrossingSpace T.freeSheets}
    {a a' : T.Cusp T.freeSheets} (hΓ : T.LiftJoins T.freeSheets y Γ a a') :
    ∃ s t : Fin T.numFaces × Fin 3,
      (T.edge (T.side s.1 s.2)).IsBoundary ∧ (T.edge (T.side t.1 t.2)).IsBoundary ∧
      y (1 / 3) ∈ (T.edge (T.side s.1 s.2)).inner ∧
      y (2 / 3) ∈ (T.edge (T.side t.1 t.2)).inner ∧
      a = T.cuspMk T.freeSheets s.1 (s.2 + 1)
        (T.sheet T.freeSheets (.inr (T.side s.1 s.2)) (Γ (1 / 3))) ∧
      a' = T.cuspMk T.freeSheets t.1 (t.2 + 1)
        (T.sheet T.freeSheets (.inr (T.side t.1 t.2)) (Γ (2 / 3))) := by
  have hside : ∀ (e : Bool) {a : T.Cusp T.freeSheets},
      (∀ᶠ r in 𝓝[>] (0 : ℝ), T.HasCusp T.freeSheets (Γ (tailTime e r)) a) →
      ∃ s : Fin T.numFaces × Fin 3, (T.edge (T.side s.1 s.2)).IsBoundary ∧
        y (tailTime e (1 / 3)) ∈ (T.edge (T.side s.1 s.2)).inner ∧
        a = T.cuspMk T.freeSheets s.1 (s.2 + 1) (T.sheet T.freeSheets (.inr (T.side s.1 s.2))
          (Γ (tailTime e (1 / 3)))) := by
    intro e a ha
    obtain ⟨s, hs, hmem, htail⟩ := ht e
    refine ⟨s, hs, hmem _ (right_mem_Ioc.2 (by norm_num)), ?_⟩
    have hρ : MapsTo (tailTime e) (Ioc 0 (1 / 3)) (Ioo 0 1) := fun r hr => by
      cases e <;> simp [tailTime] <;> constructor <;> linarith [hr.1, hr.2]
    have hρc : Continuous (tailTime e) := by
      unfold tailTime
      cases e <;> simp only [cond_true, cond_false] <;> fun_prop
    have hev := htail.eventually_hasCusp (w := T.freeSheets) (G := fun r => Γ (tailTime e r))
      (a := T.sheet T.freeSheets (.inr (T.side s.1 s.2)) (Γ (tailTime e (1 / 3)))) (by
        filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num)] with r hr
        refine ⟨hΓ.2.1 _ (hρ hr), ?_⟩
        rw [show T.freeSheets s.1 s.2
            (T.sheet T.freeSheets (.inr (T.side s.1 s.2)) (Γ (tailTime e (1 / 3)))) =
          T.sheet T.freeSheets (.inr (T.side s.1 s.2)) (Γ (tailTime e (1 / 3))) by
            simp [freeSheets, T.sideWeight_of_isBoundary hs]]
        refine T.sheet_eq_of_isPreconnected T.freeSheets (c := Sum.inr (T.side s.1 s.2))
          isPreconnected_Ioc (g := fun r => Γ (tailTime e r))
          (hΓ.1.comp hρc.continuousOn hρ) (fun x hx => Or.inl ?_) hr
          (right_mem_Ioc.2 (by norm_num))
        rw [hΓ.2.1 _ (hρ hx)]
        exact hmem x hx)
    obtain ⟨r, hr, hr'⟩ := (ha.and hev).exists
    exact cusp_unique hr hr'
  obtain ⟨s, hs, hs₀, rfl⟩ := hside false hΓ.2.2.1
  obtain ⟨t, ht, ht₁, rfl⟩ := hside true (a := a') (by
    have hlim : Tendsto (fun r : ℝ => 1 - r) (𝓝[>] 0) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono
        fun r (hr : 0 < r) => mem_Iio.2 (by linarith)⟩
      exact (Continuous.tendsto' (by fun_prop) 0 1 (by simp)).mono_left nhdsWithin_le_nhds
    exact hlim.eventually hΓ.2.2.2)
  have h23 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  simp only [tailTime, cond_true, cond_false, h23] at hs₀ ht₁ ⊢
  exact ⟨s, t, hs, ht, hs₀, ht₁, rfl, rfl⟩

/-- **The middle third of an arc with tails has the cusp pairs of the arc.** -/
theorem endCusps_eq_arcCusps_of_tails (hc : ContinuousOn y (Icc 0 1)) (h₀ : y 0 ∈ S.marked)
    (h₁ : y 1 ∈ S.marked) (hn : ∀ u ∈ Ioo (0 : ℝ) 1, y u ∉ S.marked) (ht : HasHeadTails T y) :
    T.endCusps (fun v => y ((v + 1) / 3)) = T.arcCusps y := by
  have hI : MapsTo (fun v : ℝ => (v + 1) / 3) (Icc 0 1) (Icc (1 / 3) (2 / 3)) :=
    fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hI' : Icc (1 / 3 : ℝ) (2 / 3) ⊆ Ioo 0 1 := Icc_subset_Ioo (by norm_num) (by norm_num)
  ext z
  constructor
  · rintro ⟨G, s, t, hG, hp, hs, htb, hs₀, ht₁, rfl⟩
    have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    obtain ⟨Γ, c, c', hΓ, hΓh⟩ := exists_liftJoins_of_continuousOn (T := T) (w := T.freeSheets)
      hc h₀ h₁ hn (e := G (1 / 2)) (s₀ := ((1 / 2 : ℝ) + 1) / 3) (by norm_num) (hp _ hhalf)
    have hΓG : EqOn (fun v => Γ ((v + 1) / 3)) G (Icc 0 1) := by
      refine (T.isCoveringMap_crossingProj T.freeSheets).eqOn_of_comp_eqOn isPreconnected_Icc
        (hΓ.1.comp (by fun_prop) (hI.mono_right hI')) hG (fun v hv => Subtype.ext ?_) hhalf hΓh
      exact (hΓ.2.1 _ (hI' (hI hv))).trans (hp v hv).symm
    obtain ⟨s', t', hs', ht', hs'₀, ht'₁, rfl, rfl⟩ := exists_sides_of_liftJoins ht hΓ
    simp only [show ((0 : ℝ) + 1) / 3 = 1 / 3 by norm_num] at hs₀
    simp only [show ((1 : ℝ) + 1) / 3 = 2 / 3 by norm_num] at ht₁
    obtain rfl := T.eq_of_isBoundarySide hs hs₀ hs'₀
    obtain rfl := T.eq_of_isBoundarySide htb ht₁ ht'₁
    refine ⟨Γ, _, _, hΓ, ?_⟩
    rw [← hΓG (show (0 : ℝ) ∈ _ by simp), ← hΓG (show (1 : ℝ) ∈ _ by simp)]
    norm_num
  · rintro ⟨Γ, c, c', hΓ, rfl⟩
    obtain ⟨s, t, hs, htb, hs₀, ht₁, rfl, rfl⟩ := exists_sides_of_liftJoins ht hΓ
    refine ⟨fun v => Γ ((v + 1) / 3), s, t, hΓ.1.comp (by fun_prop) (hI.mono_right hI'),
      fun v hv => hΓ.2.1 _ (hI' (hI hv)), hs, htb, ?_, ?_, by norm_num⟩
    · norm_num
      norm_num at hs₀
      exact hs₀
    · norm_num
      norm_num at ht₁
      exact ht₁

section

variable {B : MarkedSurface.ShiftBoxes S} {D : CurveDiagram S}
  {c : Fin T.numFaces × Fin 3 → ℕ} {i : Fin D.numCurves}

/-- **The colour of an arc**: a path in normal position between boundary sides whose prolongation
by tails is homotopic to the arc counts the colour. -/
theorem corner_eq_of_isNormalArc (h : B.HasNormalColour T D c) (hone : ∀ i', i' = i)
    (hi : D.isArc i = true) (hy : IsArcHomotopic (D.curve i) y) (ht : HasHeadTails T y)
    {η : ℝ → S.carrier} (hη : IsNormalArc T η)
    (hmid : EqOn η (fun v => y ((v + 1) / 3)) (Icc 0 1)) (l : Fin T.numFaces × Fin 3) :
    T.gluing.corner (fun e => ((η '' Icc 0 1 ∩ (T.edge e).inner).ncard : ℤ)) l = (c l : ℤ) := by
  obtain ⟨e₀, e₁⟩ := hy.apply_zero_one
  have hm₀ : D.curve i 0 ∈ S.marked := D.isTransverse.end_mem_marked hi false
  have hm₁ : D.curve i 1 ∈ S.marked := D.isTransverse.end_mem_marked hi true
  obtain ⟨γ, s, H, t, hcr, hs, htb, hγ, hz, hcol⟩ := h.exists_crossesAlong_of_arc hone hi
  rw [hγ, arcCusps_eq_of_isArcHomotopic hm₀ hm₁ hy] at hz
  obtain ⟨M, hMc, -, hM₁, -, hMm⟩ := hy
  have hyc : ContinuousOn y (Icc 0 1) :=
    (hMc.comp (Continuous.prodMk_right (1 : ℝ)).continuousOn
      fun u hu => ⟨by simp, hu⟩).congr fun u hu => (hM₁ u hu).symm
  rw [← endCusps_eq_arcCusps_of_tails hyc (e₀ ▸ hm₀) (e₁ ▸ hm₁)
    (fun u hu => hM₁ u (Ioo_subset_Icc_self hu) ▸ hMm 1 (by simp) u hu) ht,
    ← endCusps_congr hmid] at hz
  obtain ⟨s', H', t', hcr'⟩ := hη.exists_crossesAlong
  obtain ⟨h0, h1⟩ := hcr'.ends_mem
  obtain ⟨G, a, b, -, -, ha, hb, ha₀, hb₁, -⟩ := id hz
  obtain rfl := T.eq_of_isBoundarySide ha ha₀ h0
  obtain rfl := T.eq_of_isBoundarySide hb hb₁ h1
  rw [← hcol l]
  congr 2
  funext e
  congr 1
  rw [hη.ncard_inter_inner hcr' e]
  exact (CrossesAlong.count_eq_of_mem_endCusps hcr hcr' hs htb ha hb hz e).symm

/-- **The colour of a loop**: a loop in normal position freely homotopic to it counts the
colour. -/
theorem corner_eq_of_isNormalLoop (h : B.HasNormalColour T D c) (hone : ∀ i', i' = i)
    (hi : D.isArc i = false) {x : ℝ → S.carrier} (hx : T.IsNormalLoop x) {H : ℝ × ℝ → S.carrier}
    (hH : ContinuousOn H (Icc 0 1 ×ˢ univ))
    (hm : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), H q ∉ S.marked)
    (hper : ∀ r ∈ Icc (0 : ℝ) 1, ∀ u, H (r, u + 1) = H (r, u))
    (h0 : ∀ u, H (0, u) = D.curve i u) (h1 : ∀ u, H (1, u) = x u)
    (l : Fin T.numFaces × Fin 3) :
    T.gluing.corner (fun e => ((range x ∩ (T.edge e).inner).ncard : ℤ)) l = (c l : ℤ) := by
  obtain ⟨k, hk, hcol⟩ := h.exists_hasLoopGrowth_of_loop hone hi
  have hk' : T.HasLoopGrowth x k := by
    have := (hasLoopGrowth_iff_of_family (T := T) (k := k) hH hm hper).1
      (by simpa only [h0] using hk)
    simpa only [h1] using this
  rw [← hcol l]
  congr 2
  funext e
  have := hk'.eq_natAbs_mul hx.hasLoopGrowth hx.continuous hx.periodic hx.notMem_marked
    continuous_id (d := 1) (fun t => by simp) (fun _ => rfl) e
  simp [this]

end

end Export

end
