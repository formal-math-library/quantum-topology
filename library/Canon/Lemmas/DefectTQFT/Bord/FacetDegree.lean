/-
The local degree near a facet on which a map is the identity.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenSimplex

/-!
# Maps that are the identity of a facet

An injective continuous map of a simplex to itself that is the identity of a facet may be extended
by the identity beyond the facet.  So it keeps the orientation near the facet.

## Main results

* `SignedModel.eventually_hasLocalDegree_one`: this for half-spaces.
* `DefectTQFT.StratifiedComplex.exists_hasLocalDegree_of_facet`
-/

open Set Topology Filter SignedModel

universe u

/-- An injective continuous map on one side of a hypersurface that is the identity of it keeps the
orientation near it. -/
theorem SignedModel.eventually_hasLocalDegree_one {j : ℕ} {F : (Fin j → ℝ) → Fin j → ℝ}
    {β : (Fin j → ℝ) → ℝ} {U : Set (Fin j → ℝ)} {x : Fin j → ℝ} (hβ : Continuous β) (hU : IsOpen U)
    (hx : x ∈ U) (hF : ContinuousOn F (U ∩ {v | 0 ≤ β v})) (hi : InjOn F (U ∩ {v | 0 ≤ β v}))
    (h0 : ∀ v ∈ U, β v = 0 → F v = v) (hpos : ∀ v ∈ U, 0 ≤ β v → 0 ≤ β (F v))
    (hneg : ∃ᶠ v in 𝓝 x, β v < 0) : ∀ᶠ v in 𝓝 x, 0 < β v → HasLocalDegree 1 F v := by
  classical
  let G : (Fin j → ℝ) → Fin j → ℝ := fun v => if 0 ≤ β v then F v else v
  have hG : ContinuousOn G U := ContinuousOn.if
    (fun v hv => h0 v hv.1 (frontier_le_subset_eq continuous_const hβ hv.2).symm)
    (hF.mono (inter_subset_inter_right _ (isClosed_le continuous_const hβ).closure_subset))
    continuousOn_id
  have hGi : InjOn G U := fun v hv w hw hvw => by
    simp only [G] at hvw
    split_ifs at hvw with h1 h2 h2
    · exact hi ⟨hv, h1⟩ ⟨hw, h2⟩ hvw
    · exact absurd (hvw ▸ hpos v hv h1) h2
    · exact absurd (hvw.symm ▸ hpos w hw h2) h1
    · exact hvw
  have h1 : HasLocalDegree 1 G x := .of_frequently hU hG hGi hx (hneg.mono fun v hv =>
    (hasLocalDegree_id v).congr (((isOpen_lt hβ continuous_const).eventually_mem hv).mono
      fun w hw => (if_neg (not_le.2 hw)).symm))
  filter_upwards [h1.eventually hU hG hGi hx] with v hv hv0
  exact hv.congr (((isOpen_lt continuous_const hβ).eventually_mem hv0).mono fun w hw =>
    if_pos (le_of_lt hw))

namespace DefectTQFT.StratifiedComplex

variable {n c k : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c} {s : Finset ℕ}

/-- The points of the plane of a simplex with given coordinates. -/
theorem exists_simplexPlane (hs : s.card = k + 1) (hsP : s ∈ P.faces) :
    ∃ γ : (Fin k → ℝ) → ℕ → ℝ, Continuous γ ∧ (∀ v, simplexCoords hs (γ v) = v) ∧
      (∀ v w, ∀ t : ℝ, γ ((1 - t) • v + t • w) = (1 - t) • γ v + t • γ w) ∧
      (∀ v, ∀ u ∉ s, γ v u = 0) ∧ (∀ v, (∀ u ∈ s, 0 ≤ γ v u) → γ v ∈ P.points) ∧
        ∀ x : P.Space, P.support x.1 ⊆ s → γ (simplexCoords hs x.1) = x.1 := by
  let p : Fin (k + 1) → ℕ → ℝ := fun i => Pi.single (s.orderEmbOfFin hs i) 1
  have hp : ∀ i, ∀ u ∉ s, p i u = 0 := fun i u hu => Pi.single_eq_of_ne (fun h => hu (by
    rw [h]
    exact Finset.orderEmbOfFin_mem s hs i)) _
  have hps : ∀ i, ∑ u ∈ s, p i u = 1 := fun i => by simp [p]
  have h0 : ∀ v : Fin k → ℝ, ∀ u ∉ s, (p 0 + ∑ i, v i • (p i.succ - p 0)) u = 0 := fun v u hu => by
    simp [hp _ u hu]
  refine ⟨fun v => p 0 + ∑ i, v i • (p i.succ - p 0), by fun_prop, fun v => funext fun i => ?_,
    fun v w t => ?_, h0, fun v hv => ?_, fun x hx => ?_⟩
  · simp [simplexCoords, p, Pi.single_apply]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib,
      ← Finset.smul_sum]
    module
  · refine mem_points_of_mem_faces hsP (fun u => ?_) (h0 v) ?_
    · by_cases hu : u ∈ s
      exacts [hv u hu, (h0 v u hu).ge]
    · simp [Finset.sum_add_distrib, Finset.sum_comm (s := s), ← Finset.mul_sum, hps]
  · funext u
    by_cases hu : u ∈ s
    · obtain ⟨i, rfl⟩ := (Finset.range_orderEmbOfFin s hs).ge hu
      refine Fin.cases ?_ (fun i => ?_) i
      · have h1 := sum_eq_one P x (subset_vertexFinset hsP) hx
        rw [← Finset.sum_orderEmbOfFin hs, Fin.sum_univ_succ] at h1
        simp only [simplexCoords, p]
        simp
        linarith
      · simp [simplexCoords, p, Pi.single_apply]
    · exact (h0 _ u hu).trans (eq_zero_of_support_subset x hx hu).symm

/-- A map of a simplex to itself that is the identity of the facet opposite to the vertex `w` keeps
the orientation near the facet. -/
theorem exists_hasLocalDegree_of_facet {g : P.Space → P.Space} (hg : Continuous g)
    (hi : g.Injective) (hs : s.card = k + 1) (hsP : s ∈ P.faces) {f : Finset ℕ} {w : ℕ} (hw : w ∉ f)
    (hfs : insert w f = s) {x : P.Space} (hx : P.support x.1 = f)
    (hfix : ∀ᶠ y in 𝓝 x, P.support y.1 = f → g y = y)
    (hside : ∀ᶠ y in 𝓝 x, P.support y.1 = s → P.support (g y).1 = s) :
    ∃ F, (∀ᶠ y in 𝓝 x, P.support y.1 = s → HasLocalDegree 1 F (simplexCoords hs y.1)) ∧
      ∀ y : P.Space, P.support y.1 = s → simplexCoords hs (g y).1 = F (simplexCoords hs y.1) := by
  obtain ⟨γ, hγ, hγs, hγa, hγ0, hγP, hγx⟩ := exists_simplexPlane hs hsP
  obtain ⟨O, hO, hxO, hOx⟩ : ∃ O : Set (ℕ → ℝ), IsOpen O ∧ x.1 ∈ O ∧ ∀ y : P.Space, y.1 ∈ O →
      (P.support y.1 = f → g y = y) ∧ (P.support y.1 = s → P.support (g y).1 = s) := by
    obtain ⟨V, hV, hVx⟩ := mem_nhds_subtype _ _ _ |>.1 (hfix.and hside)
    obtain ⟨O, hOV, hO, hxO⟩ := mem_nhds_iff.1 hV
    exact ⟨O, hO, hxO, fun y hy => hVx (hOV hy)⟩
  let q : (Fin k → ℝ) → P.Space := fun v => open scoped Classical in
    if h : γ v ∈ P.points then ⟨γ v, h⟩ else x
  let U : Set (Fin k → ℝ) := {v | ∀ u ∈ f, 0 < γ v u} ∩ γ ⁻¹' O
  have hU : IsOpen U := by
    refine IsOpen.inter ?_ (hO.preimage hγ)
    simp only [ofPred_forall]
    exact isOpen_biInter_finset fun u _ => isOpen_lt continuous_const ((continuous_apply u).comp hγ)
  have hfs' : f ⊆ s := hfs ▸ Finset.subset_insert w f
  have hq : ∀ v ∈ U ∩ {v | 0 ≤ γ v w}, (q v).1 = γ v := fun v hv => by
    have h : γ v ∈ P.points := hγP v (hfs ▸ (Finset.forall_mem_insert _ _ _).2
      ⟨hv.2, fun u hu => (hv.1.1 u hu).le⟩)
    simp only [q, dif_pos h]
  have hqw : ∀ v ∈ U ∩ {v | 0 ≤ γ v w}, P.support (q v).1 = if γ v w = 0 then f else s := by
    intro v hv
    ext u
    rw [← ne_zero_iff_mem_support, hq v hv]
    by_cases hu : u ∈ f
    · split_ifs
      exacts [iff_of_true (hv.1.1 u hu).ne' hu, iff_of_true (hv.1.1 u hu).ne' (hfs' hu)]
    by_cases hus : u ∈ s
    · obtain rfl : u = w := (Finset.mem_insert.1 (hfs ▸ hus)).resolve_right hu
      split_ifs with h
      exacts [iff_of_false (not_not.2 h) hu, iff_of_true h hus]
    · split_ifs
      exacts [iff_of_false (not_not.2 (hγ0 v u hus)) hu, iff_of_false (not_not.2 (hγ0 v u hus)) hus]
  have hqO : ∀ v ∈ U ∩ {v | 0 ≤ γ v w}, (q v).1 ∈ O := fun v hv => (hq v hv).symm ▸ hv.1.2
  have hfixq : ∀ v ∈ U ∩ {v | 0 ≤ γ v w}, γ v w = 0 → g (q v) = q v := fun v hv h =>
    (hOx _ (hqO v hv)).1 ((hqw v hv).trans (if_pos h))
  have hgq : ∀ v ∈ U ∩ {v | 0 ≤ γ v w}, P.support (g (q v)).1 ⊆ s := fun v hv => by
    by_cases h : γ v w = 0
    · rw [hfixq v hv h, hqw v hv, if_pos h]
      exact hfs'
    · exact ((hOx _ (hqO v hv)).2 ((hqw v hv).trans (if_neg h))).subset
  have hqx : ∀ y : P.Space, P.support y.1 ⊆ s → q (simplexCoords hs y.1) = y := fun y hy => by
    have h := hγx y hy
    simp only [q, h, y.2, dif_pos]
  have hU0 : simplexCoords hs x.1 ∈ U := by
    refine ⟨fun u hu => ?_, ?_⟩
    · rw [hγx x (hx.trans_subset hfs')]
      exact (x.2.1 u).lt_of_ne' ((ne_zero_iff_mem_support x u).2 (hx.symm ▸ hu))
    · rwa [mem_preimage, hγx x (hx.trans_subset hfs')]
  have key := eventually_hasLocalDegree_one (F := fun v => simplexCoords hs (g (q v)).1)
    (β := fun v => γ v w) ((continuous_apply w).comp hγ) hU hU0 ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun v => simplexCoords hs (g (q v)).1, ?_, fun y hy => by simp only [hqx y hy.subset]⟩
    have hc : Continuous fun y : P.Space => simplexCoords hs y.1 := continuous_pi fun i =>
      (continuous_apply _).comp continuous_subtype_val
    filter_upwards [hc.continuousAt.eventually key] with y hy hys
    refine hy ?_
    rw [hγx y hys.subset]
    exact (y.2.1 w).lt_of_ne' ((ne_zero_iff_mem_support y w).2 (hys.symm ▸ hfs ▸
      Finset.mem_insert_self w f))
  · refine continuousOn_pi.2 fun i => ((continuous_apply _).comp
      (continuous_subtype_val.comp hg)).comp_continuousOn
        (IsInducing.subtypeVal.continuousOn_iff.2 (hγ.continuousOn.congr hq))
  · intro v hv v' hv' h
    have h1 := hi (eq_of_simplexCoords_eq hs (hgq v hv) (hgq v' hv') hsP h)
    rw [← hγs v, ← hγs v', ← hq v hv, ← hq v' hv', h1]
  · intro v hv h
    rw [hfixq v ⟨hv, h.ge⟩ h, hq v ⟨hv, h.ge⟩, hγs]
  · intro v hv h
    rw [hγx _ (hgq v ⟨hv, h⟩)]
    exact (g (q v)).2.1 w
  · obtain ⟨b, hb⟩ := exists_support_eq hsP
    have h1 : Tendsto (fun t : ℝ => (1 - t) • simplexCoords hs x.1 + t • simplexCoords hs b.1)
        (𝓝[<] 0) (𝓝 (simplexCoords hs x.1)) := by
      refine (Continuous.tendsto' (by fun_prop) 0 _ ?_).mono_left nhdsWithin_le_nhds
      simp
    refine h1.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hxw : x.1 w = 0 := eq_zero_of_support_subset x hx.subset hw
    have hbw : 0 < b.1 w := (b.2.1 w).lt_of_ne' ((ne_zero_iff_mem_support b w).2 (hb.symm ▸ hfs ▸
      Finset.mem_insert_self w f))
    simpa [hγa, hγx x (hx.trans_subset hfs'), hγx b hb.subset, hxw] using
      mul_neg_of_neg_of_pos ht hbw

end DefectTQFT.StratifiedComplex
