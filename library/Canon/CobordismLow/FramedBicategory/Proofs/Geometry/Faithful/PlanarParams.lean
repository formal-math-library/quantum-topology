import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.HandleCurves
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.PlanarAction

/-!
# Planar diffeomorphisms and the parameters in a handle system

A diffeomorphism supported off the cores of a handle system changes the parameters of a coframing
by a planar change, so it keeps their class. The degrees of the legs and twice the number of
handles add up to two.

## Main results

* `CobordismLow.HandleSystem.sum_add_two_mul_eq_two`: the sum of the degrees.
* `CobordismLow.HandleSystem.equiv_params_planar`: planar diffeomorphisms keep the class.
-/

noncomputable section

open Set Function Filter Topology Bundle Metric
open scoped Manifold ContDiff

namespace CobordismLow

open Canon Canon.AxisPunctures

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {ι : Type} {g n : ℕ} {C : EndCapping F ι}
  {Θ Θ₀ : TangentBundle (𝓡 2) F → ℂ}

omit [T2Space F] in
/-- A coframing is a reframing of itself. -/
theorem IsCoframing.isReframingOf_self (h : IsCoframing Θ₀) : IsReframingOf Θ₀ Θ₀ :=
  ⟨h, ⟨∅, isCompact_empty, fun _ _ ↦ rfl⟩, fun _ _ _ ↦ id⟩

omit [T2Space F] in
/-- The turns of a coframing along a core are a whole number. -/
theorem turning_coreLoop_eq_round (hΘ : IsCoframing Θ) {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) :
    turning Θ (coreLoop e) 0 1 = (round (turning Θ (coreLoop e) 0 1) : ℤ) := by
  have hc := continuous_coreLoop he
  have h0 := coreLoop_ne_zero he
  have hper := coreLoop_add_one he
  obtain ⟨m, hm⟩ := winding_eq_intCast (γ := Θ ∘ coreLoop e) (a := 0) (b := 1)
    (hΘ.continuous.comp hc) (fun t ↦ hΘ.ne_zero (h0 t))
    (congrArg Θ (by simpa using (hper 0).symm))
  rw [turning, hm, round_intCast]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A planar change with both families negated is the opposite change. -/
theorem HandleMoves.planarChange_neg {E : Type*} [Fintype E] (u r : E → ℤ) (A : E → E → ℤ)
    (x : E) : HandleMoves.planarChange u (fun y ↦ -r y) (fun y z ↦ -A y z) x =
      -HandleMoves.planarChange u r A x := by
  simp only [HandleMoves.planarChange, neg_mul, Finset.sum_neg_distrib, mul_neg, neg_add]

namespace EndCapping

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A point that runs to a centre leaves every compact part of the surface. -/
theorem eventually_notMem (C : EndCapping F ι) {α : Type*} {f : Filter α} {σ : α → F} {l : ι}
    (hσ : Tendsto (fun a ↦ C.incl (σ a)) f (𝓝 (C.disc l 0))) {K : Set F} (hK : IsCompact K) :
    ∀ᶠ a in f, σ a ∉ K := by
  have hcl := (hK.image C.isLocalDiffeomorph_incl.contMDiff.continuous).isClosed
  have hl : C.disc l 0 ∉ C.incl '' K := fun ⟨x, _, hx⟩ ↦ C.incl_ne_disc_zero x l hx
  exact (hσ.eventually_mem (hcl.isOpen_compl.mem_nhds hl)).mono fun a ha h ↦
    ha (mem_image_of_mem _ h)

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The small circles of an end lie outside a compact part of the surface. -/
theorem exists_radius_notMem (C : EndCapping F ι) {e : Fin g → ℝ × ℝ → F} (M : CutChart C e n)
    (l : ι) {K : Set F} (hK : IsCompact K) :
    ∃ r > 0, r < M.radius ∧
      ∀ t, M.toFun (endPoint (M.endEquiv (.inr l)) r ((M.sign (.inr l) : ℤ) * t)) ∉ K := by
  have hcl := (hK.image C.isLocalDiffeomorph_incl.contMDiff.continuous).isClosed
  have hl : C.disc l 0 ∉ C.incl '' K := fun ⟨x, _, hx⟩ ↦ C.incl_ne_disc_zero x l hx
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1
    ((C.isLocalDiffeomorph_disc l).contMDiff.continuous.continuousAt.eventually_mem
      (hcl.isOpen_compl.mem_nhds hl))
  refine ⟨min ε M.radius / 2, half_pos (lt_min hε M.radius_pos),
    (half_lt_self (lt_min hε M.radius_pos)).trans_le (min_le_right _ _), fun t hK' ↦ ?_⟩
  refine h (turnPolar (t, min ε M.radius / 2)) ?_ ⟨_, hK', M.incl_toFun_endPoint l _ t
    (half_pos (lt_min hε M.radius_pos))
    ((half_lt_self (lt_min hε M.radius_pos)).trans_le (min_le_right _ _))⟩
  rw [mem_ball_zero_iff, norm_turnPolar, abs_of_pos (half_pos (lt_min hε M.radius_pos))]
  exact (half_lt_self (lt_min hε M.radius_pos)).trans_le (min_le_left _ _)

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A point that runs to a centre has small polar coordinates at the end. -/
theorem eventually_endPoint (C : EndCapping F ι) {e : Fin g → ℝ × ℝ → F} (M : CutChart C e n)
    {α : Type*} {f : Filter α} {σ : α → F} {l : ι}
    (hσ : Tendsto (fun a ↦ C.incl (σ a)) f (𝓝 (C.disc l 0))) {ρ : ℝ} (hρ : 0 < ρ)
    (hρr : ρ ≤ M.radius) :
    ∀ᶠ a in f, ∃ r t, 0 < r ∧ r < ρ ∧ σ a = M.toFun (endPoint (M.endEquiv (.inr l)) r t) := by
  have hopen : IsOpen (C.disc l '' ball 0 ρ) :=
    (C.isLocalDiffeomorph_disc l).isOpenMap _ isOpen_ball
  filter_upwards [hσ.eventually_mem (hopen.mem_nhds ⟨0, mem_ball_self hρ, rfl⟩)] with a ha
  obtain ⟨v, hv, hva⟩ := ha
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 fun h ↦ C.incl_ne_disc_zero (σ a) l (h ▸ hva).symm
  have hvρ : ‖v‖ < ρ := mem_ball_zero_iff.1 hv
  refine ⟨‖v‖, (M.sign (.inr l) : ℤ) *
    ((Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * Real.pi)), hv0, hvρ,
    C.injective_incl (hva.symm.trans ?_)⟩
  rw [M.incl_toFun_endPoint l _ _ hv0 (hvρ.trans_le hρr), turnPolar_arg]

end EndCapping

namespace HandleSystem

variable (H : HandleSystem C g n Θ₀)

omit [T2Space F] in
/-- A reframing keeps the orientation of the chart. -/
theorem isPositive_chart (hΘ : IsReframingOf Θ Θ₀) : H.chart.IsPositive Θ := fun z hz ↦
  hΘ.isPositiveFor _ _ _ (H.isPositiveFor_chart z hz)

/-- The degrees of the two sides of a core. -/
theorem hasDegree_core (hΘ : IsReframingOf Θ Θ₀) (q : ι → ℤ) (i : Fin g) (b : Bool) :
    H.chart.HasDegree Θ (.inl (i, b))
      (HandleMoves.endDegree (H.handleTurns Θ) q (.inl (i, b))) := by
  have h := H.chart.hasDegree_band H.isAnnularBand_core hΘ.isCoframing (H.isPositive_chart hΘ) i b
    (fun p ↦ hΘ.isPositiveFor _ _ _ (H.isPositiveFor_core i p))
    (turning_coreLoop_eq_round hΘ.isCoframing (H.isAnnularBand_core i))
  cases b <;> exact h

/-- The degrees of the legs are those of the reference. -/
theorem hasDegree_leg (hΘ₀ : IsCoframing Θ₀) (hΘ : IsReframingOf Θ Θ₀) {l : ι} {q : ℤ}
    (hq : H.chart.HasDegree Θ₀ (.inr l) q) : H.chart.HasDegree Θ (.inr l) q := by
  obtain ⟨K, hK, hKΘ⟩ := hΘ.exists_isCompact
  obtain ⟨r, hr, hr', hrK⟩ := C.exists_radius_notMem H.chart l hK
  rw [H.chart.hasDegree_iff H.isAnnularBand_core hΘ.isCoframing (H.isPositive_chart hΘ) _ _ hr hr']
  rw [H.chart.hasDegree_iff H.isAnnularBand_core hΘ₀ (H.isPositive_chart hΘ₀.isReframingOf_self)
    _ _ hr hr'] at hq
  rw [← hq, CutChart.endTurning, CutChart.endTurning, turning, turning]
  congr 1
  exact funext fun t ↦ hKΘ _ (hrK t)

/-- The degrees of the legs and twice the number of handles add up to two. -/
theorem sum_add_two_mul_eq_two [Fintype ι] (H : HandleSystem C g n Θ₀) (hΘ₀ : IsCoframing Θ₀)
    {q : ι → ℤ} (hq : ∀ l, H.chart.HasDegree Θ₀ (.inr l) (q l)) :
    ∑ l, q l + 2 * (g : ℤ) = 2 := by
  have h := H.chart.sum_eq_two H.isAnnularBand_core hΘ₀
    (H.isPositive_chart hΘ₀.isReframingOf_self) (HandleMoves.endDegree (H.handleTurns Θ₀) q) <| by
      rintro (⟨i, b⟩ | l)
      exacts [H.hasDegree_core hΘ₀.isReframingOf_self q i b, hq l]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h
  simp only [Fintype.sum_bool, HandleMoves.endDegree] at h
  have e : ∀ i : Fin g, ((H.handleTurns Θ₀ i).1 + 1) + (1 - (H.handleTurns Θ₀ i).1) = 2 :=
    fun i ↦ by ring
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

/-- A change of a coframing off a compact set in the complement of the cores, which changes the
turns between ends by the differences of `Δ`, changes those along a dual band by the difference at
the two sides of its core. -/
theorem turning_coreLoop_dual_of_change {Θ' : TangentBundle (𝓡 2) F → ℂ} (hc : IsCoframing Θ)
    (hc' : IsCoframing Θ') {K : Set F} (hK : IsCompact K) (hKU : K ⊆ coreCompl H.core)
    (hfix : ∀ w : TangentBundle (𝓡 2) F, w.proj ∉ K → Θ' w = Θ w)
    {Δ : (Fin g × Bool) ⊕ ι → ℤ} {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ H.chart.radius)
    (key : ∀ σ : ℝ → TangentBundle (𝓡 2) F, ∀ a b : ℝ, Continuous σ →
      (∀ s, (σ s).2 ≠ 0) → (∀ s ∈ uIcc a b, (σ s).proj ∈ coreCompl H.core) →
      ∀ x y, (∃ r' t, 0 < r' ∧ r' < ρ ∧
          (σ a).proj = H.chart.toFun (endPoint (H.chart.endEquiv x) r' t)) →
        (∃ r' t, 0 < r' ∧ r' < ρ ∧
          (σ b).proj = H.chart.toFun (endPoint (H.chart.endEquiv y) r' t)) →
        turning Θ' σ a b - turning Θ σ a b = ((Δ y - Δ x : ℤ) : ℝ)) (i : Fin g) :
    turning Θ' (coreLoop (H.dual i)) 0 1 = turning Θ (coreLoop (H.dual i)) 0 1 +
      ((Δ (.inl (i, false)) - Δ (.inl (i, true)) : ℤ) : ℝ) := by
  have hcoreK : ∀ i x, H.core i (x, 0) ∉ K := fun i x h ↦ hKU h i x rfl
  have hσ := continuous_coreLoop (H.isAnnularBand_dual i)
  have hσ0 := coreLoop_ne_zero (H.isAnnularBand_dual i)
  have hper := coreLoop_add_one (H.isAnnularBand_dual i)
  have hsq : ∀ u : ℝ, |u| ≤ 1 / 4 → H.dual i (u, 0) = H.core i (0, 4 * u) := fun u hu ↦ by
    simpa using H.dual_eq_core i u 0 hu (by norm_num)
  have hnear : ∀ᶠ u in 𝓝 (0 : ℝ), H.dual i (u, 0) ∉ K :=
    ((H.isAnnularBand_dual i).contMDiff.continuous.comp (f := fun u : ℝ ↦ (u, (0 : ℝ)))
      (by fun_prop)).continuousAt.eventually_mem (hK.isClosed.isOpen_compl.mem_nhds (x := _) (by
        simpa [hsq 0 (by norm_num)] using hcoreK i 0))
  obtain ⟨ε, hε, hεK⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  set δ := min (ε / 2) (min (1 / 8) (ρ / 8)) with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hε) (lt_min (by norm_num) (by linarith))
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  have hδ8 : δ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδρ : δ ≤ ρ / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hsplit : ∀ Φ, IsCoframing Φ → turning Φ (coreLoop (H.dual i)) 0 1 =
      turning Φ (coreLoop (H.dual i)) (-δ) δ +
        turning Φ (coreLoop (H.dual i)) δ (1 - δ) := fun Φ hΦ ↦ by
    have h := winding_comp (a := -δ) (b := 0) (γ := Φ ∘ coreLoop (H.dual i))
      (hΦ.continuous.comp hσ) (fun t ↦ hΦ.ne_zero (hσ0 t)) (φ := fun t ↦ t + 1) (by fun_prop)
    simp only [comp_apply, hper, zero_add] at h
    simp only [turning]
    rw [winding_add, ← winding_add (a := -δ) (b := 0), ← winding_add (a := 0) (b := 1 - δ)
      (c := 1)]
    rw [show (-δ + 1 : ℝ) = 1 - δ by ring] at h
    rw [← show winding (Φ ∘ coreLoop (H.dual i)) (-δ) 0 =
      winding (Φ ∘ coreLoop (H.dual i)) (1 - δ) 1 from h]
    ring
  have hmid : turning Θ' (coreLoop (H.dual i)) (-δ) δ =
      turning Θ (coreLoop (H.dual i)) (-δ) δ := by
    refine winding_congr (hc'.continuous.comp hσ) (fun t ↦ hc'.ne_zero (hσ0 t))
      (hc.continuous.comp hσ) (fun t ↦ hc.ne_zero (hσ0 t)) fun u hu ↦ hfix _ (hεK u ?_)
    rw [uIcc_of_le (by linarith)] at hu
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact (abs_le.2 hu).trans_lt (by linarith)
  have hU : ∀ u ∈ uIcc δ (1 - δ), (coreLoop (H.dual i) u).proj ∈ coreCompl H.core := by
    intro u hu
    rw [uIcc_of_le (by linarith)] at hu
    refine H.dual_mem_coreCompl fun k hk ↦ ?_
    have h1 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith [hu.1])
    have h2 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith [hu.2])
    omega
  have hend := key (coreLoop (H.dual i)) δ (1 - δ) hσ hσ0 hU (.inl (i, true)) (.inl (i, false))
    ⟨4 * δ, (H.chart.sign (.inl (i, true)) : ℤ) * 0, by linarith, by linarith, by
      rw [H.chart.toFun_endPoint i true _ _ (by linarith) (by linarith)]
      change H.dual i (δ, 0) = _
      rw [hsq δ (by rw [abs_of_pos hδ0]; linarith)]
      simp [coreSide]⟩
    ⟨4 * δ, (H.chart.sign (.inl (i, false)) : ℤ) * 0, by linarith, by linarith, by
      rw [H.chart.toFun_endPoint i false _ _ (by linarith) (by linarith)]
      change H.dual i (1 - δ, 0) = _
      rw [show (1 - δ : ℝ) = -δ + ((1 : ℤ) : ℝ) by push_cast; ring,
        (H.isAnnularBand_dual i).apply_add_int,
        hsq (-δ) (by rw [abs_neg, abs_of_pos hδ0]; linarith)]
      simp [coreSide]⟩
  rw [hsplit _ hc', hsplit _ hc, hmid]
  linarith

omit [T2Space F] in
/-- Such a change shifts the turns at a leg by the value of `Δ` there. -/
theorem legTurns_of_change (hΘ₀ : IsCoframing Θ₀) (hΘ : IsReframingOf Θ Θ₀)
    {Θ' : TangentBundle (𝓡 2) F → ℂ}
    {Δ : (Fin g × Bool) ⊕ ι → ℤ} (hinfty : ∀ x, H.chart.endEquiv x = none → Δ x = 0) {ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ ≤ H.chart.radius)
    (key : ∀ σ : ℝ → TangentBundle (𝓡 2) F, ∀ a b : ℝ, Continuous σ →
      (∀ s, (σ s).2 ≠ 0) → (∀ s ∈ uIcc a b, (σ s).proj ∈ coreCompl H.core) →
      ∀ x y, (∃ r' t, 0 < r' ∧ r' < ρ ∧
          (σ a).proj = H.chart.toFun (endPoint (H.chart.endEquiv x) r' t)) →
        (∃ r' t, 0 < r' ∧ r' < ρ ∧
          (σ b).proj = H.chart.toFun (endPoint (H.chart.endEquiv y) r' t)) →
        turning Θ' σ a b - turning Θ σ a b = ((Δ y - Δ x : ℤ) : ℝ)) (l : ι) :
    H.legTurns Θ' l = H.legTurns Θ l - Δ (.inr l) := by
  have hc := hΘ.isCoframing
  by_cases hl : H.chart.endEquiv (.inr l) = none
  · simp [legTurns, hl, hinfty _ hl]
  obtain ⟨l', hl'⟩ := H.endEquiv_none.resolve_left fun h ↦ h.elim l
  have hbot := H.tendsto_arc_atBot l hl
  have htop := H.tendsto_arc_atTop l l' hl hl'
  obtain ⟨K₀, hK₀, hK₀Θ⟩ := hΘ.exists_isCompact
  obtain ⟨N₁, hN₁⟩ := eventually_atBot.1
    ((C.eventually_notMem hbot hK₀).and (C.eventually_endPoint H.chart hbot hρ hρr))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    ((C.eventually_notMem htop hK₀).and (C.eventually_endPoint H.chart htop hρ hρr))
  set R := |N₁| + |N₂| + 1
  have hR₁ : ∀ a ≤ -R, a ≤ N₁ := fun a ha ↦ by linarith [neg_abs_le N₁, abs_nonneg N₂]
  have hR₂ : ∀ b, R ≤ b → N₂ ≤ b := fun b hb ↦ by linarith [le_abs_self N₂, abs_nonneg N₁]
  have hσ := H.continuous_arc l
  have hσ0 := H.arc_ne_zero l
  have hsame : ∀ a b, (∀ t ∈ uIcc a b, (H.arc l t).proj ∉ K₀) →
      turning Θ (H.arc l) a b = turning Θ₀ (H.arc l) a b := fun a b h ↦
    winding_congr (hc.continuous.comp hσ) (fun t ↦ hc.ne_zero (hσ0 t))
      (hΘ₀.continuous.comp hσ) (fun t ↦ hΘ₀.ne_zero (hσ0 t)) fun t ht ↦ hK₀Θ _ (h t ht)
  have hst : ∀ a b, a < -R → R < b →
      turning Θ (H.arc l) a b - turning Θ₀ (H.arc l) a b =
        turning Θ (H.arc l) (-R) R - turning Θ₀ (H.arc l) (-R) R := fun a b ha hb ↦ by
    have e₁ := hsame a (-R) fun t ht ↦ (hN₁ t (hR₁ t (by
      rw [uIcc_of_le ha.le] at ht; exact ht.2))).1
    have e₂ := hsame R b fun t ht ↦ (hN₂ t (hR₂ t (by
      rw [uIcc_of_le hb.le] at ht; exact ht.1))).1
    simp only [turning] at e₁ e₂ ⊢
    rw [← winding_add (b := -R) (γ := Θ ∘ H.arc l),
      ← winding_add (a := -R) (b := R) (c := b) (γ := Θ ∘ H.arc l),
      ← winding_add (b := -R) (γ := Θ₀ ∘ H.arc l),
      ← winding_add (a := -R) (b := R) (c := b) (γ := Θ₀ ∘ H.arc l)]
    linarith
  have hst' : ∀ a b, a < -R → R < b →
      turning Θ' (H.arc l) a b - turning Θ₀ (H.arc l) a b =
        turning Θ (H.arc l) (-R) R - turning Θ₀ (H.arc l) (-R) R + ((-Δ (.inr l) : ℤ) : ℝ) :=
    fun a b ha hb ↦ by
    have h := key (H.arc l) a b hσ hσ0 (fun t _ i x h ↦ H.arc_notMem l t i
      (Or.inl ⟨(x, 0), ⟨trivial, by norm_num⟩, h⟩)) (.inr l) (.inr l')
      (hN₁ a (hR₁ a ha.le)).2 (hN₂ b (hR₂ b hb.le)).2
    rw [hinfty _ hl', zero_sub] at h
    linarith [hst a b ha hb]
  simp only [legTurns, hl, if_false]
  rw [relTurning_eq hst, relTurning_eq hst', round_add_intCast]
  exact (sub_eq_add_neg _ _).symm

/-- A diffeomorphism supported off the cores keeps the class of the parameters of a reframing. -/
theorem equiv_params_planar [Fintype ι] [DecidableEq ι] (hΘ₀ : IsCoframing Θ₀)
    (hΘ : IsReframingOf Θ Θ₀) {q : ι → ℤ} (hq : ∀ l, H.chart.HasDegree Θ₀ (.inr l) (q l))
    (f : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) {K : Set F} (hK : IsCompact K) (hKU : K ⊆ coreCompl H.core)
    (hfK : ∀ x ∉ K, f x = x) :
    HandleMoves.Equiv q (H.params (Θ ∘ tangentMap (𝓡 2) (𝓡 2) f)) (H.params Θ) := by
  have hc := hΘ.isCoframing
  obtain ⟨r, A, hA, hA0, hinfty, ρ, hρ, hρr, key⟩ :=
    H.chart.exists_planarChange H.isAnnularBand_core hc (H.isPositive_chart hΘ) f hK hKU hfK
      (HandleMoves.endDegree (H.handleTurns Θ) q) (by
        rintro (⟨i, b⟩ | l) -
        exacts [H.hasDegree_core hΘ q i b, H.hasDegree_leg hΘ₀ hΘ (hq l)])
  set Δ := HandleMoves.planarChange (HandleMoves.endDegree (H.handleTurns Θ) q) r A with hΔ
  set Θ' := Θ ∘ tangentMap (𝓡 2) (𝓡 2) f with hΘ'
  have hc' : IsCoframing Θ' := hc.comp_tangentMap f.contMDiff
    (injective_mfderiv_of_leftInverse f.contMDiff f.symm.contMDiff f.symm_apply_apply)
  have hfix : ∀ w : TangentBundle (𝓡 2) F, w.proj ∉ K → Θ' w = Θ w := fun w hw ↦
    congrArg Θ (tangentMap_eq_self (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hw) hfK))
  have hcoreK : ∀ i x, H.core i (x, 0) ∉ K := fun i x h ↦ hKU h i x rfl
  have hcore : ∀ i, turning Θ' (coreLoop (H.core i)) 0 1 = turning Θ (coreLoop (H.core i)) 0 1 :=
    fun i ↦ congrArg (fun γ ↦ winding γ 0 1) (funext fun t ↦ hfix _ (hcoreK i t))
  have hdual : ∀ i, turning Θ' (coreLoop (H.dual i)) 0 1 =
      turning Θ (coreLoop (H.dual i)) 0 1 +
        ((Δ (.inl (i, false)) - Δ (.inl (i, true)) : ℤ) : ℝ) :=
    H.turning_coreLoop_dual_of_change hc hc' hK hKU hfix hρ hρr key
  have hleg : ∀ l, H.legTurns Θ' l = H.legTurns Θ l - Δ (.inr l) :=
    H.legTurns_of_change hΘ₀ hΘ hinfty hρ hρr key
  have hgoal : H.params Θ' =
      ⟨List.ofFn fun k ↦ ((H.handleTurns Θ k).1, (H.handleTurns Θ k).2 +
          (HandleMoves.planarChange (HandleMoves.endDegree (H.handleTurns Θ) q) (fun y ↦ -r y)
              (fun y z ↦ -A y z) (.inl (k, true)) -
            HandleMoves.planarChange (HandleMoves.endDegree (H.handleTurns Θ) q) (fun y ↦ -r y)
              (fun y z ↦ -A y z) (.inl (k, false)))),
        H.legTurns Θ + fun l ↦ HandleMoves.planarChange (HandleMoves.endDegree (H.handleTurns Θ) q)
          (fun y ↦ -r y) (fun y z ↦ -A y z) (.inr l)⟩ := by
    refine HandleMoves.Params.ext (congrArg List.ofFn (funext fun k ↦ ?_)) (funext fun l ↦ ?_)
    · simp only [HandleMoves.planarChange_neg, ← hΔ, handleTurns, hcore k, hdual k,
        round_add_intCast]
      exact Prod.ext rfl (by ring)
    · simp only [Pi.add_apply, HandleMoves.planarChange_neg, ← hΔ, params, hleg l]
      exact sub_eq_add_neg _ _
  rw [hgoal]
  have heven : Even (∑ l, q l) := ⟨1 - g, by
    have := H.sum_add_two_mul_eq_two hΘ₀ hq
    linarith⟩
  exact .symm _ _ (HandleMoves.equiv_planarChange _ _ heven _ _
    (fun x y ↦ by rw [hA x y]) fun x ↦ by simp [hA0])

end HandleSystem

end CobordismLow
