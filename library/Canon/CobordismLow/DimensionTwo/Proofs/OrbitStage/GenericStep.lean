import Canon.CobordismLow.DimensionTwo.Proofs.Framed.FixedDeformation
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.MoveDeformation
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.MovedCritical
import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.BoxMove

/-!
# Finite order along the orbits in a box

By a small move of the last time, nothing over the boundary, the derivatives of the last time
along the second vector, up to some order, do not all vanish at any point of a closed square of a
box over parameters away from the boundary.  The critical points stay in a given neighbourhood and
a compact set of points valid along orbits stays valid.

## Main results

* `CobordismLow.DimensionTwo.Framed.OrbitBox.exists_finiteOrderStep`.
-/

open CategoryTheory Opposite Set Metric Filter Canon Canon.Bordism
open CobordismLow.Generic (Move IsChartBound)
open CobordismLow.DimensionOne (pullField)
open CobordismLow.Opens (value)
open scoped Topology ContDiff

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x : StructuredFamily (fieldStructure labelType) m k b}
  {W : Set (Coords N × Canon.TopologicalSimplex b.len)}
  {f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}

/-- A compact set of points of the members lies in times in a window strictly inside the box. -/
theorem exists_timeWindow {C : Set (Coords N × Canon.TopologicalSimplex b.len)} (hC : IsCompact C)
    (hCx : ∀ q ∈ C, inclPoint N q ∈ x.family.total) :
    ∃ lo hi : C(Canon.TopologicalSimplex b.len, Fin 2 → ℝ),
      (∀ s i, (x.family.intervals i).lo 0 s < lo s i) ∧
      (∀ s i, hi s i < (x.family.intervals i).hi (Fin.last _) s) ∧
      ∀ q ∈ C, ∀ i, q.1.2 i ∈ Ioo (lo q.2 i) (hi q.2 i) := by
  have hbox : ∀ q ∈ C, ∀ i, (x.family.intervals i).lo 0 q.2 < q.1.2 i ∧
      q.1.2 i < (x.family.intervals i).hi (Fin.last _) q.2 := fun q hq i ↦ by
    simpa [inclPoint_eq, inclLinear, timeParam] using
      x.family.isBordismFamily_total.mem_box _ (hCx q hq) i
  have hδ : ∀ i, ∃ δ > 0, ∀ q ∈ C, δ ≤ q.1.2 i - (x.family.intervals i).lo 0 q.2 ∧
      δ ≤ (x.family.intervals i).hi (Fin.last _) q.2 - q.1.2 i := fun i ↦ by
    have hl := ((x.family.intervals i).continuous_lo 0).comp
      (continuous_snd (X := Coords N) (Y := Canon.TopologicalSimplex b.len))
    have hh := ((x.family.intervals i).continuous_hi (Fin.last _)).comp
      (continuous_snd (X := Coords N) (Y := Canon.TopologicalSimplex b.len))
    have ht : Continuous fun q : Coords N × Canon.TopologicalSimplex b.len ↦ q.1.2 i := by
      fun_prop
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨q₀, hq₀, hmin⟩ := hC.exists_isMinOn hne ((ht.sub hl).min (hh.sub ht)).continuousOn
    exact ⟨_, lt_min (sub_pos.2 (hbox q₀ hq₀ i).1) (sub_pos.2 (hbox q₀ hq₀ i).2), fun q hq ↦
      ⟨(hmin hq).trans (min_le_left _ _), (hmin hq).trans (min_le_right _ _)⟩⟩
  choose δ hδ hδC using hδ
  refine ⟨⟨fun s i ↦ (x.family.intervals i).lo 0 s + δ i / 2,
      continuous_pi fun i ↦ ((x.family.intervals i).continuous_lo 0).add continuous_const⟩,
    ⟨fun s i ↦ (x.family.intervals i).hi (Fin.last _) s - δ i / 2,
      continuous_pi fun i ↦ ((x.family.intervals i).continuous_hi _).sub continuous_const⟩,
    fun s i ↦ lt_add_of_pos_right _ (half_pos (hδ i)),
    fun s i ↦ sub_lt_self _ (half_pos (hδ i)), fun q hq i ↦ ?_⟩
  have h := hδC i q hq
  have := hδ i
  exact ⟨by simp only [ContinuousMap.coe_mk]; linarith [h.1],
    by simp only [ContinuousMap.coe_mk]; linarith [h.2]⟩

/-- Validity along orbits of the points of a compact set survives small values of a move which
does nothing at zero. -/
theorem eventually_forall_isGoodJet_moved (hf : IsFrameExtension x W f) {A : Type}
    [TopologicalSpace A] [Zero A] (F : Move 2 N (Canon.TopologicalSimplex b.len × A))
    (hF0 : ∀ e s, F.change (e, (s, 0)) = 0)
    {S : Set (Coords N × Canon.TopologicalSimplex b.len)} (hS : IsCompact S) (hSW : S ⊆ W)
    (hSx : ∀ q ∈ S, inclPoint N q ∈ x.family.total) (hSv : ∀ q ∈ S, IsOrbitValidAt x f q) :
    ∀ᶠ c in 𝓝 (0 : A), ∀ q ∈ S, ∀ h : inclPoint N q ∈ x.family.total,
      let g := fun p : Coords N × (Canon.TopologicalSimplex b.len × A) ↦ (F.chartMap p).2 1
      let V := fun p : Coords N × (Canon.TopologicalSimplex b.len × A) ↦ f (p.1, p.2.1) 1
      IsGoodJet (lieIter V g 1 (q.1, (q.2, c))) (lieIter V g 2 (q.1, (q.2, c)))
        (lieIter V g 3 (q.1, (q.2, c))) (value x ⟨inclPoint N q, h⟩).2.2 := by
  let W₂ : Set (Coords N × (Canon.TopologicalSimplex b.len × A)) := {p | (p.1, p.2.1) ∈ W}
  let g := fun p : Coords N × (Canon.TopologicalSimplex b.len × A) ↦ (F.chartMap p).2 1
  let V := fun p : Coords N × (Canon.TopologicalSimplex b.len × A) ↦ f (p.1, p.2.1) 1
  have hW₂ : IsOpen W₂ := hf.1.preimage (by fun_prop)
  have hV : IsSmoothAlongFibres V W₂ :=
    ((hf.2.1.comp_left
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Coords N) 1)).pullback
      (g := fun w : Canon.TopologicalSimplex b.len × A ↦ w.1) continuous_fst).mono fun _ hp ↦ hp
  have hg : IsSmoothAlongFibres g W₂ :=
    (F.isSmoothAlongFibres_chartMap.comp_left (lastTimeLinear N)).mono (subset_univ _)
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let ι : A × S → Coords N × (Canon.TopologicalSimplex b.len × A) := fun z ↦
    (z.2.1.1, (z.2.1.2, z.1))
  have hι : Continuous ι := by fun_prop
  have hj : ∀ j, Continuous fun z : A × S ↦ lieIter V g j (ι z) := fun j ↦
    (isSmoothAlongFibres_lieIter hg hV hW₂ j).continuousOn.comp_continuous hι
      fun z ↦ hSW z.2.2
  have hlab : Continuous fun z : A × S ↦
      (value x ⟨inclPoint N z.2.1, hSx _ z.2.2⟩).2.2 :=
    (((x.str : TangentField labelType x.family.total).continuous_value.comp
      (((continuous_inclPoint N).comp (continuous_subtype_val.comp continuous_snd)).subtype_mk
        fun z : A × S ↦ hSx _ z.2.2)).snd.snd)
  have h0 : ∀ j (q : S), lieIter V g j (ι (0, q)) =
      lieIter (fun p ↦ f p 1) lastTimeCoord j q.1 := fun j q ↦ by
    have h := congrFun (lieIter_comp_param V g
      (fun s : Canon.TopologicalSimplex b.len ↦ (s, (0 : A))) j) q.1
    have e : (fun p : Coords N × Canon.TopologicalSimplex b.len ↦ g (p.1, (p.2, (0 : A)))) =
        lastTimeCoord := funext fun p ↦ by simp [g, Move.chartMap, hF0, lastTimeCoord]
    rw [e] at h
    exact h.symm
  have hev : ∀ q ∈ (univ : Set S), ∀ᶠ z in 𝓝 ((0 : A), q), IsGoodJet (lieIter V g 1 (ι z))
      (lieIter V g 2 (ι z)) (lieIter V g 3 (ι z))
      (value x ⟨inclPoint N z.2.1, hSx _ z.2.2⟩).2.2 := fun q _ ↦ by
    refine (((hj 1).prodMk ((hj 2).prodMk ((hj 3).prodMk hlab))).continuousAt).eventually
      (isOpen_setOf_isGoodJet.eventually_mem ?_)
    show IsGoodJet (lieIter V g 1 (ι (0, q))) (lieIter V g 2 (ι (0, q)))
      (lieIter V g 3 (ι (0, q))) (value x ⟨inclPoint N q.1, hSx _ q.2⟩).2.2
    obtain ⟨e₁, e₂, e₃⟩ := lieIter_lastTimeCoord f q.1
    rw [h0, h0, h0, e₁, e₂, e₃]
    exact hSv _ q.2 _
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun c (q : S) ↦ IsGoodJet (lieIter V g 1 (ι (c, q))) (lieIter V g 2 (ι (c, q)))
      (lieIter V g 3 (ι (c, q))) (value x ⟨inclPoint N q.1, hSx _ q.2⟩).2.2) hev] with c hc q hq h
  exact hc ⟨q, hq⟩ trivial

/-- **Finite order in a box.** -/
theorem OrbitBox.exists_finiteOrderStep (hN : IsChartBound x.family N)
    (hf : IsFrameExtension x W f) {S : Set (Coords N × Canon.TopologicalSimplex b.len)}
    (hS : IsCompact S) (hSW : S ⊆ W) (hSx : ∀ q ∈ S, inclPoint N q ∈ x.family.total)
    (hSv : ∀ q ∈ S, IsOrbitValidAt x f q)
    {U : Set (Coords N × Canon.TopologicalSimplex b.len)} (hU : IsOpen U)
    (hcrit : criticalSet x N ⊆ U) (B : OrbitBox x W f) {R : ℝ} (hR : R < B.radius)
    {P₁ : Set (Canon.TopologicalSimplex b.len)} (hP₁ : IsCompact P₁) (hP₁B : P₁ ⊆ B.params)
    (hbd : ∀ s ∈ P₁, ∀ j, s j ≠ 0) :
    ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y)
      (F : Move 2 N (Canon.TopologicalSimplex b.len))
      (W' : Set (Coords N × Canon.TopologicalSimplex b.len))
      (f' : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N) (r : ℕ),
      G.FixesOver {s | ∃ j, s j = 0} ∧ IsMovedExtension F x W f y W' f' ∧
      criticalSet y N ⊆ (fun q ↦ (F.chartMap q, q.2)) '' U ∧
      (∀ q ∈ S, IsOrbitValidAt y f' (F.chartMap q, q.2)) ∧
      ∀ q ∈ B.square R P₁,
        ∃ i ≤ r, lieIter (fun p ↦ f' p 1) lastTimeCoord (i + 1) (F.chartMap q, q.2) ≠ 0 := by
  let C := B.square R P₁
  have hC : IsCompact C := B.isCompact_square hR hP₁ hP₁B
  have hCd : ∀ q ∈ C, q ∈ W ∧ inclPoint N q ∈ x.family.total ∧ q.2 ∈ P₁ := by
    rintro _ ⟨q, hq, rfl⟩
    have hq' := prod_mono (closedBall_subset_ball hR) hP₁B hq
    exact ⟨B.domain_subset (B.mem_domain q hq'), B.mem_total q hq', hq.2⟩
  obtain ⟨lo, hi, hlo, hhi, hwin⟩ := exists_timeWindow hC fun q hq ↦ (hCd q hq).2.1
  obtain ⟨K, F, hF0, hfit, ⟨Kt, hKt, hKtbox, hsupp⟩, hmove⟩ :=
    exists_finiteOrderMove x.family hN 1 lo hi hlo hhi hf.1
      (hf.2.1.comp_left (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Coords N) 1))
      hC (fun q hq ↦ (hCd q hq).1) (fun q hq ↦ (hCd q hq).2.1) hwin
      (fun q hq ↦ (linearIndependent_extension hf (hCd q hq).1 (hCd q hq).2.1).ne_zero 1)
      (r := N + 2 + b.len + 1) (Nat.lt_succ_self _)
      fun q hq ⟨j, hj⟩ ↦ absurd hj (hbd _ (hCd q hq).2.2 j)
  obtain ⟨η, hη, hcritη⟩ := exists_criticalSet_moved hN hU hcrit hKt hKtbox
  obtain ⟨ρ, hρ, hρball⟩ := Metric.eventually_nhds_iff.1
    ((eventually_norm_fibreDeriv_lt F hF0 hKt hKtbox hsupp hη).and
      (eventually_forall_isGoodJet_moved hf F hF0 hS hSW hSx hSv))
  obtain ⟨c, hc0, hc, hfin⟩ := hmove ρ hρ
  obtain ⟨G₀, -, hG₀⟩ := Tower.exists_moveDeformation x F hF0 hfit c
  let w := Tower.scaledValues c (ContinuousMap.id _)
    (ContinuousMap.const (Canon.TopologicalSimplex b.len) (1 : unitInterval))
  have hw : ∀ s, w s = (s, c s) := fun s ↦ Prod.ext rfl (one_smul ℝ (c s))
  obtain ⟨hF', heq⟩ := exists_moveField_eq
    (show pullField (ContinuousMap.id _) x = x from
      StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl) (hfit b w)
  revert G₀
  rw [heq]
  intro G₀ hG₀
  obtain ⟨W', f', hM, hlab⟩ := exists_isMovedExtension hf hF'
  have hfun : (fun p : Coords N × Canon.TopologicalSimplex b.len ↦ ((F.pull w).chartMap p).2 1) =
      fun p ↦ (F.chartMap (p.1, (p.2, c p.2))).2 1 := funext fun p ↦ by
    show (p.1 + F.change (p.1, w p.2)).2 1 = _
    rw [hw]
    rfl
  refine ⟨_, G₀, F.pull w, W', f', N + 2 + b.len + 1, fun s hs Q hQ ↦
    hG₀ Q {s} (fun t ht ↦ hc0 t (mem_singleton_iff.1 ht ▸ hs))
      fun t ht ↦ (mem_singleton_iff.1 ht).symm ▸ hQ, hM, fun q' hq' ↦ ?_, fun q hq ↦ ?_,
    fun q hq ↦ ?_⟩
  · obtain ⟨q, hq, e⟩ := hcritη (F.pull w) hF'
      (fun q hq ↦ by
        show F.change (q.1, w q.2) = 0
        rw [hw]
        exact hsupp _ _ _ hq)
      (fun q hq ↦ by
        show ‖fibreDeriv F.change (q.1, w q.2)‖ < η
        rw [hw]
        exact (hρball (y := c q.2) (by simpa using hc q.2)).1 q hq)
      q' hq'
    exact ⟨q, hq, e⟩
  · refine (hM.isOrbitValidAt_iff (hSW hq)).2 fun h ↦ ?_
    have hgood := (hρball (y := c q.2) (by simpa using hc q.2)).2 q hq (hSx q hq)
    have e := fun j ↦ congrFun (lieIter_comp_param
      (fun p : Coords N × (Canon.TopologicalSimplex b.len × (Fin K → ℝ)) ↦ f (p.1, p.2.1) 1)
      (fun p ↦ (F.chartMap p).2 1) (fun s ↦ (s, c s)) j) q
    rw [hfun, e 1, e 2, e 3, hlab q (hSx q hq) h]
    exact hgood
  · obtain ⟨i, hi', hne⟩ := hfin q hq
    refine ⟨i, hi', ?_⟩
    rw [← hM.lieIter_eq q (hCd q hq).1 (i + 1), hfun]
    exact hne

end CobordismLow.DimensionTwo.Framed
