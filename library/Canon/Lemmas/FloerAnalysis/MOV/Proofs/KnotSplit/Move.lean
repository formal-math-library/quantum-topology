/-
Cuts moved into each other by flows which keep a knot.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotSplit.Field

/-!
# Moves by flows which keep a knot

Two cuts of one field which divide its zeros in the same way are carried into one another by the
flow of a multiple of the field.  If the field is tangent to a knot and vanishes at its two
distinguished points, this flow carries the knot to itself and fixes the two points.

## Main definitions

* `FloerAnalysis.KnotSplit.IsKnotMovable K U V`: flows of fields tangent to the knot, zero at
  the two points, carry `U` to `V`.

## Main results

* `FloerAnalysis.KnotSplit.exists_smul_flow_image_eq`: the multiple of the field.
* `FloerAnalysis.KnotSplit.IsKnotMovable.exists_diffeomorph`: the effect on the knot.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.KnotSplit

/-- A continuous real function without zeros on a preconnected set has one sign there. -/
theorem neg_iff_of_isPreconnected {α : Type*} [TopologicalSpace α] {S : Set α}
    (hS : IsPreconnected S) {g : α → ℝ} (hg : ContinuousOn g S) (h0 : ∀ x ∈ S, g x ≠ 0) {x y : α}
    (hx : x ∈ S) (hy : y ∈ S) : g x < 0 ↔ g y < 0 := by
  suffices key : ∀ {x y}, x ∈ S → y ∈ S → g x < 0 → g y < 0 from ⟨key hx hy, key hy hx⟩
  intro x y hx hy hlt
  by_contra! hge
  obtain ⟨u, hu, hu0⟩ := hS.intermediate_value hx hy hg ⟨hlt.le, hge⟩
  exact h0 u hu hu0

section Cut

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]
  {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M} {h h' : M → ℝ}

/-- Cuts of a field with converging orbits which divide its zeros in the same way are carried
into one another by the flow of a smooth multiple of the field. -/
theorem exists_smul_flow_image_eq
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hφ : IsFlowOf φ X)
    (hbot : ∀ x, ∃ a, X a = 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 a))
    (htop : ∀ x, ∃ b, X b = 0 ∧ Tendsto (fun t => φ t x) atTop (𝓝 b))
    (hh : IsFlowCut X h) (hh' : IsFlowCut X h') (hz : ∀ p, X p = 0 → (h p < 0 ↔ h' p < 0)) :
    ∃ (k : M → ℝ) (ψ : ℝ → M → M), ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ k ∧
      IsFlowOf ψ (fun x => k x • X x) ∧ ψ 1 '' {x | h x < 0} = {x | h' x < 0} := by
  set D := IsFlowCut.crossed φ h
  have hpos : ∀ {g : M → ℝ}, IsFlowCut X g → ∀ {p}, X p = 0 → (0 < g p ↔ ¬g p < 0) :=
    fun hg _ hp => ⟨fun a => a.asymm, fun a => lt_of_le_of_ne (not_lt.1 a)
      (hg.ne_zero_of_field_eq_zero hp).symm⟩
  have hD : IsFlowCut.crossed φ h' = D := by
    ext x
    obtain ⟨a, ha, hta⟩ := hbot x
    obtain ⟨b, hb, htb⟩ := htop x
    rw [hh'.mem_crossed_iff hφ ha hb hta htb, hh.mem_crossed_iff hφ ha hb hta htb, hz a ha,
      hpos hh hb, hz b hb, ← hpos hh' hb]
  set T : M → ℝ := fun x => IsFlowCut.crossTime φ h x - IsFlowCut.crossTime φ h' x
  have hTs : ∀ x ∈ D, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ T x := fun x hx =>
    (hh.contMDiffAt_crossTime hφ hx).2.sub (hh'.contMDiffAt_crossTime hφ (hD.symm ▸ hx)).2
  have hTinv : ∀ x ∈ D, ∀ s, T (φ s x) = T x := fun x hx s => by
    simp only [T, (hh.crossTime_flow hφ hx s).2, (hh'.crossTime_flow hφ (hD.symm ▸ hx) s).2]
    ring
  have hZD : {x | h x = 0} ⊆ D := fun x hx => ⟨0, by rwa [hφ.map_zero]⟩
  -- the segments of the orbits between the two levels
  set S : Set M := (fun q : ℝ × M => φ (q.1 * T q.2) q.2) '' (Icc 0 1 ×ˢ {x | h x = 0})
  have hS : IsCompact S :=
    (isCompact_Icc.prod (isClosed_eq hh.contMDiff.continuous continuous_const).isCompact)
      |>.image_of_continuousOn <| hφ.continuous.comp_continuousOn
        ((continuousOn_fst.mul (ContinuousOn.comp (g := T)
          (fun x hx => (hTs x (hZD hx)).continuousAt.continuousWithinAt)
          continuousOn_snd fun q hq => hq.2)).prodMk continuousOn_snd)
  have hDo : IsOpen D := isOpen_iff_mem_nhds.2 fun x hx => (hh.contMDiffAt_crossTime hφ hx).1
  obtain ⟨C, hC, hSC, hCD⟩ := exists_compact_between hS hDo <| by
    rintro _ ⟨q, hq, rfl⟩
    exact (hh.crossTime_flow hφ (hZD hq.2) _).1
  obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 n)
    (isOpen_interior (s := C)).isClosed_compl hS.isClosed
      (disjoint_left.2 fun y hy hyS => hy (hSC hyS)) (n := (⊤ : ℕ∞))
  let k : M → ℝ := fun x => ρ x * T x
  have hk : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ k := contMDiff_of_tsupport fun y hy =>
    ρ.contMDiff.contMDiffAt.mul (hTs y (hCD (closure_minimal
      (fun z (hz : ρ z ≠ 0) => by_contra fun hzC => hz (hρ0 fun hzi => hzC (interior_subset hzi)))
      hC.isClosed (tsupport_mul_subset_left hy))))
  have hY := hk.smul_section hX
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf (X := fun x => k x • X x) hY
  -- the level is carried onto the other level
  have hmove : ∀ x, h x = 0 → ψ 1 x = φ (T x) x := by
    intro x hx
    have hcurve : IsMIntegralCurveOn (I := 𝓡 n) (fun u => φ (u * T x) x)
        (fun y => k y • X y) (Ioo (0 : ℝ) 1) := by
      intro u hu
      have hk' : k (φ (u * T x) x) = T x := by
        simp only [k, hTinv x (hZD hx)]
        rw [show ρ (φ (u * T x) x) = 1 from hρ1 ⟨(u, x), ⟨⟨hu.1.le, hu.2.le⟩, hx⟩, rfl⟩, one_mul]
      refine ((((hφ.isIntegralCurve x).comp_mul (T x)) u).congr_mfderiv ?_).hasMFDerivWithinAt
      simp [hk']
      rfl
    have heq : EqOn (fun u => φ (u * T x) x) (fun u => ψ u x) (Ioo 0 1) := by
      intro u hu
      have hc : IsMIntegralCurveOn (I := 𝓡 n)
          (fun v => ψ (v - u) (φ (u * T x) x)) (fun y => k y • X y) (Ioo (0 : ℝ) 1) :=
        ((isMIntegralCurve_comp_sub (dt := u)).2 (hψ.isIntegralCurve _)).isMIntegralCurveOn _
      have h3 := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless hu (hY.of_le (by simp))
        hcurve hc (by simp [hψ.map_zero])
      have h0 : ψ (-u) (φ (u * T x) x) = x := by
        refine tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ)) (f := fun v => φ (v * T x) x) ?_ ?_
        · have hc' : Continuous fun v => ψ (v - u) (φ (u * T x) x) :=
            hψ.continuous.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
          have := (hc'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          simp only [zero_sub] at this
          exact this.congr' (Eventually.mono (Ioo_mem_nhdsGT one_pos) fun v hv => (h3 hv).symm)
        · have hc' : Continuous fun v => φ (v * T x) x :=
            hφ.continuous.comp ((continuous_id.mul continuous_const).prodMk continuous_const)
          simpa [hφ.map_zero] using
            (hc'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      calc φ (u * T x) x = ψ u (ψ (-u) (φ (u * T x) x)) := (hψ.apply_neg _ _).symm
        _ = ψ u x := by rw [h0]
    have := heq.closure (hφ.continuous.comp ((continuous_id.mul continuous_const).prodMk
      continuous_const)) (hψ.continuous.comp (continuous_id.prodMk continuous_const))
    rw [closure_Ioo zero_ne_one] at this
    simpa using (this (right_mem_Icc.2 zero_le_one)).symm
  have hiff : ∀ x, h' (ψ 1 x) = 0 ↔ h x = 0 := by
    refine fun x => ⟨fun h'x => ?_, fun hx => ?_⟩
    · have hy : ψ 1 x ∈ D := hD ▸ ⟨0, by rwa [hφ.map_zero]⟩
      set y := φ (-IsFlowCut.crossTime φ h (ψ 1 x)) (ψ 1 x)
      have hy0 : h y = 0 := IsFlowCut.apply_crossTime hy
      have h'0 : IsFlowCut.crossTime φ h' (ψ 1 x) = 0 :=
        hh'.crossTime_eq hφ (by simpa [hφ.map_zero] using h'x)
      have e : ψ 1 y = ψ 1 x := by
        rw [hmove y hy0, hTinv _ hy]
        simp only [T, h'0, sub_zero, y, hφ.apply_neg]
      have := congrArg (ψ (-1)) e
      rw [hψ.neg_apply, hψ.neg_apply] at this
      exact this ▸ hy0
    · have h0 : IsFlowCut.crossTime φ h x = 0 :=
        hh.crossTime_eq hφ (by simpa [hφ.map_zero] using hx)
      rw [hmove x hx]
      simpa [T, h0] using IsFlowCut.apply_crossTime (φ := φ) (h := h') (hD.symm ▸ hZD hx)
  -- the sides agree, as they do at the zeros
  have hsign : ∀ x, h' (ψ 1 x) < 0 ↔ h x < 0 := by
    intro x
    rcases eq_or_ne (h x) 0 with heq | hne
    · simp [(hiff x).2 heq, heq]
    obtain ⟨J, hJ, h0J, hJne, p, hp, hlim⟩ : ∃ J : Set ℝ, IsPreconnected J ∧ 0 ∈ J ∧
        (∀ t ∈ J, h (φ t x) ≠ 0) ∧ ∃ p, X p = 0 ∧ p ∈ closure ((fun t => φ t x) '' J) := by
      rcases hne.lt_or_gt with hlt | hgt
      · obtain ⟨a, ha, hta⟩ := hbot x
        refine ⟨Iic 0, isPreconnected_Iic, self_mem_Iic, fun t ht h0 => ?_, a, ha,
          mem_closure_of_tendsto hta (Eventually.mono (Iic_mem_atBot 0) fun _ ht =>
            mem_image_of_mem _ ht)⟩
        rcases (mem_Iic.1 ht).eq_or_lt with rfl | ht'
        · rw [hφ.map_zero] at h0; exact hne h0
        · have := hh.pos_of_lt hφ h0.ge ht'
          rw [hφ.map_zero] at this
          exact hlt.asymm this
      · obtain ⟨b, hb, htb⟩ := htop x
        refine ⟨Ici 0, isPreconnected_Ici, self_mem_Ici, fun t ht h0 => ?_, b, hb,
          mem_closure_of_tendsto htb (Eventually.mono (Ici_mem_atTop 0) fun _ ht =>
            mem_image_of_mem _ ht)⟩
        rcases (mem_Ici.1 ht).eq_or_lt with rfl | ht'
        · rw [hφ.map_zero] at h0; exact hne h0
        · exact (hh.pos_of_lt hφ (s := 0) (t := t) (x := x)
            (by rw [hφ.map_zero]; exact hgt.le) ht').ne' h0
    have hcφ : Continuous fun t => φ t x :=
      hφ.continuous.comp (continuous_id.prodMk continuous_const)
    have hP : IsPreconnected (insert p ((fun t => φ t x) '' J)) :=
      (hJ.image _ hcφ.continuousOn).subset_closure (subset_insert _ _)
        (insert_subset hlim subset_closure)
    have hxP : x ∈ insert p ((fun t => φ t x) '' J) := Or.inr ⟨0, h0J, hφ.map_zero x⟩
    have hne' : ∀ y ∈ insert p ((fun t => φ t x) '' J), h y ≠ 0 := by
      rintro y (rfl | ⟨t, ht, rfl⟩)
      exacts [hh.ne_zero_of_field_eq_zero hp, hJne t ht]
    rw [neg_iff_of_isPreconnected hP (g := fun y => h' (ψ 1 y))
        (hh'.contMDiff.continuous.comp (hψ.continuous.comp
          (continuous_const.prodMk continuous_id))).continuousOn
        (fun y hy h0 => hne' y hy ((hiff y).1 h0)) hxP (mem_insert p _),
      neg_iff_of_isPreconnected hP hh.contMDiff.continuous.continuousOn hne' hxP (mem_insert p _),
      hψ.eq_self_of_field_eq_zero hY (show k p • X p = 0 by rw [hp, smul_zero]) 1, hz p hp]
  refine ⟨k, ψ, hk, hψ, ?_⟩
  ext y
  refine ⟨?_, fun hy => ⟨ψ (-1) y, ?_, hψ.apply_neg _ _⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact (hsign x).2 hx
  · refine (hsign _).1 ?_
    rwa [hψ.apply_neg]

end Cut

variable {M : ClosedOrientedManifold 3} {K : Circle → M.carrier}

/-- A chain of times-one maps of flows of fields tangent to the knot and zero at its two points
carries `U` onto `V`. -/
def IsKnotMovable (K : Circle → M.carrier) (U V : Set M.carrier) : Prop :=
  Relation.ReflTransGen (fun A B => ∃ (ψ : ℝ → M.carrier → M.carrier)
    (Y : M.carrier → EuclideanSpace ℝ (Fin 3)),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧
        IsTangentField K Y ∧ Y (K 1) = 0 ∧ Y (K (-1)) = 0 ∧ IsFlowOf ψ Y ∧ ψ 1 '' A = B) U V

namespace IsKnotMovable

/-- A move keeping the knot is a move by flows. -/
theorem isFlowMovable {U V : Set M.carrier} (h : IsKnotMovable K U V) : IsFlowMovable 3 U V :=
  Relation.ReflTransGen.mono (fun _ _ ⟨ψ, Y, hY, _, _, _, hψ, e⟩ => ⟨ψ, Y, hY, hψ, e⟩) _ _ h

/-- Moves keeping the knot compose. -/
theorem trans {U V W : Set M.carrier} (h : IsKnotMovable K U V) (h' : IsKnotMovable K V W) :
    IsKnotMovable K U W := Relation.ReflTransGen.trans h h'

/-- The reversed flows move back. -/
theorem symm {U V : Set M.carrier} (h : IsKnotMovable K U V) : IsKnotMovable K V U := by
  refine Relation.ReflTransGen.head_induction_on h .refl fun {A B} hAB _ hBV => hBV.tail ?_
  obtain ⟨ψ, Y, hY, hT, h1, h2, hψ, rfl⟩ := hAB
  refine ⟨fun t => ψ (-t), fun x => -Y x, hY.neg_section, fun z => ?_, neg_eq_zero.2 h1,
    neg_eq_zero.2 h2, hψ.reverse, ?_⟩
  · obtain ⟨u, hu⟩ := hT z
    exact ⟨-u, by rw [map_neg, hu]⟩
  · rw [image_image]
    simp [hψ.neg_apply]

/-- A move keeping the knot is carried out by one diffeomorphism, which maps the knot onto
itself and fixes its two points. -/
theorem exists_diffeomorph (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    {U V : Set M.carrier} (h : IsKnotMovable K U V) :
    ∃ e : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier, e '' U = V ∧ e '' range K = range K ∧
      e (K 1) = K 1 ∧ e (K (-1)) = K (-1) := by
  induction h with
  | refl => exact ⟨Diffeomorph.refl _ _ _, by simp, by simp, rfl, rfl⟩
  | @tail A B _ hAB ih =>
    obtain ⟨e, he, heK, he1, he2⟩ := ih
    obtain ⟨ψ, Y, hY, hT, h1, h2, hψ, rfl⟩ := hAB
    refine ⟨e.trans (hψ.timeDiffeo 1), ?_, ?_, ?_, ?_⟩
    · rw [Diffeomorph.coe_trans, image_comp, he]; rfl
    · rw [Diffeomorph.coe_trans, image_comp, heK]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
        exact flow_mem_range_knot hK hY hψ hT 1 z
      · rintro _ ⟨z, rfl⟩
        exact ⟨ψ (-1) (K z), flow_mem_range_knot hK hY hψ hT (-1) z, hψ.apply_neg _ _⟩
    · show ψ 1 (e (K 1)) = K 1
      rw [he1, hψ.eq_self_of_field_eq_zero hY h1]
    · show ψ 1 (e (K (-1))) = K (-1)
      rw [he2, hψ.eq_self_of_field_eq_zero hY h2]

end IsKnotMovable

/-- Cuts of a pseudo-gradient tangent to the knot which divide its zeros in the same way are
moved into each other keeping the knot. -/
theorem _root_.FloerAnalysis.IsKnotHeight.isKnotMovable {f : M.carrier → ℝ} (hf : IsKnotHeight K f)
    (hm : IsMorseFunction (𝓡 3) f)
    {X : M.carrier → EuclideanSpace ℝ (Fin 3)} (hX : IsPseudoGradient f X)
    (hT : IsTangentField K X) {h h' : M.carrier → ℝ} (hh : IsFlowCut X h) (hh' : IsFlowCut X h')
    (hz : ∀ p, IsCriticalPoint (𝓡 3) f p → (h p < 0 ↔ h' p < 0)) :
    IsKnotMovable K {x | h x < 0} {x | h' x < 0} := by
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX.contMDiff_field
  have hψ := hX.isLyapunovFlow hm hφ
  obtain ⟨k, ψ, hk, hflow, e⟩ := exists_smul_flow_image_eq hX.contMDiff_field hφ
    (fun x => by
      obtain ⟨a, ha, hal⟩ := hψ.reverse.exists_tendsto x
      exact ⟨a, ha, by simpa [comp_def] using hal.comp tendsto_neg_atBot_atTop⟩)
    (fun x => hψ.exists_tendsto x) hh hh' fun p hp => hz p (hX.eq_zero_iff.1 hp)
  refine .single ⟨ψ, fun x => k x • X x, hk.smul_section hX.contMDiff_field, fun z => ?_,
    by simp [hX.eq_zero _ hf.source_critical], by simp [hX.eq_zero _ hf.sink_critical], hflow, e⟩
  obtain ⟨u, hu⟩ := hT z
  exact ⟨k (K z) • u, by rw [map_smul, hu]⟩

end FloerAnalysis.KnotSplit

end
