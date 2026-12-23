/-
Two cuts of one field with the same signs are moved into each other with compact support.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Basic

/-!
# Cuts that agree outside a compact set

On a manifold that need not be compact let every orbit of a field tend in both directions to a
zero or leave every compact set.  Two cuts of the field with the same signs at the zeros and
outside a compact set are then carried into each other by a flow with compact support: their
levels meet the same orbits, and the points outside a compact set are not moved.

## Main definitions

* `Sutured.Moves.HasEndLimits X φ`: each orbit tends to a zero or leaves the compact sets.

## Main results

* `Sutured.Moves.HasEndLimits.isCompactlyMovable`: the move between the cuts.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

open Canon Canon.IsFlowCut

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] {X : P → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → P → P}

/-- Every orbit tends, in each of the two directions, to a zero of the field or leaves every
compact set. -/
def HasEndLimits (X : P → EuclideanSpace ℝ (Fin 3)) (φ : ℝ → P → P) : Prop :=
  ∀ x, ((∃ a, X a = 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 a)) ∨
      Tendsto (fun t => φ t x) atBot (cocompact P)) ∧
    ((∃ b, X b = 0 ∧ Tendsto (fun t => φ t x) atTop (𝓝 b)) ∨
      Tendsto (fun t => φ t x) atTop (cocompact P))

namespace HasEndLimits

variable {h h' : P → ℝ} (hlim : HasEndLimits X φ)
include hlim

omit [IsManifold (𝓡 3) ∞ P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] in
/-- Two continuous functions with the same signs at the zeros and outside a compact set have in
the end the same sign along every orbit. -/
theorem eventually_sign (hc : Continuous h) (hc' : Continuous h')
    (hz : ∀ p, X p = 0 → h p ≠ 0 ∧ h' p ≠ 0 ∧ (h p < 0 ↔ h' p < 0))
    (hend : ∀ᶠ y in cocompact P, (h y < 0 ↔ h' y < 0) ∧ (h y = 0 ↔ h' y = 0)) (x : P) :
    (∀ᶠ t in atBot, (h (φ t x) < 0 ↔ h' (φ t x) < 0) ∧ (h (φ t x) = 0 ↔ h' (φ t x) = 0)) ∧
      ∀ᶠ t in atTop, (h (φ t x) < 0 ↔ h' (φ t x) < 0) ∧ (h (φ t x) = 0 ↔ h' (φ t x) = 0) := by
  have key : ∀ l : Filter ℝ, ((∃ a, X a = 0 ∧ Tendsto (fun t => φ t x) l (𝓝 a)) ∨
      Tendsto (fun t => φ t x) l (cocompact P)) →
      ∀ᶠ t in l, (h (φ t x) < 0 ↔ h' (φ t x) < 0) ∧ (h (φ t x) = 0 ↔ h' (φ t x) = 0) := by
    rintro l (⟨a, ha, hla⟩ | hl)
    · obtain ⟨h₁, h₂, h₃⟩ := hz a ha
      have t₁ := (hc.tendsto a).comp hla
      have t₂ := (hc'.tendsto a).comp hla
      rcases h₁.lt_or_gt with hn | hp
      · filter_upwards [t₁.eventually (eventually_lt_nhds hn),
          t₂.eventually (eventually_lt_nhds (h₃.1 hn))] with t e₁ e₂
        exact ⟨iff_of_true e₁ e₂, iff_of_false e₁.ne e₂.ne⟩
      · filter_upwards [t₁.eventually (eventually_gt_nhds hp),
          t₂.eventually (eventually_gt_nhds
            (h₂.lt_or_gt.resolve_left fun hn => (h₃.2 hn).asymm hp))] with t e₁ e₂
        exact ⟨iff_of_false e₁.asymm e₂.asymm, iff_of_false e₁.ne' e₂.ne'⟩
    · exact hl.eventually hend
  exact ⟨key _ (hlim x).1, key _ (hlim x).2⟩

omit hlim in
/-- A cut is negative early and positive late on an orbit that crosses it. -/
theorem eventually_neg_pos (hφ : IsFlowOf φ X) (hh : IsFlowCut X h) {x : P}
    (hx : x ∈ crossed φ h) :
    (∀ᶠ t in atBot, h (φ t x) < 0) ∧ ∀ᶠ t in atTop, 0 < h (φ t x) := by
  obtain ⟨s, hs⟩ := hx
  refine ⟨(eventually_lt_atBot s).mono fun t ht => ?_,
    (eventually_gt_atTop s).mono fun t ht => hh.pos_of_lt hφ hs.ge ht⟩
  by_contra hle
  exact (hh.pos_of_lt hφ (not_lt.1 hle) ht).ne' hs

/-- The two levels meet the same orbits. -/
theorem crossed_subset (hφ : IsFlowOf φ X) (hh : IsFlowCut X h) (hh' : IsFlowCut X h')
    (hz : ∀ p, X p = 0 → (h p < 0 ↔ h' p < 0))
    (hend : ∀ᶠ y in cocompact P, (h y < 0 ↔ h' y < 0) ∧ (h y = 0 ↔ h' y = 0)) :
    crossed φ h ⊆ crossed φ h' := fun x hx => by
  obtain ⟨he₁, he₂⟩ := hlim.eventually_sign hh.contMDiff.continuous hh'.contMDiff.continuous
    (fun p hp => ⟨hh.ne_zero_of_field_eq_zero hp, hh'.ne_zero_of_field_eq_zero hp, hz p hp⟩) hend x
  obtain ⟨hn, hp⟩ := eventually_neg_pos hφ hh hx
  obtain ⟨s, hs, hns⟩ := (he₁.and hn).exists
  obtain ⟨t, ht, hpt⟩ := (he₂.and hp).exists
  have h1 : h' (φ s x) < 0 := hs.1.1 hns
  have h2 : 0 < h' (φ t x) := lt_of_le_of_ne (not_lt.1 fun hlt => hpt.asymm (ht.1.2 hlt))
    fun e => hpt.ne' (ht.2.2 e.symm)
  exact intermediate_value_univ s t (hh'.contMDiff.continuous.comp
    (hφ.continuous.comp (continuous_id.prodMk continuous_const))) ⟨h1.le, h2.le⟩

variable [T2Space P] [LocallyCompactSpace P] [SigmaCompactSpace P]

/-- **Two cuts of one field with the same signs at the zeros and outside a compact set are moved
into each other with compact support.** -/
theorem isCompactlyMovable
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) P))
    (hφ : IsFlowOf φ X) (hh : IsFlowCut X h) (hh' : IsFlowCut X h')
    (hz : ∀ p, X p = 0 → (h p < 0 ↔ h' p < 0))
    (hend : ∀ᶠ y in cocompact P, (h y < 0 ↔ h' y < 0) ∧ (h y = 0 ↔ h' y = 0))
    (hflow : ∀ Y : P → EuclideanSpace ℝ (Fin 3),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) P)) →
      (∀ᶠ y in cocompact P, Y y = 0) → ∃ ψ, IsFlowOf ψ Y) :
    IsCompactlyMovable {x | h x < 0} {x | h' x < 0} := by
  have hend' : ∀ᶠ y in cocompact P, (h' y < 0 ↔ h y < 0) ∧ (h' y = 0 ↔ h y = 0) :=
    hend.mono fun y hy => ⟨hy.1.symm, hy.2.symm⟩
  have hD : crossed φ h' = crossed φ h := Subset.antisymm
    (hlim.crossed_subset hφ hh' hh (fun p hp => (hz p hp).symm) hend')
    (hlim.crossed_subset hφ hh hh' hz hend)
  set D := crossed φ h
  obtain ⟨K₀, hK₀, hK₀e⟩ := mem_cocompact.1 hend
  set T : P → ℝ := fun x => crossTime φ h x - crossTime φ h' x
  have hDo : IsOpen D := isOpen_iff_mem_nhds.2 fun x hx => (hh.contMDiffAt_crossTime hφ hx).1
  have hTs : ∀ x ∈ D, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ T x := fun x hx =>
    (hh.contMDiffAt_crossTime hφ hx).2.sub (hh'.contMDiffAt_crossTime hφ (hD.symm ▸ hx)).2
  have hTinv : ∀ x ∈ D, ∀ s, T (φ s x) = T x := fun x hx s => by
    simp only [T, (hh.crossTime_flow hφ hx s).2, (hh'.crossTime_flow hφ (hD.symm ▸ hx) s).2]
    ring
  have hZD : ∀ x, h x = 0 → x ∈ D := fun x hx => ⟨0, by rwa [hφ.map_zero]⟩
  have hT0 : ∀ x, h x = 0 → x ∉ K₀ → T x = 0 := fun x hx hxK => by
    have hx' : h' x = 0 := (hK₀e hxK).2.1 hx
    simp only [T, hh.crossTime_eq hφ (t := 0) (by simpa [hφ.map_zero] using hx),
      hh'.crossTime_eq hφ (t := 0) (by simpa [hφ.map_zero] using hx'), sub_self]
  have hS₀ : IsCompact ({x | h x = 0} ∩ K₀) :=
    hK₀.inter_left (isClosed_eq hh.contMDiff.continuous continuous_const)
  set S : Set P := (fun q : ℝ × P => φ (q.1 * T q.2) q.2) '' (Icc 0 1 ×ˢ ({x | h x = 0} ∩ K₀))
  have hS : IsCompact S := (isCompact_Icc.prod hS₀).image_of_continuousOn <|
    hφ.continuous.comp_continuousOn ((continuousOn_fst.mul (ContinuousOn.comp
      (fun x hx => (hTs x (hZD x hx.1)).continuousAt.continuousWithinAt)
      continuousOn_snd fun q hq => hq.2)).prodMk continuousOn_snd)
  have hSD : S ⊆ D := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hh.crossTime_flow hφ (hZD q.2 hq.2.1) _).1
  obtain ⟨K, hK, hSK, hKD⟩ := exists_compact_between hS hDo hSD
  obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3)
    (isOpen_interior (s := K)).isClosed_compl hS.isClosed
      (disjoint_left.2 fun y hy hyS => hy (hSK hyS))
    (n := (⊤ : ℕ∞))
  let k : P → ℝ := fun x => ρ x * T x
  have hρK : ∀ y, y ∉ K → ρ y = 0 := fun y hy => hρ0 fun hyi => hy (interior_subset hyi)
  have hρsupp : tsupport (ρ : P → ℝ) ⊆ D :=
    (closure_minimal (fun y (hy : ρ y ≠ 0) => by_contra fun hyK => hy (hρK y hyK))
      hK.isClosed).trans hKD
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k := contMDiff_of_tsupport fun y hy =>
    ρ.contMDiff.contMDiffAt.mul (hTs y (hρsupp (tsupport_mul_subset_left hy)))
  let Y : P → EuclideanSpace ℝ (Fin 3) := fun x => k x • X x
  have hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) P) :=
    hk.smul_section hX
  have hYK : ∀ x ∉ K, Y x = 0 := fun x hx => by simp [Y, k, hρK x hx]
  obtain ⟨ψ, hψ⟩ := hflow Y hY (mem_cocompact.2 ⟨K, hK, hYK⟩)
  have hfix : ∀ x, Y x = 0 → ∀ t, ψ t x = x := fun x hx => hψ.eq_self_of_field_eq_zero hY hx
  have hmove : ∀ x, h x = 0 → ψ 1 x = φ (T x) x := by
    intro x hx
    by_cases hxK : x ∈ K₀
    swap
    · rw [hfix x (by simp [Y, k, hT0 x hx hxK]), hT0 x hx hxK, hφ.map_zero]
    have hcurve : IsMIntegralCurveOn (I := 𝓡 3) (fun u => φ (u * T x) x) (fun y => Y y)
        (Ioo (0 : ℝ) 1) := by
      intro u hu
      have hk' : k (φ (u * T x) x) = T x := by
        simp only [k, hTinv x (hZD x hx)]
        rw [show ρ (φ (u * T x) x) = 1 from
          hρ1 ⟨(u, x), ⟨⟨hu.1.le, hu.2.le⟩, hx, hxK⟩, rfl⟩, one_mul]
      have h1 := ((hφ.isIntegralCurve x).comp_mul (T x)) u
      refine (h1.congr_mfderiv ?_).hasMFDerivWithinAt
      simp [Y, hk']
      rfl
    have heq : EqOn (fun u => φ (u * T x) x) (fun u => ψ u x) (Ioo 0 1) := by
      obtain ⟨u₀, hu₀⟩ : ∃ u₀ : ℝ, u₀ ∈ Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
      intro u hu
      have hc : IsMIntegralCurveOn (I := 𝓡 3)
          (fun v => ψ (v - u₀) (φ (u₀ * T x) x)) (fun y => Y y) (Ioo (0 : ℝ) 1) :=
        ((isMIntegralCurve_comp_sub (dt := u₀)).2 (hψ.isIntegralCurve _)).isMIntegralCurveOn _
      have h3 := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless hu₀
        (hY.of_le (by simp)) hcurve hc (by simp [hψ.map_zero])
      have hlim' : ψ (-u₀) (φ (u₀ * T x) x) = x := by
        refine tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ)) (f := fun v => φ (v * T x) x) ?_ ?_
        · have : Continuous fun v => ψ (v - u₀) (φ (u₀ * T x) x) :=
            hψ.continuous.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
          have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          simp only [zero_sub] at this
          refine this.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT one_pos] with v hv using (h3 hv).symm
        · have : Continuous fun v => φ (v * T x) x :=
            hφ.continuous.comp ((continuous_id.mul continuous_const).prodMk continuous_const)
          simpa [hφ.map_zero] using (this.tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      show φ (u * T x) x = ψ u x
      rw [show φ (u * T x) x = ψ (u - u₀) (φ (u₀ * T x) x) from h3 hu,
        show ψ u x = ψ u (ψ (-u₀) (φ (u₀ * T x) x)) by rw [hlim'], ← hψ.map_add]
      simp [sub_eq_add_neg]
    have c1 : Continuous fun u => φ (u * T x) x :=
      hφ.continuous.comp ((continuous_id.mul continuous_const).prodMk continuous_const)
    have c2 : Continuous fun u => ψ u x :=
      hψ.continuous.comp (continuous_id.prodMk continuous_const)
    have := heq.closure c1 c2
    rw [closure_Ioo zero_ne_one] at this
    simpa using (this (right_mem_Icc.2 zero_le_one)).symm
  have hiff : ∀ x, h' (ψ 1 x) = 0 ↔ h x = 0 := by
    intro x
    constructor
    · intro h'x
      have hy : ψ 1 x ∈ D := hD ▸ ⟨0, by rwa [hφ.map_zero]⟩
      set y := φ (-crossTime φ h (ψ 1 x)) (ψ 1 x)
      have hy0 : h y = 0 := apply_crossTime hy
      have : ψ 1 y = ψ 1 x := by
        rw [hmove y hy0, hTinv _ hy]
        simp only [y, T, hh'.crossTime_eq hφ (x := ψ 1 x) (t := 0)
          (by simpa [hφ.map_zero] using h'x),
          sub_zero, hφ.apply_neg]
      have e := congrArg (ψ (-1)) this
      rw [hψ.neg_apply, hψ.neg_apply] at e
      exact e ▸ hy0
    · intro hx
      have h0 : crossTime φ h x = 0 := hh.crossTime_eq hφ (by simpa [hφ.map_zero] using hx)
      rw [hmove x hx]
      simpa [T, h0] using apply_crossTime (φ := φ) (h := h') (x := x) (hD.symm ▸ hZD x hx)
  -- the signs along an orbit are carried along, as they are in the end
  have hc₁ : Continuous fun y => h' (ψ 1 y) := hh'.contMDiff.continuous.comp
    (hψ.continuous.comp (continuous_const.prodMk continuous_id))
  have hsame : ∀ p, X p = 0 → (h' (ψ 1 p) < 0 ↔ h p < 0) := fun p hp => by
    rw [hfix p (by simp [Y, hp])]
    exact (hz p hp).symm
  have hendψ : ∀ᶠ y in cocompact P,
      (h' (ψ 1 y) < 0 ↔ h y < 0) ∧ (h' (ψ 1 y) = 0 ↔ h y = 0) := by
    filter_upwards [mem_cocompact.2 ⟨K, hK, Subset.rfl⟩, hend'] with y hy hy'
    rwa [hfix y (hYK y hy)]
  have hsign : ∀ x, h' (ψ 1 x) < 0 ↔ h x < 0 := by
    intro x
    obtain ⟨he₁, he₂⟩ := hlim.eventually_sign hc₁ hh.contMDiff.continuous
      (fun p hp => ⟨fun e => hh.ne_zero_of_field_eq_zero hp ((hiff p).1 e),
        hh.ne_zero_of_field_eq_zero hp, hsame p hp⟩) hendψ x
    have hco : Continuous fun t => φ t x :=
      hφ.continuous.comp (continuous_id.prodMk continuous_const)
    have key : ∀ J : Set ℝ, IsPreconnected J → 0 ∈ J → (∀ t ∈ J, h (φ t x) ≠ 0) →
        ∀ t ∈ J, (h' (ψ 1 (φ t x)) < 0 ↔ h (φ t x) < 0) → (h' (ψ 1 x) < 0 ↔ h x < 0) := by
      intro J hJ h0J hne t htJ heq
      have aux : ∀ G : P → ℝ, Continuous G → (∀ s ∈ J, G (φ s x) ≠ 0) →
          (G x < 0 ↔ G (φ t x) < 0) := fun G hG hGne => by
        have e0 : G (φ 0 x) = G x := by rw [hφ.map_zero]
        refine ⟨fun h0 => ?_, fun h0 => ?_⟩
        · by_contra hc
          obtain ⟨s, hs, hs0⟩ := hJ.intermediate_value h0J htJ (hG.comp hco).continuousOn
            (show (0 : ℝ) ∈ Icc (G (φ 0 x)) (G (φ t x)) from ⟨e0 ▸ h0.le, not_lt.1 hc⟩)
          exact hGne s hs hs0
        · by_contra hc
          obtain ⟨s, hs, hs0⟩ := hJ.intermediate_value htJ h0J (hG.comp hco).continuousOn
            (show (0 : ℝ) ∈ Icc (G (φ t x)) (G (φ 0 x)) from ⟨h0.le, e0 ▸ not_lt.1 hc⟩)
          exact hGne s hs hs0
      rw [aux _ hc₁ fun s hs e => hne s hs ((hiff _).1 e), aux h hh.contMDiff.continuous hne]
      exact heq
    rcases lt_trichotomy (h x) 0 with hlt | heq | hgt
    · obtain ⟨t, ht, ht0⟩ := (he₁.and (eventually_le_atBot (0 : ℝ))).exists
      refine key (Iic 0) isPreconnected_Iic self_mem_Iic (fun s hs h0 => ?_) t ht0 ht.1
      rcases (mem_Iic.1 hs).eq_or_lt with rfl | hs'
      · rw [hφ.map_zero] at h0; linarith
      · have := hh.pos_of_lt hφ h0.ge hs'
        rw [hφ.map_zero] at this; linarith
    · simp [(hiff x).2 heq, heq]
    · obtain ⟨t, ht, ht0⟩ := (he₂.and (eventually_ge_atTop (0 : ℝ))).exists
      refine key (Ici 0) isPreconnected_Ici self_mem_Ici (fun s hs h0 => ?_) t ht0 ht.1
      rcases (mem_Ici.1 hs).eq_or_lt with rfl | hs'
      · rw [hφ.map_zero] at h0; linarith
      · linarith [hh.pos_of_lt hφ (s := 0) (t := s) (x := x)
          (by rw [hφ.map_zero]; exact hgt.le) hs']
  refine .single ⟨ψ, Y, K, hY, hψ, hK, hYK, ?_⟩
  ext y
  refine ⟨?_, fun hy => ⟨ψ (-1) y, ?_, hψ.apply_neg _ _⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact (hsign x).2 hx
  · refine (hsign _).1 ?_
    rw [hψ.apply_neg]
    exact hy

end HasEndLimits

end Sutured.Moves
