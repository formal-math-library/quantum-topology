import Canon.CobordismLow.DimensionOne.Proofs.Open.Follow
import Canon.CobordismLow.DimensionOne.Proofs.Open.PrecedenceReindex

/-!
# The precedence is constant along the sections of crossings

Nearby parameters keep every relation of precedence: a path of the framing is followed, and two
crossings at one point separate along a short path in the direction of the time.  Nested
precedences on the same crossings are equal, so the precedence is locally constant, hence constant
over the simplex.

## Main results

* `CobordismLow.DimensionOne.eventually_before`: nearby parameters keep the precedence.
* `CobordismLow.DimensionOne.before_transportPt_iff`: transport keeps the precedence.
-/

open Set Filter Topology Canon.Bordism

namespace CobordismLow.DimensionOne

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory} {σ : BordismFamily 1 m k a.len}
  {φ : Framing σ.total} {s : Canon.TopologicalSimplex a.len}

/-- The point of a transported crossing is the value of the section. -/
theorem crossingPos_transportPt {p : Lists.Pt (k 0)} (hp : IsCrossing σ φ s p)
    (t : Canon.TopologicalSimplex a.len) :
    crossingPos σ t (transportPt σ φ s t p) = (crossingSection σ p.1.1 ⟨_, hp.mem⟩ t).1 := by
  have := crossingPos_crossingPt σ φ (crossingSection σ p.1.1 ⟨_, hp.mem⟩ t)
  rw [crossingSection_param] at this
  rw [hp.transportPt_eq]
  exact this

/-- The point of a transported crossing depends continuously on the parameter. -/
theorem continuous_crossingPos_transportPt {p : Lists.Pt (k 0)} (hp : IsCrossing σ φ s p) :
    Continuous fun t => crossingPos σ t (transportPt σ φ s t p) := by
  simp only [crossingPos_transportPt hp]
  exact continuous_subtype_val.comp (crossingSection σ p.1.1 ⟨_, hp.mem⟩).continuous

/-- Near a point over an interval the time changes along the framing in the direction of its
sign. -/
theorem eventually_timeComp_pos {p : Point 1 a.len} (hp : p ∈ σ.total)
    (hne : (φ.vec ⟨p, hp⟩ 0).2 0 ≠ 0) :
    ∀ᶠ q in 𝓝 p, ∀ hq : q ∈ σ.total,
      0 < (if isPositive φ ⟨p, hp⟩ then 1 else -1) * (φ.vec ⟨q, hq⟩ 0).2 0 := by
  have hf : Continuous fun q : σ.total =>
      (if isPositive φ ⟨p, hp⟩ then (1 : ℝ) else -1) * (φ.vec q 0).2 0 :=
    continuous_const.mul ((continuous_apply 0).comp (continuous_snd.comp ((continuous_apply 0).comp
      φ.continuous_vec)))
  have h0 : 0 < (if isPositive φ ⟨p, hp⟩ then (1 : ℝ) else -1) * (φ.vec ⟨p, hp⟩ 0).2 0 := by
    simp only [isPositive, decide_eq_true_eq]
    split_ifs with h
    · simpa using h
    · simpa using lt_of_le_of_ne (not_lt.1 h) hne
  have := hf.continuousAt.eventually (lt_mem_nhds h0)
  rw [nhds_subtype_eq_comap, eventually_comap] at this
  exact this.mono fun q hq hqT => hq ⟨q, hqT⟩ rfl

/-- Where the time changes along the framing in one direction it changes so along each path. -/
theorem IsFramingPath.lt_time {γ : ℝ → Canon.Bordism.Ambient 1} {c d ε : ℝ}
    (hγ : IsFramingPath φ s γ (Icc c d)) (hcd : c < d)
    (hpos : ∀ x ∈ Icc c d, ∀ hx : (γ x, s) ∈ σ.total, 0 < ε * (φ.vec ⟨(γ x, s), hx⟩ 0).2 0) :
    ε * (γ c).2 0 < ε * (γ d).2 0 := by
  have hd : ∀ x ∈ interior (Icc c d),
      HasDerivWithinAt (fun y => ε * (γ y).2 0) (ε * (framingVec φ (γ x, s)).2 0)
        (interior (Icc c d)) x := fun x hx => by
    rw [framingVec_of_mem φ (hγ.mem (interior_subset hx))]
    exact ((hγ.hasDerivWithinAt_time (interior_subset hx)).const_mul ε).mono interior_subset
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc c d)
    (fun x hx => ((hγ.hasDerivWithinAt_time hx).const_mul ε).continuousWithinAt) hd (fun x hx => ?_)
    (left_mem_Icc.2 hcd.le) (right_mem_Icc.2 hcd.le) hcd
  rw [framingVec_of_mem φ (hγ.mem (interior_subset hx))]
  exact hpos x (interior_subset hx) _

variable (hσ : HasNoCompactPiece σ)

include hσ

/-- A point which flows to another is not that point. -/
theorem Flows.ne {e e' : Canon.Bordism.Ambient 1} (h : Flows φ s e e') : e ≠ e' := by
  rintro rfl
  obtain ⟨γ, c, d, hcd, hγ, hc, hd⟩ := h
  obtain ⟨C, x, hC, hx⟩ := exists_isMemberCurve (φ := φ) hσ (hγ.mem (left_mem_Icc.2 hcd.le))
  obtain ⟨y, hy, hyx⟩ := hC.exists_of_flows_left ⟨γ, c, d, hcd, hγ, hx.symm, rfl⟩
  exact hy.ne (hC.injective (hx.trans (hc.trans (hd.symm.trans hyx.symm))))

/-- A relation of precedence holds at all nearby parameters. -/
theorem eventually_before {p q : Lists.Pt (k 0)} (h : Before σ φ s p q) :
    ∀ᶠ t in 𝓝 s, Before σ φ t (transportPt σ φ s t p) (transportPt σ φ s t q) := by
  obtain ⟨hp, hq, h⟩ := h
  set P := fun t => crossingPos σ t (transportPt σ φ s t p) with hP
  set Q := fun t => crossingPos σ t (transportPt σ φ s t q) with hQ
  have hPc : Continuous P := continuous_crossingPos_transportPt hp
  have hQc : Continuous Q := continuous_crossingPos_transportPt hq
  have hPs : P s = crossingPos σ s p := by simp only [hP, transportPt_self]
  have hQs : Q s = crossingPos σ s q := by simp only [hQ, transportPt_self]
  have hPm : ∀ t, ((P t).1, t) ∈ σ.total := fun t => (hp.transportPt (t := t)).1
  have hQm : ∀ t, ((Q t).1, t) ∈ σ.total := fun t => (hq.transportPt (t := t)).1
  rcases h with h | ⟨he, ht⟩
  · -- the path is followed and ends near the second crossing
    have hne := h.ne hσ
    obtain ⟨γ, c, d, hcd, hγ, hγc, hγd⟩ := h
    obtain ⟨O₀, O₁, hO₀, hO₁, hpO, hqO, hdisj⟩ :=
        t2_separation (fun e => hne (congrArg Prod.fst e) :
      ((crossingPos σ s p).1, s) ≠ ((crossingPos σ s q).1, s))
    obtain ⟨V, Γ, hV, hcV, hΓ, hpath, hend⟩ := exists_followPath hcd.le hγ
    obtain ⟨W, hW, hshort⟩ := exists_shortPath (φ := φ) hq.1 (hO₁.mem_nhds hqO)
    have hev₁ : ∀ᶠ t in 𝓝 s, P t ∈ V :=
      hPc.continuousAt.eventually (hV.mem_nhds (by rw [hγc] at hcV; rw [hPs]; exact hcV))
    have hE : ContinuousWithinAt (fun t => ((Γ (d, P t), t) : Point 1 a.len))
        {t | P t ∈ V} s := by
      refine ContinuousWithinAt.prodMk ?_ continuousWithinAt_id
      refine ContinuousWithinAt.comp (g := Γ) (hΓ (d, P s) ⟨right_mem_Icc.2 hcd.le,
        hev₁.self_of_nhds, hPm s⟩) (continuousWithinAt_const.prodMk hPc.continuousWithinAt)
        fun t ht => ⟨right_mem_Icc.2 hcd.le, ht, hPm t⟩
    have hEs : Γ (d, P s) = (crossingPos σ s q).1 := by
      rw [hPs]
      have := hend d (right_mem_Icc.2 hcd.le)
      rw [hγc, hγd] at this
      exact this
    have hev₂ : ∀ᶠ t in 𝓝 s, ((Γ (d, P t), t) : Point 1 a.len) ∈ W := by
      refine (hE.continuousAt hev₁).eventually ?_
      change W ∈ 𝓝 (Γ (d, P s), s)
      rw [hEs]
      exact hW
    have hev₃ : ∀ᶠ t in 𝓝 s, Q t ∈ W := hQc.continuousAt.eventually (hQs.symm ▸ hW)
    have hev₄ : ∀ᶠ t in 𝓝 s, P t ∈ O₀ :=
      hPc.continuousAt.eventually (hO₀.mem_nhds (hPs.symm ▸ hpO))
    filter_upwards [hev₁, hev₂, hev₃, hev₄] with t htV htE htQ htO
    refine ⟨hp.transportPt, hq.transportPt, Or.inl ?_⟩
    obtain ⟨hΓc, hΓpath⟩ := hpath (P t) ⟨htV, hPm t⟩
    have hflow : Flows φ t (P t).1 (Γ (d, P t)) := ⟨_, c, d, hcd, hΓpath, hΓc, rfl⟩
    by_cases heq : Γ (d, P t) = (Q t).1
    · exact heq ▸ hflow
    obtain ⟨C, x, hC, hx⟩ := exists_isMemberCurve (φ := φ) hσ (hPm t)
    obtain ⟨z, hz, hzE⟩ := hC.exists_of_flows_left (hx ▸ hflow)
    obtain ⟨δ, c', d', hcd', hδ, hδe, hδO⟩ := hshort (Γ (d, P t), t) htE
      (hzE ▸ hC.mem z) (Q t) htQ (hQm t) rfl heq
    rcases hδe with ⟨hc', hd'⟩ | ⟨hc', hd'⟩
    · have hδz : Flows φ t (C z) (Q t).1 := ⟨δ, c', d', hcd', hδ, hc'.trans hzE.symm, hd'⟩
      obtain ⟨y, hy, hyQ⟩ := hC.exists_of_flows_left hδz
      change Flows φ t (P t).1 (Q t).1
      rw [← hx, ← hyQ]
      exact hC.flows (hz.trans hy)
    · have hδz : Flows φ t (Q t).1 (C z) := ⟨δ, c', d', hcd', hδ, hc', hd'.trans hzE.symm⟩
      obtain ⟨y, hy, hyQ⟩ := hC.exists_of_flows_right hδz
      change Flows φ t (P t).1 (Q t).1
      rw [← hx, ← hyQ]
      refine hC.flows (lt_of_not_ge fun hle => ?_)
      obtain ⟨w, hw, hwx⟩ := (hC.image_Icc_eq hy hcd' hδ (hc'.trans hyQ.symm)
        (hd'.trans hzE.symm)).symm.subset (mem_image_of_mem C ⟨hle, hz.le⟩)
      have := hδO w hw
      rw [hwx, hx] at this
      exact disjoint_left.1 hdisj htO this
  · -- two crossings at one point separate in the direction of the time
    have hsign : isPositive φ ⟨crossingPos σ s p, hp.1⟩ = p.1.2 := hp.2.symm
    obtain ⟨W, hW, hshort⟩ := exists_shortPath (φ := φ) hp.1 (eventually_timeComp_pos hp.1
      (timeComp_ne_zero φ _ (surjectsOntoTimes_of_mem_crossings σ p.1.1 hp.mem)))
    have hev₁ : ∀ᶠ t in 𝓝 s, P t ∈ W := hPc.continuousAt.eventually (hPs.symm ▸ hW)
    have hev₂ : ∀ᶠ t in 𝓝 s, Q t ∈ W :=
      hQc.continuousAt.eventually (hQs.symm ▸ he ▸ hW)
    filter_upwards [hev₁, hev₂] with t htP htQ
    refine ⟨hp.transportPt, hq.transportPt, ?_⟩
    by_cases heq : (P t).1 = (Q t).1
    · refine Or.inr ⟨Prod.ext heq rfl, ?_⟩
      unfold TieLess
      rw [transportPt_mark, transportPt_mark]
      exact ht
    refine Or.inl ?_
    obtain ⟨δ, c, d, hcd, hδ, hδe, hδO⟩ := hshort (P t) htP (hPm t) (Q t) htQ (hQm t) rfl heq
    rcases hδe with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · exact ⟨δ, c, d, hcd, hδ, hc, hd⟩
    · exfalso
      have := hδ.lt_time hcd (ε := if p.1.2 then 1 else -1) fun x hx hx' => by
        have := hδO x hx hx'
        rwa [hsign] at this
      rw [hc, hd] at this
      have hPt : (P t).1.2 0 = (σ.intervals 0).midTime p.1.1 t :=
        congrArg (fun j => (σ.intervals 0).midTime j t) (congrArg Prod.fst (transportPt_mark p))
      have hQt : (Q t).1.2 0 = (σ.intervals 0).midTime q.1.1 t :=
        congrArg (fun j => (σ.intervals 0).midTime j t) (congrArg Prod.fst (transportPt_mark q))
      rw [hPt, hQt] at this
      unfold TieLess at ht
      cases hb : p.1.2 <;> rw [hb] at ht this <;>
        simp only [Bool.false_eq_true, if_false, if_true] at ht this
      · have := (σ.intervals 0).monotone_midTime t ht.le
        linarith
      · have := (σ.intervals 0).monotone_midTime t ht.le
        linarith

/-- Transport along the sections keeps the precedence. -/
theorem before_transportPt_iff (t : Canon.TopologicalSimplex a.len) {p q : Lists.Pt (k 0)}
    (hp : IsCrossing σ φ s p) (hq : IsCrossing σ φ s q) :
    Before σ φ t (transportPt σ φ s t p) (transportPt σ φ s t q) ↔ Before σ φ s p q := by
  have : PreconnectedSpace (Canon.TopologicalSimplex a.len) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  have hloc : IsLocallyConstant fun u =>
      Before σ φ u (transportPt σ φ s u p) (transportPt σ φ s u q) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun u₀ => ?_
    have hpairs : ∀ᶠ u in 𝓝 u₀, ∀ x ∈ crossingPts σ φ u₀, ∀ y ∈ crossingPts σ φ u₀,
        Before σ φ u₀ x y → Before σ φ u (transportPt σ φ u₀ u x) (transportPt σ φ u₀ u y) := by
      simp only [eventually_all_finset]
      intro x _ y _
      by_cases h : Before σ φ u₀ x y
      · exact (eventually_before hσ h).mono fun u hu _ => hu
      · exact Eventually.of_forall fun u h' => absurd h' h
    refine hpairs.mono fun u hu => propext ?_
    have hP : ∀ {v w : Canon.TopologicalSimplex a.len} {x : Lists.Pt (k 0)},
        x ∈ crossingPts σ φ v → transportPt σ φ v w x ∈ crossingPts σ φ w := fun hx =>
      (mem_crossingPts σ φ _).2 ((mem_crossingPts σ φ _).1 hx).transportPt
    have hback : ∀ {v w : Canon.TopologicalSimplex a.len} {x : Lists.Pt (k 0)},
        x ∈ crossingPts σ φ v → transportPt σ φ w v (transportPt σ φ v w x) = x := fun hx => by
      rw [((mem_crossingPts σ φ _).1 hx).transportPt_trans, transportPt_self]
    have h₀ := hσ.isPrecedence (φ := φ) (s := u₀)
    have hcm := (hσ.isPrecedence (φ := φ) (s := u)).comap h₀.injOn_site
      (fun x hx => hP (w := u) hx) (fun x hx => hP (w := u₀) hx) (fun x hx => hback hx)
      (fun x hx => hback hx) (fun x _ => transportPt_mark x)
      fun x hx => ((mem_crossingPts σ φ _).1 hx).crossingLab_transportPt
    rw [h₀.eq_of_le hcm (fun x y hxy =>
        ⟨(h₀.mem hxy).1, (h₀.mem hxy).2, hu x (h₀.mem hxy).1 y (h₀.mem hxy).2 hxy⟩)
      (p := transportPt σ φ s u₀ p) (q := transportPt σ φ s u₀ q), hp.transportPt_trans,
      hq.transportPt_trans]
    exact ⟨fun h => ⟨(mem_crossingPts σ φ _).2 hp.transportPt,
      (mem_crossingPts σ φ _).2 hq.transportPt, h⟩, fun h => h.2.2⟩
  have := hloc.apply_eq_of_preconnectedSpace t s
  simp only [transportPt_self] at this
  exact iff_of_eq this

end CobordismLow.DimensionOne
