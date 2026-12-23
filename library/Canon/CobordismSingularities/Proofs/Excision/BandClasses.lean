import Canon.CobordismSingularities.Proofs.Excision.ConfigMove
import Canon.CobordismSingularities.Proofs.Excision.Product
import Canon.CobordismSingularities.Proofs.Excision.TopWidth

/-!
# Allowed classes of moved configurations with a band

At a point on the wall of the band the weight is that of the label of the top point below, so over
compact times and parameters the points with small top radial lie over top points and in the
collars of their labels.  A move of the times through the adapted coordinates moves a point and
the top point below by the same amount and keeps labels and weights.  So on the moved member the
classes of equal features lie in the collar of one label or off the top stratum and the wall.

## Main results

* `CobordismSingularities.Excision.IsBand.exists_bandWidth`: one width over compact times.
* `CobordismSingularities.Excision.hasAllowedClasses_of_lift`: the classes of a moved member.
* `CobordismSingularities.Excision.exists_lift_of_move`: moves through features lift top points.
-/

open CategoryTheory Simplicial Set Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismLow.Generic (atParam)
open CobordismSingularities.Generic (InLevel adapted IsFeatureMove)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k : ℕ} {X : SingularityShape n (k + 1)} {m m' : ℕ} {K K' : Fin n → ℕ}
  {a : SimplexCategory}

variable {σ : StructuredFamily (fieldStructure (bandType X)) m K a}

/-- Points of the top stratum have no top radial. -/
theorem coordPart_zero_of_top {τ : StructuredFamily (fieldStructure (configType X)) m K a}
    (hτ : IsConfig τ) {q : τ.family.total} (hq : codim (value τ q) = k + 1) :
    coordPart n q.1.1.1 0 = 0 := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 q.2
  refine (hτ β).support q hβ 0 ?_
  rw [hq]
  rintro (h | ⟨h, -⟩) <;> omega

/-- **One width.** When the members of a family have the fixed band, over compact times and
parameters the points with small top radial lie over top points and in the collars of their
labels. -/
theorem IsBand.exists_bandWidth (hb : ∀ s, IsBand (atParam σ s)) (hc : IsConfig (forgetBand σ))
    (hk : k + 1 ≤ n) {T : Set ((Fin n → ℝ) × Canon.TopologicalSimplex a.len)} (hT : IsCompact T)
    (hbox : T ⊆ σ.family.intervals.box) :
    ∃ δ, 0 < δ ∧ ∀ p : σ.family.total, timeParam p.1 ∈ T → coordPart n p.1.1.1 0 ^ 2 ≤ δ →
      ∃ q, LiesBelow (forgetBand σ) q p ∧ ∀ x,
        (value σ q).1.1.ofTopology = ⟨(Fin.last k).succ, x⟩ →
          (p.1.1, value σ p) ∈ bandUpper X x := by
  obtain ⟨δ, hδ, h⟩ := exists_topWidth (σ := forgetBand σ) hc hk hT hbox
    (W := fun x ↦ {p | (p.1.1, value σ p) ∈ bandUpper X x})
    (fun x ↦ (isPointProperty_valuePoint (isOpen_bandUpper X x)).isOpen σ)
    fun p q hp hq x hx ↦ by
      have hlt : codim (value σ p).1 < k + 2 := ((value σ p).1.1.ofTopology.1).isLt
      by_cases hcod : codim (value σ p).1 ≤ k
      · exact Or.inr ⟨hcod, (IsBand.of_atParam hb).wall p q hcod hp
          (collarPoint_eq_of_coords hq.timeParam_eq
            (by rw [hp, coordPart_zero_of_top hc hq.codim_eq]) hq.coord_eq) x hx⟩
      · refine Or.inl ?_
        have e := value_eq_of_coord_eq hc
          (show codim (value σ p).1 = k + 1 by omega) hq.codim_eq
          hq.timeParam_eq.symm fun r hr ↦ (hq.coord_eq r hr).symm
        exact (congrArg (fun v : ConfigValue X ↦ v.1.ofTopology) e :).trans hx
  refine ⟨δ, hδ, fun p hpT hr ↦ ?_⟩
  obtain ⟨⟨q, hq⟩, hW⟩ := h p hpT hr
  exact ⟨q, hq, hW q hq⟩

variable {y : StructuredFamily (fieldStructure (bandType X)) m' K' ⦋0⦌} {E : Type*}
  {φ : Ambient n → E} {d e : ℕ → ℝ}

/-- **Classes of a moved member.** Let a member come from a family with width above the narrow
top width: each of its points from one over the compact times, with the same position, label and
weights, with the top points below moved along.  Then the classes of a feature which determines
the adapted coordinates lie in parts off the top stratum and wall or in the collar of one
label. -/
theorem hasAllowedClasses_of_lift (hy : IsConfig (forgetBand y)) (hd : 0 < d (k + 1))
    {T : Set ((Fin n → ℝ) × Canon.TopologicalSimplex a.len)}
    (hwidth : ∀ p : σ.family.total, timeParam p.1 ∈ T → coordPart n p.1.1.1 0 ^ 2 ≤ d (k + 1) →
      ∃ q, LiesBelow (forgetBand σ) q p ∧ ∀ x,
        (value σ q).1.1.ofTopology = ⟨(Fin.last k).succ, x⟩ → (p.1.1, value σ p) ∈ bandUpper X x)
    (hlift : ∀ p' : y.family.total, p'.1.1 ∈ halfMember y → ∃ p : σ.family.total,
      timeParam p.1 ∈ T ∧ p.1.1.1 = p'.1.1.1 ∧ (value y p').1.1 = (value σ p).1.1 ∧
      (value y p').2 = (value σ p).2 ∧
      (coordPart n p.1.1.1 0 ^ 2 ≤ d (k + 1) → ∀ q, LiesBelow (forgetBand σ) q p →
        ∃ q' : y.family.total, q'.1.1.1 = q.1.1.1 ∧ timeParam q'.1 = timeParam p'.1 ∧
          (value y q').1.1 = (value σ q).1.1))
    (hφ : ∀ u ∈ halfMember y, ∀ u' ∈ halfMember y, u.2 = u'.2 → φ u = φ u' →
      adapted (k + 1) d e (squareCoord n (k + 1) u.1) =
        adapted (k + 1) d e (squareCoord n (k + 1) u'.1)) :
    HasAllowedClasses (bandParts X) y φ := by
  obtain ⟨U, hUo, hUeq⟩ := isOpen_induced_iff.1
    ((isPointProperty_valuePoint (isOpen_bandLower X)).isOpen y)
  choose W hWo hWeq using fun x ↦ isOpen_induced_iff.1
    ((isPointProperty_valuePoint (isOpen_bandUpper X x)).isOpen y)
  refine hasAllowedClasses_of_band (y := forgetBand y) (P := bandParts X y) hy hd hφ
    hUo (Or.inr ⟨none, fun p hp ↦ (Set.ext_iff.1 hUeq p).1 hp⟩)
    (fun p hp hcod h0 ↦ (Set.ext_iff.1 hUeq p).2 ⟨hcod, h0⟩) (W := W) hWo
    (fun x ↦ Or.inr ⟨some x, fun p hp ↦ (Set.ext_iff.1 (hWeq x) p).1 hp⟩) ?_ ?_
  · intro p' hp' hr
    obtain ⟨p, hpT, hpos, -, -, hq'⟩ := hlift p' hp'
    rw [← hpos] at hr
    obtain ⟨q, hq, -⟩ := hwidth p hpT hr
    obtain ⟨q', hqpos, hqt, hql⟩ := hq' hr q hq
    refine ⟨q', ?_, hqt, fun r hr' ↦ ?_⟩
    · show codim (value y q').1 = k + 1
      exact (congrArg (fun v : WithDiscreteTopology (Σ j, X.Label j) ↦
        ((v.ofTopology.1 : Fin (k + 2)) : ℕ)) hql).trans hq.codim_eq
    · rw [hqpos, ← hpos]
      exact hq.coord_eq r hr'
  · intro p' q₀ hp' hr hq₀ x hx
    refine (Set.ext_iff.1 (hWeq x) p').2 ?_
    obtain ⟨p, hpT, hpos, hl, hw, hq'⟩ := hlift p' hp'
    rw [← hpos] at hr
    obtain ⟨q, hq, hmem⟩ := hwidth p hpT hr
    obtain ⟨q', hqpos, hqt, hql⟩ := hq' hr q hq
    have hcod : codim (value (forgetBand y) q') = k + 1 :=
      (congrArg (fun v : WithDiscreteTopology (Σ j, X.Label j) ↦
        ((v.ofTopology.1 : Fin (k + 2)) : ℕ)) hql).trans hq.codim_eq
    have e := value_eq_of_coord_eq hy hcod hq₀.codim_eq (hqt.trans hq₀.timeParam_eq.symm)
      fun r hr' ↦ by rw [hq₀.coord_eq r hr', hqpos, hq.coord_eq r hr', hpos]
    have hql₀ : (value y q₀).1.1 = (value σ q).1.1 := (congrArg Prod.fst e).symm.trans hql
    rcases hmem x (hql₀ ▸ hx) with h | ⟨hk', h⟩
    · exact Or.inl (show (value y p').1.1.ofTopology = _ from hl.symm ▸ h)
    · refine Or.inr ⟨show codim (value y p').1 ≤ k from ?_, hw.symm ▸ h⟩
      unfold codim at hk' ⊢
      exact hl.symm ▸ hk'

/-- The top point below has the adapted coordinates of a point within the narrow top width. -/
theorem LiesBelow.adapted_eq {τ : StructuredFamily (fieldStructure (configType X)) m K a}
    (hτ : IsConfig τ) {p q : τ.family.total} (h : LiesBelow τ q p) (hd : 0 < d (k + 1))
    (hde : d (k + 1) ≤ e (k + 1)) (hp : coordPart n p.1.1.1 0 ^ 2 ≤ d (k + 1)) :
    adapted (k + 1) d e (squareCoord n (k + 1) q.1.1.1) =
      adapted (k + 1) d e (squareCoord n (k + 1) p.1.1.1) := by
  refine Generic.adapted_eq_of_plateau (i := k + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩) hd hde
    (fun r hr ↦ ?_) ?_ ?_
  · have hrk : ¬r < k + 1 := by rcases hr with ⟨h, h'⟩ | ⟨h, -⟩ <;> omega
    simpa [squareCoord, hrk] using h.coord_eq r hr
  · simpa [squareCoord, coordPart_zero_of_top hτ h.codim_eq] using hd.le
  · simpa [squareCoord] using hp

/-- **Moves lift top points.** A move of the times at one parameter by a feature decided by the
adapted coordinates takes a point within the narrow width and the top point below to points over
one time, and so gives what `hasAllowedClasses_of_lift` asks of a moved member. -/
theorem exists_lift_of_move (hc : IsConfig (forgetBand σ)) {N : ℕ} {E : Type}
    {Φ : (Fin N → ℝ) → E}
    (hΦ : ∀ (p q : σ.family.total), timeParam q.1 = timeParam p.1 →
      adapted (k + 1) d e (squareCoord n (k + 1) q.1.1.1) =
        adapted (k + 1) d e (squareCoord n (k + 1) p.1.1.1) →
      Φ (projLinear n N q.1.1).1 = Φ (projLinear n N p.1.1).1)
    (hd : 0 < d (k + 1)) (hde : d (k + 1) ≤ e (k + 1)) {s : Canon.TopologicalSimplex a.len}
    {F : Generic.Move n N (Canon.TopologicalSimplex 0)} (h : F.Fits (atParam σ s).1)
    (hF : IsFeatureMove Φ (atParam σ s).1 F)
    {T : Set ((Fin n → ℝ) × Canon.TopologicalSimplex a.len)}
    (hT : ∀ p : (atParam σ s).family.total,
      (F.apply p.1).1 ∈ halfMember (moveWeighted (atParam σ s) h) → (p.1.1.2, s) ∈ T)
    (p' : (moveWeighted (atParam σ s) h).family.total)
    (hp' : p'.1.1 ∈ halfMember (moveWeighted (atParam σ s) h)) :
    ∃ p : σ.family.total, timeParam p.1 ∈ T ∧ p.1.1.1 = p'.1.1.1 ∧
      (value (moveWeighted (atParam σ s) h) p').1.1 = (value σ p).1.1 ∧
      (value (moveWeighted (atParam σ s) h) p').2 = (value σ p).2 ∧
      (coordPart n p.1.1.1 0 ^ 2 ≤ d (k + 1) → ∀ q, LiesBelow (forgetBand σ) q p →
        ∃ q' : (moveWeighted (atParam σ s) h).family.total, q'.1.1.1 = q.1.1.1 ∧
          timeParam q'.1 = timeParam p'.1 ∧
            (value (moveWeighted (atParam σ s) h) q').1.1 = (value σ q).1.1) := by
  have hval : ∀ (p : (atParam σ s).family.total)
      (hp : F.apply p.1 ∈ (moveWeighted (atParam σ s) h).family.total),
      (value (moveWeighted (atParam σ s) h) ⟨_, hp⟩).1.1 = (value (atParam σ s) p).1.1 ∧
        (value (moveWeighted (atParam σ s) h) ⟨_, hp⟩).2 = (value (atParam σ s) p).2 :=
    fun p hp ↦ by
      have e : h.oldPoint ⟨_, hp⟩ = p := Subtype.ext (F.homeo.symm_apply_apply p.1)
      have e' := value_moveWeighted (atParam σ s) h ⟨_, hp⟩
      rw [e] at e'
      exact ⟨(congrArg (fun v : BandValue X ↦ v.1.1) e' :), (congrArg Prod.snd e' :)⟩
  have hpos : ∀ p : Point n 0, (F.apply p).1.1 = p.1.1 := fun p ↦ by
    have e : inclLinear n N (F.change (projLinear n N p.1, p.2)) =
        inclLinear n N (0, (F.change (projLinear n N p.1, p.2)).2) :=
      congrArg _ (Prod.ext (hF.change_fst _) rfl)
    show p.1.1 + (inclLinear n N (F.change (projLinear n N p.1, p.2))).1 = p.1.1
    rw [e]
    funext r
    by_cases hr : r < N <;> simp [inclLinear, hr]
  obtain ⟨p₀, hp₀, hpeq⟩ : ∃ p ∈ (atParam σ s).family.total, F.apply p = p'.1 := by
    have h' : p'.1 ∈ h.moveFamily.total := p'.2
    rwa [h.total_moveFamily] at h'
  have hmem : ∀ {q : Point n 0}, q ∈ (atParam σ s).family.total → (q.1, s) ∈ σ.family.total :=
    fun hq ↦ (DimensionOne.pullPoint (ContinuousMap.const _ s) σ.family ⟨_, hq⟩).2
  refine ⟨⟨(p₀.1, s), hmem hp₀⟩, hT ⟨p₀, hp₀⟩ (by rw [hpeq]; exact hp'), ?_, ?_, ?_,
    fun hr q hq ↦ ?_⟩
  · show p₀.1.1 = p'.1.1.1
    rw [← hpeq, hpos]
  · obtain ⟨_, hp'mem⟩ := p'
    subst hpeq
    exact (hval ⟨p₀, hp₀⟩ hp'mem).1
  · obtain ⟨_, hp'mem⟩ := p'
    subst hpeq
    exact (hval ⟨p₀, hp₀⟩ hp'mem).2
  obtain ⟨⟨⟨yq, tq⟩, sq⟩, hqm⟩ := q
  obtain rfl : tq = p₀.1.2 := (congrArg Prod.fst hq.timeParam_eq :)
  obtain rfl : sq = s := (congrArg Prod.snd hq.timeParam_eq :)
  have hq₀ : (((yq, p₀.1.2), p₀.2) : Point n 0) ∈ (atParam σ sq).family.total :=
    (Set.ext_iff.1 (DimensionOne.fibre_total_pullFamily _ σ.family p₀.2) (yq, p₀.1.2)).2 hqm
  have hzq : F.apply ((yq, p₀.1.2), p₀.2) ∈ h.moveFamily.total := by
    rw [h.total_moveFamily]
    exact ⟨_, hq₀, rfl⟩
  refine ⟨⟨_, hzq⟩, hpos _, ?_, (hval ⟨_, hq₀⟩ hzq).1⟩
  obtain ⟨R, G, hR, hG⟩ := hF.factor
  have hchange : ∀ q : (atParam σ sq).1.total, F.change (projLinear n N q.1.1, q.1.2) =
      (0, G (q.1.1.2, q.1.2) (Φ (projLinear n N q.1.1).1)) := fun q ↦ by
    obtain ⟨⟨x, t⟩, hxt⟩ := exists_inclPoint (h.chart.zero q.1 q.2)
    have hx : projLinear n N q.1.1 = x ∧ q.1.2 = t := by
      rw [← hxt, inclPoint_eq]
      exact ⟨projLinear_inclLinear x, rfl⟩
    obtain ⟨rfl, rfl⟩ := hx
    rw [hG _ _ ((hR _ _ (by rw [hxt]; exact q.2)).trans (by linarith))]
    rfl
  rw [← hpeq]
  refine Prod.ext ?_ rfl
  show (F.apply ((yq, p₀.1.2), p₀.2)).1.2 = (F.apply p₀).1.2
  rw [F.time_apply, F.time_apply, hchange ⟨_, hq₀⟩, hchange ⟨p₀, hp₀⟩]
  show p₀.1.2 + G (p₀.1.2, p₀.2) _ = p₀.1.2 + G (p₀.1.2, p₀.2) _
  rw [hΦ ⟨(p₀.1, sq), hmem hp₀⟩ ⟨((yq, p₀.1.2), sq), hqm⟩ rfl (hq.adapted_eq hc hd hde hr)]

end CobordismSingularities.Excision
