import Canon.CobordismLow.DimensionTwo.Proofs.Framed.FixedDeformation
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.MoveDeformation
import Canon.CobordismProgram.Noncompact.Proofs.Maxima.Moves
import Canon.CobordismProgram.Noncompact.Proofs.Maxima.Raise

/-!
# Removing the maxima of the last time

A family of surfaces with fields of any kind whose components meet their upper cuts, and whose
points rise over the boundary of its simplex, deforms without change over the boundary into a
family all whose points rise: the last time is copied into a spare coordinate and then raised
inside the gaps between the intervals.

## Main results

* `CobordismProgram.Maxima.exists_deformation_rising`
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow (Tower.Deformation)
open CobordismLow.DimensionOne (pullField pullFamily)
open CobordismLow.Generic (Move IsChartBound atParam)
open CobordismGeneral.FramedFunctions (Coords)
open CobordismProgram.Noncompact (IsUpper IsRising IsRisingAt)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Maxima

variable {m N : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory} {D : FieldType 2}
  {x : StructuredFamily (fieldStructure D) m k b}

/-- Adding on the members a multiple of a function supported in the gaps, below their tops, to the
last time fits all pullbacks. -/
theorem fits_raise (hN : IsChartBound x.family N)
    {h : Coords 2 N × TopologicalSimplex b.len → ℝ} (hh : IsSmoothAlongFibres h univ)
    (hc : IsCompact (tsupport h)) (hgap : tsupport h ⊆ ⋃ c, gap x.family N c)
    (hU : ∀ c, ∀ q ∈ gap x.family N c, 0 ≤ h q ∧
      q.1.2 1 + h q < (x.family.intervals 1).lo c.2.succ q.2)
    (F : Move 2 N (TopologicalSimplex b.len × ℝ)) {θ : ℝ → ℝ} (hθ : ∀ ρ, θ ρ ∈ Icc (0 : ℝ) 1)
    (hval : ∀ q, inclPoint N q ∈ x.family.total → ∀ ρ,
      (F.change (q.1, (q.2, ρ))).2 = Pi.single 1 (θ ρ * h q))
    {a : SimplexCategory}
    (w : C(TopologicalSimplex a.len, TopologicalSimplex b.len × ℝ)) :
    (F.pull w).Fits (pullFamily ((ContinuousMap.mk Prod.fst continuous_fst).comp w) x.1) := by
  have : ProperSpace ℝ := inferInstance
  let I := x.family.intervals
  let u : C(TopologicalSimplex a.len, TopologicalSimplex b.len) :=
    (ContinuousMap.mk Prod.fst continuous_fst).comp w
  let S := inclPoint N ⁻¹' x.family.total
  have hsmall : ∀ c, ∀ q ∈ gap x.family N c, ∀ ρ ∈ Icc (0 : ℝ) 1, q.1.2 1 + ρ * h q ∈
      Ioo ((I 1).hi c.2.castSucc q.2) ((I 1).lo c.2.succ q.2) := fun c q hq ρ hρ ↦ by
    obtain ⟨h0, hlt⟩ := hU c q hq
    exact ⟨hq.2.1.trans_le (le_add_of_nonneg_right (mul_nonneg hρ.1 h0)),
      lt_of_le_of_lt (add_le_add_right (mul_le_of_le_one_left h0 hρ.2) _) hlt⟩
  let KP : Set ((Fin 2 → ℝ) × TopologicalSimplex b.len) :=
    (fun z : (Coords 2 N × TopologicalSimplex b.len) × ℝ ↦
      (z.1.1.2 + Pi.single 1 (z.2 * h z.1), z.1.2)) '' (tsupport h ×ˢ Icc 0 1)
  have hhc : Continuous h := continuousOn_univ.1 hh.continuousOn
  have hKP : IsCompact KP := (hc.prod isCompact_Icc).image
    ((((continuous_snd.comp (continuous_fst.comp continuous_fst))).add
      ((continuous_single 1).comp (continuous_snd.mul (hhc.comp continuous_fst)))).prodMk
        (continuous_snd.comp continuous_fst))
  have hKPbox : KP ⊆ I.box := by
    rintro _ ⟨⟨q, ρ⟩, ⟨hq, hρ⟩, rfl⟩ i
    obtain ⟨c, hqc⟩ := mem_iUnion.1 (hgap hq)
    fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.single_eq_of_ne (zero_ne_one' (Fin 2)), add_zero]
      exact ⟨(((I 0).monotone_lo q.2 (Fin.zero_le _)).trans_lt ((I 0).lo_lt_hi _ q.2)).trans
          hqc.1.1,
        (hqc.1.2.trans ((I 0).lo_lt_hi _ q.2)).trans_le ((I 0).monotone_hi q.2 (Fin.le_last _))⟩
    · simp only [Fin.mk_one, Pi.add_apply, Pi.single_eq_same]
      obtain ⟨h₁, h₂⟩ := hsmall c q hqc ρ hρ
      exact ⟨(((I 1).monotone_lo q.2 (Fin.zero_le _)).trans_lt ((I 1).lo_lt_hi _ q.2)).trans h₁,
        (h₂.trans ((I 1).lo_lt_hi _ q.2)).trans_le ((I 1).monotone_hi q.2 (Fin.le_last _))⟩
  have hread : ∀ p : Point 2 a.len, (p.1, u p.2) ∈ x.family.total →
      inclPoint N (projLinear 2 N p.1, u p.2) ∈ x.family.total ∧
        ((F.pull w).change (projLinear 2 N p.1, p.2)).2 =
          Pi.single 1 (θ (w p.2).2 * h (projLinear 2 N p.1, u p.2)) := fun p hp ↦ by
    have hq : inclPoint N (projLinear 2 N p.1, u p.2) ∈ x.family.total := by
      rwa [inclPoint_projLinear (p := (p.1, u p.2)) (hN.zero _ hp)]
    exact ⟨hq, hval _ hq (w p.2).2⟩
  refine ⟨⟨((Prod.fst '' KP) ×ˢ univ) ∩ Prod.map id u ⁻¹' KP,
    ((hKP.image continuous_fst).prod isCompact_univ).inter_right
      (hKP.isClosed.preimage (continuous_id.prodMap u.continuous)),
    fun q hq i ↦ hKPbox hq.2 i, fun p hp ↦ ?_⟩, fun β p hp i j hj ↦ ?_, hN.pull u⟩
  · have hmem : (p.1, u p.2) ∈ x.family.total :=
      (CobordismLow.DimensionOne.pullPoint u x.family ⟨p, hp⟩).2
    obtain ⟨-, hch⟩ := hread p hmem
    by_cases hs : (projLinear 2 N p.1, u p.2) ∈ tsupport h
    · have key : ∀ ρ ∈ Icc (0 : ℝ) 1,
          (p.1.2 + Pi.single 1 (ρ * h (projLinear 2 N p.1, u p.2)), u p.2) ∈ KP :=
        fun ρ hρ ↦ ⟨((projLinear 2 N p.1, u p.2), ρ), ⟨hs, hρ⟩, rfl⟩
      have h0 := key 0 (left_mem_Icc.2 zero_le_one)
      rw [zero_mul, Pi.single_zero, add_zero] at h0
      refine Or.inr ⟨⟨⟨⟨_, h0, rfl⟩, trivial⟩, h0⟩, ?_⟩
      rw [hch]
      exact ⟨⟨⟨_, key _ (hθ _), rfl⟩, trivial⟩, key _ (hθ _)⟩
    · left
      rw [hch, image_eq_zero_of_notMem_tsupport hs, mul_zero, Pi.single_zero]
  · have hβ : (p.1, u p.2) ∈ x.family.part β := hp
    have hmem : (p.1, u p.2) ∈ x.family.total := mem_iUnion.2 ⟨β, hβ⟩
    obtain ⟨hqS, hch⟩ := hread p hmem
    rw [Move.time_apply, hch] at hj
    by_cases hs : (projLinear 2 N p.1, u p.2) ∈ tsupport h
    · exfalso
      obtain ⟨c, hqc⟩ := mem_iUnion.1 (hgap hs)
      fin_cases i
      · simp only [Fin.zero_eta, Pi.add_apply, Pi.single_eq_of_ne (zero_ne_one' (Fin 2)),
          add_zero] at hj
        exact isBetween_of_mem_gap hqc 0 j hj
      · simp only [Fin.mk_one, Pi.add_apply, Pi.single_eq_same] at hj
        exact isBetween_of_mem_Ioo (hsmall c _ hqc _ (hθ _)) j hj
    · rw [image_eq_zero_of_notMem_tsupport hs, mul_zero, Pi.single_zero, add_zero] at hj
      intro v
      obtain ⟨e, he, hev⟩ := (x.family.isBordismFamily β).submersive _ hβ i j hj v
      refine ⟨(F.pull w).tangentMap p e, Submodule.mem_map_of_mem he, fun j' hj' ↦ ?_⟩
      refine Eq.trans ?_ (hev j' hj')
      have hle : verticalTangent (x.family.part β) (p.1, u p.2) ≤
          verticalTangent x.family.total (p.1, u p.2) :=
        Submodule.span_mono (tangentConeAt_mono fun e he ↦ mem_iUnion.2 ⟨β, he⟩)
      have he' := hle he
      rw [← inclPoint_projLinear (p := (p.1, u p.2)) (hN.zero _ hmem),
        verticalTangent_inclPoint hN.zero] at he'
      obtain ⟨v', hv', rfl⟩ := he'
      set ρ := (w p.2).2
      let comp : (Coords 2 N) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj j').comp (ContinuousLinearMap.snd ℝ _ _)
      let g : Coords 2 N × TopologicalSimplex b.len → ℝ :=
        fun z ↦ comp (F.change (z.1, (z.2, ρ)))
      have hg : IsSmoothAlongFibres g univ :=
        ((F.isSmoothAlongFibres.pullback (g := fun s : TopologicalSimplex b.len ↦ (s, ρ))
          (continuous_id.prodMk continuous_const)).mono (by simp)).comp_left comp
      have hzero : fibreDeriv g (projLinear 2 N p.1, u p.2) v' = 0 := by
        rw [fibreDeriv_apply_eq hg (HigherBord.isSmoothAlongFibres_const 0) (mem_univ _) hqS ?_ hv']
        · simp [fibreDeriv]
        · filter_upwards [(Continuous.prodMk_left (u p.2)).continuousAt.eventually
            ((isClosed_tsupport h).isOpen_compl.eventually_mem hs)] with e he heS
          simp [g, comp, hval _ heS, image_eq_zero_of_notMem_tsupport he]
      have hd : fibreDeriv g (projLinear 2 N p.1, u p.2) =
          comp.comp (fibreDeriv (F.pull w).change (projLinear 2 N p.1, p.2)) :=
        (comp.hasFDerivAt.comp (projLinear 2 N p.1)
          ((F.isSmoothAlongFibres.hasFDerivAt
            (q := (projLinear 2 N p.1, w p.2)) (mem_univ _)))).fderiv
      rw [hd] at hzero
      change (inclLinear 2 N v' + inclLinear 2 N (fibreDeriv (F.pull w).change
        (projLinear 2 N p.1, p.2) (projLinear 2 N (inclLinear 2 N v')))).2 j' = _
      rw [projLinear_inclLinear]
      show v'.2 j' + (fibreDeriv (F.pull w).change (projLinear 2 N p.1, p.2) v').2 j' = v'.2 j'
      simpa [comp] using hzero

/-- **Removing the maxima.** A family whose components meet their upper cuts, rising over the
boundary, deforms fixing the boundary into a rising one. -/
theorem exists_deformation_rising (x : StructuredFamily (fieldStructure D) m k b)
    (hx : IsUpper x.family) (hbd : ∀ s, (∃ i, s i = 0) → IsRising (atParam x s).family) :
    ∃ (y : StructuredFamily (fieldStructure D) m k b) (G : CobordismLow.Tower.Deformation x y),
      G.FixesOver {s | ∃ i, s i = 0} ∧ IsRising y.family := by
  obtain ⟨N, hN₀⟩ := CobordismLow.Generic.exists_isChartBound x.family
  have hN := hN₀.mono N.le_succ
  obtain ⟨h, hh, hc, hgap, ⟨P₁, hP₁, hP₁bd, hhP⟩, hU, hrise⟩ := exists_gapRaise hN hx hbd
  obtain ⟨R, hR⟩ := (CobordismLow.Tower.isCompact_closedTimeBox
    x.family.intervals).exists_bound_of_continuousOn (f := fun q ↦ q.1 1)
    ((continuous_apply 1).comp continuous_fst).continuousOn
  obtain ⟨F, θ, hθ, hθ1, hF0, hFval⟩ := exists_copyMove hh hc R
  have hlast : ∀ q, inclPoint (N + 1) q ∈ x.family.total →
      q.1.1 (Fin.last N) = 0 ∧ |q.1.2 1| ≤ R := fun q hq ↦ by
    refine ⟨?_, ?_⟩
    · have := hN₀.zero _ hq N le_rfl
      rw [inclPoint_eq] at this
      simpa [inclLinear, Fin.last] using this
    · have hbox := x.family.isBordismFamily_total.mem_box _ hq
      rw [inclPoint_eq] at hbox
      exact hR (q.1.2, q.2) fun i ↦ ⟨(hbox i).1.le, (hbox i).2.le⟩
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_continuous_zero_one_of_isClosed
    (CobordismLow.isClosed_setOf_exists_eq_zero (ι := Fin (b.len + 1))) hP₁.isClosed
    (Set.disjoint_left.2 fun s hs hs' ↦ hs.elim (hP₁bd s hs'))
  have hfit : ∀ (a : SimplexCategory)
      (w : C(TopologicalSimplex a.len, TopologicalSimplex b.len × ℝ)),
      (F.pull w).Fits (pullFamily ((ContinuousMap.mk Prod.fst continuous_fst).comp w) x.1) :=
    fun a w ↦ fits_raise hN hh hc hgap hU F hθ (fun q hq ρ ↦
      hFval q.1 q.2 ρ (hlast q hq).1 (hlast q hq).2) w
  obtain ⟨G, -, hG⟩ := CobordismLow.Tower.exists_moveDeformation x F hF0 hfit χ
  refine ⟨_, G, fun s hs Q hQ ↦ hG Q {s} (fun t ht ↦ hχ0 ((mem_singleton_iff.1 ht).symm ▸ hs))
    fun t ht ↦ (mem_singleton_iff.1 ht).symm ▸ hQ, fun p' hp' ↦ ?_⟩
  set w₁ := CobordismLow.Tower.scaledValues χ (ContinuousMap.id _)
    (ContinuousMap.const (TopologicalSimplex b.len) (1 : unitInterval))
  change p' ∈ (hfit b w₁).moveFamily.total at hp'
  change IsRisingAt (fibre (hfit b w₁).moveFamily.total p'.2) p'.1
  rw [Move.Fits.total_moveFamily] at hp' ⊢
  obtain ⟨p, hp, rfl⟩ := hp'
  have hpx : p ∈ x.family.total :=
    (CobordismLow.DimensionOne.pullPoint (ContinuousMap.id _) x.family ⟨p, hp⟩).2
  obtain ⟨⟨e, s⟩, rfl⟩ := exists_inclPoint (hN.zero p hpx)
  obtain ⟨γ, hγ0, hγS, hγ, hpos⟩ := hrise (e, s) hpx
  have hw : ∀ e', (F.pull w₁).change (e', s) = F.change (e', (s, χ s)) := fun e' ↦ by
    simp [Move.pull, w₁, CobordismLow.Tower.scaledValues]
  have hst : ∀ e', inclPoint (N + 1) (e', s) ∈ x.family.total →
      ((F.pull w₁).change (e', s)).2 = Pi.single 1 (h (e', s)) := fun e' he' ↦ by
    rw [hw, hFval e' s (χ s) (hlast _ he').1 (hlast _ he').2]
    by_cases h0 : h (e', s) = 0
    · simp [h0]
    · rw [hχ1 (hhP _ h0), Pi.one_apply, hθ1, one_mul]
  let Γ : ℝ → Coords 2 (N + 1) := fun r ↦ (F.pull w₁).chartMap (γ r, s)
  have hΓ : ContDiffAt ℝ ∞ Γ 0 :=
    ContDiffAt.comp (g := fun e' ↦ (F.pull w₁).chartMap (e', s)) 0
      ((F.pull w₁).isSmoothAlongFibres_chartMap.1 (γ 0, s) trivial) hγ
  refine ⟨fun r ↦ inclLinear 2 (N + 1) (Γ r), ?_, ?_, fun j ↦ ?_, ?_, ?_⟩
  · show inclLinear 2 (N + 1) (Γ 0) = _
    rw [Move.apply_inclPoint]
    simp [Γ, hγ0, inclPoint_eq]
  · filter_upwards [hγS] with r hr
    show (inclLinear 2 (N + 1) (Γ r), ((F.pull w₁).apply (inclPoint (N + 1) (e, s))).2) ∈
      (F.pull w₁).apply '' _
    refine ⟨inclPoint (N + 1) (γ r, s), ?_, ?_⟩
    · rw [inclPoint_eq]
      show inclLinear 2 (N + 1) (γ r) ∈ fibre (pullFamily _ x.1).total s
      rw [CobordismLow.DimensionOne.fibre_total_pullFamily]
      have hr' : inclPoint (N + 1) (γ r, s) ∈ x.family.total := hr
      rwa [inclPoint_eq] at hr'
    · rw [Move.apply_inclPoint, Move.apply_inclPoint, inclPoint_eq, inclPoint_eq]
  · by_cases hjN : j < N + 1
    · refine ((contDiffAt_pi.1 hΓ.fst) ⟨j, hjN⟩).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ ?_)
      simp [inclLinear, Nat.le_of_lt_succ hjN]
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ ?_)
      simp [inclLinear, show ¬ j ≤ N by omega]
  · exact hΓ.snd
  · rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : (fun r ↦ (inclLinear 2 (N + 1) (Γ r)).2 1) =ᶠ[𝓝 0]
        fun r ↦ (γ r).2 1 + h (γ r, s) := by
      filter_upwards [hγS] with r hr
      show (γ r).2 1 + ((F.pull w₁).change (γ r, s)).2 1 = _
      rw [hst _ hr, Pi.single_eq_same]
    rw [hev.deriv.deriv_eq]
    exact hpos

end CobordismProgram.Maxima
