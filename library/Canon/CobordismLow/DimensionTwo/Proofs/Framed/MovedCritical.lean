import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Position

/-!
# Critical points under small moves

A point of a moved family is critical when the moved vectors of the frame at the point under it
have no component along the last time.  For a move with small derivatives supported over a compact
part of the box this happens only near the critical points, so the moved frame extension covers
the critical points of the moved family.

## Main results

* `CobordismLow.DimensionTwo.Framed.exists_of_mem_criticalSet_moveField`.
* `CobordismLow.DimensionTwo.Framed.exists_criticalSet_moved`: the critical points stay near.
* `CobordismLow.DimensionTwo.Framed.eventually_norm_fibreDeriv_lt`: small values give small
  derivatives.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism
open CobordismLow.Generic (Move IsChartBound)
open CobordismLow.DimensionOne (pullFamily pullField)
open CobordismLow.Opens (value)
open scoped Topology

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}

/-- A critical point of a moved family lies over a point where the moved vectors of the frame have
no component along the last time. -/
theorem exists_of_mem_criticalSet_moveField
    (x : StructuredFamily (fieldStructure labelType) m k b)
    {F : Move 2 N (Canon.TopologicalSimplex b.len)} (hF : F.Fits x.1)
    {q' : Coords N × Canon.TopologicalSimplex b.len}
    (hq' : q' ∈ criticalSet (Move.moveField x hF) N) :
    ∃ q, (F.chartMap q, q.2) = q' ∧ ∃ h : inclPoint N q ∈ x.family.total, ∀ i,
      ((value x ⟨inclPoint N q, h⟩).1 i).2 1 +
        (fibreDeriv F.change q (projLinear 2 N ((value x ⟨inclPoint N q, h⟩).1 i))).2 1 = 0 := by
  obtain ⟨hp, hcrit⟩ := hq'
  have hp' := hp
  rw [show (Move.moveField x hF).family.total = F.apply '' x.1.total from
    hF.total_moveFamily] at hp'
  obtain ⟨p, hpx, hpq⟩ := hp'
  obtain ⟨q, rfl⟩ := exists_inclPoint (hF.chart.zero p hpx)
  rw [F.apply_inclPoint] at hpq
  refine ⟨q, inclPoint_injective hpq, hpx, fun i ↦ ?_⟩
  have hold : hF.oldPoint ⟨_, hp⟩ = ⟨inclPoint N q, hpx⟩ :=
    Subtype.ext (F.homeo.symm_apply_eq.2 (hpq.symm.trans (F.apply_inclPoint q).symm))
  have h : ((labelType.map (F.tangentMap (hF.oldPoint ⟨_, hp⟩).1).toLinearMap
      (TangentField.value x.2 (hF.oldPoint ⟨_, hp⟩))).1 i).2 1 = 0 := hcrit i
  rw [hold] at h
  change (((value x ⟨inclPoint N q, hpx⟩).1 i) + inclLinear 2 N (fibreDeriv F.change
    (projLinear 2 N (inclPoint N q).1, (inclPoint N q).2)
    (projLinear 2 N ((value x ⟨inclPoint N q, hpx⟩).1 i)))).2 1 = 0 at h
  rw [show (projLinear 2 N (inclPoint N q).1, (inclPoint N q).2) = q by
    rw [inclPoint_eq]; simp [projLinear_inclLinear]] at h
  exact h

/-- A change supported over a closed set of times and parameters has no derivative along fibres
at points over times outside it. -/
theorem fibreDeriv_eq_zero_of_notMem {P : Type} [TopologicalSpace P]
    {g : Coords N × P → Coords N} {K : Set ((Fin 2 → ℝ) × P)} (hK : IsClosed K)
    (hsupp : ∀ q : Coords N × P, (q.1.2, q.2) ∉ K → g q = 0) {q : Coords N × P}
    (hq : (q.1.2, q.2) ∉ K) : fibreDeriv g q = 0 := by
  have hev : (fun y ↦ g (y, q.2)) =ᶠ[𝓝 q.1] fun _ ↦ 0 :=
    ((hK.preimage (continuous_snd.prodMk continuous_const :
      Continuous fun y : Coords N ↦ (y.2, q.2))).isOpen_compl.eventually_mem hq).mono
      fun y hy ↦ hsupp (y, q.2) hy
  exact hev.fderiv_eq.trans (fderiv_const_apply 0)

/-- **Critical points under small moves.** A move supported over a compact part of the box with
small derivative along fibres on the members moves every critical point from a given neighbourhood
of the critical points. -/
theorem exists_criticalSet_moved {x : StructuredFamily (fieldStructure labelType) m k b}
    (hN : IsChartBound x.family N) {U : Set (Coords N × Canon.TopologicalSimplex b.len)}
    (hU : IsOpen U) (hcrit : criticalSet x N ⊆ U)
    {K : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex b.len)} (hK : IsCompact K)
    (hKbox : K ⊆ x.family.intervals.box) :
    ∃ η > 0, ∀ (F : Move 2 N (Canon.TopologicalSimplex b.len)) (hF : F.Fits x.1),
      (∀ q, (q.1.2, q.2) ∉ K → F.change q = 0) →
      (∀ q, inclPoint N q ∈ x.family.total → ‖fibreDeriv F.change q‖ < η) →
      ∀ q' ∈ criticalSet (Move.moveField x hF) N, ∃ q ∈ U, (F.chartMap q, q.2) = q' := by
  let co : Point 2 b.len → Coords N × Canon.TopologicalSimplex b.len := fun p ↦
    (projLinear 2 N p.1, p.2)
  have hco : Continuous co :=
    ((projLinear 2 N).continuous.comp continuous_fst).prodMk continuous_snd
  let C : Set x.family.total :=
    Subtype.val ⁻¹' (x.family.total ∩ timeParam ⁻¹' K ∩ (co ⁻¹' U)ᶜ)
  have hC : IsCompact C := Topology.IsInducing.subtypeVal.isCompact_preimage'
    ((x.family.isBordismFamily_total.proper K hK hKbox).inter_right
      (hU.preimage hco).isClosed_compl) fun p hp ↦ ⟨⟨p, hp.1.1⟩, rfl⟩
  let v : Fin 2 → x.family.total → Ambient 2 := fun i p ↦ (value x p).1 i
  let g : Fin 2 → (Coords N →L[ℝ] Coords N) × x.family.total → ℝ := fun i z ↦
    (v i z.2).2 1 + (z.1 (projLinear 2 N (v i z.2))).2 1
  have hg : ∀ i, Continuous (g i) := fun i ↦ by
    have hv : Continuous fun z : (Coords N →L[ℝ] Coords N) × x.family.total ↦ v i z.2 :=
      ((continuous_apply i).comp
        ((x.str : TangentField labelType x.family.total).continuous_value.fst)).comp continuous_snd
    exact ((continuous_apply 1).comp (continuous_snd.comp hv)).add
      ((continuous_apply 1).comp (continuous_snd.comp
        (continuous_fst.clm_apply ((projLinear 2 N).continuous.comp hv))))
  have hfar : ∀ p ∈ C, ∀ᶠ z in 𝓝 ((0 : Coords N →L[ℝ] Coords N), p), ∃ i, g i z ≠ 0 :=
    fun p hp ↦ by
    obtain ⟨i, hi⟩ : ∃ i, ((value x p).1 i).2 1 ≠ 0 := by
      refine not_forall.1 fun h ↦ hp.2 (hcrit ?_)
      have e : inclPoint N (co p.1) = p.1 := inclPoint_projLinear (hN.zero _ p.2)
      exact ⟨e.symm ▸ p.2, fun i ↦ by
        rw [show (⟨inclPoint N (co p.1), e.symm ▸ p.2⟩ : x.family.total) = p from Subtype.ext e]
        exact h i⟩
    have h0 : g i ((0 : Coords N →L[ℝ] Coords N), p) = ((value x p).1 i).2 1 := by simp [g, v]
    exact ((isOpen_ne_fun (hg i) continuous_const).eventually_mem
      (show g i ((0 : Coords N →L[ℝ] Coords N), p) ≠ 0 by rw [h0]; exact hi)).mono
        fun z hz ↦ ⟨i, hz⟩
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 (hC.eventually_forall_of_forall_eventually
    (P := fun L p ↦ ∃ i, g i (L, p) ≠ 0) hfar)
  refine ⟨η, hη, fun F hF hsupp hsmall q' hq' ↦ ?_⟩
  obtain ⟨q, hq, hqx, hzero⟩ := exists_of_mem_criticalSet_moveField x hF hq'
  refine ⟨q, by_contra fun hqU ↦ ?_, hq⟩
  by_cases hqK : (q.1.2, q.2) ∈ K
  · have e : co (inclPoint N q) = q := by simp [co, inclPoint_eq, projLinear_inclLinear]
    obtain ⟨i, hi⟩ := hη' (y := fibreDeriv F.change q) (by simpa using hsmall q hqx)
      ⟨inclPoint N q, hqx⟩
      ⟨⟨hqx, by simpa [timeParam, inclPoint_eq, inclLinear] using hqK⟩, fun hU' ↦ hqU (e ▸ hU')⟩
    exact hi (hzero i)
  · refine hqU (hcrit ⟨hqx, fun i ↦ ?_⟩)
    simpa [fibreDeriv_eq_zero_of_notMem hK.isClosed hsupp hqK] using hzero i

/-- For small values of a move supported over a compact part of the box and doing nothing at zero,
the derivatives along fibres are uniformly small on the members. -/
theorem eventually_norm_fibreDeriv_lt {x : StructuredFamily (fieldStructure labelType) m k b}
    {A : Type} [TopologicalSpace A] [Zero A]
    (F : Move 2 N (Canon.TopologicalSimplex b.len × A))
    (hF0 : ∀ e s, F.change (e, (s, 0)) = 0)
    {K : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex b.len)} (hK : IsCompact K)
    (hKbox : K ⊆ x.family.intervals.box)
    (hsupp : ∀ e s c, (e.2, s) ∉ K → F.change (e, (s, c)) = 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ c in 𝓝 (0 : A), ∀ q : Coords N × Canon.TopologicalSimplex b.len,
      inclPoint N q ∈ x.family.total → ‖fibreDeriv F.change (q.1, (q.2, c))‖ < η := by
  have hd : Continuous fun z : A × (Coords N × Canon.TopologicalSimplex b.len) ↦
      ‖fibreDeriv F.change (z.2.1, (z.2.2, z.1))‖ :=
    ((continuousOn_univ.1 (F.isSmoothAlongFibres.fibreDeriv isOpen_univ).continuousOn).comp
      (by fun_prop)).norm
  have hC : IsCompact ((fun p : Point 2 b.len ↦ (projLinear 2 N p.1, p.2)) ''
      (x.family.total ∩ timeParam ⁻¹' K)) :=
    (x.family.isBordismFamily_total.proper K hK hKbox).image (by fun_prop)
  filter_upwards [hC.eventually_forall_of_forall_eventually
    (P := fun c q ↦ ‖fibreDeriv F.change (q.1, (q.2, c))‖ < η) (x₀ := (0 : A)) fun q _ ↦
      (isOpen_lt hd continuous_const).eventually_mem (by simpa [fibreDeriv, hF0] using hη)]
    with c hc q hq
  by_cases hqK : (q.1.2, q.2) ∈ K
  · exact hc q ⟨inclPoint N q, ⟨hq, by simpa [timeParam, inclPoint_eq, inclLinear] using hqK⟩,
      by simp [inclPoint_eq, projLinear_inclLinear]⟩
  · rw [fibreDeriv_eq_zero_of_notMem
      (K := (fun z : (Fin 2 → ℝ) × (Canon.TopologicalSimplex b.len × A) ↦ (z.1, z.2.1)) ⁻¹' K)
      (hK.isClosed.preimage (by fun_prop)) (fun z hz ↦ hsupp z.1 z.2.1 z.2.2 hz)
      (q := (q.1, (q.2, c))) hqK, norm_zero]
    exact hη

end CobordismLow.DimensionTwo.Framed
