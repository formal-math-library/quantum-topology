import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.GraphBox.TailFamily
import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.GraphBox.Window

/-!
# Changes lifted from the graph of a block

A family of the last coordinates times a cut-off is small with the family.  Where it is a family
of the last coordinates alone it does not move the graph of the block, keeps the jets on the first
coordinates and adds the family to the restriction to the graph.

## Main results

* `CobordismGeneral.FramedFunctions.Euclidean.exists_tail_mul_le`: the lift is small.
* `CobordismGeneral.FramedFunctions.Euclidean.agreesOnFlag_jetAt_add_tail`: it keeps the jets on
  the first coordinates.
* `CobordismGeneral.FramedFunctions.Euclidean.IsBlockGraph.isPositionedAt_add_tail`: position
  after the change.
-/

open Set Filter Canon.Bordism
open scoped Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.FramedFunctions.Euclidean

variable {m r l : ℕ} {f h : Point (m + r) l → ℝ} {k : Point r l → ℝ}
  {χ : Point (m + r) l → ℝ} {V N : Set (Point (m + r) l)}

/-- On a compact set without zeros the differential on the first coordinates is bounded below. -/
theorem exists_pos_le_norm_headDeriv (hV : IsOpen V) (hf : IsSmoothAlongFibres f V)
    {Q : Set (Point (m + r) l)} (hQ : IsCompact Q) (hQV : Q ⊆ V)
    (h0 : ∀ q ∈ Q, headDeriv f q ≠ 0) : ∃ c > 0, ∀ q ∈ Q, c ≤ ‖headDeriv f q‖ := by
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  have hcont : ContinuousOn (fun q ↦ ‖headDeriv f q‖) Q :=
    ((ContinuousLinearMap.precomp ℝ (padEnd m r)).continuous.comp_continuousOn
      ((hf.fibreDeriv hV).continuousOn.mono hQV)).norm
  obtain ⟨q₀, hq₀, hmin⟩ := hQ.exists_isMinOn hne hcont
  exact ⟨_, norm_pos_iff.2 (h0 q₀ hq₀), fun q hq ↦ hmin hq⟩

/-- **The lift is small.** A family of the last coordinates times a fixed cut-off with compact
support is small with the family, as are its derivative, that derivative on the first coordinates
and the second derivative on them. -/
theorem exists_tail_mul_le (hχ : IsSmoothAlongFibres χ univ) (hχc : IsCompact (tsupport χ)) :
    ∃ P > 0, ∀ k : Point r l → ℝ, IsSmoothAlongFibres k univ → ∀ δ, 0 ≤ δ →
      (∀ v, |k v| ≤ δ ∧ ‖fibreDeriv k v‖ ≤ δ) → ∀ q : Point (m + r) l,
        |k (tailPoint m r q) * χ q| ≤ δ * P ∧
        ‖fibreDeriv (fun p ↦ k (tailPoint m r p) * χ p) q‖ ≤ δ * P ∧
        ‖headDeriv (fun p ↦ k (tailPoint m r p) * χ p) q‖ ≤ δ * P ∧
        ∀ y ∈ flag (m + r) m, ∀ v ∈ flag (m + r) m,
          |fibreDeriv (fibreDeriv fun p ↦ k (tailPoint m r p) * χ p) q y v| ≤
            δ * P * ‖y‖ * ‖v‖ := by
  obtain ⟨M₀, hM₀0, hM₀⟩ := exists_norm_le_of_support hχ.continuousOn hχc
    fun q hq ↦ image_eq_zero_of_notMem_tsupport hq
  have hDχ := hχ.fibreDeriv isOpen_univ
  have hχ0 := fibreDeriv_eq_zero_off (isClosed_tsupport χ) fun _ ↦ image_eq_zero_of_notMem_tsupport
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_norm_le_of_support hDχ.continuousOn hχc hχ0
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_norm_le_of_support (hDχ.fibreDeriv isOpen_univ).continuousOn hχc
    (fibreDeriv_eq_zero_off (isClosed_tsupport χ) hχ0)
  obtain ⟨P, hP0, h₀, h₁, h₁', h₂⟩ : ∃ P > 0, M₀ ≤ P ∧ M₁ + ‖tailCoord m r‖ * M₀ ≤ P ∧
      M₁ * ‖padEnd m r‖ ≤ P ∧ M₂ ≤ P := by
    have := mul_nonneg (norm_nonneg (tailCoord m r)) hM₀0
    have := mul_nonneg hM₁0 (norm_nonneg (padEnd m r))
    refine ⟨M₀ + M₁ + M₂ + ‖tailCoord m r‖ * M₀ + M₁ * ‖padEnd m r‖ + 1, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith
  refine ⟨P, hP0, fun k hk δ hδ hkδ q ↦ ⟨?_, ?_, ?_, fun y hy v hv ↦ ?_⟩⟩
  · rw [abs_mul]
    exact mul_le_mul (hkδ _).1 (((Real.norm_eq_abs _).ge.trans (hM₀ q)).trans h₀) (abs_nonneg _) hδ
  · rw [fibreDeriv_tail_mul hk hχ, fibreDeriv_comp_tailPoint hk]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    refine le_trans (add_le_add (mul_le_mul (hkδ _).1 (hM₁ q) (norm_nonneg _) hδ)
      (mul_le_mul (hM₀ q) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hkδ _).2 (norm_nonneg _))) (norm_nonneg _) hM₀0)) ?_
    linarith [mul_le_mul_of_nonneg_left h₁ hδ]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    change ‖fibreDeriv _ q (padEnd m r y)‖ ≤ _
    rw [fibreDeriv_tail_mul_apply hk hχ q (padEnd_mem_flag y), norm_mul, mul_assoc]
    refine mul_le_mul (hkδ _).1 (((fibreDeriv χ q).le_opNorm _).trans ?_) (norm_nonneg _) hδ
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁' (norm_nonneg y))
    rw [mul_assoc]
    exact mul_le_mul (hM₁ q) ((padEnd m r).le_opNorm y) (norm_nonneg _) hM₁0
  · rw [hessian_tail_mul hk hχ q hy hv, abs_mul, mul_assoc δ, mul_assoc δ]
    exact mul_le_mul (hkδ _).1 (((Real.norm_eq_abs _).ge.trans
      (ContinuousLinearMap.le_opNorm₂ _ y v)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((hM₂ q).trans h₂) (norm_nonneg y)) (norm_nonneg v)))
      (abs_nonneg _) hδ

/-- Where a change is a family of the last coordinates its differential vanishes on the first
ones. -/
theorem headDeriv_eq_zero_of_eqOn_tail (hk : IsSmoothAlongFibres k univ) (hN : IsOpen N)
    (heq : EqOn h (fun p ↦ k (tailPoint m r p)) N) {q : Point (m + r) l} (hq : q ∈ N) :
    headDeriv h q = 0 :=
  headDeriv_eq_zero_iff.2 fun u hu ↦ by
    rw [eqOn_fibreDeriv hN heq hq]
    exact fibreDeriv_comp_tailPoint_apply hk q hu

/-- **The jets on the first coordinates** are unchanged where a change is a family of the last
ones and the change of the label vanishes on the first ones. -/
theorem agreesOnFlag_jetAt_add_tail (hV : IsOpen V) (hf : IsSmoothAlongFibres f V)
    (hh : IsSmoothAlongFibres h univ) (hk : IsSmoothAlongFibres k univ) (hN : IsOpen N)
    (heq : EqOn h (fun p ↦ k (tailPoint m r p)) N) {q : Point (m + r) l} (hqV : q ∈ V)
    (hqN : q ∈ N) (ω : Label (m + r) l) {dω : Label (m + r) l}
    (hdω : ∀ a ∈ flag (m + r) m, dω q a = 0) :
    AgreesOnFlag m (jetAt f ω q) (jetAt (f + h) (ω + dω) q) := by
  have hh' : IsSmoothAlongFibres h V := hh.mono (subset_univ _)
  have hN₂ := eqOn_fibreDeriv hN (eqOn_fibreDeriv hN heq)
  refine ⟨fun a ha b _ ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · change fibreDeriv (fibreDeriv fun p ↦ f p + h p) q a b = _
    rw [fibreDeriv_two_add_eqOn hV hf hh' hqV, add_apply, add_apply, hN₂ hqN,
      (higherDeriv_comp_tailPoint_apply hk _ ha).1]
    simp [jetAt]
  · change fibreDeriv (fibreDeriv (fibreDeriv fun p ↦ f p + h p)) q a a a = _
    rw [fibreDeriv_three_add_eqOn hV hf hh' hqV, add_apply, add_apply, add_apply,
      eqOn_fibreDeriv hN hN₂ hqN, (higherDeriv_comp_tailPoint_apply hk _ ha).2]
    simp [jetAt]
  · simp [jetAt, hdω a ha]

/-- **A critical point of the changed family is on the graph** where the change is a family of
the last coordinates or its differential on the first ones is below that of the family. -/
theorem IsGraphBox.eq_graphPoint_of_fibreDeriv_add_eq_zero {D : Set (Point r l)}
    {σ : Point r l → Fin (m + r) → ℝ} (hbox : IsGraphBox f V D σ)
    (hh : IsSmoothAlongFibres h univ) (hk : IsSmoothAlongFibres k univ) (hN : IsOpen N)
    (heq : EqOn h (fun p ↦ k (tailPoint m r p)) N) {q : Point (m + r) l} (hqV : q ∈ V)
    (hq : fibreDeriv (f + h) q = 0) (hbd : q ∈ N ∨ ‖headDeriv h q‖ < ‖headDeriv f q‖) :
    tailPoint m r q ∈ D ∧ graphPoint σ (tailPoint m r q) = q := by
  refine hbox.eq_graphPoint hqV (headDeriv_eq_zero_iff.1 ?_)
  have h₁ : fibreDeriv f q + fibreDeriv h q = 0 :=
    (((hbox.smooth.hasFDerivAt hqV).add (hh.hasFDerivAt (mem_univ q))).fderiv).symm.trans hq
  have he : headDeriv f q = -headDeriv h q := by
    rw [headDeriv, headDeriv, eq_neg_of_add_eq_zero_left h₁, ContinuousLinearMap.neg_comp]
  rcases hbd with hqN | hlt
  · rw [he, headDeriv_eq_zero_of_eqOn_tail hk hN heq hqN, neg_zero]
  · rw [he, norm_neg] at hlt
    exact absurd hlt (lt_irrefl _)

namespace IsBlockGraph

variable {D D' : Set (Point r l)} {σ : Point r l → Fin (m + r) → ℝ}

/-- The last coordinates of a point of the graph are those of the base. -/
theorem tailPoint_graphPoint (hg : IsBlockGraph f V D σ) {v : Point r l} (hv : v ∈ D) :
    tailPoint m r (graphPoint σ v) = v :=
  Prod.ext (funext (hg.apply_coord v hv)) rfl

/-- **The graph is not moved** by a change which is a family of the last coordinates near it. -/
theorem add_tail (hg : IsBlockGraph f V D σ) (hD' : IsOpen D') (hD'D : D' ⊆ D)
    (hh : IsSmoothAlongFibres h univ) (hk : IsSmoothAlongFibres k univ) (hN : IsOpen N)
    (heq : EqOn h (fun p ↦ k (tailPoint m r p)) N) (hD'N : MapsTo (graphPoint σ) D' N) :
    IsBlockGraph (f + h) V D' σ where
  isOpen_domain := hg.isOpen_domain
  isOpen_base := hD'
  smooth := hg.smooth.add (hh.mono (subset_univ _))
  smooth_graph := hg.smooth_graph.mono hD'D
  mem_domain := hg.mem_domain.mono_left hD'D
  apply_coord v hv := hg.apply_coord v (hD'D hv)
  fibreDeriv_apply_eq_zero v hv u hu := by
    have h₁ : fibreDeriv (f + h) (graphPoint σ v) =
        fibreDeriv f (graphPoint σ v) + fibreDeriv h (graphPoint σ v) :=
      ((hg.smooth.hasFDerivAt (hg.mem_domain (hD'D hv))).add (hh.hasFDerivAt (mem_univ _))).fderiv
    rw [h₁, add_apply, hg.fibreDeriv_apply_eq_zero v (hD'D hv) u hu, zero_add]
    exact headDeriv_eq_zero_iff.1 (headDeriv_eq_zero_of_eqOn_tail hk hN heq (hD'N hv)) u hu

/-- The change adds the family to the restriction. -/
theorem eqOn_graphRestrict_add_tail (hg : IsBlockGraph f V D σ) (hD'D : D' ⊆ D)
    (heq : EqOn h (fun p ↦ k (tailPoint m r p)) N) (hD'N : MapsTo (graphPoint σ) D' N) :
    EqOn (graphRestrict (f + h) σ) (graphRestrict f σ + k) D' := fun v hv ↦ by
  simp [graphRestrict, heq (hD'N hv), hg.tailPoint_graphPoint (hD'D hv)]

/-- **Position after the change.** On the graph of a nondegenerate block in position the changed
family is in position when the restriction changed by the family of the last coordinates is. -/
theorem isPositionedAt_add_tail (hg : IsBlockGraph f V D σ) (hD' : IsOpen D') (hD'D : D' ⊆ D)
    (hh : IsSmoothAlongFibres h univ) (hk : IsSmoothAlongFibres k univ) (hN : IsOpen N)
    (heq : EqOn h (fun p ↦ k (tailPoint m r p)) N) (hD'N : MapsTo (graphPoint σ) D' N)
    {v : Point r l} (hv : v ∈ D')
    (hreg : ∀ y ∈ flag (m + r) m, (∀ u ∈ flag (m + r) m,
      fibreDeriv (fibreDeriv f) (graphPoint σ v) y u = 0) → y = 0)
    {ω dω : Label (m + r) l} {dk : Label r l}
    (hdω : dω (graphPoint σ v) = (dk v).comp (tailCoord m r))
    (hm : IsPositionedAt f ω m (graphPoint σ v))
    (hr : IsPositionedAt (graphRestrict f σ + k) (graphLabel ω σ + dk) r v) :
    IsPositionedAt (f + h) (ω + dω) (m + r) (graphPoint σ v) := by
  have hV := hg.mem_domain (hD'D hv)
  have hflag : AgreesOnFlag m (jetAt f ω (graphPoint σ v))
      (jetAt (f + h) (ω + dω) (graphPoint σ v)) :=
    agreesOnFlag_jetAt_add_tail hg.isOpen_domain hg.smooth hh hk hN heq hV (hD'N hv) ω
      fun a ha ↦ by simp [hdω, mem_flag_iff_tailCoord.1 ha]
  have hg' := hg.add_tail hD' hD'D hh hk hN heq hD'N
  refine (hg'.isPositionedAt_iff hv
    (fun y hy h0 ↦ hreg y hy fun u hu ↦ ((hflag.1 y hy u hu).symm.trans (h0 u hu) :))
    (ω + dω) (ω' := graphLabel ω σ + dk) ?_).2
    ⟨AgreesOnFlag.isInPosition le_rfl hflag hm, ?_⟩
  · refine ContinuousLinearMap.ext fun z ↦ ?_
    have hz : tailCoord m r (fibreDeriv σ v z) = z :=
      funext fun i ↦ hg.fibreDeriv_graph_coord (hD'D hv) z i
    simp [graphLabel, hdω, hz]
  · have hEq := hg.eqOn_graphRestrict_add_tail hD'D heq hD'N
    have h₂ := eqOn_fibreDeriv hD' (eqOn_fibreDeriv hD' hEq)
    unfold IsPositionedAt at hr ⊢
    rwa [h₂ hv, eqOn_fibreDeriv hD' h₂ hv]

end IsBlockGraph

end CobordismGeneral.FramedFunctions.Euclidean
