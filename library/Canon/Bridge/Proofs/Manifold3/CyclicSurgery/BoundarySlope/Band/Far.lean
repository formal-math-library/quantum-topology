/-
Maps that agree away from some circles of the collar.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Setting
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Mathlib.Topology.UrysohnsLemma

/-!
# Maps that agree away from some circles

Sliding outwards along the collar over some angles, and not over others, deforms a set that is
made up along the collar of whole rays at all but the latter angles into the part that is not
within distance `1` of the torus over the former.  So two maps of the set that agree there induce
one homomorphism of fundamental groups.

## Main results

* `CyclicSurgery.Split.mapOfEq_eq_of_eqOn_far`
-/

open Set Topology
open scoped unitInterval NNReal

noncomputable section

namespace CyclicSurgery.Split

variable {M X : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace X] (S : Split M)

/-- A deformation that moves the points over the angles `Θ` out to distance two and fixes those
over the angles `Z`. -/
private theorem exists_push {Θ Z : Set Circle} (hΘ : IsClosed Θ) (hZ : IsClosed Z)
    (hΘZ : Disjoint Θ Z) :
    ∃ F : C(I × M, M), (∀ x, F (0, x) = x) ∧
      (∀ s x, (∀ q, S.collar q = x → q.1.2 ∈ Z ∨ 2 ≤ q.2) → F (s, x) = x) ∧
      (∀ s q, ∃ r, F (s, S.collar q) = S.collar (q.1, r)) ∧
      ∀ x q, S.collar q = F (1, x) → q.1.2 ∈ Θ → 1 < q.2 := by
  classical
  obtain ⟨χ, hχZ, hχΘ, hχI⟩ := exists_continuous_zero_one_of_isClosed hZ hΘ hΘZ.symm
  have he := S.isOpenEmbedding_collar
  let e := he.isEmbedding.toHomeomorph
  let lift : I → (Circle × Circle) × ℝ≥0 → ℝ≥0 := fun s q =>
    max q.2 ((2 * (s : ℝ) * χ q.1.2).toNNReal)
  let F : I × M → M := fun p =>
    if h : p.2 ∈ range S.collar then
      S.collar ((e.symm ⟨p.2, h⟩).1, lift p.1 (e.symm ⟨p.2, h⟩)) else p.2
  have hFc : ∀ s q, F (s, S.collar q) = S.collar (q.1, lift s q) := fun s q => by
    have h : S.collar q ∈ range S.collar := mem_range_self q
    simp only [F, dif_pos h]
    rw [show e.symm ⟨S.collar q, h⟩ = q from e.symm_apply_eq.2 (Subtype.ext rfl)]
  have hlift : ∀ s q, 2 ≤ q.2 → lift s q = q.2 := fun s q hq => max_eq_left <| by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal']
    have : (2 : ℝ) ≤ q.2 := by exact_mod_cast hq
    exact max_le (by nlinarith [s.2.2, s.2.1, (hχI q.1.2).1, (hχI q.1.2).2]) q.2.2
  have hfix : ∀ s x, (∀ q, S.collar q = x → q.1.2 ∈ Z ∨ 2 ≤ q.2) → F (s, x) = x := by
    intro s x hx
    by_cases h : x ∈ range S.collar
    · obtain ⟨q, rfl⟩ := h
      rw [hFc]
      refine congrArg S.collar (Prod.ext rfl ?_)
      rcases hx q rfl with hq | hq
      · simp [lift, show χ q.1.2 = 0 from hχZ hq]
      · exact hlift s q hq
    · exact dif_neg h
  let K : Set M := S.collar '' (univ ×ˢ Iic 2)
  have hK : IsClosed K := ((isCompact_univ.prod (by
    rw [← Icc_bot]
    exact isCompact_Icc)).image he.continuous).isClosed
  have hcont : Continuous F := continuous_iff_continuousAt.2 fun p => by
    by_cases h : p.2 ∈ range S.collar
    · obtain ⟨s, x⟩ := p
      obtain ⟨q, rfl⟩ := h
      refine ((IsOpenEmbedding.id.prodMap he).continuousAt_iff (x := (s, q))).1 ?_
      rw [show F ∘ Prod.map id S.collar = fun r : I × _ => S.collar (r.2.1, lift r.1 r.2) from
        funext fun r => hFc r.1 r.2]
      exact (he.continuous.comp (by fun_prop)).continuousAt
    · refine continuousAt_snd.congr ?_
      filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds (x := p)
        fun hp => h (image_subset_range _ _ hp)] with r hr
      refine (hfix r.1 r.2 fun q hq => Or.inr ?_).symm
      exact le_of_not_ge fun hq' => hr ⟨q, ⟨trivial, hq'⟩, hq⟩
  refine ⟨⟨F, hcont⟩, fun x => ?_, hfix, fun s q => ⟨_, hFc s q⟩, fun x q hq hθ => ?_⟩
  · by_cases h : x ∈ range S.collar
    · obtain ⟨q, rfl⟩ := h
      show F (0, S.collar q) = _
      rw [hFc]
      exact congrArg S.collar (Prod.ext rfl (by simp [lift]))
    · exact dif_neg h
  · by_cases h : x ∈ range S.collar
    · obtain ⟨q', rfl⟩ := h
      obtain rfl := he.injective (hq.trans (hFc 1 q'))
      have : χ q'.1.2 = 1 := hχΘ hθ
      simp only [lift, this]
      exact lt_max_of_lt_right (by simp)
    · exact absurd ⟨q, hq.trans (dif_neg h)⟩ h

/-- **Maps that agree far from some circles.** -/
theorem mapOfEq_eq_of_eqOn_far {Y : Set M} {Θ Z : Set Circle} (hΘ : IsClosed Θ) (hZ : IsClosed Z)
    (hΘZ : Disjoint Θ Z)
    (hY : ∀ q : (Circle × Circle) × ℝ≥0, S.collar q ∈ Y → q.1.2 ∉ Z → ∀ r,
      S.collar (q.1, r) ∈ Y)
    {f g : C(Y, X)}
    (hfg : ∀ y : Y, (∀ q, S.collar q = y → q.1.2 ∈ Θ → 1 < q.2) → f y = g y)
    {y₀ : Y} (hy₀ : ∀ q, S.collar q = y₀ → q.1.2 ∈ Z ∨ 2 ≤ q.2) {x : X} (hf : f y₀ = x) (hg : g y₀ = x) :
    FundamentalGroup.mapOfEq f hf = FundamentalGroup.mapOfEq g hg := by
  obtain ⟨F, hF0, hfix, hray, hfar⟩ := S.exists_push hΘ hZ hΘZ
  have hmem : ∀ s (y : Y), F (s, (y : M)) ∈ Y := fun s ⟨y, hy⟩ => by
    by_cases h : ∃ q, S.collar q = y ∧ q.1.2 ∉ Z
    · obtain ⟨q, rfl, hq⟩ := h
      obtain ⟨r, hr⟩ := hray s q
      show F (s, S.collar q) ∈ Y
      rw [hr]
      exact hY q hy hq r
    · rw [hfix s _ fun q hq => Or.inl (by_contra fun hc => h ⟨q, hq, hc⟩)]
      exact hy
  let H : C(I × Y, Y) := ⟨fun p => ⟨F (p.1, (p.2 : M)), hmem p.1 p.2⟩,
    (F.continuous.comp (by fun_prop)).subtype_mk _⟩
  let p₁ : C(Y, Y) := H.comp ⟨fun y => (1, y), by fun_prop⟩
  have hH₀ : ∀ s, H (s, y₀) = y₀ := fun s =>
    Subtype.ext (hfix s _ hy₀)
  have hhom : (p₁).HomotopicRel (ContinuousMap.id Y) {y₀} :=
    ⟨{ toFun := fun p => H (σ p.1, p.2)
       continuous_toFun := H.continuous.comp (by fun_prop)
       map_zero_left := fun y => by
         show H (σ 0, y) = H (1, y)
         rw [unitInterval.symm_zero]
       map_one_left := fun y => Subtype.ext (by
         show F (σ 1, (y : M)) = y
         rw [unitInterval.symm_one]
         exact hF0 y)
       prop' := fun s y hy => by
         rw [mem_singleton_iff.1 hy]
         exact (hH₀ (σ s)).trans (hH₀ 1).symm }⟩
  have hid := FundamentalGroup.mapOfEq_eq_id_of_homotopicRel hhom (hH₀ 1)
  have hcomp : f.comp p₁ = g.comp p₁ := ContinuousMap.ext fun y => hfg _ fun q hq => hfar _ q hq
  have e₁ := FundamentalGroup.mapOfEq_comp p₁ f (hH₀ 1) hf ((congrArg f (hH₀ 1)).trans hf)
  have e₂ := FundamentalGroup.mapOfEq_comp p₁ g (hH₀ 1) hg ((congrArg g (hH₀ 1)).trans hg)
  rw [hid, MonoidHom.comp_id] at e₁ e₂
  rw [e₁, e₂]
  simp only [hcomp]

end CyclicSurgery.Split

end
