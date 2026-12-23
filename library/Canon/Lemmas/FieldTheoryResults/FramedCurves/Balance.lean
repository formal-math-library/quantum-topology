/-
The signs of the ends of framed tangles.
-/
import Canon.Lemmas.Bordism.Higher.SignedCount
import Canon.Lemmas.FieldTheoryResults.FramedCurves.Positions

/-!
# The signs of the ends of a framed tangle balance

The cross products of the bases direct the curves of a framed tangle, so the signed number of its
points at the bottom is the signed number of its points at the top.

## Main results

* `FieldTheoryResults.FramedCurves.count_add_count`: the numbers of positive ends at the bottom and of
  negative ends at the top have the same sum as those of negative ends at the bottom and of
  positive ends at the top.
-/

open Set Topology Function InnerProductSpace HigherBord
open FurtherTheorems FurtherTheorems.FramedCurves
open scoped RealInnerProductSpace

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ} {a b : List Bool} (M : FramedCurves k a b)

/-- The tangent vectors on the side of the cross product of the basis. -/
def IsForward (x u : EuclideanSpace ℝ (Fin (k + 2))) : Prop :=
  x ∈ M.carrier ∧ u ∈ tangentSpace M.carrier x ∧ 0 < ⟪cross (M.frameAt x), u⟫

variable {M}

theorem isForward_cross {x : EuclideanSpace ℝ (Fin (k + 2))} (hx : x ∈ M.carrier) :
    IsForward M x (cross (M.frameAt x)) :=
  ⟨hx, cross_mem_tangentSpace hx,
    real_inner_self_pos.2 (cross_ne_zero (linearIndependent_frameAt hx))⟩

theorem IsForward.exists_smul (x u u' : EuclideanSpace ℝ (Fin (k + 2))) (h : IsForward M x u)
    (h' : IsForward M x u') : ∃ r : ℝ, 0 < r ∧ u' = r • u := by
  refine ⟨_, div_pos h'.2.2 h.2.2, ?_⟩
  by_contra h0
  refine inner_cross_ne_zero (linearIndependent_frameAt h.1) (sub_ne_zero.2 h0)
    (inner_frameAt h.1 (sub_mem h'.2.1 (Submodule.smul_mem _ _ h.2.1))) ?_
  rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ h.2.2.ne', sub_self]

/-- Around each point a framed tangle is an arc with forward velocities. -/
theorem nonempty_orientedArcChart (p : EuclideanSpace ℝ (Fin (k + 2))) (hp : p ∈ M.carrier) :
    Nonempty (OrientedArcChart M.carrier (IsForward M) p) := by
  obtain ⟨c, F, hc, hF⟩ := isSubmanifold_carrier (M := M) p hp
  let u := cross (M.frameAt p)
  have hu : fderiv ℝ F p u = 0 := tangentSpace_le_ker hF (cross_mem_tangentSpace hp)
  let P := innerSL ℝ u
  have hP : P u ≠ 0 := (isForward_cross hp).2.2.ne'
  have hsurj : Surjective ((fderiv ℝ F p).prod P) := by
    rintro ⟨y, τ⟩
    obtain ⟨e, rfl⟩ := hF.2.1 y
    exact ⟨e + ((τ - P e) / P u) • u, by simp [hu, hP]⟩
  have hbij : Bijective ((fderiv ℝ F p).prod P) := by
    refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := ((fderiv ℝ F p).prod P).toLinearMap) ?_).2 hsurj, hsurj⟩
    rw [← hc]
    simp [Module.finrank_prod]
  obtain ⟨V, B, ψ, hV, hpV, hB, hPB, hψp, hψ, hmem, hψP, hd⟩ := hF.exists_graph hp P hbij
  have hψc : ContinuousOn (fun g => ⟪cross (M.frameAt (ψ g)), fderiv ℝ ψ g 1⟫) B :=
    (continuous_cross.comp_continuousOn (continuousOn_frameAt.comp hψ.continuousOn
      fun g hg => (hmem g hg).1.1)).inner
      ((hψ.continuousOn_fderiv_of_isOpen hB le_rfl).clm_apply continuousOn_const)
  have h0 : 0 < ⟪cross (M.frameAt (ψ (P p))), fderiv ℝ ψ (P p) 1⟫ := by
    rw [hψp]
    exact one_pos.trans_eq (hd _ hPB 1).2.symm
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hB.mem_nhds hPB)
    ((hψc.continuousAt (hB.mem_nhds hPB)).eventually (lt_mem_nhds h0)))
  have hin : ∀ s ∈ Ioo (-δ) δ, P p + s ∈ B ∧
      0 < ⟪cross (M.frameAt (ψ (P p + s))), fderiv ℝ ψ (P p + s) 1⟫ := fun s hs => by
    refine hball ?_
    rw [Metric.mem_ball, dist_self_add_left, Real.norm_eq_abs, abs_lt]
    exact hs
  refine ⟨{
    δ := δ
    L := P
    α := fun s => ψ (P p + s)
    v := fun s => fderiv ℝ ψ (P p + s) 1
    W := V ∩ (fun y => P y - P p) ⁻¹' Ioo (-δ) δ
    δ_pos := hδ
    isOpen_W := hV.inter (isOpen_Ioo.preimage (P.continuous.sub continuous_const))
    mem_W := ⟨hpV, by simpa using hδ⟩
    α_zero := by rw [add_zero, hψp]
    hasDerivAt := fun s hs => ?_
    pos := fun s hs => ⟨(hmem _ (hin s hs).1).1.1, (hd _ (hin s hs).1 1).1, (hin s hs).2⟩
    α_mem := fun s hs => ⟨(hmem _ (hin s hs).1).1.1, (hmem _ (hin s hs).1).1.2, ?_⟩
    coord_α := fun s hs => (hmem _ (hin s hs).1).2
    coord_mem := fun y hy => hy.2.2
    α_coord := fun y hy => by rw [add_sub_cancel, (hψP y ⟨hy.1, hy.2.1⟩).2] }⟩
  · have h := ((hψ.differentiableOn one_ne_zero).differentiableAt
      (hB.mem_nhds (hin s hs).1)).hasFDerivAt.hasDerivAt
    simpa using h.comp_const_add (P p) s
  · rw [mem_preimage, (hmem _ (hin s hs).1).2, add_sub_cancel_left]
    exact hs

theorem cross_signFrame_height_ne_zero (s : Bool) :
    (cross (signFrame s) : EuclideanSpace ℝ (Fin (k + 2))) height ≠ 0 := fun h0 => by
  refine cross_ne_zero (linearIndependent_signFrame (k := k) s)
    ((eq_smul_up (s := s) fun j => ?_).trans (by rw [h0, zero_smul]))
  rw [real_inner_comm]
  exact inner_cross_apply j

/-- A standard basis directs the curves up or down, as its sign tells. -/
theorem cross_signFrame_height_iff (β s : Bool) :
    (if β then 0 < (cross (signFrame s) : EuclideanSpace ℝ (Fin (k + 2))) height else
      (cross (signFrame s) : EuclideanSpace ℝ (Fin (k + 2))) height < 0) ↔
      s = if β then upSign k else !upSign k := by
  rw [cross_signFrame_eq]
  rcases (cross_signFrame_height_ne_zero (k := k) true).lt_or_gt with h | h <;>
    cases β <;> cases s <;> simp [upSign, up, h, h.not_gt]

variable {c : List Bool} {t : ℝ} {x : Fin c.length → EuclideanSpace ℝ (Fin (k + 2))}

/-- If the points of a framed tangle on the level `t` have standard bases with the signs `c`, then
those at which the tangle goes up, or down, are those with one of the signs. -/
theorem ncard_orientedFibre (hx : Injective x)
    (hx' : ∀ r, x r ∈ M.carrier ∧ x r height = t ∧ M.frameAt (x r) = signFrame (c.get r))
    (h : ∀ y ∈ M.carrier, y height = t → ∃ r, x r = y) (β : Bool) :
    (orientedFibre M.carrier heightCLM (IsForward M) t β).ncard =
      c.count (if β then upSign k else !upSign k) := by
  have h1 : orientedFibre M.carrier heightCLM (IsForward M) t β =
      x '' ((Finset.univ.filter fun r => c.get r = if β then upSign k else !upSign k) :
        Finset (Fin c.length)) := by
    ext y
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hy, hyt, u, hu, hβ⟩
      obtain ⟨r, rfl⟩ := h y hy hyt
      refine ⟨r, (cross_signFrame_height_iff β _).1 ?_, rfl⟩
      obtain ⟨ρ, hρ, hu'⟩ := hu.exists_smul _ _ _ (isForward_cross hy)
      rw [← (hx' r).2.2, hu']
      cases β
      · exact mul_neg_of_pos_of_neg hρ hβ
      · exact mul_pos hρ hβ
    · rintro ⟨r, hr, rfl⟩
      refine ⟨(hx' r).1, (hx' r).2.1, _, isForward_cross (hx' r).1, ?_⟩
      rw [(hx' r).2.2]
      exact (cross_signFrame_height_iff β _).2 hr
  rw [h1, ncard_image_of_injective _ hx, ncard_coe_finset]
  exact Fin.card_filter_univ_eq_vector_get_eq_count _ (⟨c, rfl⟩ : List.Vector Bool c.length)

/-- **The signs of the ends balance**: the positive ends of a framed tangle at the bottom and its
negative ends at the top are as many as its negative ends at the bottom and its positive ends at
the top. -/
theorem count_add_count (M : FramedCurves k a b) :
    a.count true + b.count false = a.count false + b.count true := by
  obtain ⟨p, q, h⟩ := exists_hasPositions M
  have h0 := ncard_orientedFibre (M := M) (t := 0) (x := fun r => endPoint p q (.inl r))
    (h.injective_endPoint.comp Sum.inl_injective)
    (fun r => ⟨(h.endPoint_mem _).1, by simp [endPoint], (h.endPoint_mem _).2⟩) fun y hy hy' => by
      obtain ⟨r, hr⟩ := (h.bottom y hy'.le).1.1 hy
      exact ⟨r, by rw [hr, hy']; rfl⟩
  have h1 := ncard_orientedFibre (M := M) (t := 1) (x := fun r => endPoint p q (.inr r))
    (h.injective_endPoint.comp Sum.inr_injective)
    (fun r => ⟨(h.endPoint_mem _).1, by simp [endPoint], (h.endPoint_mem _).2⟩) fun y hy hy' => by
      obtain ⟨r, hr⟩ := (h.top y hy'.ge).1.1 hy
      exact ⟨r, by rw [hr, hy']; rfl⟩
  have h2 : orientedFibreCount M.carrier heightCLM (IsForward M) 0 =
      orientedFibreCount M.carrier heightCLM (IsForward M) 1 := by
    refine orientedFibreCount_eq IsForward.exists_smul nonempty_orientedArcChart ?_
      fun x hx hx' => ⟨_, isForward_cross hx, ?_⟩
    · rw [uIcc_of_le zero_le_one]
      exact isCompact_slab M
    · have hx0 : x height = 0 ∨ x height = 1 := hx'
      obtain ⟨s, hs⟩ := h.exists_signFrame hx (by rcases hx0 with h | h <;> simp [h])
      rw [hs]
      exact cross_signFrame_height_ne_zero s
  rw [orientedFibreCount, orientedFibreCount, h0, h0, h1, h1] at h2
  cases hk : upSign k <;> simp [hk] at h2 <;> omega

end FieldTheoryResults.FramedCurves
