import Canon.Bridge.Proofs.HigherBord.Smoothing.FramedIntervals
import Canon.Bridge.Proofs.HigherBord.Smoothing.Tuples

/-!
# Smoothing tuples of framed bordisms

The vectors of a framing are independent fields of tangent vectors, as many as the dimension, so
they deform with a smoothing of the members to bases of the new tangent spaces.

## Main results

* `HigherBord.hasFramedSmoothing`
-/

open Set Canon.Bordism

namespace HigherBord

variable {n m : ℕ} {k : Fin n → ℕ} {P : Type} [TopologicalSpace P]

/-- The tangent spaces of a tuple have the dimension of the tuple. -/
theorem ParamFamily.finrank_paramTangent_total (F : ParamFamily n n m k P)
    {p : Canon.Bordism.Ambient n × P} (hp : p ∈ F.total) :
    FiniteDimensional ℝ (paramTangent F.total p) ∧
      Module.finrank ℝ (paramTangent F.total p) = n := by
  obtain ⟨N, hN⟩ := F.exists_forall_isParamFamilyIn
  have hzero : ∀ q ∈ F.total, ∀ j, N ≤ j → q.1.1 j = 0 := fun q hq ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hq
    exact (hN β).eq_zero q hβ
  obtain ⟨x, rfl⟩ := exists_paramIncl (hzero p hp)
  rw [paramTangent_paramIncl hzero]
  refine ⟨inferInstance, ?_⟩
  rw [← (Submodule.equivMapOfInjective (inclLinear n N).toLinearMap
    (Function.LeftInverse.injective projLinear_inclLinear) _).finrank_eq]
  exact (F.isFibrewiseSubmanifold_total hN).finrank_span_tangentConeAt hp

/-- Roomy framed tuples which are smooth on some faces can be smoothed. -/
theorem hasFramedSmoothing (n m : ℕ) (k : Fin n → ℕ) : HasFramedSmoothing n m k := by
  classical
  refine hasFramedSmoothing_of_smoothIntervals fun {l} F v hv hr hF hI ↦ ?_
  obtain ⟨G, rfl⟩ := hv
  let X : Canon.Bordism.Ambient n × ExtSimplex l → Fin n → Canon.Bordism.Ambient n :=
    fun p ↦ (G.member p.2).vec p.1
  have hXc : ContinuousOn X G.1.total :=
    (IsFramedMemberFamily.continuousOn_vec ⟨G, rfl⟩).mono fun p hp ↦
      ParamFamily.mem_union_member.2 hp
  have hX : ∀ p (hp : p ∈ G.1.total), X p = G.2.vec ⟨p, hp⟩ := fun p hp ↦ G.member_vec hp
  have hXi : ∀ p ∈ G.1.total, LinearIndependent ℝ (X p) := fun p hp ↦
    (hX p hp).symm ▸ G.2.linearIndependent ⟨p, hp⟩
  have hXt : ∀ p ∈ G.1.total, ∀ i, X p i ∈ paramTangent G.1.total p := fun p hp i ↦ by
    rw [hX p hp, ← G.2.span_eq ⟨p, hp⟩]
    exact Submodule.subset_span (mem_range_self i)
  have hr' : IsRoomyFamily G.1.member := hr
  have hF' : IsSmoothOnFaces n F G.1.member := hF
  have hI' : ∀ i j, ExtSimplex.IsSmooth (G.1.grid.lo i j) ∧
      ExtSimplex.IsSmooth (G.1.grid.hi i j) := fun i j ↦ hI i j
  obtain ⟨W, Y, hYc, hY, hp, hWr, hW⟩ :=
    exists_tupleSmoothing (q := n) G.1 F hr' hF' hI' X hXc hXi hXt
  let vec : ExtSimplex l × unitInterval → Canon.Bordism.Ambient n → Fin n →
      Canon.Bordism.Ambient n := fun q e ↦ if (e, q) ∈ W.total then Y (e, q) else 0
  have hfam : IsFramedMemberFamily fun q ↦ (⟨W.member q, vec q⟩ : FramedMember n m k) := by
    refine IsMemberFamily.framed ⟨W, rfl⟩ ?_ (fun q e he ↦ ?_) fun q e he ↦
      if_neg fun h ↦ he (ParamFamily.mem_union_member.2 h)
    · exact (hYc.congr fun p hp ↦ if_pos hp).mono fun p hp ↦ ParamFamily.mem_union_member.1 hp
    · have he' := ParamFamily.mem_union_member.1 he
      simp only [vec, he', if_true]
      obtain ⟨hli, hmem⟩ := hY _ he'
      refine ⟨hli, ?_⟩
      rw [← W.paramTangent_total_eq_span (e, q)]
      obtain ⟨_, hdim⟩ := W.finrank_paramTangent_total he'
      exact Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 hmem))
        ((finrank_span_eq_card hli).trans ((Fintype.card_fin n).trans hdim.symm))
  have hfix : ∀ s t, (t = 0 ∨ ∃ j ∈ F, s.1 j = 0) →
      (⟨W.member (s, t), vec (s, t)⟩ : FramedMember n m k) = G.member s := fun s t hst ↦ by
    obtain ⟨hm, hv⟩ := hW s t hst
    refine FramedMember.ext hm (funext fun e ↦ ?_)
    have hiff : (e, (s, t)) ∈ W.total ↔ (e, s) ∈ G.1.total :=
      (ParamFamily.sameMember_iff.2 hm).mem_total_iff e
    by_cases he : (e, s) ∈ G.1.total
    · exact (if_pos (hiff.2 he)).trans (hv e he)
    · simp [vec, FramedParamFamily.member, he, mt hiff.1 he]
  exact ⟨fun q ↦ ⟨W.member q, vec q⟩, hfam, fun s ↦ hfix s 0 (Or.inl rfl), hp, hWr,
    fun j hj s t hs ↦ hfix s t (Or.inr ⟨j, hj, hs⟩)⟩

/-- The comparison of the `Γ`-objects of framed bordisms is a weak equivalence at every level. -/
theorem isWeakEquivalence_framedComparison_app (n : ℕ) (m : HigherCat.SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((framedComparison n).app m).app K) :=
  isWeakEquivalence_framedComparison (fun m k ↦ hasFramedSmoothing n m k) m K

end HigherBord
