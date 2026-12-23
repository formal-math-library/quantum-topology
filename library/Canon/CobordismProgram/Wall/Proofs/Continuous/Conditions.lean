import Canon.Bridge.Proofs.HigherBord.Natural.Framed
import Canon.CobordismProgram.DomainWall
import Canon.CobordismProgram.Wall.Proofs.Continuous.Model
import Canon.CobordismProgram.Wall.Proofs.Continuous.Side
import Canon.CobordismGeneral.Assembly.Proofs.FieldModel

/-!
# The conditions along the wall on members

A tuple of framed bordisms is one of framed bordisms with a domain wall exactly when each of its
members crosses the wall and is exact, and a continuous family of framed bordisms satisfies the
side condition of the wall exactly when each of its members crosses the wall.

## Main results

* `CobordismProgram.Wall.forall_isWall_iff`: smooth tuples.
* `CobordismProgram.Wall.isAdmissible_wallSide_iff`: continuous families.
-/

open CategoryTheory Set Bundle Canon Canon.Bordism HigherBord

noncomputable section

namespace CobordismProgram.Wall

variable {n m l : ℕ} {k : Fin (n + 1) → ℕ}

/-- The point of `ℝ^∞ × ℝ^(n+1)` and the parameter of a triple of the graph space. -/
abbrev triplePoint (z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) l) :
    Canon.Bordism.Ambient (n + 1) × ExtSimplex l :=
  ((z.1.1.1, z.1.1.2.1), z.1.1.2.2)

/-- Over a point of a part lie exactly the combinations of the vectors of its framing. -/
theorem mem_part_iff (p : FramedTuple (n + 1) m k l) {β : Fin m}
    {q : Canon.Bordism.Ambient (n + 1) × ExtSimplex l} (hq : q ∈ p.forget.toFamily.part β)
    (w : Canon.Bordism.Ambient (n + 1)) (c : EuclideanSpace ℝ (Fin (n + 1))) :
    ((FramedTuple.pointInf q, w), (⟨PUnit.unit, c⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))))) ∈ p.1.2 β ↔
      w = ∑ j, c j • (p.toFamily.member q.2).vec q.1 j := by
  rw [FramedTuple.mem_graph_iff p,
    FramedParamFamily.member_vec p.toFamily (e := q.1) (s := q.2) (mem_iUnion.2 ⟨β, hq⟩)]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hq, h⟩⟩

/-- The tangent vectors at a point of a part are the combinations of the vectors of its
framing. -/
theorem mem_span_iff (p : FramedTuple (n + 1) m k l)
    {q : Canon.Bordism.Ambient (n + 1) × ExtSimplex l}
    (hq : q ∈ p.forget.toFamily.total) (w : Canon.Bordism.Ambient (n + 1)) :
    w ∈ Submodule.span ℝ (tangentConeAt ℝ (p.toFamily.member q.2).base.union q.1) ↔
      ∃ c : EuclideanSpace ℝ (Fin (n + 1)), w = ∑ j, c j • (p.toFamily.member q.2).vec q.1 j := by
  rw [← (IsFramedMemberFamily.isBasis_vec (v := p.toFamily.member) ⟨p.toFamily, rfl⟩
      (ParamFamily.mem_union_member.2 hq)).2, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨WithLp.toLp 2 c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨fun j ↦ c j, hc.symm⟩⟩

/-- A tuple of framed bordisms has a domain wall exactly when each of its members crosses the wall
and is exact. -/
theorem forall_isWall_iff (p : FramedTuple (n + 1) m k l) :
    (∀ β, GraphInf.IsTransverse p.1.1 (p.1.2 β) ∧ GraphInf.IsInwardFramed (p.1.2 β)) ↔
      ∀ s, IsWallMember (p.toFamily.member s) ∧ IsExactMember (p.toFamily.member s) := by
  constructor
  · intro h s
    have key : ∀ e ∈ (p.toFamily.member s).base.union, e.1 0 = 0 → ∀ a,
        SignType.sign ((EuclideanSpace.single a (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1)))
            (Fin.last n)) = SignType.sign (((p.toFamily.member s).vec e a).1 0) := by
      intro e he h0 a
      obtain ⟨β, hβ⟩ := mem_iUnion.1 (ParamFamily.mem_union_member.1 he)
      exact (h β).2 _ ((mem_part_iff p (q := (e, s)) hβ _ (EuclideanSpace.single a 1)).2
        (by simp)) h0
    refine ⟨⟨fun e he h0 ↦ ?_, fun e he h0 i j hij ↦ ?_⟩, fun e he h0 a ha ↦ ?_⟩
    · have h₁ := key e he h0 (Fin.last n)
      simp only [PiLp.single_apply, if_true, sign_one] at h₁
      exact sign_eq_one_iff.1 h₁.symm
    · obtain ⟨β, hβ⟩ := mem_iUnion.1 (ParamFamily.mem_union_member.1 he)
      have hij' : (p.1.1 i).a j s ≤ e.2 i ∧ e.2 i ≤ (p.1.1 i).b j s := by
        simp only [sub_zero, add_zero] at hij
        exact hij
      obtain ⟨z', hz', he', hne, ht⟩ := (h β).1.2 i j
        ((FramedTuple.pointInf (e, s), ∑ b, (0 : EuclideanSpace ℝ (Fin (n + 1))) b •
          (p.toFamily.member s).vec e b), ⟨PUnit.unit, 0⟩)
        ((mem_part_iff p (q := (e, s)) hβ _ 0).2 rfl) h0 hij'.1 hij'.2
      obtain ⟨⟨x, w⟩, ⟨_, c⟩⟩ := z'
      obtain rfl : x = FramedTuple.pointInf (e, s) := he'
      exact ⟨w, (mem_span_iff p (q := (e, s)) (ParamFamily.mem_union_member.1 he) w).2
        ⟨c, (mem_part_iff p (q := (e, s)) hβ w c).1 hz'⟩, hne, ht⟩
    · have h₁ := key e he h0 a
      simp only [PiLp.single_apply, Ne.symm ha, if_false, sign_zero] at h₁
      exact sign_eq_zero_iff.1 h₁.symm
  · intro h β
    have split : ∀ z ∈ p.1.2 β, ∃ hq : triplePoint z ∈ p.forget.toFamily.part β,
        (triplePoint z).1 ∈ (p.toFamily.member (triplePoint z).2).base.union ∧
          z.1.2 = ∑ j, (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) j •
            (p.toFamily.member (triplePoint z).2).vec (triplePoint z).1 j := fun z hz ↦ by
      obtain ⟨⟨x, w⟩, ⟨_, c⟩⟩ := z
      have hq := ((FramedTuple.mem_graph_iff p).1 hz).1
      exact ⟨hq, ParamFamily.mem_union_member.2 (mem_iUnion.2 ⟨β, hq⟩),
        (mem_part_iff p (q := ((x.1, x.2.1), x.2.2)) hq w c).1 hz⟩
    have back : ∀ (q : Canon.Bordism.Ambient (n + 1) × ExtSimplex l),
        q ∈ p.forget.toFamily.part β → ∀ w ∈ Submodule.span ℝ
          (tangentConeAt ℝ (p.toFamily.member q.2).base.union q.1),
        ∃ c, ((FramedTuple.pointInf q, w), (⟨PUnit.unit, c⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))))) ∈ p.1.2 β :=
      fun q hq w hw ↦ by
      obtain ⟨c, hc⟩ := (mem_span_iff p (mem_iUnion.2 ⟨β, hq⟩) w).1 hw
      exact ⟨c, (mem_part_iff p hq w c).2 hc⟩
    refine ⟨⟨fun z hz h0 ↦ ?_, fun i j z hz h0 ha hb ↦ ?_⟩, fun z hz h0 ↦ ?_⟩
    · obtain ⟨hq, he, -⟩ := split z hz
      obtain ⟨c, hc⟩ := back _ hq
        ((p.toFamily.member (triplePoint z).2).vec (triplePoint z).1 (Fin.last n))
        ((IsFramedMemberFamily.isBasis_vec (v := p.toFamily.member) ⟨p.toFamily, rfl⟩ he).2.le
          (Submodule.subset_span (mem_range_self _)))
      exact ⟨_, hc, rfl, ((h _).1.positive _ he h0).ne'⟩
    · obtain ⟨hq, he, -⟩ := split z hz
      obtain ⟨v, hv, hv0, hvt⟩ := (h (triplePoint z).2).1.cutsWall _ he h0 i j
        (by simp only [sub_zero, add_zero]; exact ⟨ha, hb⟩)
      obtain ⟨c, hc⟩ := back _ hq v hv
      exact ⟨_, hc, rfl, hv0, hvt⟩
    · obtain ⟨hq, he, hsum⟩ := split z hz
      have hlast : z.1.2.1 0 = GraphInf.lastCoord z *
          ((p.toFamily.member (triplePoint z).2).vec (triplePoint z).1 (Fin.last n)).1 0 := by
        rw [hsum, Prod.fst_sum, Finset.sum_apply,
          Finset.sum_eq_single (Fin.last n) (fun a _ ha ↦ ?_) (by simp)]
        · rfl
        · show _ * _ = (0 : ℝ)
          rw [(h _).2 _ he h0 a ha, mul_zero]
      rw [hlast, sign_mul, sign_pos ((h _).1.positive _ he h0), mul_one]

variable {a : SimplexCategory}

/-- The members of a continuous family of framed bordisms. -/
abbrev framedMembers (σ : StructuredFamily (framingStructure (n + 1)) m k a) :
    TopologicalSimplex a.len → FramedMember (n + 1) m k :=
  (FramedParamFamily.topologicalEquiv.symm σ).member

/-- A continuous family satisfies the side condition of the wall exactly when each of its members
crosses the wall. -/
theorem isAdmissible_wallSide_iff (σ : StructuredFamily (framingStructure (n + 1)) m k a) :
    Excision.IsAdmissible (wallSide n) (⟨σ.family, Framing.toTangentField σ.str⟩ :
        StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) m k a) ↔
      ∀ s, IsWallMember (framedMembers σ s) := by
  let G := FramedParamFamily.topologicalEquiv.symm σ
  have hvec : ∀ p : σ.family.total,
      (framedMembers σ p.1.2).vec p.1.1 = (σ.str : Framing σ.family.total).vec p :=
    fun p ↦ FramedParamFamily.member_vec G (e := p.1.1) (s := p.1.2) p.2
  have htan : ∀ p : σ.family.total, verticalTangent σ.family.total p.1 =
      Submodule.span ℝ (tangentConeAt ℝ (framedMembers σ p.1.2).base.union p.1.1) :=
    fun p ↦ G.1.paramTangent_total_eq_span p.1
  constructor
  · rintro ⟨h₁, h₂⟩ s
    refine ⟨fun e he h0 ↦ ?_, fun e he h0 i j hij ↦ ?_⟩
    · rw [hvec ⟨(e, s), ParamFamily.mem_union_member.1 he⟩]
      exact h₁ ⟨(e, s), ParamFamily.mem_union_member.1 he⟩ h0
    · have hp : (e, s) ∈ σ.family.total := ParamFamily.mem_union_member.1 he
      obtain ⟨v, hv, hv0, hvt⟩ := h₂ i j ⟨(e, s), hp⟩
        (by simp only [sub_zero, add_zero] at hij; exact hij) h0 1 0
      exact ⟨v, (htan ⟨(e, s), hp⟩).le hv, hv0.trans_ne one_ne_zero, hvt⟩
  · intro h
    refine ⟨fun p h0 ↦ ?_, fun i j p hij h0 c w ↦ ?_⟩
    · show 0 < ((σ.str : Framing σ.family.total).vec p (Fin.last n)).1 0
      rw [← hvec p]
      exact (h p.1.2).positive _ (ParamFamily.mem_union_member.2 p.2) h0
    · obtain ⟨v, hv, hv0, hvt⟩ := (h p.1.2).cutsWall p.1.1 (ParamFamily.mem_union_member.2 p.2) h0
        i j (by simp only [sub_zero, add_zero]; exact hij)
      rw [← htan p] at hv
      obtain ⟨u, hu, hut⟩ := σ.family.isBordismFamily_total.submersive p.1 p.2 i j hij w
      refine ⟨u + ((c - u.1 0) / v.1 0) • v, add_mem hu (Submodule.smul_mem _ _ hv), ?_,
        fun i' hi' ↦ ?_⟩
      · simp [hv0]
      · simp [hvt i' hi', hut i' hi']

end CobordismProgram.Wall
