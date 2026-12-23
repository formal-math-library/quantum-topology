import Canon.Bridge.Proofs.HigherBord.Comparison.Shrink
import Canon.Bridge.Proofs.HigherBord.Families.Framed

/-!
# Members of families of framed tuples of bordisms

A framed member is a member with a function to frames, zero off the union of its parts; families
of framed tuples are the functions to framed members which are families with a framing continuous
on the total space.  They pull back, glue and shrink.

## Main definitions

* `HigherBord.FamilyMember.union`: the union of the parts of a member.
* `HigherBord.FramedMember n m k`: the framed members.
* `HigherBord.IsFramedMemberFamily`: the families of framed members.

## Main results

* `HigherBord.IsMemberFamily.framed`, `HigherBord.IsFramedMemberFamily.continuousOn_vec`
* `HigherBord.IsFramedMemberFamily.of_closedCover`, `HigherBord.IsFramedMemberFamily.shrink`
-/

open Set Canon.Bordism

namespace HigherBord

/-- The union of the parts of a member. -/
def FamilyMember.union {d m : ℕ} {k : Fin d → ℕ} (μ : FamilyMember d m k) :
    Set (Canon.Bordism.Ambient d) :=
  ⋃ β, μ.part β

variable {n m : ℕ} {k : Fin n → ℕ} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']

/-- The points of a tuple over a parameter are those of its member. -/
theorem ParamFamily.mem_union_member {d : ℕ} {k : Fin d → ℕ} {F : ParamFamily n d m k P}
    {e : Canon.Bordism.Ambient d} {s : P} : e ∈ (F.member s).union ↔ (e, s) ∈ F.total := by
  simp [FamilyMember.union, ParamFamily.member, ParamFamily.total]

/-- The vertical tangent spaces of a tuple are the tangent spaces of its members. -/
theorem ParamFamily.paramTangent_total_eq_span {d : ℕ} {k : Fin d → ℕ} (F : ParamFamily n d m k P)
    (p : Canon.Bordism.Ambient d × P) :
    paramTangent F.total p = Submodule.span ℝ (tangentConeAt ℝ (F.member p.2).union p.1) := by
  rw [paramTangent, show {e | (e, p.2) ∈ F.total} = (F.member p.2).union from
    Set.ext fun _ ↦ ParamFamily.mem_union_member.symm]

/-- A framed member: a member with vectors at each point. -/
@[ext]
structure FramedMember (n m : ℕ) (k : Fin n → ℕ) where
  /-- The member. -/
  base : FamilyMember n m k
  /-- The vectors. -/
  vec : Canon.Bordism.Ambient n → Fin n → Canon.Bordism.Ambient n

open Classical in
/-- The member of a framed tuple over a parameter: its vectors are zero off the member. -/
noncomputable def FramedParamFamily.member (F : FramedParamFamily n m k P) (s : P) :
    FramedMember n m k where
  base := F.1.member s
  vec e := if h : (e, s) ∈ F.1.total then F.vecAt h else 0

theorem FramedParamFamily.member_vec (F : FramedParamFamily n m k P) {e : Canon.Bordism.Ambient n}
    {s : P} (h : (e, s) ∈ F.1.total) : (F.member s).vec e = F.vecAt h :=
  dif_pos h

/-- The members of a pullback. -/
theorem FramedParamFamily.member_pull (F : FramedParamFamily n m k P) (g : C(P', P)) :
    (F.pull g).member = F.member ∘ g := by
  funext s
  refine FramedMember.ext rfl (funext fun e ↦ ?_)
  have hiff : (e, s) ∈ (F.pull g).1.total ↔ (e, g s) ∈ F.1.total :=
    Set.ext_iff.1 (F.1.total_pull g) (e, s)
  by_cases h : (e, g s) ∈ F.1.total
  · exact ((F.pull g).member_vec (hiff.2 h)).trans (F.member_vec h).symm
  · simp [FramedParamFamily.member, h, mt hiff.1 h]

/-- Two framed tuples have the same member when their members agree. -/
theorem FramedParamFamily.sameMember_iff {F : FramedParamFamily n m k P} {s : P}
    {F' : FramedParamFamily n m k P'} {s' : P'} :
    F.SameMember s F' s' ↔ F.member s = F'.member s' := by
  constructor
  · intro h
    refine FramedMember.ext (ParamFamily.sameMember_iff.1 h.1) (funext fun e ↦ ?_)
    by_cases he : (e, s) ∈ F.1.total
    · have he' := (h.1.mem_total_iff e).1 he
      rw [F.member_vec he, F'.member_vec he', h.2 e he he']
    · have he' : (e, s') ∉ F'.1.total := fun he' ↦ he ((h.1.mem_total_iff e).2 he')
      simp [FramedParamFamily.member, he, he']
  · intro h
    refine ⟨ParamFamily.sameMember_iff.2 (congrArg FramedMember.base h), fun e he he' ↦ ?_⟩
    rw [← F.member_vec he, ← F'.member_vec he', h]

/-- A framed tuple is determined by its members. -/
theorem FramedParamFamily.member_injective :
    Function.Injective (FramedParamFamily.member (n := n) (m := m) (k := k) (P := P)) :=
  fun _ _ h ↦ FramedParamFamily.eq_of_sameMember fun s ↦
    FramedParamFamily.sameMember_iff.2 (congrFun h s)

/-- A function to framed members is a family when it is the member function of a framed tuple. -/
def IsFramedMemberFamily (v : P → FramedMember n m k) : Prop :=
  ∃ F : FramedParamFamily n m k P, F.member = v

/-- Families of framed members pull back along continuous maps. -/
theorem IsFramedMemberFamily.comp {v : P → FramedMember n m k} (hv : IsFramedMemberFamily v)
    (φ : C(P', P)) : IsFramedMemberFamily (v ∘ φ) := by
  obtain ⟨F, rfl⟩ := hv
  exact ⟨F.pull φ, F.member_pull φ⟩

/-- Forgetting the vectors leaves a family. -/
theorem IsFramedMemberFamily.isMemberFamily {v : P → FramedMember n m k}
    (hv : IsFramedMemberFamily v) : IsMemberFamily n fun s ↦ (v s).base := by
  obtain ⟨F, rfl⟩ := hv
  exact ⟨F.1, rfl⟩

/-- The vectors of a family of framed members are continuous on the total space. -/
theorem IsFramedMemberFamily.continuousOn_vec {v : P → FramedMember n m k}
    (hv : IsFramedMemberFamily v) :
    ContinuousOn (fun p : Canon.Bordism.Ambient n × P ↦ (v p.2).vec p.1)
      {p | p.1 ∈ (v p.2).base.union} := by
  obtain ⟨F, rfl⟩ := hv
  rw [continuousOn_iff_continuous_domRestrict]
  have hm : ∀ x : {p : Canon.Bordism.Ambient n × P | p.1 ∈ (F.member p.2).base.union},
      x.1 ∈ F.1.total := fun x ↦ ParamFamily.mem_union_member.1 x.2
  exact (F.2.continuous_vec.comp (continuous_subtype_val.subtype_mk hm)).congr fun x ↦
    (F.member_vec (hm x)).symm

/-- The vectors of a family of framed members form bases of the tangent spaces. -/
theorem IsFramedMemberFamily.isBasis_vec {v : P → FramedMember n m k}
    (hv : IsFramedMemberFamily v) {s : P} {e : Canon.Bordism.Ambient n}
    (he : e ∈ (v s).base.union) :
    LinearIndependent ℝ ((v s).vec e) ∧ Submodule.span ℝ (range ((v s).vec e)) =
      Submodule.span ℝ (tangentConeAt ℝ (v s).base.union e) := by
  obtain ⟨F, rfl⟩ := hv
  have he' := ParamFamily.mem_union_member.1 he
  rw [F.member_vec he']
  exact ⟨F.2.linearIndependent _, (F.2.span_eq _).trans (F.1.paramTangent_total_eq_span (e, s))⟩

/-- The vectors of a family of framed members vanish off the members. -/
theorem IsFramedMemberFamily.vec_eq_zero {v : P → FramedMember n m k}
    (hv : IsFramedMemberFamily v) {s : P} {e : Canon.Bordism.Ambient n}
    (he : e ∉ (v s).base.union) : (v s).vec e = 0 := by
  obtain ⟨F, rfl⟩ := hv
  exact dif_neg fun h ↦ he (ParamFamily.mem_union_member.2 h)

/-- A family of members with vectors continuous on the total space, forming bases of the
tangent spaces and zero elsewhere, is a family of framed members. -/
theorem IsMemberFamily.framed {v : P → FamilyMember n m k} (hv : IsMemberFamily n v)
    {w : P → Canon.Bordism.Ambient n → Fin n → Canon.Bordism.Ambient n}
    (hc : ContinuousOn (fun p : Canon.Bordism.Ambient n × P ↦ w p.2 p.1)
      {p | p.1 ∈ (v p.2).union})
    (hw : ∀ s, ∀ e ∈ (v s).union, LinearIndependent ℝ (w s e) ∧
      Submodule.span ℝ (range (w s e)) = Submodule.span ℝ (tangentConeAt ℝ (v s).union e))
    (h0 : ∀ s, ∀ e ∉ (v s).union, w s e = 0) :
    IsFramedMemberFamily fun s ↦ ⟨v s, w s⟩ := by
  obtain ⟨G, rfl⟩ := hv
  have hmem : ∀ p : G.total, p.1.1 ∈ (G.member p.1.2).union := fun p ↦
    ParamFamily.mem_union_member.2 p.2
  let φ : ParamFraming G.total :=
    { vec := fun p ↦ w p.1.2 p.1.1
      continuous_vec := hc.comp_continuous continuous_subtype_val hmem
      linearIndependent := fun p ↦ (hw _ _ (hmem p)).1
      span_eq := fun p ↦ (hw _ _ (hmem p)).2.trans (G.paramTangent_total_eq_span p.1).symm }
  refine ⟨⟨G, φ⟩, funext fun s ↦ FramedMember.ext rfl (funext fun e ↦ ?_)⟩
  by_cases he : (e, s) ∈ G.total
  · exact FramedParamFamily.member_vec ⟨G, φ⟩ he
  · exact (dif_neg he).trans (h0 s e fun h ↦ he (ParamFamily.mem_union_member.1 h)).symm

/-- Being a family of framed members is local for finite closed covers. -/
theorem IsFramedMemberFamily.of_closedCover {ι : Type} [Finite ι] {v : P → FramedMember n m k}
    (C : ι → Set P) (hC : ∀ j, IsClosed (C j)) (hcov : ∀ x, ∃ j, x ∈ C j)
    (hv : ∀ j, IsFramedMemberFamily fun x : C j ↦ v x) : IsFramedMemberFamily v := by
  choose F hF using hv
  obtain ⟨G, hG⟩ := FramedParamFamily.exists_glue hC hcov F fun j j' x h h' ↦
    FramedParamFamily.sameMember_iff.2
      ((congrFun (hF j) ⟨x, h⟩).trans (congrFun (hF j') ⟨x, h'⟩).symm)
  refine ⟨G, funext fun x ↦ ?_⟩
  obtain ⟨j, hj⟩ := hcov x
  exact (FramedParamFamily.sameMember_iff.1 (hG j ⟨x, hj⟩)).trans (congrFun (hF j) ⟨x, hj⟩)

/-- The shrinking of a framed member keeps its vectors. -/
noncomputable def FramedMember.shrink (θ : ℝ) (μ : FramedMember n m k) : FramedMember n m k :=
  ⟨μ.base.shrink θ, μ.vec⟩

/-- Shrinking keeps families of framed members. -/
theorem IsFramedMemberFamily.shrink {v : P → FramedMember n m k} (hv : IsFramedMemberFamily v)
    (θ : C(P, ℝ)) : IsFramedMemberFamily fun s ↦ (v s).shrink (θ s) :=
  (hv.isMemberFamily.shrink θ).framed hv.continuousOn_vec
    (fun _ _ he ↦ hv.isBasis_vec he) fun _ _ he ↦ hv.vec_eq_zero he

end HigherBord
