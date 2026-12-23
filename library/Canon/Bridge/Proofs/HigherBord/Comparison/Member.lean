import Canon.Bridge.Proofs.HigherBord.Families.Basic

/-!
# Members of families of bordisms

The member of a tuple of families over a parameter: the end points of the intervals and the parts
in `ℝ^∞ × ℝ^d`.  A family is determined by its members, and being a family of tuples is local for
finite closed covers of the parameters.

## Main definitions

* `HigherBord.FamilyMember`: members.
* `HigherBord.ParamFamily.member`: the member over a parameter.
* `HigherBord.IsMemberFamily`: the functions to members which come from tuples of families.
-/

open Set

namespace HigherBord

variable {n d m : ℕ} {k : Fin d → ℕ} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']

/-- A member of a family of tuples of bordisms: end points of intervals and `m` subsets of
`ℝ^∞ × ℝ^d`. -/
@[ext]
structure FamilyMember (d m : ℕ) (k : Fin d → ℕ) where
  /-- The left end points. -/
  lo : ∀ i, Fin (k i + 1) → ℝ
  /-- The right end points. -/
  hi : ∀ i, Fin (k i + 1) → ℝ
  /-- The parts. -/
  part : Fin m → Set (Canon.Bordism.Ambient d)

/-- The member of a tuple of families over a parameter. -/
def ParamFamily.member (F : ParamFamily n d m k P) (s : P) : FamilyMember d m k where
  lo i j := F.grid.lo i j s
  hi i j := F.grid.hi i j s
  part β := {e | (e, s) ∈ F.part β}

/-- The members of a pullback. -/
theorem ParamFamily.member_pull (F : ParamFamily n d m k P) (g : C(P', P)) :
    (F.pull g).member = F.member ∘ g :=
  rfl

/-- Two tuples have the same member when their members agree. -/
theorem ParamFamily.sameMember_iff {F : ParamFamily n d m k P} {s : P}
    {F' : ParamFamily n d m k P'} {s' : P'} :
    F.SameMember s F' s' ↔ F.member s = F'.member s' := by
  refine ⟨fun h ↦ FamilyMember.ext (funext fun i ↦ funext fun j ↦ (h.1 i j).1)
    (funext fun i ↦ funext fun j ↦ (h.1 i j).2) (funext fun β ↦ Set.ext fun e ↦ h.2 e β),
    fun h ↦ ⟨fun i j ↦ ⟨congrFun (congrFun (congrArg FamilyMember.lo h) i) j,
      congrFun (congrFun (congrArg FamilyMember.hi h) i) j⟩, fun e β ↦ ?_⟩⟩
  exact Set.ext_iff.1 (congrFun (congrArg FamilyMember.part h) β) e

/-- A tuple is determined by its members. -/
theorem ParamFamily.member_injective :
    Function.Injective (ParamFamily.member (n := n) (d := d) (m := m) (k := k) (P := P)) :=
  fun _ _ h ↦ ParamFamily.eq_of_sameMember fun s ↦ ParamFamily.sameMember_iff.2 (congrFun h s)

/-- A function to members is a family when it is the member function of a tuple of families. -/
def IsMemberFamily (n : ℕ) (v : P → FamilyMember d m k) : Prop :=
  ∃ F : ParamFamily n d m k P, F.member = v

/-- Families pull back along continuous maps. -/
theorem IsMemberFamily.comp {v : P → FamilyMember d m k} (hv : IsMemberFamily n v)
    (φ : C(P', P)) : IsMemberFamily n (v ∘ φ) := by
  obtain ⟨F, rfl⟩ := hv
  exact ⟨F.pull φ, F.member_pull φ⟩

/-- Being a family is local for finite closed covers. -/
theorem IsMemberFamily.of_closedCover {ι : Type} [Finite ι] {v : P → FamilyMember d m k}
    (C : ι → Set P) (hC : ∀ j, IsClosed (C j)) (hcov : ∀ x, ∃ j, x ∈ C j)
    (hv : ∀ j, IsMemberFamily n fun x : C j ↦ v x) : IsMemberFamily n v := by
  choose F hF using hv
  obtain ⟨G, hG⟩ := ParamFamily.exists_glue hC hcov F fun j j' x h h' ↦
    ParamFamily.sameMember_iff.2 ((congrFun (hF j) ⟨x, h⟩).trans (congrFun (hF j') ⟨x, h'⟩).symm)
  refine ⟨G, funext fun x ↦ ?_⟩
  obtain ⟨j, hj⟩ := hcov x
  exact (ParamFamily.sameMember_iff.1 (hG j ⟨x, hj⟩)).trans (congrFun (hF j) ⟨x, hj⟩)

end HigherBord
