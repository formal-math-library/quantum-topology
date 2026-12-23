import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Height

/-!
# Disjoint unions of members

Two members have a union: the value of the first where it has one and of the second elsewhere.
Families of members with disjoint carriers have a family of unions, and a member with no point
at a height is the union of its parts below and above it.

## Main definitions

* `CobordismProgram.Delooping.joinMember`: the union.
* `CobordismProgram.Delooping.cutBelow`: the part below a height.

## Main results

* `CobordismProgram.Delooping.isFamily_joinMember`: unions of disjoint families are families.
* `CobordismProgram.Delooping.joinMember_cut`: a member cut at an empty height.
-/

open Set Filter CobordismProgram.Submanifolds
open scoped Topology

noncomputable section

namespace CobordismProgram.Delooping

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : FieldKind E}

/-- The union of two members. -/
def joinMember (μ ν : Member D) : Member D := fun e => (μ e).or (ν e)

/-- The points of a union of members. -/
theorem carrier_joinMember (μ ν : Member D) :
    carrier (joinMember μ ν) = carrier μ ∪ carrier ν := by
  ext e
  simp [carrier, joinMember, Option.isSome_or]

/-- Outside the first member a union is the second. -/
theorem joinMember_of_notMem_left {μ ν : Member D} {e : E} (he : e ∉ carrier μ) :
    joinMember μ ν e = ν e := by
  simp [joinMember, eq_none_of_notMem he]

/-- Outside the second member a union is the first. -/
theorem joinMember_of_notMem_right {μ ν : Member D} {e : E} (he : e ∉ carrier ν) :
    joinMember μ ν e = μ e := by
  simp [joinMember, eq_none_of_notMem he]

/-- The empty member is a unit for unions. -/
@[simp]
theorem joinMember_emptyMember (μ : Member D) : joinMember μ (emptyMember D) = μ :=
  funext fun _ => Option.or_none

/-- Unions of members are associative. -/
theorem joinMember_assoc (μ ν ρ : Member D) :
    joinMember (joinMember μ ν) ρ = joinMember μ (joinMember ν ρ) :=
  funext fun _ => Option.or_assoc

/-- The part of a member below the height `a`. -/
def cutBelow (u : E →L[ℝ] ℝ) (a : ℝ) : Member D → Member D :=
  Submanifolds.restrict {e | u e < a}

/-- The points of a member cut below a level. -/
theorem carrier_cutBelow {u : E →L[ℝ] ℝ} {a : ℝ} {μ : Member D} :
    carrier (cutBelow u a μ) = carrier μ ∩ {e | u e < a} :=
  carrier_restrict _ _

/-- A member with no point at height `a` is the union of its parts below and above. -/
theorem joinMember_cut {u : E →L[ℝ] ℝ} {a : ℝ} {μ : Member D} (h : EmptyAt u a μ) :
    joinMember (cutBelow u a μ) (cutAbove u a μ) = μ := by
  funext e
  rcases lt_trichotomy (u e) a with he | he | he
  · rw [joinMember_of_notMem_right (by rw [carrier_cutAbove]; exact fun h' => he.not_gt h'.2)]
    exact restrict_of_mem μ he
  · have hn : e ∉ carrier μ := fun h' => h e h' he
    rw [joinMember_of_notMem_left (by rw [carrier_cutBelow]; exact fun h' => hn h'.1),
      eq_none_of_notMem hn]
    exact eq_none_of_notMem (by rw [carrier_cutAbove]; exact fun h' => hn h'.1)
  · rw [joinMember_of_notMem_left (by rw [carrier_cutBelow]; exact fun h' => he.not_gt h'.2)]
    exact restrict_of_mem μ he

variable [FiniteDimensional ℝ E] {d : ℕ} {P : Type*} [TopologicalSpace P] {v w : P → Member D}

/-- Unions of closed families with disjoint carriers form a family. -/
theorem isFamily_joinMember (hv : IsFamily D d univ v) (hw : IsFamily D d univ w)
    (h : ∀ s, Disjoint (carrier (v s)) (carrier (w s))) :
    IsFamily D d univ fun s => joinMember (v s) (w s) := by
  refine .of_local (fun _ => subset_univ _) fun e _ s => ?_
  by_cases he : e ∈ carrier (v s)
  · refine ⟨(closure (familyGraph w))ᶜ, v, univ, isClosed_closure.isOpen_compl,
      fun hcl => (h s).notMem_of_mem_left he (hw.isClosed _ hcl trivial), hv, trivial,
        fun q hq => ?_⟩
    exact joinMember_of_notMem_right fun hc => hq (subset_closure hc)
  · refine ⟨(closure (familyGraph v))ᶜ, w, univ, isClosed_closure.isOpen_compl,
      fun hcl => he (hv.isClosed _ hcl trivial), hw, trivial, fun q hq => ?_⟩
    exact joinMember_of_notMem_left fun hc => hq (subset_closure hc)

/-- Unions of confined families are confined. -/
theorem isConfined_joinMember {N k : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin N))}
    {v w : P → Member D} (hv : IsConfined k v) (hw : IsConfined k w) :
    IsConfined k fun s => joinMember (v s) (w s) := fun s₀ R => by
  obtain ⟨C, hC⟩ := hv s₀ R
  obtain ⟨C', hC'⟩ := hw s₀ R
  refine ⟨max C C', ?_⟩
  filter_upwards [hC, hC'] with s hs hs' e he hR j hj
  rw [carrier_joinMember] at he
  rcases he with he | he
  · exact (hs e he hR j hj).trans (le_max_left _ _)
  · exact (hs' e he hR j hj).trans (le_max_right _ _)

/-- Unions of members of a class of confined families with disjoint carriers. -/
theorem isMember_joinMember {N k : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin N))} {P : Type}
    [TopologicalSpace P] {v w : P → Member D} (hv : (confinedClass D d k).IsMember v)
    (hw : (confinedClass D d k).IsMember w) (h : ∀ s, Disjoint (carrier (v s)) (carrier (w s))) :
    (confinedClass D d k).IsMember fun s => joinMember (v s) (w s) :=
  ⟨isFamily_joinMember hv.1 hw.1 h, isConfined_joinMember hv.2 hw.2⟩

end CobordismProgram.Delooping
