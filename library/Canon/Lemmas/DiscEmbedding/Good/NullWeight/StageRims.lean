/-
The circles of the copies of children have the weight of the caps on their first curves.
-/
import Canon.Lemmas.DiscEmbedding.Good.NullWeight.Loops

/-!
# The circles of the copies of children

A copy of a child carries copies of caps on the lines along its first curves, so its circle, which
lies in the normal closure of these lines, has the weight of the circles of those copies of caps.

## Main results

* `DiscEmbedding.CopyRoutes.loopWeight_stageRim`.
-/

open Set Complex

namespace DiscEmbedding

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

variable {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E] {A : CopyInput G E}
  {P : PlumbingList A}

namespace CopyRoutes

variable (R : CopyRoutes P) (k : ℕ) [Finite A.ι] [∀ c, Finite (A.J c)]

/-- The label of the copy of the cap on the first curve of a pair of a copy of a child. -/
def stageCapLabel : ∀ i : (R.layout k).StageCopy, A.J ((R.layout k).stage i) → CapLabel P
  | .inl c, j => .root c j
  | .inr m, j => .childCap m.1.1 m.1.2 j

/-- The copies of caps on the first curves of a copy of a child, at its position and offset. -/
theorem exists_stageCap (i : (R.layout k).StageCopy) (j : A.J ((R.layout k).stage i)) :
    ∃ i' : (R.layout k).CapCopy, i'.1 = R.stageCapLabel k i j ∧
      (R.layout k).cap i' = ⟨(R.layout k).stage i, j, false⟩ ∧
      (R.layout k).capPos i' = (R.layout k).stagePos i ∧
      (R.layout k).capVal i' = (R.layout k).stageVal i := by
  rcases i with c | m
  · exact ⟨⟨.root c j, trivial, Nat.zero_le k⟩, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨.childCap m.1.1 m.1.2 j, ⟨m.2.1, m.2.2.2.1, m.2.2.2.2⟩, m.2.2.1⟩, rfl, rfl, rfl, rfl⟩

/-- **The circle of a copy of a child has the weight of the copies of caps on it.** -/
theorem loopWeight_stageRim [T2Space E] [ContinuousConstSMul G E] (hA : A.RimInLines)
    (i : (R.layout k).StageCopy) {γ : C(Circle, (R.layout k).support)}
    (hγ : R.IsStageRim k i γ) {S : Set C(Circle, (R.layout k).support)} {c : ℕ}
    (hcaps : ∀ (j : A.J ((R.layout k).stage i)) (i' : (R.layout k).CapCopy),
      i'.1 = R.stageCapLabel k i j → ∀ γ', R.IsCapRim k i' γ' → LoopWeight S c γ') :
    LoopWeight S c γ := by
  have ha := (R.isValid_layout k).stageVal_mem i
  obtain ⟨γ₀, hγ₀⟩ := A.exists_rimLoop ((R.layout k).stage i) ha
  let f : C(A.rimDomain ((R.layout k).stage i) ((R.layout k).stageVal i), (R.layout k).support) :=
    ⟨_, R.continuous_stagePoint k i⟩
  have heq : f.comp γ₀ = γ := circleMap_ext fun y hy => Subtype.ext (by
    rw [hγ y hy]
    show _ • A.φ₁ _ ((γ₀ (Circle.exp (2 * Real.pi * y))).1, _) = _
    rw [hγ₀ y hy])
  rw [← heq, ← mul_one c]
  refine (hA _ _ ha γ₀ hγ₀).map_of_forall f ?_
  rintro l ⟨j, hl⟩
  obtain ⟨i', hlab, hcap, hpos, hval⟩ := R.exists_stageCap k i j
  obtain ⟨γ', hγ'⟩ := R.exists_isCapRim k i'
  have : f.comp l = γ' := circleMap_ext fun y hy => Subtype.ext (by
    rw [hγ' y, hcap, hpos, hval, ← R.stageLine_eq_capRim k i j hy, ← hl y hy]
    rfl)
  rw [this]
  exact hcaps j i' hlab γ' hγ'

end CopyRoutes

end DiscEmbedding
