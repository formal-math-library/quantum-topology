/-
A storey of height two is a capped body.
-/
import Canon.Lemmas.DiscEmbedding.Good.CappedBody

/-!
# The capped body of a storey of height two

The top stage of a storey of height two is the root, the stages on its sockets are the children,
and their caps are the caps.  The first children are built before the second, so of the discs of
the first children only the kept parts are known to miss the second children.

## Main results

* `DiscEmbedding.IsStorey.exists_cappedBody`: the capped body, inside the storey.
-/

open Set Metric Complex
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A point of the circle of a disc with a collar lies on its framed circle. -/
theorem PlumbedDiscs.HasCollar.exists_eq_core {ι : Type*} {D : PlumbedDiscs J M ι} {i : ι}
    {C : ℂ × ℂ → M} (hC : D.HasCollar i C) {x : ℂ} (hx : ‖x‖ = 1) :
    ∃ s : ℝ, D.toFun i (x, 0) = C ((s : ℂ), 0) := by
  obtain ⟨δ, hδ, h⟩ := hC
  refine ⟨arg x / (2 * Real.pi), ?_⟩
  have h' := h (arg x / (2 * Real.pi)) 0 0 (by simpa using hδ) (by simpa using hδ)
  have hx' : exp ((2 * Real.pi * (arg x / (2 * Real.pi)) : ℝ) * I) = x := by
    rw [mul_div_cancel₀ _ (by positivity)]
    simpa [hx] using norm_mul_exp_arg_mul_I x
  rw [hx', sub_zero, ofReal_one, one_mul, zero_re, zero_im] at h'
  exact h'

/-- **A storey of height two is a capped body**: its top stage is the root, and all pieces lie
in it. -/
theorem IsStorey.exists_cappedBody {X : Set M} {κ : Type} {C : κ → ℂ × ℂ → M} {S : Set M}
    {P : Set (Σ ι : Type, PlumbedDiscs J M ι)} (h : IsStorey J X C 2 P S) : ∃ B : CappedBody J M κ,
      B.root.StagesAttachedTo X ∧ (∀ k, B.root.HasCollar k (C k)) ∧
      (∀ pq ∈ B.root.pairs, Disjoint (B.root.tube pq ∪ B.root.punctured pq) X) ∧
      (∀ pq ∈ B.root.pairs, pq.1.1 = pq.2.1) ∧
      B.root.stages ⊆ S ∧ (∀ b, (B.child b).stages ⊆ S) ∧
      (∀ b b', (B.cap b b').support ⊆ S) ∧ (∀ b b', (B.cap b b').IsBalancedSelf) ∧
      ∀ D, D ∈ P ↔ ∃ b b', D = ⟨_, B.cap b b'⟩ := by
  obtain _ | ⟨T, hX, hC, hoff, hself, hA, hB⟩ := h
  obtain _ | ⟨TA, hXA, hCA, hoA, -, hA₁, hA₀⟩ := hA
  obtain _ | ⟨TB, hXB, hCB, hoB, -, hB₁, hB₀⟩ := hB
  obtain ⟨DA₁, xA₁, cA₁, bA₁⟩ | _ := hA₁
  obtain ⟨DA₀, xA₀, cA₀, bA₀⟩ | _ := hA₀
  obtain ⟨DB₁, xB₁, cB₁, bB₁⟩ | _ := hB₁
  obtain ⟨DB₀, xB₀, cB₀, bB₀⟩ | _ := hB₀
  have hroot : ∀ pq : {pq // pq ∈ T.pairs}, ∀ y ∈ T.punctured pq.1, y ∈ T.stages :=
    fun pq y hy => mem_iUnion.2
      ⟨pq.1.1.1, T.mem_stage_iff.2 (Or.inr ⟨pq.1, pq.2, rfl, Or.inr hy⟩)⟩
  -- the circles of children lie in the root, the circles of caps in the bulges of their children
  have rimA : ∀ i x, ‖x‖ = 1 → TA.toFun i (x, 0) ∈ T.stages := fun i x hx => by
    obtain ⟨s, hs⟩ := (hCA i).exists_eq_core hx
    rw [hs]
    exact hroot i _ (T.socket_core_mem_punctured true i s)
  have rimB : ∀ i x, ‖x‖ = 1 → TB.toFun i (x, 0) ∈ T.stages := fun i x hx => by
    obtain ⟨s, hs⟩ := (hCB i).exists_eq_core hx
    rw [hs]
    exact hroot i _ (T.socket_core_mem_punctured false i s)
  have bulA : Disjoint TA.bulges (X ∪ T.stages) :=
    disjoint_iUnion₂_left.2 fun pq h => hoA pq h
  have bulB : Disjoint TB.bulges (X ∪ T.stages ∪ (TA.stages ∪ DA₁.support ∪ DA₀.support)) :=
    disjoint_iUnion₂_left.2 fun pq h => hoB pq h
  have bulsub : ∀ {κ' : Type} (U : TubedDiscs J M κ'), U.bulges ⊆ U.stages := fun U y hy => by
    obtain ⟨pq, h, hy⟩ := mem_iUnion₂.1 hy
    exact mem_iUnion.2 ⟨pq.1.1, U.mem_stage_iff.2 (Or.inr ⟨pq, h, rfl, hy⟩)⟩
  have bul : ∀ {κ' : Type} (U : TubedDiscs J M κ') (b : Bool) (q : {pq // pq ∈ U.pairs}) (s : ℝ),
      U.socket b q ((s : ℂ), 0) ∈ U.bulges := fun U b q s =>
    mem_iUnion₂.2 ⟨q.1, q.2, Or.inr (U.socket_core_mem_punctured b q s)⟩
  have capA : ∀ (b : Bool) (D : PlumbedDiscs J M {pq // pq ∈ TA.pairs}),
      (∀ k, D.HasCollar k (TA.socket b k)) → ∀ i x, ‖x‖ = 1 → D.toFun i (x, 0) ∈ TA.bulges :=
    fun b D hD i x hx => by
      obtain ⟨s, hs⟩ := (hD i).exists_eq_core hx
      exact hs ▸ bul TA b i s
  have capB : ∀ (b : Bool) (D : PlumbedDiscs J M {pq // pq ∈ TB.pairs}),
      (∀ k, D.HasCollar k (TB.socket b k)) → ∀ i x, ‖x‖ = 1 → D.toFun i (x, 0) ∈ TB.bulges :=
    fun b D hD i x hx => by
      obtain ⟨s, hs⟩ := (hD i).exists_eq_core hx
      exact hs ▸ bul TB b i s
  let child : Bool → TubedDiscs J M {pq // pq ∈ T.pairs} := fun
    | false => TA
    | true => TB
  let cap : ∀ b : Bool, Bool → PlumbedDiscs J M {pq // pq ∈ (child b).pairs} := fun
    | false, false => DA₁
    | false, true => DA₀
    | true, false => DB₁
    | true, true => DB₀
  -- a kept point of a second child in a first child is on the root
  have hAB : ∀ y ∈ TB.stages, y ∈ TA.stages ∪ DA₁.support ∪ DA₀.support → y ∈ T.stages := by
    intro y hy hyA
    obtain ⟨i, hy⟩ := mem_iUnion.1 hy
    obtain ⟨x, hx, rfl⟩ | ⟨pq, h, -, hy⟩ := TB.mem_stage_iff.1 hy
    · exact rimB i x ((hXB i x hx).1 (Or.inr hyA))
    · exact absurd (Or.inr hyA) (disjoint_left.1 bulB (mem_iUnion₂.2 ⟨pq, h, hy⟩))
  have hdisc : ∀ {κ' : Type} (D : PlumbedDiscs J M κ') (i : κ'), ∀ x ∈ closedBall (0 : ℂ) 1,
      D.toFun i (x, 0) ∈ D.support := fun D i x hx => mem_iUnion.2 ⟨i, x, hx, rfl⟩
  have hsup : ∀ {κ' : Type} (D : PlumbedDiscs J M κ') (y : M), y ∈ D.support →
      ∃ i, ∃ x ∈ closedBall (0 : ℂ) 1, D.toFun i (x, 0) = y := fun D y hy => mem_iUnion.1 hy
  refine ⟨{
    root := T
    child := child
    cap := cap
    hasCollar_child := ?_
    hasCollar_cap := ?_
    cap_self := ?_
    child_root := ?_
    bulges_root := ?_
    child_child := ?_
    bulges_child := ?_
    cap_root := ?_
    cap_child := ?_
    cap_cap := ?_ }, hX, hC, hoff, hself, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _)
    exacts [hCA, hCB]
  · rintro (_ | _) (_ | _)
    exacts [cA₁, cA₀, cB₁, cB₀]
  · rintro (_ | _) (_ | _)
    exacts [bA₁.1, bA₀.1, bB₁.1, bB₀.1]
  · rintro (_ | _) i x hx hy
    exacts [(hXA i x hx).1 (Or.inr hy), (hXB i x hx).1 (Or.inl (Or.inr hy))]
  · rintro (_ | _)
    exacts [bulA.mono_right subset_union_right,
      bulB.mono_right (subset_union_right.trans subset_union_left)]
  · rintro (_ | _) i x hx hy
    · exact (hXA i x hx).1 (Or.inr (hAB _ hy
        (Or.inl (Or.inl (mem_iUnion.2 ⟨i, TA.mem_stage_iff.2 (Or.inl ⟨x, hx, rfl⟩)⟩)))))
    · exact (hXB i x hx).1 (Or.inr (Or.inl (Or.inl hy)))
  · rintro (_ | _)
    · exact disjoint_left.2 fun y hy hy' => disjoint_left.1 bulA hy
        (Or.inr (hAB y hy' (Or.inl (Or.inl (bulsub TA hy)))))
    · exact disjoint_left.2 fun y hy hy' => disjoint_left.1 bulB hy
        (Or.inr (Or.inl (Or.inl hy')))
  · rintro (_ | _) (_ | _) <;> refine disjoint_left.2 fun y hy hy' => ?_ <;>
      obtain ⟨i, x, hx, rfl⟩ := hsup _ y hy
    · exact disjoint_left.1 bulA (capA _ _ cA₁ i x ((xA₁ i x hx).1 (Or.inl (Or.inr hy'))))
        (Or.inr hy')
    · exact disjoint_left.1 bulA (capA _ _ cA₀ i x ((xA₀ i x hx).1 (Or.inl (Or.inl (Or.inr hy')))))
        (Or.inr hy')
    · exact disjoint_left.1 bulB (capB _ _ cB₁ i x ((xB₁ i x hx).1 (Or.inl (Or.inl (Or.inr hy')))))
        (Or.inl (Or.inr hy'))
    · exact disjoint_left.1 bulB
        (capB _ _ cB₀ i x ((xB₀ i x hx).1 (Or.inl (Or.inl (Or.inl (Or.inr hy'))))))
        (Or.inl (Or.inr hy'))
  · rintro (_ | _) (_ | _) i x hx (_ | _) hy
    · exact (xA₁ i x hx).1 (Or.inr hy)
    · exact (xA₁ i x hx).1
        (Or.inl (Or.inr (hAB _ hy (Or.inl (Or.inr (hdisc DA₁ i x hx))))))
    · exact (xA₀ i x hx).1 (Or.inl (Or.inr hy))
    · exact (xA₀ i x hx).1
        (Or.inl (Or.inl (Or.inr (hAB _ hy (Or.inr (hdisc DA₀ i x hx))))))
    · exact (xB₁ i x hx).1 (Or.inl (Or.inr (Or.inl (Or.inl hy))))
    · exact (xB₁ i x hx).1 (Or.inr hy)
    · exact (xB₀ i x hx).1 (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl hy)))))
    · exact (xB₀ i x hx).1 (Or.inl (Or.inr hy))
  · -- a cap built later, at a point of an earlier family, is at its circle
    rintro (_ | _) (_ | _) (_ | _) (_ | _) hne i x hx hy <;>
      try (exact absurd rfl hne)
    all_goals obtain ⟨i', x', hx', he⟩ := hsup _ _ hy
    · have h' := capA _ _ cA₀ i' x' ((xA₀ i' x' hx').1 (Or.inr (he ▸ hdisc DA₁ i x hx)))
      exact (xA₁ i x hx).1 (Or.inr (bulsub TA (he ▸ h')))
    · have h' := capB _ _ cB₁ i' x'
        ((xB₁ i' x' hx').1 (Or.inl (Or.inr (Or.inl (Or.inr (he ▸ hdisc DA₁ i x hx))))))
      exact absurd (Or.inr (Or.inl (Or.inr (hdisc DA₁ i x hx))))
        (disjoint_left.1 bulB (he ▸ h'))
    · have h' := capB _ _ cB₀ i' x'
        ((xB₀ i' x' hx').1 (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (he ▸ hdisc DA₁ i x hx)))))))
      exact absurd (Or.inr (Or.inl (Or.inr (hdisc DA₁ i x hx))))
        (disjoint_left.1 bulB (he ▸ h'))
    · exact (xA₀ i x hx).1 (Or.inr hy)
    · have h' := capB _ _ cB₁ i' x'
        ((xB₁ i' x' hx').1 (Or.inl (Or.inr (Or.inr (he ▸ hdisc DA₀ i x hx)))))
      exact absurd (Or.inr (Or.inr (hdisc DA₀ i x hx))) (disjoint_left.1 bulB (he ▸ h'))
    · have h' := capB _ _ cB₀ i' x'
        ((xB₀ i' x' hx').1 (Or.inl (Or.inl (Or.inr (Or.inr (he ▸ hdisc DA₀ i x hx))))))
      exact absurd (Or.inr (Or.inr (hdisc DA₀ i x hx))) (disjoint_left.1 bulB (he ▸ h'))
    · exact (xB₁ i x hx).1 (Or.inl (Or.inr (Or.inl (Or.inr hy))))
    · exact (xB₁ i x hx).1 (Or.inl (Or.inr (Or.inr hy)))
    · have h' := capB _ _ cB₀ i' x' ((xB₀ i' x' hx').1 (Or.inr (he ▸ hdisc DB₁ i x hx)))
      exact (xB₁ i x hx).1 (Or.inr (bulsub TB (he ▸ h')))
    · exact (xB₀ i x hx).1 (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr hy)))))
    · exact (xB₀ i x hx).1 (Or.inl (Or.inl (Or.inr (Or.inr hy))))
    · exact (xB₀ i x hx).1 (Or.inr hy)
  · exact fun y hy => Or.inl (Or.inl hy)
  · rintro (_ | _) y hy
    exacts [Or.inl (Or.inr (Or.inl (Or.inl hy))), Or.inr (Or.inl (Or.inl hy))]
  · rintro (_ | _) (_ | _) y hy
    exacts [Or.inl (Or.inr (Or.inl (Or.inr hy))), Or.inl (Or.inr (Or.inr hy)),
      Or.inr (Or.inl (Or.inr hy)), Or.inr (Or.inr hy)]
  · rintro (_ | _) (_ | _)
    exacts [bA₁, bA₀, bB₁, bB₀]
  · intro D
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl))
      exacts [⟨false, false, rfl⟩, ⟨false, true, rfl⟩, ⟨true, false, rfl⟩, ⟨true, true, rfl⟩]
    · rintro ⟨_ | _, _ | _, rfl⟩
      exacts [Or.inl (Or.inl rfl), Or.inl (Or.inr rfl), Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

end DiscEmbedding
