/-
The star charts of a clasper with an edge cut at its node.
-/
import Canon.Lemmas.FurtherTheory.HomologyCylinders.NodeSplit.EdgeRemoval
import Canon.Lemmas.FurtherNotions.NullClaspers.LoopCut.Basic

/-!
# Cutting an edge at a node

An edge with an end at the only node of a clasper is cut: the node becomes shorter and a leaf is
joined to it by a new edge, and a second leaf, which is linked with the first one, takes over the
old edge.

## Main results

* `StatementNotions.NullType.isStarAtlas_cut`: the charts of the new clasper fit together.
-/

open Set Function Clasper Clasper.TreeSurgery
open FurtherTheory.HomologyCylinders FurtherNotions.NullClaspers
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.NullType

variable {nl nd nn ne : ℕ}

/-! ### The places -/

/-- The places of the clasper after the cut: an old place is kept, except that the place `i` of the
node `v` moves to the leaf `false`; the place `i` of the node and the leaf `true` are the two ends
of the new edge. -/
def cutPlace [IsEmpty (Fin nd)] (v : Fin nn) (i : Fin 3) :
    (Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) ⊕ Unit × Bool ≃ (Fin nl ⊕ Bool) ⊕ Fin nn × Fin 3 :=
  Equiv.trans
    { toFun := Sum.elim (Sum.elim (fun l => .inl (.inl l)) (Sum.elim isEmptyElim .inr))
        fun b => .inl (.inr b.2)
      invFun := Sum.elim (Sum.elim (fun l => .inl (.inl l)) fun b => .inr ((), b))
        fun x => .inl (.inr (.inr x))
      left_inv := by
        rintro ((l | d | x) | ⟨⟨⟩, b⟩)
        exacts [rfl, isEmptyElim d, rfl, rfl]
      right_inv := by rintro ((l | b) | x) <;> rfl }
    (Equiv.swap (.inl (.inr false)) (.inr (v, i)))

section Places

variable [IsEmpty (Fin nd)] {v : Fin nn} {i : Fin 3}

theorem cutPlace_leaf (l : Fin nl) :
    cutPlace (nd := nd) v i (.inl (.inl l)) = .inl (.inl l) := by
  show Equiv.swap (α := (Fin nl ⊕ Bool) ⊕ Fin nn × Fin 3) (.inl (.inr false)) (.inr (v, i))
    (.inl (.inl l)) = _
  exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

theorem cutPlace_self :
    cutPlace (nl := nl) (nd := nd) v i (.inl (.inr (.inr (v, i)))) = .inl (.inr false) := by
  show Equiv.swap (α := (Fin nl ⊕ Bool) ⊕ Fin nn × Fin 3) (.inl (.inr false)) (.inr (v, i))
    (.inr (v, i)) = _
  exact Equiv.swap_apply_right _ _

theorem cutPlace_node {x : Fin nn × Fin 3} (hx : x ≠ (v, i)) :
    cutPlace (nl := nl) (nd := nd) v i (.inl (.inr (.inr x))) = .inr x := by
  show Equiv.swap (α := (Fin nl ⊕ Bool) ⊕ Fin nn × Fin 3) (.inl (.inr false)) (.inr (v, i))
    (.inr x) = _
  exact Equiv.swap_apply_of_ne_of_ne (by simp) fun h => hx (Sum.inr_injective h)

theorem cutPlace_true :
    cutPlace (nl := nl) (nd := nd) v i (.inr ((), true)) = .inl (.inr true) := by
  show Equiv.swap (α := (Fin nl ⊕ Bool) ⊕ Fin nn × Fin 3) (.inl (.inr false)) (.inr (v, i))
    (.inl (.inr true)) = _
  exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

theorem cutPlace_false :
    cutPlace (nl := nl) (nd := nd) v i (.inr ((), false)) = .inr (v, i) := by
  show Equiv.swap (α := (Fin nl ⊕ Bool) ⊕ Fin nn × Fin 3) (.inl (.inr false)) (.inr (v, i))
    (.inl (.inr false)) = _
  exact Equiv.swap_apply_left _ _

end Places

/-- The incidences after the cut: the old edges and one new edge. -/
def cutEnds [IsEmpty (Fin nd)] (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (v : Fin nn) (i : Fin 3) : (Fin nl ⊕ Bool) ⊕ Fin nn × Fin 3 ≃ (Fin ne ⊕ Unit) × Bool :=
  (cutPlace v i).symm.trans
    ((ends.sumCongr (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _).symm)

section Ends

variable [IsEmpty (Fin nd)] {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {v : Fin nn} {i : Fin 3}

theorem cutEnds_inl (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    cutEnds ends v i (cutPlace v i (.inl x)) = (.inl (ends x).1, (ends x).2) := by
  simp [cutEnds]

theorem cutEnds_inr (b : Bool) :
    cutEnds ends v i (cutPlace (nl := nl) (nd := nd) v i (.inr ((), b))) = (.inr (), b) := by
  simp [cutEnds]

end Ends

/-! ### The charts -/

/-- The constituent of the old clasper in whose chart a leaf or node after the cut lies. -/
def cutStar (v : Fin nn) : (Fin nl ⊕ Bool) ⊕ Fin nn → Fin nl ⊕ Fin nd ⊕ Fin nn
  | .inl (.inl l) => .inl l
  | .inl (.inr _) => .inr (.inr v)
  | .inr u => .inr (.inr u)

/-- A leaf or node after the cut in the chart of the old constituent: the short node `s`, the leaf
`l` joined to it and the leaf `r`, turned to the place `i`.  Every node is shortened, so this
describes the cut only if the clasper has a single node, as `isStarAtlas_cut` assumes. -/
def cutMove (i : Fin 3) (s l r : ℝ × ℂ → ℝ × ℂ) : (Fin nl ⊕ Bool) ⊕ Fin nn → ℝ × ℂ → ℝ × ℂ
  | .inl (.inl _) => id
  | .inl (.inr b) => slotRot i ∘ bif b then l else r
  | .inr _ => slotRot i ∘ s ∘ slotRotInv i

/-- The domain of a node is symmetric under the turns to the slots. -/
theorem slotRot_mem_nodeDomain' (k : Fin 3) {p : ℝ × ℂ} (hp : p ∈ nodeDomain) :
    slotRot k p ∈ nodeDomain := by
  rcases hp with hp | hp
  · refine .inl ⟨hp.1, ?_⟩
    show ‖slotDir k * p.2‖ < 3
    rw [norm_mul, norm_slotDir, one_mul]
    exact hp.2
  · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact .inr (mem_iUnion.2 ⟨k + j, q, hq, (slotRot_add k j q).symm⟩)

theorem slotRotInv_slotRot_eq (i k : Fin 3) (q : ℝ × ℂ) :
    slotRotInv i (slotRot k q) = slotRot (k - i) q := by
  rw [eq_comm, ← slotRot_eq_iff, slotRot_add, add_sub_cancel]

theorem slotRotInv_mem_nodeDomain (k : Fin 3) {p : ℝ × ℂ} (hp : p ∈ nodeDomain) :
    slotRotInv k p ∈ nodeDomain := by
  have h := slotRot_mem_nodeDomain' (0 - k) hp
  rwa [← slotRotInv_slotRot_eq, slotRot_zero] at h

/-- The box around the band lies in the domain of a node. -/
theorem stdOverlap_subset_nodeDomain : stdOverlap ⊆ nodeDomain := fun q hq =>
  .inr (mem_iUnion.2 ⟨0, q, ⟨hq.1, by linarith [hq.2.1], hq.2.2⟩, slotRot_zero q⟩)

/-- A point on the side of slot `0` does not lie in the band at another slot. -/
theorem re_slotRot_le_of_mem_stdOverlap {k : Fin 3} (hk : k ≠ 0) {q : ℝ × ℂ}
    (hq : q ∈ stdOverlap) : (slotRot k q).2.re ≤ 3 / 2 := by
  have hq' := slotRot_mem_nodeDomain' k (stdOverlap_subset_nodeDomain hq)
  have h := re_slotRotInv_le_of_ne hq' hk.symm (by
    rw [slotRotInv_slotRot]
    linarith [hq.2.1])
  rwa [show slotRotInv 0 (slotRot k q) = slotRot k q by simp [slotRotInv, slotDir]] at h

variable {s l r f : ℝ × ℂ → ℝ × ℂ} {ν : Bool → ℝ × ℂ → ℝ × ℂ} {S : Set (ℝ × ℂ)}
  (h : IsLoopCut s l r f ν S) {v : Fin nn} {i : Fin 3}
include h

/-- A leaf or node after the cut lies in the chart of the old constituent. -/
theorem cutMove_mem {c : (Fin nl ⊕ Bool) ⊕ Fin nn} {p : ℝ × ℂ} (hp : p ∈ starDomain c) :
    cutMove i s l r c p ∈ chartDomain (cutStar (nd := nd) v c) := by
  rcases c with (a | ⟨⟨⟩⟩) | u
  · exact hp
  · exact slotRot_mem_nodeDomain' i (h.right p hp).2.1
  · exact slotRot_mem_nodeDomain' i (h.left p hp).2.1.1
  · exact slotRot_mem_nodeDomain' i (h.node _ (slotRotInv_mem_nodeDomain i hp)).2.1

/-- The leaves and nodes after the cut lie in the old charts with positive Jacobian. -/
theorem smoothPosAt_cutMove {c : (Fin nl ⊕ Bool) ⊕ Fin nn} {p : ℝ × ℂ} (hp : p ∈ starDomain c) :
    SmoothPosAt (cutMove i s l r c) p := by
  rcases c with (a | ⟨⟨⟩⟩) | u
  · exact smoothPosAt_id p
  · exact (smoothPosAt_slotRot _ _).comp (h.right p hp).1
  · exact (smoothPosAt_slotRot _ _).comp (h.left p hp).1
  · exact (smoothPosAt_slotRot _ _).comp ((h.node _ (slotRotInv_mem_nodeDomain i hp)).1.comp
      (smoothPosAt_slotRotInv i p))

/-- At the other slots the short node looks like the old one. -/
theorem cutMove_node {k : Fin 3} (hk : k ≠ i) {q : ℝ × ℂ} (hq : q ∈ stdOverlap ∪ tubeRegion)
    (u : Fin nn) : cutMove (nl := nl) i s l r (.inr u) (slotRot k q) = slotRot k q := by
  show slotRot i (s (slotRotInv i (slotRot k q))) = _
  rw [slotRotInv_slotRot_eq, h.node_eq _ (sub_ne_zero.2 hk) q hq, slotRot_add, add_sub_cancel]

variable [IsEmpty (Fin nd)] [Subsingleton (Fin nn)]

omit h in
/-- An old place lies at the old constituent. -/
theorem endConstituent_eq_cutStar (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    endConstituent x = cutStar v (placeStar (cutPlace v i (.inl x))) := by
  rcases x with a | d | ⟨u, k⟩
  · rw [cutPlace_leaf]
    rfl
  · exact isEmptyElim d
  · obtain rfl := Subsingleton.elim u v
    by_cases hk : k = i
    · subst hk
      rw [cutPlace_self]
      rfl
    · rw [cutPlace_node fun e => hk (congrArg Prod.snd e)]
      rfl

/-- At an old place other than the one of the cut the leaf or node looks as before, near the band
and along the solid torus. -/
theorem cutMove_slotRot_of_ne {x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hx : x ≠ .inr (.inr (v, i)))
    {q : ℝ × ℂ} (hq : q ∈ stdOverlap ∪ tubeRegion) :
    cutMove i s l r (placeStar (cutPlace v i (.inl x)))
      (slotRot (placeSlot (cutPlace v i (.inl x))) q) = slotRot (endSlot x) q := by
  rcases x with a | d | ⟨u, k⟩
  · rw [cutPlace_leaf]
    rfl
  · exact isEmptyElim d
  · obtain rfl := Subsingleton.elim u v
    have hk : k ≠ i := fun e => hx (by rw [e])
    rw [cutPlace_node fun e => hk (congrArg Prod.snd e)]
    exact cutMove_node h hk hq u

/-- At an old place the leaf or node looks as before near the band. -/
theorem cutMove_slotRot (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {q : ℝ × ℂ} (hq : q ∈ stdOverlap) :
    cutMove i s l r (placeStar (cutPlace v i (.inl x)))
      (slotRot (placeSlot (cutPlace v i (.inl x))) q) = slotRot (endSlot x) q := by
  by_cases hx : x = .inr (.inr (v, i))
  · subst hx
    rw [cutPlace_self]
    show slotRot i (r (slotRot 0 q)) = slotRot i q
    rw [slotRot_zero, h.right_eq q hq]
  · exact cutMove_slotRot_of_ne h hx (.inl hq)

/-- A point of a leaf or node after the cut which lies in an old band lies at the old place. -/
theorem cutPlace_of_mem_stdOverlap {c : (Fin nl ⊕ Bool) ⊕ Fin nn} {p q : ℝ × ℂ}
    (hp : p ∈ starDomain c) {x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3}
    (hx : endConstituent x = cutStar v c) (hq : q ∈ stdOverlap)
    (e : cutMove i s l r c p = slotRot (endSlot x) q) :
    placeStar (cutPlace v i (.inl x)) = c ∧ p = slotRot (placeSlot (cutPlace v i (.inl x))) q := by
  have hq0 : q ∈ leafDomain := stdOverlap_subset_leafDomain hq
  rcases x with a | d | ⟨u, k⟩
  · rcases c with (a' | b) | u
    · obtain rfl : a = a' := Sum.inl_injective hx
      rw [cutPlace_leaf]
      exact ⟨rfl, e⟩
    · exact absurd hx Sum.inl_ne_inr
    · exact absurd hx Sum.inl_ne_inr
  · exact isEmptyElim d
  · obtain rfl := Subsingleton.elim u v
    have key : ∀ {z : ℝ × ℂ}, slotRot i z = slotRot k q → z = slotRot (k - i) q := fun e =>
      slotRot_injective i (by rw [slotRot_add, add_sub_cancel]; exact e)
    have hfar : ∀ {z : ℝ × ℂ}, k ≠ i → z = slotRot (k - i) q → ¬ 3 / 2 < z.2.re := fun hk e => by
      rw [e]
      exact not_lt.2 (re_slotRot_le_of_mem_stdOverlap (sub_ne_zero.2 hk) hq)
    rcases c with (a' | ⟨⟨⟩⟩) | u'
    · exact absurd hx Sum.inr_ne_inl
    · have e' : r p = slotRot (k - i) q := key e
      by_cases hk : k = i
      · subst hk
        rw [sub_self, slotRot_zero, ← h.right_eq q hq] at e'
        rw [cutPlace_self]
        exact ⟨rfl, (h.right_inj hp hq0 e').trans (slotRot_zero q).symm⟩
      · exact absurd (h.right p hp).2.2 (hfar hk e')
    · have e' : l p = slotRot (k - i) q := key e
      by_cases hk : k = i
      · subst hk
        rw [sub_self, slotRot_zero] at e'
        exact absurd hq (e' ▸ (h.left p hp).2.1.2)
      · exact absurd (h.left p hp).2.2 (hfar hk e')
    · obtain rfl := Subsingleton.elim u' u
      have e' : s (slotRotInv i p) = slotRot (k - i) q := key e
      have hp' := slotRotInv_mem_nodeDomain i hp
      by_cases hk : k = i
      · subst hk
        rw [sub_self, slotRot_zero] at e'
        exact absurd hq (e' ▸ (h.node _ hp').2.2)
      · rw [cutPlace_node fun e => hk (congrArg Prod.snd e)]
        rw [← h.node_eq _ (sub_ne_zero.2 hk) q (.inl hq)] at e'
        have := h.node_inj hp' (slotRot_mem_nodeDomain _ hq0.1) e'
        rw [← slotRotInv_slotRot_eq] at this
        exact ⟨rfl, (slotRot_slotRotInv i p).symm.trans ((congrArg (slotRot i) this).trans
          (slotRot_slotRotInv i _))⟩

variable {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}

/-- Two points of the leaves and nodes after the cut which are the same point of an old constituent
are the same, or lie in the band of the new edge. -/
theorem eq_or_of_cutMove_eq {c c' : (Fin nl ⊕ Bool) ⊕ Fin nn} {p p' : ℝ × ℂ}
    (hp : p ∈ starDomain c) (hp' : p' ∈ starDomain c')
    (hc : (cutStar v c : Fin nl ⊕ Fin nd ⊕ Fin nn) = cutStar v c')
    (e : cutMove i s l r c p = cutMove i s l r c' p') :
    (c = c' ∧ p = p') ∨ ∃ x y, x ≠ y ∧ (cutEnds ends v i x).1 = (cutEnds ends v i y).1 ∧
      placeStar x = c ∧ placeStar y = c' ∧ ∃ q ∈ stdOverlap, p = slotRot (placeSlot x) q ∧
        p' = slotRot (placeSlot y)
          (stdFlip (Sum.elim twist (fun _ => false) (cutEnds ends v i x).1) q) := by
  have hne : ∀ b : Bool, cutPlace (nl := nl) (nd := nd) v i (.inr ((), b)) ≠
      cutPlace v i (.inr ((), !b)) := fun b => (cutPlace v i).injective.ne (by simp)
  have he : ∀ b : Bool, (cutEnds ends v i (cutPlace v i (.inr ((), b)))).1 =
      (cutEnds ends v i (cutPlace v i (.inr ((), !b)))).1 := fun b => by
    rw [cutEnds_inr, cutEnds_inr]
  rcases c with (a | ⟨⟨⟩⟩) | u <;> rcases c' with (a' | ⟨⟨⟩⟩) | u'
  · obtain rfl : a = a' := Sum.inl_injective hc
    exact .inl ⟨rfl, e⟩
  · exact absurd hc Sum.inl_ne_inr
  · exact absurd hc Sum.inl_ne_inr
  · exact absurd hc Sum.inl_ne_inr
  · exact absurd hc Sum.inr_ne_inl
  · exact .inl ⟨rfl, h.right_inj hp hp' (slotRot_injective i e)⟩
  · exact absurd (slotRot_injective i e).symm (h.left_right p' hp' p hp)
  · exact absurd (slotRot_injective i e).symm
      (h.node_right _ (slotRotInv_mem_nodeDomain i hp') p hp)
  · exact absurd hc Sum.inr_ne_inl
  · exact absurd (slotRot_injective i e) (h.left_right p hp p' hp')
  · exact .inl ⟨rfl, h.left_inj hp hp' (slotRot_injective i e)⟩
  · obtain rfl := Subsingleton.elim u' v
    obtain ⟨hq, e'⟩ := (h.node_left _ (slotRotInv_mem_nodeDomain i hp') p hp).1
      (slotRot_injective i e).symm
    refine .inr ⟨_, _, hne true, he true, ?_, ?_, p, hq, ?_, ?_⟩
    · rw [cutPlace_true]; rfl
    · rw [Bool.not_true, cutPlace_false]; rfl
    · rw [cutPlace_true]; exact (slotRot_zero p).symm
    · rw [cutEnds_inr, Bool.not_true, cutPlace_false]
      exact (slotRot_slotRotInv i p').symm.trans (congrArg (slotRot i) e')
  · exact absurd hc Sum.inr_ne_inl
  · exact absurd (slotRot_injective i e) (h.node_right _ (slotRotInv_mem_nodeDomain i hp) p' hp')
  · obtain rfl := Subsingleton.elim u v
    obtain ⟨hq, e'⟩ := (h.node_left _ (slotRotInv_mem_nodeDomain i hp) p' hp').1
      (slotRot_injective i e)
    refine .inr ⟨_, _, hne false, he false, ?_, ?_, stdFlip false p', stdOverlap_stdFlip_mem _ hq,
      ?_, ?_⟩
    · rw [cutPlace_false]; rfl
    · rw [Bool.not_false, cutPlace_true]; rfl
    · rw [cutPlace_false]
      exact (slotRot_slotRotInv i p).symm.trans (congrArg (slotRot i) e')
    · rw [cutEnds_inr, Bool.not_false, cutPlace_true]
      show p' = slotRot 0 (stdFlip false (stdFlip false p'))
      rw [slotRot_zero, stdFlip_false_involutive]
  · obtain rfl := Subsingleton.elim u u'
    refine .inl ⟨rfl, ?_⟩
    have := h.node_inj (slotRotInv_mem_nodeDomain i hp) (slotRotInv_mem_nodeDomain i hp')
      (slotRot_injective i e)
    exact (slotRot_slotRotInv i p).symm.trans ((congrArg (slotRot i) this).trans
      (slotRot_slotRotInv i p'))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- **An edge cut at the node**: the charts of the leaves and the node after the cut fit
together. -/
theorem isStarAtlas_cut (hA : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (v : Fin nn)
    (i : Fin 3) : IsStarAtlas o (cutEnds ends v i) (Sum.elim twist fun _ => false)
      fun c => χ (cutStar v c) ∘ cutMove i s l r c := by
  have hmem := fun {c : (Fin nl ⊕ Bool) ⊕ Fin nn} {p : ℝ × ℂ} (hp : p ∈ starDomain c) =>
    cutMove_mem (nd := nd) (v := v) (i := i) h hp
  have hpos := fun {c : (Fin nl ⊕ Bool) ⊕ Fin nn} {p : ℝ × ℂ} (hp : p ∈ starDomain c) =>
    smoothPosAt_cutMove (i := i) h hp
  have hχ : ∀ c p, p ∈ starDomain c →
      ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ (χ (cutStar v c)) (cutMove i s l r c p) :=
    fun c p hp => (hA.1 _).contMDiffAt ((isOpen_chartDomain _).mem_nhds (hmem hp))
  refine ⟨fun c p hp => ((hχ c p hp).comp p (hpos hp).contMDiffAt).contMDiffWithinAt,
    fun c p hp => ?_, fun c c' p p' hp hp' => ?_⟩
  · obtain ⟨h1, h2⟩ := hA.2.1 _ _ (hmem hp)
    exact ⟨h1, h2.comp (hpos hp).preservesAt ((hχ c p hp).mdifferentiableAt (by simp))
      ((hpos hp).contMDiffAt.mdifferentiableAt (by simp))⟩
  · refine (hA.2.2.2.2.2.2.1 _ _ _ _ (hmem hp) (hmem hp')).trans ⟨?_, ?_⟩
    · rintro (⟨h1, h2⟩ | ⟨x, y, hne, he, hx, hy, q, hq, e1, e2⟩)
      · exact eq_or_of_cutMove_eq h hp hp' h1 h2
      · obtain ⟨hxc, hxp⟩ := cutPlace_of_mem_stdOverlap h hp hx hq e1
        obtain ⟨hyc, hyp⟩ := cutPlace_of_mem_stdOverlap h hp' hy (stdOverlap_stdFlip_mem _ hq) e2
        refine .inr ⟨_, _, fun e => hne (Sum.inl_injective ((cutPlace v i).injective e)), ?_, hxc,
          hyc, q, hq, hxp, ?_⟩
        · rw [cutEnds_inl, cutEnds_inl, he]
        · rw [cutEnds_inl]
          exact hyp
    · rintro (⟨rfl, rfl⟩ | ⟨x, y, hne, he, rfl, rfl, q, hq, rfl, rfl⟩)
      · exact .inl ⟨rfl, rfl⟩
      · obtain ⟨x, rfl⟩ := (cutPlace (nd := nd) v i).surjective x
        obtain ⟨y, rfl⟩ := (cutPlace (nd := nd) v i).surjective y
        rcases x with x | ⟨⟨⟩, b⟩ <;> rcases y with y | ⟨⟨⟩, b'⟩
        · rw [cutEnds_inl, cutEnds_inl] at he
          refine .inr ⟨x, y, fun e => hne (by rw [e]), Sum.inl_injective he,
            endConstituent_eq_cutStar x, endConstituent_eq_cutStar y, q, hq,
            cutMove_slotRot h x hq, ?_⟩
          rw [cutEnds_inl]
          exact cutMove_slotRot h y (stdOverlap_stdFlip_mem _ hq)
        · rw [cutEnds_inl, cutEnds_inr] at he
          exact absurd he Sum.inl_ne_inr
        · rw [cutEnds_inl, cutEnds_inr] at he
          exact absurd he Sum.inr_ne_inl
        · left
          rw [cutEnds_inr]
          obtain rfl : b' = !b := by
            by_contra hb
            exact hne (by rw [show b = b' by revert hb; cases b <;> cases b' <;> simp])
          have hq' := stdOverlap_stdFlip_mem false hq
          cases b
          · rw [Bool.not_false, cutPlace_false, cutPlace_true]
            refine ⟨rfl, congrArg (slotRot i) ?_⟩
            show s (slotRotInv i (slotRot i q)) = l (slotRot 0 (stdFlip false q))
            rw [slotRot_zero, slotRotInv_slotRot]
            exact (h.node_left _ (stdOverlap_subset_nodeDomain hq) _
              (stdOverlap_subset_leafDomain hq')).2 ⟨hq', (stdFlip_false_involutive q).symm⟩
          · rw [Bool.not_true, cutPlace_false, cutPlace_true]
            refine ⟨rfl, congrArg (slotRot i) ?_⟩
            show l (slotRot 0 q) = s (slotRotInv i (slotRot i (stdFlip false q)))
            rw [slotRot_zero, slotRotInv_slotRot]
            exact ((h.node_left _ (stdOverlap_subset_nodeDomain hq') _
              (stdOverlap_subset_leafDomain hq)).2 ⟨hq, rfl⟩).symm

end StatementNotions.NullType

end
