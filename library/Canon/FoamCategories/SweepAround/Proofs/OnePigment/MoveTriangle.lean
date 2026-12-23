/-
The components of the boundary of a piece between the oriented resolutions of a third move.
-/
import Canon.FoamCategories.SweepAround.Proofs.OnePigment.MoveMarks
import Canon.Lemmas.FloerLinks.RootValue.ThirdMoveRank

/-!
# Third moves along their arcs

If the oriented resolution has no circuit in the disc, three arcs that cross each other once can be
numbered so that the crossings of the first two, of the outer two and of the last two follow each
other.  The middle arc is told by the sides of the ends, so it is the same on both sides of a move.
Then the resolution joins the start of each arc to the end of the opposite one on both sides, and
the boundary of a piece has three components.

## Main definitions

* `FloerLinks.OnePigment.IsTriangleForm`: arcs numbered in the order of the crossings.

## Main results

* `FloerLinks.OnePigment.exists_triangleForm`: such a numbering exists.
* `FloerLinks.OnePigment.rimCount_eq_three_of_thirdMove`: **three components.**
-/

noncomputable section

open GlFoam FoamCat Set FloerLinks.RootValue
open FloerLinks.MovePlacement (IsArcIndex)

namespace FloerLinks.OnePigment

set_option maxSynthPendingDepth 3

variable {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} {L L' : Fin 3 → ℕ}
  {g : Fin 3 → ℕ → Fin D.numEdges} {g' : Fin 3 → ℕ → Fin D'.numEdges}

/-- The first two arcs, the outer two and the last two cross in this order along the arcs. -/
def IsTriangleForm (D : DrawnDiagram) (m : ℕ) (L : Fin 3 → ℕ)
    (g : Fin 3 → ℕ → Fin D.numEdges) : Prop :=
  ∃ (p p' : Fin 3 → ℕ) (c₁ c₂ c₃ : Fin D.numCrossings),
    (∀ i, p i < p' i ∧ p' i < L i) ∧ MakeCrossing D c₁ (g 0 (p 0)) (g 1 (p 1)) ∧
      MakeCrossing D c₂ (g 0 (p' 0)) (g 2 (p 2)) ∧ MakeCrossing D c₃ (g 1 (p' 1)) (g 2 (p' 2)) ∧
      ∀ c : Fin D.numCrossings, m ≤ (c : ℕ) → c = c₁ ∨ c = c₂ ∨ c = c₃

/-- Segments that make a crossing are its strands. -/
theorem MakeCrossing.isStrand {c : Fin D.numCrossings} {e f : Fin D.numEdges}
    (h : MakeCrossing D c e f) : IsStrand D c e := by
  unfold IsStrand
  rcases D.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩ <;>
    rcases h with ⟨rfl, -⟩ | ⟨-, rfl⟩ <;> simp [hl, hr]

/-- A crossing further on an arc comes later. -/
theorem precedes_of_lt (h : IsArcIndex D U L g) {root : Fin D.numEdges → Fin D.numEdges}
    {pos : Fin D.numEdges → ℕ} (hp : IsArcPlacing D U root pos) {i : Fin 3} {x x' : ℕ}
    (hx : x < x') (hx' : x' < L i) {c c' : Fin D.numCrossings} {f f' : Fin D.numEdges}
    (hc : MakeCrossing D c (g i x) f) (hc' : MakeCrossing D c' (g i x') f') :
    RootValue.Precedes D root pos c c' := by
  have key : ∀ d, x + d < L i →
      root (g i (x + d)) = root (g i x) ∧ pos (g i (x + d)) = pos (g i x) + d := by
    intro d hd
    induction d with
    | zero => exact ⟨rfl, rfl⟩
    | succ d ih =>
      obtain ⟨e₁, e₂⟩ := ih (by omega)
      obtain ⟨q₁, q₂⟩ := hp.next (g i (x + d)) (g i (x + (d + 1))) (h.inDisc i _ (by omega))
        (h.inDisc i _ hd) (h.next i (x + d) hd)
      exact ⟨q₁.trans e₁, by omega⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hx.le
  obtain ⟨e₁, e₂⟩ := key d hx'
  exact ⟨g i x, g i (x + d), hc.isStrand, hc'.isStrand, e₁.symm, by omega⟩

section Arcs

variable (hs : IsMoveShape D U m 3 3) (h : IsArcIndex D U L g)
include hs h

/-- Crossings of the same two arcs are equal. -/
theorem crossing_unique {c c' : Fin D.numCrossings} {i j : Fin 3} {x y x' y' : ℕ}
    (hc : m ≤ (c : ℕ)) (hc' : m ≤ (c' : ℕ)) (hx : x < L i) (hy : y < L j) (hx' : x' < L i)
    (hy' : y' < L j) (h₁ : MakeCrossing D c (g i x) (g j y))
    (h₂ : MakeCrossing D c' (g i x') (g j y')) : c = c' := by
  refine hs.2.2.2.2 rfl c c' hc hc' ?_
  rcases h₁ with ⟨a₁, b₁⟩ | ⟨a₁, b₁⟩ <;> rcases h₂ with ⟨a₂, b₂⟩ | ⟨a₂, b₂⟩ <;>
    rw [a₁, b₁, a₂, b₂]
  · exact .inl ⟨(h.sameArc_iff hx hx').2 rfl, (h.sameArc_iff hy hy').2 rfl⟩
  · exact .inr ⟨(h.sameArc_iff hx hx').2 rfl, (h.sameArc_iff hy hy').2 rfl⟩
  · exact .inr ⟨(h.sameArc_iff hy hy').2 rfl, (h.sameArc_iff hx hx').2 rfl⟩
  · exact .inl ⟨(h.sameArc_iff hy hy').2 rfl, (h.sameArc_iff hx hx').2 rfl⟩

/-- A crossing is on two arcs. -/
theorem exists_two_arcs (hfit : FitsDisc D U m) {c : Fin D.numCrossings} (hc : m ≤ (c : ℕ)) :
    ∃ i j x y, i ≠ j ∧ x < L i ∧ y < L j ∧ MakeCrossing D c (g i x) (g j y) := by
  obtain ⟨i, x, j, y, hx, hy, hcm⟩ := exists_places hfit h hc
  refine ⟨i, j, x, y, fun hij => hs.2.2.2.1 (by norm_num) c hc ?_, hx, hy, hcm⟩
  rcases hcm with ⟨e, e'⟩ | ⟨e, e'⟩
  · rw [e, e', h.sameArc_iff hx hy]
    exact hij
  · rw [e, e', h.sameArc_iff hy hx]
    exact hij.symm

/-- Every two arcs cross. -/
theorem exists_crossing (hfit : FitsDisc D U m) {i j : Fin 3} (hij : i ≠ j) :
    ∃ (c : Fin D.numCrossings) (x y : ℕ), m ≤ (c : ℕ) ∧
      x < L i ∧ y < L j ∧ MakeCrossing D c (g i x) (g j y) := by
  have hn := hs.1
  choose I J X Y hIJ hX hY hmk using fun t : Fin 3 =>
    exists_two_arcs hs h hfit (c := ⟨m + t, by omega⟩) (Nat.le_add_right m t)
  have third : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j := by decide
  choose K hK hK' using fun t => third (I t) (J t)
  have hKinj : Function.Injective K := fun t t' e => by
    have k₁ := hK t
    have k₂ := hK' t
    have k₃ := hK t'
    have k₄ := hK' t'
    have k₅ := hIJ t
    have k₆ := hIJ t'
    obtain ⟨q₁, q₂⟩ | ⟨q₁, q₂⟩ :
        I t = I t' ∧ J t = J t' ∨ I t = J t' ∧ J t = I t' := by omega
    · have := crossing_unique hs h (Nat.le_add_right m t) (Nat.le_add_right m t') (hX t) (hY t)
        (q₁ ▸ hX t') (q₂ ▸ hY t') (hmk t) (by rw [q₁, q₂]; exact hmk t')
      exact Fin.ext (by simpa [Fin.ext_iff] using this)
    · have := crossing_unique hs h (Nat.le_add_right m t) (Nat.le_add_right m t') (hX t) (hY t)
        (q₁ ▸ hY t') (q₂ ▸ hX t') (hmk t) (by rw [q₁, q₂]; exact (hmk t').symm)
      exact Fin.ext (by simpa [Fin.ext_iff] using this)
  obtain ⟨k, hki, hkj⟩ := third i j
  obtain ⟨t, rfl⟩ := Finite.injective_iff_surjective.1 hKinj k
  have k₁ := hK t
  have k₂ := hK' t
  have k₅ := hIJ t
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : I t = i ∧ J t = j ∨ J t = i ∧ I t = j := by omega
  exacts [⟨_, _, _, Nat.le_add_right m t, hX t, hY t, hmk t⟩,
    ⟨_, _, _, Nat.le_add_right m t, hY t, hX t, (hmk t).symm⟩]

/-- Three crossings in order give the numbering. -/
theorem isTriangleForm_of_order (hfit : FitsDisc D U m) {u v w : Fin 3} (huv : u ≠ v)
    (huw : u ≠ w) (hvw : v ≠ w) {c₁ c₂ c₃ : Fin D.numCrossings} {x₁ y₁ x₂ y₂ x₃ y₃ : ℕ}
    (hm₁ : m ≤ (c₁ : ℕ)) (hm₂ : m ≤ (c₂ : ℕ)) (hm₃ : m ≤ (c₃ : ℕ)) (hx₂ : x₂ < L u)
    (hx₃ : x₃ < L v) (hy₃ : y₃ < L w) (h₁ : MakeCrossing D c₁ (g u x₁) (g v y₁))
    (h₂ : MakeCrossing D c₂ (g u x₂) (g w y₂)) (h₃ : MakeCrossing D c₃ (g v x₃) (g w y₃))
    (o₁ : x₁ < x₂) (o₂ : y₁ < x₃) (o₃ : y₂ < y₃) :
    ∃ σ : Fin 3 ≃ Fin 3, IsTriangleForm D m (fun i => L (σ i)) fun i => g (σ i) := by
  have hinj : Function.Injective ![u, v, w] := by
    intro i j e
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd e huv | exact absurd e.symm huv | exact absurd e huw |
        exact absurd e.symm huw | exact absurd e hvw | exact absurd e.symm hvw
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), ![x₁, y₁, y₂],
    ![x₂, x₃, y₃], c₁, c₂, c₃, fun i => ?_, h₁, h₂, h₃, fun c hc => ?_⟩
  · fin_cases i
    exacts [⟨o₁, hx₂⟩, ⟨o₂, hx₃⟩, ⟨o₃, hy₃⟩]
  obtain ⟨i, j, x, y, hij, hx, hy, hcm⟩ := exists_two_arcs hs h hfit hc
  have six : ∀ u v w i j : Fin 3, u ≠ v → u ≠ w → v ≠ w → i ≠ j →
      i = u ∧ j = v ∨ i = v ∧ j = u ∨ i = u ∧ j = w ∨ i = w ∧ j = u ∨ i = v ∧ j = w ∨
        i = w ∧ j = v := by decide
  rcases six u v w i j huv huw hvw hij with e | e | e | e | e | e <;> obtain ⟨rfl, rfl⟩ := e
  exacts [.inl (crossing_unique hs h hc hm₁ hx hy (o₁.trans hx₂) (o₂.trans hx₃) hcm h₁),
    .inl (crossing_unique hs h hc hm₁ hy hx (o₁.trans hx₂) (o₂.trans hx₃) hcm.symm h₁),
    .inr (.inl (crossing_unique hs h hc hm₂ hx hy hx₂ (o₃.trans hy₃) hcm h₂)),
    .inr (.inl (crossing_unique hs h hc hm₂ hy hx hx₂ (o₃.trans hy₃) hcm.symm h₂)),
    .inr (.inr (crossing_unique hs h hc hm₃ hx hy hx₃ hy₃ hcm h₃)),
    .inr (.inr (crossing_unique hs h hc hm₃ hy hx hx₃ hy₃ hcm.symm h₃))]

/-- **Without a circuit inside, the arcs of a third move have a numbering in the order of the
crossings.** -/
theorem exists_triangleForm (hU : StrictConvex ℝ U) (hUi : (interior U).Nonempty)
    (hDu : D.IsUncoloured) (hfit : FitsDisc D U m)
    (hlink : ∀ e, ∃ e', Relation.ReflTransGen (Follows (D.resolution (orientedState D))) e e' ∧
      LeavesDisc U (D.resolution (orientedState D)) e') :
    ∃ σ : Fin 3 ≃ Fin 3, IsTriangleForm D m (fun i => L (σ i)) fun i => g (σ i) := by
  obtain ⟨root, pos, hp⟩ := exists_isArcPlacing hs
  have htri := isTriangle_of_isMoveShape hfit hs hp
  have round : ∀ {a b c : Fin D.numCrossings}, m ≤ (a : ℕ) → m ≤ (b : ℕ) → m ≤ (c : ℕ) →
      RootValue.Precedes D root pos a b → RootValue.Precedes D root pos b c →
      RootValue.Precedes D root pos c a → False :=
    fun ha hb hc => not_cyclic hU hUi hDu hfit hs.1 hp htri hlink ha hb hc
  obtain ⟨A, a₀, a₁, hA, la₀, la₁, hmA⟩ := exists_crossing hs h hfit (i := 0) (j := 1) (by decide)
  obtain ⟨B, b₀, b₂, hB, lb₀, lb₂, hmB⟩ := exists_crossing hs h hfit (i := 0) (j := 2) (by decide)
  obtain ⟨C, c₁, c₂, hC, lc₁, lc₂, hmC⟩ := exists_crossing hs h hfit (i := 1) (j := 2) (by decide)
  have n₀ : a₀ ≠ b₀ := fun e => absurd
    (h.inj 1 2 a₁ la₁ b₂ lb₂ (hmA.unique (e ▸ hmB)).2).1 (by decide)
  have n₁ : a₁ ≠ c₁ := fun e => absurd
    (h.inj 0 2 a₀ la₀ c₂ lc₂ (hmA.symm.unique (e ▸ hmC)).2).1 (by decide)
  have n₂ : b₂ ≠ c₂ := fun e => absurd
    (h.inj 0 1 b₀ lb₀ c₁ lc₁ (hmB.symm.unique (e ▸ hmC.symm)).2).1 (by decide)
  rcases n₀.lt_or_gt with o₀ | o₀ <;> rcases n₁.lt_or_gt with o₁ | o₁ <;>
    rcases n₂.lt_or_gt with o₂ | o₂
  · exact isTriangleForm_of_order hs h hfit (u := 0) (v := 1) (w := 2) (by decide) (by decide)
      (by decide) hA hB hC lb₀ lc₁ lc₂ hmA hmB hmC o₀ o₁ o₂
  · exact isTriangleForm_of_order hs h hfit (u := 1) (v := 0) (w := 2) (by decide) (by decide)
      (by decide) hA hC hB lc₁ lb₀ lb₂ hmA.symm hmC hmB o₁ o₀ o₂
  · exact (round hA hB hC (precedes_of_lt h hp o₀ lb₀ hmA hmB)
      (precedes_of_lt h hp o₂ lc₂ hmB.symm hmC.symm)
      (precedes_of_lt h hp o₁ la₁ hmC hmA.symm)).elim
  · exact isTriangleForm_of_order hs h hfit (u := 1) (v := 2) (w := 0) (by decide) (by decide)
      (by decide) hC hA hB la₁ lb₂ lb₀ hmC hmA.symm hmB.symm o₁ o₂ o₀
  · exact isTriangleForm_of_order hs h hfit (u := 0) (v := 2) (w := 1) (by decide) (by decide)
      (by decide) hB hA hC la₀ lc₂ lc₁ hmB hmA hmC.symm o₀ o₂ o₁
  · exact (round hB hA hC (precedes_of_lt h hp o₀ la₀ hmB hmA)
      (precedes_of_lt h hp o₁ lc₁ hmA.symm hmC)
      (precedes_of_lt h hp o₂ lb₂ hmC.symm hmB.symm)).elim
  · exact isTriangleForm_of_order hs h hfit (u := 2) (v := 0) (w := 1) (by decide) (by decide)
      (by decide) hB hC hA lc₂ la₀ la₁ hmB.symm hmC.symm hmA o₂ o₀ o₁
  · exact isTriangleForm_of_order hs h hfit (u := 2) (v := 1) (w := 0) (by decide) (by decide)
      (by decide) hC hB hA lb₂ la₁ la₀ hmC.symm hmB.symm hmA.symm o₂ o₁ o₀

end Arcs

/-- The turns of arcs numbered in the order of the crossings. -/
def triangleTurn : Fin 3 × Fin 2 → Fin 3 × Fin 2 :=
  fun x => ![![(1, 0), (2, 0)], ![(0, 0), (2, 1)], ![(0, 1), (1, 1)]] x.1 x.2

/-- The turns with the outer arcs exchanged. -/
def triangleTurnRev : Fin 3 × Fin 2 → Fin 3 × Fin 2 :=
  fun x => ((triangleTurn (x.1.rev, x.2)).1.rev, (triangleTurn (x.1.rev, x.2)).2)

/-- Arcs numbered in the order of the crossings are marked. -/
theorem IsTriangleForm.exists_isMarked (hU : StrictConvex ℝ U) (hfit : FitsDisc D U m)
    (h : IsArcIndex D U L g) (hT : IsTriangleForm D m L g) :
    ∃ p p', IsMarked D L g p p' triangleTurn := by
  obtain ⟨p, p', c₁, c₂, c₃, hlt, h₁, h₂, h₃, hall⟩ := hT
  refine ⟨p, p', hlt, fun i k hk n₁ n₂ => ?_, fun ⟨i, n⟩ => ?_⟩
  · have l : ∀ j, p j < L j ∧ p' j < L j := fun j => ⟨(hlt j).1.trans (hlt j).2, (hlt j).2⟩
    have no : ∀ {c : Fin D.numCrossings} {j j' : Fin 3} {x x' : ℕ}, x < L j → x' < L j' →
        (x = p j ∨ x = p' j) → (x' = p j' ∨ x' = p' j') → MakeCrossing D c (g j x) (g j' x') →
        D.overEdge c ≠ g i k ∧ D.underEdge c ≠ g i k := by
      intro c j j' x x' hx hx' hxp hxp' hm
      have no₁ : g j x ≠ g i k := fun e => by
        obtain ⟨rfl, rfl⟩ := h.inj j i x hx k hk e
        exact hxp.elim n₁ n₂
      have no₂ : g j' x' ≠ g i k := fun e => by
        obtain ⟨rfl, rfl⟩ := h.inj j' i x' hx' k hk e
        exact hxp'.elim n₁ n₂
      rcases hm with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
      exacts [⟨no₁, no₂⟩, ⟨no₂, no₁⟩]
    refine partner_eq_self hU hfit (h.inDisc i k hk) fun c hc => ?_
    rcases hall c hc with rfl | rfl | rfl
    exacts [no (l 0).1 (l 1).1 (.inl rfl) (.inl rfl) h₁,
      no (l 0).2 (l 2).1 (.inr rfl) (.inl rfl) h₂, no (l 1).2 (l 2).2 (.inr rfl) (.inr rfl) h₃]
  · fin_cases i <;> fin_cases n
    exacts [h₁.partner_eq, h₂.partner_eq, h₁.symm.partner_eq, h₃.partner_eq, h₂.symm.partner_eq,
      h₃.symm.partner_eq]

/-- Marks of arcs numbered backwards. -/
theorem IsMarked.rev {p p' : Fin 3 → ℕ}
    (hM : IsMarked D (fun i => L i.rev) (fun i => g i.rev) p p' triangleTurn) :
    IsMarked D L g (fun i => p i.rev) (fun i => p' i.rev) triangleTurnRev where
  lt i := by simpa using hM.lt i.rev
  rest i k hk n₁ n₂ := by
    simpa using hM.rest i.rev k (by simpa using hk) n₁ n₂
  turn x := by
    obtain ⟨i, n⟩ := x
    have e := hM.turn (i.rev, n)
    simp only [Fin.rev_rev, mark] at e ⊢
    simpa [triangleTurnRev] using e

/-- Three components if one side is numbered in the order of its crossings. -/
theorem rimCount_eq_three_of_form (hA : AgreeOutside D D' U m) (h : IsArcIndex D U L g)
    (h' : IsArcIndex D' U L' g') (hs : ∀ i, D'.tail (g' i 0) = D.tail (g i 0))
    (he : ∀ i, D'.head (g' i (L' i - 1)) = D.head (g i (L i - 1)))
    (hT : IsTriangleForm D m L g) (hS' : IsMoveShape D' U m 3 3)
    (hlink' : ∀ e, ∃ e', Relation.ReflTransGen (Follows (D'.resolution (orientedState D'))) e e' ∧
      LeavesDisc U (D'.resolution (orientedState D')) e') :
    rimCount U (D.resolution (orientedState D)) (D'.resolution (orientedState D')) = 3 := by
  obtain ⟨hU, hUc, hUi, -, hD', hfit, hfit', -⟩ := id hA
  obtain ⟨τ, hT'⟩ := exists_triangleForm hS' h' hU hUi hD' hfit' hlink'
  -- the middle arcs agree
  obtain ⟨p, p', c₁, c₂, c₃, hlt, h₁, h₂, h₃, hall⟩ := id hT
  obtain ⟨q, q', d₁, d₂, d₃, hlt', k₁, k₂, k₃, hall'⟩ := id hT'
  obtain ⟨s₀, -, s₂⟩ := rimSide_of_triangle hU hUc hUi hfit h hlt h₁ h₂ h₃ hall
  obtain ⟨-, s₁, -⟩ := rimSide_of_triangle hU hUc hUi hfit' (h'.reindex τ) hlt' k₁ k₂ k₃ hall'
  simp only [hs, he] at s₁
  have hτ : τ 1 = 1 := by
    have n₀ : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
    have n₁ : τ 0 ≠ τ 2 := τ.injective.ne (by decide)
    have n₂ : τ 1 ≠ τ 2 := τ.injective.ne (by decide)
    by_contra hne
    obtain ⟨e₁, e₀, e₂⟩ | ⟨e₁, e₀, e₂⟩ | ⟨e₁, e₀, e₂⟩ | ⟨e₁, e₀, e₂⟩ :
        τ 1 = 0 ∧ τ 0 = 1 ∧ τ 2 = 2 ∨ τ 1 = 0 ∧ τ 0 = 2 ∧ τ 2 = 1 ∨
          τ 1 = 2 ∧ τ 0 = 0 ∧ τ 2 = 1 ∨ τ 1 = 2 ∧ τ 0 = 1 ∧ τ 2 = 0 := by omega
    all_goals rw [e₁, e₀, e₂] at s₁; tauto
  obtain ⟨p, p', hM⟩ := hT.exists_isMarked hU hfit h
  obtain ⟨q, q', τ', hM', F', hF', hF0, hF2, huniv⟩ :
      ∃ q q' τ', IsMarked D' L' g' q q' τ' ∧ ∃ F' : Fin 3 → Fin 3 → Fin 3, IsBalanced τ' F' ∧
        (∀ i, F' i 0 = i) ∧ (∀ i, F' i 2 = i.rev) ∧
        ∀ R : Fin 3 → Fin 3 → Set Trace.Space, IsBalanced τ' R →
          ∀ i n, R i n = R (F' i n) 0 := by
    obtain ⟨q, q', hM'⟩ := hT'.exists_isMarked hU hfit' (h'.reindex τ)
    have n₀ : τ 0 ≠ τ 2 := τ.injective.ne (by decide)
    have n₁ : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
    have n₂ : τ 2 ≠ τ 1 := τ.injective.ne (by decide)
    obtain ⟨e₀, e₂⟩ | ⟨e₀, e₂⟩ : τ 0 = 0 ∧ τ 2 = 2 ∨ τ 0 = 2 ∧ τ 2 = 0 := by omega
    · have hid : ∀ i, τ i = i := fun i => by fin_cases i <;> assumption
      simp only [hid] at hM'
      refine ⟨q, q', triangleTurn, hM', ![![0, 1, 2], ![1, 0, 1], ![2, 1, 0]], ?_, ?_, ?_,
        fun R hR i n => ?_⟩
      · unfold IsBalanced; decide
      · decide
      · decide
      · have e₁ := hR (0, 0)
        have e₂ := hR (0, 1)
        have e₃ := hR (1, 0)
        have e₄ := hR (1, 1)
        have e₅ := hR (2, 0)
        have e₆ := hR (2, 1)
        fin_cases i <;> fin_cases n
        exacts [rfl, e₁, e₂, rfl, e₃, e₄.trans (e₅.trans e₁), rfl, e₅.trans e₁, e₆.trans e₃]
    · have hid : ∀ i, τ i = i.rev := fun i => by fin_cases i <;> assumption
      simp only [hid] at hM'
      refine ⟨_, _, triangleTurnRev, hM'.rev, ![![0, 1, 2], ![1, 2, 1], ![2, 1, 0]], ?_, ?_, ?_,
        fun R hR i n => ?_⟩
      · unfold IsBalanced; decide
      · decide
      · decide
      · have e₁ := hR (0, 0)
        have e₂ := hR (0, 1)
        have e₃ := hR (1, 0)
        have e₄ := hR (1, 1)
        have e₅ := hR (2, 0)
        have e₆ := hR (2, 1)
        fin_cases i <;> fin_cases n
        exacts [rfl, e₁.trans e₅, e₂.trans e₃, rfl, e₃, e₄.trans (e₁.trans e₅), rfl, e₅, e₆]
  refine rimCount_eq_card_of_marked hA h h' hs he hM hM' (κ := Fin 3)
    (F := ![![0, 1, 2], ![1, 0, 1], ![2, 1, 0]]) (by unfold IsBalanced; decide) hF'
    (fun i => ?_) (fun i => ?_) (fun x => ?_) fun R R' hR hR' h0 _ => ?_
  · rw [hF0]
    fin_cases i <;> rfl
  · rw [hF2]
    fin_cases i <;> rfl
  · exact ⟨x, by fin_cases x <;> rfl⟩
  · refine ⟨fun i => R i 0, fun i n => ⟨?_, (huniv R' hR' i n).trans (h0 _).symm⟩⟩
    have e₁ := hR (0, 0)
    have e₂ := hR (0, 1)
    have e₃ := hR (1, 0)
    have e₄ := hR (1, 1)
    have e₅ := hR (2, 0)
    have e₆ := hR (2, 1)
    fin_cases i <;> fin_cases n
    exacts [rfl, e₁, e₂, rfl, e₃, e₄.trans (e₅.trans e₁), rfl, e₅.trans e₁, e₆.trans e₃]

/-- **A third move has three components.** -/
theorem rimCount_eq_three_of_thirdMove (hA : AgreeOutside D D' U m) (h : IsArcIndex D U L g)
    (h' : IsArcIndex D' U L' g') (hs : ∀ i, D'.tail (g' i 0) = D.tail (g i 0))
    (he : ∀ i, D'.head (g' i (L' i - 1)) = D.head (g i (L i - 1)))
    (hS : IsMoveShape D U m 3 3) (hS' : IsMoveShape D' U m 3 3)
    (hlink : ∀ e, ∃ e', Relation.ReflTransGen (Follows (D.resolution (orientedState D))) e e' ∧
      LeavesDisc U (D.resolution (orientedState D)) e')
    (hlink' : ∀ e, ∃ e', Relation.ReflTransGen (Follows (D'.resolution (orientedState D'))) e e' ∧
      LeavesDisc U (D'.resolution (orientedState D')) e') :
    rimCount U (D.resolution (orientedState D)) (D'.resolution (orientedState D')) = 3 := by
  obtain ⟨hU, -, hUi, hD, -, hfit, -⟩ := id hA
  obtain ⟨σ, hT⟩ := exists_triangleForm hS h hU hUi hD hfit hlink
  exact rimCount_eq_three_of_form hA (h.reindex σ) (h'.reindex σ) (fun i => hs (σ i))
    (fun i => he (σ i)) hT hS' hlink'

end FloerLinks.OnePigment

end
