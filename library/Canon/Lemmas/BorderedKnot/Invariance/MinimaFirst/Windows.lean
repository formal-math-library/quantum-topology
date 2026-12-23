/-
Two minima below the leftmost points, in either order, given equal values on the dual basis.
-/
import Canon.Lemmas.BorderedKnot.Duality.Relabel
import Canon.Lemmas.BorderedKnot.Invariance.Directions
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.Gradings
import Canon.Lemmas.BorderedKnot.Invariance.Minimum.Step
import Canon.Lemmas.BorderedKnot.Invariance.Windows

/-!
# The windows of two minima

The minimum at `3` with the leftmost minimum below it and two leftmost minima are windows of
their pieces along the same arcs.  When their operations have the same values on the dual basis
they are equivalent along these arcs, so exchanging the two orders keeps products up to
equivalence.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.isWindow_twoMinima`: the windows.
* `BorderedKnot.isInvariantMove_minimaFirst`: the move, given the values on the dual basis.
-/

namespace BorderedKnot

open SliceAlgebra Diagram DAOperations Duality

attribute [local instance] Classical.propDecidable

variable {m k c : ℕ} {S T : Finset ℕ} {f : ℕ → ℕ}

/-- The end of a chain is fixed by its first point. -/
theorem chain_end_unique {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} {p : ℕ ⊕ ℕ} {u v : ℕ} (h : Chain W f p u)
    (h' : Chain W f p v) : u = v := by
  induction h with
  | out u =>
    cases h'
    rfl
  | turn s u _ ih =>
    cases h' with
    | turn _ _ h'' => exact ih h''

/-- A point of the lines of the leftmost minimum, seen on the outer two lines of two minima. -/
def liftPoint (c : ℕ) : ℕ ⊕ ℕ → ℕ ⊕ ℕ :=
  Sum.map id (shiftUp c)

/-- The arcs of two minima at a point moved up through the first one are those of the second. -/
theorem twoMinimaArcs_shiftUp (hc : c = 1 ∨ c = 3) (u : ℕ) :
    twoMinimaArcs (Sum.inr (shiftUp c u)) = liftPoint c (minimumArcs 1 (Sum.inr u)) := by
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ 3 ≤ u by omega) with rfl | rfl | rfl | hu
  iterate 3 rcases hc with rfl | rfl <;> simp [twoMinimaArcs, liftPoint, minimumArcs, shiftUp]
  have e : shiftUp c u = u + 2 := by unfold shiftUp; split_ifs <;> omega
  simp [twoMinimaArcs, liftPoint, minimumArcs, e, show u ≠ 1 by omega, show u ≠ 2 by omega,
    show u ≠ 0 by omega]

/-- The arcs of two minima at a point are those of the first one, moved on along the second. -/
theorem twoMinimaArcs_push (hc : c = 1 ∨ c = 3) (s : ℕ) :
    Sum.elim (fun t => twoMinimaArcs (Sum.inr (shiftUp c t))) Sum.inr (minimumArcs c (Sum.inr s)) =
      twoMinimaArcs (Sum.inr s) := by
  by_cases h1 : s = c
  · rcases hc with rfl | rfl <;> simp [minimumArcs, twoMinimaArcs, h1]
  by_cases h2 : s = c + 1
  · rcases hc with rfl | rfl <;> simp [minimumArcs, twoMinimaArcs, h2]
  simp only [minimumArcs, Sum.elim_inr, h1, h2, if_false, Sum.elim_inl]
  rw [show (if s < c then s else s - 2) = dropEnds c s from rfl, shiftUp_dropEnds h1 h2]

/-- A chain through the minimum above goes on along one below it. -/
theorem chain_upper_minimum (hc : c = 1 ∨ c = 3) {p : ℕ ⊕ ℕ} {u w : ℕ}
    (h : Chain (minimumArcs c) f p u)
    (hu : Chain twoMinimaArcs f (twoMinimaArcs (Sum.inr (shiftUp c u))) w) :
    Chain twoMinimaArcs f (Sum.elim (fun t => twoMinimaArcs (Sum.inr (shiftUp c t))) Sum.inr p)
      w := by
  induction h with
  | out u => exact hu
  | turn r u _ ih =>
    exact .turn r w (twoMinimaArcs_push hc (f r) ▸ ih hu)

/-- A chain of the leftmost minimum below lifts to the two minima. -/
theorem chain_lower_minimum (hc : c = 1 ∨ c = 3) (hm : 4 ≤ m) {g : ℕ → ℕ}
    (hg : ∀ r, 1 ≤ r → r + 2 ≤ m → Chain (minimumArcs c) f (minimumArcs c (Sum.inl r)) (g r))
    (hgm : IsOrientedMatching (m - 2) T 0 ∅ (Sum.map g id)) {p : ℕ ⊕ ℕ} {u : ℕ}
    (h : Chain (minimumArcs 1) g p u) (hp : ∀ r, p = Sum.inr r → r ∈ Finset.Icc 1 (m - 2)) :
    Chain twoMinimaArcs f (liftPoint c p) u := by
  induction h with
  | out u => exact .out u
  | turn r u _ ih =>
    have hr := hp r rfl
    refine .turn (shiftUp c r) u ?_
    have hch := hg r (Finset.mem_Icc.1 hr).1 (by have := Finset.mem_Icc.1 hr; omega)
    cases hch with
    | turn _ _ hch =>
      have hi := ih fun a ha => by
        have hgr := Finset.mem_Icc.1 (pairing_spec hgm hr).1
        simp only [minimumArcs, Sum.elim_inr] at ha
        rw [Finset.mem_Icc]
        split_ifs at ha <;> simp only [Sum.inr.injEq] at ha <;> omega
      rw [← twoMinimaArcs_shiftUp hc] at hi
      exact twoMinimaArcs_push hc (f (shiftUp c r)) ▸ chain_upper_minimum hc hch hi

/-- When neither minimum closes a circle, their four ends are not all the points of the line. -/
theorem six_le (hc : c = 1 ∨ c = 3) (hk : 2 * k = m) (hm : 4 ≤ m)
    (hf : IsOrientedMatching m S 0 ∅ (Sum.map f id)) (hne : f c ≠ c + 1)
    (hne' : minimumPairing c f 1 ≠ 2) : 6 ≤ m := by
  by_contra h
  obtain rfl : m = 4 := by omega
  have hI : ∀ t, t ∈ Finset.Icc 1 4 ↔ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := fun t => by
    rw [Finset.mem_Icc]; omega
  have hspec := fun t (ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) => pairing_spec hf ((hI t).2 ht)
  obtain ⟨a1, a2, a3, -⟩ := hspec 1 (by omega)
  obtain ⟨b1, b2, b3, -⟩ := hspec 2 (by omega)
  obtain ⟨c1, c2, c3, -⟩ := hspec 3 (by omega)
  obtain ⟨d1, d2, d3, -⟩ := hspec 4 (by omega)
  rw [hI] at a1 b1 c1 d1
  rcases hc with rfl | rfl <;>
    simp only [minimumPairing, dropEnds, shiftUp, Nat.reduceAdd, Nat.reduceLT, ite_true, ite_false]
      at hne hne' <;>
    split_ifs at hne' <;> grind

/-- The two pieces are the window of their product. -/
theorem isWindow_twoMinima (hc : c = 1 ∨ c = 3) (hk : 2 * k = m) (hm : 4 ≤ m)
    (hS : S ⊆ Finset.Icc 1 m) (h12 : 1 ∈ S ↔ 2 ∉ S) (h34 : 3 ∈ S ↔ 4 ∉ S)
    (hT : minimumPoints 1 (minimumPoints c S) = T)
    (hf : IsOrientedMatching m S 0 ∅ (Sum.map f id)) (hne : f c ≠ c + 1)
    (hne' : minimumPairing c f 1 ≠ 2) :
    IsWindow [Piece.cup c, Piece.cup 1] f
      ((reducedMinimumOver (m - 2) (k - 1) T 1 (minimumPoints c S)).box
        (reducedMinimumOver m k (minimumPoints c S) c S)) twoMinimaArcs := by
  subst hT
  have hm6 := six_le hc hk hm hf hne hne'
  obtain ⟨hone, hleg⟩ := legs_twoMinima hc h12 h34
  have hS' := minimumPoints_subset_line (c := c) (by omega) (by omega) hS
  have hw := isWindow_min (k := k) (Piece.cup c).2.2 hS (by omega) (by omega) hone hf hne
  have hx := isWindow_min (k := k - 1) (c := 1) (Piece.cup 1).2.2 hS' le_rfl (by omega) hleg
    hw.carries.matching hne'
  have hg : ∀ r, 1 ≤ r → r + 2 ≤ m →
      Chain (minimumArcs c) f (minimumArcs c (Sum.inl r)) (minimumPairing c f r) :=
    fun r h1 h2 => hw.carries.out r (Finset.mem_Icc.2 ⟨h1, by omega⟩)
  refine hw.append hx (settled_twoMinima (by omega) (by omega) hS hone) ⟨
    twoMinima_isDABimodule hc hm hS h12 h34 rfl, twoMinima_isGradedBy hc hm hS h12 h34 rfl,
    by omega, hx.carries.matching, fun t ht => ?_, fun s hs => ?_⟩
  · have ht' := Finset.mem_Icc.1 ht
    have e : twoMinimaArcs (Sum.inl t) = liftPoint c (minimumArcs 1 (Sum.inl t)) := by
      rcases hc with rfl | rfl <;>
        simp only [twoMinimaArcs, liftPoint, minimumArcs, shiftUp, Sum.elim_inl, Sum.map_inr] <;>
        split_ifs <;> congr 1 <;> omega
    rw [e]
    refine chain_lower_minimum hc hm hg hw.carries.matching (hx.carries.out t ht) fun r hr => ?_
    simp only [minimumArcs, Sum.elim_inl, Sum.inr.injEq, shiftUp] at hr
    rw [Finset.mem_Icc]
    split_ifs at hr <;> omega
  · obtain ⟨u, hu⟩ := hw.carries.leave s hs
    have hu0 : u ∈ Finset.Icc 1 (m - 2) := by
      have hmat := hw.carries.adapted.1
      have key : ∀ p v, Chain (minimumArcs c) f p v → p ∈ boundaryPoints (m - 2) m →
          v ∈ Finset.Icc 1 (m - 2) := by
        intro p v h
        induction h with
        | out v => exact Finset.inl_mem_disjSum.1
        | turn r v _ ih =>
          exact fun hp => ih ((hmat _ (Finset.inr_mem_disjSum.2
            (pairing_spec hf (Finset.inr_mem_disjSum.1 hp)).1)).1)
      exact key _ _ hu (hmat _ (Finset.inr_mem_disjSum.2 (Finset.mem_inter.1 hs).2)).1
    obtain ⟨v, hv⟩ := exists_chain_of_turn (W := minimumArcs 1) hw.carries.matching
      (a := 1) (b := 2) (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
      (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      (fun r h h' => by simp [minimumArcs, h, h'])
      (by simp [minimumArcs]) (by simp [minimumArcs]) hne' u
    have hl := chain_lower_minimum hc hm hg hw.carries.matching hv fun r hr => by
      have := Finset.mem_Icc.1 hu0
      simp only [minimumArcs, Sum.elim_inr] at hr
      rw [Finset.mem_Icc]
      split_ifs at hr <;> simp only [Sum.inr.injEq] at hr <;> omega
    rw [← twoMinimaArcs_shiftUp hc] at hl
    exact ⟨v, twoMinimaArcs_push hc s ▸ chain_upper_minimum hc hu hl⟩

/-- Products with the same values on the dual basis are equivalent. -/
theorem isEquivalentAlong_minima (hm : 4 ≤ m) (hS : S ⊆ Finset.Icc 1 m) (h12 : 1 ∈ S ↔ 2 ∉ S)
    (h34 : 3 ∈ S ↔ 4 ∉ S)
    (hnP : ∀ p w q, (upperMinima m k S).op p w q ≠ 0 → wordMap w ≠ 0 → w.length ≤ 4)
    (hnQ : ∀ p w q, (lowerMinima m k S).op p w q ≠ 0 → wordMap w ≠ 0 → w.length ≤ 4)
    (hkappa : ∀ p q ξ, (DualBasis.retraction m k S).start ξ = (upperMinima m k S).right p →
      (DualBasis.retraction m k S).stop ξ = (upperMinima m k S).right q →
        kappa (DualBasis.retraction m k S) (upperMinima m k S).op p ξ q =
          kappa (DualBasis.retraction m k S) (lowerMinima m k S).op (minimaEquiv m k S p) ξ
            (minimaEquiv m k S q)) :
    (upperMinima m k S).IsEquivalentAlong twoMinimaArcs (lowerMinima m k S) :=
  isEquivalentAlong_of_kappa (grP := fun _ _ => 0) (grQ := fun _ _ => 0)
    (twoMinima_isDABimodule (Or.inr rfl) hm hS h12 h34 (minimumPoints_minimumPoints_three S))
    (twoMinima_isDABimodule (Or.inl rfl) hm hS h12 h34 rfl)
    (twoMinimaArcs_isOrientedMatching hm h12 h34 fun _ ht =>
      mem_twoMinimaPoints (Or.inl rfl) rfl ht)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun g => by simp [(twoMinima_gradings g).2])
    (fun g => by simp [(twoMinima_gradings (c := 1) g).2])
    (hasDegree_twoMinima (Or.inr rfl) hm hS h12 h34 (minimumPoints_minimumPoints_three S))
    (hasDegree_twoMinima (Or.inl rfl) hm hS h12 h34 rfl) hnP hnQ (minimaEquiv m k S)
    minimaEquiv_left minimaEquiv_right
    (fun x => ((twoMinima_gradings (c := 1) (minimaEquiv m k S x)).1).trans
      (twoMinima_gradings x).1.symm)
    (fun _ _ _ => rfl) fun x ξ y => hkappa x y ξ

/-- Two minima below the leftmost points may be taken in either order when the products read
short lists and have the same values on the dual basis. -/
theorem isInvariantMove_minimaFirst
    (hn : ∀ (m k : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 m → (1 ∈ S ↔ 2 ∉ S) → (3 ∈ S ↔ 4 ∉ S) →
      6 ≤ m → 2 * k = m →
        (∀ p w q, (upperMinima m k S).op p w q ≠ 0 → wordMap w ≠ 0 → w.length ≤ 4) ∧
          ∀ p w q, (lowerMinima m k S).op p w q ≠ 0 → wordMap w ≠ 0 → w.length ≤ 4)
    (hkappa : ∀ (m k : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 m → (1 ∈ S ↔ 2 ∉ S) →
      (3 ∈ S ↔ 4 ∉ S) → 6 ≤ m → 2 * k = m →
        ∀ p q ξ, (DualBasis.retraction m k S).start ξ = (upperMinima m k S).right p →
          (DualBasis.retraction m k S).stop ξ = (upperMinima m k S).right q →
            kappa (DualBasis.retraction m k S) (upperMinima m k S).op p ξ q =
              kappa (DualBasis.retraction m k S) (lowerMinima m k S).op (minimaEquiv m k S p) ξ
                (minimaEquiv m k S q)) :
    IsInvariantMove [Piece.cup 3, Piece.cup 1] [Piece.cup 1, Piece.cup 1] := by
  refine isInvariantMove_of_windows fun l n k f hk hx hy hf hcx hcy => ?_
  rw [lineAfter_cons, Option.bind_eq_some_iff] at hx hy
  obtain ⟨l₁, h₁, h₁'⟩ := hx
  obtain ⟨l₂, h₂, h₂'⟩ := hy
  rw [lineAfter_cons, Option.bind_eq_some_iff] at h₁' h₂'
  obtain ⟨l₃, h₃, h₃'⟩ := h₁'
  obtain ⟨l₄, h₄, h₄'⟩ := h₂'
  obtain rfl : l₃ = n := Option.some.inj h₃'
  obtain rfl : l₄ = l₃ := Option.some.inj h₄'
  have hS := upwardPoints_subset l
  obtain ⟨-, h34⟩ := minimumPoints_of_nextLine h₁
  obtain ⟨hmin₂, h12⟩ := minimumPoints_of_nextLine h₂
  obtain ⟨hmin₄, -⟩ := minimumPoints_of_nextLine h₄
  rw [← hmin₂] at hmin₄
  obtain ⟨-, -, hl3, hlen₁, -, -⟩ := Piece.nextLine_spec h₁
  obtain ⟨-, -, -, hlen₂, -, -⟩ := Piece.nextLine_spec h₂
  obtain ⟨-, -, -, hlen₄, -, -⟩ := Piece.nextLine_spec h₄
  simp only [Elementary.ends] at hl3 hlen₁ hlen₂ hlen₄
  have hm : 4 ≤ l.length := by omega
  have hne₃ : f 3 ≠ 3 + 1 := hcx.1 rfl
  have hne₃' : minimumPairing 3 f 1 ≠ 2 := hcx.2.1 rfl
  have hne₁ : f 1 ≠ 1 + 1 := hcy.1 rfl
  have hne₁' : minimumPairing 1 f 1 ≠ 2 := hcy.2.1 rfl
  have hP := isWindow_twoMinima (k := k) (Or.inr rfl) hk hm hS h12 h34
    (minimumPoints_minimumPoints_three (upwardPoints l)) hf hne₃ hne₃'
  have hQ := isWindow_twoMinima (k := k) (Or.inl rfl) hk hm hS h12 h34 rfl hf hne₁ hne₁'
  have hm6 := six_le (Or.inl rfl) hk hm hf hne₁ hne₁'
  obtain ⟨hnP, hnQ⟩ := hn _ k _ hS h12 h34 hm6 hk
  have hpair : ∀ t ∈ Finset.Icc 1 (l.length - 2 - 2),
      pairingBelow [Piece.cup 1, Piece.cup 1] f t = pairingBelow [Piece.cup 3, Piece.cup 1] f t :=
    fun t ht => chain_end_unique (hQ.carries.out t ht) (hP.carries.out t ht)
  have key : ∀ (M : ℕ) (T : Finset ℕ)
      (P Q : DAOperations M (k - 1 - 1) T l.length k (upwardPoints l)),
      IsWindow [Piece.cup 3, Piece.cup 1] f P twoMinimaArcs →
      IsWindow [Piece.cup 1, Piece.cup 1] f Q twoMinimaArcs →
      P.IsEquivalentAlong twoMinimaArcs Q → M = l₄.length → T = upwardPoints l₄ →
      (∀ t ∈ Finset.Icc 1 M, pairingBelow [Piece.cup 1, Piece.cup 1] f t =
        pairingBelow [Piece.cup 3, Piece.cup 1] f t) →
        (∀ t ∈ Finset.Icc 1 l₄.length, pairingBelow [Piece.cup 1, Piece.cup 1] f t =
          pairingBelow [Piece.cup 3, Piece.cup 1] f t) ∧
        ∃ (k₂ : ℕ) (P Q : DAOperations l₄.length k₂ (upwardPoints l₄) l.length k (upwardPoints l))
          (W W' : ℕ ⊕ ℕ → ℕ ⊕ ℕ), IsWindow [Piece.cup 3, Piece.cup 1] f P W ∧
            IsWindow [Piece.cup 1, Piece.cup 1] f Q W' ∧ P.IsEquivalentAlong W Q := by
    rintro M T P Q hP hQ hE rfl rfl hp
    exact ⟨hp, _, P, Q, _, _, hP, hQ, hE⟩
  exact key _ _ _ _ hP hQ
    (isEquivalentAlong_minima hm hS h12 h34 hnP hnQ (hkappa _ k _ hS h12 h34 hm6 hk))
    (by omega) hmin₄ hpair

end BorderedKnot
