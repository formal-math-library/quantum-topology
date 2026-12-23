/-
Regions of coloured tangle diagrams and of closed rows of rational tangles.
-/
import Canon.Bridge.Proofs.Montesinos.TangleRow
import Mathlib.Algebra.BigOperators.Fin

/-!
# Regions of coloured tangle diagrams

At a crossing the darts follow one another counterclockwise, and so do the four ends NW, NE, SE,
SW seen from outside the diagram.  Regions of a coloured tangle diagram give each point the value
of the region after it: it is the value before the point times the colour there, and the other end
of an arc sees the region before the point.  Every colouring of a rational tangle has regions with
any value at the top, within any subgroup that holds the colours and that value.  In a closed row
those of the tangles fit to regions of the whole code.

## Main definitions

* `Diagram.prevEnd`, `Diagram.prevPoint`, `Diagram.IsTangleRegion`

## Main results

* `Diagram.exists_isTangleRegion_rationalTangle`
* `Diagram.IsRowData.exists_region`
* `Diagram.sum_crossings_rowTangle`
-/

noncomputable section

namespace Diagram

open Sum (inl inr)
open Canon (InvolutionClass)

/-- A function carried by a pairing into a second one is so carried by the pairing with `a`, `b`
cut out, if it carries `a` to the second value at `b` and `b` to that at `a`. -/
theorem apply_detach_shift {α β : Type*} [DecidableEq α] {e : α → α} {a b : α}
    (h2 : ∀ x, e (e x) = x) {R Q : α → β} (hR : ∀ x, R (e x) = Q x) (ha : R a = Q b)
    (hb : R b = Q a) (x : α) : R (detach e a b x) = Q x := by
  have hRb : R a = R (e b) := ha.trans (hR b).symm
  have hQa : Q a = Q (e b) := by rw [← hR (e b), h2, hb]
  have hswapR : ∀ y, R (Equiv.swap a (e b) y) = R y := fun y => by
    rcases eq_or_ne y a with rfl | u
    · rw [Equiv.swap_apply_left, hRb]
    · rcases eq_or_ne y (e b) with rfl | v
      · rw [Equiv.swap_apply_right, hRb]
      · rw [Equiv.swap_apply_of_ne_of_ne u v]
  have hswapQ : ∀ y, Q (Equiv.swap a (e b) y) = Q y := fun y => by
    rcases eq_or_ne y a with rfl | u
    · rw [Equiv.swap_apply_left, hQa]
    · rcases eq_or_ne y (e b) with rfl | v
      · rw [Equiv.swap_apply_right, hQa]
      · rw [Equiv.swap_apply_of_ne_of_ne u v]
  simp only [detach]
  rw [hswapR, hR, hswapQ]

/-- The end before a given one in the order NW, NE, SE, SW. -/
def prevEnd : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2
  | inl i => if i = 0 then endSE else endNE
  | inr i => if i = 0 then endSW else endNW

/-- The point before a given one: at a crossing clockwise, at the boundary in the order NW, NE,
SE, SW. -/
def prevPoint {n : ℕ} :
    (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) :=
  Sum.map (fun d => (d.1, d.2 - 1)) prevEnd

variable {G : Type*} [Group G] {M : InvolutionClass G}

/-- Regions of a coloured tangle diagram, each point having the region after it. -/
structure IsTangleRegion (T : TangleB.PD 2 2) (c R : T.Dart → G) : Prop where
  turn : ∀ x, R x = R (prevPoint x) * c x
  edge : ∀ x, R (T.edge x) = R (prevPoint x)

/-- Regions multiplied on the left are regions. -/
theorem IsTangleRegion.mul_left {T : TangleB.PD 2 2} {c R : T.Dart → G}
    (hR : IsTangleRegion T c R) (g : G) : IsTangleRegion T c fun x => g * R x :=
  ⟨fun x => by rw [mul_assoc, ← hR.turn x], fun x => by rw [hR.edge x]⟩

/-- Round a crossing the colours have product one. -/
theorem IsCrossingColours.prod_eq_one {b : Bool} {f : ZMod 4 → G} (hf : IsCrossingColours b f)
    (hmem : ∀ i, f i * f i = 1) : f 0 * f 1 * f 2 * f 3 = 1 := by
  obtain ⟨h1, h2⟩ := hf
  cases b
  · have e1 : f 0 = f 2 := h1
    have e2 : f 3 = f 2 * f 1 * f 2 := h2
    rw [e2]
    calc f 0 * f 1 * f 2 * (f 2 * f 1 * f 2)
        = f 0 * f 1 * (f 2 * f 2) * f 1 * f 2 := by simp only [mul_assoc]
      _ = f 0 * (f 1 * f 1) * f 2 := by rw [hmem, mul_one, mul_assoc (f 0) (f 1)]
      _ = 1 := by rw [hmem, mul_one, e1, hmem]
  · have e1 : f 3 = f 1 := h1
    have e2 : f 2 = f 1 * f 0 * f 1 := h2
    rw [e1, e2]
    calc f 0 * f 1 * (f 1 * f 0 * f 1) * f 1
        = f 0 * (f 1 * f 1) * f 0 * (f 1 * f 1) := by simp only [mul_assoc]
      _ = 1 := by simp [hmem]

/-! ### One crossing more -/

section Add

variable {T : TangleB.PD 2 2} {κ : ZMod 4 → ZMod 4} {hκ : ∀ i, κ (κ i) = i}
  {hκ' : ∀ i, κ i ≠ i} {b₁ b₂ : Fin 2 ⊕ Fin 2} {i₁ i₂ : ZMod 4} {pos : Bool}
  {hP : TangleB.PD.IsPlanar
    (detach (detach (extendEdge T.edge κ) (inr b₁) (inl (Fin.last _, i₁)))
      (inr b₂) (inl (Fin.last _, i₂)))}

/-- Regions of a diagram, values at a new crossing and at the new ends that fit together give
regions of the diagram with one crossing more. -/
theorem exists_isTangleRegion_addCrossing (hb : b₁ ≠ b₂) (hi : i₁ ≠ i₂) (hκi : κ i₁ ≠ i₂)
    (hall : ∀ i, i = i₁ ∨ i = i₂ ∨ i = κ i₁ ∨ i = κ i₂)
    {c R : T.Dart → G} (hR : IsTangleRegion T c R)
    {c' : (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → G}
    (hcs : ∀ k i, c' (inl (Fin.castSucc k, i)) = c (inl (k, i)))
    {f : ZMod 4 → G} (hf : ∀ i, f i = f (i - 1) * c' (inl (Fin.last _, i)))
    {v : Fin 2 ⊕ Fin 2 → G} (hv : ∀ z, v z = v (prevEnd z) * c' (inr z))
    (hold : ∀ z, z ≠ b₁ → z ≠ b₂ → v z = R (inr z) ∧ v (prevEnd z) = R (inr (prevEnd z)))
    (h₁ : f (κ i₁) = R (inr b₁) ∧ f (κ i₁ - 1) = R (inr (prevEnd b₁)))
    (h₂ : f (κ i₂) = R (inr b₂) ∧ f (κ i₂ - 1) = R (inr (prevEnd b₂)))
    (n₁ : v b₁ = f (i₁ - 1) ∧ f i₁ = v (prevEnd b₁))
    (n₂ : v b₂ = f (i₂ - 1) ∧ f i₂ = v (prevEnd b₂)) :
    ∃ R' : (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → G,
      IsTangleRegion (addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP) c' R' := by
  obtain ⟨K, hK, hKslot, hKend, hKb₁, hKb₂, hD₁, hD₂⟩ :=
    exists_thread_detach_detach_extendEdge T.edge_edge T.edge_ne hκ hκ' hb hi hκi
  set D := addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP
  let R' : (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → G :=
    Sum.elim (fun d => if h : d.1.val < T.numCrossings then R (inl (⟨d.1.val, h⟩, d.2)) else f d.2)
      v
  have hs : ∀ k i, R' (inl (Fin.castSucc k, i)) = R (inl (k, i)) := fun k i => by simp [R']
  have hl : ∀ i, R' (inl (Fin.last _, i)) = f i := fun i => by simp [R']
  have he : ∀ z, R' (inr z) = v z := fun z => rfl
  have hK' : ∀ y, R' (K y) = R y ∧ R' (prevPoint (K y)) = R (prevPoint y) := by
    rintro (⟨k, i⟩ | z)
    · rw [hKslot]
      exact ⟨hs k i, hs k (i - 1)⟩
    · rcases eq_or_ne z b₁ with rfl | u
      · rw [hKb₁]
        exact ⟨(hl _).trans h₁.1, (hl _).trans h₁.2⟩
      · rcases eq_or_ne z b₂ with rfl | w
        · rw [hKb₂]
          exact ⟨(hl _).trans h₂.1, (hl _).trans h₂.2⟩
        · rw [hKend z u w]
          exact hold z u w
  have hKD : ∀ y, R' (D.edge (K y)) = R' (prevPoint (K y)) := fun y =>
    ((congrArg R' (hK y)).trans ((hK' _).1.trans (hR.edge y))).trans (hK' y).2.symm
  have hd₁ : D.edge (inr b₁) = inl (Fin.last _, i₁) :=
    (congrArg D.edge hD₁.symm).trans (D.edge_edge _)
  have hd₂ : D.edge (inr b₂) = inl (Fin.last _, i₂) :=
    (congrArg D.edge hD₂.symm).trans (D.edge_edge _)
  refine ⟨R', ?_, ?_⟩
  · rintro (⟨k, i⟩ | z)
    · rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
      · refine (hs k' i).trans ((hR.turn _).trans ?_)
        exact (congrArg₂ (· * ·) (hs k' (i - 1)) (hcs k' i)).symm
      · exact (hl i).trans ((hf i).trans (congrArg (· * _) (hl (i - 1)).symm))
    · exact hv z
  rintro (⟨k, i⟩ | z)
  · rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
    · have := hKD (inl (k', i))
      rwa [hKslot] at this
    · rcases hall i with rfl | rfl | rfl | rfl
      · exact (congrArg R' hD₁).trans (n₁.1.trans (hl _).symm)
      · exact (congrArg R' hD₂).trans (n₂.1.trans (hl _).symm)
      · have := hKD (inr b₁)
        rwa [hKb₁] at this
      · have := hKD (inr b₂)
        rwa [hKb₂] at this
  · rcases eq_or_ne z b₁ with rfl | u
    · exact (congrArg R' hd₁).trans ((hl _).trans n₁.2)
    · rcases eq_or_ne z b₂ with rfl | w
      · exact (congrArg R' hd₂).trans ((hl _).trans n₂.2)
      · have := hKD (inr z)
        rwa [hKend z u w] at this

end Add

/-- Regions of a diagram give regions after its right ends are twisted. -/
theorem exists_isTangleRegion_hTwist {T : TangleB.PD 2 2} {pos : Bool}
    (ih : ∀ c, IsTangleColouring M T c → ∃ R, IsTangleRegion T c R)
    {c' : (hTwist pos T).Dart → G} (hc' : IsTangleColouring M (hTwist pos T) c') :
    ∃ R, IsTangleRegion (hTwist pos T) c' R := by
  obtain ⟨c, hc, hcs, hb₁, hb₂, he, hn₁, hn₂, hX⟩ :=
    IsTangleColouring.exists_of_addCrossing (by decide) (by decide) (by decide) hc'
  obtain ⟨R, hR⟩ := ih c hc
  let col : ZMod 4 → G := fun i => c' (inl (Fin.last _, i))
  have hsq : ∀ i, col i * col i = 1 := fun i => M.mul_self _ (hc'.mem _)
  have hprod := IsCrossingColours.prod_eq_one hX hsq
  have e0 : R (inr endNE) = R (inr endNW) * col 0 :=
    (hR.turn (inr endNE)).trans (congrArg (_ * ·) hb₁)
  have e1 : R (inr endSE) = R (inr endNE) * col 1 :=
    (hR.turn (inr endSE)).trans (congrArg (_ * ·) hb₂)
  let f : ZMod 4 → G :=
    ![R (inr endNE), R (inr endSE), R (inr endNW) * col 3, R (inr endNW)]
  let v : Fin 2 ⊕ Fin 2 → G :=
    Sum.elim ![R (inr endSW), R (inr endSE)] ![R (inr endNW), R (inr endNW) * col 3]
  have e2 : f 2 = f 1 * col 2 := by
    show R (inr endNW) * col 3 = R (inr endSE) * col 2
    rw [e1, e0, eq_comm, ← mul_right_inj (R (inr endNW))⁻¹]
    simp only [← mul_assoc, inv_mul_cancel, one_mul]
    exact eq_inv_of_mul_eq_one_left hprod |>.trans (inv_eq_of_mul_eq_one_right (hsq 3))
  have e3 : f 3 = f 2 * col 3 := by
    show R (inr endNW) = R (inr endNW) * col 3 * col 3
    rw [mul_assoc, hsq, mul_one]
  refine exists_isTangleRegion_addCrossing (by decide) (by decide) (by decide) (by decide) hR hcs
    (f := f) (fun i => ?_) (v := v) (fun z => ?_) (fun z u w => ?_)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  · fin_cases i
    exacts [e0, e1, e2, e3]
  · rcases z with k | k <;> fin_cases k
    · exact (hR.turn (inr endSW)).trans
        (congrArg (_ * ·) (he endSW (by decide) (by decide)).symm)
    · show R (inr endSE) = R (inr endNW) * col 3 * c' (inr endSE)
      have : R (inr endSE) = f 2 * col 2 := by
        rw [e2, mul_assoc, hsq, mul_one]
        rfl
      exact this.trans (congrArg (_ * ·) hn₂.symm)
    · exact (hR.turn (inr endNW)).trans
        (congrArg (_ * ·) (he endNW (by decide) (by decide)).symm)
    · show R (inr endNW) * col 3 = R (inr endNW) * c' (inr endNE)
      exact congrArg (_ * ·) hn₁.symm
  · rcases z with k | k <;> fin_cases k
    exacts [⟨rfl, rfl⟩, absurd rfl w, ⟨rfl, rfl⟩, absurd rfl u]

/-- Regions of a diagram give regions after its top ends are twisted. -/
theorem exists_isTangleRegion_vTwist {T : TangleB.PD 2 2} {pos : Bool}
    (ih : ∀ c, IsTangleColouring M T c → ∃ R, IsTangleRegion T c R)
    {c' : (vTwist pos T).Dart → G} (hc' : IsTangleColouring M (vTwist pos T) c') :
    ∃ R, IsTangleRegion (vTwist pos T) c' R := by
  obtain ⟨c, hc, hcs, hb₁, hb₂, he, hn₁, hn₂, hX⟩ :=
    IsTangleColouring.exists_of_addCrossing (by decide) (by decide) (by decide) hc'
  obtain ⟨R, hR⟩ := ih c hc
  let col : ZMod 4 → G := fun i => c' (inl (Fin.last _, i))
  have hsq : ∀ i, col i * col i = 1 := fun i => M.mul_self _ (hc'.mem _)
  have hprod : col 0 * col 1 * col 2 * col 3 = 1 := IsCrossingColours.prod_eq_one hX hsq
  have e1 : R (inr endNW) = R (inr endSW) * col 1 :=
    (hR.turn (inr endNW)).trans (congrArg (_ * ·) hb₁)
  have e2 : R (inr endNE) = R (inr endNW) * col 2 :=
    (hR.turn (inr endNE)).trans (congrArg (_ * ·) hb₂)
  let f : ZMod 4 → G :=
    ![R (inr endSW), R (inr endNW), R (inr endNE), R (inr endNE) * col 3]
  let v : Fin 2 ⊕ Fin 2 → G :=
    Sum.elim ![R (inr endSW), R (inr endSE)] ![R (inr endNE) * col 3, R (inr endNE)]
  have hprod' : col 1 * col 2 * col 3 * col 0 = 1 := by
    calc col 1 * col 2 * col 3 * col 0 = col 0 * col 0 * (col 1 * col 2 * col 3) * col 0 := by
          rw [hsq, one_mul]
      _ = col 0 * (col 0 * col 1 * col 2 * col 3) * col 0 := by simp only [mul_assoc]
      _ = 1 := by rw [hprod, mul_one, hsq]
  have e0 : f 0 = f 3 * col 0 := by
    show R (inr endSW) = R (inr endNE) * col 3 * col 0
    rw [e2, e1]
    calc R (inr endSW) = R (inr endSW) * (col 1 * col 2 * col 3 * col 0) := by
          rw [hprod', mul_one]
      _ = _ := by simp only [mul_assoc]
  refine exists_isTangleRegion_addCrossing (by decide) (by decide) (by decide) (by decide) hR hcs
    (f := f) (fun i => ?_) (v := v) (fun z => ?_) (fun z u w => ?_)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  · fin_cases i
    exacts [e0, e1, e2, rfl]
  · rcases z with k | k <;> fin_cases k
    · exact (hR.turn (inr endSW)).trans
        (congrArg (_ * ·) (he endSW (by decide) (by decide)).symm)
    · exact (hR.turn (inr endSE)).trans
        (congrArg (_ * ·) (he endSE (by decide) (by decide)).symm)
    · show R (inr endNE) * col 3 = R (inr endSW) * c' (inr endNW)
      rw [show c' (inr endNW) = col 0 from hn₁]
      have e0' : R (inr endSW) = R (inr endNE) * col 3 * col 0 := e0
      rw [e0', mul_assoc _ (col 0), hsq, mul_one]
    · show R (inr endNE) = R (inr endNE) * col 3 * c' (inr endNE)
      rw [show c' (inr endNE) = col 3 from hn₂, mul_assoc, hsq, mul_one]
  · rcases z with k | k <;> fin_cases k
    exacts [⟨rfl, rfl⟩, ⟨rfl, rfl⟩, absurd rfl u, absurd rfl w]

/-- Every colouring of the diagram of a continued fraction has regions. -/
theorem exists_isTangleRegion_rationalAux : ∀ (b : Bool) (l : List ℤ)
    (c : (rationalAux b l).Dart → G), IsTangleColouring M (rationalAux b l) c →
    ∃ R, IsTangleRegion (rationalAux b l) c R
  | true, [], c, hc => by
    have hs := M.mul_self _ (hc.mem (inr endSE))
    have hn := M.mul_self _ (hc.mem (inr endNW))
    have hL : c (inr endSW) = c (inr endNW) := hc.edge (inr endNW)
    have hR : c (inr endNE) = c (inr endSE) := hc.edge (inr endSE)
    refine ⟨Sum.elim (fun d => d.1.elim0)
      (Sum.elim ![c (inr endSW), 1] ![1, c (inr endNE)]), ?_, ?_⟩
    · rintro (⟨k, -⟩ | k | k)
      · exact k.elim0
      · fin_cases k
        exacts [(one_mul _).symm, ((congrArg (· * _) hR).trans hs).symm]
      · fin_cases k
        exacts [((congrArg (· * _) hL).trans hn).symm, (one_mul _).symm]
    · rintro (⟨k, -⟩ | k | k)
      · exact k.elim0
      all_goals fin_cases k <;> rfl
  | false, [], c, hc => by
    have hs := M.mul_self _ (hc.mem (inr endSW))
    have hn := M.mul_self _ (hc.mem (inr endNW))
    have hB : c (inr endSE) = c (inr endSW) := hc.edge (inr endSW)
    have hT : c (inr endNE) = c (inr endNW) := hc.edge (inr endNW)
    refine ⟨Sum.elim (fun d => d.1.elim0) (Sum.elim ![c (inr endNW),
      c (inr endNW) * c (inr endSW)] ![1, c (inr endNW)]), ?_, ?_⟩
    · rintro (⟨k, -⟩ | k | k)
      · exact k.elim0
      · fin_cases k
        exacts [((mul_assoc _ _ _).trans ((congrArg _ hs).trans (mul_one _))).symm,
          congrArg (c (inr endNW) * ·) hB.symm]
      · fin_cases k
        exacts [hn.symm, hT.symm.trans (one_mul _).symm]
    · rintro (⟨k, -⟩ | k | k)
      · exact k.elim0
      all_goals fin_cases k <;> rfl
  | true, a :: l, c, hc =>
    Function.Iterate.rec
      (fun T => ∀ c, IsTangleColouring M T c → ∃ R, IsTangleRegion T c R)
      (exists_isTangleRegion_rationalAux false l)
      (fun _ h _ hc' => exists_isTangleRegion_hTwist h hc') a.natAbs c hc
  | false, a :: l, c, hc =>
    Function.Iterate.rec
      (fun T => ∀ c, IsTangleColouring M T c → ∃ R, IsTangleRegion T c R)
      (exists_isTangleRegion_rationalAux true l)
      (fun _ h _ hc' => exists_isTangleRegion_vTwist h hc') a.natAbs c hc

/-- Every colouring of a rational tangle with colours in a subgroup has regions with values in it,
with any of its elements at the top. -/
theorem exists_isTangleRegion_rationalTangle (l : List ℤ) {c : (rationalTangle l).Dart → G}
    (hc : IsTangleColouring M (rationalTangle l) c) {K : Subgroup G} (hK : ∀ x, c x ∈ K) {g : G}
    (hg : g ∈ K) :
    ∃ R, IsTangleRegion (rationalTangle l) c R ∧ R (inr endNW) = g ∧ ∀ x, R x ∈ K := by
  let M' : InvolutionClass K :=
    ⟨Subtype.val ⁻¹' M.carrier, fun x hx => Subtype.ext (M.mul_self _ hx),
      fun x hx h => M.ne_one _ hx (congrArg Subtype.val h), fun x hx g => M.conj_mem _ hx g⟩
  obtain ⟨R, hR⟩ := exists_isTangleRegion_rationalAux (M := M') true l (fun x => ⟨c x, hK x⟩)
    ⟨fun x => hc.mem x, fun x => Subtype.ext (hc.edge x),
      fun k => ⟨Subtype.ext (hc.crossing k).1, Subtype.ext (hc.crossing k).2⟩⟩
  let R' := fun x => ((R x : K) : G)
  have hR' : IsTangleRegion (rationalTangle l) c R' :=
    ⟨fun x => congrArg Subtype.val (hR.turn x), fun x => congrArg Subtype.val (hR.edge x)⟩
  exact ⟨_, hR'.mul_left (g * (R' (inr endNW))⁻¹), inv_mul_cancel_right g _,
    fun x => mul_mem (mul_mem hg (inv_mem (R (inr endNW)).2)) (R x).2⟩

/-- The values of regions at the ends from that at the top. -/
theorem IsTangleRegion.ends {T : TangleB.PD 2 2} {c R : T.Dart → G} (hR : IsTangleRegion T c R) :
    R (inr endNE) = R (inr endNW) * c (inr endNE) ∧
      R (inr endSE) = R (inr endNE) * c (inr endSE) ∧
      R (inr endSW) = R (inr endSE) * c (inr endSW) :=
  ⟨hR.turn (inr endNE), hR.turn (inr endSE), hR.turn (inr endSW)⟩

/-! ### Sums, rows and closures -/

/-- Regions of the summands that agree along the cut give regions of the sum. -/
theorem IsTangleRegion.tangleSum {S T : TangleB.PD 2 2} {cS RS : S.Dart → G} {cT RT : T.Dart → G}
    (hS : IsTangleRegion S cS RS) (hT : IsTangleRegion T cT RT)
    (hN : RS (inr endNW) = RT (inr endNW)) (hM : RS (inr endNE) = RT (inr endSW))
    (hB : RS (inr endSE) = RT (inr endSE)) :
    IsTangleRegion (tangleSum S T) (Sum.elim cS cT ∘ sumIncl _ _)
      (Sum.elim RS RT ∘ sumIncl _ _) := by
  let R : S.Dart ⊕ T.Dart → G := Sum.elim RS RT
  let Q : S.Dart ⊕ T.Dart → G := fun y => R (Sum.map prevPoint prevPoint y)
  have hQ : ∀ x, Q (sumIncl _ _ x) =
      R (sumIncl S.numCrossings T.numCrossings (prevPoint x)) := by
    rintro (⟨k, i⟩ | k | k)
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp [Q, R, sumIncl, prevPoint]
    · fin_cases k
      · simpa [Q, R, sumIncl, prevPoint, prevEnd] using hB
      · simp [Q, R, sumIncl, prevPoint, prevEnd]
    · fin_cases k
      · simp [Q, R, sumIncl, prevPoint, prevEnd]
      · simpa [Q, R, sumIncl, prevPoint, prevEnd] using hN.symm
  refine ⟨fun x => ?_, fun x => ?_⟩
  · refine Eq.trans ?_ (congrArg (· * _) (hQ x))
    show R (sumIncl S.numCrossings T.numCrossings x) =
      R (Sum.map prevPoint prevPoint (sumIncl _ _ x)) * Sum.elim cS cT (sumIncl _ _ x)
    rcases sumIncl S.numCrossings T.numCrossings x with y | y
    exacts [hS.turn y, hT.turn y]
  · obtain ⟨b', hb'⟩ := exists_detach_detach_sumIncl S T x
    rw [show (Diagram.tangleSum S T).edge x = b' from pull_eq (sumProj_sumIncl _ _) hb']
    refine Eq.trans ?_ (hQ x)
    refine (congrArg R hb'.symm).trans ?_
    have h2 : ∀ x, Sum.map S.edge T.edge (Sum.map S.edge T.edge x) = x := by
      rintro (x | x) <;> simp [S.edge_edge, T.edge_edge]
    refine apply_detach_shift (detach_detach h2 _ _) (apply_detach_shift h2 ?_ ?_ ?_) ?_ ?_ _
    · rintro (y | y)
      exacts [hS.edge y, hT.edge y]
    · exact hM
    · exact hN.symm
    · exact hB
    · exact hM.symm

/-- Regions of the tangles of a row with the values `1`, `h` above and below and `(P j).1` at the
cuts give regions of the row. -/
theorem exists_isTangleRegion_rowTangle : ∀ (l : List (List ℤ)) {P : ℕ → G × G} {h : G}
    {cs Rs : ∀ j : Fin l.length, (rationalTangle l[j]).Dart → G},
    (∀ j ≤ l.length, (P j).2 = (P j).1 * h ∧ (P j).1 * (P j).1 = 1 ∧ (P j).2 * (P j).2 = 1) →
    (∀ j, IsTangleRegion (rationalTangle l[j]) (cs j) (Rs j) ∧ Rs j (inr endNW) = 1 ∧
      Rs j (inr endNE) = (P (j + 1)).1 ∧ Rs j (inr endSE) = h ∧
      Rs j (inr endSW) = (P j).1) →
    ∃ c R, IsTangleRegion (rowTangle l) c R ∧
      (∀ j d, c (inl (rowDart l j d)) = cs j (inl d) ∧ R (inl (rowDart l j d)) = Rs j (inl d)) ∧
      R (inr endNW) = 1 ∧ R (inr endNE) = (P l.length).1 ∧ R (inr endSE) = h ∧
      R (inr endSW) = (P 0).1
  | [], P, h, cs, Rs, hP, _ => by
    obtain ⟨h2, ha, hb⟩ := hP 0 le_rfl
    rw [h2] at hb
    have hh : h * ((P 0).1 * h) = (P 0).1 := by
      calc h * ((P 0).1 * h) = (P 0).1 * (P 0).1 * (h * ((P 0).1 * h)) := by rw [ha, one_mul]
        _ = (P 0).1 * ((P 0).1 * h * ((P 0).1 * h)) := by simp only [mul_assoc]
        _ = (P 0).1 := by rw [hb, mul_one]
    refine ⟨Sum.elim (fun d => d.1.elim0)
      (Sum.elim ![(P 0).1 * h, (P 0).1 * h] ![(P 0).1, (P 0).1]),
      Sum.elim (fun d => d.1.elim0) (Sum.elim ![(P 0).1, h] ![1, (P 0).1]), ⟨?_, ?_⟩,
      fun j => j.elim0, rfl, rfl, rfl, rfl⟩
    · rintro (⟨k, -⟩ | k | k)
      · exact k.elim0
      · fin_cases k
        · exact hh.symm
        · show h = (P 0).1 * ((P 0).1 * h)
          rw [← mul_assoc, ha, one_mul]
      · fin_cases k
        · exact ha.symm
        · exact (one_mul _).symm
    · rintro (⟨k, -⟩ | k | k)
      · exact k.elim0
      · fin_cases k <;> rfl
      · fin_cases k <;> rfl
  | a :: l, P, h, cs, Rs, hP, hj => by
    obtain ⟨c, R, hR, hd, f₁, f₂, f₃, f₄⟩ := exists_isTangleRegion_rowTangle l
      (P := fun j => P (j + 1)) (h := h)
      (cs := fun j => cs ⟨j + 1, Nat.succ_lt_succ j.2⟩)
      (Rs := fun j => Rs ⟨j + 1, Nat.succ_lt_succ j.2⟩)
      (fun j hj' => hP _ (Nat.succ_le_succ hj')) fun j => hj ⟨j + 1, Nat.succ_lt_succ j.2⟩
    obtain ⟨g, g₁, g₂, g₃, g₄⟩ := hj ⟨0, Nat.succ_pos _⟩
    refine ⟨_, _, IsTangleRegion.tangleSum g hR (g₁.trans f₁.symm) (g₂.trans f₄.symm)
      (g₃.trans f₃.symm), ?_, g₁, f₂, f₃, g₄⟩
    rintro ⟨_ | j, hlt⟩ d
    · have e : sumIncl (rationalTangle a).numCrossings (rowTangle l).numCrossings
          (inl (rowDart (a :: l) ⟨0, hlt⟩ d)) = inl (inl d) := by
        have gen : ∀ {m n : ℕ} (d : Fin m × ZMod 4),
            sumIncl m n (inl (Fin.castAdd n d.1, d.2)) = inl (inl d) := fun _ => by simp [sumIncl]
        exact gen d
      exact ⟨congrArg (Sum.elim _ _) e, congrArg (Sum.elim _ _) e⟩
    · have e : sumIncl (rationalTangle a).numCrossings (rowTangle l).numCrossings
          (inl (rowDart (a :: l) ⟨j + 1, hlt⟩ d)) =
            inr (inl (rowDart l ⟨j, Nat.lt_of_succ_lt_succ hlt⟩ d)) := by
        have gen : ∀ {m n : ℕ} (d : Fin n × ZMod 4),
            sumIncl m n (inl (Fin.natAdd m d.1, d.2)) = inr (inl d) := fun _ => by simp [sumIncl]
        exact gen _
      obtain ⟨k₁, k₂⟩ := hd ⟨j, Nat.lt_of_succ_lt_succ hlt⟩ d
      exact ⟨(congrArg (Sum.elim _ _) e).trans k₁, (congrArg (Sum.elim _ _) e).trans k₂⟩

/-- **Regions of a closed row.**  Matching colourings of the tangles, with `(P j).2 = (P j).1 * h`
and the last cut equal to the first, have regions `1` above and `h` below that give regions of
every colouring of the closed row with these colours. -/
theorem IsRowData.exists_region {l : List (List ℤ)} {P : ℕ → G × G}
    {cs : ∀ j : Fin l.length, (rationalTangle l[j]).Dart → G} (hd : IsRowData M l P cs) {h : G}
    (hh : ∀ j ≤ l.length, (P j).2 = (P j).1 * h) (hwrap : (P l.length).1 = (P 0).1)
    (C : (closedRow l).toUnoriented.Colouring M)
    (hC : ∀ j d, C.slot ((closedRow l).slotMap.symm (rowDart l j d)) = cs j (inl d)) :
    ∃ Rs : ∀ j : Fin l.length, (rationalTangle l[j]).Dart → G,
      (∀ j, IsTangleRegion (rationalTangle l[j]) (cs j) (Rs j) ∧ Rs j (inr endNW) = 1 ∧
        Rs j (inr endNE) = (P (j + 1)).1 ∧ Rs j (inr endSE) = h ∧
        Rs j (inr endSW) = (P j).1) ∧
      (∀ j x, Rs j x ∈ Subgroup.closure (Set.range (cs j))) ∧
      ∃ R, C.IsRegion R ∧
        ∀ j d, R ((closedRow l).slotMap.symm (rowDart l j d)) = Rs j (inl d) := by
  have hsq : ∀ j ≤ l.length,
      (P j).2 = (P j).1 * h ∧ (P j).1 * (P j).1 = 1 ∧ (P j).2 * (P j).2 = 1 := fun j hj =>
    ⟨hh j hj, M.mul_self _ (hd.mem j hj).1, M.mul_self _ (hd.mem j hj).2⟩
  have hex : ∀ j : Fin l.length, ∃ R : (rationalTangle l[j]).Dart → G,
      (IsTangleRegion (rationalTangle l[j]) (cs j) R ∧ R (inr endNW) = 1 ∧
        R (inr endNE) = (P (j + 1)).1 ∧ R (inr endSE) = h ∧ R (inr endSW) = (P j).1) ∧
      ∀ x, R x ∈ Subgroup.closure (Set.range (cs j)) := by
    intro j
    obtain ⟨R, hR, h₀, hmem⟩ := exists_isTangleRegion_rationalTangle l[j] (hd.colouring j)
      (K := Subgroup.closure (Set.range (cs j))) (fun x => Subgroup.subset_closure ⟨x, rfl⟩)
      (one_mem _)
    obtain ⟨e₁, e₂, e₃⟩ := hR.ends
    have hj := j.2
    have h₁ : R (inr endNE) = (P (j + 1)).1 := by rw [e₁, h₀, one_mul, (hd.east j).1]
    have h₂ : R (inr endSE) = h := by
      rw [e₂, h₁, (hd.east j).2, hh _ hj, ← mul_assoc, (hsq _ hj).2.1, one_mul]
    refine ⟨R, ⟨hR, h₀, h₁, h₂, ?_⟩, hmem⟩
    obtain ⟨k₂, ka, kb⟩ := hsq j hj.le
    rw [k₂] at kb
    rw [e₃, h₂, (hd.west j).2, k₂]
    calc h * ((P j).1 * h) = (P j).1 * (P j).1 * (h * ((P j).1 * h)) := by rw [ka, one_mul]
      _ = (P j).1 * ((P j).1 * h * ((P j).1 * h)) := by simp only [mul_assoc]
      _ = (P j).1 := by rw [kb, mul_one]
  choose Rs hRs using hex
  obtain ⟨c, R, hR, hdart, r₁, r₂, r₃, r₄⟩ :=
    exists_isTangleRegion_rowTangle l hsq fun j => (hRs j).1
  have hprev : ∀ x, (inl ((closedRow l).slotMap ((closedRow l).toUnoriented.prevSlot x)) :
      (rowTangle l).Dart) = prevPoint (inl ((closedRow l).slotMap x)) := fun x =>
    congrArg inl (Prod.ext rfl (sub_add_eq_add_sub _ _ _))
  refine ⟨Rs, fun j => (hRs j).1, fun j => (hRs j).2, fun x => R (inl ((closedRow l).slotMap x)),
    ⟨fun x => ?_, fun x => ?_⟩,
    fun j d => ?_⟩
  · obtain ⟨j, d, hjd⟩ := rowDart_surjective l ((closedRow l).slotMap x)
    have hc : c (inl ((closedRow l).slotMap x)) = C.slot x := by
      rw [← hjd]
      refine (hdart j d).1.trans ((hC j d).symm.trans (congrArg C.slot ?_))
      exact (congrArg (closedRow l).slotMap.symm hjd).trans
        ((closedRow l).slotMap.symm_apply_apply x)
    refine (hR.turn (inl ((closedRow l).slotMap x))).trans 
      (congrArg₂ (· * ·) (congrArg R (hprev x)).symm hc)
  · show R (inl ((closedRow l).slotMap ((closedRow l).toUnoriented.edge x))) = _
    rw [show (closedRow l).slotMap ((closedRow l).toUnoriented.edge x) = _ from
      (closedRow l).slotMap_edge_toUnoriented x]
    have h := detach_detach_inl (rowTangle l) (e₁ := endNW) (e₁' := endNE) (e₂ := endSW)
      (e₂' := endSE) (by decide) ((closedRow l).slotMap x)
    refine (congrArg R h).symm.trans ?_
    refine (apply_detach_shift (a := inr endSW) (b := inr endSE) (Q := fun y => R (prevPoint y))
      (detach_detach (rowTangle l).edge_edge _ _)
      (apply_detach_shift (a := inr endNW) (b := inr endNE) (rowTangle l).edge_edge hR.edge rfl ?_)
      ?_ rfl _).trans ?_
    · exact r₂.trans (hwrap.trans r₄.symm)
    · exact r₄.trans (hwrap.symm.trans r₂.symm)
    · exact congrArg R (hprev x).symm
  · exact (congrArg (fun y => R (inl y))
      ((closedRow l).slotMap.apply_symm_apply _)).trans (hdart j d).2

/-- A dart of a tangle of a row keeps its place at the crossing. -/
theorem rowDart_eq : ∀ (l : List (List ℤ)) (j : Fin l.length)
    (k : Fin (rationalTangle l[j]).numCrossings) (i : ZMod 4),
    rowDart l j (k, i) = ((rowDart l j (k, 0)).1, i)
  | _ :: _, ⟨0, _⟩, _, _ => rfl
  | a :: l, ⟨j + 1, h⟩, k, i => by
    have := rowDart_eq l ⟨j, Nat.lt_of_succ_lt_succ h⟩ k i
    exact congrArg (fun d => (Fin.natAdd (rationalTangle a).numCrossings d.1, d.2)) this

/-- A sum over the crossings of a row is the sum over its tangles of the sums over theirs. -/
theorem sum_crossings_rowTangle {A : Type*} [AddCommMonoid A] : ∀ (l : List (List ℤ))
    (F : Fin (rowTangle l).numCrossings → A),
    ∑ k, F k = ∑ j : Fin l.length,
      ∑ k : Fin (rationalTangle l[j]).numCrossings, F (rowDart l j (k, 0)).1
  | [], F => by
    have : IsEmpty (Fin (rowTangle []).numCrossings) := ⟨fun k => k.elim0⟩
    simp
  | a :: l, F => by
    refine (Fin.sum_univ_add (a := (rationalTangle a).numCrossings)
      (b := (rowTangle l).numCrossings) F).trans ?_
    rw [sum_crossings_rowTangle l]
    exact (Fin.sum_univ_succ (fun j : Fin (l.length + 1) =>
      ∑ k : Fin (rationalTangle (a :: l)[j]).numCrossings, F (rowDart (a :: l) j (k, 0)).1)).symm

end Diagram

end
