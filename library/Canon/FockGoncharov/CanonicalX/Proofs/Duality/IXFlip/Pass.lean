import Canon.FockGoncharov.CanonicalX
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Turns
import Mathlib.Tactic.Linarith

/-!
# Leaves of an integral `X`-point near a flipped edge

For an edge `k` that is not a loop and an `X`-point, the pieces of leaves that run along edges
other than `k` correspond to those of the point in the flipped chart: the position on an oriented
edge is shifted by an amount that depends only on the end at which the edge arrives. The shift
commutes with the change of direction and with the passage to the next piece off `k`, the paths
of a leaf between two such pieces before and after the flip are of the kinds listed in `Pass`,
and a path without a turn to the right (or to the left) corresponds to one of the same kind.
-/

namespace ConjectureProofs.FGDuality.IXFlip

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*}

variable [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)

omit [DecidableEq E] in
/-- The six ends at the two vertices of an edge that is not a loop are pairwise different. -/
theorem ends_ne {u : E × Bool} (hu : u.1 = k) (h : ¬ Γ.IsLoop k) :
    (Γ.rot u ≠ Γ.rot (Γ.rot u) ∧ Γ.rot u ≠ Γ.rot (otherEnd u) ∧
      Γ.rot u ≠ Γ.rot (Γ.rot (otherEnd u)) ∧
      Γ.rot (Γ.rot u) ≠ Γ.rot (otherEnd u) ∧
      Γ.rot (Γ.rot u) ≠ Γ.rot (Γ.rot (otherEnd u)) ∧
      Γ.rot (otherEnd u) ≠ Γ.rot (Γ.rot (otherEnd u))) ∧
    (Γ.rot u).1 ≠ k ∧ (Γ.rot (Γ.rot u)).1 ≠ k ∧ (Γ.rot (otherEnd u)).1 ≠ k ∧
      (Γ.rot (Γ.rot (otherEnd u))).1 ≠ k := by
  obtain ⟨e, b⟩ := u
  obtain rfl : e = k := hu
  have key : ∀ c : Bool, Γ.rot (e, c) ≠ (e, !c) := by
    intro c
    cases c
    · exact fun h' => h (Or.inl h')
    · exact fun h' => h (Or.inr h')
  have ho : otherEnd (e, b) = (e, !b) := rfl
  have h1 := key b
  have h2 := key (!b)
  rw [Bool.not_not] at h2
  have h3 : Γ.rot (Γ.rot (e, b)) ≠ (e, !b) := fun h' =>
    h2 ((congrArg Γ.rot h').symm.trans (Γ.rot_rot_rot _))
  have h4 : Γ.rot (Γ.rot (e, !b)) ≠ (e, b) := fun h' =>
    h1 ((congrArg Γ.rot h').symm.trans (Γ.rot_rot_rot _))
  have hbb : (e, b) ≠ (e, !b) := by simp
  rw [ho]
  have hfst : ∀ d : E × Bool, d ≠ (e, b) → d ≠ (e, !b) → d.1 ≠ e := by
    intro d hd1 hd2
    cases b
    · exact fst_ne_of_ne _ _ hd1 hd2
    · exact fst_ne_of_ne _ _ hd2 hd1
  exact ⟨⟨(Γ.rot_ne _).symm, fun h' => hbb (Γ.rot.injective h'),
    fun h' => h2 (Γ.rot.injective h').symm,
    fun h' => h1 (Γ.rot.injective h'), fun h' => hbb (Γ.rot.injective (Γ.rot.injective h')),
    (Γ.rot_ne _).symm⟩, hfst _ (Γ.rot_ne _) h1, hfst _ (rot_rot_ne Γ _) h3,
    hfst _ h2 (Γ.rot_ne _), hfst _ h4 (rot_rot_ne Γ _)⟩

/-- The end `y` is one of the four ends that exchange their vertices in the flip at `k`. -/
def IsAtFlip (y : E × Bool) : Prop :=
  y = Γ.rot (k, false) ∨ y = Γ.rot (k, true) ∨ y = Γ.rot (Γ.rot (k, false)) ∨
    y = Γ.rot (Γ.rot (k, true))

/-- An oriented edge other than `k` that arrives at an end which does not exchange its vertex
turns as before the flip, onto edges other than `k`. -/
theorem turns_away {d : E × Bool} (hd : d.1 ≠ k) (hy : ¬ IsAtFlip Γ k (otherEnd d)) :
    (Γ.flip k).left d = Γ.left d ∧ (Γ.flip k).right d = Γ.right d ∧
      (Γ.left d).1 ≠ k ∧ (Γ.right d).1 ≠ k := by
  simp only [IsAtFlip, not_or] at hy
  obtain ⟨yp, yr, yq, ys⟩ := hy
  have hl := rot_left Γ d
  have hkd : ∀ c, otherEnd d ≠ (k, c) := fun c e => hd (congrArg Prod.fst e)
  have l1 : ∀ c, Γ.left d ≠ (k, c) := fun c e => by
    rw [e] at hl
    cases c
    · exact yp hl.symm
    · exact yr hl.symm
  have r1 : ∀ c, Γ.rot (otherEnd d) ≠ (k, c) := fun c e => by
    have h' : otherEnd d = Γ.rot (Γ.rot (k, c)) := by rw [← e, Γ.rot_rot_rot]
    cases c
    · exact yq h'
    · exact ys h'
  obtain hf | hf := em (Γ.IsLoop k)
  · rw [show Γ.flip k = Γ from if_pos hf]
    exact ⟨rfl, rfl, fst_ne_of_ne _ _ (l1 false) (l1 true), fst_ne_of_ne _ _ (r1 false) (r1 true)⟩
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, -⟩ := ends_ne Γ k (u := (k, false)) rfl hf
  have ho : otherEnd (k, false) = (k, true) := rfl
  rw [ho] at hpr hps hqr hqs hrs
  obtain ⟨-, -, -, -, gx⟩ := fourCycle_apply hpq hpr hps hqr hqs hrs
  have gd := gx _ yp yq yr ys
  have gl := gx (Γ.left d) (fun e => yq (by rw [← hl, e]))
    (fun e => hkd false (by rw [← hl, e, Γ.rot_rot_rot])) (fun e => ys (by rw [← hl, e]))
    (fun e => hkd true (by rw [← hl, e, Γ.rot_rot_rot]))
  have gr := gx (Γ.rot (otherEnd d)) (fun e => hkd false (Γ.rot.injective e))
    (fun e => yp (Γ.rot.injective e)) (fun e => hkd true (Γ.rot.injective e))
    (fun e => yr (Γ.rot.injective e))
  rw [show Γ.flip k = _ from if_neg hf]
  generalize Equiv.swap (Γ.rot (k, false)) (Γ.rot (Γ.rot (k, false))) *
    Equiv.swap (Γ.rot (Γ.rot (k, false))) (Γ.rot (k, true)) *
    Equiv.swap (Γ.rot (k, true)) (Γ.rot (Γ.rot (k, true))) = g at gd gl gr ⊢
  have hconj : ∀ x : E × Bool, (Γ.conj g).rot (g x) = g (Γ.rot x) := by
    intro x
    simp [TrivalentRibbonGraph.conj]
  have el := hconj (Γ.left d)
  rw [gl, hl, gd] at el
  have er := hconj (otherEnd d)
  rw [gd, gr] at er
  exact ⟨(Γ.conj g).rot.injective ((rot_left _ d).trans el.symm), er,
    fst_ne_of_ne _ _ (l1 false) (l1 true), fst_ne_of_ne _ _ (r1 false) (r1 true)⟩

/-- The paths before and after the flip at `k` from an oriented edge `d` to an oriented edge `e`,
both off `k`, that correspond to each other. With the ends `u, p, q` and `otherEnd u, r, t` at
the two vertices of `k`, for either end `u` of `k`, `d` arrives at `p` or at `q`, or it arrives
away from the flip. -/
inductive Pass (Γ : TrivalentRibbonGraph E) (k : E) :
    E × Bool → E × Bool → List (E × Bool) → List (E × Bool) → Prop
  | away (d e : E × Bool) (hd : d.1 ≠ k) (hy : ¬ IsAtFlip Γ k (otherEnd d))
      (he : e = Γ.left d ∨ e = Γ.right d) : Pass Γ k d e [d, e] [d, e]
  | pt (u : E × Bool) (hu : u.1 = k) :
      Pass Γ k (otherEnd (Γ.rot u)) (Γ.rot (Γ.rot (otherEnd u)))
        [otherEnd (Γ.rot u), u, Γ.rot (Γ.rot (otherEnd u))]
        [otherEnd (Γ.rot u), Γ.rot (Γ.rot (otherEnd u))]
  | pr (u : E × Bool) (hu : u.1 = k) :
      Pass Γ k (otherEnd (Γ.rot u)) (Γ.rot (otherEnd u))
        [otherEnd (Γ.rot u), u, Γ.rot (otherEnd u)]
        [otherEnd (Γ.rot u), otherEnd u, Γ.rot (otherEnd u)]
  | pq (u : E × Bool) (hu : u.1 = k) :
      Pass Γ k (otherEnd (Γ.rot u)) (Γ.rot (Γ.rot u))
        [otherEnd (Γ.rot u), Γ.rot (Γ.rot u)]
        [otherEnd (Γ.rot u), otherEnd u, Γ.rot (Γ.rot u)]
  | qp (u : E × Bool) (hu : u.1 = k) :
      Pass Γ k (otherEnd (Γ.rot (Γ.rot u))) (Γ.rot u)
        [otherEnd (Γ.rot (Γ.rot u)), Γ.rot u]
        [otherEnd (Γ.rot (Γ.rot u)), u, Γ.rot u]
  | qt (u : E × Bool) (hu : u.1 = k) :
      Pass Γ k (otherEnd (Γ.rot (Γ.rot u))) (Γ.rot (Γ.rot (otherEnd u)))
        [otherEnd (Γ.rot (Γ.rot u)), u, Γ.rot (Γ.rot (otherEnd u))]
        [otherEnd (Γ.rot (Γ.rot u)), u, Γ.rot (Γ.rot (otherEnd u))]
  | qr (u : E × Bool) (hu : u.1 = k) :
      Pass Γ k (otherEnd (Γ.rot (Γ.rot u))) (Γ.rot (otherEnd u))
        [otherEnd (Γ.rot (Γ.rot u)), u, Γ.rot (otherEnd u)]
        [otherEnd (Γ.rot (Γ.rot u)), Γ.rot (otherEnd u)]

/-- The shift of the positions on an oriented edge that arrives at the end `y`, in the change to
the chart flipped at `k`. -/
def endShift (x : E → ℤ) (y : E × Bool) : ℤ :=
  ((if Γ.rot (k, false) = y then max 0 (x k) else 0) +
      (if Γ.rot (k, true) = y then max 0 (x k) else 0)) -
    ((if Γ.rot (Γ.rot (k, false)) = y then max 0 (-x k) else 0) +
      (if Γ.rot (Γ.rot (k, true)) = y then max 0 (-x k) else 0))

/-- The shift at the four ends that exchange their vertices. -/
theorem endShift_at {x : E → ℤ} {u : E × Bool} (hu : u.1 = k) (h : ¬ Γ.IsLoop k) :
    endShift Γ k x (Γ.rot u) = max 0 (x k) ∧
      endShift Γ k x (Γ.rot (Γ.rot u)) = -max 0 (-x k) := by
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, -⟩ := ends_ne Γ k (u := (k, false)) rfl h
  have ho : otherEnd (k, false) = (k, true) := rfl
  rw [ho] at hpr hps hqr hqs hrs
  obtain ⟨e, b⟩ := u
  obtain rfl : e = k := hu
  cases b
  · simp [endShift, hpr.symm, hpq.symm, hps.symm, hpq, hqr.symm, hqs.symm]
  · simp [endShift, hpr, hqr, hrs.symm, hps, hqs, hrs]

/-- The shift vanishes away from the flip. -/
theorem endShift_away {x : E → ℤ} {y : E × Bool} (h : ¬ IsAtFlip Γ k y) :
    endShift Γ k x y = 0 := by
  simp only [IsAtFlip, not_or] at h
  simp [endShift, Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2.1, Ne.symm h.2.2.2]

/-- The tropical flip adds the shifts at the two ends of an edge to its coordinate. -/
theorem tropXFlip_fst {x : E → ℤ} (h : ¬ Γ.IsLoop k) (d : E × Bool) (hd : d.1 ≠ k) :
    tropXFlip Γ k x d.1 = x d.1 + endShift Γ k x d + endShift Γ k x (otherEnd d) := by
  have key : ∀ (y : E × Bool) (c : ℤ), (if y.1 = d.1 then c else 0) =
      (if y = d then c else 0) + if y = otherEnd d then c else 0 := by
    intro y c
    obtain ⟨e, b⟩ := y
    obtain ⟨f, b'⟩ := d
    by_cases hef : e = f
    · subst hef
      cases b <;> cases b' <;> simp [otherEnd]
    · simp [hef, otherEnd]
  simp only [tropXFlip, if_neg h, if_neg hd, endShift, key]
  ring

/-- The tropical flip changes the sign of the coordinate of the flipped edge. -/
theorem tropXFlip_self {x : E → ℤ} (h : ¬ Γ.IsLoop k) (d : E × Bool) (hd : d.1 = k) :
    tropXFlip Γ k x d.1 = -x k := by
  simp [tropXFlip, if_neg h, hd]

variable {Γ} (l : XTropicalPoint Γ)

/-- The point in the chart of the flipped graph. -/
def flipPoint : XTropicalPoint (Γ.flip k) :=
  .ofCoord (tropXFlip Γ k l.coord)

/-- The piece in the flipped chart that corresponds to a piece off `k`. -/
def shiftPiece (s : (E × Bool) × ℤ) : (E × Bool) × ℤ :=
  (s.1, s.2 + endShift Γ k l.coord (otherEnd s.1))

/-- The next piece off the edge `k` on the leaf through a piece. -/
def nextOff (s : (E × Bool) × ℤ) : (E × Bool) × ℤ :=
  if (l.next s).1.1 = k then l.next (l.next s) else l.next s

/-- The oriented edges from a piece to the next piece off `k`. -/
def passDarts (s : (E × Bool) × ℤ) : List (E × Bool) :=
  if (l.next s).1.1 = k then [s.1, (l.next s).1, (l.next (l.next s)).1] else [s.1, (l.next s).1]

/-- The leaf makes only left turns from the piece to the next piece off `k`. -/
def PassLeft (s : (E × Bool) × ℤ) : Prop :=
  s.2 < 0 ∧ ((l.next s).1.1 = k → (l.next s).2 < 0)

/-- The leaf makes only right turns from the piece to the next piece off `k`. -/
def PassRight (s : (E × Bool) × ℤ) : Prop :=
  0 ≤ s.2 ∧ ((l.next s).1.1 = k → 0 ≤ (l.next s).2)

omit [DecidableEq E] in
/-- The piece that follows a piece arriving at the end `y` between the ends `x` and `z`. -/
theorem next_of_rot {Γ : TrivalentRibbonGraph E} [DecidableEq E] (l : XTropicalPoint Γ)
    {x y z : E × Bool} (hx : Γ.rot x = y) (hz : Γ.rot y = z) (j : ℤ) :
    l.next (otherEnd y, j) =
      if j < 0 then (x, j + l.coord x.1) else (z, j + l.coord z.1) := by
  obtain ⟨h1, h2⟩ := turns_of_rot Γ hx hz
  simp only [XTropicalPoint.next, h1, h2]

/-- The shift of pieces commutes with the change of direction. -/
theorem rev_shiftPiece (h : ¬ Γ.IsLoop k) (s : (E × Bool) × ℤ) (hs : s.1.1 ≠ k) :
    (flipPoint k l).rev (shiftPiece k l s) = shiftPiece k l (l.rev s) := by
  have e1 : (flipPoint k l).coord s.1.1 = _ := tropXFlip_fst Γ k h s.1 hs
  simp only [XTropicalPoint.rev, shiftPiece, Prod.mk.injEq, true_and, e1, otherEnd_otherEnd_eq]
  ring

/-- **Leaves before and after a flip.** From a piece off `k` the leaves before and after the flip
come to corresponding pieces off `k`, along corresponding paths, and a path that only turns to
one side corresponds to a path that only turns to this side. -/
theorem pass_shiftPiece (h : ¬ Γ.IsLoop k) (s : (E × Bool) × ℤ) (hs : s.1.1 ≠ k) :
    Pass Γ k s.1 (nextOff k l s).1 (passDarts k l s)
      (passDarts k (flipPoint k l) (shiftPiece k l s))
      ∧ nextOff k (flipPoint k l) (shiftPiece k l s) = shiftPiece k l (nextOff k l s)
      ∧ (PassLeft k (flipPoint k l) (shiftPiece k l s) ↔ PassLeft k l s)
      ∧ (PassRight k (flipPoint k l) (shiftPiece k l s) ↔ PassRight k l s) := by
  obtain ⟨d, j⟩ := s
  have hA : ∀ b : E × Bool, b.1 ≠ k → (flipPoint k l).coord b.1 =
      l.coord b.1 + endShift Γ k l.coord b + endShift Γ k l.coord (otherEnd b) :=
    fun b hb => tropXFlip_fst Γ k h b hb
  by_cases hy : IsAtFlip Γ k (otherEnd d)
  · obtain ⟨u, hu, hc⟩ : ∃ u : E × Bool, u.1 = k ∧
        (otherEnd d = Γ.rot u ∨ otherEnd d = Γ.rot (Γ.rot u)) := by
      rcases hy with e | e | e | e
      exacts [⟨_, rfl, Or.inl e⟩, ⟨_, rfl, Or.inl e⟩, ⟨_, rfl, Or.inr e⟩, ⟨_, rfl, Or.inr e⟩]
    obtain ⟨-, kp, kq, kr, kt⟩ := ends_ne Γ k hu h
    obtain ⟨⟨f1, f2, f3⟩, f4, f5, f6⟩ := flip_vertices Γ k hu h
    have hv : (otherEnd u).1 = k := hu
    obtain ⟨sp, sq⟩ := endShift_at (x := l.coord) Γ k hu h
    obtain ⟨sr, st⟩ := endShift_at (x := l.coord) Γ k hv h
    have xu : l.coord u.1 = l.coord k := by rw [hu]
    have xu' : (flipPoint k l).coord u.1 = -l.coord k := tropXFlip_self Γ k h u hu
    have xv : l.coord (otherEnd u).1 = l.coord k := by rw [hv]
    have xv' : (flipPoint k l).coord (otherEnd u).1 = -l.coord k := tropXFlip_self Γ k h _ hv
    have ap := hA _ kp
    have aq := hA _ kq
    have ar := hA _ kr
    have at' := hA _ kt
    have nu : ∀ i, l.next (u, i) = if i < 0
        then (Γ.rot (Γ.rot (otherEnd u)), i + l.coord (Γ.rot (Γ.rot (otherEnd u))).1)
        else (Γ.rot (otherEnd u), i + l.coord (Γ.rot (otherEnd u)).1) := by
      intro i
      have e := next_of_rot l (Γ.rot_rot_rot (otherEnd u)) (rfl : Γ.rot (otherEnd u) = _) i
      rwa [otherEnd_otherEnd_eq] at e
    have nu' : ∀ i, (flipPoint k l).next (u, i) = if i < 0
        then (Γ.rot u, i + (flipPoint k l).coord (Γ.rot u).1)
        else (Γ.rot (Γ.rot (otherEnd u)),
          i + (flipPoint k l).coord (Γ.rot (Γ.rot (otherEnd u))).1) := by
      intro i
      have e := next_of_rot (flipPoint k l) f6 f4 i
      rwa [otherEnd_otherEnd_eq] at e
    have nv' : ∀ i, (flipPoint k l).next (otherEnd u, i) = if i < 0
        then (Γ.rot (otherEnd u), i + (flipPoint k l).coord (Γ.rot (otherEnd u)).1)
        else (Γ.rot (Γ.rot u), i + (flipPoint k l).coord (Γ.rot (Γ.rot u)).1) := by
      intro i
      exact next_of_rot (flipPoint k l) f3 f1 i
    rcases hc with hc | hc
    · obtain rfl : d = otherEnd (Γ.rot u) := by rw [← hc, otherEnd_otherEnd_eq]
      have n1 := next_of_rot l (rfl : Γ.rot u = _) (rfl : Γ.rot (Γ.rot u) = _) j
      have n1' := next_of_rot (flipPoint k l) f5 f6 (j + max 0 (l.coord k))
      simp only [nextOff, passDarts, PassLeft, PassRight, shiftPiece, otherEnd_otherEnd_eq, sp]
      by_cases c1 : j < 0
      · rw [if_pos c1, xu] at n1
        by_cases c2 : j + l.coord k < 0
        · rw [if_pos (by omega)] at n1'
          simp only [n1, n1', ↓reduceIte, nu, if_pos c2, hu, kt]
          refine ⟨.pt u hu, ?_, ?_, ?_⟩
          · simp only [Prod.mk.injEq, true_and, at', st]; omega
          · constructor <;> intro _ <;> simp <;> omega
          · constructor <;> intro H <;> simp at H <;> omega
        · rw [if_neg (by omega), xv'] at n1'
          simp only [n1, n1', ↓reduceIte, nu, if_neg c2, nv', hu, hv,
            if_pos (show j + max 0 (l.coord k) + -l.coord k < 0 by omega)]
          refine ⟨.pr u hu, ?_, ?_, ?_⟩
          · simp only [Prod.mk.injEq, true_and, ar, sr]; omega
          · constructor <;> intro H <;> simp at H ⊢ <;> omega
          · constructor <;> intro H <;> simp at H <;> omega
      · rw [if_neg c1] at n1
        rw [if_neg (by omega), xv'] at n1'
        simp only [n1, n1', ↓reduceIte, nv', hv, kq,
          if_neg (show ¬ j + max 0 (l.coord k) + -l.coord k < 0 by omega)]
        refine ⟨.pq u hu, ?_, ?_, ?_⟩
        · simp only [Prod.mk.injEq, true_and, aq, sq]; omega
        · constructor <;> intro H <;> simp at H ⊢ <;> omega
        · constructor <;> intro H <;> simp at H ⊢ <;> omega
    · obtain rfl : d = otherEnd (Γ.rot (Γ.rot u)) := by rw [← hc, otherEnd_otherEnd_eq]
      have n1 := next_of_rot l (rfl : Γ.rot (Γ.rot u) = _) (Γ.rot_rot_rot u) j
      have n1' := next_of_rot (flipPoint k l) f1 f2 (j + -max 0 (-l.coord k))
      simp only [nextOff, passDarts, PassLeft, PassRight, shiftPiece, otherEnd_otherEnd_eq, sq]
      by_cases c1 : j < 0
      · rw [if_pos c1] at n1
        rw [if_pos (by omega), xu'] at n1'
        simp only [n1, n1', ↓reduceIte, nu', hu, kp,
          if_pos (show j + -max 0 (-l.coord k) + -l.coord k < 0 by omega)]
        refine ⟨.qp u hu, ?_, ?_, ?_⟩
        · simp only [Prod.mk.injEq, true_and, ap, sp]; omega
        · constructor <;> intro H <;> simp at H ⊢ <;> omega
        · constructor <;> intro H <;> simp at H ⊢ <;> omega
      · rw [if_neg c1, xu] at n1
        by_cases c2 : j + l.coord k < 0
        · rw [if_pos (by omega), xu'] at n1'
          simp only [n1, n1', ↓reduceIte, nu, if_pos c2, nu', hu,
            if_neg (show ¬ j + -max 0 (-l.coord k) + -l.coord k < 0 by omega)]
          refine ⟨.qt u hu, ?_, ?_, ?_⟩
          · simp only [Prod.mk.injEq, true_and, at', st]; omega
          · constructor <;> intro H <;> simp at H ⊢ <;> omega
          · constructor <;> intro H <;> simp at H ⊢ <;> omega
        · rw [if_neg (by omega)] at n1'
          simp only [n1, n1', ↓reduceIte, nu, if_neg c2, hu, kr]
          refine ⟨.qr u hu, ?_, ?_, ?_⟩
          · simp only [Prod.mk.injEq, true_and, ar, sr]; omega
          · constructor <;> intro H <;> simp at H ⊢ <;> omega
          · constructor <;> intro H <;> simp at H ⊢ <;> omega
  · obtain ⟨hl, hr, kl, kr⟩ := turns_away Γ k hs hy
    have s0 := endShift_away (x := l.coord) Γ k hy
    have al := hA _ kl
    have ar := hA _ kr
    simp only [nextOff, passDarts, PassLeft, PassRight, shiftPiece, s0, add_zero,
      XTropicalPoint.next, hl, hr]
    have tl : endShift Γ k l.coord (Γ.left d) = 0 := by
      refine endShift_away Γ k fun hb => ?_
      obtain ⟨u, hu, hc⟩ : ∃ u : E × Bool, u.1 = k ∧
          (Γ.left d = Γ.rot u ∨ Γ.left d = Γ.rot (Γ.rot u)) := by
        rcases hb with e | e | e | e
        exacts [⟨_, rfl, Or.inl e⟩, ⟨_, rfl, Or.inl e⟩, ⟨_, rfl, Or.inr e⟩, ⟨_, rfl, Or.inr e⟩]
      have hl' := rot_left Γ d
      rcases hc with e | e
      · apply hy
        rw [← hl', e]
        obtain ⟨e', b⟩ := u
        obtain rfl : e' = k := hu
        cases b <;> simp [IsAtFlip]
      · rw [e, Γ.rot_rot_rot] at hl'
        exact hs ((congrArg Prod.fst hl').symm.trans hu)
    have tr : endShift Γ k l.coord (Γ.right d) = 0 := by
      refine endShift_away Γ k fun hb => ?_
      obtain ⟨u, hu, hc⟩ : ∃ u : E × Bool, u.1 = k ∧
          (Γ.right d = Γ.rot u ∨ Γ.right d = Γ.rot (Γ.rot u)) := by
        rcases hb with e | e | e | e
        exacts [⟨_, rfl, Or.inl e⟩, ⟨_, rfl, Or.inl e⟩, ⟨_, rfl, Or.inr e⟩, ⟨_, rfl, Or.inr e⟩]
      rcases hc with e | e
      · exact hs ((congrArg Prod.fst (Γ.rot.injective e)).trans hu)
      · apply hy
        rw [Γ.rot.injective e]
        obtain ⟨e', b⟩ := u
        obtain rfl : e' = k := hu
        cases b <;> simp [IsAtFlip]
    by_cases c : j < 0
    · simp only [if_pos c, kl, ↓reduceIte, Prod.mk.injEq, true_and, al, tl]
      exact ⟨.away d _ hs hy (Or.inl rfl), by omega, by simp, by simp⟩
    · simp only [if_neg c, kr, ↓reduceIte, Prod.mk.injEq, true_and, ar, tr]
      exact ⟨.away d _ hs hy (Or.inr rfl), by omega, by simp, by simp⟩

end ConjectureProofs.FGDuality.IXFlip
