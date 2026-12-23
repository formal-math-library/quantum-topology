/-
Words in which every component is seen to pass a crossing.
-/
import Canon.Other.Proofs.Knot.Tangle.UnorientedSliced
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Traced

/-!
# Minima that reach crossings

If from every minimum of a word one of the two strands climbs to a crossing, then on a link along
which the word is traced every point of a traced line lies on a component with a double point.

## Main definitions

* `Canon.UnorientedWord.Reaches`, `Canon.UnorientedWord.CupsReachCrossings`

## Main results

* `Canon.SlicedTangle.Traced.hasDoublePoint`
-/

noncomputable section

namespace Canon

namespace UnorientedWord

/-- The strand at the place `p` below a word climbs to a crossing of the word before it meets a
maximum. -/
def Reaches : List UnorientedSlice → ℕ → Bool
  | [], _ => false
  | ⟨l, .crossing _, _⟩ :: w, p => p == l || p == l + 1 || Reaches w p
  | ⟨l, .cup, _⟩ :: w, p => Reaches w (if p < l then p else p + 2)
  | ⟨l, .cap, _⟩ :: w, p =>
    if p < l then Reaches w p else if l + 2 ≤ p then Reaches w (p - 2) else false

/-- At every minimum of a word one of the two strands climbs to a crossing. -/
def CupsReachCrossings (w : List UnorientedSlice) : Prop :=
  ∀ v l r u, w = v ++ ⟨l, .cup, r⟩ :: u → Reaches u l = true ∨ Reaches u (l + 1) = true

end UnorientedWord

namespace Link

variable (L : Link)

/-- Every component through the point has a double point. -/
def HasDoublePoint (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ i u, L.curve i u = p → ∃ v, L.IsDoublePoint (i, v)

variable {L}

theorem DirLeads.hasDoublePoint_iff {d : Bool} {p q : EuclideanSpace ℝ (Fin 3)}
    (h : L.DirLeads d p q) : L.HasDoublePoint p ↔ L.HasDoublePoint q := by
  have key : ∀ {p q}, L.Leads p q → (L.HasDoublePoint p ↔ L.HasDoublePoint q) := by
    rintro p q ⟨i, s, t, -, hs, ht, -⟩
    constructor <;> intro hp j u hu
    · obtain ⟨rfl, -⟩ := L.eq_imp _ _ _ _ (hu.trans ht.symm)
      exact hp _ _ hs
    · obtain ⟨rfl, -⟩ := L.eq_imp _ _ _ _ (hu.trans hs.symm)
      exact hp _ _ ht
  cases d
  · exact (key h).symm
  · exact key h

theorem Moves.hasDoublePoint_iff {d : Bool} {p q : EuclideanSpace ℝ (Fin 3)}
    (h : L.Moves d p q) : L.HasDoublePoint p ↔ L.HasDoublePoint q := by
  rcases h with rfl | h
  · exact Iff.rfl
  · exact h.hasDoublePoint_iff

end Link

namespace SlicedTangle

open UnorientedWord

variable {L : Link} {κ : Type*}

/-- The points at a crossing are double points. -/
theorem hasDoublePoint_of_groundPoint_eq {p q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ L.image)
    (hne : p ≠ q) (h : groundPoint p = groundPoint q) : L.HasDoublePoint p := by
  intro i u hu
  obtain ⟨j, w, hw⟩ := Set.mem_iUnion.1 hq
  refine ⟨u, L.isDoublePoint_of_eq (q := (j, w)) ?_ fun ⟨hi, k, hk⟩ => hne ?_⟩
  · rw [← L.groundPoint_curve, ← L.groundPoint_curve]
    show groundPoint (L.curve j w) = groundPoint (L.curve i u)
    rw [hw, hu, h]
  · subst hi
    change u = w + k at hk
    rw [← hu, ← hw, hk, L.curve_add_int]

theorem image_of_dirLeads {d : Bool} {p q : EuclideanSpace ℝ (Fin 3)} (h : L.DirLeads d p q) :
    p ∈ L.image ∧ q ∈ L.image := by
  cases d <;> obtain ⟨i, s, t, -, hs, ht, -⟩ := h <;>
    first
      | exact ⟨Set.mem_iUnion.2 ⟨i, s, hs⟩, Set.mem_iUnion.2 ⟨i, t, ht⟩⟩
      | exact ⟨Set.mem_iUnion.2 ⟨i, t, ht⟩, Set.mem_iUnion.2 ⟨i, s, hs⟩⟩

/-- The four ends of a traced crossing lie on components with double points. -/
theorem TracedGenerator.hasDoublePoint_crossing {a b : TangleEnd κ} {o : Bool}
    {P Q : List (EuclideanSpace ℝ (Fin 3))}
    {X : List (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    (h : TracedGenerator L (.crossing a b o) P Q X) :
    ∀ p ∈ P ++ Q, L.HasDoublePoint p := by
  obtain ⟨pa, pb, qa, qb, xa, xb, rfl, rfl, -, ⟨ha, ha'⟩, ⟨hb, hb'⟩, hg, hz, -⟩ := h
  have hne : xa ≠ xb := fun e => by
    subst e
    split_ifs at hz <;> exact lt_irrefl _ hz
  have hxa := hasDoublePoint_of_groundPoint_eq (image_of_dirLeads hb).2 hne hg
  have hxb := hasDoublePoint_of_groundPoint_eq (image_of_dirLeads ha).2 hne.symm hg.symm
  intro p hp
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  exacts [ha.hasDoublePoint_iff.2 hxa, hb.hasDoublePoint_iff.2 hxb,
    hb'.hasDoublePoint_iff.1 hxb, ha'.hasDoublePoint_iff.1 hxa]

theorem TracedStrands.hasDoublePoint_iff {l : List (TangleEnd κ)}
    {P Q : List (EuclideanSpace ℝ (Fin 3))} (h : TracedStrands L l P Q) :
    (∀ p ∈ P, L.HasDoublePoint p) ↔ ∀ q ∈ Q, L.HasDoublePoint q := by
  induction h with
  | nil => exact Iff.rfl
  | cons hm _ ih => simp only [List.forall_mem_cons, hm.hasDoublePoint_iff, ih]

/-- A strand that climbs to a crossing lies on a component with a double point. -/
theorem Traced.hasDoublePoint_of_reaches {w : List (Slice Unit (NoCoupon Unit))}
    {P R : List (EuclideanSpace ℝ (Fin 3))}
    {X : List (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))} (h : Traced L w P R X) :
    ∀ p (hp : p < P.length), Reaches (w.map (·.forgetDirections)) p = true →
      L.HasDoublePoint P[p] := by
  induction h with
  | nil => simp [Reaches]
  | @cons x w P Q R X Y hx _ ih =>
    intro p hp hr
    obtain ⟨l, g, r⟩ := x
    obtain ⟨-, Pl, Pm, Pr, Ql, Qm, Qr, rfl, rfl, hl, hr', hg⟩ := hx
    obtain ⟨hPl, hQl⟩ := hl.length
    obtain ⟨hPr, hQr⟩ := hr'.length
    change Pl.length = l.length at hPl
    change Ql.length = l.length at hQl
    change Pr.length = r.length at hPr
    change Qr.length = r.length at hQr
    have left : ∀ (hlt : p < l.length), (L.HasDoublePoint (Pl ++ (Pm ++ Pr))[p] ↔
        L.HasDoublePoint ((Ql ++ (Qm ++ Qr))[p]'(by simp; omega))) := fun hlt => by
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      exact (hl.getElem p hlt (by omega) (by omega)).hasDoublePoint_iff
    have right : ∀ (c d : ℕ) (_ : Pm.length = c) (_ : Qm.length = d) (hge : l.length + c ≤ p),
        (L.HasDoublePoint (Pl ++ (Pm ++ Pr))[p] ↔ L.HasDoublePoint
          ((Ql ++ (Qm ++ Qr))[p - c + d]'(by have := hp; simp at this ⊢; omega))) :=
        fun c d hc hd hge => by
      subst hc hd
      simp only [List.length_append] at hp
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
        List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have e : p - Pm.length + Qm.length - Ql.length - Qm.length = p - Pl.length - Pm.length := by
        omega
      simp only [e]
      exact (hr'.getElem _ (show _ < r.length by omega) (by omega) (by omega)).hasDoublePoint_iff
    cases g with
    | coupon box => exact box.elim
    | crossing a b o =>
      have hX := TracedGenerator.hasDoublePoint_crossing hg
      by_cases hmid : p = l.length ∨ p = l.length + 1
      · obtain ⟨pa, pb, qa, qb, xa, xb, rfl, -⟩ := hg
        refine hX _ (List.mem_append_left _ ?_)
        rw [List.getElem_append_right (by omega)]
        rcases hmid with rfl | rfl
        · simp [hPl]
        · simp [hPl]
      · have hr₂ : Reaches (w.map (·.forgetDirections)) p = true := by
          simpa [Slice.forgetDirections, Generator.forgetDirections, Reaches, not_or.1 hmid]
            using hr
        obtain ⟨pa, pb, qa, qb, xa, xb, rfl, rfl, -⟩ := hg
        by_cases hlt : p < l.length
        · exact (left hlt).2 (ih p (by simp; omega) hr₂)
        · exact (right 2 2 rfl rfl (by omega)).2 <| by
            simp only [show p - 2 + 2 = p by omega]
            exact ih p (by simp at hp ⊢; omega) hr₂
    | cup a =>
      obtain ⟨qa, qb, rfl, rfl, -⟩ := hg
      have hr₂ : Reaches (w.map (·.forgetDirections))
          (if p < l.length then p else p + 2) = true := by
        simpa [Slice.forgetDirections, Generator.forgetDirections, Reaches] using hr
      by_cases hlt : p < l.length
      · rw [if_pos hlt] at hr₂
        exact (left hlt).2 (ih p (by simp; omega) hr₂)
      · rw [if_neg hlt] at hr₂
        exact (right 0 2 rfl rfl (by omega)).2 (ih (p + 2) (by simp at hp ⊢; omega) hr₂)
    | cap a =>
      obtain ⟨pa, pb, rfl, rfl, -⟩ := hg
      have hr₂ : (if p < l.length then Reaches (w.map (·.forgetDirections)) p else
          if l.length + 2 ≤ p then Reaches (w.map (·.forgetDirections)) (p - 2) else false) =
            true := by
        simpa [Slice.forgetDirections, Generator.forgetDirections, Reaches] using hr
      by_cases hlt : p < l.length
      · rw [if_pos hlt] at hr₂
        exact (left hlt).2 (ih p (by simp; omega) hr₂)
      · rw [if_neg hlt] at hr₂
        by_cases hge : l.length + 2 ≤ p
        · rw [if_pos hge] at hr₂
          exact (right 2 0 rfl rfl hge).2 (ih (p - 2) (by simp at hp ⊢; omega) hr₂)
        · simp [hge] at hr₂

/-- **Every traced point passes a crossing.** If a word from the empty line has this property of
its minima, the points traced on a line above a first part of it lie on components with double
points. -/
theorem Traced.hasDoublePoint {v u : List (Slice Unit (NoCoupon Unit))}
    {P Q R : List (EuclideanSpace ℝ (Fin 3))}
    {X Y : List (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    (h : Traced L v P Q X) (h' : Traced L u Q R Y) (hP : ∀ p ∈ P, L.HasDoublePoint p)
    (hw : CupsReachCrossings ((v ++ u).map (·.forgetDirections))) :
    ∀ q ∈ Q, L.HasDoublePoint q := by
  induction h generalizing R Y with
  | nil => exact hP
  | @cons x w P Q' Q X X' hx hrest ih =>
    refine ih h' ?_ fun v' l r u' e => hw (x.forgetDirections :: v') l r u' (by simp [← e])
    have hfuture := hrest.append h'
    obtain ⟨l, g, r⟩ := x
    obtain ⟨-, Pl, Pm, Pr, Ql, Qm, Qr, rfl, rfl, hl, hr, hg⟩ := hx
    simp only [List.mem_append] at hP
    intro q hq
    simp only [List.mem_append] at hq
    rcases hq with hq | hq | hq
    · exact hl.hasDoublePoint_iff.1 (fun p hp => hP p (.inl hp)) q hq
    · cases g with
      | coupon box => exact box.elim
      | crossing a b o =>
        exact TracedGenerator.hasDoublePoint_crossing hg q (List.mem_append_right _ hq)
      | cap a =>
        obtain ⟨pa, pb, -, rfl, -⟩ := hg
        simp at hq
      | cup a =>
        obtain ⟨qa, qb, rfl, rfl, -, -, hlead⟩ := hg
        have hQl : Ql.length = l.length := hl.length.2
        have hone : L.HasDoublePoint qa ∨ L.HasDoublePoint qb := by
          refine (hw [] l.length r.length ((w ++ u).map (·.forgetDirections)) rfl).imp
            (fun h => ?_) fun h => ?_
          · have := hfuture.hasDoublePoint_of_reaches l.length (by simp; omega) h
            rw [List.getElem_append_right (by omega)] at this
            simpa [hQl] using this
          · have := hfuture.hasDoublePoint_of_reaches (l.length + 1) (by simp; omega) h
            rw [List.getElem_append_right (by omega)] at this
            simpa [hQl] using this
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact hone.elim _root_.id hlead.hasDoublePoint_iff.1
        · exact hone.elim hlead.hasDoublePoint_iff.2 _root_.id
    · exact hr.hasDoublePoint_iff.1 (fun p hp => hP p (.inr (.inr hp))) q hq

end SlicedTangle

end Canon

end
