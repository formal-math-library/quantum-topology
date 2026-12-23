/-
Partial coverings of a median graph are injective on each component.
-/
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Basic
import Mathlib.Data.List.Lattice

/-!
# Lifts to a halfspace system

A lift system is a set over the vertices of a halfspace system, with a partial lift of each edge,
closed under completing squares. Every lifted path can be straightened, by pushing edges across
squares and cancelling, to one that crosses each hyperplane once. Hence the projection is
injective on each component, and the image of a component contains every geodesic between two of
its points. This is the developing map of the pieces in Agol's gluing.
-/

namespace CubeComplex.HalfspaceSystem

variable {V P : Type*}

/-- A partial lifting of the edges of `X` to a set over its vertices, closed under squares. -/
structure LiftSystem (X : HalfspaceSystem V P) (S : Type*) where
  /-- The vertex under a point. -/
  proj : S → V
  /-- `next s p t`: the edge at `proj s` dual to `p` lifts to an edge from `s` to `t`. -/
  next : S → P → S → Prop
  /-- A lifted edge lies over its edge. -/
  step : ∀ {s p t}, next s p t → X.Step (proj s) p (proj t)
  /-- Lifts are unique. -/
  right_unique : ∀ {s p t t'}, next s p t → next s p t' → t = t'
  /-- Lifted edges can be traversed backwards. -/
  next_symm : ∀ {s p t}, next s p t → next t p s
  /-- Two consecutive lifted edges with crossing hyperplanes lie in a lifted square. -/
  next_square : ∀ {a b c p q}, next a p b → next b q c → X.Crosses p q →
    ∃ d, next a q d ∧ next d p c

namespace LiftSystem

variable {X : HalfspaceSystem V P} {S : Type*} (L : X.LiftSystem S)

/-- The labels `l` lead from `s` to `t` along lifted edges. -/
inductive IsPath : S → List P → S → Prop
  | nil (s : S) : IsPath s [] s
  | cons {r s t : S} {p : P} {l : List P} : L.next r p s → IsPath s l t → IsPath r (p :: l) t

/-- Two points are joined by lifted edges. -/
def Joined (s t : S) : Prop :=
  ∃ l, L.IsPath s l t

variable {L}

theorem IsPath.proj {s t : S} {l : List P} (h : L.IsPath s l t) :
    X.IsPath (L.proj s) l (L.proj t) := by
  induction h with
  | nil => exact HalfspaceSystem.IsPath.nil _
  | cons hs _ ih => exact HalfspaceSystem.IsPath.cons (L.step hs) ih

theorem IsPath.append {r s t : S} {l l' : List P} (h : L.IsPath r l s) (h' : L.IsPath s l' t) :
    L.IsPath r (l ++ l') t := by
  induction h with
  | nil => exact h'
  | cons hs _ ih => exact IsPath.cons hs (ih h')

theorem IsPath.reverse {s t : S} {l : List P} (h : L.IsPath s l t) :
    L.IsPath t l.reverse s := by
  induction h with
  | nil => exact IsPath.nil _
  | cons hs _ ih => simpa using ih.append (IsPath.cons (L.next_symm hs) (IsPath.nil _))

theorem IsPath.split {r t : S} {l l' : List P} (h : L.IsPath r (l ++ l') t) :
    ∃ s, L.IsPath r l s ∧ L.IsPath s l' t := by
  induction l generalizing r with
  | nil => exact ⟨r, IsPath.nil _, h⟩
  | cons p l ih =>
    cases h with
    | cons hs h =>
      obtain ⟨s, h₁, h₂⟩ := ih h
      exact ⟨s, IsPath.cons hs h₁, h₂⟩

theorem IsPath.right_unique {s t t' : S} {l : List P} (h : L.IsPath s l t)
    (h' : L.IsPath s l t') : t = t' := by
  induction h with
  | nil => cases h'; rfl
  | cons hs _ ih =>
    cases h' with
    | cons hs' h' => exact ih (L.right_unique hs hs' ▸ h')

variable (L) in
theorem joined_equivalence : Equivalence L.Joined where
  refl s := ⟨[], IsPath.nil s⟩
  symm := fun ⟨l, hl⟩ => ⟨l.reverse, hl.reverse⟩
  trans := fun ⟨l, hl⟩ ⟨l', hl'⟩ => ⟨l ++ l', hl.append hl'⟩

/-- An edge is pushed along a path whose hyperplanes all cross its own. -/
theorem IsPath.push {a b c : S} {p : P} {m : List P} (hab : L.next a p b) (hm : L.IsPath b m c)
    (hcr : ∀ q ∈ m, X.Crosses p q) : ∃ d, L.IsPath a m d ∧ L.next d p c := by
  induction hm generalizing a with
  | nil => exact ⟨a, IsPath.nil _, hab⟩
  | cons hs _ ih =>
    obtain ⟨e, hae, hec⟩ := L.next_square hab hs (hcr _ List.mem_cons_self)
    obtain ⟨d, hed, hdc⟩ := ih hec fun q hq => hcr q (List.mem_cons_of_mem _ hq)
    exact ⟨d, IsPath.cons hae hed, hdc⟩

/-- An edge at the end of a path is pulled to its front. -/
theorem IsPath.pull {a c d : S} {p : P} {m : List P} (hm : L.IsPath a m c) (hcd : L.next c p d)
    (hcr : ∀ q ∈ m, X.Crosses p q) : ∃ e, L.next a p e ∧ L.IsPath e m d := by
  obtain ⟨e, he, hea⟩ :=
    IsPath.push (L.next_symm hcd) hm.reverse fun q hq => hcr q (List.mem_reverse.1 hq)
  exact ⟨e, L.next_symm hea, by simpa using he.reverse⟩

/-- Every lifted path can be straightened, using some of its hyperplanes only. -/
theorem IsPath.exists_nodup {s t : S} {l : List P} (h : L.IsPath s l t) :
    ∃ l', L.IsPath s l' t ∧ l'.Nodup ∧ l' ⊆ l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    by_cases hnd : l.Nodup
    · exact ⟨l, h, hnd, List.Subset.refl l⟩
    obtain ⟨l₁, p, m, l₂, rfl, hp, hm⟩ := exists_innermost_duplicate hnd
    obtain ⟨a, h₁, h₂⟩ := h.split
    cases h₂ with
    | @cons _ b _ _ _ hab h₂ =>
      obtain ⟨c, h₃, h₄⟩ := h₂.split
      cases h₄ with
      | @cons _ d _ _ _ hcd h₄ =>
        obtain ⟨e, hae, hec⟩ := IsPath.push hab h₃ fun q hq =>
          crosses_of_step_path_step (L.step hab) h₃.proj (L.step hcd) hp hm hq
        obtain rfl : e = d := L.right_unique (L.next_symm hec) hcd
        obtain ⟨l', hl', hnd', hsub⟩ :=
          ih (l₁ ++ (m ++ l₂)).length (by simp at hn ⊢; omega) (h₁.append (hae.append h₄)) rfl
        refine ⟨l', hl', hnd', fun x hx => ?_⟩
        have := hsub hx
        simp only [List.mem_append, List.mem_cons] at this ⊢
        tauto

/-- The projection is injective on each component. -/
theorem Joined.eq_of_proj_eq {s t : S} (h : L.Joined s t) (hproj : L.proj s = L.proj t) :
    s = t := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', hl', hnd, -⟩ := hl.exists_nodup
  cases hl' with
  | nil => rfl
  | cons hs h' =>
    exact absurd (congrArg (X.side _) hproj)
      ((IsPath.cons hs h').proj.side_ne_of_mem hnd List.mem_cons_self)

/-- The lift of a straight path gives a lift of every straight path with the same ends. -/
theorem IsPath.lift_geodesic {s t : S} {l l' : List P} (h : L.IsPath s l t) (hnd : l.Nodup)
    (h' : X.IsPath (L.proj s) l' (L.proj t)) (hnd' : l'.Nodup) : L.IsPath s l' t := by
  induction l' generalizing s l with
  | nil =>
    have hst : L.proj s = L.proj t := by
      generalize L.proj s = a, L.proj t = b at h' ⊢
      cases h'
      rfl
    cases l with
    | nil => exact h
    | cons p l =>
      exact absurd (congrArg (X.side p) hst) (h.proj.side_ne_of_mem hnd List.mem_cons_self)
  | cons p l' ih =>
    cases h' with
    | @cons _ u _ _ _ hsu h' =>
      have hp : p ∈ l := by_contra fun hp =>
        (HalfspaceSystem.IsPath.cons hsu h').side_ne_of_mem hnd' List.mem_cons_self (h.proj.side_eq_of_notMem hp)
      obtain ⟨m, m₂, rfl⟩ := List.append_of_mem hp
      obtain ⟨c, h₁, h₂⟩ := h.split
      obtain ⟨hm, hpm₂, hdisj⟩ := List.nodup_append.1 hnd
      have hpm : p ∉ m := fun hm' => hdisj p hm' p List.mem_cons_self rfl
      cases h₂ with
      | @cons _ d _ _ _ hcd h₂ =>
        obtain ⟨e, hse, hed⟩ := h₁.pull hcd fun q hq =>
          crosses_of_step_path_step hsu.symm h₁.proj (L.step hcd) hpm hm hq
        obtain rfl : L.proj e = u := (L.step hse).right_unique hsu
        refine IsPath.cons hse (ih (hed.append h₂) ?_ h' (List.nodup_cons.1 hnd').2)
        exact List.nodup_append.2 ⟨hm, (List.nodup_cons.1 hpm₂).2,
          fun x hx y hy => hdisj x hx y (List.mem_cons_of_mem _ hy)⟩

/-- The image of a component contains the geodesics between any two of its points. -/
theorem Joined.exists_lift_geodesic {s t : S} (h : L.Joined s t) {l : List P}
    (hl : X.IsPath (L.proj s) l (L.proj t)) (hnd : l.Nodup) : L.IsPath s l t := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨m', hm', hnd', -⟩ := hm.exists_nodup
  exact hm'.lift_geodesic hnd' hl hnd

end LiftSystem

end CubeComplex.HalfspaceSystem
