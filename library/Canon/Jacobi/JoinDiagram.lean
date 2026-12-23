import Canon.Jacobi.StackDiagram
import Canon.Jacobi.TangleSpace

/-!
# Joining the pieces of a skeleton

A skeleton is cut into pieces, or made by joining pieces end to end: every component is given with
the list of its pieces, in the order in which they follow each other along its orientation. A
Jacobi diagram on the pieces is then a Jacobi diagram on the skeleton. Two diagrams on two
skeletons, placed side by side, form a diagram on the disjoint union of the skeletons.
-/

namespace Jacobi

variable {S T S₁ S₂ : Type}

/-- The lists `c s` cut a skeleton with components `s : S` into the pieces `t : T`: the list of a
component has no repetition, the lists of two components have no piece in common, and every piece
lies in the list of some component. -/
def IsCutting (c : S → List T) : Prop :=
  (∀ s, (c s).Nodup) ∧ (∀ s s', s ≠ s' → (c s).Disjoint (c s')) ∧ ∀ t, ∃ s, t ∈ c s

theorem IsCutting.nodup {c : S → List T} (hc : IsCutting c) (s : S) : (c s).Nodup :=
  hc.1 s

theorem IsCutting.disjoint {c : S → List T} (hc : IsCutting c) (s s' : S) (h : s ≠ s') :
    (c s).Disjoint (c s') :=
  hc.2.1 s s' h

theorem IsCutting.cover {c : S → List T} (hc : IsCutting c) (t : T) : ∃ s, t ∈ c s :=
  hc.2.2 t

/-- The lists `c s` cut a skeleton with components of the kinds `κ` into pieces of the kinds `κT`
so that diagrams on the pieces give diagrams on the skeleton: a component is either a single
piece that is a circle, and then a circle, or it is made of intervals, and then an interval or a
circle. -/
def IsJoining (κT : T → SiteKind) (κ : S → SiteKind) (c : S → List T) : Prop :=
  IsCutting c ∧
    ∀ s, (∃ t, c s = [t] ∧ κT t = SiteKind.circle ∧ κ s = SiteKind.circle) ∨
      ((∀ t ∈ c s, κT t = SiteKind.interval) ∧
        (κ s = SiteKind.interval ∨ κ s = SiteKind.circle))

theorem IsJoining.toIsCutting {κT : T → SiteKind} {κ : S → SiteKind} {c : S → List T}
    (hc : IsJoining κT κ c) : IsCutting c :=
  hc.1

theorem IsJoining.kind {κT : T → SiteKind} {κ : S → SiteKind} {c : S → List T}
    (hc : IsJoining κT κ c) (s : S) :
    (∃ t, c s = [t] ∧ κT t = SiteKind.circle ∧ κ s = SiteKind.circle) ∨
      ((∀ t ∈ c s, κT t = SiteKind.interval) ∧
        (κ s = SiteKind.interval ∨ κ s = SiteKind.circle)) :=
  hc.2 s

/-- The skeleton with components of the kinds `κ` is a concatenation of the skeletons with
components of the kinds `κ₁` and `κ₂`, the list `c s` naming the pieces of the component `s` in
the order in which they follow each other along `s`: every component of the two skeletons is a
piece of exactly one component; a component is a circle of one of the two skeletons, or it is made
of intervals taken in turn from the one and from the other skeleton, at least one, and an even
number of them if it is a circle. Two pieces that follow each other are glued at a bottom end of
the first skeleton and a top end of the second, which is why they come in turn from the two. -/
def IsConcatenation (κ₁ : S₁ → SiteKind) (κ₂ : S₂ → SiteKind) (κ : S → SiteKind)
    (c : S → List (S₁ ⊕ S₂)) : Prop :=
  IsJoining (Sum.elim κ₁ κ₂) κ c ∧ (∀ s, (c s).IsChain fun p q => p.isLeft ≠ q.isLeft) ∧
    (∀ s, c s ≠ []) ∧
    ∀ s, κ s = SiteKind.circle →
      (∃ p, c s = [p] ∧ Sum.elim κ₁ κ₂ p = SiteKind.circle) ∨ Even (c s).length

theorem IsConcatenation.toIsJoining {κ₁ : S₁ → SiteKind} {κ₂ : S₂ → SiteKind} {κ : S → SiteKind}
    {c : S → List (S₁ ⊕ S₂)} (hc : IsConcatenation κ₁ κ₂ κ c) :
    IsJoining (Sum.elim κ₁ κ₂) κ c :=
  hc.1

theorem IsConcatenation.toIsCutting {κ₁ : S₁ → SiteKind} {κ₂ : S₂ → SiteKind} {κ : S → SiteKind}
    {c : S → List (S₁ ⊕ S₂)} (hc : IsConcatenation κ₁ κ₂ κ c) : IsCutting c :=
  hc.1.1

theorem IsConcatenation.alternate {κ₁ : S₁ → SiteKind} {κ₂ : S₂ → SiteKind} {κ : S → SiteKind}
    {c : S → List (S₁ ⊕ S₂)} (hc : IsConcatenation κ₁ κ₂ κ c) (s : S) :
    (c s).IsChain fun p q => p.isLeft ≠ q.isLeft :=
  hc.2.1 s

theorem IsConcatenation.even {κ₁ : S₁ → SiteKind} {κ₂ : S₂ → SiteKind} {κ : S → SiteKind}
    {c : S → List (S₁ ⊕ S₂)} (hc : IsConcatenation κ₁ κ₂ κ c) (s : S)
    (h : κ s = SiteKind.circle) :
    (∃ p, c s = [p] ∧ Sum.elim κ₁ κ₂ p = SiteKind.circle) ∨ Even (c s).length :=
  hc.2.2.2 s h

/-- The pieces of the disjoint union of two skeletons, seen from the first: each of its components
is one piece, and the components of the second have none. -/
def inlPieces (S₁ S₂ : Type) : S₁ ⊕ S₂ → List S₁ :=
  Sum.elim (fun s => [s]) fun _ => []

/-- The pieces of the disjoint union of two skeletons, seen from the second: each of its
components is one piece, and the components of the first have none. -/
def inrPieces (S₁ S₂ : Type) : S₁ ⊕ S₂ → List S₂ :=
  Sum.elim (fun _ => []) fun s => [s]

theorem isCutting_inlPieces (S₁ S₂ : Type) : IsCutting (inlPieces S₁ S₂) := by
  refine ⟨fun s => ?_, fun s s' h => ?_, fun t => ⟨Sum.inl t, by simp [inlPieces]⟩⟩
  · rcases s with s | s <;> simp [inlPieces]
  · rcases s with s | s <;> rcases s' with s' | s' <;> simp [inlPieces]
    exact fun e => h (congrArg Sum.inl e.symm)

theorem isCutting_inrPieces (S₁ S₂ : Type) : IsCutting (inrPieces S₁ S₂) := by
  refine ⟨fun s => ?_, fun s s' h => ?_, fun t => ⟨Sum.inr t, by simp [inrPieces]⟩⟩
  · rcases s with s | s <;> simp [inrPieces]
  · rcases s with s | s <;> rcases s' with s' | s' <;> simp [inrPieces]
    exact fun e => h (congrArg Sum.inr e.symm)

namespace TangleDiagram

/-- The diagram on the skeleton with components `s : S` that is given by a diagram on its pieces
`t : T`, where `c s` lists the pieces of `s` in the order in which they follow each other along
`s`: the graph is the same, and the legs on `s` are the legs on its first piece, in their order,
followed by the legs on its second piece, and so on. -/
def join (D : TangleDiagram T) (c : S → List T) (hc : IsCutting c) : TangleDiagram S where
  V := D.V
  L := D.L
  graph := D.graph
  legs s := (c s).flatMap D.legs
  legs_nodup s :=
    List.nodup_flatMap.mpr ⟨fun t _ => D.legs_nodup t,
      (hc.nodup s).imp fun h => D.legs_disjoint _ _ h⟩
  legs_disjoint s s' h := by
    intro a ha ha'
    obtain ⟨t, ht, hat⟩ := List.mem_flatMap.mp ha
    obtain ⟨t', ht', hat'⟩ := List.mem_flatMap.mp ha'
    have htt' : t ≠ t' := fun e => hc.disjoint s s' h ht (e ▸ ht')
    exact D.legs_disjoint t t' htt' hat hat'
  legs_cover l := by
    obtain ⟨t, ht⟩ := D.legs_cover l
    obtain ⟨s, hs⟩ := hc.cover t
    exact ⟨s, List.mem_flatMap.mpr ⟨t, hs, ht⟩⟩
  linked_leg := D.linked_leg

/-- The diagram `D` on one skeleton placed beside the diagram `E` on another skeleton: a diagram
on the disjoint union of the two skeletons, whose graph is the disjoint union of the two graphs;
on a component of the first skeleton lie the legs of `D`, in their order, and on a component of
the second the legs of `E`. -/
def beside (D : TangleDiagram S₁) (E : TangleDiagram S₂) : TangleDiagram (S₁ ⊕ S₂) :=
  (D.join (inlPieces S₁ S₂) (isCutting_inlPieces S₁ S₂)).stack
    (E.join (inrPieces S₁ S₂) (isCutting_inrPieces S₁ S₂))

end TangleDiagram

end Jacobi
