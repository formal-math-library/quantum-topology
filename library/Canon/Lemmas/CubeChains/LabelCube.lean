/-
Three-dimensional cubes of resolutions on labellings of points: the matching of paths around
the faces satisfies the hexagon relation.
-/
import Canon.Lemmas.CubeChains.LabelFace

/-!
# The hexagon relation for the matching of paths in a cube of resolutions

A three-dimensional cube of resolutions (`CubeChains.Cube3`) has six paths from its initial to
its final vertex, arranged in a hexagon: adjacent paths differ by going around one face.  The
matching `CubeChains.SwapRel` of labellings around a face matches the ways of decorating
adjacent paths with labellings.  This file proves that going once around the hexagon returns
every decorated path to itself (`CubeChains.Cube3.hex`), provided that every edge merges or
splits, that the matching is everywhere defined, and that the three pairs of crossings do not
all form ladybug faces.

The proof singles out a crossing that takes part in every ladybug face and follows the label at
a point of this crossing along the decorated paths: this label tells the two decorations of a
path with given ends apart, and the matching respects it.
-/

universe u v

namespace CubeChains

open KhovanovB.CubeCommutes

section Diagonal

variable {X A0 Aa Ab Aab Aabc : Type*}
variable {f0 : X → A0} {fa : X → Aa} {fb : X → Ab} {fab : X → Aab} {fabc : X → Aabc}
variable {pa qa pb qb pc qc : X} {L₀ x x' y y' L₃ : X → Bool}

/-- Auxiliary case of `CubeChains.diag`: one of the points of the third crossing lies on a
circle through the second crossing. -/
theorem diag_aux (ha : MergeOrSplit f0 fa pa qa) (hb : MergeOrSplit fa fab pb qb)
    (hb0 : MergeOrSplit f0 fb pb qb)
    (e : Edge f0 fa pa qa L₀ x) (e' : Edge f0 fa pa qa L₀ x') (hx : x ≠ x')
    (g : Edge fa fab pb qb x y) (g' : Edge fa fab pb qb x' y')
    {m n : X} (hm : y m ≠ y' m) (hn : y n ≠ y' n) (hmn : fab m ≠ fab n)
    (hcl : ∀ u, y u ≠ y' u → fab u = fab m ∨ fab u = fab n)
    (hon : fa m = fa pb ∨ fa m = fa qb) :
    (f0 m = f0 n ∧ fa m ≠ fa n) ∨ (fb m = fb n ∧ fab m ≠ fab n) := by
  obtain ⟨sa, -, dx⟩ := e.fwd e' ha hx
  have Ra := ha.split sa
  have hoff : ∀ u, fa u ≠ fa pb → fa u ≠ fa qb → y u ≠ y' u → f0 u = f0 pa := by
    intro u h1 h2 h3
    rw [g.off h1 h2, g'.off h1 h2] at h3
    exact (dx u).1 h3
  by_cases sb : fa pb = fa qb
  · -- the second crossing cuts a circle
    have R := hb.split sb
    have hmC : fa m = fa pb := by
      rcases hon with h | h
      · exact h
      · exact h.trans sb.symm
    have hm' : fab m = fab pb ∨ fab m = fab qb := Refines.fine_of_coarse R hmC
    have r := g.2.2.2.1 sb
    have r' := g'.2.2.2.1 sb
    have hxb : x pb ≠ x' pb := by
      intro hxb
      have hboth : y pb ≠ y' pb ∧ y qb ≠ y' qb := by
        have hm1 : y pb ≠ y' pb ∨ y qb ≠ y' qb := by
          rcases hm' with h | h
          · left; rw [← g.resp_right m pb h, ← g'.resp_right m pb h]; exact hm
          · right; rw [← g.resp_right m qb h, ← g'.resp_right m qb h]; exact hm
        revert r r' hm1 hxb
        cases x pb <;> cases x' pb <;> cases y pb <;> cases y qb <;> cases y' pb <;>
          cases y' qb <;> simp
      have h1 := hcl pb hboth.1
      have h2 := hcl qb hboth.2
      have hn' : fab n = fab pb ∨ fab n = fab qb := by
        rcases h1 with a | a <;> rcases h2 with b | b
        · exact absurd (a.trans b.symm) R.1
        · exact Or.inr b.symm
        · exact Or.inl a.symm
        · exact absurd (a.trans b.symm) R.1
      apply hx
      funext u
      by_cases hu : fa u = fa pb
      · rw [g.resp_left u pb hu, g'.resp_left u pb hu]
        exact hxb
      · by_contra hne
        have hu' : fa u ≠ fa qb := fun h => hu (h.trans sb.symm)
        have hyu : y u ≠ y' u := by
          rw [g.off hu hu', g'.off hu hu']
          exact hne
        have hu2 : fab u = fab pb ∨ fab u = fab qb := by
          rcases hcl u hyu with a | a
          · rcases hm' with b | b
            · exact Or.inl (a.trans b)
            · exact Or.inr (a.trans b)
          · rcases hn' with b | b
            · exact Or.inl (a.trans b)
            · exact Or.inr (a.trans b)
        exact hu ((R.coarse_eq_iff u).2 hu2)
    have hm0 : f0 m = f0 pa := (Ra.of_fine_eq hmC).trans ((dx pb).1 hxb)
    have hnC : fa n ≠ fa pb := by
      intro hnC
      have hn' := Refines.fine_of_coarse R hnC
      have hboth : y pb ≠ y' pb ∧ y qb ≠ y' qb := by
        rcases hm' with a | a <;> rcases hn' with b | b
        · exact absurd (a.trans b.symm) hmn
        · refine ⟨?_, ?_⟩
          · rw [← g.resp_right m pb a, ← g'.resp_right m pb a]; exact hm
          · rw [← g.resp_right n qb b, ← g'.resp_right n qb b]; exact hn
        · refine ⟨?_, ?_⟩
          · rw [← g.resp_right n pb b, ← g'.resp_right n pb b]; exact hn
          · rw [← g.resp_right m qb a, ← g'.resp_right m qb a]; exact hm
        · exact absurd (a.trans b.symm) hmn
      revert r r' hboth hxb
      cases x pb <;> cases x' pb <;> cases y pb <;> cases y qb <;> cases y' pb <;>
        cases y' qb <;> simp
    have hn0 : f0 n = f0 pa := hoff n hnC (fun h => hnC (h.trans sb.symm)) hn
    exact Or.inl ⟨hm0.trans hn0.symm, fun h => hnC (h.symm.trans hmC)⟩
  · -- the second crossing joins two circles
    have R := hb.merge sb
    have hm' : fab m = fab pb := (R.coarse_eq_iff m).2 hon
    have hn1 : fa n ≠ fa pb := fun h =>
      hmn (hm'.trans ((R.coarse_eq_iff n).2 (Or.inl h)).symm)
    have hn2 : fa n ≠ fa qb := fun h =>
      hmn (hm'.trans ((R.coarse_eq_iff n).2 (Or.inr h)).symm)
    have hn0 : f0 n = f0 pa := hoff n hn1 hn2 hn
    by_cases hm0 : f0 m = f0 pa
    · refine Or.inl ⟨hm0.trans hn0.symm, fun h => ?_⟩
      rcases hon with h' | h'
      · exact hn1 (h.symm.trans h')
      · exact hn2 (h.symm.trans h')
    · right
      refine ⟨?_, hmn⟩
      have hxm : x m = x' m := by
        by_contra h
        exact hm0 ((dx m).1 h)
      have hym : y m = (x pb || x qb) := g.merge_on R hon
      have hym' : y' m = (x' pb || x' qb) := g'.merge_on R hon
      rcases hon with h' | h'
      · have e1 : x pb = x' pb := by
          rw [← g.resp_left m pb h', ← g'.resp_left m pb h']
          exact hxm
        have e2 : x qb ≠ x' qb := by
          intro e2
          apply hm
          rw [hym, hym', e1, e2]
        have hq0 : f0 qb = f0 pa := (dx qb).1 e2
        have hp0 : f0 m = f0 pb := Ra.of_fine_eq h'
        have hne0 : f0 pb ≠ f0 qb := fun h => hm0 (hp0.trans (h.trans hq0))
        have R0 := hb0.merge hne0
        exact ((R0.coarse_eq_iff m).2 (Or.inl hp0)).trans
          ((R0.coarse_eq_iff n).2 (Or.inr (hn0.trans hq0.symm))).symm
      · have e1 : x qb = x' qb := by
          rw [← g.resp_left m qb h', ← g'.resp_left m qb h']
          exact hxm
        have e2 : x pb ≠ x' pb := by
          intro e2
          apply hm
          rw [hym, hym', e1, e2]
        have hp0 : f0 pb = f0 pa := (dx pb).1 e2
        have hq0 : f0 m = f0 qb := Ra.of_fine_eq h'
        have hne0 : f0 pb ≠ f0 qb := fun h => hm0 (hq0.trans (h.symm.trans hp0))
        have R0 := hb0.merge hne0
        exact ((R0.coarse_eq_iff m).2 (Or.inr hq0)).trans
          ((R0.coarse_eq_iff n).2 (Or.inl (hn0.trans hp0.symm))).symm

/-- Two decorations of a path through three crossings `a`, `b`, `c` with the same ends that
differ at both intermediate vertices: then the third crossing cuts a circle of the initial
smoothing and joins two circles after `a` has been changed, or it does so with `b` changed
beforehand.  In other words `a` and `c` span a ladybug face. -/
theorem diag (ha : MergeOrSplit f0 fa pa qa) (hb : MergeOrSplit fa fab pb qb)
    (hb0 : MergeOrSplit f0 fb pb qb) (hc : MergeOrSplit fab fabc pc qc)
    (e : Edge f0 fa pa qa L₀ x) (e' : Edge f0 fa pa qa L₀ x') (hx : x ≠ x')
    (g : Edge fa fab pb qb x y) (g' : Edge fa fab pb qb x' y')
    (k : Edge fab fabc pc qc y L₃) (k' : Edge fab fabc pc qc y' L₃) (hy : y ≠ y') :
    Ladybug f0 fa pc qc ∨ Ladybug fb fab pc qc := by
  obtain ⟨mc, -, dy⟩ := k.bwd k' hc hy
  have hp := (dy pc).2 (Or.inl rfl)
  have hq := (dy qc).2 (Or.inr rfl)
  by_cases hP : fa pc = fa pb ∨ fa pc = fa qb
  · exact diag_aux ha hb hb0 e e' hx g g' hp hq mc (fun u hu => (dy u).1 hu) hP
  · by_cases hQ : fa qc = fa pb ∨ fa qc = fa qb
    · rcases diag_aux ha hb hb0 e e' hx g g' hq hp (Ne.symm mc)
        (fun u hu => ((dy u).1 hu).symm) hQ with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨a.symm, Ne.symm b⟩
      · exact Or.inr ⟨a.symm, Ne.symm b⟩
    · left
      obtain ⟨-, -, dx⟩ := e.fwd e' ha hx
      have hoff : ∀ u, fa u ≠ fa pb → fa u ≠ fa qb → y u ≠ y' u → f0 u = f0 pa := by
        intro u h1 h2 h3
        rw [g.off h1 h2, g'.off h1 h2] at h3
        exact (dx u).1 h3
      have h1 : f0 pc = f0 pa := hoff pc (fun h => hP (Or.inl h)) (fun h => hP (Or.inr h)) hp
      have h2 : f0 qc = f0 pa := hoff qc (fun h => hQ (Or.inl h)) (fun h => hQ (Or.inr h)) hq
      refine ⟨h1.trans h2.symm, fun h => ?_⟩
      by_cases sb : fa pb = fa qb
      · have R := hb.split sb
        rcases (R.2.2 pc qc).1 h with h' | ⟨h', -⟩
        · exact mc h'
        · exact hP (Or.inl ((R.coarse_eq_iff pc).2 h'))
      · exact mc ((hb.merge sb).of_fine_eq h)

end Diagonal

/-- A cube of resolutions of three crossings: the circles of the eight smoothings, the circle
of each smoothing through each point of a set `X`, and for each crossing two points on its two
strands. -/
structure Cube3 (X : Type u) where
  /-- The circles of the smoothing with the given states of the three crossings. -/
  A : Bool → Bool → Bool → Type v
  /-- The circle through a point. -/
  f : ∀ i j k, X → A i j k
  /-- A point on the first strand of the first crossing. -/
  p₁ : X
  /-- A point on the second strand of the first crossing. -/
  q₁ : X
  /-- A point on the first strand of the second crossing. -/
  p₂ : X
  /-- A point on the second strand of the second crossing. -/
  q₂ : X
  /-- A point on the first strand of the third crossing. -/
  p₃ : X
  /-- A point on the second strand of the third crossing. -/
  q₃ : X

/-- The matching of paths around a face is everywhere defined on the path that changes the
first crossing first. -/
def FaceTotal {X A00 A10 A01 A11 : Type*} (f00 : X → A00) (f10 : X → A10) (f01 : X → A01)
    (f11 : X → A11) (p1 q1 p2 q2 : X) : Prop :=
  ∀ L₀ M L₂ : X → Bool, Edge f00 f10 p1 q1 L₀ M → Edge f10 f11 p2 q2 M L₂ →
    ∃ M', SwapRel f00 f10 f01 f11 p1 q1 p2 q2 L₀ M M' L₂

namespace Cube3

variable {X : Type u} (K : Cube3.{u, v} X)

/-- The same cube with the first two crossings exchanged. -/
def swap12 : Cube3.{u, v} X :=
  ⟨fun i j k => K.A j i k, fun i j k => K.f j i k, K.p₂, K.q₂, K.p₁, K.q₁, K.p₃, K.q₃⟩

/-- The same cube with the last two crossings exchanged. -/
def swap23 : Cube3.{u, v} X :=
  ⟨fun i j k => K.A i k j, fun i j k => K.f i k j, K.p₁, K.q₁, K.p₃, K.q₃, K.p₂, K.q₂⟩

/-- Every edge of the cube merges two circles or cuts one in two. -/
structure IsMS : Prop where
  /-- The edges that change the first crossing. -/
  ms₁ : ∀ j k, MergeOrSplit (K.f false j k) (K.f true j k) K.p₁ K.q₁
  /-- The edges that change the second crossing. -/
  ms₂ : ∀ i k, MergeOrSplit (K.f i false k) (K.f i true k) K.p₂ K.q₂
  /-- The edges that change the third crossing. -/
  ms₃ : ∀ i j, MergeOrSplit (K.f i j false) (K.f i j true) K.p₃ K.q₃

/-- The matching of paths is everywhere defined around every face of the cube. -/
structure IsTotal : Prop where
  /-- Faces of the first two crossings, from the path changing the first one first. -/
  t₁₂ : ∀ k, FaceTotal (K.f false false k) (K.f true false k) (K.f false true k)
    (K.f true true k) K.p₁ K.q₁ K.p₂ K.q₂
  /-- Faces of the first two crossings, from the path changing the second one first. -/
  t₂₁ : ∀ k, FaceTotal (K.f false false k) (K.f false true k) (K.f true false k)
    (K.f true true k) K.p₂ K.q₂ K.p₁ K.q₁
  /-- Faces of the first and third crossings, from the path changing the first one first. -/
  t₁₃ : ∀ j, FaceTotal (K.f false j false) (K.f true j false) (K.f false j true)
    (K.f true j true) K.p₁ K.q₁ K.p₃ K.q₃
  /-- Faces of the first and third crossings, from the path changing the third one first. -/
  t₃₁ : ∀ j, FaceTotal (K.f false j false) (K.f false j true) (K.f true j false)
    (K.f true j true) K.p₃ K.q₃ K.p₁ K.q₁
  /-- Faces of the last two crossings, from the path changing the second one first. -/
  t₂₃ : ∀ i, FaceTotal (K.f i false false) (K.f i true false) (K.f i false true)
    (K.f i true true) K.p₂ K.q₂ K.p₃ K.q₃
  /-- Faces of the last two crossings, from the path changing the third one first. -/
  t₃₂ : ∀ i, FaceTotal (K.f i false false) (K.f i false true) (K.f i true false)
    (K.f i true true) K.p₃ K.q₃ K.p₂ K.q₂

variable {K}

/-- Exchanging the first two crossings preserves the merge-or-split property. -/
theorem IsMS.swap12 (h : K.IsMS) : K.swap12.IsMS :=
  ⟨fun j k => h.ms₂ j k, fun i k => h.ms₁ i k, fun i j => h.ms₃ j i⟩

/-- Exchanging the last two crossings preserves the merge-or-split property. -/
theorem IsMS.swap23 (h : K.IsMS) : K.swap23.IsMS :=
  ⟨fun j k => h.ms₁ k j, fun i k => h.ms₃ i k, fun i j => h.ms₂ i j⟩

/-- Exchanging the first two crossings preserves the totality of the matching. -/
theorem IsTotal.swap12 (h : K.IsTotal) : K.swap12.IsTotal :=
  ⟨h.t₂₁, h.t₁₂, h.t₂₃, h.t₃₂, h.t₁₃, h.t₃₁⟩

/-- Exchanging the last two crossings preserves the totality of the matching. -/
theorem IsTotal.swap23 (h : K.IsTotal) : K.swap23.IsTotal :=
  ⟨h.t₁₃, h.t₃₁, h.t₁₂, h.t₂₁, h.t₃₂, h.t₂₃⟩

variable (K)

/-- The matching around the initial face of the first two crossings: `x` decorates the path
that changes the first crossing first and `x'` the other one. -/
def Sw1 (L₀ x x' y : X → Bool) : Prop :=
  SwapRel (K.f false false false) (K.f true false false) (K.f false true false)
    (K.f true true false) K.p₁ K.q₁ K.p₂ K.q₂ L₀ x x' y

/-- The matching around the face of the last two crossings after the first one has been
changed: `y` decorates the path that changes the second crossing first and `y'` the other. -/
def Sw2 (x y y' L₃ : X → Bool) : Prop :=
  SwapRel (K.f true false false) (K.f true true false) (K.f true false true)
    (K.f true true true) K.p₂ K.q₂ K.p₃ K.q₃ x y y' L₃

/-- The face of the first two crossings at the given state of the third is a ladybug. -/
def LB12 (k : Bool) : Prop :=
  Ladybug (K.f false false k) (K.f true false k) K.p₂ K.q₂

/-- The face of the first and third crossings at the given state of the second is a
ladybug. -/
def LB13 (j : Bool) : Prop :=
  Ladybug (K.f false j false) (K.f true j false) K.p₃ K.q₃

/-- The face of the last two crossings at the given state of the first is a ladybug. -/
def LB23 (i : Bool) : Prop :=
  Ladybug (K.f i false false) (K.f i true false) K.p₃ K.q₃

/-- The hexagon relation: starting from a decoration `x₁`, `y₁₂` of the path that changes the
crossings in the order `1, 2, 3`, the two ways of reaching the path with the order `3, 2, 1`
by matchings around three faces give the same decoration. -/
def Hex : Prop :=
  ∀ L₀ L₃ x₁ x₂ x₃ x₃' y₁₂ y₂₃ y₁₃ y₂₃' : X → Bool,
    K.Sw1 L₀ x₁ x₂ y₁₂ → K.swap12.Sw2 x₂ y₁₂ y₂₃ L₃ → K.swap12.swap23.Sw1 L₀ x₂ x₃ y₂₃ →
    K.Sw2 x₁ y₁₂ y₁₃ L₃ → K.swap23.Sw1 L₀ x₁ x₃' y₁₃ → K.swap23.swap12.Sw2 x₃' y₁₃ y₂₃' L₃ →
    x₃ = x₃' ∧ y₂₃ = y₂₃'

variable {K}

/-- Suppose the last two crossings span no ladybug face, and a path in the order `1, 2, 3`
has two decorations with the same ends.  Moving one of them to the path with the order
`2, 3, 1` by two matchings does not change the label at the point `p₁`, read at the vertex
just after, respectively just before, the first crossing is changed. -/
theorem super (hK : K.IsMS) (hT : K.IsTotal) (hub : ∀ i, ¬ K.LB23 i)
    {L₀ L₃ x y xo yo x' y'' : X → Bool}
    (c₁ : Edge (K.f false false false) (K.f true false false) K.p₁ K.q₁ L₀ xo)
    (c₂ : Edge (K.f true false false) (K.f true true false) K.p₂ K.q₂ xo yo)
    (c₃ : Edge (K.f true true false) (K.f true true true) K.p₃ K.q₃ yo L₃)
    (hne : ¬ (x = xo ∧ y = yo))
    (s₁ : K.Sw1 L₀ x x' y) (s₂ : K.swap12.Sw2 x' y y'' L₃) : y'' K.p₁ = x K.p₁ := by
  have e1 : Edge (K.f false false false) (K.f true false false) K.p₁ K.q₁ L₀ x := s₁.1
  have e2 : Edge (K.f true false false) (K.f true true false) K.p₂ K.q₂ x y := s₁.2.1
  have e1' : Edge (K.f false false false) (K.f false true false) K.p₂ K.q₂ L₀ x' := s₁.2.2.1
  have e2' : Edge (K.f false true false) (K.f true true false) K.p₁ K.q₁ x' y := s₁.2.2.2.1
  have e3 : Edge (K.f true true false) (K.f true true true) K.p₃ K.q₃ y L₃ := s₂.2.1
  have d2 : Edge (K.f false true false) (K.f false true true) K.p₃ K.q₃ x' y'' := s₂.2.2.1
  have d3 : Edge (K.f false true true) (K.f true true true) K.p₁ K.q₁ y'' L₃ := s₂.2.2.2.1
  by_cases hxx : x = xo
  · -- the two decorations differ only after the second crossing: excluded
    exfalso
    subst hxx
    have hyy : y ≠ yo := fun h => hne ⟨rfl, h⟩
    obtain ⟨-, -, -, -, lb⟩ := two_mid (hK.ms₂ true false) (hK.ms₃ true true) e2 c₂ e3 c₃ hyy
    exact hub true lb
  · obtain ⟨-, -, dx⟩ := e1.fwd c₁ (hK.ms₁ false false) hxx
    have hxr : x K.p₁ ≠ xo K.p₁ := (dx K.p₁).2 rfl
    by_cases hyy : y = yo
    · -- the two decorations differ only after the first crossing
      subst hyy
      obtain ⟨-, -, -, -, lb2⟩ :=
        two_mid (hK.ms₁ false false) (hK.ms₂ true false) e1 c₁ e2 c₂ hxx
      have lb1 : Ladybug (K.f false false false) (K.f false true false) K.p₁ K.q₁ :=
        Ladybug.symm (hK.ms₁ false false) (hK.ms₁ true false) (hK.ms₂ true false) lb2
      have r : x K.p₁ = x' K.p₁ := (s₁.2.2.2.2 lb1 lb2).1
      obtain ⟨xo', t₁⟩ := hT.t₁₂ false L₀ xo y c₁ c₂
      have r' : xo K.p₁ = xo' K.p₁ := (t₁.2.2.2.2 lb1 lb2).1
      obtain ⟨yo'', t₂⟩ := hT.t₁₃ true xo' y L₃ t₁.2.2.2.1 e3
      have d2' : Edge (K.f false true false) (K.f false true true) K.p₃ K.q₃ xo' yo'' := t₂.2.2.1
      have d3' : Edge (K.f false true true) (K.f true true true) K.p₁ K.q₁ yo'' L₃ :=
        t₂.2.2.2.1
      have hx' : x' ≠ xo' := fun h => hxr (by rw [r, r', h])
      have hy'' : y'' ≠ yo'' := by
        intro h
        subst h
        obtain ⟨-, -, -, -, lb⟩ :=
          two_mid (hK.ms₂ false false) (hK.ms₃ false true) e1' t₁.2.2.1 d2 d2' hx'
        exact hub false lb
      obtain ⟨-, -, dy⟩ := d3.bwd d3' (hK.ms₁ true true) hy''
      have hyr : y'' K.p₁ ≠ yo'' K.p₁ := (dy K.p₁).2 (Or.inl rfl)
      have m1 : x' K.p₁ = true → y'' K.p₁ = true := fun h => d2.mono (hK.ms₃ false true) h
      have m2 : xo' K.p₁ = true → yo'' K.p₁ = true := fun h => d2'.mono (hK.ms₃ false true) h
      rw [r, r'] at hxr
      rw [r]
      revert hxr hyr m1 m2
      cases x' K.p₁ <;> cases xo' K.p₁ <;> cases y'' K.p₁ <;> cases yo'' K.p₁ <;> simp
    · -- the two decorations differ at both vertices
      obtain ⟨xo', t₁⟩ := hT.t₁₂ false L₀ xo yo c₁ c₂
      have hx' : x' = xo' := by
        by_contra hx'
        rcases diag (hK.ms₂ false false) (hK.ms₁ true false) (hK.ms₁ false false)
          (hK.ms₃ true true) e1' t₁.2.2.1 hx' e2' t₁.2.2.2.1 e3 c₃ hyy with lb | lb
        · exact hub false lb
        · exact hub true lb
      subst hx'
      obtain ⟨-, -, dyy, -, lb3⟩ :=
        two_mid (hK.ms₁ true false) (hK.ms₃ true true) e2' t₁.2.2.2.1 e3 c₃ hyy
      have lb1 : Ladybug (K.f false true false) (K.f false true true) K.p₁ K.q₁ :=
        Ladybug.symm (hK.ms₁ true false) (hK.ms₁ true true) (hK.ms₃ true true) lb3
      have r : y K.p₁ = y'' K.p₁ := (s₂.2.2.2.2 lb1 lb3).1
      have hyr : y K.p₁ ≠ yo K.p₁ := (dyy K.p₁).2 rfl
      have m1 : x K.p₁ = true → y K.p₁ = true := fun h => e2.mono (hK.ms₂ true false) h
      have m2 : xo K.p₁ = true → yo K.p₁ = true := fun h => c₂.mono (hK.ms₂ true false) h
      rw [← r]
      revert hxr hyr m1 m2
      cases x K.p₁ <;> cases xo K.p₁ <;> cases y K.p₁ <;> cases yo K.p₁ <;> simp

/-- The hexagon relation holds when the last two crossings span no ladybug face. -/
theorem hex_of_hub (hK : K.IsMS) (hT : K.IsTotal) (hub : ∀ i, ¬ K.LB23 i) : K.Hex := by
  intro L₀ L₃ x₁ x₂ x₃ x₃' y₁₂ y₂₃ y₁₃ y₂₃' H1 H2 H3 H4 H5 H6
  have a1 : Edge (K.f false false false) (K.f false false true) K.p₃ K.q₃ L₀ x₃ := H3.2.2.1
  have a2 : Edge (K.f false false true) (K.f false true true) K.p₂ K.q₂ x₃ y₂₃ := H3.2.2.2.1
  have a3 : Edge (K.f false true true) (K.f true true true) K.p₁ K.q₁ y₂₃ L₃ := H2.2.2.2.1
  have b1 : Edge (K.f false false false) (K.f false false true) K.p₃ K.q₃ L₀ x₃' := H5.2.2.1
  have b2 : Edge (K.f false false true) (K.f false true true) K.p₂ K.q₂ x₃' y₂₃' := H6.2.2.1
  have b3 : Edge (K.f false true true) (K.f true true true) K.p₁ K.q₁ y₂₃' L₃ := H6.2.2.2.1
  have key : y₂₃ = y₂₃' := by
    by_contra hy
    obtain ⟨-, -, dy⟩ := a3.bwd b3 (hK.ms₁ true true) hy
    have hyr : y₂₃ K.p₁ ≠ y₂₃' K.p₁ := (dy K.p₁).2 (Or.inl rfl)
    -- a second decoration of the first path, mapped to the second decoration of the last
    obtain ⟨x₂', T1⟩ := hT.t₃₂ false L₀ x₃' y₂₃' b1 b2
    obtain ⟨y₁₂', T2⟩ := hT.t₃₁ true x₂' y₂₃' L₃ T1.2.2.2.1 b3
    obtain ⟨x₁', T3⟩ := hT.t₂₁ false L₀ x₂' y₁₂' T1.2.2.1 T2.2.2.1
    have hne : ¬ (x₁ = x₁' ∧ y₁₂ = y₁₂') := by
      rintro ⟨rfl, rfl⟩
      have u1 : x₂ = x₂' :=
        SwapRel.unique (hK.ms₂ false false) (hK.ms₁ true false) (hK.ms₂ true false) H1 T3.symm
      subst u1
      exact hy (SwapRel.unique (hK.ms₃ false true) (hK.ms₁ true true) (hK.ms₃ true true)
        H2 T2.symm)
    have A : y₂₃ K.p₁ = x₁ K.p₁ := super hK hT hub T3.2.2.1 T3.2.2.2.1 T2.2.2.2.1 hne H1 H2
    obtain ⟨y₁₃', T4⟩ := hT.t₂₃ true x₁' y₁₂' L₃ T3.2.2.2.1 T2.2.2.2.1
    have hne' : ¬ (x₁ = x₁' ∧ y₁₃ = y₁₃') := by
      rintro ⟨rfl, rfl⟩
      exact hne ⟨rfl, SwapRel.unique (hK.ms₂ true false) (hK.ms₃ true true) (hK.ms₂ true true)
        H4.symm T4.symm⟩
    have hub' : ∀ i, ¬ K.swap23.LB23 i := fun i hi =>
      hub i (Ladybug.symm (hK.ms₃ i false) (hK.ms₃ i true) (hK.ms₂ i true) hi)
    have B : y₂₃' K.p₁ = x₁ K.p₁ :=
      super (K := K.swap23) hK.swap23 hT.swap23 hub' T3.2.2.1 T4.2.2.1 T4.2.2.2.1 hne' H5 H6
    exact hyr (A.trans B.symm)
  subst key
  refine ⟨?_, rfl⟩
  by_contra hx
  obtain ⟨-, -, -, -, lb⟩ := two_mid (hK.ms₃ false false) (hK.ms₂ false true) a1 b1 a2 b2 hx
  exact hub false (Ladybug.symm (hK.ms₃ false false) (hK.ms₃ false true) (hK.ms₂ false true) lb)

/-- The hexagon relation for a cube follows from the one for the cube with the first two
crossings exchanged. -/
theorem hex_of_swap12 (hK : K.IsMS) (hT : K.IsTotal) (h : K.swap12.Hex) : K.Hex := by
  intro L₀ L₃ x₁ x₂ x₃ x₃' y₁₂ y₂₃ y₁₃ y₂₃' H1 H2 H3 H4 H5 H6
  obtain ⟨w, T⟩ := hT.t₂₁ true x₃ y₂₃ L₃ H3.2.2.2.1 H2.2.2.2.1
  obtain ⟨e1, e2⟩ := h L₀ L₃ x₂ x₁ x₃' x₃ y₁₂ y₁₃ y₂₃ w H1.symm H4 H5 H2 H3 T
  subst e1
  subst e2
  exact ⟨rfl, SwapRel.unique (hK.ms₂ false true) (hK.ms₁ true true) (hK.ms₂ true true)
    T.symm H6⟩

/-- The hexagon relation for a cube follows from the one for the cube with the last two
crossings exchanged. -/
theorem hex_of_swap23 (hK : K.IsMS) (hT : K.IsTotal) (h : K.swap23.Hex) : K.Hex := by
  intro L₀ L₃ x₁ x₂ x₃ x₃' y₁₂ y₂₃ y₁₃ y₂₃' H1 H2 H3 H4 H5 H6
  obtain ⟨z, T⟩ := hT.t₃₂ false L₀ x₃' y₂₃' H5.2.2.1 H6.2.2.1
  obtain ⟨e1, e2⟩ := h L₀ L₃ x₁ x₃' z x₂ y₁₃ y₂₃' y₁₂ y₂₃ H5 H6 T H4.symm H1 H2
  subst e1
  subst e2
  exact ⟨SwapRel.unique (hK.ms₃ false false) (hK.ms₂ false true) (hK.ms₃ false true)
    H3 T.symm, rfl⟩

/-- **The hexagon relation.** In a cube of resolutions of three crossings in which every edge
merges or splits and the matching of paths is defined around every face, going around the
hexagon of the six paths returns every decorated path to itself, provided that the three pairs
of crossings do not all span ladybug faces. -/
theorem hex (hK : K.IsMS) (hT : K.IsTotal)
    (hNT : ¬ ((∃ k, K.LB12 k) ∧ (∃ j, K.LB13 j) ∧ ∃ i, K.LB23 i)) : K.Hex := by
  by_cases h23 : ∃ i, K.LB23 i
  · by_cases h13 : ∃ j, K.LB13 j
    · have h12 : ∀ k, ¬ K.LB12 k := fun k hk => hNT ⟨⟨k, hk⟩, h13, h23⟩
      apply hex_of_swap23 hK hT
      apply hex_of_swap12 hK.swap23 hT.swap23
      exact hex_of_hub hK.swap23.swap12 hT.swap23.swap12 h12
    · apply hex_of_swap12 hK hT
      exact hex_of_hub hK.swap12 hT.swap12 fun i hi => h13 ⟨i, hi⟩
  · exact hex_of_hub hK hT fun i hi => h23 ⟨i, hi⟩

end Cube3

end CubeChains
