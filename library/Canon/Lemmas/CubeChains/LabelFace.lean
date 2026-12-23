/-
Faces of a cube of resolutions on labellings of points: ladybug faces and the matching of paths.
-/
import Canon.Lemmas.CubeChains.LabelEdge

/-!
# Faces of a cube of resolutions on labellings of points

A face of a cube of resolutions changes the smoothing at two crossings; it is recorded by the
four maps `f00`, `f10`, `f01`, `f11` from the points to the circles of the four smoothings and
by the points `p1`, `q1` and `p2`, `q2` on the strands of the two crossings.  Given labellings
`L₀` and `L₂` of the initial and the final smoothing, the labellings of `f10` through which the
first path around the face passes from `L₀` to `L₂` and those of `f01` for the second path are
equally many, and there are at most two of each.  There are two exactly on a ladybug face
(`CubeChains.Ladybug`): a circle labelled `1` is cut by either crossing and the two parts are
joined again by the other one.

This file proves these facts and defines the matching `CubeChains.SwapRel` of the two paths:
on a ladybug face matched labellings agree at the points `p1` and `p2`.  The matching is
symmetric, single valued, and everywhere defined as soon as the face commutes and the two parts
of the cut circle through `p1` and `p2` are arranged in the same way after either crossing.
-/

namespace CubeChains

open KhovanovB.CubeCommutes

variable {X A B A00 A10 A01 A11 : Type*}

/-- The crossing with strands through `p` and `q` cuts a circle of `f` and joins two circles
of `g`.  When `f` is the initial smoothing of a face and `g` the smoothing after the other
crossing has been changed, this is the ladybug configuration. -/
def Ladybug (f : X → A) (g : X → B) (p q : X) : Prop :=
  f p = f q ∧ g p ≠ g q

variable {f00 : X → A00} {f10 : X → A10} {f01 : X → A01} {f11 : X → A11}
variable {p1 q1 p2 q2 : X} {L₀ M M' M'' L₂ : X → Bool}

/-- The ladybug configuration of a face does not depend on the crossing used to express it. -/
theorem Ladybug.symm (h1 : MergeOrSplit f00 f10 p1 q1) (h1' : MergeOrSplit f01 f11 p1 q1)
    (h2' : MergeOrSplit f10 f11 p2 q2) (h : Ladybug f00 f10 p2 q2) : Ladybug f00 f01 p1 q1 := by
  obtain ⟨a, b, -⟩ := linked_split h1 h2' h1' h.1 h.2
  exact ⟨a, b⟩

/-- If a path around a face passes through two different labellings, then the first crossing cuts
a circle labelled `1`, the two labellings differ exactly on this circle, the second crossing has
its points on this circle, and the face is a ladybug. -/
theorem two_mid (h1 : MergeOrSplit f00 f10 p1 q1) (h2' : MergeOrSplit f10 f11 p2 q2)
    (e : Edge f00 f10 p1 q1 L₀ M) (e' : Edge f00 f10 p1 q1 L₀ M')
    (g : Edge f10 f11 p2 q2 M L₂) (g' : Edge f10 f11 p2 q2 M' L₂) (hne : M ≠ M') :
    f00 p1 = f00 q1 ∧ L₀ p1 = false ∧ (∀ u, M u ≠ M' u ↔ f00 u = f00 p1) ∧
      f00 p2 = f00 p1 ∧ Ladybug f00 f10 p2 q2 := by
  obtain ⟨a, b, c⟩ := e.fwd e' h1 hne
  obtain ⟨d, -, k⟩ := g.bwd g' h2' hne
  have hp : f00 p2 = f00 p1 := (c p2).1 ((k p2).2 (Or.inl rfl))
  have hq : f00 q2 = f00 p1 := (c q2).1 ((k q2).2 (Or.inr rfl))
  exact ⟨a, b, c, hp, hp.trans hq.symm, d⟩

/-- The matching of the two paths around a face: `M` is a labelling on the path that changes
the first crossing first, `M'` one on the other path, and on a ladybug face the two agree at
the points `p1` and `p2`. -/
def SwapRel (f00 : X → A00) (f10 : X → A10) (f01 : X → A01) (f11 : X → A11) (p1 q1 p2 q2 : X)
    (L₀ M M' L₂ : X → Bool) : Prop :=
  Edge f00 f10 p1 q1 L₀ M ∧ Edge f10 f11 p2 q2 M L₂ ∧ Edge f00 f01 p2 q2 L₀ M' ∧
    Edge f01 f11 p1 q1 M' L₂ ∧
    (Ladybug f00 f01 p1 q1 → Ladybug f00 f10 p2 q2 → M p1 = M' p1 ∧ M p2 = M' p2)

/-- The matching of the two paths around a face is symmetric. -/
theorem SwapRel.symm (s : SwapRel f00 f10 f01 f11 p1 q1 p2 q2 L₀ M M' L₂) :
    SwapRel f00 f01 f10 f11 p2 q2 p1 q1 L₀ M' M L₂ :=
  ⟨s.2.2.1, s.2.2.2.1, s.1, s.2.1,
    fun a b => ⟨(s.2.2.2.2 b a).2.symm, (s.2.2.2.2 b a).1.symm⟩⟩

/-- A labelling on one path around a face is matched with at most one labelling on the other
path. -/
theorem SwapRel.unique (h2 : MergeOrSplit f00 f01 p2 q2) (h1' : MergeOrSplit f01 f11 p1 q1)
    (h2' : MergeOrSplit f10 f11 p2 q2)
    (s : SwapRel f00 f10 f01 f11 p1 q1 p2 q2 L₀ M M' L₂)
    (s' : SwapRel f00 f10 f01 f11 p1 q1 p2 q2 L₀ M M'' L₂) : M' = M'' := by
  by_contra hne
  obtain ⟨-, -, c, d, lb⟩ := two_mid h2 h1' s.2.2.1 s'.2.2.1 s.2.2.2.1 s'.2.2.2.1 hne
  have lb2 : Ladybug f00 f10 p2 q2 := by
    obtain ⟨x, y, -⟩ := linked_split h2 h1' h2' lb.1 lb.2
    exact ⟨x, y⟩
  have r := (s.2.2.2.2 lb lb2).1
  have r' := (s'.2.2.2.2 lb lb2).1
  exact (c p1).2 d (r.symm.trans r')

/-- A labelling on a path around a ladybug face: the cut circle was labelled `1`, and the
labelling takes different values at the two points of either crossing. -/
theorem ladybug_mid (h1 : MergeOrSplit f00 f10 p1 q1) (he : f00 p1 = f00 q1)
    (lb : Ladybug f00 f10 p2 q2) (e : Edge f00 f10 p1 q1 L₀ M) (g : Edge f10 f11 p2 q2 M L₂) :
    L₀ p1 = false ∧ M p1 ≠ M q1 ∧ M p2 ≠ M q2 := by
  have R1 := h1.split he
  have hcl : (f10 p2 = f10 p1 ∧ f10 q2 = f10 q1) ∨ (f10 p2 = f10 q1 ∧ f10 q2 = f10 p1) := by
    rcases (R1.2.2 p2 q2).1 lb.1 with h | ⟨a | a, b | b⟩
    · exact absurd h lb.2
    · exact absurd (a.trans b.symm) lb.2
    · exact Or.inl ⟨a, b⟩
    · exact Or.inr ⟨a, b⟩
    · exact absurd (a.trans b.symm) lb.2
  have hL1 : L₀ p1 = false := by
    by_contra hL
    have hL' : L₀ p1 = true := by simpa using hL
    obtain ⟨a, b⟩ := (e.2.2.2.1 he).1 hL'
    apply (g.2.2.2.2 lb.2).1
    rcases hcl with ⟨c, d⟩ | ⟨c, d⟩
    · rw [e.resp_right p2 p1 c, e.resp_right q2 q1 d]
      exact ⟨a, b⟩
    · rw [e.resp_right p2 q1 c, e.resp_right q2 p1 d]
      exact ⟨b, a⟩
  have hM : M p1 ≠ M q1 := (e.2.2.2.1 he).2 hL1
  refine ⟨hL1, hM, ?_⟩
  rcases hcl with ⟨c, d⟩ | ⟨c, d⟩
  · rw [e.resp_right p2 p1 c, e.resp_right q2 q1 d]
    exact hM
  · rw [e.resp_right p2 q1 c, e.resp_right q2 p1 d]
    exact hM.symm

/-- On a ladybug face, exchanging the labels of the two parts of the cut circle in a labelling
on a path gives another labelling on the same path. -/
theorem flip_mid (h2 : MergeOrSplit f00 f01 p2 q2) (lb : Ladybug f00 f01 p1 q1)
    (he : f00 p2 = f00 q2) (hZ : f00 p1 = f00 p2) (hL : L₀ p2 = false)
    (e : Edge f00 f01 p2 q2 L₀ M') (g : Edge f01 f11 p1 q1 M' L₂) :
    ∃ M'' : X → Bool, Edge f00 f01 p2 q2 L₀ M'' ∧ Edge f01 f11 p1 q1 M'' L₂ ∧
      M'' p1 = !M' p1 := by
  classical
  have R2 := h2.split he
  have hq1 : f00 q1 = f00 p2 := lb.1.symm.trans hZ
  have hne2 : M' p2 ≠ M' q2 := (e.2.2.2.1 he).2 hL
  -- the two parts of the cut circle are the circles through `p1` and `q1`
  have hcl : (f01 p1 = f01 p2 ∧ f01 q1 = f01 q2) ∨ (f01 p1 = f01 q2 ∧ f01 q1 = f01 p2) := by
    rcases Refines.fine_of_coarse R2 hZ with a | a <;>
      rcases Refines.fine_of_coarse R2 hq1 with b | b
    · exact absurd (a.trans b.symm) lb.2
    · exact Or.inl ⟨a, b⟩
    · exact Or.inr ⟨a, b⟩
    · exact absurd (a.trans b.symm) lb.2
  have hne1 : M' p1 ≠ M' q1 := by
    rcases hcl with ⟨a, b⟩ | ⟨a, b⟩
    · rw [e.resp_right p1 p2 a, e.resp_right q1 q2 b]; exact hne2
    · rw [e.resp_right p1 q2 a, e.resp_right q1 p2 b]; exact hne2.symm
  have hZ' : ∀ u, f00 u = f00 p2 ↔ (f01 u = f01 p1 ∨ f01 u = f01 q1) := by
    intro u
    rw [R2.coarse_eq_iff u]
    rcases hcl with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]
    · rw [a, b, or_comm]
  have hresp : Resp f01 (fun u => if f00 u = f00 p2 then !M' u else M' u) := by
    intro u v huv
    have h0 : f00 u = f00 v := R2.of_fine_eq huv
    have h1 : M' u = M' v := e.resp_right u v huv
    show (if f00 u = f00 p2 then !M' u else M' u) = (if f00 v = f00 p2 then !M' v else M' v)
    rw [h0, h1]
  refine ⟨fun u => if f00 u = f00 p2 then !M' u else M' u, ⟨e.1, hresp, ?_, ?_, ?_⟩,
    ⟨hresp, g.2.1, ?_, ?_, ?_⟩, ?_⟩
  · intro z hp hq
    show (if f00 z = f00 p2 then !M' z else M' z) = L₀ z
    rw [if_neg hp]
    exact e.off hp hq
  · intro _
    refine ⟨fun h => absurd (h.symm.trans hL) (by decide), fun _ => ?_⟩
    show (if f00 p2 = f00 p2 then !M' p2 else M' p2) ≠ (if f00 q2 = f00 p2 then !M' q2 else M' q2)
    rw [if_pos rfl, if_pos he.symm]
    revert hne2
    cases M' p2 <;> cases M' q2 <;> simp
  · intro h
    exact absurd he h
  · intro z hp hq
    have hz : ¬ f00 z = f00 p2 := fun h => by
      rcases (hZ' z).1 h with h' | h'
      · exact hp h'
      · exact hq h'
    show L₂ z = (if f00 z = f00 p2 then !M' z else M' z)
    rw [if_neg hz]
    exact g.off hp hq
  · intro h
    exact absurd h lb.2
  · intro h
    have a := g.2.2.2.2 h
    show ¬ ((if f00 p1 = f00 p2 then !M' p1 else M' p1) = true ∧
        (if f00 q1 = f00 p2 then !M' q1 else M' q1) = true) ∧
      L₂ p1 = ((if f00 p1 = f00 p2 then !M' p1 else M' p1) ||
        (if f00 q1 = f00 p2 then !M' q1 else M' q1))
    rw [if_pos hZ, if_pos hq1]
    revert a hne1
    cases M' p1 <;> cases M' q1 <;> cases L₂ p1 <;> simp
  · show (if f00 p1 = f00 p2 then !M' p1 else M' p1) = !M' p1
    rw [if_pos hZ]

/-- The matching of the two paths around a face is everywhere defined, provided that the face
commutes (some labelling on the other path exists) and that on a ladybug face the points `p1`
and `p2` lie on the same part of the cut circle after the first crossing has been changed iff
they do after the second one has been. -/
theorem SwapRel.exists (h1 : MergeOrSplit f00 f10 p1 q1) (h2 : MergeOrSplit f00 f01 p2 q2)
    (hU : Ladybug f00 f01 p1 q1 → (f10 p1 = f10 p2 ↔ f01 p1 = f01 p2))
    (hcomm : ∃ N, Edge f00 f01 p2 q2 L₀ N ∧ Edge f01 f11 p1 q1 N L₂)
    (e : Edge f00 f10 p1 q1 L₀ M) (g : Edge f10 f11 p2 q2 M L₂) :
    ∃ M', SwapRel f00 f10 f01 f11 p1 q1 p2 q2 L₀ M M' L₂ := by
  obtain ⟨N, eN, gN⟩ := hcomm
  by_cases lb : Ladybug f00 f01 p1 q1 ∧ Ladybug f00 f10 p2 q2
  · obtain ⟨lb1, lb2⟩ := lb
    have R1 := h1.split lb1.1
    have R2 := h2.split lb2.1
    -- the four points lie on one circle of the initial smoothing
    have hmp : f10 p2 = f10 p1 ∨ f10 p2 = f10 q1 := by
      rcases (R1.2.2 p2 q2).1 lb2.1 with h | ⟨h, -⟩
      · exact absurd h lb2.2
      · exact h
    have hZ : f00 p1 = f00 p2 := ((R1.coarse_eq_iff p2).2 hmp).symm
    have hL1 : L₀ p1 = false := by
      by_contra hL
      have hL' : L₀ p1 = true := by simpa using hL
      obtain ⟨a, b⟩ := (e.2.2.2.1 lb1.1).1 hL'
      have hall : ∀ u, f00 u = f00 p1 → M u = true := by
        intro u hu
        rcases Refines.fine_of_coarse R1 hu with h | h
        · rw [e.resp_right u p1 h]; exact a
        · rw [e.resp_right u q1 h]; exact b
      exact (g.2.2.2.2 lb2.2).1 ⟨hall p2 hZ.symm, hall q2 (lb2.1.symm.trans hZ.symm)⟩
    have hL2 : L₀ p2 = false := by rw [← e.resp_left p1 p2 hZ]; exact hL1
    have hM : M p1 ≠ M q1 := (e.2.2.2.1 lb1.1).2 hL1
    -- a labelling on the second path that agrees with `M` at `p1`
    have key : ∃ M' : X → Bool, Edge f00 f01 p2 q2 L₀ M' ∧ Edge f01 f11 p1 q1 M' L₂ ∧
        M p1 = M' p1 := by
      by_cases hN : M p1 = N p1
      · exact ⟨N, eN, gN, hN⟩
      · obtain ⟨N', a, b, c⟩ := flip_mid h2 lb1 lb2.1 hZ hL2 eN gN
        refine ⟨N', a, b, ?_⟩
        rw [c]
        revert hN
        cases M p1 <;> cases N p1 <;> simp
    obtain ⟨M', eM', gM', hp1⟩ := key
    have hM' : M' p2 ≠ M' q2 := (eM'.2.2.2.1 lb2.1).2 hL2
    refine ⟨M', e, g, eM', gM', fun _ _ => ⟨hp1, ?_⟩⟩
    by_cases h10 : f10 p1 = f10 p2
    · rw [← e.resp_right p1 p2 h10, ← eM'.resp_right p1 p2 ((hU lb1).1 h10)]
      exact hp1
    · have h10' : f10 p2 = f10 q1 := hmp.resolve_left fun h => h10 h.symm
      have h01 : f01 p1 ≠ f01 p2 := fun h => h10 ((hU lb1).2 h)
      have h01' : f01 p1 = f01 q2 := (Refines.fine_of_coarse R2 hZ).resolve_left h01
      have a : M p2 = M q1 := e.resp_right p2 q1 h10'
      have b : M' p1 = M' q2 := eM'.resp_right p1 q2 h01'
      revert hM hM' hp1 a b
      cases M p1 <;> cases M q1 <;> cases M p2 <;> cases M' p1 <;> cases M' p2 <;>
        cases M' q2 <;> simp
  · exact ⟨N, e, g, eN, gN, fun a b => absurd ⟨a, b⟩ lb⟩

/-- On a ladybug face matched labellings agree at all four marked points. -/
theorem SwapRel.agree (h1 : MergeOrSplit f00 f10 p1 q1) (h2 : MergeOrSplit f00 f01 p2 q2)
    (h1' : MergeOrSplit f01 f11 p1 q1) (h2' : MergeOrSplit f10 f11 p2 q2)
    (lb : Ladybug f00 f10 p2 q2) (s : SwapRel f00 f10 f01 f11 p1 q1 p2 q2 L₀ M M' L₂) :
    M p1 = M' p1 ∧ M q1 = M' q1 ∧ M p2 = M' p2 ∧ M q2 = M' q2 := by
  have lb1 : Ladybug f00 f01 p1 q1 := Ladybug.symm h1 h1' h2' lb
  obtain ⟨r1, r2⟩ := s.2.2.2.2 lb1 lb
  obtain ⟨-, a1, a2⟩ := ladybug_mid h1 lb1.1 lb s.1 s.2.1
  obtain ⟨-, b2, b1⟩ := ladybug_mid h2 lb.1 lb1 s.2.2.1 s.2.2.2.1
  refine ⟨r1, ?_, r2, ?_⟩
  · revert r1 a1 b1
    cases M p1 <;> cases M q1 <;> cases M' p1 <;> cases M' q1 <;> simp
  · revert r2 a2 b2
    cases M p2 <;> cases M q2 <;> cases M' p2 <;> cases M' q2 <;> simp

end CubeChains
