/-
The covering space glued from the lifted faces of an ideal triangulation is drawn in the disc,
and its cusps are ends.
-/
import Canon.Lemmas.FareySet.CornerFan
import Canon.Lemmas.FareySet.CountableCusps
import Canon.Lemmas.FareySet.DiscChart
import Canon.Lemmas.Surface.IdealRealization.CuspConnected

/-!
# The universal cover glued from the lifted faces, in the disc

Let `c0 f` be a lift of every face `f` of an ideal triangulation of a surface, as in
`FareySet.IsFaceSection`, such that every corner of the labelling is a corner of a translate
`g • c0 f`.  The space glued from the translates is the universal cover of the surface
(`Canon/Lemmas/FareySet/LiftWitness.lean`), and its cusps are the points of the Farey set `C`
(`Canon/Lemmas/FareySet/LiftedCusp.lean`).  This file adds the two facts that tie the Farey set
to the universal cover:

* the universal cover is drawn in the open unit disc, its cusps lie at points of the boundary
  circle, and the cyclic order of the Farey set is the cyclic order of these points: two
  different lifted faces are separated by a side of the first, so
  `FareySet.exists_disc_of_sbtw` applies;
* every cusp is one end of the universal cover: its neighbourhoods have a basis of connected
  sets, because the lifted faces at a cusp form a chain
  (`FareySet.IdealTriangulation.reflTransGen_isCorner`).

## Main statements

* `FareySet.IsFaceSection.exists_disc`: the disc chart of the glued space.
* `FareySet.IsFaceSection.reflTransGen_fanAdj`: the corners at a cusp form one fan.
* `FareySet.IsFaceSection.exists_isPreconnected_mem_cusp`: the neighbourhoods of a cusp have a
  basis of connected sets.
-/

open Surface Surface.IdealRealization Filter Topology

namespace FareySet

open IdealTriangulation

variable {G C ι F : Type*} [Group G] [MulAction G C] [CircularOrder C] [IsFareyAction G C]
  {label : Sym2 C → Option ι} {c0 : F → C × C × C}

namespace IsFaceSection

omit [IsFareyAction G C] in
/-- Two corners of lifted faces that are equal are the same corner of the same face. -/
theorem eq_of_cornerAt_eq (h : IsFaceSection G label c0) {p q : G × F} {k l : Fin 3}
    (e : cornerAt (p.1 • c0 p.2) k = cornerAt (q.1 • c0 q.2) l) : p = q ∧ k = l := by
  obtain ⟨e1, e2, e3⟩ := h.injective p.1 q.1 p.2 q.2 k l e
  exact ⟨Prod.ext e1 e2, e3⟩

/-- **Two different lifted faces are separated by a side of the first**: the vertices of the
second lie on the closed arc from the first end of that side to its second end. -/
theorem exists_side_separating (h : IsFaceSection G label c0)
    (hdiag : ∀ s : Sym2 C, s.IsDiag → label s = none) {p q : G × F} (hpq : p ≠ q) :
    ∃ k : Fin 3, ∀ j : Fin 3,
      cornerVertex (q.1 • c0 q.2) j = cornerVertex (p.1 • c0 p.2) k ∨
      cornerVertex (q.1 • c0 q.2) j = cornerVertex (p.1 • c0 p.2) (k + 1) ∨
      sbtw (cornerVertex (p.1 • c0 p.2) k) (cornerVertex (q.1 • c0 q.2) j)
        (cornerVertex (p.1 • c0 p.2) (k + 1)) := by
  have hX : IsCorner label (p.1 • c0 p.2).1 (p.1 • c0 p.2).2.1 (p.1 • c0 p.2).2.2 :=
    isCorner_smul h.label_smul p.1 (h.isCorner p.2)
  have hA : IsCorner label (q.1 • c0 q.2).1 (q.1 • c0 q.2).2.1 (q.1 • c0 q.2).2.2 :=
    isCorner_smul h.label_smul q.1 (h.isCorner q.2)
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, TripleOnArc (cornerVertex (p.1 • c0 p.2) k)
      (cornerVertex (p.1 • c0 p.2) (k + 1)) (q.1 • c0 q.2) := by
    by_contra hno
    push Not at hno
    have h0 := (hA.tripleOnArc_or hdiag h.not_crosses hX.2.1).resolve_left (hno 0)
    have h1 := (hA.tripleOnArc_or hdiag h.not_crosses hX.2.2.1).resolve_left (hno 1)
    have h2 := (hA.tripleOnArc_or hdiag h.not_crosses hX.2.2.2).resolve_left (hno 2)
    rcases eq_rotation_of_tripleOnArc hX.1 hA.1 h0 h1 h2 with e | e | e
    · exact hpq (h.eq_of_cornerAt_eq (k := 0) (l := 0) e.symm).1
    · exact hpq (h.eq_of_cornerAt_eq (k := 1) (l := 0) e.symm).1
    · exact hpq (h.eq_of_cornerAt_eq (k := 2) (l := 0) e.symm).1
  refine ⟨k, fun j => ?_⟩
  fin_cases j
  · exact hk.1
  · exact hk.2.1
  · exact hk.2.2

/-- **The universal cover glued from the lifted faces is drawn in the disc.**  There are a
continuous injective map `d` of the glued space into the open unit disc and an angle `θ c` for
every cusp `c`, such that `d` runs into the point `e ^ (i θ c)` of the unit circle along the
neighbourhoods of the cusp `c`, and the cyclic order of the cusps is the cyclic order of their
angles. -/
theorem exists_disc (h : IsFaceSection G label c0)
    (hdiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
      ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t)
    (exists_three : ∃ a b c : C, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (hsurj : ∀ v x y : C, IsCorner label v x y →
      ∃ (p : G × F) (k : Fin 3), cornerAt (p.1 • c0 p.2) k = (v, x, y)) :
    ∃ (d : IdealRealization (liftedSide G c0) → ℂ) (θ : C → Real.Angle), Continuous d ∧
      Function.Injective d ∧ (∀ e, ‖d e‖ < 1) ∧
      (∀ c, Tendsto d (h.isVertexLabelling.cusp c) (𝓝 ((θ c).toCircle : ℂ))) ∧
      ∀ a b c : C, sbtw a b c ↔ sbtw (θ a) (θ b) (θ c) := by
  have : Countable C := countable_cusps (corner := fun p : G × F => p.1 • c0 p.2) hdiag
    h.not_crosses finite_crosses exists_crosses
    (fun p => isCorner_smul h.label_smul p.1 (h.isCorner p.2))
    (fun p q k l e => (h.eq_of_cornerAt_eq e).1) hsurj exists_three
  refine exists_disc_of_sbtw h.isVertexLabelling (fun p k => h.sbtw_cornerVertex p k)
    (fun p q hpq => h.exists_side_separating hdiag hpq) fun p q k l e1 e2 => ?_
  show s(cornerVertex (p.1 • c0 p.2) k, cornerVertex (p.1 • c0 p.2) (k + 1)) =
    s(cornerVertex (q.1 • c0 q.2) l, cornerVertex (q.1 • c0 q.2) (l + 1))
  rw [e1, e2]
  exact Sym2.eq_swap

/-- **The corners at a cusp form one fan**: two corners of lifted faces at the same cusp are
joined by a chain of corners, each glued to the next along a side at the cusp. -/
theorem reflTransGen_fanAdj (h : IsFaceSection G label c0)
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
      ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t)
    (hsurj : ∀ v x y : C, IsCorner label v x y →
      ∃ (p : G × F) (k : Fin 3), cornerAt (p.1 • c0 p.2) k = (v, x, y)) {c : C}
    {p q : (G × F) × Fin 3} (hp : cornerVertex (p.1.1 • c0 p.1.2) p.2 = c)
    (hq : cornerVertex (q.1.1 • c0 q.1.2) q.2 = c) :
    Relation.ReflTransGen (FanAdj (liftedSide G c0)) p q := by
  -- the corners of the two faces at `c`
  have hXp := h.isCorner_cornerAt p.1 p.2
  have hXq := h.isCorner_cornerAt q.1 q.2
  have ep : cornerAt (p.1.1 • c0 p.1.2) p.2 =
      (c, (cornerAt (p.1.1 • c0 p.1.2) p.2).2.1, (cornerAt (p.1.1 • c0 p.1.2) p.2).2.2) :=
    Prod.ext hp rfl
  have eq : cornerAt (q.1.1 • c0 q.1.2) q.2 =
      (c, (cornerAt (q.1.1 • c0 q.1.2) q.2).2.1, (cornerAt (q.1.1 • c0 q.1.2) q.2).2.2) :=
    Prod.ext hq rfl
  have hp' : (cornerAt (p.1.1 • c0 p.1.2) p.2).1 = c := hp
  have hq' : (cornerAt (q.1.1 • c0 q.1.2) q.2).1 = c := hq
  rw [hp'] at hXp
  rw [hq'] at hXq
  have chain := reflTransGen_isCorner h.not_crosses finite_crosses exists_crosses hXp hXq
  -- a chain of adjacent corners at `c` is a chain of adjacent faces
  have key : ∀ ab : C × C, Relation.ReflTransGen (CornerAdj label c)
      ((cornerAt (p.1.1 • c0 p.1.2) p.2).2.1, (cornerAt (p.1.1 • c0 p.1.2) p.2).2.2) ab →
      ∀ P : (G × F) × Fin 3, cornerAt (P.1.1 • c0 P.1.2) P.2 = (c, ab.1, ab.2) →
        Relation.ReflTransGen (FanAdj (liftedSide G c0)) p P := by
    intro ab hab
    induction hab with
    | refl =>
      intro P hP
      obtain ⟨e1, e2⟩ := h.eq_of_cornerAt_eq (ep.trans hP.symm)
      have : p = P := Prod.ext e1 e2
      rw [this]
    | @tail b d _ hbd ih =>
      intro P hP
      obtain ⟨P', k', hP'⟩ := hsurj c b.1 b.2 hbd.1
      refine (ih (P', k') hP').tail ?_
      have hb := hbd.1.1
      have v0 : cornerVertex (P'.1 • c0 P'.2) k' = c := congrArg Prod.fst hP'
      have v1 : cornerVertex (P'.1 • c0 P'.2) (k' + 1) = b.1 :=
        congrArg (fun t : C × C × C => t.2.1) hP'
      have v2 : cornerVertex (P'.1 • c0 P'.2) (k' + 2) = b.2 :=
        congrArg (fun t : C × C × C => t.2.2) hP'
      have w0 : cornerVertex (P.1.1 • c0 P.1.2) P.2 = c := congrArg Prod.fst hP
      have w1 : cornerVertex (P.1.1 • c0 P.1.2) (P.2 + 1) = d.1 :=
        congrArg (fun t : C × C × C => t.2.1) hP
      have w2 : cornerVertex (P.1.1 • c0 P.1.2) (P.2 + 2) = d.2 :=
        congrArg (fun t : C × C × C => t.2.2) hP
      have hk3 : ∀ k : Fin 3, k + 2 + 1 = k := fun k => by fin_cases k <;> rfl
      rcases hbd.2.2 with e | e
      · refine Or.inl ⟨?_, fun hne => ?_⟩
        · show s(cornerVertex (P'.1 • c0 P'.2) (k' + 2),
              cornerVertex (P'.1 • c0 P'.2) (k' + 2 + 1)) =
            s(cornerVertex (P.1.1 • c0 P.1.2) P.2, cornerVertex (P.1.1 • c0 P.1.2) (P.2 + 1))
          rw [hk3, v0, v2, w0, w1, e]
          exact Sym2.eq_swap
        · have e1 : P' = P.1 := congrArg Prod.fst hne
          have e2 : k' + 2 = P.2 := congrArg Prod.snd hne
          rw [← e1, ← e2, v2] at w0
          rw [w0] at hb
          exact sbtw_irrefl_left_right hb
      · refine Or.inr ⟨?_, fun hne => ?_⟩
        · show s(cornerVertex (P'.1 • c0 P'.2) k', cornerVertex (P'.1 • c0 P'.2) (k' + 1)) =
            s(cornerVertex (P.1.1 • c0 P.1.2) (P.2 + 2),
              cornerVertex (P.1.1 • c0 P.1.2) (P.2 + 2 + 1))
          rw [hk3, v0, v1, w0, w2, e]
          exact Sym2.eq_swap
        · have e1 : P' = P.1 := congrArg Prod.fst hne
          have e2 : k' = P.2 + 2 := congrArg Prod.snd hne
          rw [e1, e2, w2, e] at v0
          rw [v0] at hb
          exact sbtw_irrefl_left hb
  exact key _ chain q eq

/-- **Every cusp is one end of the universal cover glued from the lifted faces**: every
neighbourhood of a cusp contains a connected one. -/
theorem exists_isPreconnected_mem_cusp (h : IsFaceSection G label c0)
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
      ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t)
    (hsurj : ∀ v x y : C, IsCorner label v x y →
      ∃ (p : G × F) (k : Fin 3), cornerAt (p.1 • c0 p.2) k = (v, x, y)) (c : C) :
    ∀ A ∈ h.isVertexLabelling.cusp c, ∃ B ∈ h.isVertexLabelling.cusp c,
      B ⊆ A ∧ IsPreconnected B :=
  h.isVertexLabelling.exists_isPreconnected_mem_cusp c fun _ _ hp hq =>
    h.reflTransGen_fanAdj finite_crosses exists_crosses hsurj hp hq

end IsFaceSection

end FareySet
