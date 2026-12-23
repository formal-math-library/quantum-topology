import Canon.BarNatan.PlanarComposition

/-!
# Planar composition of cobordisms from a labelling

The components of the cobordism `D.map C`, obtained by placing cobordisms `C i` into the holes of
an arc diagram `D`, are defined through a generated equivalence relation on the places of the
glued surface.  This file gives a criterion that identifies this relation with the fibres of a
given labelling of the marked points of `D` (`BarNatan.ArcDiagram.mapGlue_iff_of_label`): the
labelling must be constant along the arcs of `D`, on the components of the `C i` and along the
curves of the two resulting smoothings, and every fibre must be spanned by a tree of arcs of `D`
and of components of the `C i`, given by a parent function.  All hypotheses are finite checks,
of size linear in the diagram.  The cobordism `D.map C` is then the one described by the
labelling (`BarNatan.ArcDiagram.map_eq_of_label`).

The criterion is stated for arc diagrams without closed arcs and for smoothings without loops in
the holes, as for the smoothings of the crossings of a tangle diagram.

A second form, `BarNatan.ArcDiagram.map_eq_ofLabel_of_tables`, serves the cubes of a diagram:
what depends on one of the two resulting smoothings alone (its arcs, the number of its loops, the
marked points on its closed curves) is a hypothesis, to be proved once for each vertex of the
cube, and the checks that remain for an edge are look-ups in tables.
-/

namespace BarNatan

/-- A labelling of the ports of a cobordism: `a q` for the vertical line over the boundary
point `q`, `lb` for the loops of the bottom and `lt` for the loops of the top. -/
def portLabel {k : ℕ} {O O' : Smoothing k} (a : Fin k → ℕ) (lb lt : ℕ) : Port O O' → ℕ :=
  Sum.elim a (Sum.elim (fun _ => lb) fun _ => lt)

/-- The circles of the closed curve made of two smoothings depend only on their arcs. -/
theorem Smoothing.sameCircle_congr {k : ℕ} {O₁ O₁' O₂ O₂' : Smoothing k}
    (h : ∀ q, O₁.pair q = O₂.pair q) (h' : ∀ q, O₁'.pair q = O₂'.pair q) (i j : Fin k) :
    O₁.SameCircle O₁' i j ↔ O₂.SameCircle O₂' i j := by
  have ht : O₁.turn O₁' = O₂.turn O₂' := funext fun q => by
    rw [Smoothing.turn, Smoothing.turn, h, h']
  unfold Smoothing.SameCircle
  rw [ht]
  exact exists_congr fun n => or_congr Iff.rfl (by rw [h])

/-- A labelling by labels of the boundary points that is constant along the arcs given by a
table is constant along the arcs of a smoothing with these arcs. -/
theorem portLabel_inl_pair {k : ℕ} {O O' : Smoothing k} (S : Smoothing k) (p : Fin k → Fin k)
    (hS : ∀ q, S.pair q = p q) (t : Fin k → ℕ) (lb lt : ℕ) (ht : ∀ i, t i = t (p i)) (i : Fin k) :
    portLabel (O := O) (O' := O') t lb lt (Sum.inl i) =
      portLabel (O := O) (O' := O') t lb lt (Sum.inl (S.pair i)) :=
  (ht i).trans (congrArg t (hS i).symm)

namespace ArcDiagram

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
  {O O' : ∀ i, Smoothing (ks i)}

/-- The marked point of the arc diagram at a point of the seam. -/
def seamEnd : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0) → ArcEnd ι ks k
  | Sum.inl x => x
  | Sum.inr ⟨i, Sum.inl p⟩ => Sum.inr ⟨i, p⟩
  | Sum.inr ⟨_, Sum.inr y⟩ => y.1.elim0

/-- The vertical line over a point of the seam is the vertical line over its marked point. -/
theorem seamVertex_eq_endVertex (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i))
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    D.seamVertex O O' z = D.endVertex O O' (seamEnd z) := by
  rcases z with x | ⟨i, p | y⟩
  · rfl
  · rfl
  · exact y.1.elim0

/-- The label of a place of the glued surface, for a labelling `f` of the marked points of the
arc diagram: the label of its marked point for a vertical line, `lb` for a loop of the bottom and
`lt` for a loop of the top. -/
def placeLabel (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i)) {L : Type}
    (f : ArcEnd ι ks k → L) (lb lt : L) : D.MapVertex O O' → L :=
  Sum.elim (Sum.elim (fun q => f (Sum.inl q)) (Sum.elim (fun _ => lb) fun _ => lt))
    (fun y => Sum.elim (fun p => f (Sum.inr ⟨y.1, p⟩)) (Sum.elim (fun _ => lb) fun _ => lt) y.2)

/-- The label of the vertical line over a marked point. -/
theorem placeLabel_endVertex (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i)) {L : Type}
    (f : ArcEnd ι ks k → L) (lb lt : L) (x : ArcEnd ι ks k) :
    D.placeLabel O O' f lb lt (D.endVertex O O' x) = f x := by
  rcases x with q | ⟨i, p⟩ <;> rfl

/-- **The components of a planar composition from a labelling.**  Let cobordisms `C i` between
smoothings without loops be placed into the holes of an arc diagram `D` without closed arcs.  Let
`f` be a labelling of the marked points of `D` that is constant on the components of the `C i`,
along the arcs of `D` and along the arcs of the two resulting smoothings, and that takes the
value `lb` on the closed curves of the bottom and `lt` on those of the top.  Suppose that a
function `parent` moves every marked point along an arc of `D` or inside a component of some
`C i`, or fixes it, that its `N`-th iterates are fixed points, and that two fixed points with the
same label are equal; these conditions are stated through an injective numbering `enc` of the
marked points, whose values are compared instead of the points.  Then two places of the glued
surface lie on the same component exactly when they have the same label. -/
theorem mapGlue_iff_of_label (D : ArcDiagram ι ks k) (hD : D.loops = 0)
    (hL : ∀ i, IsEmpty (O i).Loop) (hL' : ∀ i, IsEmpty (O' i).Loop)
    (C : ∀ i, Cobordism (O i) (O' i)) {L : Type} (f : ArcEnd ι ks k → L) (lb lt : L)
    (parent : ArcEnd ι ks k → ArcEnd ι ks k) (N : ℕ)
    (h1 : ∀ i p p', (C i).rel.r (Sum.inl p) (Sum.inl p') →
      f (Sum.inr ⟨i, p⟩) = f (Sum.inr ⟨i, p'⟩))
    (h2 : ∀ x, f (D.pair x) = f x)
    (h3 : ∀ (γ : D.SubstLoop fun i => (O i).toArcDiagram) z, Quotient.mk _ z = γ.1 →
      f (seamEnd z) = lb)
    (h4 : ∀ (γ : D.SubstLoop fun i => (O' i).toArcDiagram) z, Quotient.mk _ z = γ.1 →
      f (seamEnd z) = lt)
    (h5 : ∀ q, f (Sum.inl ((D.smoothing O).pair q)) = f (Sum.inl q))
    (h6 : ∀ q, f (Sum.inl ((D.smoothing O').pair q)) = f (Sum.inl q))
    {M : Type} (enc : ArcEnd ι ks k → M) (henc : Function.Injective enc)
    (hp : ∀ x, enc (parent x) = enc x ∨ enc (parent x) = enc (D.pair x) ∨
      ∃ i p p', enc x = enc (Sum.inr ⟨i, p⟩) ∧ enc (parent x) = enc (Sum.inr ⟨i, p'⟩) ∧
        (C i).rel.r (Sum.inl p) (Sum.inl p'))
    (hroot : ∀ x, enc (parent (parent^[N] x)) = enc (parent^[N] x))
    (huniq : ∀ x y, enc (parent x) = enc x → enc (parent y) = enc y → f x = f y →
      enc x = enc y)
    (u v : D.MapVertex O O') :
    (D.mapGlue C).r u v ↔ D.placeLabel O O' f lb lt u = D.placeLabel O O' f lb lt v := by
  have hloops : IsEmpty (Fin D.loops) := by
    rw [hD]
    infer_instance
  have hadj : ∀ a b, D.mapAdj C a b →
      D.placeLabel O O' f lb lt a = D.placeLabel O O' f lb lt b := by
    rintro a b (⟨i, p, p', rfl, rfl, h⟩ | ⟨x, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨i, l, rfl, rfl⟩ |
      ⟨i, l, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ |
      ⟨q, rfl, rfl⟩)
    · rcases p with p | l | l
      · rcases p' with p' | l | l
        · exact h1 i p p' h
        · exact (hL i).elim l
        · exact (hL' i).elim l
      · exact (hL i).elim l
      · exact (hL' i).elim l
    · rw [placeLabel_endVertex, placeLabel_endVertex, h2]
    · exact hloops.elim l
    · exact (hL i).elim l
    · exact (hL' i).elim l
    · rw [seamVertex_eq_endVertex, placeLabel_endVertex, h3 γ z hz]
      rfl
    · rw [seamVertex_eq_endVertex, placeLabel_endVertex, h4 γ z hz]
      rfl
    · exact (h5 q).symm
    · exact (h6 q).symm
  have hto : ∀ a b, (D.mapGlue C).r a b →
      D.placeLabel O O' f lb lt a = D.placeLabel O O' f lb lt b := by
    intro a b h
    induction h with
    | rel a b h => exact hadj a b h
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  have hiter : ∀ (n : ℕ) (x : ArcEnd ι ks k),
      (D.mapGlue C).r (D.endVertex O O' x) (D.endVertex O O' (parent^[n] x)) := by
    intro n x
    induction n with
    | zero => exact (D.mapGlue C).refl _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine (D.mapGlue C).trans ih ?_
      rcases hp (parent^[n] x) with h | h | ⟨i, p, p', hx, hx', h⟩
      · rw [henc h]
      · rw [henc h]
        exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨_, rfl, rfl⟩))
      · rw [henc hx', henc hx]
        exact Relation.EqvGen.rel _ _ (Or.inl ⟨i, Sum.inl p, Sum.inl p', rfl, rfl, h⟩)
  have hend : ∀ x y, f x = f y → (D.mapGlue C).r (D.endVertex O O' x) (D.endVertex O O' y) := by
    intro x y hxy
    have hx := hto _ _ (hiter N x)
    have hy := hto _ _ (hiter N y)
    rw [placeLabel_endVertex, placeLabel_endVertex] at hx hy
    have h := henc (huniq _ _ (hroot x) (hroot y) (hx.symm.trans (hxy.trans hy)))
    refine (D.mapGlue C).trans (hiter N x) ?_
    rw [h]
    exact (D.mapGlue C).symm (hiter N y)
  have hrep : ∀ a : D.MapVertex O O', ∃ x, (D.mapGlue C).r a (D.endVertex O O' x) := by
    rintro ((q | (l | l | γ) | (l | l | γ)) | ⟨i, p | l | l⟩)
    · exact ⟨Sum.inl q, (D.mapGlue C).refl _⟩
    · exact hloops.elim l
    · exact (hL l.1).elim l.2
    · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
      refine ⟨seamEnd z, ?_⟩
      rw [← seamVertex_eq_endVertex]
      exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨γ, z, hz, rfl, rfl⟩))))))
    · exact hloops.elim l
    · exact (hL' l.1).elim l.2
    · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
      refine ⟨seamEnd z, ?_⟩
      rw [← seamVertex_eq_endVertex]
      exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨γ, z, hz, rfl, rfl⟩)))))))
    · exact ⟨Sum.inr ⟨i, p⟩, (D.mapGlue C).refl _⟩
    · exact (hL i).elim l
    · exact (hL' i).elim l
  refine ⟨hto u v, fun h => ?_⟩
  obtain ⟨x, hx⟩ := hrep u
  obtain ⟨y, hy⟩ := hrep v
  have hx' := hto _ _ hx
  have hy' := hto _ _ hy
  rw [placeLabel_endVertex] at hx' hy'
  exact (D.mapGlue C).trans hx ((D.mapGlue C).trans (hend x y (hx'.symm.trans (h.trans hy')))
    ((D.mapGlue C).symm hy))

/-- **A planar composition from a labelling.**  Under the hypotheses of
`BarNatan.ArcDiagram.mapGlue_iff_of_label`, the cobordism obtained by placing the `C i` into the
holes of `D` is the cobordism `E` as soon as the components of `E` are the sets of ports with the
same label, its genera are those computed from the labelling, and neither `E` nor the `C i` have
closed components. -/
theorem map_eq_of_label (D : ArcDiagram ι ks k) (hD : D.loops = 0)
    (hL : ∀ i, IsEmpty (O i).Loop) (hL' : ∀ i, IsEmpty (O' i).Loop)
    (C : ∀ i, Cobordism (O i) (O' i)) {L : Type} [DecidableEq L] (f : ArcEnd ι ks k → L)
    (lb lt : L) (parent : ArcEnd ι ks k → ArcEnd ι ks k) (N : ℕ)
    (h1 : ∀ i p p', (C i).rel.r (Sum.inl p) (Sum.inl p') →
      f (Sum.inr ⟨i, p⟩) = f (Sum.inr ⟨i, p'⟩))
    (h2 : ∀ x, f (D.pair x) = f x)
    (h3 : ∀ (γ : D.SubstLoop fun i => (O i).toArcDiagram) z, Quotient.mk _ z = γ.1 →
      f (seamEnd z) = lb)
    (h4 : ∀ (γ : D.SubstLoop fun i => (O' i).toArcDiagram) z, Quotient.mk _ z = γ.1 →
      f (seamEnd z) = lt)
    (h5 : ∀ q, f (Sum.inl ((D.smoothing O).pair q)) = f (Sum.inl q))
    (h6 : ∀ q, f (Sum.inl ((D.smoothing O').pair q)) = f (Sum.inl q))
    {M : Type} (enc : ArcEnd ι ks k → M) (henc : Function.Injective enc)
    (hp : ∀ x, enc (parent x) = enc x ∨ enc (parent x) = enc (D.pair x) ∨
      ∃ i p p', enc x = enc (Sum.inr ⟨i, p⟩) ∧ enc (parent x) = enc (Sum.inr ⟨i, p'⟩) ∧
        (C i).rel.r (Sum.inl p) (Sum.inl p'))
    (hroot : ∀ x, enc (parent (parent^[N] x)) = enc (parent^[N] x))
    (huniq : ∀ x y, enc (parent x) = enc x → enc (parent y) = enc y → f x = f y →
      enc x = enc y)
    (E : Cobordism (D.smoothing O) (D.smoothing O'))
    (hrel : ∀ x y, E.rel.r x y ↔ D.placeLabel O O' f lb lt (D.outPort O O' x) =
      D.placeLabel O O' f lb lt (D.outPort O O' y))
    (hgenus : ∀ x, D.mapGenus C (Finset.univ.filter fun v =>
      D.placeLabel O O' f lb lt (D.outPort O O' x) = D.placeLabel O O' f lb lt v) = E.genus x)
    (hclosed : E.closed = 0) (hC : ∀ i, (C i).closed = 0) : D.map C = E := by
  have key := D.mapGlue_iff_of_label hD hL hL' C f lb lt parent N h1 h2 h3 h4 h5 h6 enc henc hp
    hroot huniq
  refine Cobordism.ext' (fun x y => (key _ _).trans (hrel x y).symm) (fun x => ?_) ?_
  · refine Eq.trans ?_ (hgenus x)
    change D.mapGenus C (D.mapCls C (D.outPort O O' x)) = _
    refine congrArg (D.mapGenus C) (Finset.filter_congr fun v _ => key _ _)
  · rw [hclosed]
    exact Finset.sum_eq_zero fun i _ => hC i

/-- The genus that `BarNatan.ArcDiagram.mapGenus` gives to the set of places with the label `l`,
computed from tables: a labelling `f` of the marked points of the diagram, the labels `lb` and
`lt` of the loops of the bottom and of the top of the result, smoothings `P` and `P'` with the
arcs of the bottom and of the top, and the numbers `nb` and `nt` of their loops. -/
def labelGenus (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    (f : ArcEnd ι ks k → ℕ) (lb lt : ℕ) (P P' : Smoothing k) (nb nt l : ℕ) : ℕ :=
  (1 - ((((Finset.univ.filter fun q : Fin k => l = f (Sum.inl q)).card / 2 : ℕ) : ℤ) +
      (∑ i, ((Finset.univ.filter fun p : Port (O i) (O' i) =>
          l = D.placeLabel O O' f lb lt (D.holePort O O' i p)).image (C i).cls).sum
        fun r => partWeight (O i) (O' i) (r.sup (C i).genus) r) +
      ((((Finset.univ.filter fun q : Fin k => l = f (Sum.inl q)).image fun i =>
          Finset.univ.filter (P.SameCircle P' i)).card +
        ((if l = lb then nb else 0) + if l = lt then nt else 0) : ℕ) : ℤ)) / 2).toNat

/-- The genus of the set of places with a given label, from tables. -/
theorem mapGenus_filter_placeLabel (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    (f : ArcEnd ι ks k → ℕ) (lb lt : ℕ) (P P' : Smoothing k)
    (hP : ∀ q, (D.smoothing O).pair q = P.pair q)
    (hP' : ∀ q, (D.smoothing O').pair q = P'.pair q) (nb nt : ℕ)
    (hnb : Fintype.card (D.smoothing O).Loop = nb)
    (hnt : Fintype.card (D.smoothing O').Loop = nt) (l : ℕ) :
    D.mapGenus C (Finset.univ.filter fun v => l = D.placeLabel O O' f lb lt v) =
      D.labelGenus C f lb lt P P' nb nt l := by
  have hpts : (Finset.univ.filter fun i : Fin k => (Sum.inl i : Port (D.smoothing O)
      (D.smoothing O')) ∈ Finset.univ.filter fun x => D.outPort O O' x ∈
        Finset.univ.filter fun v => l = D.placeLabel O O' f lb lt v) =
      Finset.univ.filter fun q : Fin k => l = f (Sum.inl q) :=
    Finset.filter_congr fun i _ => by
      rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨fun h => h.2.2, fun h => ⟨Finset.mem_univ _, Finset.mem_univ _, h⟩⟩
  have hloops : (Finset.univ.filter fun x : (D.smoothing O).Loop ⊕ (D.smoothing O').Loop =>
      (Sum.inr x : Port (D.smoothing O) (D.smoothing O')) ∈ Finset.univ.filter fun x =>
        D.outPort O O' x ∈ Finset.univ.filter fun v => l = D.placeLabel O O' f lb lt v).card =
      (if l = lb then nb else 0) + if l = lt then nt else 0 := by
    rw [Finset.card_filter, Fintype.sum_sum_type, ← hnb, ← hnt]
    have e1 : ∀ a : (D.smoothing O).Loop, ((Sum.inr (Sum.inl a) : Port (D.smoothing O)
        (D.smoothing O')) ∈ Finset.univ.filter fun x => D.outPort O O' x ∈
          Finset.univ.filter fun v => l = D.placeLabel O O' f lb lt v) ↔ l = lb := fun a => by
      rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨fun h => h.2.2, fun h => ⟨Finset.mem_univ _, Finset.mem_univ _, h⟩⟩
    have e2 : ∀ a : (D.smoothing O').Loop, ((Sum.inr (Sum.inr a) : Port (D.smoothing O)
        (D.smoothing O')) ∈ Finset.univ.filter fun x => D.outPort O O' x ∈
          Finset.univ.filter fun v => l = D.placeLabel O O' f lb lt v) ↔ l = lt := fun a => by
      rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨fun h => h.2.2, fun h => ⟨Finset.mem_univ _, Finset.mem_univ _, h⟩⟩
    simp only [e1, e2, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    split_ifs <;> simp
  have hw : D.mapWeight C (Finset.univ.filter fun v => l = D.placeLabel O O' f lb lt v) =
      ∑ i, ((Finset.univ.filter fun p : Port (O i) (O' i) =>
          l = D.placeLabel O O' f lb lt (D.holePort O O' i p)).image (C i).cls).sum
        fun r => partWeight (O i) (O' i) (r.sup (C i).genus) r := by
    unfold mapWeight
    refine Finset.sum_congr rfl fun i _ => ?_
    have hf : (Finset.univ.filter fun p : Port (O i) (O' i) => D.holePort O O' i p ∈
        Finset.univ.filter fun v => l = D.placeLabel O O' f lb lt v) =
        Finset.univ.filter fun p : Port (O i) (O' i) =>
          l = D.placeLabel O O' f lb lt (D.holePort O O' i p) :=
      Finset.filter_congr fun p _ => by
        rw [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
    rw [hf]
  have hcirc : circleCount (D.smoothing O) (D.smoothing O') (Finset.univ.filter fun x =>
      D.outPort O O' x ∈ Finset.univ.filter fun v => l = D.placeLabel O O' f lb lt v) =
      ((Finset.univ.filter fun q : Fin k => l = f (Sum.inl q)).image fun i =>
          Finset.univ.filter (P.SameCircle P' i)).card +
        ((if l = lb then nb else 0) + if l = lt then nt else 0) := by
    unfold circleCount
    rw [hpts, hloops]
    refine congrArg (fun s : Finset (Finset (Fin k)) => s.card + _) ?_
    exact Finset.image_congr fun i _ => Finset.filter_congr fun j _ =>
      Smoothing.sameCircle_congr hP hP' i j
  unfold mapGenus mapEuler labelGenus
  rw [hw, hcirc]
  unfold pointCount
  rw [hpts]

/-- **A planar composition from a labelling and tables.**  A form of
`BarNatan.ArcDiagram.map_eq_of_label` for genus-`0` results, in which everything that depends on
one of the two resulting smoothings alone enters as a hypothesis, to be proved once for that
smoothing: its arcs (those of `P`, `P'`), the number of its loops (`nb`, `nt`) and a condition
`Lb`, `Lt` satisfied by the marked points on its closed curves.  The remaining hypotheses are
finite checks on the labelling `f`, whose values on the boundary points are given by `t` and
are smaller than `n`: the labelling is constant on the components of the `C i`, along the arcs
of the diagram and of `P`, `P'`, it is `lb` and `lt` on the closed curves, its fibres are
spanned by the forest `parent`, and each of the labels below `n` gets the genus `0`. -/
theorem map_eq_ofLabel_of_tables (D : ArcDiagram ι ks k) (hD : D.loops = 0)
    (hL : ∀ i, IsEmpty (O i).Loop) (hL' : ∀ i, IsEmpty (O' i).Loop)
    (C : ∀ i, Cobordism (O i) (O' i)) (f : ArcEnd ι ks k → ℕ) (lb lt : ℕ)
    (parent : ArcEnd ι ks k → ArcEnd ι ks k) (N : ℕ) (P P' : Smoothing k)
    (hP : ∀ q, (D.smoothing O).pair q = P.pair q)
    (hP' : ∀ q, (D.smoothing O').pair q = P'.pair q) (nb nt : ℕ)
    (hnb : Fintype.card (D.smoothing O).Loop = nb)
    (hnt : Fintype.card (D.smoothing O').Loop = nt) (Lb Lt : ArcEnd ι ks k → Prop)
    (hLb : ∀ (γ : D.SubstLoop fun i => (O i).toArcDiagram) z, Quotient.mk _ z = γ.1 →
      Lb (seamEnd z))
    (hLt : ∀ (γ : D.SubstLoop fun i => (O' i).toArcDiagram) z, Quotient.mk _ z = γ.1 →
      Lt (seamEnd z))
    (h1 : ∀ i p p', (C i).rel.r (Sum.inl p) (Sum.inl p') →
      f (Sum.inr ⟨i, p⟩) = f (Sum.inr ⟨i, p'⟩))
    (h2 : ∀ x, f (D.pair x) = f x) (h3 : ∀ x, Lb x → f x = lb) (h4 : ∀ x, Lt x → f x = lt)
    (h5 : ∀ q, f (Sum.inl (P.pair q)) = f (Sum.inl q))
    (h6 : ∀ q, f (Sum.inl (P'.pair q)) = f (Sum.inl q))
    {M : Type} (enc : ArcEnd ι ks k → M) (henc : Function.Injective enc)
    (hp : ∀ x, enc (parent x) = enc x ∨ enc (parent x) = enc (D.pair x) ∨
      ∃ i p p', enc x = enc (Sum.inr ⟨i, p⟩) ∧ enc (parent x) = enc (Sum.inr ⟨i, p'⟩) ∧
        (C i).rel.r (Sum.inl p) (Sum.inl p'))
    (hroot : ∀ x, enc (parent (parent^[N] x)) = enc (parent^[N] x))
    (huniq : ∀ x y, enc (parent x) = enc x → enc (parent y) = enc y → f x = f y →
      enc x = enc y)
    (t : Fin k → ℕ) (ht : ∀ q, f (Sum.inl q) = t q) (n : ℕ) (hn : ∀ q, t q < n)
    (hnb' : nb = 0 ∨ lb < n) (hnt' : nt = 0 ∨ lt < n)
    (hg : ∀ l < n, D.labelGenus C f lb lt P P' nb nt l = 0) (hC : ∀ i, (C i).closed = 0)
    (h : ∀ i, portLabel (O := D.smoothing O) (O' := D.smoothing O') t lb lt (Sum.inl i) =
      portLabel t lb lt (Sum.inl ((D.smoothing O).pair i)))
    (h' : ∀ i, portLabel (O := D.smoothing O) (O' := D.smoothing O') t lb lt (Sum.inl i) =
      portLabel t lb lt (Sum.inl ((D.smoothing O').pair i))) :
    D.map C = Cobordism.ofLabel (portLabel t lb lt) h h' := by
  have key : ∀ x, D.placeLabel O O' f lb lt (D.outPort O O' x) = portLabel t lb lt x := by
    rintro (q | l | l)
    · exact ht q
    · rfl
    · rfl
  refine D.map_eq_of_label hD hL hL' C f lb lt parent N h1 h2
    (fun γ z hz => h3 _ (hLb γ z hz)) (fun γ z hz => h4 _ (hLt γ z hz))
    (fun q => (congrArg (fun j => f (Sum.inl j)) (hP q)).trans (h5 q))
    (fun q => (congrArg (fun j => f (Sum.inl j)) (hP' q)).trans (h6 q))
    enc henc hp hroot huniq _ (fun x y => ?_) (fun x => ?_) rfl hC
  · rw [key, key]
    exact Iff.rfl
  · rw [D.mapGenus_filter_placeLabel C f lb lt P P' hP hP' nb nt hnb hnt, key]
    refine hg _ ?_
    rcases x with q | l | l
    · exact hn q
    · exact hnb'.resolve_left fun h0 => (Fintype.card_pos_iff.2 ⟨l⟩).ne' (hnb.trans h0)
    · exact hnt'.resolve_left fun h0 => (Fintype.card_pos_iff.2 ⟨l⟩).ne' (hnt.trans h0)

end ArcDiagram

end BarNatan
