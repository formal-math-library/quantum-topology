/-
The interchange law of planar and vertical composition of cobordisms.
-/
import Canon.BarNatan.PlanarComposition
import Canon.Lemmas.BarNatan.Genus
import Canon.Lemmas.BarNatan.PlanarGenus
import Canon.Lemmas.BarNatan.TwoStage
import Canon.Lemmas.BarNatan.Through

/-!
# Planar composition and vertical composition

Cobordisms `C i : O i → O' i` and `C' i : O' i → O'' i` placed into the holes of an arc diagram
`D` can be composed in two orders: hole by hole first, or level by level first.  Both give the
surface made of all the `C i` at the lower level, all the `C' i` at the upper level, the curtains
over the arcs of `D` and the cylinders over its closed arcs at both levels.

This file compares the components of the two results
(`BarNatan.ArcDiagram.map_comp_rel`), their genera (`BarNatan.ArcDiagram.map_comp_genus`) and
the genera of the closed components that the composition creates
(`BarNatan.ArcDiagram.glueGenus_map_of_hole`); `BarNatan.ArcDiagram.map_comp_of_weight` puts
these together.  The genera are compared under the hypothesis that the weight of a component
of a planar composite is the sum of the weights of its pieces.

## Outline

* `BarNatan.ArcDiagram.exists_mapGlue_seamVertex`: the vertical line over a marked point lies on
  the component of a vertical line over the outer circle, or of a closed curve of the bottom of
  the result.
* `BarNatan.ArcDiagram.levelGlue`: the components of the surface with two levels, whose places
  are those of the two levels.  `BarNatan.ArcDiagram.glue_iff_levelGlue` identifies them with the
  components of the composite of the two levels.
* `BarNatan.ArcDiagram.holeGlue`: the components of the surface of the stacks, whose places are
  those of the result together with the ports of the stacks in the holes.  Gluing in two stages
  identifies them with the components of the composites placed into the holes
  (`BarNatan.ArcDiagram.mapGlue_comp_iff_holeGlue`), and
  `BarNatan.ArcDiagram.holeGlue_iff_levelGlue` compares the two surfaces.
* `BarNatan.Cobordism.sum_weightIn_of_link` adds up the weights of the components of one
  cobordism along the components of another.  With it the weight of a component of either
  result is the sum `BarNatan.ArcDiagram.levelWeight` of the weights of the components of the
  `C i` and of the `C' i` on the corresponding component of the surface with two levels
  (`BarNatan.ArcDiagram.glueWeight_map`, `BarNatan.ArcDiagram.mapWeight_comp`).
-/

namespace BarNatan

/-- A function that is constant along the arcs and across the seam crossings is constant on the
curves made of them. -/
theorem curveSetoid_eq_of_forall {Z L : Type*} [Finite Z] {a b : Z → Z}
    (ha : Function.Involutive a) (hb : Function.Involutive b) (f : Z → L)
    (hfa : ∀ z, f (a z) = f z) (hfb : ∀ z, f (b z) = f z) {x y : Z}
    (h : (curveSetoid ha hb).r x y) : f x = f y := by
  have key : ∀ x y, (throughPerm ha hb).SameCycle x y → f x = f y := by
    intro x y hxy
    obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, throughPerm_apply, hfa, hfb]
      exact ih ⟨n, rfl⟩
  rcases h with h | h
  · exact key x y h
  · exact (hfb x).symm.trans (key (b x) y h)

namespace ArcDiagram

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

section Walk

variable {O O' : ∀ i, Smoothing (ks i)}

/-- A marked point lies on a closed curve of the smoothing placed into an arc diagram, or on a
curve that ends on the outer circle. -/
theorem exists_substLoop_or_outer (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i))
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    (∃ γ : D.SubstLoop fun i => (O i).toArcDiagram, Quotient.mk _ z = γ.1) ∨
      ∃ q : Fin k, (curveSetoid (substArc_involutive D fun i => (O i).toArcDiagram)
        substSeam_involutive).r z (Sum.inl (Sum.inl q)) := by
  by_cases h : ∀ x, Quotient.mk (curveSetoid (substArc_involutive D fun i => (O i).toArcDiagram)
      substSeam_involutive) x = Quotient.mk _ z → substSeam x ≠ x
  · exact Or.inl ⟨⟨Quotient.mk _ z, h⟩, rfl⟩
  · right
    push Not at h
    obtain ⟨x, hx, hfix⟩ := h
    rcases x with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
    · exact ⟨q, Quotient.exact hx.symm⟩
    · exact absurd hfix Sum.inr_ne_inl
    · exact absurd hfix Sum.inl_ne_inr
    · exact y.1.elim0

/-- The vertical line over a marked point lies on the component of a vertical line over the
outer circle, or of a closed curve of the bottom of the result. -/
theorem exists_mapGlue_seamVertex (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    (∃ q : Fin k, (D.mapGlue C).r (D.outPort O O' (Sum.inl q)) (D.seamVertex O O' z)) ∨
      ∃ γ : D.SubstLoop fun i => (O i).toArcDiagram,
        (D.mapGlue C).r (D.botLoop O O' (Sum.inr (Sum.inr γ))) (D.seamVertex O O' z) := by
  rcases D.exists_substLoop_or_outer O z with ⟨γ, hγ⟩ | ⟨q, hq⟩
  · exact Or.inr ⟨γ, Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨γ, z, hγ, rfl, rfl⟩)⟩
  · exact Or.inl ⟨q, (D.mapGlue C).symm (D.mapGlue_seamVertex_of_curveSetoid C hq)⟩

end Walk

section Level

variable {O O' O'' : ∀ i, Smoothing (ks i)}

/-- The adjacency of the surface with two levels: the cobordisms `C i` placed into the holes of
`D` at the lower level, the cobordisms `C' i` at the upper level.  Two places are adjacent when
they are adjacent places of one level, or when they are the same vertical line over the outer
circle, or the same closed curve of the middle smoothing, seen from the two levels. -/
def levelAdj (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    (C' : ∀ i, Cobordism (O' i) (O'' i)) (u v : D.MapVertex O O' ⊕ D.MapVertex O' O'') : Prop :=
  (∃ a b, u = Sum.inl a ∧ v = Sum.inl b ∧ D.mapAdj C a b) ∨
  (∃ a b, u = Sum.inr a ∧ v = Sum.inr b ∧ D.mapAdj C' a b) ∨
  (∃ q : Fin k, u = Sum.inl (D.outPort O O' (Sum.inl q)) ∧
    v = Sum.inr (D.outPort O' O'' (Sum.inl q))) ∨
  ∃ l : D.SmoothingLoop O', u = Sum.inl (D.topLoop O O' l) ∧ v = Sum.inr (D.botLoop O' O'' l)

/-- Two places of the surface with two levels are related when they lie on the same component. -/
def levelGlue (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    (C' : ∀ i, Cobordism (O' i) (O'' i)) : Setoid (D.MapVertex O O' ⊕ D.MapVertex O' O'') :=
  Relation.EqvGen.setoid (D.levelAdj C C')

variable (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
  (C' : ∀ i, Cobordism (O' i) (O'' i))

/-- Places on one component of the lower level lie on one component of the whole. -/
theorem levelGlue_inl {a b : D.MapVertex O O'} (h : (D.mapGlue C).r a b) :
    (D.levelGlue C C').r (Sum.inl a) (Sum.inl b) :=
  Relation.EqvGen.map_of_forall (fun a => (Sum.inl a : D.MapVertex O O' ⊕ D.MapVertex O' O''))
    (fun a b hab => Relation.EqvGen.rel _ _ (Or.inl ⟨a, b, rfl, rfl, hab⟩)) h

/-- Places on one component of the upper level lie on one component of the whole. -/
theorem levelGlue_inr {a b : D.MapVertex O' O''} (h : (D.mapGlue C').r a b) :
    (D.levelGlue C C').r (Sum.inr a) (Sum.inr b) :=
  Relation.EqvGen.map_of_forall (fun a => (Sum.inr a : D.MapVertex O O' ⊕ D.MapVertex O' O''))
    (fun a b hab => Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨a, b, rfl, rfl, hab⟩))) h

/-- The vertical line over a point of the outer circle, seen from the two levels. -/
theorem levelGlue_outer (q : Fin k) :
    (D.levelGlue C C').r (Sum.inl (D.outPort O O' (Sum.inl q)))
      (Sum.inr (D.outPort O' O'' (Sum.inl q))) :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inl ⟨q, rfl, rfl⟩)))

/-- A closed curve of the middle smoothing, seen from the two levels. -/
theorem levelGlue_loop (l : D.SmoothingLoop O') :
    (D.levelGlue C C').r (Sum.inl (D.topLoop O O' l)) (Sum.inr (D.botLoop O' O'' l)) :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr ⟨l, rfl, rfl⟩)))

/-- **The vertical line over a marked point, seen from the two levels.**  The point lies on a
curve of the middle smoothing, which is closed or ends on the outer circle. -/
theorem levelGlue_seamVertex (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    (D.levelGlue C C').r (Sum.inl (D.seamVertex O O' z)) (Sum.inr (D.seamVertex O' O'' z)) := by
  rcases D.exists_substLoop_or_outer O' z with ⟨γ, hγ⟩ | ⟨q, hq⟩
  · have h1 : (D.mapGlue C).r (D.seamVertex O O' z) (D.topLoop O O' (Sum.inr (Sum.inr γ))) :=
      (D.mapGlue C).symm (Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inl ⟨γ, z, hγ, rfl, rfl⟩))
    have h2 : (D.mapGlue C').r (D.botLoop O' O'' (Sum.inr (Sum.inr γ))) (D.seamVertex O' O'' z) :=
      Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inl ⟨γ, z, hγ, rfl, rfl⟩)
    exact (D.levelGlue C C').trans (D.levelGlue_inl C C' h1)
      ((D.levelGlue C C').trans (D.levelGlue_loop C C' _) (D.levelGlue_inr C C' h2))
  · have h1 := D.mapGlue_seamVertex_of_curveSetoid' C hq
    have h2 := (D.mapGlue C').symm (D.mapGlue_seamVertex_of_curveSetoid C' hq)
    exact (D.levelGlue C C').trans (D.levelGlue_inl C C' h1)
      ((D.levelGlue C C').trans (D.levelGlue_outer C C' q) (D.levelGlue_inr C C' h2))

/-- A port of the stack of the two composed levels, as a place of the surface with two levels:
the loops of the middle smoothing are seen from the lower level. -/
def levelMid (D : ArcDiagram ι ks k) (O O' O'' : ∀ i, Smoothing (ks i)) :
    Cobordism.Mid (D.smoothing O) (D.smoothing O') (D.smoothing O'') →
      D.MapVertex O O' ⊕ D.MapVertex O' O''
  | Sum.inl q => Sum.inl (D.outPort O O' (Sum.inl q))
  | Sum.inr (Sum.inl l) => Sum.inl (D.botLoop O O' l)
  | Sum.inr (Sum.inr (Sum.inl l)) => Sum.inl (D.topLoop O O' l)
  | Sum.inr (Sum.inr (Sum.inr l)) => Sum.inr (D.topLoop O' O'' l)

/-- A port of the lower level in the stack is that port of the lower level. -/
theorem levelMid_lowPort (p : Port (D.smoothing O) (D.smoothing O')) :
    D.levelMid O O' O'' (Cobordism.lowPort (D.smoothing O'') p) = Sum.inl (D.outPort O O' p) := by
  rcases p with q | l | l <;> rfl

/-- A port of the upper level in the stack lies on the component of that port of the upper
level. -/
theorem levelGlue_levelMid_upPort (p : Port (D.smoothing O') (D.smoothing O'')) :
    (D.levelGlue C C').r (D.levelMid O O' O'' (Cobordism.upPort (D.smoothing O) p))
      (Sum.inr (D.outPort O' O'' p)) := by
  rcases p with q | l | l
  · exact D.levelGlue_outer C C' q
  · exact D.levelGlue_loop C C' l
  · exact (D.levelGlue C C').refl _

/-- Ports glued in the stack of the two composed levels lie on one component of the surface with
two levels. -/
theorem levelGlue_of_glue {m m' : Cobordism.Mid (D.smoothing O) (D.smoothing O') (D.smoothing O'')}
    (h : ((D.map C).glue (D.map C')).r m m') :
    (D.levelGlue C C').r (D.levelMid O O' O'' m) (D.levelMid O O' O'' m') := by
  refine Relation.EqvGen.map_of_forall (D.levelMid O O' O'') (fun m m' hmm => ?_) h
  rcases hmm with ⟨p, hp, p', hp', hr⟩ | ⟨p, hp, p', hp', hr⟩
  · rw [Cobordism.eq_lowPort_of_mem_asLow hp, Cobordism.eq_lowPort_of_mem_asLow hp',
      levelMid_lowPort, levelMid_lowPort]
    exact D.levelGlue_inl C C' hr
  · rw [Cobordism.eq_upPort_of_mem_asUp hp, Cobordism.eq_upPort_of_mem_asUp hp']
    exact (D.levelGlue C C').trans (D.levelGlue_levelMid_upPort C C' p)
      ((D.levelGlue C C').trans (D.levelGlue_inr C C' hr)
        ((D.levelGlue C C').symm (D.levelGlue_levelMid_upPort C C' p')))

/-- **The components of the composite of the two levels** are those of the surface with two
levels. -/
theorem glue_iff_levelGlue (m m' : Cobordism.Mid (D.smoothing O) (D.smoothing O')
    (D.smoothing O'')) :
    ((D.map C).glue (D.map C')).r m m' ↔
      (D.levelGlue C C').r (D.levelMid O O' O'' m) (D.levelMid O O' O'' m') := by
  refine ⟨D.levelGlue_of_glue C C', fun h => ?_⟩
  choose rep hrep using D.exists_mapGlue_outPort C
  choose rep' hrep' using D.exists_mapGlue_outPort C'
  replace hrep := fun u => (D.mapGlue C).symm (hrep u)
  replace hrep' := fun u => (D.mapGlue C').symm (hrep' u)
  have hlow : ∀ x, ((D.map C).glue (D.map C')).r
      (Cobordism.lowPort (D.smoothing O'') (rep (D.outPort O O' x)))
      (Cobordism.lowPort (D.smoothing O'') x) := fun x =>
    Cobordism.glue_lowPort (D.map C) (D.map C') (hrep (D.outPort O O' x))
  have hup : ∀ x, ((D.map C).glue (D.map C')).r
      (Cobordism.upPort (D.smoothing O) (rep' (D.outPort O' O'' x)))
      (Cobordism.upPort (D.smoothing O) x) := fun x =>
    Cobordism.glue_upPort (D.map C) (D.map C') (hrep' (D.outPort O' O'' x))
  let lab : D.MapVertex O O' ⊕ D.MapVertex O' O'' → Quotient ((D.map C).glue (D.map C')) :=
    Sum.elim (fun u => Quotient.mk _ (Cobordism.lowPort (D.smoothing O'') (rep u)))
      (fun u => Quotient.mk _ (Cobordism.upPort (D.smoothing O) (rep' u)))
  have hlab : ∀ u v, D.levelAdj C C' u v → lab u = lab v := by
    rintro u v (⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩ | ⟨q, rfl, rfl⟩ | ⟨l, rfl, rfl⟩)
    · exact Quotient.sound (Cobordism.glue_lowPort (D.map C) (D.map C')
        ((D.mapGlue C).trans (hrep a) ((D.mapGlue C).trans (Relation.EqvGen.rel _ _ hab)
          ((D.mapGlue C).symm (hrep b)))))
    · exact Quotient.sound (Cobordism.glue_upPort (D.map C) (D.map C')
        ((D.mapGlue C').trans (hrep' a) ((D.mapGlue C').trans (Relation.EqvGen.rel _ _ hab)
          ((D.mapGlue C').symm (hrep' b)))))
    · exact Quotient.sound (((D.map C).glue (D.map C')).trans (hlow (Sum.inl q))
        (((D.map C).glue (D.map C')).symm (hup (Sum.inl q))))
    · exact Quotient.sound (((D.map C).glue (D.map C')).trans (hlow (Sum.inr (Sum.inr l)))
        (((D.map C).glue (D.map C')).symm (hup (Sum.inr (Sum.inl l)))))
  have hmid : ∀ m, lab (D.levelMid O O' O'' m) = Quotient.mk _ m := by
    rintro (q | l | l | l)
    · exact Quotient.sound (hlow (Sum.inl q))
    · exact Quotient.sound (hlow (Sum.inr (Sum.inl l)))
    · exact Quotient.sound (hlow (Sum.inr (Sum.inr l)))
    · exact Quotient.sound (hup (Sum.inr (Sum.inr l)))
  have h1 := Relation.EqvGen.eq_of_forall_eq lab hlab h
  rw [hmid, hmid] at h1
  exact Quotient.exact h1

/-- The adjacencies of the places of the surface obtained by placing cobordisms into the holes
of `D` other than lying on one component of a cobordism in a hole: the curtains over the arcs of
`D`, the cylinders over its closed arcs, and the attachments of the ports of the result. -/
def mapAdjRest (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i)) (u v : D.MapVertex O O') :
    Prop :=
  (∃ x, u = D.endVertex O O' x ∧ v = D.endVertex O O' (D.pair x)) ∨
  (∃ l : Fin D.loops, u = D.botLoop O O' (Sum.inl l) ∧ v = D.topLoop O O' (Sum.inl l)) ∨
  (∃ i, ∃ l : (O i).Loop, u = D.botLoop O O' (Sum.inr (Sum.inl ⟨i, l⟩)) ∧
    v = D.holePort O O' i (Sum.inr (Sum.inl l))) ∨
  (∃ i, ∃ l : (O' i).Loop, u = D.topLoop O O' (Sum.inr (Sum.inl ⟨i, l⟩)) ∧
    v = D.holePort O O' i (Sum.inr (Sum.inr l))) ∨
  (∃ γ : D.SubstLoop fun i => (O i).toArcDiagram, ∃ z, Quotient.mk _ z = γ.1 ∧
    u = D.botLoop O O' (Sum.inr (Sum.inr γ)) ∧ v = D.seamVertex O O' z) ∨
  (∃ γ : D.SubstLoop fun i => (O' i).toArcDiagram, ∃ z, Quotient.mk _ z = γ.1 ∧
    u = D.topLoop O O' (Sum.inr (Sum.inr γ)) ∧ v = D.seamVertex O O' z) ∨
  (∃ q, u = D.outPort O O' (Sum.inl q) ∧
    v = D.outPort O O' (Sum.inl ((D.smoothing O).pair q))) ∨
  ∃ q, u = D.outPort O O' (Sum.inl q) ∧ v = D.outPort O O' (Sum.inl ((D.smoothing O').pair q))

/-- The adjacency of the surface obtained by placing the stacks of the `C i` and the `C' i` into
the holes of `D`, on the places of the result together with the ports of all the stacks: the
adjacencies outside the holes, the adjacencies inside each stack, and each port of a composite in
a hole joined to its place in the stack. -/
def holeAdj (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    (C' : ∀ i, Cobordism (O' i) (O'' i)) :
    (D.MapVertex O O'' ⊕ Σ i, Cobordism.Mid (O i) (O' i) (O'' i)) →
      (D.MapVertex O O'' ⊕ Σ i, Cobordism.Mid (O i) (O' i) (O'' i)) → Prop :=
  Relation.totalRel (D.mapAdjRest O O'') (fun i => (C i).glueAdj (C' i))
    (fun i => Cobordism.keepPort (O' i)) (fun i => D.holePort O O'' i)

/-- Two places of the surface obtained by placing the stacks into the holes are related when they
lie on the same component. -/
def holeGlue (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    (C' : ∀ i, Cobordism (O' i) (O'' i)) :
    Setoid (D.MapVertex O O'' ⊕ Σ i, Cobordism.Mid (O i) (O' i) (O'' i)) :=
  Relation.EqvGen.setoid (D.holeAdj C C')

/-- **Gluing in two stages.**  The components of the surface obtained by placing the composites
into the holes are those of the surface obtained by placing the stacks into the holes. -/
theorem mapGlue_comp_iff_holeGlue (u v : D.MapVertex O O'') :
    (D.mapGlue fun i => (C i).comp (C' i)).r u v ↔
      (D.holeGlue C C').r (Sum.inl u) (Sum.inl v) := by
  have hrel : D.mapAdj (fun i => (C i).comp (C' i)) =
      Relation.stageRel (D.mapAdjRest O O'') (fun i => (C i).glueAdj (C' i))
        (fun i => Cobordism.keepPort (O' i)) (fun i => D.holePort O O'' i) := by
    funext u v
    exact propext or_comm
  change Relation.EqvGen (D.mapAdj fun i => (C i).comp (C' i)) u v ↔ _
  rw [hrel]
  exact Relation.eqvGen_twoStage_iff _ _ _ _ u v

/-- An adjacency outside the holes, in the surface of the stacks. -/
theorem holeGlue_inl {u v : D.MapVertex O O''} (h : D.mapAdjRest O O'' u v) :
    (D.holeGlue C C').r (Sum.inl u) (Sum.inl v) :=
  Relation.EqvGen.rel _ _ (Relation.totalRel_inl _ _ _ _ h)

/-- Ports glued in the stack of a hole lie on one component of the surface of the stacks. -/
theorem holeGlue_inr {i : ι} {m m' : Cobordism.Mid (O i) (O' i) (O'' i)}
    (h : ((C i).glue (C' i)).r m m') : (D.holeGlue C C').r (Sum.inr ⟨i, m⟩) (Sum.inr ⟨i, m'⟩) :=
  Relation.eqvGen_totalRel_inr _ _ _ _ h

/-- A port of the composite in a hole lies on the component of its place in the stack. -/
theorem holeGlue_port (i : ι) (p : Port (O i) (O'' i)) :
    (D.holeGlue C C').r (Sum.inl (D.holePort O O'' i p))
      (Sum.inr ⟨i, Cobordism.keepPort (O' i) p⟩) :=
  Relation.EqvGen.rel _ _ (Relation.totalRel_port (D.mapAdjRest O O'')
    (fun i => (C i).glueAdj (C' i)) (fun i => Cobordism.keepPort (O' i))
    (fun i => D.holePort O O'' i) i p)

/-- A port of the stack in the hole `i`, as a place of the surface with two levels: the loops of
the middle smoothing are seen from the lower level. -/
def levelHole (D : ArcDiagram ι ks k) (O O' O'' : ∀ i, Smoothing (ks i)) (i : ι) :
    Cobordism.Mid (O i) (O' i) (O'' i) → D.MapVertex O O' ⊕ D.MapVertex O' O''
  | Sum.inl a => Sum.inl (D.holePort O O' i (Sum.inl a))
  | Sum.inr (Sum.inl l) => Sum.inl (D.holePort O O' i (Sum.inr (Sum.inl l)))
  | Sum.inr (Sum.inr (Sum.inl l)) => Sum.inl (D.holePort O O' i (Sum.inr (Sum.inr l)))
  | Sum.inr (Sum.inr (Sum.inr l)) => Sum.inr (D.holePort O' O'' i (Sum.inr (Sum.inr l)))

/-- A port of the lower cobordism in a hole is that port at the lower level. -/
theorem levelHole_lowPort (i : ι) (p : Port (O i) (O' i)) :
    D.levelHole O O' O'' i (Cobordism.lowPort (O'' i) p) = Sum.inl (D.holePort O O' i p) := by
  rcases p with a | l | l <;> rfl

/-- A port of the upper cobordism in a hole lies on the component of that port at the upper
level. -/
theorem levelGlue_levelHole_upPort (i : ι) (p : Port (O' i) (O'' i)) :
    (D.levelGlue C C').r (D.levelHole O O' O'' i (Cobordism.upPort (O i) p))
      (Sum.inr (D.holePort O' O'' i p)) := by
  rcases p with a | l | l
  · exact D.levelGlue_seamVertex C C' (Sum.inr ⟨i, Sum.inl a⟩)
  · have h1 : (D.mapGlue C).r (D.holePort O O' i (Sum.inr (Sum.inr l)))
        (D.topLoop O O' (Sum.inr (Sum.inl ⟨i, l⟩))) :=
      (D.mapGlue C).symm (Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inl ⟨i, l, rfl, rfl⟩))
    have h2 : (D.mapGlue C').r (D.botLoop O' O'' (Sum.inr (Sum.inl ⟨i, l⟩)))
        (D.holePort O' O'' i (Sum.inr (Sum.inl l))) :=
      Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, l, rfl, rfl⟩)
    exact (D.levelGlue C C').trans (D.levelGlue_inl C C' h1)
      ((D.levelGlue C C').trans (D.levelGlue_loop C C' _) (D.levelGlue_inr C C' h2))
  · exact (D.levelGlue C C').refl _

/-- A place of the surface of the stacks, as a place of the surface with two levels. -/
def totalLevel (D : ArcDiagram ι ks k) (O O' O'' : ∀ i, Smoothing (ks i)) :
    (D.MapVertex O O'' ⊕ Σ i, Cobordism.Mid (O i) (O' i) (O'' i)) →
      D.MapVertex O O' ⊕ D.MapVertex O' O''
  | Sum.inl (Sum.inl x) => D.levelMid O O' O'' (Cobordism.keepPort (D.smoothing O') x)
  | Sum.inl (Sum.inr ⟨i, p⟩) => D.levelHole O O' O'' i (Cobordism.keepPort (O' i) p)
  | Sum.inr ⟨i, m⟩ => D.levelHole O O' O'' i m

/-- The vertical line over a marked point in the surface of the stacks is the vertical line at
the lower level. -/
theorem totalLevel_seamVertex (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    D.totalLevel O O' O'' (Sum.inl (D.seamVertex O O'' z)) = Sum.inl (D.seamVertex O O' z) := by
  rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
  · rfl
  · rfl
  · rfl
  · exact y.1.elim0

/-- Places on one component of the surface of the stacks lie on one component of the surface
with two levels. -/
theorem levelGlue_of_holeGlue
    {u v : D.MapVertex O O'' ⊕ Σ i, Cobordism.Mid (O i) (O' i) (O'' i)}
    (h : (D.holeGlue C C').r u v) :
    (D.levelGlue C C').r (D.totalLevel O O' O'' u) (D.totalLevel O O' O'' v) := by
  refine Relation.EqvGen.map_of_forall (D.totalLevel O O' O'') (fun u v huv => ?_) h
  rcases huv with ⟨a, b, rfl, rfl, hab⟩ | ⟨i, m, m', rfl, rfl, hmm⟩ | ⟨i, p, rfl, rfl⟩
  · rcases hab with ⟨x, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨i, l, rfl, rfl⟩ | ⟨i, l, rfl, rfl⟩ |
      ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩
    · change (D.levelGlue C C').r (D.totalLevel O O' O'' (Sum.inl (D.seamVertex O O'' (Sum.inl x))))
        (D.totalLevel O O' O'' (Sum.inl (D.seamVertex O O'' (Sum.inl (D.pair x)))))
      rw [totalLevel_seamVertex, totalLevel_seamVertex]
      exact D.levelGlue_inl C C' (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨x, rfl, rfl⟩)))
    · change (D.levelGlue C C').r (Sum.inl (D.botLoop O O' (Sum.inl l)))
        (Sum.inr (D.topLoop O' O'' (Sum.inl l)))
      exact (D.levelGlue C C').trans (D.levelGlue_inl C C' (Relation.EqvGen.rel _ _
          (Or.inr (Or.inr (Or.inl ⟨l, rfl, rfl⟩)))))
        ((D.levelGlue C C').trans (D.levelGlue_loop C C' _) (D.levelGlue_inr C C'
          (Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inl ⟨l, rfl, rfl⟩))))))
    · exact D.levelGlue_inl C C' (Relation.EqvGen.rel _ _
        (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, l, rfl, rfl⟩))
    · exact D.levelGlue_inr C C' (Relation.EqvGen.rel _ _
        (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, l, rfl, rfl⟩))
    · rw [totalLevel_seamVertex]
      exact D.levelGlue_inl C C' (Relation.EqvGen.rel _ _
        (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨γ, z, hz, rfl, rfl⟩))
    · rw [totalLevel_seamVertex]
      exact (D.levelGlue C C').trans (D.levelGlue_inr C C' (Relation.EqvGen.rel _ _
          (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inl ⟨γ, z, hz, rfl, rfl⟩)))
        ((D.levelGlue C C').symm (D.levelGlue_seamVertex C C' z))
    · exact D.levelGlue_inl C C' (Relation.EqvGen.rel _ _
        (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inl ⟨q, rfl, rfl⟩))
    · exact (D.levelGlue C C').trans (D.levelGlue_outer C C' q)
        ((D.levelGlue C C').trans (D.levelGlue_inr C C' (Relation.EqvGen.rel _ _
          (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inr ⟨q, rfl, rfl⟩)))
          ((D.levelGlue C C').symm (D.levelGlue_outer C C' _)))
  · change (D.levelGlue C C').r (D.levelHole O O' O'' i m) (D.levelHole O O' O'' i m')
    rcases hmm with ⟨p, hp, p', hp', hr⟩ | ⟨p, hp, p', hp', hr⟩
    · rw [Cobordism.eq_lowPort_of_mem_asLow hp, Cobordism.eq_lowPort_of_mem_asLow hp',
        levelHole_lowPort, levelHole_lowPort]
      exact D.levelGlue_inl C C' (Relation.EqvGen.rel _ _ (Or.inl ⟨i, p, p', rfl, rfl, hr⟩))
    · rw [Cobordism.eq_upPort_of_mem_asUp hp, Cobordism.eq_upPort_of_mem_asUp hp']
      exact (D.levelGlue C C').trans (D.levelGlue_levelHole_upPort C C' i p)
        ((D.levelGlue C C').trans (D.levelGlue_inr C C' (Relation.EqvGen.rel _ _
          (Or.inl ⟨i, p, p', rfl, rfl, hr⟩)))
          ((D.levelGlue C C').symm (D.levelGlue_levelHole_upPort C C' i p')))
  · exact (D.levelGlue C C').refl _

/-- A point of the outer circle and the other end of the curve through it, in the smoothing
placed into an arc diagram, lie on one curve. -/
theorem curveSetoid_smoothingPair (O : ∀ i, Smoothing (ks i)) (q : Fin k) :
    (curveSetoid (substArc_involutive D fun i => (O i).toArcDiagram) substSeam_involutive).r
      (Sum.inl (Sum.inl q)) (Sum.inl (Sum.inl (D.smoothingPair O q))) := by
  have : IsEmpty (Σ _ : ι, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
  have h1 : substIncl (ks := ks) (Sum.inl (D.smoothingPair O q)) =
      through (substArc D fun i => (O i).toArcDiagram) substSeam (substIncl (Sum.inl q)) := by
    rw [← substIncl_subst_pair]
    exact congrArg substIncl ((D.subst fun i => (O i).toArcDiagram).inl_outerPair q)
  obtain ⟨t, -, ht, -, -⟩ := through_eq_pow (substArc_involutive D fun i => (O i).toArcDiagram)
    (substSeam_involutive (ι := ι) (ks := ks) (k := k)) (z := substIncl (Sum.inl q)) rfl
  refine Or.inl ⟨t, ?_⟩
  rw [zpow_natCast]
  exact ht.symm.trans h1.symm

/-- The vertical lines, in the surface of the stacks, over the two ends of an arc of the diagram
or of the middle smoothing in a hole lie on one component. -/
theorem holeGlue_seamVertex_substArc (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    (D.holeGlue C C').r (Sum.inl (D.seamVertex O O'' z))
      (Sum.inl (D.seamVertex O O'' (substArc D (fun i => (O' i).toArcDiagram) z))) := by
  rcases z with x | ⟨i, (p | y)⟩
  · exact D.holeGlue_inl C C' (Or.inl ⟨x, rfl, rfl⟩)
  · have h1 : ((C i).glue (C' i)).r (Cobordism.keepPort (O' i) (Sum.inl p))
        (Cobordism.keepPort (O' i) (Sum.inl ((O' i).pair p))) :=
      Cobordism.glue_lowPort (C i) (C' i) (p := Sum.inl p) (q := Sum.inl ((O' i).pair p))
        ((C i).rel_pair' p)
    exact (D.holeGlue C C').trans (D.holeGlue_port C C' i (Sum.inl p))
      ((D.holeGlue C C').trans (D.holeGlue_inr C C' h1)
        ((D.holeGlue C C').symm (D.holeGlue_port C C' i (Sum.inl ((O' i).pair p)))))
  · exact y.1.elim0

/-- **Walking along a curve of the middle smoothing.**  In the surface of the stacks, the
vertical lines over two marked points on one curve of the middle smoothing lie on one
component. -/
theorem holeGlue_seamVertex_of_curveSetoid
    {z z' : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)}
    (h : (curveSetoid (substArc_involutive D fun i => (O' i).toArcDiagram)
      substSeam_involutive).r z z') :
    (D.holeGlue C C').r (Sum.inl (D.seamVertex O O'' z)) (Sum.inl (D.seamVertex O O'' z')) :=
  Quotient.exact (curveSetoid_eq_of_forall _ _
    (fun z => (Quotient.mk (D.holeGlue C C') (Sum.inl (D.seamVertex O O'' z))))
    (fun z => Quotient.sound ((D.holeGlue C C').symm (D.holeGlue_seamVertex_substArc C C' z)))
    (fun z => congrArg _ (congrArg _ (D.seamVertex_substSeam O O'' z))) h)

/-- A closed curve of the middle smoothing, as a place of the surface of the stacks: the cylinder
over a closed arc of `D` is named by its bottom, a loop of the middle smoothing in a hole is a
port of the stack in that hole, and a closed curve through marked points is named by the vertical
line over one of them. -/
noncomputable def midLoopTotal (D : ArcDiagram ι ks k) (O O' O'' : ∀ i, Smoothing (ks i)) :
    D.SmoothingLoop O' → D.MapVertex O O'' ⊕ Σ i, Cobordism.Mid (O i) (O' i) (O'' i)
  | Sum.inl l => Sum.inl (D.botLoop O O'' (Sum.inl l))
  | Sum.inr (Sum.inl ⟨i, l⟩) => Sum.inr ⟨i, Sum.inr (Sum.inr (Sum.inl l))⟩
  | Sum.inr (Sum.inr γ) => Sum.inl (D.seamVertex O O'' (Quotient.out γ.1))

/-- A place of the surface with two levels, as a place of the surface of the stacks. -/
noncomputable def levelTotal (D : ArcDiagram ι ks k) (O O' O'' : ∀ i, Smoothing (ks i)) :
    D.MapVertex O O' ⊕ D.MapVertex O' O'' →
      D.MapVertex O O'' ⊕ Σ i, Cobordism.Mid (O i) (O' i) (O'' i)
  | Sum.inl (Sum.inl (Sum.inl q)) => Sum.inl (D.outPort O O'' (Sum.inl q))
  | Sum.inl (Sum.inl (Sum.inr (Sum.inl l))) => Sum.inl (D.botLoop O O'' l)
  | Sum.inl (Sum.inl (Sum.inr (Sum.inr l))) => D.midLoopTotal O O' O'' l
  | Sum.inl (Sum.inr ⟨i, p⟩) => Sum.inr ⟨i, Cobordism.lowPort (O'' i) p⟩
  | Sum.inr (Sum.inl (Sum.inl q)) => Sum.inl (D.outPort O O'' (Sum.inl q))
  | Sum.inr (Sum.inl (Sum.inr (Sum.inl l))) => D.midLoopTotal O O' O'' l
  | Sum.inr (Sum.inl (Sum.inr (Sum.inr l))) => Sum.inl (D.topLoop O O'' l)
  | Sum.inr (Sum.inr ⟨i, p⟩) => Sum.inr ⟨i, Cobordism.upPort (O i) p⟩

/-- The vertical line over a marked point at the lower level lies, in the surface of the stacks,
on the component of the vertical line over that point. -/
theorem holeGlue_levelTotal_inl_seamVertex
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    (D.holeGlue C C').r (D.levelTotal O O' O'' (Sum.inl (D.seamVertex O O' z)))
      (Sum.inl (D.seamVertex O O'' z)) := by
  rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
  · exact (D.holeGlue C C').refl _
  · exact (D.holeGlue C C').symm (D.holeGlue_port C C' i (Sum.inl p))
  · exact (D.holeGlue C C').symm (D.holeGlue_port C C' i (Sum.inl p))
  · exact y.1.elim0

/-- The vertical line over a marked point at the upper level lies, in the surface of the stacks,
on the component of the vertical line over that point. -/
theorem holeGlue_levelTotal_inr_seamVertex
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    (D.holeGlue C C').r (D.levelTotal O O' O'' (Sum.inr (D.seamVertex O' O'' z)))
      (Sum.inl (D.seamVertex O O'' z)) := by
  rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
  · exact (D.holeGlue C C').refl _
  · exact (D.holeGlue C C').symm (D.holeGlue_port C C' i (Sum.inl p))
  · exact (D.holeGlue C C').symm (D.holeGlue_port C C' i (Sum.inl p))
  · exact y.1.elim0

/-- A closed curve of the middle smoothing through a marked point lies, in the surface of the
stacks, on the component of the vertical line over that point. -/
theorem holeGlue_midLoopTotal (γ : D.SubstLoop fun i => (O' i).toArcDiagram)
    {z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)} (hz : Quotient.mk _ z = γ.1) :
    (D.holeGlue C C').r (D.midLoopTotal O O' O'' (Sum.inr (Sum.inr γ)))
      (Sum.inl (D.seamVertex O O'' z)) :=
  D.holeGlue_seamVertex_of_curveSetoid C C' (Quotient.exact ((Quotient.out_eq γ.1).trans hz.symm))

/-- Places on one component of the surface with two levels lie on one component of the surface
of the stacks, when the arcs of the middle smoothing are the composed curves. -/
theorem holeGlue_of_levelGlue (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q)
    {u v : D.MapVertex O O' ⊕ D.MapVertex O' O''} (h : (D.levelGlue C C').r u v) :
    (D.holeGlue C C').r (D.levelTotal O O' O'' u) (D.levelTotal O O' O'' v) := by
  have hwalk : ∀ q : Fin k, (D.holeGlue C C').r (Sum.inl (D.outPort O O'' (Sum.inl q)))
      (Sum.inl (D.outPort O O'' (Sum.inl ((D.smoothing O').pair q)))) := by
    intro q
    rw [hO']
    exact D.holeGlue_seamVertex_of_curveSetoid C C' (D.curveSetoid_smoothingPair O' q)
  refine Relation.EqvGen.map_of_forall (D.levelTotal O O' O'') (fun u v huv => ?_) h
  rcases huv with ⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩ | ⟨q, rfl, rfl⟩ | ⟨l, rfl, rfl⟩
  · rcases hab with ⟨i, p, p', rfl, rfl, hr⟩ | ⟨x, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨i, l, rfl, rfl⟩ |
      ⟨i, l, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ |
      ⟨q, rfl, rfl⟩
    · exact D.holeGlue_inr C C' (Cobordism.glue_lowPort (C i) (C' i) hr)
    · exact (D.holeGlue C C').trans (D.holeGlue_levelTotal_inl_seamVertex C C' (Sum.inl x))
        ((D.holeGlue C C').trans (D.holeGlue_inl C C' (Or.inl ⟨x, rfl, rfl⟩))
          ((D.holeGlue C C').symm
            (D.holeGlue_levelTotal_inl_seamVertex C C' (Sum.inl (D.pair x)))))
    · exact (D.holeGlue C C').refl _
    · exact (D.holeGlue C C').trans
        (D.holeGlue_inl C C' (Or.inr <| Or.inr <| Or.inl ⟨i, l, rfl, rfl⟩))
        (D.holeGlue_port C C' i (Sum.inr (Sum.inl l)))
    · exact (D.holeGlue C C').refl _
    · exact (D.holeGlue C C').trans
        (D.holeGlue_inl C C' (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨γ, z, hz, rfl, rfl⟩))
        ((D.holeGlue C C').symm (D.holeGlue_levelTotal_inl_seamVertex C C' z))
    · exact (D.holeGlue C C').trans (D.holeGlue_midLoopTotal C C' γ hz)
        ((D.holeGlue C C').symm (D.holeGlue_levelTotal_inl_seamVertex C C' z))
    · exact D.holeGlue_inl C C' (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inl ⟨q, rfl, rfl⟩)
    · exact hwalk q
  · rcases hab with ⟨i, p, p', rfl, rfl, hr⟩ | ⟨x, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨i, l, rfl, rfl⟩ |
      ⟨i, l, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ |
      ⟨q, rfl, rfl⟩
    · exact D.holeGlue_inr C C' (Cobordism.glue_upPort (C i) (C' i) hr)
    · exact (D.holeGlue C C').trans (D.holeGlue_levelTotal_inr_seamVertex C C' (Sum.inl x))
        ((D.holeGlue C C').trans (D.holeGlue_inl C C' (Or.inl ⟨x, rfl, rfl⟩))
          ((D.holeGlue C C').symm
            (D.holeGlue_levelTotal_inr_seamVertex C C' (Sum.inl (D.pair x)))))
    · exact D.holeGlue_inl C C' (Or.inr <| Or.inl ⟨l, rfl, rfl⟩)
    · exact (D.holeGlue C C').refl _
    · exact (D.holeGlue C C').trans
        (D.holeGlue_inl C C' (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, l, rfl, rfl⟩))
        (D.holeGlue_port C C' i (Sum.inr (Sum.inr l)))
    · exact (D.holeGlue C C').trans (D.holeGlue_midLoopTotal C C' γ hz)
        ((D.holeGlue C C').symm (D.holeGlue_levelTotal_inr_seamVertex C C' z))
    · exact (D.holeGlue C C').trans
        (D.holeGlue_inl C C' (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inl ⟨γ, z, hz, rfl, rfl⟩))
        ((D.holeGlue C C').symm (D.holeGlue_levelTotal_inr_seamVertex C C' z))
    · exact hwalk q
    · exact D.holeGlue_inl C C' (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr ⟨q, rfl, rfl⟩)
  · exact (D.holeGlue C C').refl _
  · exact (D.holeGlue C C').refl _

/-- Sending a place of the surface of the stacks to the surface with two levels and back stays
on its component. -/
theorem holeGlue_levelTotal_totalLevel
    (w : D.MapVertex O O'' ⊕ Σ i, Cobordism.Mid (O i) (O' i) (O'' i)) :
    (D.holeGlue C C').r (D.levelTotal O O' O'' (D.totalLevel O O' O'' w)) w := by
  rcases w with (x | ⟨i, p⟩) | ⟨i, m⟩
  · rcases x with q | l | l <;> exact (D.holeGlue C C').refl _
  · rcases p with a | l | l <;> exact (D.holeGlue C C').symm (D.holeGlue_port C C' i _)
  · rcases m with a | l | l | l <;> exact (D.holeGlue C C').refl _

/-- **The components of the surface of the stacks** are those of the surface with two levels,
when the arcs of the middle smoothing are the composed curves. -/
theorem holeGlue_iff_levelGlue (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q)
    (u v : D.MapVertex O O'' ⊕ Σ i, Cobordism.Mid (O i) (O' i) (O'' i)) :
    (D.holeGlue C C').r u v ↔
      (D.levelGlue C C').r (D.totalLevel O O' O'' u) (D.totalLevel O O' O'' v) :=
  ⟨D.levelGlue_of_holeGlue C C', fun h =>
    (D.holeGlue C C').trans ((D.holeGlue C C').symm (D.holeGlue_levelTotal_totalLevel C C' u))
      ((D.holeGlue C C').trans (D.holeGlue_of_levelGlue C C' hO' h)
        (D.holeGlue_levelTotal_totalLevel C C' v))⟩

/-- **The interchange law, on components.**  Two ports of the result lie on one component of the
surface obtained by placing the composites into the holes exactly when they lie on one component
of the composite of the two levels. -/
theorem map_comp_rel (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q)
    (x y : Port (D.smoothing O) (D.smoothing O'')) :
    (D.map fun i => (C i).comp (C' i)).rel.r x y ↔ ((D.map C).comp (D.map C')).rel.r x y := by
  change (D.mapGlue fun i => (C i).comp (C' i)).r (D.outPort O O'' x) (D.outPort O O'' y) ↔
    ((D.map C).glue (D.map C')).r (Cobordism.keepPort (D.smoothing O') x)
      (Cobordism.keepPort (D.smoothing O') y)
  rw [mapGlue_comp_iff_holeGlue, holeGlue_iff_levelGlue D C C' hO', glue_iff_levelGlue]
  exact Iff.rfl

end Level

end ArcDiagram

end BarNatan

namespace Relation

section TwoStage

variable {V : Type*} {J : Type*} {W : J → Type*} {P : J → Type*}
  (T : V → V → Prop) (R : ∀ j, W j → W j → Prop) (κ : ∀ j, P j → W j) (ι : ∀ j, P j → V)

/-- Two points of larger pieces, the first of which is connected to no port of its piece, are
connected in the whole only if they lie in the same piece and are connected there. -/
theorem eqvGen_totalRel_inr_inr_imp {j j' : J} {w : W j} {w' : W j'}
    (hw : ¬ ∃ p, EqvGen (R j) (κ j p) w)
    (h : EqvGen (totalRel T R κ ι) (Sum.inr ⟨j, w⟩) (Sum.inr ⟨j', w'⟩)) :
    (⟨j, Quotient.mk _ w⟩ : Σ j, Quotient (EqvGen.setoid (R j))) = ⟨j', Quotient.mk _ w'⟩ := by
  have h1 := EqvGen.eq_of_forall_eq (stageLabel T R κ ι)
    (fun _ _ => stageLabel_eq_of_totalRel T R κ ι) h
  by_cases hex : ∃ p, EqvGen (R j') (κ j' p) w'
  · obtain ⟨p, hp⟩ := hex
    rw [stageLabel_inr_of_port T R κ ι hp] at h1
    simp only [stageLabel, dif_neg hw] at h1
    exact absurd h1 Sum.inr_ne_inl
  · simp only [stageLabel, dif_neg hw, dif_neg hex] at h1
    exact Sum.inr_injective h1

end TwoStage

end Relation

namespace BarNatan

variable {k : ℕ}

namespace Cobordism

variable {O O' : Smoothing k}

/-- The sum of the weights of the components of a cobordism that meet the set `A` of ports. -/
def weightIn (C : Cobordism O O') (A : Finset (Port O O')) : ℤ :=
  ∑ r ∈ A.image C.cls, partWeight O O' (r.sup C.genus) r

/-- The weight of the components meeting a set of ports depends on the elements of the set. -/
theorem weightIn_congr (C : Cobordism O O') {A B : Finset (Port O O')}
    (h : ∀ x, x ∈ A ↔ x ∈ B) : C.weightIn A = C.weightIn B := by
  rw [Finset.ext h]

/-- No component meets the empty set. -/
theorem weightIn_empty (C : Cobordism O O') : C.weightIn ∅ = 0 := by
  simp [weightIn]

/-- The weight of the component through a port, from its set of ports. -/
theorem partWeight_cls (C : Cobordism O O') (x : Port O O') :
    partWeight O O' ((C.cls x).sup C.genus) (C.cls x) = C.weight x := by
  have h1 : (C.cls x).sup C.genus = C.genus x := by
    have h2 : (C.cls x).sup C.genus = (C.cls x).sup fun _ => C.genus x :=
      Finset.sup_congr rfl fun y hy => (C.genus_congr x y (C.mem_cls.1 hy)).symm
    rw [h2, Finset.sup_const ⟨x, C.mem_cls.2 (C.rel.refl x)⟩]
  rw [h1]
  rfl

/-- **Counting the components of one cobordism along the components of another.**  Let a relation
`Λ` link ports of a cobordism `E` to ports of a cobordism `C`, compatibly with the components of
both, so that the ports of `E` linked to a given port of `C` lie on one component.  Then the
weights of the components of `C` linked to a set `T` of ports of `E` add up component by
component of `E`. -/
theorem sum_weightIn_of_link {n : ℕ} {P P' : Smoothing n} (E : Cobordism P P')
    (C : Cobordism O O') (Λ : Port P P' → Port O O' → Prop)
    (hs : ∀ y y' x, E.rel.r y y' → Λ y x → Λ y' x)
    (hr : ∀ y x x', C.rel.r x x' → Λ y x → Λ y x')
    (hu : ∀ y y' x, Λ y x → Λ y' x → E.rel.r y y')
    (T : Finset (Port P P')) (B : Finset (Port P P') → Finset (Port O O'))
    (hB : ∀ d x, x ∈ B d ↔ ∃ y ∈ d, Λ y x) (A : Finset (Port O O'))
    (hA : ∀ x, x ∈ A ↔ ∃ y ∈ T, Λ y x) :
    ∑ d ∈ T.image E.cls, C.weightIn (B d) = C.weightIn A := by
  have hun : A.image C.cls = (T.image E.cls).biUnion fun d => (B d).image C.cls := by
    ext r
    simp only [Finset.mem_image, Finset.mem_biUnion, hA, hB, exists_exists_and_eq_and]
    constructor
    · rintro ⟨x, ⟨y, hy, hyx⟩, rfl⟩
      exact ⟨y, hy, x, ⟨y, E.mem_cls.2 (E.rel.refl y), hyx⟩, rfl⟩
    · rintro ⟨y₀, hy₀, x, ⟨y, hy, hyx⟩, rfl⟩
      exact ⟨x, ⟨y₀, hy₀, hs y y₀ x (E.rel.symm (E.mem_cls.1 hy)) hyx⟩, rfl⟩
  unfold weightIn
  rw [hun, Finset.sum_biUnion]
  intro d hd d' hd' hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro r hr1 hr2
  apply hne
  obtain ⟨y₀, -, rfl⟩ := Finset.mem_image.1 hd
  obtain ⟨y₀', -, rfl⟩ := Finset.mem_image.1 hd'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hr1
  obtain ⟨x', hx', hxx⟩ := Finset.mem_image.1 hr2
  obtain ⟨y, hy, hyx⟩ := (hB _ _).1 hx
  obtain ⟨y', hy', hyx'⟩ := (hB _ _).1 hx'
  have h1 : C.rel.r x' x := by
    have : x ∈ C.cls x' := by
      rw [hxx]
      exact C.mem_cls.2 (C.rel.refl x)
    exact C.mem_cls.1 this
  have h2 : E.rel.r y y' := hu y y' x hyx (hr y' x' x h1 hyx')
  exact E.cls_eq_of_rel (E.rel.trans (E.mem_cls.1 hy) (E.rel.trans h2
    (E.rel.symm (E.mem_cls.1 hy'))))

end Cobordism

namespace ArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

section Weight

variable {O O' : ∀ i, Smoothing (ks i)}

/-- **The weights of the components of a planar composite.**  If the weight of every component
of the surface obtained by placing the `C i` into the holes of `D` is the sum of the weights of
its pieces, then the weights of the components through a set `T` of ports of the result add up to
the weights of the components of the `C i` joined to `T`. -/
theorem weightIn_map (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    (hw : ∀ x, (D.map C).weight x = D.mapWeight C (D.mapCls C (D.outPort O O' x)))
    (T : Finset (Port (D.smoothing O) (D.smoothing O'))) (A : ∀ i, Finset (Port (O i) (O' i)))
    (hA : ∀ i p, p ∈ A i ↔
      ∃ x ∈ T, (D.mapGlue C).r (D.outPort O O' x) (D.holePort O O' i p)) :
    (D.map C).weightIn T = ∑ i, (C i).weightIn (A i) := by
  classical
  let B : ∀ i, Finset (Port (D.smoothing O) (D.smoothing O')) → Finset (Port (O i) (O' i)) :=
    fun i d => Finset.univ.filter fun p =>
      ∃ x ∈ d, (D.mapGlue C).r (D.outPort O O' x) (D.holePort O O' i p)
  have hB : ∀ i d p, p ∈ B i d ↔
      ∃ x ∈ d, (D.mapGlue C).r (D.outPort O O' x) (D.holePort O O' i p) := fun i d p => by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
  have hterm : ∀ d ∈ T.image (D.map C).cls,
      partWeight _ _ (d.sup (D.map C).genus) d = ∑ i, (C i).weightIn (B i d) := by
    intro d hd
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hd
    rw [Cobordism.partWeight_cls, hw]
    change ∑ i, (C i).weightIn (Finset.univ.filter fun p =>
      D.holePort O O' i p ∈ D.mapCls C (D.outPort O O' x)) = _
    refine Finset.sum_congr rfl fun i _ => Cobordism.weightIn_congr _ fun p => ?_
    rw [hB]
    simp only [mapCls, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨x, (D.map C).mem_cls.2 ((D.map C).rel.refl x), h⟩
    · rintro ⟨x', hx', h⟩
      exact (D.mapGlue C).trans ((D.map C).mem_cls.1 hx') h
  change ∑ d ∈ T.image (D.map C).cls, partWeight _ _ (d.sup (D.map C).genus) d = _
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Cobordism.sum_weightIn_of_link (D.map C) (C i)
    (fun x p => (D.mapGlue C).r (D.outPort O O' x) (D.holePort O O' i p)) ?_ ?_ ?_ T (B i)
    (hB i) (A i) (hA i)
  · intro y y' p hyy h
    exact (D.mapGlue C).trans ((D.mapGlue C).symm hyy) h
  · intro y p p' hpp h
    exact (D.mapGlue C).trans h (Relation.EqvGen.rel _ _ (Or.inl ⟨i, p, p', rfl, rfl, hpp⟩))
  · intro y y' p h h'
    exact (D.mapGlue C).trans h ((D.mapGlue C).symm h')

end Weight

section Level

variable {O O' O'' : ∀ i, Smoothing (ks i)} (D : ArcDiagram ι ks k)
  (C : ∀ i, Cobordism (O i) (O' i)) (C' : ∀ i, Cobordism (O' i) (O'' i))

open Classical in
/-- The ports of the lower cobordism in the hole `i` on the component through the place `w` of
the surface with two levels. -/
noncomputable def levelLow (w : D.MapVertex O O' ⊕ D.MapVertex O' O'') (i : ι) :
    Finset (Port (O i) (O' i)) :=
  Finset.univ.filter fun p => (D.levelGlue C C').r (Sum.inl (D.holePort O O' i p)) w

open Classical in
/-- The ports of the upper cobordism in the hole `i` on the component through the place `w` of
the surface with two levels. -/
noncomputable def levelUp (w : D.MapVertex O O' ⊕ D.MapVertex O' O'') (i : ι) :
    Finset (Port (O' i) (O'' i)) :=
  Finset.univ.filter fun p => (D.levelGlue C C').r (Sum.inr (D.holePort O' O'' i p)) w

/-- The sum of the weights of the components of the `C i` and of the `C' i` on the component
through the place `w` of the surface with two levels. -/
noncomputable def levelWeight (w : D.MapVertex O O' ⊕ D.MapVertex O' O'') : ℤ :=
  ∑ i, ((C i).weightIn (D.levelLow C C' w i) + (C' i).weightIn (D.levelUp C C' w i))

variable {D C C'} in
/-- Membership in `levelLow`. -/
theorem mem_levelLow {w : D.MapVertex O O' ⊕ D.MapVertex O' O''} {i : ι} {p : Port (O i) (O' i)} :
    p ∈ D.levelLow C C' w i ↔ (D.levelGlue C C').r (Sum.inl (D.holePort O O' i p)) w := by
  simp only [levelLow, Finset.mem_filter, Finset.mem_univ, true_and]

variable {D C C'} in
/-- Membership in `levelUp`. -/
theorem mem_levelUp {w : D.MapVertex O O' ⊕ D.MapVertex O' O''} {i : ι}
    {p : Port (O' i) (O'' i)} :
    p ∈ D.levelUp C C' w i ↔ (D.levelGlue C C').r (Sum.inr (D.holePort O' O'' i p)) w := by
  simp only [levelUp, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **The weight of a component of the composite of the two levels** is the sum of the weights
of the components of the `C i` and of the `C' i` on it, provided that the weights of the
components of each level are the sums of the weights of their pieces. -/
theorem glueWeight_map
    (hw : ∀ x, (D.map C).weight x = D.mapWeight C (D.mapCls C (D.outPort O O' x)))
    (hw' : ∀ x, (D.map C').weight x = D.mapWeight C' (D.mapCls C' (D.outPort O' O'' x)))
    (z : Cobordism.Mid (D.smoothing O) (D.smoothing O') (D.smoothing O'')) :
    (D.map C).glueWeight (D.map C') ((D.map C).glueCls (D.map C') z) =
      D.levelWeight C C' (D.levelMid O O' O'' z) := by
  change (D.map C).weightIn (Finset.univ.filter fun p =>
      Cobordism.lowPort (D.smoothing O'') p ∈ (D.map C).glueCls (D.map C') z) +
    (D.map C').weightIn (Finset.univ.filter fun p =>
      Cobordism.upPort (D.smoothing O) p ∈ (D.map C).glueCls (D.map C') z) = _
  rw [D.weightIn_map C hw _ (fun i => D.levelLow C C' (D.levelMid O O' O'' z) i),
    D.weightIn_map C' hw' _ (fun i => D.levelUp C C' (D.levelMid O O' O'' z) i),
    ← Finset.sum_add_distrib]
  · rfl
  · intro i p
    simp only [mem_levelUp, Finset.mem_filter, Finset.mem_univ, true_and, Cobordism.mem_glueCls,
      glue_iff_levelGlue]
    constructor
    · intro h
      obtain ⟨x, hx⟩ := D.exists_mapGlue_outPort C' (D.holePort O' O'' i p)
      replace hx := (D.mapGlue C').symm hx
      exact ⟨x, (D.levelGlue C C').symm ((D.levelGlue C C').trans
        (D.levelGlue_levelMid_upPort C C' x)
        ((D.levelGlue C C').trans (D.levelGlue_inr C C' hx) h)), hx⟩
    · rintro ⟨x, hx, hxp⟩
      exact (D.levelGlue C C').trans ((D.levelGlue C C').symm (D.levelGlue_inr C C' hxp))
        ((D.levelGlue C C').trans ((D.levelGlue C C').symm (D.levelGlue_levelMid_upPort C C' x))
          ((D.levelGlue C C').symm hx))
  · intro i p
    simp only [mem_levelLow, Finset.mem_filter, Finset.mem_univ, true_and, Cobordism.mem_glueCls,
      glue_iff_levelGlue, levelMid_lowPort]
    constructor
    · intro h
      obtain ⟨x, hx⟩ := D.exists_mapGlue_outPort C (D.holePort O O' i p)
      replace hx := (D.mapGlue C).symm hx
      exact ⟨x, (D.levelGlue C C').symm ((D.levelGlue C C').trans (D.levelGlue_inl C C' hx) h),
        hx⟩
    · rintro ⟨x, hx, hxp⟩
      exact (D.levelGlue C C').trans ((D.levelGlue C C').symm (D.levelGlue_inl C C' hxp))
        ((D.levelGlue C C').symm hx)

/-- The adjacency of the surface obtained by placing the composites into the holes is the
second stage of a gluing in two stages, the first stage gluing the stack in every hole. -/
theorem mapAdj_comp_eq_stageRel :
    D.mapAdj (fun i => (C i).comp (C' i)) =
      Relation.stageRel (D.mapAdjRest O O'') (fun i => (C i).glueAdj (C' i))
        (fun i => Cobordism.keepPort (O' i)) (fun i => D.holePort O O'' i) := by
  funext u v
  exact propext or_comm

/-- A port of the stack in a hole lies on the component of a place of the result exactly when it
is glued, in the stack, to a port of the composite which lies on that component. -/
theorem holeGlue_inr_inl_iff (i : ι) (m : Cobordism.Mid (O i) (O' i) (O'' i))
    (u : D.MapVertex O O'') :
    (D.holeGlue C C').r (Sum.inr ⟨i, m⟩) (Sum.inl u) ↔
      ∃ p, ((C i).glue (C' i)).r (Cobordism.keepPort (O' i) p) m ∧
        (D.mapGlue fun i => (C i).comp (C' i)).r (D.holePort O O'' i p) u := by
  have h := Relation.eqvGen_totalRel_inr_inl_iff (D.mapAdjRest O O'')
    (fun i => (C i).glueAdj (C' i)) (fun i => Cobordism.keepPort (O' i))
    (fun i => D.holePort O O'' i) m u
  rw [← D.mapAdj_comp_eq_stageRel C C'] at h
  exact h

/-- **The weight of a component of the surface obtained by placing the composites into the
holes** is the sum of the weights of the components of the `C i` and of the `C' i` on it. -/
theorem mapWeight_comp (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q)
    (u : D.MapVertex O O'') :
    D.mapWeight (fun i => (C i).comp (C' i)) (D.mapCls (fun i => (C i).comp (C' i)) u) =
      D.levelWeight C C' (D.totalLevel O O' O'' (Sum.inl u)) := by
  classical
  change ∑ i, ((C i).comp (C' i)).weightIn (Finset.univ.filter fun p =>
    D.holePort O O'' i p ∈ D.mapCls (fun i => (C i).comp (C' i)) u) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  set T : Finset (Port (O i) (O'' i)) := Finset.univ.filter fun p =>
    D.holePort O O'' i p ∈ D.mapCls (fun i => (C i).comp (C' i)) u with hT
  have hmemT : ∀ y, y ∈ T ↔ (D.mapGlue fun i => (C i).comp (C' i)).r u (D.holePort O O'' i y) := by
    intro y
    simp only [hT, mapCls, Finset.mem_filter, Finset.mem_univ, true_and]
  let B₁ : Finset (Port (O i) (O'' i)) → Finset (Port (O i) (O' i)) := fun d =>
    Finset.univ.filter fun p => ∃ y ∈ d, ((C i).glue (C' i)).r (Cobordism.keepPort (O' i) y)
      (Cobordism.lowPort (O'' i) p)
  let B₂ : Finset (Port (O i) (O'' i)) → Finset (Port (O' i) (O'' i)) := fun d =>
    Finset.univ.filter fun p => ∃ y ∈ d, ((C i).glue (C' i)).r (Cobordism.keepPort (O' i) y)
      (Cobordism.upPort (O i) p)
  have hB₁ : ∀ d p, p ∈ B₁ d ↔ ∃ y ∈ d, ((C i).glue (C' i)).r (Cobordism.keepPort (O' i) y)
      (Cobordism.lowPort (O'' i) p) := fun d p => by
    simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and]
  have hB₂ : ∀ d p, p ∈ B₂ d ↔ ∃ y ∈ d, ((C i).glue (C' i)).r (Cobordism.keepPort (O' i) y)
      (Cobordism.upPort (O i) p) := fun d p => by
    simp only [B₂, Finset.mem_filter, Finset.mem_univ, true_and]
  have hterm : ∀ d ∈ T.image ((C i).comp (C' i)).cls,
      partWeight _ _ (d.sup ((C i).comp (C' i)).genus) d =
        (C i).weightIn (B₁ d) + (C' i).weightIn (B₂ d) := by
    intro d hd
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hd
    rw [Cobordism.partWeight_cls, Cobordism.weight_comp]
    change (C i).weightIn (Finset.univ.filter fun p => Cobordism.lowPort (O'' i) p ∈
        (C i).glueCls (C' i) (Cobordism.keepPort (O' i) x)) +
      (C' i).weightIn (Finset.univ.filter fun p => Cobordism.upPort (O i) p ∈
        (C i).glueCls (C' i) (Cobordism.keepPort (O' i) x)) = _
    congr 1
    · refine Cobordism.weightIn_congr _ fun p => ?_
      rw [hB₁]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Cobordism.mem_glueCls]
      constructor
      · intro h
        exact ⟨x, (Cobordism.mem_cls _).2 (((C i).comp (C' i)).rel.refl x), h⟩
      · rintro ⟨y, hy, h⟩
        exact ((C i).glue (C' i)).trans ((Cobordism.mem_cls _).1 hy) h
    · refine Cobordism.weightIn_congr _ fun p => ?_
      rw [hB₂]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Cobordism.mem_glueCls]
      constructor
      · intro h
        exact ⟨x, (Cobordism.mem_cls _).2 (((C i).comp (C' i)).rel.refl x), h⟩
      · rintro ⟨y, hy, h⟩
        exact ((C i).glue (C' i)).trans ((Cobordism.mem_cls _).1 hy) h
  change ∑ d ∈ T.image ((C i).comp (C' i)).cls,
    partWeight _ _ (d.sup ((C i).comp (C' i)).genus) d = _
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  · refine Cobordism.sum_weightIn_of_link ((C i).comp (C' i)) (C i)
      (fun y p => ((C i).glue (C' i)).r (Cobordism.keepPort (O' i) y)
        (Cobordism.lowPort (O'' i) p)) ?_ ?_ ?_ T B₁ hB₁ _ ?_
    · intro y y' p hyy h
      exact ((C i).glue (C' i)).trans (((C i).glue (C' i)).symm hyy) h
    · intro y p p' hpp h
      exact ((C i).glue (C' i)).trans h (Cobordism.glue_lowPort (C i) (C' i) hpp)
    · intro y y' p h h'
      exact ((C i).glue (C' i)).trans h (((C i).glue (C' i)).symm h')
    · intro p
      have hlow : (D.levelGlue C C').r (Sum.inl (D.holePort O O' i p))
          (D.totalLevel O O' O'' (Sum.inl u)) ↔
          (D.holeGlue C C').r (Sum.inr ⟨i, Cobordism.lowPort (O'' i) p⟩) (Sum.inl u) := by
        rw [D.holeGlue_iff_levelGlue C C' hO', ← D.levelHole_lowPort (O'' := O'')]
        exact Iff.rfl
      rw [mem_levelLow, hlow, holeGlue_inr_inl_iff]
      constructor
      · rintro ⟨y, hy, hyu⟩
        exact ⟨y, (hmemT y).2 ((D.mapGlue _).symm hyu), hy⟩
      · rintro ⟨y, hy, hyp⟩
        exact ⟨y, hyp, (D.mapGlue _).symm ((hmemT y).1 hy)⟩
  · refine Cobordism.sum_weightIn_of_link ((C i).comp (C' i)) (C' i)
      (fun y p => ((C i).glue (C' i)).r (Cobordism.keepPort (O' i) y)
        (Cobordism.upPort (O i) p)) ?_ ?_ ?_ T B₂ hB₂ _ ?_
    · intro y y' p hyy h
      exact ((C i).glue (C' i)).trans (((C i).glue (C' i)).symm hyy) h
    · intro y p p' hpp h
      exact ((C i).glue (C' i)).trans h (Cobordism.glue_upPort (C i) (C' i) hpp)
    · intro y y' p h h'
      exact ((C i).glue (C' i)).trans h (((C i).glue (C' i)).symm h')
    · intro p
      have hup : (D.levelGlue C C').r (Sum.inr (D.holePort O' O'' i p))
          (D.totalLevel O O' O'' (Sum.inl u)) ↔
          (D.holeGlue C C').r (Sum.inr ⟨i, Cobordism.upPort (O i) p⟩) (Sum.inl u) := by
        rw [D.holeGlue_iff_levelGlue C C' hO']
        exact ⟨fun h => (D.levelGlue C C').trans (D.levelGlue_levelHole_upPort C C' i p) h,
          fun h => (D.levelGlue C C').trans
            ((D.levelGlue C C').symm (D.levelGlue_levelHole_upPort C C' i p)) h⟩
      rw [mem_levelUp, hup, holeGlue_inr_inl_iff]
      constructor
      · rintro ⟨y, hy, hyu⟩
        exact ⟨y, (hmemT y).2 ((D.mapGlue _).symm hyu), hy⟩
      · rintro ⟨y, hy, hyp⟩
        exact ⟨y, hyp, (D.mapGlue _).symm ((hmemT y).1 hy)⟩

/-- **The interchange law, on genera.**  Provided that the weights of the components of the
planar composites involved are the sums of the weights of their pieces, a port of the result has
the same genus on the surface obtained by placing the composites into the holes and on the
composite of the two levels. -/
theorem map_comp_genus
    (hw : ∀ x, (D.map C).weight x = D.mapWeight C (D.mapCls C (D.outPort O O' x)))
    (hw' : ∀ x, (D.map C').weight x = D.mapWeight C' (D.mapCls C' (D.outPort O' O'' x)))
    (hw'' : ∀ x, (D.map fun i => (C i).comp (C' i)).weight x =
      D.mapWeight (fun i => (C i).comp (C' i))
        (D.mapCls (fun i => (C i).comp (C' i)) (D.outPort O O'' x)))
    (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q)
    (x : Port (D.smoothing O) (D.smoothing O'')) :
    (D.map fun i => (C i).comp (C' i)).genus x = ((D.map C).comp (D.map C')).genus x := by
  have hcls : (D.map fun i => (C i).comp (C' i)).cls x = ((D.map C).comp (D.map C')).cls x := by
    ext y
    rw [Cobordism.mem_cls, Cobordism.mem_cls]
    exact D.map_comp_rel C C' hO' x y
  have hL : (D.map fun i => (C i).comp (C' i)).weight x = D.levelWeight C C'
      (D.levelMid O O' O'' (Cobordism.keepPort (D.smoothing O') x)) := by
    rw [hw'']
    exact D.mapWeight_comp C C' hO' (D.outPort O O'' x)
  have hR : ((D.map C).comp (D.map C')).weight x = D.levelWeight C C'
      (D.levelMid O O' O'' (Cobordism.keepPort (D.smoothing O') x)) := by
    rw [Cobordism.weight_comp]
    exact D.glueWeight_map C C' hw hw' _
  have h := hL.trans hR.symm
  unfold Cobordism.weight partWeight at h
  rw [hcls] at h
  omega

/-- A loop of the middle smoothing in a hole, as a loop of the top of the lower level, lies on
the component of that loop as a port of the lower cobordism in the hole. -/
theorem levelGlue_levelMid_hole (i : ι) (l : (O' i).Loop) :
    (D.levelGlue C C').r
      (D.levelMid O O' O'' (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ⟨i, l⟩))))))
      (D.totalLevel O O' O'' (Sum.inr ⟨i, Sum.inr (Sum.inr (Sum.inl l))⟩)) :=
  D.levelGlue_inl C C' (Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inl ⟨i, l, rfl, rfl⟩))

/-- A loop of the middle smoothing in a hole that is glued to no port of the composite in that
hole is glued to no port of the composite of the two levels. -/
theorem not_glue_keepPort_of_hole (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q)
    (i : ι) (l : (O' i).Loop)
    (hl : ∀ x, ¬ ((C i).glue (C' i)).r (Sum.inr (Sum.inr (Sum.inl l)))
      (Cobordism.keepPort (O' i) x))
    (x : Port (D.smoothing O) (D.smoothing O'')) :
    ¬ ((D.map C).glue (D.map C')).r (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ⟨i, l⟩)))))
      (Cobordism.keepPort (D.smoothing O') x) := by
  intro h
  rw [glue_iff_levelGlue] at h
  have h1 : (D.levelGlue C C').r
      (D.totalLevel O O' O'' (Sum.inr ⟨i, Sum.inr (Sum.inr (Sum.inl l))⟩))
      (D.totalLevel O O' O'' (Sum.inl (D.outPort O O'' x))) :=
    (D.levelGlue C C').trans ((D.levelGlue C C').symm (D.levelGlue_levelMid_hole C C' i l)) h
  rw [← D.holeGlue_iff_levelGlue C C' hO', holeGlue_inr_inl_iff] at h1
  obtain ⟨p, hp, -⟩ := h1
  exact hl p (((C i).glue (C' i)).symm hp)

/-- A port of the stack in a hole that lies, in the surface with two levels, on the component of
a loop of the middle smoothing in the hole `i` glued to no port of the composite there, is a port
of the stack in the hole `i`. -/
theorem eq_of_levelGlue_hole (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q)
    (i : ι) (l : (O' i).Loop)
    (hl : ∀ x, ¬ ((C i).glue (C' i)).r (Sum.inr (Sum.inr (Sum.inl l)))
      (Cobordism.keepPort (O' i) x))
    {i' : ι} {m : Cobordism.Mid (O i') (O' i') (O'' i')}
    (h : (D.levelGlue C C').r (D.totalLevel O O' O'' (Sum.inr ⟨i', m⟩))
      (D.levelMid O O' O'' (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ⟨i, l⟩))))))) :
    (⟨i, Quotient.mk _ (Sum.inr (Sum.inr (Sum.inl l)))⟩ :
      Σ j, Quotient ((C j).glue (C' j))) = ⟨i', Quotient.mk _ m⟩ := by
  have h1 : (D.levelGlue C C').r
      (D.totalLevel O O' O'' (Sum.inr ⟨i, Sum.inr (Sum.inr (Sum.inl l))⟩))
      (D.totalLevel O O' O'' (Sum.inr ⟨i', m⟩)) :=
    (D.levelGlue C C').symm ((D.levelGlue C C').trans h (D.levelGlue_levelMid_hole C C' i l))
  rw [← D.holeGlue_iff_levelGlue C C' hO'] at h1
  exact Relation.eqvGen_totalRel_inr_inr_imp (D.mapAdjRest O O'')
    (fun i => (C i).glueAdj (C' i)) (fun i => Cobordism.keepPort (O' i))
    (fun i => D.holePort O O'' i)
    (fun ⟨p, hp⟩ => hl p (((C i).glue (C' i)).symm hp)) h1

/-- No circle lies on the empty set of ports. -/
theorem circleCount_empty (P P' : Smoothing k) : circleCount P P' ∅ = 0 := by
  simp [circleCount]

/-- **The genus of a closed component created by the composition.**  A loop of the middle
smoothing in the hole `i` that is glued to no port of the composite in that hole lies on a
component without boundary, which has the same genus in the stack of the hole `i` and in the
stack of the two levels. -/
theorem glueGenus_map_of_hole
    (hw : ∀ x, (D.map C).weight x = D.mapWeight C (D.mapCls C (D.outPort O O' x)))
    (hw' : ∀ x, (D.map C').weight x = D.mapWeight C' (D.mapCls C' (D.outPort O' O'' x)))
    (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q) (i : ι) (l : (O' i).Loop)
    (hl : ∀ x, ¬ ((C i).glue (C' i)).r (Sum.inr (Sum.inr (Sum.inl l)))
      (Cobordism.keepPort (O' i) x)) :
    (D.map C).glueGenus (D.map C') ((D.map C).glueCls (D.map C')
        (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ⟨i, l⟩)))))) =
      (C i).glueGenus (C' i) ((C i).glueCls (C' i) (Sum.inr (Sum.inr (Sum.inl l)))) := by
  classical
  have hK := D.not_glue_keepPort_of_hole C C' hO' i l hl
  have hp : pointCount ((D.map C).glueCls (D.map C')
      (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ⟨i, l⟩)))))) = 0 := by
    unfold pointCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q _ hq
    exact hK (Sum.inl q) ((Cobordism.mem_glueCls _ _).1 hq)
  have hp' : pointCount ((C i).glueCls (C' i) (Sum.inr (Sum.inr (Sum.inl l)))) = 0 := by
    unfold pointCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q _ hq
    exact hl (Sum.inl q) ((Cobordism.mem_glueCls _ _).1 hq)
  have hc : circleCount (D.smoothing O) (D.smoothing O'') (Finset.univ.filter fun x =>
      Cobordism.keepPort (D.smoothing O') x ∈ (D.map C).glueCls (D.map C')
        (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ⟨i, l⟩)))))) = 0 := by
    rw [Finset.filter_eq_empty_iff.2 fun x _ hx => hK x ((Cobordism.mem_glueCls _ _).1 hx)]
    exact circleCount_empty _ _
  have hc' : circleCount (O i) (O'' i) (Finset.univ.filter fun x =>
      Cobordism.keepPort (O' i) x ∈ (C i).glueCls (C' i) (Sum.inr (Sum.inr (Sum.inl l)))) = 0 := by
    rw [Finset.filter_eq_empty_iff.2 fun x _ hx => hl x ((Cobordism.mem_glueCls _ _).1 hx)]
    exact circleCount_empty _ _
  have key := fun (i' : ι) (m : Cobordism.Mid (O i') (O' i') (O'' i')) =>
    D.eq_of_levelGlue_hole C C' hO' i l hl (i' := i') (m := m)
  have hlow : ∀ (i' : ι) (p : Port (O i') (O' i')),
      p ∈ D.levelLow C C' (D.levelMid O O' O''
        (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ⟨i, l⟩)))))) i' →
      (⟨i, Quotient.mk _ (Sum.inr (Sum.inr (Sum.inl l)))⟩ :
        Σ j, Quotient ((C j).glue (C' j))) =
        ⟨i', Quotient.mk _ (Cobordism.lowPort (O'' i') p)⟩ := by
    intro i' p h
    refine key i' _ ?_
    change (D.levelGlue C C').r (D.levelHole O O' O'' i' (Cobordism.lowPort (O'' i') p)) _
    rw [levelHole_lowPort]
    exact mem_levelLow.1 h
  have hup : ∀ (i' : ι) (p : Port (O' i') (O'' i')),
      p ∈ D.levelUp C C' (D.levelMid O O' O''
        (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ⟨i, l⟩)))))) i' →
      (⟨i, Quotient.mk _ (Sum.inr (Sum.inr (Sum.inl l)))⟩ :
        Σ j, Quotient ((C j).glue (C' j))) = ⟨i', Quotient.mk _ (Cobordism.upPort (O i') p)⟩ := by
    intro i' p h
    exact key i' _ ((D.levelGlue C C').trans (D.levelGlue_levelHole_upPort C C' i' p)
      (mem_levelUp.1 h))
  have hW : (D.map C).glueWeight (D.map C') ((D.map C).glueCls (D.map C')
        (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ⟨i, l⟩)))))) =
      (C i).glueWeight (C' i) ((C i).glueCls (C' i) (Sum.inr (Sum.inr (Sum.inl l)))) := by
    rw [D.glueWeight_map C C' hw hw']
    unfold levelWeight
    rw [Finset.sum_eq_single i]
    · change _ = (C i).weightIn (Finset.univ.filter fun p => Cobordism.lowPort (O'' i) p ∈
          (C i).glueCls (C' i) (Sum.inr (Sum.inr (Sum.inl l)))) +
        (C' i).weightIn (Finset.univ.filter fun p => Cobordism.upPort (O i) p ∈
          (C i).glueCls (C' i) (Sum.inr (Sum.inr (Sum.inl l))))
      congr 1
      · refine Cobordism.weightIn_congr _ fun p => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Cobordism.mem_glueCls]
        constructor
        · intro h
          have h1 : Quotient.mk ((C i).glue (C' i)) (Sum.inr (Sum.inr (Sum.inl l))) =
              Quotient.mk _ (Cobordism.lowPort (O'' i) p) := eq_of_heq (Sigma.mk.inj (hlow i p h)).2
          exact Quotient.exact h1
        · intro h
          rw [mem_levelLow, ← D.levelHole_lowPort (O'' := O'')]
          exact (D.levelGlue C C').symm ((D.levelGlue C C').trans
            (D.levelGlue_levelMid_hole C C' i l)
            (D.levelGlue_of_holeGlue C C' (D.holeGlue_inr C C' h)))
      · refine Cobordism.weightIn_congr _ fun p => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Cobordism.mem_glueCls]
        constructor
        · intro h
          have h1 : Quotient.mk ((C i).glue (C' i)) (Sum.inr (Sum.inr (Sum.inl l))) =
              Quotient.mk _ (Cobordism.upPort (O i) p) := eq_of_heq (Sigma.mk.inj (hup i p h)).2
          exact Quotient.exact h1
        · intro h
          rw [mem_levelUp]
          exact (D.levelGlue C C').symm ((D.levelGlue C C').trans
            (D.levelGlue_levelMid_hole C C' i l)
            ((D.levelGlue C C').trans (D.levelGlue_of_holeGlue C C' (D.holeGlue_inr C C' h))
              (D.levelGlue_levelHole_upPort C C' i p)))
    · intro i' _ hne
      have h1 : D.levelLow C C' (D.levelMid O O' O''
          (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ⟨i, l⟩)))))) i' = ∅ :=
        Finset.eq_empty_of_forall_notMem fun p hp =>
          hne (congrArg Sigma.fst (hlow i' p hp)).symm
      have h2 : D.levelUp C C' (D.levelMid O O' O''
          (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl ⟨i, l⟩)))))) i' = ∅ :=
        Finset.eq_empty_of_forall_notMem fun p hp =>
          hne (congrArg Sigma.fst (hup i' p hp)).symm
      rw [h1, h2, Cobordism.weightIn_empty, Cobordism.weightIn_empty, add_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  unfold Cobordism.glueGenus
  rw [hp, hp', hc, hc', hW]

/-- **The interchange law, from the weights and the closed components.**  Placing the composites
`C i` then `C' i` into the holes of `D` gives the composite of the two levels, provided that the
weights of the components of the three planar composites are the sums of the weights of their
pieces and that the two sides have the same closed components. -/
theorem map_comp_of_weight
    (hw : ∀ x, (D.map C).weight x = D.mapWeight C (D.mapCls C (D.outPort O O' x)))
    (hw' : ∀ x, (D.map C').weight x = D.mapWeight C' (D.mapCls C' (D.outPort O' O'' x)))
    (hw'' : ∀ x, (D.map fun i => (C i).comp (C' i)).weight x =
      D.mapWeight (fun i => (C i).comp (C' i))
        (D.mapCls (fun i => (C i).comp (C' i)) (D.outPort O O'' x)))
    (hO' : ∀ q, (D.smoothing O').pair q = D.smoothingPair O' q)
    (hclosed : (D.map fun i => (C i).comp (C' i)).closed =
      ((D.map C).comp (D.map C')).closed) :
    D.map (fun i => (C i).comp (C' i)) = (D.map C).comp (D.map C') :=
  Cobordism.ext' (D.map_comp_rel C C' hO') (D.map_comp_genus C C' hw hw' hw'' hO') hclosed

end Level

end ArcDiagram

end BarNatan
