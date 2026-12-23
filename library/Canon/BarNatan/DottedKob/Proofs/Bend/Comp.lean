/-
Bending and composition.
-/
import Canon.BarNatan.DottedKob.Proofs.Bend.Fold

/-!
# Bending and composition

A bent cobordism followed by cobordisms in the two holes is the bent composite, one of the two being
placed atop the first cobordism and the mirror image of the other one below it.
-/

namespace BarNatan

open Cobordism FurtherTheory.CobordismDual

namespace ArcDiagram

variable {ks : Fin 2 → ℕ} {ρ : Fin (ks 0) ≃ Fin (ks 1)} {O O' : ∀ i, Smoothing (ks i)}
  {B : Smoothing (ks 0)} (m : (O 0).Renumbering ρ (O 1)) (m' : B.Renumbering ρ (O' 1))
  (C : ∀ i, Cobordism (O i) (O' i)) (G : Cobordism B (O 0))

/-- The place, in the stack of a cobordism from `B` to `O 0` and one from `O 0` to `O' 0`, of a
port of the product cobordism of `O 0`. -/
def midPlace : Port (O 0) (O 0) → Mid B (O 0) (O' 0)
  | Sum.inl i => Sum.inl i
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inr (Sum.inl l))
  | Sum.inr (Sum.inr l) => Sum.inr (Sum.inr (Sum.inl l))

/-- The place, in the stack of a cobordism from `B` to `O 0` and one from `O 0` to `O' 0`, of a
port of the mirror image of the first of them. -/
def mirrorPlace (p : Port (O 1) (O' 1)) : Mid B (O 0) (O' 0) :=
  lowPort (O' 0) (swapPort (O 0) B ((renumberPort m m').symm p))

/-- The place, in the stack of a cobordism from `B` to `O 0` and one from `O 0` to `O' 0`, of a
place of the surface in the joined holes. -/
noncomputable def stackPlace : (joining ρ).MapVertex O O' → Mid B (O 0) (O' 0)
  | Sum.inl (Sum.inl i) => i.elim0
  | Sum.inl (Sum.inr (Sum.inl l)) => midPlace (joinPort m l)
  | Sum.inl (Sum.inr (Sum.inr l)) => keepPort (O 0) (joinPort m' l)
  | Sum.inr ⟨0, p⟩ => upPort B p
  | Sum.inr ⟨1, p⟩ => mirrorPlace m m' p

/-- The place of the surface in the joined holes at a place of the stack. -/
def surfacePlace : Mid B (O 0) (O' 0) → (joining ρ).MapVertex O O'
  | Sum.inl i => (joining ρ).holePort O O' 0 (Sum.inl i)
  | Sum.inr (Sum.inl l) => (joining ρ).holePort O O' 1 (Sum.inr (Sum.inr (m'.loop l)))
  | Sum.inr (Sum.inr (Sum.inl l)) => (joining ρ).holePort O O' 0 (Sum.inr (Sum.inl l))
  | Sum.inr (Sum.inr (Sum.inr l)) => (joining ρ).holePort O O' 0 (Sum.inr (Sum.inr l))

/-- Ports on one component of the product cobordism of `O 0` are glued in the stack. -/
theorem glue_midPlace {x y : Port (O 0) (O 0)} (h : (Cobordism.id (O 0)).rel.r x y) :
    (G.glue (C 0)).r (midPlace x) (midPlace y) := by
  rcases x with i | l <;> rcases y with j | l'
  · rcases (id_rel_inl_iff (O 0) i j).1 h with rfl | rfl
    · exact (G.glue (C 0)).refl _
    · exact G.glue_lowPort (C 0) (G.rel_pair' i)
  · rcases l' with l' | l' <;> exact (Sum.inl_ne_inr h).elim
  · rcases l with l | l <;> exact (Sum.inr_ne_inl h).elim
  · have h' := (id_rel_inr_iff (O 0) l l').1 h
    rcases l with l | l <;> rcases l' with l' | l' <;>
      exact (show l = l' from h') ▸ (G.glue (C 0)).refl _

/-- The place of a port of the mirror image is the place of the port. -/
theorem mirrorPlace_renumberPort (x : Port (O 0) B) :
    mirrorPlace m m' (renumberPort m m' x) = lowPort (O' 0) (swapPort (O 0) B x) := by
  unfold mirrorPlace
  rw [Equiv.symm_apply_apply]

/-- The closed curve through a marked point of two joined smoothings is that of its boundary
point. -/
theorem eq_joinLoop_of_mk_eq {A : ∀ i, Smoothing (ks i)} {B : Smoothing (ks 0)}
    (m : B.Renumbering ρ (A 1)) (γ : (joining ρ).SubstLoop fun i => (A i).toArcDiagram)
    {z : SubstEnd (Fin 2) ks 0 (fun _ => Fin 0) (fun _ i => i.elim0)}
    (hz : Quotient.mk _ z = γ.1) :
    (Sum.inr (Sum.inr γ) : ((joining ρ).smoothing A).Loop) =
      joinLoop m (Sum.inl (joinPoint ρ (seamEnd z))) := by
  refine congrArg (fun γ => (Sum.inr (Sum.inr γ) : ((joining ρ).smoothing A).Loop)) ?_
  rw [curveThrough_joinPoint]
  exact Subtype.ext (hz.symm.trans ((joining ρ).curveThrough_seamEnd A z).symm)

/-- Only a loop lies on the circle of a loop. -/
theorem _root_.BarNatan.Smoothing.eq_of_onCircle_inr {k : ℕ} {A A' : Smoothing k}
    {x : Port A A'} {l : A.Loop ⊕ A'.Loop} (h : A.OnCircle A' x (Sum.inr l)) : x = Sum.inr l := by
  rcases x with i | l'
  · exact h.elim
  · exact congrArg Sum.inr h

variable {C G} in
/-- Adjacent places of the surface in the joined holes are glued in the stack. -/
theorem glue_stackPlace_of_mapAdj (hG : Cobordism.IsRenumbered m m' (reflect G) (C 1))
    {u v : (joining ρ).MapVertex O O'} (h : (joining ρ).mapAdj C u v) :
    (G.glue (C 0)).r (stackPlace m m' u) (stackPlace m m' v) := by
  have hr := (G.glue (C 0)).refl
  have hend : ∀ x, stackPlace m m' ((joining ρ).endVertex O O' x) = Sum.inl (joinPoint ρ x) := by
    rintro (q | ⟨i, p⟩)
    · exact q.elim0
    · fin_cases i <;> rfl
  rcases h with ⟨i, p, p', rfl, rfl, h⟩ | ⟨x, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨i, l, rfl, rfl⟩ |
      ⟨i, l, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩
  · fin_cases i
    · exact G.glue_upPort (C 0) h
    · refine G.glue_lowPort (C 0) ?_
      have h' := hG.rel_iff ((renumberPort m m').symm p) ((renumberPort m m').symm p')
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
      exact h'.1 h
  · rw [hend, hend, joinPoint_pair]
  · exact l.elim0
  · fin_cases i
    · have h1 := Smoothing.eq_of_onCircle_inr (onCircle_joinPort m (Sum.inr (Sum.inr l)))
      change (G.glue (C 0)).r (midPlace (joinPort m (joinLoop m (Sum.inr (Sum.inr l))))) _
      rw [h1]
      exact hr _
    · obtain ⟨l, rfl⟩ := m.loop.surjective l
      have h1 := Smoothing.eq_of_onCircle_inr (onCircle_joinPort m (Sum.inr (Sum.inl l)))
      change (G.glue (C 0)).r (midPlace (joinPort m (joinLoop m (Sum.inr (Sum.inl l)))))
        (mirrorPlace m m' (renumberPort m m' (Sum.inr (Sum.inl l))))
      rw [h1, mirrorPlace_renumberPort]
      exact hr _
  · fin_cases i
    · have h1 := Smoothing.eq_of_onCircle_inr (onCircle_joinPort m' (Sum.inr (Sum.inr l)))
      change (G.glue (C 0)).r (keepPort (O 0) (joinPort m' (joinLoop m' (Sum.inr (Sum.inr l))))) _
      rw [h1]
      exact hr _
    · obtain ⟨l, rfl⟩ := m'.loop.surjective l
      have h1 := Smoothing.eq_of_onCircle_inr (onCircle_joinPort m' (Sum.inr (Sum.inl l)))
      change (G.glue (C 0)).r (keepPort (O 0) (joinPort m' (joinLoop m' (Sum.inr (Sum.inl l)))))
        (mirrorPlace m m' (renumberPort m m' (Sum.inr (Sum.inr l))))
      rw [h1, mirrorPlace_renumberPort]
      exact hr _
  · rw [seamVertex_eq_endVertex, hend, eq_joinLoop_of_mk_eq m γ hz]
    exact glue_midPlace C G ((DottedCobordism.ofCobordism (Cobordism.id (O 0))).rel_of_onCircle
      (onCircle_joinPort m _))
  · rw [seamVertex_eq_endVertex, hend, eq_joinLoop_of_mk_eq m' γ hz]
    exact (DottedCobordism.ofCobordism (G.comp (C 0))).rel_of_onCircle (onCircle_joinPort m' _)
  · exact q.elim0
  · exact q.elim0

section Glue

variable {m m' C G} (hG : Cobordism.IsRenumbered m m' (reflect G) (C 1)) (E : Smoothing 0)
  [IsEmpty E.Loop]

/-- The place of the surface at a port of the upper cobordism of the stack. -/
theorem surfacePlace_upPort (p : Port (O 0) (O' 0)) :
    surfacePlace m' (upPort B p) = (joining ρ).holePort O O' 0 p := by
  rcases p with i | l | l <;> rfl

/-- The two copies of a loop of `O 0` lie on one component of the surface placed atop the bent
product cobordism. -/
theorem capGlue_loop (l : (O 0).Loop) :
    ((joining ρ).capGlue C (bend m E (Cobordism.id (O 0)))).r
      ((joining ρ).holePort O O' 0 (Sum.inr (Sum.inl l)))
      ((joining ρ).holePort O O' 1 (Sum.inr (Sum.inl (m.loop l)))) := by
  have h0 := (joining ρ).capGlue_of_mapGlue C (bend m E (Cobordism.id (O 0)))
    (Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨0, l, rfl, rfl⟩))
  have h1 := (joining ρ).capGlue_of_mapGlue C (bend m E (Cobordism.id (O 0)))
    (Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨1, m.loop l, rfl, rfl⟩))
  have h2 := (joining ρ).capGlue_of_rel C (bend m E (Cobordism.id (O 0)))
    ((bend_rel_joinLoop m E (Cobordism.id (O 0)) (Sum.inr (Sum.inr l)) (Sum.inr (Sum.inl l))).2
      ((id_rel_inr_iff (O 0) _ _).2 rfl))
  exact Setoid.trans' _ (Setoid.symm' _ h0) (Setoid.trans' _ h2 h1)

variable (C) in
/-- The port of the mirror image at a port of the lower cobordism of the stack lies on the
component of the surface through the place of the port. -/
theorem capGlue_surfacePlace_lowPort (p : Port B (O 0)) :
    ((joining ρ).capGlue C (bend m E (Cobordism.id (O 0)))).r (surfacePlace m' (lowPort (O' 0) p))
      ((joining ρ).holePort O O' 1 (renumberPort m m' (swapPort B (O 0) p))) := by
  rcases p with i | l | l
  · exact (joining ρ).capGlue_of_mapGlue C (bend m E (Cobordism.id (O 0)))
      (Relation.EqvGen.rel _ _ (Or.inr <| Or.inl ⟨Sum.inr ⟨0, i⟩, rfl, rfl⟩))
  · exact Setoid.refl' _ _
  · exact capGlue_loop E l

include hG in
/-- Glued places of the stack lie on one component of the surface. -/
theorem capGlue_surfacePlace {x y : Mid B (O 0) (O' 0)} (h : (G.glue (C 0)).r x y) :
    ((joining ρ).capGlue C (bend m E (Cobordism.id (O 0)))).r (surfacePlace m' x)
      (surfacePlace m' y) := by
  have hglue : G.glue (C 0) ≤ Setoid.comap (surfacePlace m')
      ((joining ρ).capGlue C (bend m E (Cobordism.id (O 0)))) := by
    refine Setoid.eqvGen_le fun a b hab => ?_
    rcases hab with ⟨p, hp, q, hq, hpq⟩ | ⟨p, hp, q, hq, hpq⟩
    · rw [eq_lowPort_of_mem_asLow hp, eq_lowPort_of_mem_asLow hq]
      change ((joining ρ).capGlue C (bend m E (Cobordism.id (O 0)))).r
        (surfacePlace m' (lowPort (O' 0) p)) (surfacePlace m' (lowPort (O' 0) q))
      refine Setoid.trans' _ (capGlue_surfacePlace_lowPort C E p) (Setoid.trans' _ ?_
        (Setoid.symm' _ (capGlue_surfacePlace_lowPort C E q)))
      refine (joining ρ).capGlue_of_mapGlue C _ (Relation.EqvGen.rel _ _
        (Or.inl ⟨1, _, _, rfl, rfl, (hG.rel_iff _ _).2 ?_⟩))
      rw [reflect_rel, swapPort_swapPort, swapPort_swapPort]
      exact hpq
    · rw [eq_upPort_of_mem_asUp hp, eq_upPort_of_mem_asUp hq]
      change ((joining ρ).capGlue C (bend m E (Cobordism.id (O 0)))).r
        (surfacePlace m' (upPort B p)) (surfacePlace m' (upPort B q))
      rw [surfacePlace_upPort, surfacePlace_upPort]
      exact (joining ρ).capGlue_of_mapGlue C _ (Relation.EqvGen.rel _ _
        (Or.inl ⟨0, _, _, rfl, rfl, hpq⟩))
  exact hglue h

variable (m' C) in
/-- The place of the surface at the place of a port of the product cobordism lies on the component
through the closed curve of the port. -/
theorem capGlue_botLoop (x : Port (O 0) (O 0)) :
    ((joining ρ).capGlue C (bend m E (Cobordism.id (O 0)))).r
      ((joining ρ).botLoop O O' (joinLoop m x)) (surfacePlace m' (midPlace x)) := by
  have h := fun u v => (joining ρ).capGlue_of_mapGlue C (bend m E (Cobordism.id (O 0)))
    (u := u) (v := v)
  rcases x with i | l | l
  · exact h _ _ (Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨_, Sum.inl (Sum.inr ⟨0, i⟩), rfl, rfl, rfl⟩))
  · refine Setoid.trans' _ (h _ _ (Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨1, m.loop l, rfl, rfl⟩))) (Setoid.symm' _ (capGlue_loop E l))
  · exact h _ _ (Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨0, l, rfl, rfl⟩))

variable (m C) in
/-- The place of the surface at a port that is kept lies on the component through the closed curve
of the port. -/
theorem capGlue_topLoop (x : Port B (O' 0)) :
    ((joining ρ).capGlue C (bend m E (Cobordism.id (O 0)))).r
      ((joining ρ).topLoop O O' (joinLoop m' x)) (surfacePlace m' (keepPort (O 0) x)) := by
  have h := fun u v => (joining ρ).capGlue_of_mapGlue C (bend m E (Cobordism.id (O 0)))
    (u := u) (v := v)
  rcases x with i | l | l
  · exact h _ _ (Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inl ⟨_, Sum.inl (Sum.inr ⟨0, i⟩), rfl, rfl, rfl⟩))
  · exact h _ _ (Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨1, m'.loop l, rfl, rfl⟩))
  · exact h _ _ (Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨0, l, rfl, rfl⟩))

variable (C) in
/-- A place of the surface lies on the component through the place of the surface at its place in
the stack. -/
theorem capGlue_surfacePlace_stackPlace (u : (joining ρ).MapVertex O O') :
    ((joining ρ).capGlue C (bend m E (Cobordism.id (O 0)))).r u
      (surfacePlace m' (stackPlace m m' u)) := by
  rcases u with (i | l | l) | ⟨i, p⟩
  · exact i.elim0
  · have h := capGlue_botLoop m' C E (m := m) (joinPort m l)
    rw [joinLoop_joinPort] at h
    exact h
  · have h := capGlue_topLoop m C E (m' := m') (joinPort m' l)
    rw [joinLoop_joinPort] at h
    exact h
  · fin_cases i
    · change ((joining ρ).capGlue C (bend m E (Cobordism.id (O 0)))).r _
        (surfacePlace m' (upPort B p))
      rw [surfacePlace_upPort]
      exact Setoid.refl' _ _
    · obtain ⟨p, rfl⟩ := (renumberPort m m').surjective p
      obtain ⟨p, rfl⟩ := (swapPort B (O 0)).surjective p
      change ((joining ρ).capGlue C (bend m E (Cobordism.id (O 0)))).r _
        (surfacePlace m' (mirrorPlace m m' (renumberPort m m' (swapPort B (O 0) p))))
      rw [mirrorPlace_renumberPort, swapPort_swapPort]
      exact Setoid.symm' _ (capGlue_surfacePlace_lowPort C E p)

include hG in
/-- **The components of the surface placed atop the bent product cobordism** are those of the
stack of the two cobordisms. -/
theorem capGlue_iff (u v : (joining ρ).MapVertex O O') :
    ((joining ρ).capGlue C (bend m E (Cobordism.id (O 0)))).r u v ↔
      (G.glue (C 0)).r (stackPlace m m' u) (stackPlace m m' v) := by
  constructor
  · refine (joining ρ).rel_of_capGlue (Setoid.comap (stackPlace m m') (G.glue (C 0)))
      (fun u v => glue_stackPlace_of_mapAdj m m' hG) fun l l' h => ?_
    exact glue_midPlace C G ((bend_rel m E (Cobordism.id (O 0)) l l').1 h)
  · intro h
    exact Setoid.trans' _ (capGlue_surfacePlace_stackPlace C E u) (Setoid.trans' _
      (capGlue_surfacePlace hG E h) (Setoid.symm' _ (capGlue_surfacePlace_stackPlace C E v)))

include hG in
/-- **Bending and composition**: let `C 1` be the mirror image of a cobordism `G` turned upside
down.  The cobordisms `C 0` and `C 1` side by side, atop the bent product cobordism, make up the
bent composite of `G` and `C 0`. -/
theorem bend_comp_map (hD : (joining ρ).IsDrawable)
    (h : ∀ l : (O 0).Loop, ∃ x, (G.glue (C 0)).r (Sum.inr (Sum.inr (Sum.inl l))) (keepPort _ x)) :
    (bend m E (Cobordism.id (O 0))).comp ((joining ρ).map C) = bend m' E (G.comp (C 0)) := by
  have hmid : ∀ x : Port (O 0) (O 0), ∃ y, (G.glue (C 0)).r (midPlace x) (keepPort _ y) := by
    rintro (i | l | l)
    · exact ⟨Sum.inl i, (G.glue (C 0)).refl _⟩
    · exact h l
    · exact h l
  have hcirc : ∀ y, (G.glue (C 0)).r (keepPort _ (joinPort m' (joinLoop m' y)))
      (keepPort (O 0) y) := fun y =>
    (DottedCobordism.ofCobordism (G.comp (C 0))).rel_of_onCircle (onCircle_joinPort m' y)
  refine ext_of_weight (fun x y => ?_) (fun x => ?_) ?_
  · rcases x with i | l | l
    · exact i.elim0
    · exact isEmptyElim l
    rcases y with i | l' | l'
    · exact i.elim0
    · exact isEmptyElim l'
    rw [comp_map_rel_iff, capGlue_iff hG, bend_rel]
    exact Iff.rfl
  · rcases x with i | l | l
    · exact i.elim0
    · exact isEmptyElim l
    classical
    let K : Finset (Mid B (O 0) (O' 0)) := G.glueCls (C 0) (keepPort (O 0) (joinPort m' l))
    have hK : ∀ u, ((joining ρ).capGlue C (bend m E (Cobordism.id (O 0)))).r
        ((joining ρ).topLoop O O' l) u ↔ stackPlace m m' u ∈ K := fun u => by
      rw [capGlue_iff hG, mem_glueCls]
      exact Iff.rfl
    let A : Finset (Port E ((joining ρ).smoothing O)) := Finset.univ.filter fun x =>
      ∃ l', x = Sum.inr (Sum.inr l') ∧ midPlace (joinPort m l') ∈ K
    have hA : ∀ l', Sum.inr (Sum.inr l') ∈ A ↔ midPlace (joinPort m l') ∈ K := fun l' => by
      simp [A]
    have h1 := weightIn_bend m E (Cobordism.id (O 0)) (Finset.univ.filter fun x => midPlace x ∈ K)
      (fun x hx y hxy => Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_glueCls _ _).2
        ((G.glue (C 0)).trans ((mem_glueCls _ _).1 (Finset.mem_filter.1 hx).2)
          (glue_midPlace C G hxy))⟩) A (fun l' => by simp [hA])
    have h2 := weightIn_bend m' E (G.comp (C 0)) ((G.comp (C 0)).cls (joinPort m' l))
      (fun x hx y hxy => (mem_cls _).2 ((G.comp (C 0)).rel.trans ((mem_cls _).1 hx) hxy))
      ((bend m' E (G.comp (C 0))).cls (Sum.inr (Sum.inr l)))
      (fun l' => by rw [mem_cls, mem_cls, bend_rel])
    have h3 := (joining ρ).weight_comp_map C (bend m E (Cobordism.id (O 0))) hD l A
      (fun l' => (hA l').trans (hK ((joining ρ).botLoop O O' l')).symm)
      (fun i => Finset.univ.filter fun p => stackPlace m m' (Sum.inr ⟨i, p⟩) ∈ K)
      (fun i p => by rw [hK, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]; rfl)
    have h4 : (C 1).weightIn
        (Finset.univ.filter fun p => stackPlace m m' (Sum.inr ⟨1, p⟩) ∈ K) =
        G.weightIn (Finset.univ.filter fun p => lowPort (O' 0) p ∈ K) := by
      refine Eq.trans ?_ ((hG.weightIn_map _).trans (sum_partWeight_reflect G _))
      refine (C 1).weightIn_congr fun p => ?_
      rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_filter,
        and_iff_right (Finset.mem_univ _), and_iff_right (Finset.mem_univ _)]
      exact Iff.rfl
    have h5 : (G.comp (C 0)).weightIn ((G.comp (C 0)).cls (joinPort m' l)) =
        G.weightIn (Finset.univ.filter fun p => lowPort (O' 0) p ∈ K) +
          (C 0).weightIn (Finset.univ.filter fun p => upPort B p ∈ K) :=
      (sum_partWeight_cls (G.comp (C 0)) (joinPort m' l)).trans (weight_comp G (C 0) _)
    have h6 : (Cobordism.id (O 0)).weightIn (Finset.univ.filter fun x => midPlace x ∈ K) = 0 :=
      sum_partWeight_id _ _
    have h7 := sum_partWeight_cls (bend m' E (G.comp (C 0))) (Sum.inr (Sum.inr l))
    rw [h3, Fin.sum_univ_two, h4, h1, h6]
    refine Eq.trans ?_ (h2.symm.trans h7)
    rw [h5]
    have h8 : (Finset.univ.filter fun i : Fin (ks 0) => Even (i : ℕ) ∧ Sum.inl i ∈
        Finset.univ.filter fun x : Port (O 0) (O 0) => midPlace x ∈ K) =
        Finset.univ.filter fun i : Fin (ks 0) => Even (i : ℕ) ∧ Sum.inl i ∈
          (G.comp (C 0)).cls (joinPort m' l) := by
      refine Finset.filter_congr fun i _ => and_congr_right fun _ => ?_
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), mem_cls]
      exact mem_glueCls _ _
    rw [h8]
    change 0 + _ + ((C 0).weightIn (Finset.univ.filter fun p => upPort B p ∈ K) + _) = _
    ring
  · rw [(joining ρ).comp_map_closed, Fin.sum_univ_two, hG.closed_eq]
    · change 0 + ((C 0).closed + G.closed) = G.closed + (C 0).closed + Multiset.map _ (Finset.val _)
      have h0 : ((Finset.univ.image (G.glueCls (C 0))).filter
          fun K => ∀ x, keepPort (O 0) x ∉ K) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun K hK hx => ?_
        obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hK
        rcases z with i | l | l | l
        · exact hx (Sum.inl i) ((mem_glueCls _ _).2 ((G.glue (C 0)).refl _))
        · exact hx (Sum.inr (Sum.inl l)) ((mem_glueCls _ _).2 ((G.glue (C 0)).refl _))
        · obtain ⟨x, hx'⟩ := h l
          exact hx x ((mem_glueCls _ _).2 hx')
        · exact hx (Sum.inr (Sum.inr l)) ((mem_glueCls _ _).2 ((G.glue (C 0)).refl _))
      rw [h0, Finset.empty_val, Multiset.map_zero, add_zero, zero_add, add_comm]
    · intro l
      obtain ⟨y, hy⟩ := hmid (joinPort m l)
      refine ⟨joinLoop m' y, (capGlue_iff hG E _ _).2 ((G.glue (C 0)).trans hy ?_)⟩
      exact (G.glue (C 0)).symm (hcirc y)

end Glue

end ArcDiagram

end BarNatan
