/-
Planar composition of product cobordisms.
-/
import Canon.BarNatan.PlanarComposition
import Canon.Lemmas.BarNatan.Genus
import Canon.Lemmas.BarNatan.PlanarGenus
import Canon.Lemmas.BarNatan.TwoStage

/-!
# Planar composition preserves identities

Placing the product cobordisms `O i × I` into the holes of an arc diagram `D` gives the product
cobordism over the smoothing obtained by placing the smoothings `O i` into the holes of `D`
(`BarNatan.ArcDiagram.map_id`).  This is one of the two functor laws of the planar algebra
structure on the cobordism categories.

## Outline

* Every component of a product cobordism is a curtain over an arc or a cylinder over a loop and
  has weight `0` (`BarNatan.Cobordism.partWeight_id_cls`).
* Every place of the glued surface lies on one curve of the composed smoothing
  (`BarNatan.ArcDiagram.idCurve`), adjacent places lie on the same curve, and a curve has at most
  two free ends (`BarNatan.eq_or_eq_through_of_curveSetoid`).  Hence the components of the glued
  surface are the curtains over the composed arcs and the cylinders over the composed loops.
-/

namespace BarNatan

section Curve

variable {Z : Type*} {a b : Z → Z}

/-- The two ends of an arc lie on one curve. -/
theorem curveSetoid_apply_a (ha : Function.Involutive a) (hb : Function.Involutive b) (z : Z) :
    (curveSetoid ha hb).r z (a z) :=
  Or.inr ⟨1, by rw [zpow_one, throughPerm_apply, hb z]⟩

/-- The two sides of a seam point lie on one curve. -/
theorem curveSetoid_apply_b (ha : Function.Involutive a) (hb : Function.Involutive b) (z : Z) :
    (curveSetoid ha hb).r z (b z) :=
  Or.inr (Equiv.Perm.SameCycle.refl _ _)

end Curve

variable {k : ℕ}

namespace Cobordism

/-- The boundary points related to the boundary point `a` in a product cobordism are `a` and the
other end of its arc. -/
theorem idLabel_inl_eq_iff (O : Smoothing k) (a i : Fin k) :
    idLabel O (Sum.inl a) = idLabel O (Sum.inl i) ↔ i = a ∨ i = O.pair a := by
  simp only [idLabel, Sum.inl.injEq]
  constructor
  · intro h
    rcases min_choice a (O.pair a) with h1 | h1 <;> rcases min_choice i (O.pair i) with h2 | h2 <;>
      rw [h1, h2] at h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, O.pair_pair])
    · exact Or.inr h.symm
    · exact Or.inl (by rw [← O.pair_pair i, ← h, O.pair_pair])
  · rintro (rfl | rfl)
    · rfl
    · rw [O.pair_pair, min_comm]

/-- The component of a loop in a product cobordism, a cylinder, has weight `0`. -/
theorem partWeight_id_cls_of_idLabel_eq (O : Smoothing k) (x : Port O O) (l : O.Loop)
    (hl : idLabel O x = Sum.inr (Sum.inl l)) :
    partWeight O O 0 ((Cobordism.id O).cls x) = 0 := by
  have hx : ∀ y : Port O O, (Cobordism.id O).rel.r x y ↔ Sum.inr (Sum.inl l) = idLabel O y :=
    fun y => by rw [← hl]; exact Iff.rfl
  have h1 : (Finset.univ.filter fun i : Fin k => Sum.inl i ∈ (Cobordism.id O).cls x) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cls, hx, Finset.notMem_empty,
      iff_false]
    exact Sum.inr_ne_inl
  have h2 : (Finset.univ.filter fun l' : O.Loop ⊕ O.Loop =>
      Sum.inr l' ∈ (Cobordism.id O).cls x) = {Sum.inl l, Sum.inr l} := by
    ext l'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cls, hx, Finset.mem_insert,
      Finset.mem_singleton]
    rcases l' with l' | l'
    · exact ⟨fun h => Or.inl (congrArg Sum.inl (Sum.inl_injective (Sum.inr_injective h)).symm),
        fun h => by
          rcases h with h | h
          · rw [h]; rfl
          · exact absurd h Sum.inl_ne_inr⟩
    · exact ⟨fun h => Or.inr (congrArg Sum.inr (Sum.inl_injective (Sum.inr_injective h)).symm),
        fun h => by
          rcases h with h | h
          · exact absurd h Sum.inr_ne_inl
          · rw [h]; rfl⟩
  unfold partWeight circleCount pointCount
  rw [h1, h2, Finset.image_empty, Finset.card_empty, Finset.card_pair Sum.inl_ne_inr]
  norm_num

/-- Every component of a product cobordism has weight `0`: it is a curtain or a cylinder. -/
theorem partWeight_id_cls (O : Smoothing k) (x : Port O O) :
    partWeight O O 0 ((Cobordism.id O).cls x) = 0 := by
  rcases x with a | l | l
  · have h1 : (Finset.univ.filter fun i : Fin k =>
        Sum.inl i ∈ (Cobordism.id O).cls (Sum.inl a)) = {a, O.pair a} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cls, Finset.mem_insert,
        Finset.mem_singleton]
      exact idLabel_inl_eq_iff O a i
    have h2 : (Finset.univ.filter fun l : O.Loop ⊕ O.Loop =>
        Sum.inr l ∈ (Cobordism.id O).cls (Sum.inl a)) = ∅ := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cls, Finset.notMem_empty,
        iff_false]
      rcases l with l | l <;> exact Sum.inl_ne_inr
    have h3 : (Finset.univ.filter (O.SameCircle O (O.pair a))) =
        Finset.univ.filter (O.SameCircle O a) := by
      refine Finset.filter_congr fun j _ => ?_
      have he := Smoothing.sameCircle_equivalence O O
      exact ⟨fun h => he.trans (Smoothing.sameCircle_pair O O a) h,
        fun h => he.trans (he.symm (Smoothing.sameCircle_pair O O a)) h⟩
    unfold partWeight circleCount pointCount
    rw [h1, h2, Finset.image_insert, Finset.image_singleton, h3, Finset.pair_eq_singleton,
      Finset.card_singleton, Finset.card_empty, Finset.card_pair (O.pair_ne a).symm]
    norm_num
  · exact partWeight_id_cls_of_idLabel_eq O _ l rfl
  · exact partWeight_id_cls_of_idLabel_eq O _ l rfl

end Cobordism

namespace ArcDiagram

section Label

variable {ι : Type} {ks : ι → ℕ}

/-- The curves of the smoothing obtained by placing the smoothings `O i` into the holes of `D`,
and the closed curves inside the pieces: the curves through marked points, the closed arcs of `D`
and the loops of the `O i`. -/
abbrev IdCurve (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) : Type :=
  Quotient (curveSetoid (substArc_involutive D fun i => (O i).toArcDiagram)
    (substSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := fun _ => Fin 0)
      (ls := fun _ i => i.elim0))) ⊕ Fin D.loops ⊕ Σ i, (O i).Loop

/-- The curve that a loop of the smoothing `D.smoothing O` is. -/
def loopCurve (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) :
    D.SmoothingLoop O → D.IdCurve O
  | Sum.inl l => Sum.inr (Sum.inl l)
  | Sum.inr (Sum.inl s) => Sum.inr (Sum.inr s)
  | Sum.inr (Sum.inr γ) => Sum.inl γ.1

/-- Different loops of the smoothing `D.smoothing O` are different curves. -/
theorem loopCurve_injective (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) :
    Function.Injective (D.loopCurve O) := by
  rintro (l | s | γ) (l' | s' | γ') h
  · exact congrArg Sum.inl (Sum.inl_injective (Sum.inr_injective h))
  · exact absurd (Sum.inr_injective h) Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact absurd (Sum.inr_injective h) Sum.inr_ne_inl
  · exact congrArg (fun s => Sum.inr (Sum.inl s)) (Sum.inr_injective (Sum.inr_injective h))
  · exact absurd h Sum.inr_ne_inl
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inl_ne_inr
  · exact congrArg (fun γ => Sum.inr (Sum.inr γ)) (Subtype.ext (Sum.inl_injective h))

/-- The curve on which a place of the surface obtained by placing product cobordisms into the
holes of `D` lies: a vertical line lies on the curve through its marked point, a loop on
itself. -/
def idCurve (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) :
    (Fin k ⊕ D.SmoothingLoop O ⊕ D.SmoothingLoop O) ⊕
      (Σ i, Fin (ks i) ⊕ (O i).Loop ⊕ (O i).Loop) → D.IdCurve O
  | Sum.inl (Sum.inl q) => Sum.inl (Quotient.mk _ (Sum.inl (Sum.inl q)))
  | Sum.inl (Sum.inr (Sum.inl l)) => D.loopCurve O l
  | Sum.inl (Sum.inr (Sum.inr l)) => D.loopCurve O l
  | Sum.inr ⟨i, Sum.inl p⟩ => Sum.inl (Quotient.mk _ (Sum.inl (Sum.inr ⟨i, p⟩)))
  | Sum.inr ⟨i, Sum.inr (Sum.inl l)⟩ => Sum.inr (Sum.inr ⟨i, l⟩)
  | Sum.inr ⟨i, Sum.inr (Sum.inr l)⟩ => Sum.inr (Sum.inr ⟨i, l⟩)

end Label

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {O : ∀ i, Smoothing (ks i)}

/-- The vertical line over a marked point lies on the curve through that point. -/
theorem idCurve_endVertex (D : ArcDiagram ι ks k) (x : ArcEnd ι ks k) :
    D.idCurve O (D.endVertex O O x) = Sum.inl (Quotient.mk _ (Sum.inl x)) := by
  rcases x with q | ⟨i, p⟩ <;> rfl

/-- The vertical line over a marked point of the pieces lies on the curve through that point. -/
theorem idCurve_seamVertex (D : ArcDiagram ι ks k)
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    D.idCurve O (D.seamVertex O O z) = Sum.inl (Quotient.mk _ z) := by
  rcases z with x | ⟨i, p | y⟩
  · exact idCurve_endVertex D x
  · refine congrArg Sum.inl (Quotient.sound ?_)
    exact curveSetoid_apply_b (substArc_involutive D fun i => (O i).toArcDiagram)
      (substSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := fun _ => Fin 0)
        (ls := fun _ i => i.elim0)) (Sum.inl (Sum.inr ⟨i, p⟩))
  · exact y.1.elim0

/-- Adjacent places of the surface obtained by placing product cobordisms into the holes of `D`
lie on the same curve. -/
theorem idCurve_eq_of_mapAdj (D : ArcDiagram ι ks k)
    (hO : ∀ q, (D.smoothing O).pair q = D.smoothingPair O q) {u v : D.MapVertex O O}
    (h : D.mapAdj (fun i => Cobordism.id (O i)) u v) : D.idCurve O u = D.idCurve O v := by
  have ha := substArc_involutive D fun i => (O i).toArcDiagram
  have hb := substSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := fun _ => Fin 0)
    (ls := fun _ i => i.elim0)
  rcases h with ⟨i, p, p', rfl, rfl, h⟩ | ⟨x, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨i, l, rfl, rfl⟩ |
    ⟨i, l, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ |
    ⟨q, rfl, rfl⟩
  · rcases p with a | l | l <;> rcases p' with a' | l' | l'
    · rcases (Cobordism.idLabel_inl_eq_iff (O i) a a').1 h with rfl | rfl
      · rfl
      · refine congrArg Sum.inl (Quotient.sound ?_)
        exact (curveSetoid ha hb).trans (curveSetoid_apply_b ha hb (Sum.inl (Sum.inr ⟨i, a⟩)))
          ((curveSetoid ha hb).trans (curveSetoid_apply_a ha hb _) (curveSetoid_apply_b ha hb _))
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · obtain rfl : l = l' := Sum.inl_injective (Sum.inr_injective h)
      rfl
    · obtain rfl : l = l' := Sum.inl_injective (Sum.inr_injective h)
      rfl
    · exact absurd h Sum.inr_ne_inl
    · obtain rfl : l = l' := Sum.inl_injective (Sum.inr_injective h)
      rfl
    · obtain rfl : l = l' := Sum.inl_injective (Sum.inr_injective h)
      rfl
  · rw [idCurve_endVertex, idCurve_endVertex]
    exact congrArg Sum.inl (Quotient.sound (curveSetoid_apply_a ha hb (Sum.inl x)))
  · rfl
  · rfl
  · rfl
  · rw [idCurve_seamVertex]
    exact congrArg Sum.inl hz.symm
  · rw [idCurve_seamVertex]
    exact congrArg Sum.inl hz.symm
  · refine congrArg Sum.inl (Quotient.sound ?_)
    have h1 := curveSetoid_through ha hb (z := Sum.inl (Sum.inl q)) rfl
    rw [through_inl_inl, ← hO q] at h1
    exact h1
  · refine congrArg Sum.inl (Quotient.sound ?_)
    have h1 := curveSetoid_through ha hb (z := Sum.inl (Sum.inl q)) rfl
    rw [through_inl_inl, ← hO q] at h1
    exact h1

/-- Ports of the planar composition of product cobordisms that lie on one component lie on one
component of the product cobordism. -/
theorem idLabel_eq_of_mapGlue_id (D : ArcDiagram ι ks k)
    (hO : ∀ q, (D.smoothing O).pair q = D.smoothingPair O q)
    {x y : Port (D.smoothing O) (D.smoothing O)}
    (h : (D.mapGlue fun i => Cobordism.id (O i)).r (D.outPort O O x) (D.outPort O O y)) :
    Cobordism.idLabel (D.smoothing O) x = Cobordism.idLabel (D.smoothing O) y := by
  have ha := substArc_involutive D fun i => (O i).toArcDiagram
  have hb := substSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := fun _ => Fin 0)
    (ls := fun _ i => i.elim0)
  have h1 : D.idCurve O (D.outPort O O x) = D.idCurve O (D.outPort O O y) :=
    Relation.EqvGen.eq_of_forall_eq (D.idCurve O) (fun u v huv => idCurve_eq_of_mapAdj D hO huv) h
  have hpl : ∀ (q : Fin k) (l : D.SmoothingLoop O),
      (Sum.inl (Quotient.mk _ (Sum.inl (Sum.inl q))) : D.IdCurve O) ≠ D.loopCurve O l := by
    rintro q (l | s | γ) h2
    · exact Sum.inl_ne_inr h2
    · exact Sum.inl_ne_inr h2
    · exact γ.2 _ (Sum.inl_injective h2) rfl
  rcases x with q | l | l <;> rcases y with q' | l' | l'
  · have h2 := eq_or_eq_through_of_curveSetoid ha hb (z := Sum.inl (Sum.inl q))
      (y := Sum.inl (Sum.inl q')) rfl rfl (Quotient.exact (Sum.inl_injective h1))
    rw [through_inl_inl, ← hO q] at h2
    refine (Cobordism.idLabel_inl_eq_iff (D.smoothing O) q q').2 ?_
    rcases h2 with h2 | h2
    · exact Or.inl (Sum.inl_injective (Sum.inl_injective h2))
    · exact Or.inr (Sum.inl_injective (Sum.inl_injective h2))
  · exact absurd h1 (hpl q l')
  · exact absurd h1 (hpl q l')
  · exact absurd h1.symm (hpl q' l)
  · obtain rfl : l = l' := loopCurve_injective D O h1
    rfl
  · obtain rfl : l = l' := loopCurve_injective D O h1
    rfl
  · exact absurd h1.symm (hpl q' l)
  · obtain rfl : l = l' := loopCurve_injective D O h1
    rfl
  · obtain rfl : l = l' := loopCurve_injective D O h1
    rfl

/-- In the planar composition of product cobordisms, the bottom and the top copy of a loop lie on
one component. -/
theorem mapGlue_id_botLoop_topLoop (D : ArcDiagram ι ks k) (l : D.SmoothingLoop O) :
    (D.mapGlue fun i => Cobordism.id (O i)).r (D.botLoop O O l) (D.topLoop O O l) := by
  rcases l with l | ⟨i, l⟩ | γ
  · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inl ⟨l, rfl, rfl⟩)))
  · refine Relation.EqvGen.trans _ (D.holePort O O i (Sum.inr (Sum.inl l))) _
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩)))))
      (Relation.EqvGen.trans _ (D.holePort O O i (Sum.inr (Sum.inr l))) _
        (Relation.EqvGen.rel _ _ (Or.inl ⟨i, _, _, rfl, rfl, rfl⟩))
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩))))))))
  · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    exact Relation.EqvGen.trans _ (D.seamVertex O O z) _
      (Relation.EqvGen.rel _ _
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨γ, z, hz, rfl, rfl⟩)))))))
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨γ, z, hz, rfl, rfl⟩)))))))))

/-- In the planar composition of product cobordisms, every port lies on the component of the
chosen port of its component in the product cobordism. -/
theorem mapGlue_id_idLabel (D : ArcDiagram ι ks k) (x : Port (D.smoothing O) (D.smoothing O)) :
    (D.mapGlue fun i => Cobordism.id (O i)).r (D.outPort O O x)
      (D.outPort O O (Cobordism.idLabel (D.smoothing O) x)) := by
  rcases x with q | l | l
  · change (D.mapGlue fun i => Cobordism.id (O i)).r (D.outPort O O (Sum.inl q))
      (D.outPort O O (Sum.inl (min q ((D.smoothing O).pair q))))
    rcases min_choice q ((D.smoothing O).pair q) with h | h
    · exact h.symm ▸ (D.mapGlue _).refl _
    · rw [h]
      exact (D.map fun i => Cobordism.id (O i)).rel_pair q
  · exact (D.mapGlue _).refl _
  · exact (D.mapGlue _).symm (mapGlue_id_botLoop_topLoop D l)

/-- Ports on one component of the product cobordism lie on one component of the planar
composition of product cobordisms. -/
theorem mapGlue_id_of_idLabel_eq (D : ArcDiagram ι ks k)
    {x y : Port (D.smoothing O) (D.smoothing O)}
    (h : Cobordism.idLabel (D.smoothing O) x = Cobordism.idLabel (D.smoothing O) y) :
    (D.mapGlue fun i => Cobordism.id (O i)).r (D.outPort O O x) (D.outPort O O y) := by
  have h1 := mapGlue_id_idLabel D x
  rw [h] at h1
  exact (D.mapGlue _).trans h1 ((D.mapGlue _).symm (mapGlue_id_idLabel D y))

/-- The pieces of a planar composition of product cobordisms have total weight `0`. -/
theorem mapWeight_id (D : ArcDiagram ι ks k) (K : Finset (D.MapVertex O O)) :
    D.mapWeight (fun i => Cobordism.id (O i)) K = 0 := by
  unfold mapWeight
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r hr => ?_
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hr
  have h0 : ((Cobordism.id (O i)).cls p).sup (Cobordism.id (O i)).genus = 0 :=
    le_antisymm (Finset.sup_le fun _ _ => le_rfl) (Nat.zero_le _)
  rw [h0]
  exact Cobordism.partWeight_id_cls (O i) p

/-- The genus assigned to a set of places that contains a whole component of the product
cobordism is `0`: the weights of the pieces vanish, and the component has either two boundary
points on a circle or two boundary loops. -/
theorem mapGenus_id (D : ArcDiagram ι ks k) (K : Finset (D.MapVertex O O))
    (x : Port (D.smoothing O) (D.smoothing O))
    (hK : ∀ y, Cobordism.idLabel (D.smoothing O) x = Cobordism.idLabel (D.smoothing O) y →
      D.outPort O O y ∈ K) :
    D.mapGenus (fun i => Cobordism.id (O i)) K = 0 := by
  unfold mapGenus mapEuler
  rw [mapWeight_id, add_zero]
  set P := Finset.univ.filter fun y => D.outPort O O y ∈ K
  have hmem : ∀ y, Cobordism.idLabel (D.smoothing O) x = Cobordism.idLabel (D.smoothing O) y →
      y ∈ P := fun y hy => Finset.mem_filter.2 ⟨Finset.mem_univ _, hK y hy⟩
  have key : 2 ≤ pointCount P / 2 + circleCount (D.smoothing O) (D.smoothing O) P := by
    rcases x with q | l | l
    · have h1 : 2 ≤ pointCount P := by
        unfold pointCount
        have hsub : ({q, (D.smoothing O).pair q} : Finset (Fin k)) ⊆
            Finset.univ.filter fun i => Sum.inl i ∈ P := by
          intro i hi
          rw [Finset.mem_insert, Finset.mem_singleton] at hi
          exact Finset.mem_filter.2
            ⟨Finset.mem_univ _, hmem _ ((Cobordism.idLabel_inl_eq_iff _ q i).2 hi)⟩
        have h3 := Finset.card_le_card hsub
        rwa [Finset.card_pair ((D.smoothing O).pair_ne q).symm] at h3
      have h2 : 1 ≤ circleCount (D.smoothing O) (D.smoothing O) P := by
        unfold circleCount
        have h3 : 0 < ((Finset.univ.filter fun i : Fin k => Sum.inl i ∈ P).image fun i =>
            Finset.univ.filter ((D.smoothing O).SameCircle (D.smoothing O) i)).card :=
          Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _
            (Finset.mem_filter.2 ⟨Finset.mem_univ q, hmem _ rfl⟩)⟩
        omega
      omega
    all_goals
      have h2 : 2 ≤ circleCount (D.smoothing O) (D.smoothing O) P := by
        unfold circleCount
        have hsub : ({Sum.inl l, Sum.inr l} :
            Finset ((D.smoothing O).Loop ⊕ (D.smoothing O).Loop)) ⊆
            Finset.univ.filter fun l' => Sum.inr l' ∈ P := by
          intro l' hl'
          rw [Finset.mem_insert, Finset.mem_singleton] at hl'
          rcases hl' with rfl | rfl
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem _ rfl⟩
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem _ rfl⟩
        have h3 := Finset.card_le_card hsub
        rw [Finset.card_pair Sum.inl_ne_inr] at h3
        omega
      omega
  rw [Int.toNat_eq_zero]
  have h4 : (2 : ℤ) ≤ ((pointCount P / 2 : ℕ) : ℤ) +
      (circleCount (D.smoothing O) (D.smoothing O) P : ℤ) := by exact_mod_cast key
  omega

/-- **Planar composition preserves identities.**  Placing the product cobordisms `O i × I` into
the holes of an arc diagram `D` gives the product cobordism of the smoothing `D.smoothing O`,
provided that the arcs of that smoothing are the composed curves. -/
theorem map_id (D : ArcDiagram ι ks k) (hO : ∀ q, (D.smoothing O).pair q = D.smoothingPair O q) :
    D.map (fun i => Cobordism.id (O i)) = Cobordism.id (D.smoothing O) := by
  refine Cobordism.ext' (fun x y => ⟨fun h => idLabel_eq_of_mapGlue_id D hO h,
    fun h => mapGlue_id_of_idLabel_eq D h⟩) (fun x => ?_) ?_
  · exact mapGenus_id D _ x fun y hy =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, mapGlue_id_of_idLabel_eq D hy⟩
  · exact Finset.sum_eq_zero fun i _ => rfl

end ArcDiagram

end BarNatan
