/-
Adding straight strands commutes with stacking.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.StrandDiagrams
import Canon.Lemmas.BarNatan.JonesWenzl.StackMapped

/-!
# Added strands and stacking

Adding straight strands to two tangles and stacking them is stacking them and adding the strands,
naturally in both.

## Main results

* `BarNatan.padStackIso`: the natural isomorphism, for any places of the strands.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open ArcDiagram

variable {a b c l A B C : ℕ} (σa : Fin a ⊕ Fin l ≃ Fin A) (σb : Fin b ⊕ Fin l ≃ Fin B)
  (σc : Fin c ⊕ Fin l ≃ Fin C)

/-- The stacking diagram with straight strands added around it. -/
def paddedStackArcs : ArcDiagram (Fin 2) ![b + c, a + b] (A + C) :=
  ((padArcs σa σc).subst fun _ => stackArcs a b c).reindex innerSlot

/-- Its arcs are those of the substitution. -/
theorem paddedStackArcs_pair (x) :
    (paddedStackArcs σa σc (b := b)).pair (innerJoin x) =
      innerJoin (((padArcs σa σc).subst fun _ => stackArcs a b c).pair x) := by
  change reindexEnd innerSlot (((padArcs σa σc).subst fun _ => stackArcs a b c).pair
    (reindexEndSymm innerSlot (reindexEnd innerSlot x))) = _
  rw [reindexEndSymm_reindexEnd]
  rfl

/-- The points at the two ends of an arc between points of the outer circle lie on one curve. -/
theorem substRel_out_out {ι : Type*} {ks : ι → ℕ} {k : ℕ} {κ : ι → Type*} {ls : ∀ i, κ i → ℕ}
    [DecidableEq ι] [∀ i, DecidableEq (κ i)] {D : ArcDiagram ι ks k}
    {E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)} {q q' : Fin k}
    (h : D.pair (Sum.inl q) = Sum.inl q') :
    SubstRel D E (substIncl (Sum.inl q)) (substIncl (Sum.inl q')) :=
  show SubstRel D E (Sum.inl (Sum.inl q)) (Sum.inl (Sum.inl q')) from
    h ▸ curveSetoid_apply_arc (substArc_involutive D E) substSeam_involutive _

/-- The arc at a bottom point of an old strand. -/
theorem paddedStackArcs_pair_bottom (i : Fin a) :
    (paddedStackArcs σa σc (b := b)).pair
        (innerJoin (Sum.inl (boundaryEquiv A C (Sum.inl (σa (Sum.inl i)))))) =
      innerJoin (Sum.inr ⟨⟨0, 1⟩, boundaryEquiv a b (Sum.inl i)⟩) := by
  rw [paddedStackArcs_pair, subst_pair_eq_of_rel Sum.inl_ne_inr]
  exact ((substRel_arc (E := fun _ => stackArcs a b c) (0 : Fin 1)
    (stackArcs_pair_lower_bottom a b c i)).trans
      (substRel_rim_out (padPair_hole_bottom σa σc i))).symm

/-- The arc at a top point of an old strand. -/
theorem paddedStackArcs_pair_top (k : Fin c) :
    (paddedStackArcs σa σc (b := b)).pair
        (innerJoin (Sum.inl (boundaryEquiv A C (Sum.inr (σc (Sum.inl k)))))) =
      innerJoin (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv b c (Sum.inr k)⟩) := by
  rw [paddedStackArcs_pair, subst_pair_eq_of_rel Sum.inl_ne_inr]
  exact ((substRel_arc (E := fun _ => stackArcs a b c) (0 : Fin 1)
    (stackArcs_pair_upper_top a b c k)).trans
      (substRel_rim_out (padPair_hole_top σa σc k))).symm

/-- The arc at a bottom point of a new strand. -/
theorem paddedStackArcs_pair_new (t : Fin l) :
    (paddedStackArcs σa σc (b := b)).pair
        (innerJoin (Sum.inl (boundaryEquiv A C (Sum.inl (σa (Sum.inr t)))))) =
      innerJoin (Sum.inl (boundaryEquiv A C (Sum.inr (σc (Sum.inr t))))) := by
  rw [paddedStackArcs_pair, subst_pair_eq_of_rel (fun h => ?_)]
  · exact substRel_out_out (padPair_new_bottom σa σc t)
  · exact Sum.inl_ne_inr ((boundaryEquiv A C).injective (Sum.inl_injective h))

/-- The arc between the two holes. -/
theorem paddedStackArcs_pair_seam (j : Fin b) :
    (paddedStackArcs σa σc (b := b)).pair
        (innerJoin (Sum.inr ⟨⟨0, 1⟩, boundaryEquiv a b (Sum.inr j)⟩)) =
      innerJoin (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv b c (Sum.inl j)⟩) := by
  rw [paddedStackArcs_pair, subst_pair_eq_of_rel (fun h => ?_)]
  · exact substRel_arc (E := fun _ => stackArcs a b c) (0 : Fin 1)
      (stackArcs_pair_lower_top a b c j)
  · obtain ⟨h₁, -⟩ := Sigma.mk.inj (Sum.inr_injective h)
    exact absurd (eq_of_heq (Sigma.mk.inj h₁).2) (by decide)

/-- The arcs of the upper padded tangle in the stack. -/
theorem substRel_upper_pad {z w : ArcEnd (Fin 1) (fun _ => b + c) (B + C)}
    (h : padPair σb σc z = w) :
    SubstRel (stackArcs A B C) (pairParts (padArcs σb σc) (padArcs σa σb))
      (Sum.inr ⟨0, z⟩) (Sum.inr ⟨0, w⟩) :=
  substRel_arc (E := pairParts (padArcs σb σc) (padArcs σa σb)) (0 : Fin 2) (z := z) (w := w) h

/-- The arcs of the lower padded tangle in the stack. -/
theorem substRel_lower_pad {z w : ArcEnd (Fin 1) (fun _ => a + b) (A + B)}
    (h : padPair σa σb z = w) :
    SubstRel (stackArcs A B C) (pairParts (padArcs σb σc) (padArcs σa σb))
      (Sum.inr ⟨1, z⟩) (Sum.inr ⟨1, w⟩) :=
  substRel_arc (E := pairParts (padArcs σb σc) (padArcs σa σb)) (1 : Fin 2) (z := z) (w := w) h

/-- Stacking two tangles with added strands has the arcs of the common diagram. -/
theorem paddedStackArcs_pair_outer (x) :
    (paddedStackArcs σa σc (b := b)).pair (outerJoin x) =
      outerJoin (((stackArcs A B C).subst
        (pairParts (padArcs σb σc) (padArcs σa σb))).pair x) := by
  let P := pairParts (padArcs σb σc) (padArcs σa σb)
  refine joinEnd_pair_of_rel (D := stackArcs A B C) (E := P) (fun x => ?_) x
  have r₁ : ∀ i, SubstRel (stackArcs A B C) P
      (substIncl (Sum.inl (boundaryEquiv A C (Sum.inl (σa (Sum.inl i))))))
      (substIncl (Sum.inr ⟨⟨1, 0⟩, boundaryEquiv a b (Sum.inl i)⟩)) := fun i =>
    ((substRel_lower_pad σa σb σc (padPair_hole_bottom σa σb i)).trans
      (substRel_rim_out (stackArcs_pair_lower_bottom A B C _))).symm
  have r₂ : ∀ k, SubstRel (stackArcs A B C) P
      (substIncl (Sum.inl (boundaryEquiv A C (Sum.inr (σc (Sum.inl k))))))
      (substIncl (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv b c (Sum.inr k)⟩)) := fun k =>
    ((substRel_upper_pad σa σb σc (padPair_hole_top σb σc k)).trans
      (substRel_rim_out (stackArcs_pair_upper_top A B C _))).symm
  have r₃ : ∀ t, SubstRel (stackArcs A B C) P
      (substIncl (Sum.inl (boundaryEquiv A C (Sum.inl (σa (Sum.inr t))))))
      (substIncl (Sum.inl (boundaryEquiv A C (Sum.inr (σc (Sum.inr t)))))) := fun t =>
    (((substRel_rim_out (stackArcs_pair_lower_bottom A B C (σa (Sum.inr t)))).symm.trans
      (substRel_lower_pad σa σb σc (padPair_new_bottom σa σb t))).trans
      (substRel_rim_rim (stackArcs_pair_lower_top A B C (σb (Sum.inr t))))).trans
        ((substRel_upper_pad σa σb σc (padPair_new_bottom σb σc t)).trans
          (substRel_rim_out (stackArcs_pair_upper_top A B C _)))
  have r₄ : ∀ j, SubstRel (stackArcs A B C) P
      (substIncl (Sum.inr ⟨⟨1, 0⟩, boundaryEquiv a b (Sum.inr j)⟩))
      (substIncl (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv b c (Sum.inl j)⟩)) := fun j =>
    ((substRel_lower_pad σa σb σc (padPair_hole_top σa σb j)).trans
      (substRel_rim_rim (stackArcs_pair_lower_top A B C (σb (Sum.inl j))))).trans
        (substRel_upper_pad σa σb σc (padPair_hole_bottom σb σc j)).symm
  rcases x with q | ⟨⟨⟨i, hi⟩, ⟨k, hk⟩⟩, p⟩
  · obtain ⟨u | v, rfl⟩ := (boundaryEquiv A C).surjective q
    · obtain ⟨i | t, rfl⟩ := σa.surjective u
      · exact ⟨_, _, Or.inl rfl, r₁ i, paddedStackArcs_pair_bottom σa σc i⟩
      · exact ⟨_, _, Or.inl rfl, r₃ t, paddedStackArcs_pair_new σa σc t⟩
    · obtain ⟨k | t, rfl⟩ := σc.surjective v
      · exact ⟨_, _, Or.inl rfl, r₂ k, paddedStackArcs_pair_top σa σc k⟩
      · exact ⟨_, _, Or.inr rfl, r₃ t, paddedStackArcs_pair_new σa σc t⟩
  · obtain rfl : k = 0 := by omega
    match i, hi, p with
    | 0, _, p =>
      obtain ⟨j | k, rfl⟩ := (boundaryEquiv b c).surjective p
      · exact ⟨Sum.inr ⟨⟨1, 0⟩, boundaryEquiv a b (Sum.inr j)⟩,
          Sum.inr ⟨⟨0, 0⟩, boundaryEquiv b c (Sum.inl j)⟩, Or.inr rfl,
          r₄ j, paddedStackArcs_pair_seam σa σc j⟩
      · exact ⟨_, _, Or.inr rfl, r₂ k, paddedStackArcs_pair_top σa σc k⟩
    | 1, _, p =>
      obtain ⟨i | j, rfl⟩ := (boundaryEquiv a b).surjective p
      · exact ⟨_, _, Or.inr rfl, r₁ i, paddedStackArcs_pair_bottom σa σc i⟩
      · exact ⟨Sum.inr ⟨⟨1, 0⟩, boundaryEquiv a b (Sum.inr j)⟩,
          Sum.inr ⟨⟨0, 0⟩, boundaryEquiv b c (Sum.inl j)⟩, Or.inl rfl,
          r₄ j, paddedStackArcs_pair_seam σa σc j⟩

/-- The common diagram has no closed curve, seen from the inside. -/
theorem paddedStackArcs_loops :
    ((padArcs σa σc).subst fun _ => stackArcs a b c).loops = 0 := by
  rw [subst_loops_of_rel]
  · exact (zero_add _).trans (Finset.sum_eq_zero fun _ _ => rfl)
  · intro i p
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨s | s, rfl⟩ := (boundaryEquiv a c).surjective p
    · exact ⟨_, substRel_rim_out (padPair_hole_bottom σa σc s)⟩
    · exact ⟨_, substRel_rim_out (padPair_hole_top σa σc s)⟩

/-- Stacking two tangles with added strands closes no curve. -/
theorem stackArcs_subst_padArcs_loops :
    ((stackArcs A B C).subst (pairParts (padArcs σb σc) (padArcs σa σb))).loops = 0 := by
  rw [subst_loops_of_rel]
  · rw [Fin.sum_univ_two]
    exact (zero_add _).trans (zero_add 0)
  · let P := pairParts (padArcs σb σc) (padArcs σa σb)
    have low : ∀ u, ∃ x, SubstRel (stackArcs A B C) P
        (Sum.inr ⟨1, Sum.inl (boundaryEquiv A B (Sum.inl u))⟩) (substIncl x) := fun u =>
      ⟨_, substRel_rim_out (stackArcs_pair_lower_bottom A B C u)⟩
    have mid : ∀ v, ∃ x, SubstRel (stackArcs A B C) P
        (Sum.inr ⟨1, Sum.inl (boundaryEquiv A B (Sum.inr v))⟩) (substIncl x) := fun v => by
      obtain ⟨j | t, rfl⟩ := σb.surjective v
      · exact ⟨Sum.inr ⟨⟨1, 0⟩, boundaryEquiv a b (Sum.inr j)⟩,
          (substRel_lower_pad σa σb σc (padPair_hole_top σa σb j)).symm⟩
      · obtain ⟨x, hx⟩ := low (σa (Sum.inr t))
        exact ⟨x, (substRel_lower_pad σa σb σc (padPair_new_bottom σa σb t)).symm.trans hx⟩
    rintro ⟨i, hi⟩ p
    match i, hi, p with
    | 0, _, p =>
      obtain ⟨v | w, rfl⟩ := (boundaryEquiv B C).surjective p
      · obtain ⟨x, hx⟩ := mid v
        exact ⟨x, (substRel_rim_rim (stackArcs_pair_upper_bottom A B C v)).trans hx⟩
      · exact ⟨_, substRel_rim_out (stackArcs_pair_upper_top A B C w)⟩
    | 1, _, p =>
      obtain ⟨u | v, rfl⟩ := (boundaryEquiv A B).surjective p
      · exact low u
      · exact mid v

variable {R : Type} [CommRing R] {σa σb σc} (hab : (padArcs σa σb).IsDrawable)
  (hbc : (padArcs σb σc).IsDrawable) (hac : (padArcs σa σc).IsDrawable)

include hac in
/-- The common diagram can be drawn. -/
theorem isDrawable_paddedStackArcs : (paddedStackArcs σa σc (b := b)).IsDrawable :=
  (hac.subst fun _ => isDrawable_stackArcs a b c).reindex innerSlot

variable (R) in
/-- **Adding strands commutes with stacking**, naturally in both tangles. -/
def padStackIso :
    (oneHoleOp (R := R) (padArcs σb σc) hbc).prod (oneHoleOp (R := R) (padArcs σa σb) hab) ⋙
        stackBifunctor R A B C ≅
      stackBifunctor R a b c ⋙ oneHoleOp (R := R) (padArcs σa σc) hac :=
  Functor.isoWhiskerLeft _ (stackBifunctorIso R A B C).symm ≪≫
    oneTwoCompIso hbc hab (isDrawable_stackArcs A B C) (isDrawable_paddedStackArcs hac)
      (paddedStackArcs_pair_outer σa σb σc)
      ((paddedStackArcs_loops σa σc).trans (stackArcs_subst_padArcs_loops σa σb σc).symm) ≪≫
    (twoOneCompIso (isDrawable_stackArcs a b c) hac (isDrawable_paddedStackArcs hac)
      (paddedStackArcs_pair σa σc) rfl).symm ≪≫
    Functor.isoWhiskerRight (stackBifunctorIso R a b c) _

variable (R) in
/-- The value of `padStackIso` at two tangles. -/
def padStackObjIso (x : ShiftedDotted R (b + c)) (y : ShiftedDotted R (a + b)) :
    stackObj ((oneHoleOp (R := R) (padArcs σb σc) hbc).obj x)
        ((oneHoleOp (R := R) (padArcs σa σb) hab).obj y) ≅
      (oneHoleOp (R := R) (padArcs σa σc) hac).obj (stackObj x y) :=
  (padStackIso R hab hbc hac).app (x, y)

/-- The values of `padStackIso` are natural. -/
theorem padStackObjIso_naturality {x x' : ShiftedDotted R (b + c)} {y y' : ShiftedDotted R (a + b)}
    (f : x ⟶ x') (g : y ⟶ y') :
    stackMap ((oneHoleOp (R := R) (padArcs σb σc) hbc).map f)
        ((oneHoleOp (R := R) (padArcs σa σb) hab).map g) ≫
        (padStackObjIso R hab hbc hac x' y').hom =
      (padStackObjIso R hab hbc hac x y).hom ≫
        (oneHoleOp (R := R) (padArcs σa σc) hac).map (stackMap f g) :=
  (padStackIso R hab hbc hac).hom.naturality (Prod.mkHom f g)

attribute [local instance] additive_mapMat

variable {sh : ComplexShape ℤ}

include hab hbc hac in
/-- **Adding strands commutes with products of complexes.** -/
theorem nonempty_stackComplex_padArcs (hc : StepsByOne sh)
    {X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
    {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh} (hX : boundedAbove X)
    (hY : boundedAbove Y)
    (hX' : boundedAbove
      (((oneHoleOp (R := R) (padArcs σb σc) hbc).mapMat_.mapHomologicalComplex sh).obj X))
    (hY' : boundedAbove
      (((oneHoleOp (R := R) (padArcs σa σb) hab).mapMat_.mapHomologicalComplex sh).obj Y)) :
    Nonempty (stackComplex hc
        (((oneHoleOp (R := R) (padArcs σb σc) hbc).mapMat_.mapHomologicalComplex sh).obj X)
        (((oneHoleOp (R := R) (padArcs σa σb) hab).mapMat_.mapHomologicalComplex sh).obj Y)
        hX' hY' ≅
      ((oneHoleOp (R := R) (padArcs σa σc) hac).mapMat_.mapHomologicalComplex sh).obj
        (stackComplex hc X Y hX hY)) :=
  nonempty_stackComplex_map (G₁ := oneHoleOp (R := R) (padArcs σb σc) hbc)
    (G₂ := oneHoleOp (R := R) (padArcs σa σb) hab) (G₃ := oneHoleOp (R := R) (padArcs σa σc) hac)
    (padStackObjIso R hab hbc hac) (padStackObjIso_naturality hab hbc hac) hc hX hY hX' hY'

end BarNatan

end
