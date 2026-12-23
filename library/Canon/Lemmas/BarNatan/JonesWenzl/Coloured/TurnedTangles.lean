import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.PadCaps
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.PadStack
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.StackTransport

/-!
# Tangles turned by half a turn

A tangle from `a` to `b` points turned by half a turn is one from `b` to `a` points, its arcs
those of the tangle read backwards along both edges.  Turning exchanges the factors of stacks,
naturally, hence also of products of complexes.

## Main definitions

* `BarNatan.turnArcs`, `BarNatan.turnOp`: the diagram and its operation.
* `BarNatan.turnSide`: where a point goes.

## Main results

* `BarNatan.turnOp_smoothing`: the arcs and circles of a turned smoothing.
* `BarNatan.nonempty_turnOp_stackComplex`: turning a product of complexes.
* `BarNatan.nonempty_turnOp_cupDiagram`: a turned cup is a cap.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open ArcDiagram
open TemperleyLiebB (Diagram)

attribute [local instance] additive_mapMat

/-- Exchanging two blocks twice. -/
theorem finAddFlip_finAddFlip {m n : ℕ} (p : Fin (m + n)) : finAddFlip (finAddFlip p) = p := by
  induction p using Fin.addCases <;> simp

/-- Where a point goes under half a turn. -/
def turnSide {a b : ℕ} : Fin b ⊕ Fin a → Fin a ⊕ Fin b :=
  Sum.elim (fun u => Sum.inr u.rev) fun v => Sum.inl v.rev

/-- Two half turns are none. -/
theorem turnSide_turnSide {a b : ℕ} (x : Fin b ⊕ Fin a) : turnSide (turnSide x) = x := by
  rcases x with u | u <;> simp [turnSide]

variable (a b c : ℕ)

/-- The diagram that turns a tangle from `a` to `b` points by half a turn. -/
def turnArcs : ArcDiagram (Fin 1) (fun _ => a + b) (b + a) where
  pair x := Sum.elim (fun q => Sum.inr ⟨0, finAddFlip q⟩) (fun y => Sum.inl (finAddFlip y.2)) x
  pair_pair := by
    rintro (q | ⟨i, p⟩)
    · exact congrArg Sum.inl (finAddFlip_finAddFlip q)
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact congrArg Sum.inr (congrArg (Sigma.mk 0) (finAddFlip_finAddFlip p))
  pair_ne := by rintro (q | y) h <;> cases h
  loops := 0

/-- The diagram that turns can be drawn. -/
theorem isDrawable_turnArcs : (turnArcs a b).IsDrawable := by
  refine (ArcDiagram.isDrawable_congr (D := radial (b + a)) (Equiv.sumCongr (Equiv.refl _)
    (Equiv.sigmaCongrRight fun _ => finAddFlip)) ?_ ?_).1 (isDrawable_radial _)
  · rintro (q | ⟨i, p⟩)
    · rfl
    · exact congrArg Sum.inr (congrArg (Sigma.mk i) (finAddFlip_finRotate p))
  · rintro (q | ⟨i, p⟩)
    · rfl
    · exact congrArg Sum.inl (finAddFlip_finAddFlip p).symm

/-- The arc at a point of the disk. -/
theorem turnArcs_pair_out (s : Fin b ⊕ Fin a) :
    (turnArcs a b).pair (Sum.inl (boundaryEquiv b a s)) =
      Sum.inr ⟨0, boundaryEquiv a b (turnSide s)⟩ :=
  congrArg Sum.inr (congrArg (Sigma.mk 0) (finAddFlip_boundaryEquiv b a s))

/-- The arc at a point of the hole. -/
theorem turnArcs_pair_hole (s : Fin a ⊕ Fin b) :
    (turnArcs a b).pair (Sum.inr ⟨0, boundaryEquiv a b s⟩) =
      Sum.inl (boundaryEquiv b a (turnSide s)) :=
  congrArg Sum.inl (finAddFlip_boundaryEquiv a b s)

/-- Two turned tangles in a stack, as a diagram with two holes. -/
def turnStackArcs : ArcDiagram (Fin 2) ![a + b, b + c] (c + a) :=
  ((stackArcs c b a).subst (pairParts (turnArcs a b) (turnArcs b c))).reindex outerSlot

/-- It can be drawn. -/
theorem isDrawable_turnStackArcs : (turnStackArcs a b c).IsDrawable :=
  ((isDrawable_stackArcs c b a).subst (isDrawable_pairParts (isDrawable_turnArcs a b)
    (isDrawable_turnArcs b c))).reindex outerSlot

/-- Its arcs are those of the substitution. -/
theorem turnStackArcs_pair_outer (x) :
    (turnStackArcs a b c).pair (outerJoin x) =
      outerJoin (((stackArcs c b a).subst
        (pairParts (turnArcs a b) (turnArcs b c))).pair x) := by
  change reindexEnd outerSlot (((stackArcs c b a).subst
    (pairParts (turnArcs a b) (turnArcs b c))).pair
      (reindexEndSymm outerSlot (reindexEnd outerSlot x))) = _
  rw [reindexEndSymm_reindexEnd]
  rfl

/-- Its arcs are those of a turned stack, the holes exchanged. -/
theorem turnStackArcs_pair_inner (x) :
    (turnStackArcs a b c).pair (innerSwapJoin x) =
      innerSwapJoin (((turnArcs a c).subst fun _ => stackArcs a b c).pair x) := by
  refine joinEnd_pair_of_rel (D := turnArcs a c) (E := fun _ => stackArcs a b c) (fun x => ?_) x
  let P := pairParts (turnArcs a b) (turnArcs b c)
  have upper : ∀ s, SubstRel (stackArcs c b a) P
      (Sum.inr ⟨0, Sum.inl (boundaryEquiv b a s)⟩)
      (substIncl (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv a b (turnSide s)⟩)) := fun s =>
    substRel_arc (E := P) (0 : Fin 2) (z := Sum.inl (boundaryEquiv b a s))
      (w := Sum.inr ⟨0, boundaryEquiv a b (turnSide s)⟩) (turnArcs_pair_out a b s)
  have lower : ∀ s, SubstRel (stackArcs c b a) P
      (Sum.inr ⟨1, Sum.inl (boundaryEquiv c b s)⟩)
      (substIncl (Sum.inr ⟨⟨1, 0⟩, boundaryEquiv b c (turnSide s)⟩)) := fun s =>
    substRel_arc (E := P) (1 : Fin 2) (z := Sum.inl (boundaryEquiv c b s))
      (w := Sum.inr ⟨0, boundaryEquiv b c (turnSide s)⟩) (turnArcs_pair_out b c s)
  have outer : ∀ {y z}, y ≠ z → SubstRel (stackArcs c b a) P (substIncl y) (substIncl z) →
      (turnStackArcs a b c).pair (outerJoin y) = outerJoin z := fun {y z} hne hr =>
    (turnStackArcs_pair_outer a b c y).trans (congrArg outerJoin (subst_pair_eq_of_rel hne hr))
  -- a bottom point of the disk
  have hA : ∀ k : Fin c, (turnStackArcs a b c).pair
        (innerSwapJoin (Sum.inl (boundaryEquiv c a (Sum.inl k)))) =
      innerSwapJoin (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv b c (Sum.inr k.rev)⟩) := fun k =>
    outer (y := Sum.inl (boundaryEquiv c a (Sum.inl k)))
      (z := Sum.inr ⟨⟨1, 0⟩, boundaryEquiv b c (Sum.inr k.rev)⟩) Sum.inl_ne_inr
      ((substRel_rim_out (stackArcs_pair_lower_bottom c b a k)).symm.trans (lower (Sum.inl k)))
  have rA : ∀ k : Fin c, SubstRel (turnArcs a c) (fun _ => stackArcs a b c)
      (substIncl (Sum.inl (boundaryEquiv c a (Sum.inl k))))
      (substIncl (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv b c (Sum.inr k.rev)⟩)) := fun k =>
    (substRel_rim_out (D := turnArcs a c) (i := (0 : Fin 1))
        (p := boundaryEquiv a c (Sum.inr k.rev)) (q := boundaryEquiv c a (Sum.inl k))
        (by rw [turnArcs_pair_hole]; simp [turnSide])).symm.trans
      (substRel_arc (E := fun _ => stackArcs a b c) (0 : Fin 1)
        (stackArcs_pair_upper_top a b c k.rev)).symm
  -- a top point of the disk
  have hB : ∀ i : Fin a, (turnStackArcs a b c).pair
        (innerSwapJoin (Sum.inl (boundaryEquiv c a (Sum.inr i)))) =
      innerSwapJoin (Sum.inr ⟨⟨0, 1⟩, boundaryEquiv a b (Sum.inl i.rev)⟩) := fun i =>
    outer (y := Sum.inl (boundaryEquiv c a (Sum.inr i)))
      (z := Sum.inr ⟨⟨0, 0⟩, boundaryEquiv a b (Sum.inl i.rev)⟩) Sum.inl_ne_inr
      ((substRel_rim_out (stackArcs_pair_upper_top c b a i)).symm.trans (upper (Sum.inr i)))
  have rB : ∀ i : Fin a, SubstRel (turnArcs a c) (fun _ => stackArcs a b c)
      (substIncl (Sum.inl (boundaryEquiv c a (Sum.inr i))))
      (substIncl (Sum.inr ⟨⟨0, 1⟩, boundaryEquiv a b (Sum.inl i.rev)⟩)) := fun i =>
    (substRel_rim_out (D := turnArcs a c) (i := (0 : Fin 1))
        (p := boundaryEquiv a c (Sum.inl i.rev)) (q := boundaryEquiv c a (Sum.inr i))
        (by rw [turnArcs_pair_hole]; simp [turnSide])).symm.trans
      (substRel_arc (E := fun _ => stackArcs a b c) (0 : Fin 1)
        (stackArcs_pair_lower_bottom a b c i.rev)).symm
  -- between the holes
  have hC : ∀ j : Fin b, (turnStackArcs a b c).pair
        (innerSwapJoin (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv b c (Sum.inl j)⟩)) =
      innerSwapJoin (Sum.inr ⟨⟨0, 1⟩, boundaryEquiv a b (Sum.inr j)⟩) := fun j => by
    have h₁ := lower (Sum.inr j.rev)
    have h₂ := upper (Sum.inl j.rev)
    simp only [turnSide, Sum.elim_inl, Sum.elim_inr, Fin.rev_rev] at h₁ h₂
    refine outer (y := Sum.inr ⟨⟨1, 0⟩, boundaryEquiv b c (Sum.inl j)⟩)
      (z := Sum.inr ⟨⟨0, 0⟩, boundaryEquiv a b (Sum.inr j)⟩) (fun h => ?_)
      (h₁.symm.trans ((substRel_rim_rim (stackArcs_pair_lower_top c b a j.rev)).trans h₂))
    obtain ⟨h₁, -⟩ := Sigma.mk.inj (Sum.inr_injective h)
    exact absurd (Sigma.mk.inj h₁).1 (by decide)
  have rC : ∀ j : Fin b, SubstRel (turnArcs a c) (fun _ => stackArcs a b c)
      (substIncl (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv b c (Sum.inl j)⟩))
      (substIncl (Sum.inr ⟨⟨0, 1⟩, boundaryEquiv a b (Sum.inr j)⟩)) := fun j =>
    substRel_arc (E := fun _ => stackArcs a b c) (0 : Fin 1)
      (stackArcs_pair_upper_bottom a b c j)
  rcases x with q | ⟨⟨i, ⟨l, hl⟩⟩, p⟩
  · obtain ⟨k | i, rfl⟩ := (boundaryEquiv c a).surjective q
    · exact ⟨_, _, Or.inl rfl, rA k, hA k⟩
    · exact ⟨_, _, Or.inl rfl, rB i, hB i⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    match l, hl, p with
    | 0, _, p =>
      obtain ⟨j | k, rfl⟩ := (boundaryEquiv b c).surjective p
      · exact ⟨_, _, Or.inl rfl, rC j, hC j⟩
      · refine ⟨_, _, Or.inr ?_, rA k.rev, hA k.rev⟩
        rw [Fin.rev_rev]
        rfl
    | 1, _, p =>
      obtain ⟨i | j, rfl⟩ := (boundaryEquiv a b).surjective p
      · refine ⟨_, _, Or.inr ?_, rB i.rev, hB i.rev⟩
        rw [Fin.rev_rev]
        rfl
      · exact ⟨_, _, Or.inr rfl, rC j, hC j⟩

/-- The two turned tangles close no curve. -/
theorem turnStackArcs_loops_outer : (turnStackArcs a b c).loops = 0 := by
  refine (subst_loops_of_rel (D := stackArcs c b a)
    (E := pairParts (turnArcs a b) (turnArcs b c)) ?_).trans ?_
  · rintro ⟨i, hi⟩ p
    match i, hi, p with
    | 0, _, p =>
      obtain ⟨s, rfl⟩ := (boundaryEquiv b a).surjective p
      exact ⟨Sum.inr ⟨⟨0, 0⟩, boundaryEquiv a b (turnSide s)⟩,
        substRel_arc (D := stackArcs c b a)
        (E := pairParts (turnArcs a b) (turnArcs b c)) (0 : Fin 2)
        (z := Sum.inl (boundaryEquiv b a s))
        (w := Sum.inr ⟨0, boundaryEquiv a b (turnSide s)⟩) (turnArcs_pair_out a b s)⟩
    | 1, _, p =>
      obtain ⟨s, rfl⟩ := (boundaryEquiv c b).surjective p
      exact ⟨Sum.inr ⟨⟨1, 0⟩, boundaryEquiv b c (turnSide s)⟩,
        substRel_arc (D := stackArcs c b a)
        (E := pairParts (turnArcs a b) (turnArcs b c)) (1 : Fin 2)
        (z := Sum.inl (boundaryEquiv c b s))
        (w := Sum.inr ⟨0, boundaryEquiv b c (turnSide s)⟩) (turnArcs_pair_out b c s)⟩
  · rw [Fin.sum_univ_two]
    rfl

/-- A turned stack closes no curve. -/
theorem turnArcs_subst_stackArcs_loops :
    ((turnArcs a c).subst fun _ => stackArcs a b c).loops = 0 := by
  rw [subst_loops_of_rel]
  · exact (zero_add _).trans (Finset.sum_eq_zero fun _ _ => rfl)
  · intro i p
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨s, rfl⟩ := (boundaryEquiv a c).surjective p
    exact ⟨_, substRel_rim_out (turnArcs_pair_hole a c s)⟩

variable (R : Type) [CommRing R]

/-- The operation that turns tangles from `a` to `b` points by half a turn. -/
def turnOp : ShiftedDotted R (a + b) ⥤ ShiftedDotted R (b + a) :=
  oneHoleOp (turnArcs a b) (isDrawable_turnArcs a b)

instance turnOp_additive : (turnOp a b R).Additive := oneHoleOp_additive _ _

/-- **Turning a stack exchanges its factors**, naturally. -/
def turnStackIso :
    stackBifunctor R a b c ⋙ turnOp a c R ≅
      CategoryTheory.Prod.swap _ _ ⋙
        (turnOp a b R).prod (turnOp b c R) ⋙ stackBifunctor R c b a :=
  Functor.isoWhiskerRight (stackBifunctorIso R a b c).symm _ ≪≫
    twoOneSwapIso (isDrawable_stackArcs a b c) (isDrawable_turnArcs a c)
      (isDrawable_turnStackArcs a b c) (turnStackArcs_pair_inner a b c)
      ((turnStackArcs_loops_outer a b c).trans (turnArcs_subst_stackArcs_loops a b c).symm) ≪≫
    Functor.isoWhiskerLeft _ (oneTwoCompIso (isDrawable_turnArcs a b) (isDrawable_turnArcs b c)
      (isDrawable_stackArcs c b a) (isDrawable_turnStackArcs a b c)
      (turnStackArcs_pair_outer a b c) rfl).symm ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (stackBifunctorIso R c b a))

variable {R a b c} {sh : ComplexShape ℤ}

/-- **Turning a product of complexes exchanges its factors.** -/
theorem nonempty_turnOp_stackComplex (hc : StepsByOne sh)
    {X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
    {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh} (hX : boundedAbove X)
    (hY : boundedAbove Y)
    (hY' : boundedAbove (((turnOp a b R).mapMat_.mapHomologicalComplex sh).obj Y))
    (hX' : boundedAbove (((turnOp b c R).mapMat_.mapHomologicalComplex sh).obj X)) :
    Nonempty (((turnOp a c R).mapMat_.mapHomologicalComplex sh).obj (stackComplex hc X Y hX hY) ≅
      stackComplex hc (((turnOp a b R).mapMat_.mapHomologicalComplex sh).obj Y)
        (((turnOp b c R).mapMat_.mapHomologicalComplex sh).obj X) hY' hX') := by
  have hX₁ := boundedAbove_mapMat (𝟭 (ShiftedDotted R (b + c))) hX
  have hY₁ := boundedAbove_mapMat (𝟭 (ShiftedDotted R (a + b))) hY
  obtain ⟨e⟩ := nonempty_mapped_stack_swap (Φ := turnOp a c R) (Φ' := 𝟭 _) (P := 𝟭 _) (Q := 𝟭 _)
    (P' := turnOp b c R) (Q' := turnOp a b R) (X := X) (Y := Y)
    (fun x y => (turnStackIso a b c R).app (x, y))
    (fun f g => (turnStackIso a b c R).hom.naturality (Prod.mkHom f g))
    hc hX₁ hY₁ hY' hX'
  exact ⟨((turnOp a c R).mapMat_.mapHomologicalComplex sh).mapIso
      (stackComplexMapIso hc hX hY hX₁ hY₁ (mapSummandsIdIso X).symm (mapSummandsIdIso Y).symm) ≪≫
    e ≪≫ mapSummandsIdIso _⟩

/-- **A turned smoothing**: its arcs read backwards along both edges, the same circles. -/
theorem turnOp_smoothing (O : Smoothing (a + b)) :
    (∀ x, (((turnArcs a b).smoothing fun _ => O).toDiagram (m := b) (n := a)).1 x =
        turnSide (O.toDiagram.1 (turnSide x))) ∧
      ((turnArcs a b).smoothing fun _ => O).loopCount = O.loopCount := by
  set E : Fin 1 → ArcDiagram (Fin 0) (fun i => i.elim0) (a + b) := fun _ => O.toArcDiagram
  have key : ∀ x, SubstRel (turnArcs a b) E (substIncl (Sum.inl (boundaryEquiv b a x)))
      (substIncl (Sum.inl (boundaryEquiv b a (turnSide (O.toDiagram.1 (turnSide x)))))) := fun x =>
    (((substRel_rim_out (D := turnArcs a b) (E := E) (i := (0 : Fin 1))
          (p := boundaryEquiv a b (turnSide x)) (q := boundaryEquiv b a x)
          (by rw [turnArcs_pair_hole, turnSide_turnSide])).symm).trans
      (substRel_arc (E := E) (0 : Fin 1) (z := Sum.inl (boundaryEquiv a b (turnSide x)))
        (w := Sum.inl (boundaryEquiv a b (O.toDiagram.1 (turnSide x))))
        (congrArg Sum.inl ((boundaryEquiv a b).apply_symm_apply _).symm))).trans
      (substRel_rim_out (turnArcs_pair_hole a b _))
  have hne : ∀ x, (Sum.inl (boundaryEquiv b a x) :
      ArcEnd (Σ _ : Fin 1, Fin 0) (fun y => y.2.elim0) (b + a)) ≠
        Sum.inl (boundaryEquiv b a (turnSide (O.toDiagram.1 (turnSide x)))) := fun x h => by
    have h' := congrArg turnSide ((boundaryEquiv b a).injective (Sum.inl_injective h))
    rw [turnSide_turnSide] at h'
    exact O.toDiagram.2.2.1 _ h'.symm
  refine ⟨fun x => ?_, ?_⟩
  · change (boundaryEquiv b a).symm
      (((turnArcs a b).smoothing fun _ => O).pair (boundaryEquiv b a x)) = _
    have : IsEmpty (Σ _ : Fin 1, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
    rw [Equiv.symm_apply_eq, (isDrawable_turnArcs a b).smoothing_pair]
    exact Sum.inl_injective (β := Σ y : Σ _ : Fin 1, Fin 0, Fin y.2.elim0)
      ((((turnArcs a b).subst E).inl_outerPair _).trans (subst_pair_eq_of_rel (hne x) (key x)))
  · have hl : ((turnArcs a b).subst E).loops = O.loopCount := by
      rw [subst_loops_of_rel]
      · exact (zero_add _).trans ((Fin.sum_univ_one _).trans rfl)
      · intro i p
        obtain rfl : i = 0 := Subsingleton.elim _ _
        obtain ⟨s, rfl⟩ := (boundaryEquiv a b).surjective p
        exact ⟨_, substRel_rim_out (turnArcs_pair_hole a b s)⟩
    refine Eq.trans ?_ hl
    change Fintype.card (Fin (turnArcs a b).loops ⊕ (Σ _ : Fin 1, O.Loop) ⊕
      (turnArcs a b).SubstLoop E) = _
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, ← add_assoc]
    rfl

/-- A cap read backwards is the cap at the mirrored places. -/
theorem capTo_rev {N M i j : ℕ} (h : N - 2 = M) (hi : i + 1 < N) (hj : j + 1 < N)
    (e : i + j + 2 = N) (x : Fin N ⊕ Fin M) :
    (capTo h j hj).1 (Sum.map Fin.rev Fin.rev x) =
      Sum.map Fin.rev Fin.rev ((capTo h i hi).1 x) := by
  let μ : Fin N ⊕ Fin M → Fin N ⊕ Fin M := Sum.map Fin.rev Fin.rev
  have flip : ∀ y, (capTo h j hj).1 (μ y) = μ ((capTo h i hi).1 y) →
      (capTo h j hj).1 (μ ((capTo h i hi).1 y)) =
        μ ((capTo h i hi).1 ((capTo h i hi).1 y)) := fun y hy => by
    rw [← hy, (capTo h j hj).2.1, (capTo h i hi).2.1]
  have right : (capTo h j hj).1 (μ (Sum.inl ⟨i + 1, hi⟩)) =
      μ ((capTo h i hi).1 (Sum.inl ⟨i + 1, hi⟩)) := by
    have h₁ : (capTo h i hi).1 (Sum.inl ⟨i + 1, hi⟩) = Sum.inl ⟨i, by omega⟩ := by
      rw [← capTo_apply_left h hi, (capTo h i hi).2.1]
    have e₁ : μ (Sum.inl ⟨i + 1, hi⟩) = Sum.inl ⟨j, by omega⟩ :=
      congrArg Sum.inl (Fin.ext (by simp only [Fin.val_rev]; omega))
    have e₂ : μ (Sum.inl ⟨i, by omega⟩) = Sum.inl ⟨j + 1, hj⟩ :=
      congrArg Sum.inl (Fin.ext (by simp only [Fin.val_rev]; omega))
    rw [h₁, e₁, e₂]
    exact capTo_apply_left h hj
  have straight : ∀ (u : Fin N) (v : Fin M),
      ((u : ℕ) < i ∧ (v : ℕ) = u) ∨ (i + 1 < (u : ℕ) ∧ (v : ℕ) + 2 = u) →
      (capTo h j hj).1 (μ (Sum.inl u)) = μ ((capTo h i hi).1 (Sum.inl u)) := fun u v huv => by
    rw [capTo_apply_straight h hi u v huv]
    exact capTo_apply_straight h hj _ _ (by simp only [Fin.val_rev]; omega)
  rcases x with u | v
  · rcases lt_trichotomy (u : ℕ) (i + 1) with hu | hu | hu
    · rcases Nat.lt_or_ge (u : ℕ) i with hu' | hu'
      · exact straight u ⟨u, by omega⟩ (Or.inl ⟨hu', rfl⟩)
      · have hfl := flip _ right
        have hu₀ : u = ⟨i, by omega⟩ := Fin.ext (by simp only; omega)
        have h₁ : (capTo h i hi).1 (Sum.inl ⟨i + 1, hi⟩) = Sum.inl u := by
          rw [hu₀, ← capTo_apply_left h hi, (capTo h i hi).2.1]
        rwa [h₁] at hfl
    · rw [show u = ⟨i + 1, hi⟩ from Fin.ext hu]
      exact right
    · exact straight u ⟨u - 2, by omega⟩ (Or.inr ⟨hu, by simp only; omega⟩)
  · let u : Fin N := ⟨if (v : ℕ) < i then v else v + 2, by split <;> omega⟩
    have huv : ((u : ℕ) < i ∧ (v : ℕ) = u) ∨ (i + 1 < (u : ℕ) ∧ (v : ℕ) + 2 = u) := by
      simp only [u]
      split <;> omega
    have := flip _ (straight u v huv)
    rwa [capTo_apply_straight h hi u v huv] at this

/-- **A turned cup is a cap** at the mirrored places. -/
theorem nonempty_turnOp_cupDiagram {n i j : ℕ} (hi : i + 1 < n) (hj : j + 1 < n)
    (e : i + j + 2 = n) (s : ℤ) :
    Nonempty ((turnOp (n - 2) n R).obj
        (ShiftedDotted.of R (Smoothing.ofDiagram (cupDiagram n i hi)) s) ≅
      ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram n j hj)) s) := by
  obtain ⟨h₁, h₂⟩ := turnOp_smoothing (Smoothing.ofDiagram (cupDiagram n i hi))
  refine ⟨ShiftedDotted.isoOfDiagram _ _ ((Subtype.ext (funext fun x => ?_)).trans
      (Smoothing.toDiagram_ofDiagram (capDiagram n j hj)).symm)
    (h₂.trans ((Smoothing.loopCount_ofDiagram _).trans (Smoothing.loopCount_ofDiagram _).symm))
    (Fin.sum_univ_one fun _ => s)⟩
  refine (h₁ x).trans ?_
  rw [Smoothing.toDiagram_ofDiagram]
  have hc : ∀ y : Fin (n - 2) ⊕ Fin n, (cupDiagram n i hi).1 y =
      Sum.swap ((capTo rfl i hi).1 (Sum.swap y)) := fun y => rfl
  have hμ : ∀ y : Fin n ⊕ Fin (n - 2),
      Sum.swap (turnSide y) = (Sum.map Fin.rev Fin.rev y : Fin n ⊕ Fin (n - 2)) := by
    rintro (y | y) <;> rfl
  have hμ' : ∀ y : Fin n ⊕ Fin (n - 2), (turnSide (Sum.swap y) : Fin n ⊕ Fin (n - 2)) =
      Sum.map Fin.rev Fin.rev y := by
    rintro (y | y) <;> rfl
  rw [hc, hμ, hμ', ← capTo_rev rfl hi hj e]
  exact congrArg (capDiagram n j hj).1 (by rcases x with x | x <;> simp)

end BarNatan

end
