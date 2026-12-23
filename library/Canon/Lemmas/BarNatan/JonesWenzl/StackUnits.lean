/-
The identity tangle is a unit for stacking, naturally.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.StackFunctors
import Canon.Lemmas.BarNatan.JonesWenzl.ComposeSlots
import Canon.Lemmas.BarNatan.JonesWenzl.SubstCriterion
import Canon.Lemmas.BarNatan.PlanarRadial
import Canon.Lemmas.BarNatan.PlanarCrossingless
import Canon.Lemmas.BarNatan.PlanarGenus

/-!
# Units for stacking

Placing the identity tangle into one hole of the stacking diagram leaves the radial diagram, so
stacking with the unshifted identity tangle, above or below, is naturally isomorphic to the
identity functor.

## Main definitions

* `BarNatan.stackTopIdIso`, `BarNatan.stackBotIdIso`: the two unit laws.
-/

open CategoryTheory

namespace BarNatan

open TemperleyLiebB (Diagram)

variable {R : Type} [CommRing R]

/-- The arcs of the identity tangle join each bottom point to the top point above it. -/
theorem ofDiagram_id_pair (n : ℕ) (s : Fin n ⊕ Fin n) :
    (Smoothing.ofDiagram (Diagram.id n)).pair (boundaryEquiv n n s) = boundaryEquiv n n s.swap :=
  congrArg (fun t => boundaryEquiv n n ((Diagram.id n).1 t)) ((boundaryEquiv n n).symm_apply_apply s)

/-- The arcs of the identity tangle as an arc diagram without holes. -/
theorem ofDiagram_id_toArcDiagram_pair (n : ℕ) (s : Fin n ⊕ Fin n) :
    (Smoothing.ofDiagram (Diagram.id n)).toArcDiagram.pair (Sum.inl (boundaryEquiv n n s)) =
      Sum.inl (boundaryEquiv n n s.swap) :=
  congrArg Sum.inl (ofDiagram_id_pair n s)

namespace ArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
  {D : ArcDiagram ι ks k} {E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)}

/-- An arc from the outer circle that turns round in one hole and ends in another. -/
theorem subst_pair_outer_turn {q : Fin k} {i i' : ι} {p p' : Fin (ks i)} {r : Fin (ks i')}
    {y : Σ j, Fin (ls i' j)} (hD : D.pair (Sum.inl q) = Sum.inr ⟨i, p⟩)
    (hE : (E i).pair (Sum.inl p) = Sum.inl p') (hD' : D.pair (Sum.inr ⟨i, p'⟩) = Sum.inr ⟨i', r⟩)
    (hE' : (E i').pair (Sum.inl r) = Sum.inr y) :
    (D.subst E).pair (Sum.inl q) = Sum.inr ⟨⟨i', y.1⟩, y.2⟩ := by
  refine subst_pair_eq_of_iterate D E _ _ 3 ?_
  change throughStep (substArc D E) substSeam (throughStep (substArc D E) substSeam
    (throughStep (substArc D E) substSeam (Sum.inl (D.pair (Sum.inl q))))) = _
  rw [hD, substStep_hole, hE, substStep_rim, hD', substStep_hole, hE']
  rfl

/-- No closed curve arises when every outer point of an inserted diagram leads into a hole, or
back out to the outer circle or to a diagram where it leads into a hole. -/
theorem subst_loops_of_forall_turn
    (h : ∀ i p, (∃ y, (E i).pair (Sum.inl p) = Sum.inr y) ∨
      ∃ p', (E i).pair (Sum.inl p) = Sum.inl p' ∧ ((∃ q, D.pair (Sum.inr ⟨i, p'⟩) = Sum.inl q) ∨
        ∃ i' r y, D.pair (Sum.inr ⟨i, p'⟩) = Sum.inr ⟨i', r⟩ ∧
          (E i').pair (Sum.inl r) = Sum.inr y)) :
    (D.subst E).loops = D.loops + ∑ i, (E i).loops := by
  let T := throughStep (substArc D E) substSeam
  have hhole : ∀ i p, ∃ n, substSeam (T^[n] (Sum.inl (Sum.inr ⟨i, p⟩))) =
      T^[n] (Sum.inl (Sum.inr ⟨i, p⟩)) := fun i p => by
    rcases h i p with ⟨y, hy⟩ | ⟨p', hp, ⟨q, hq⟩ | ⟨i', r, y, hr, hy⟩⟩
    · refine ⟨1, ?_⟩
      simp only [T, Function.iterate_one, substStep_hole, hy]
      rfl
    · refine ⟨2, ?_⟩
      simp only [T, Function.iterate_succ_apply, Function.iterate_zero_apply, substStep_hole,
        hp, substStep_rim, hq]
      rfl
    · refine ⟨3, ?_⟩
      simp only [T, Function.iterate_succ_apply, Function.iterate_zero_apply, substStep_hole,
        hp, substStep_rim, hr, hy]
      rfl
  refine subst_loops_of_iterate D E ?_
  rintro ((q | ⟨i, p⟩) | ⟨i, (p | y)⟩)
  · exact ⟨0, rfl⟩
  · exact hhole i p
  · cases hd : D.pair (Sum.inr ⟨i, p⟩) with
    | inl q =>
      refine ⟨1, ?_⟩
      rw [Function.iterate_one, substStep_rim, hd]
      rfl
    | inr w =>
      obtain ⟨n, hn⟩ := hhole w.1 w.2
      refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply, substStep_rim, hd]
      exact hn
  · exact ⟨0, rfl⟩

end ArcDiagram

/-- A smoothing as the value of its own arc diagram on the empty family. -/
noncomputable def closedObjIso {k : ℕ} (O : Smoothing k)
    (F : ∀ i : Fin 0, ShiftedDotted R (i.elim0 : ℕ)) :
    (O.toArcDiagram.shiftedDotOp (R := R) O.toArcDiagram_isDrawable).obj F ≅
      ShiftedDotted.of R O 0 :=
  ShiftedDotted.isoOfIso R (O' := O)
    { pair_eq := fun q => by
        rw [ArcDiagram.IsDrawable.smoothing_pair O.toArcDiagram_isDrawable]
        have h : (O.toArcDiagram.subst fun i =>
            (Cob3Dotl.smoothing R (F i).obj.obj).toArcDiagram).pair (Sum.inl q) =
              Sum.inl (O.pair q) :=
          ArcDiagram.subst_pair_eq_of_iterate _ _ _ _ 0 rfl
        have : IsEmpty (Σ _ : Fin 0, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
        exact Sum.inl_injective ((ArcDiagram.inl_outerPair _ q).trans h)
      loop :=
        have : IsEmpty (O.toArcDiagram.SubstLoop fun i =>
            (Cob3Dotl.smoothing R (F i).obj.obj).toArcDiagram) :=
          isEmpty_closedCurve_of_forall_iterate (ArcDiagram.substArc_involutive _ _)
            ArcDiagram.substSeam_involutive (by
              rintro ((q | ⟨i, p⟩) | ⟨i, w⟩)
              · exact ⟨0, rfl⟩
              · exact i.elim0
              · exact i.elim0)
        (Equiv.sumEmpty _ _).trans (Fintype.equivFin O.Loop).symm }
    (Finset.sum_eq_zero fun i _ => i.elim0)

/-- The value of a closed diagram does not depend on the morphisms of the empty family. -/
theorem closedObjIso_naturality {k : ℕ} (O : Smoothing k)
    {F G : ∀ i : Fin 0, ShiftedDotted R (i.elim0 : ℕ)} (φ : F ⟶ G) :
    (O.toArcDiagram.shiftedDotOp (R := R) O.toArcDiagram_isDrawable).map φ ≫
        (closedObjIso O G).hom = (closedObjIso O F).hom := by
  obtain rfl : F = G := funext fun i => i.elim0
  obtain rfl : φ = 𝟙 F := funext fun i => i.elim0
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

variable (a b : ℕ)

/-- The hole sizes when the identity tangle is placed on top in `stackArcs a b b`. -/
def topUnitSizes : ∀ i : Fin 2, Fin (![0, 1] i) → ℕ
  | ⟨0, _⟩, j => j.elim0
  | ⟨1, _⟩, _ => a + b

/-- The identity tangle on top and a hole below. -/
def topUnitParts : ∀ i, ArcDiagram (Fin (![0, 1] i)) (topUnitSizes a b i) (stackSizes a b b i)
  | ⟨0, _⟩ => (Smoothing.ofDiagram (Diagram.id b)).toArcDiagram
  | ⟨1, _⟩ => ArcDiagram.radial (a + b)

/-- The hole sizes when the identity tangle is placed below in `stackArcs a a b`. -/
def botUnitSizes : ∀ i : Fin 2, Fin (![1, 0] i) → ℕ
  | ⟨0, _⟩, _ => a + b
  | ⟨1, _⟩, j => j.elim0

/-- A hole on top and the identity tangle below. -/
def botUnitParts : ∀ i, ArcDiagram (Fin (![1, 0] i)) (botUnitSizes a b i) (stackSizes a a b i)
  | ⟨0, _⟩ => ArcDiagram.radial (a + b)
  | ⟨1, _⟩ => (Smoothing.ofDiagram (Diagram.id a)).toArcDiagram

/-- The diagrams placed for the upper unit can be drawn. -/
theorem isDrawable_topUnitParts : ∀ i, (topUnitParts a b i).IsDrawable
  | ⟨0, _⟩ => Smoothing.toArcDiagram_isDrawable _
  | ⟨1, _⟩ => ArcDiagram.isDrawable_radial _

/-- The diagrams placed for the lower unit can be drawn. -/
theorem isDrawable_botUnitParts : ∀ i, (botUnitParts a b i).IsDrawable
  | ⟨0, _⟩ => ArcDiagram.isDrawable_radial _
  | ⟨1, _⟩ => Smoothing.toArcDiagram_isDrawable _

/-- The one hole left for the upper unit. -/
def topUnitSlot : (Σ i : Fin 2, Fin (![0, 1] i)) ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨1, (0 : Fin 1)⟩
  left_inv := by decide
  right_inv := by decide

/-- The one hole left for the lower unit. -/
def botUnitSlot : (Σ i : Fin 2, Fin (![1, 0] i)) ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨0, (0 : Fin 1)⟩
  left_inv := by decide
  right_inv := by decide

/-- The hole left for the upper unit has `a + b` points. -/
theorem topUnitSizes_eq (c : Fin 1) :
    topUnitSizes a b (topUnitSlot.symm c).1 (topUnitSlot.symm c).2 = a + b := rfl

/-- The hole left for the lower unit has `a + b` points. -/
theorem botUnitSizes_eq (c : Fin 1) :
    botUnitSizes a b (botUnitSlot.symm c).1 (botUnitSlot.symm c).2 = a + b := rfl

open ArcDiagram in
/-- The outer points of the substitution for the upper unit go straight to the hole. -/
theorem subst_topUnit_pair (q : Fin (a + b)) :
    ((stackArcs a b b).subst (topUnitParts a b)).pair (Sum.inl q) =
      Sum.inr ⟨⟨(1 : Fin 2), (0 : Fin 1)⟩, q⟩ := by
  obtain ⟨s, rfl⟩ := (boundaryEquiv a b).surjective q
  rcases s with u | u
  · exact subst_pair_outer_inner (E := topUnitParts a b) (stackArcs_pair_outer_bottom a b b u) rfl
  · exact subst_pair_outer_turn (E := topUnitParts a b) (stackArcs_pair_outer_top a b b u)
      (ofDiagram_id_toArcDiagram_pair b (Sum.inr u)) (stackArcs_pair_upper_bottom a b b u) rfl

open ArcDiagram in
/-- The outer points of the substitution for the lower unit go straight to the hole. -/
theorem subst_botUnit_pair (q : Fin (a + b)) :
    ((stackArcs a a b).subst (botUnitParts a b)).pair (Sum.inl q) =
      Sum.inr ⟨⟨(0 : Fin 2), (0 : Fin 1)⟩, q⟩ := by
  obtain ⟨s, rfl⟩ := (boundaryEquiv a b).surjective q
  rcases s with u | u
  · exact subst_pair_outer_turn (E := botUnitParts a b) (stackArcs_pair_outer_bottom a a b u)
      (ofDiagram_id_toArcDiagram_pair a (Sum.inl u)) (stackArcs_pair_lower_top a a b u) rfl
  · exact subst_pair_outer_inner (E := botUnitParts a b) (stackArcs_pair_outer_top a a b u) rfl

open ArcDiagram in
/-- The substitution for the upper unit has the arcs of the radial diagram. -/
theorem radial_pair_topUnit (x) :
    (radial (a + b)).pair (joinEnd topUnitSlot (topUnitSizes_eq a b) x) =
      joinEnd topUnitSlot (topUnitSizes_eq a b)
        (((stackArcs a b b).subst (topUnitParts a b)).pair x) := by
  rcases x with q | ⟨⟨⟨i, hi⟩, j⟩, p⟩
  · refine (Eq.trans ?_ (congrArg (joinEnd topUnitSlot (topUnitSizes_eq a b))
      (subst_topUnit_pair a b q)).symm)
    rfl
  · match i, hi, j, p with
    | 1, _, ⟨0, _⟩, p =>
      refine Eq.trans ?_ (congrArg (joinEnd topUnitSlot (topUnitSizes_eq a b))
        ((congrArg _ (subst_topUnit_pair a b p).symm).trans
          (((stackArcs a b b).subst (topUnitParts a b)).pair_pair _))).symm
      rfl

open ArcDiagram in
/-- The substitution for the lower unit has the arcs of the radial diagram. -/
theorem radial_pair_botUnit (x) :
    (radial (a + b)).pair (joinEnd botUnitSlot (botUnitSizes_eq a b) x) =
      joinEnd botUnitSlot (botUnitSizes_eq a b)
        (((stackArcs a a b).subst (botUnitParts a b)).pair x) := by
  rcases x with q | ⟨⟨⟨i, hi⟩, j⟩, p⟩
  · refine (Eq.trans ?_ (congrArg (joinEnd botUnitSlot (botUnitSizes_eq a b))
      (subst_botUnit_pair a b q)).symm)
    rfl
  · match i, hi, j, p with
    | 1, _, j, p => exact Fin.elim0 j
    | 0, _, ⟨0, _⟩, p =>
      refine Eq.trans ?_ (congrArg (joinEnd botUnitSlot (botUnitSizes_eq a b))
        ((congrArg _ (subst_botUnit_pair a b p).symm).trans
          (((stackArcs a a b).subst (botUnitParts a b)).pair_pair _))).symm
      rfl

open ArcDiagram in
/-- The substitution for the upper unit closes no curve. -/
theorem radial_loops_topUnit :
    (radial (a + b)).loops = ((stackArcs a b b).subst (topUnitParts a b)).loops := by
  rw [subst_loops_of_forall_turn]
  · exact (Finset.sum_eq_zero fun i _ => match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl).symm.trans (zero_add _).symm
  · rintro ⟨i, hi⟩ p
    match i, hi, p with
    | 1, _, p => exact Or.inl ⟨⟨(0 : Fin 1), p⟩, rfl⟩
    | 0, _, p =>
      obtain ⟨s, rfl⟩ := (boundaryEquiv b b).surjective p
      rcases s with u | u
      · exact Or.inr ⟨_, ofDiagram_id_toArcDiagram_pair b (Sum.inl u),
          Or.inl ⟨_, stackArcs_pair_upper_top a b b u⟩⟩
      · exact Or.inr ⟨_, ofDiagram_id_toArcDiagram_pair b (Sum.inr u),
          Or.inr ⟨1, _, ⟨(0 : Fin 1), boundaryEquiv a b (Sum.inr u)⟩,
            stackArcs_pair_upper_bottom a b b u, rfl⟩⟩

open ArcDiagram in
/-- The substitution for the lower unit closes no curve. -/
theorem radial_loops_botUnit :
    (radial (a + b)).loops = ((stackArcs a a b).subst (botUnitParts a b)).loops := by
  rw [subst_loops_of_forall_turn]
  · exact (Finset.sum_eq_zero fun i _ => match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl).symm.trans (zero_add _).symm
  · rintro ⟨i, hi⟩ p
    match i, hi, p with
    | 0, _, p => exact Or.inl ⟨⟨(0 : Fin 1), p⟩, rfl⟩
    | 1, _, p =>
      obtain ⟨s, rfl⟩ := (boundaryEquiv a a).surjective p
      rcases s with u | u
      · exact Or.inr ⟨_, ofDiagram_id_toArcDiagram_pair a (Sum.inl u),
          Or.inr ⟨0, _, ⟨(0 : Fin 1), boundaryEquiv a b (Sum.inl u)⟩,
            stackArcs_pair_lower_top a a b u, rfl⟩⟩
      · exact Or.inr ⟨_, ofDiagram_id_toArcDiagram_pair a (Sum.inr u),
          Or.inl ⟨_, stackArcs_pair_lower_bottom a a b u⟩⟩

/-- A family for the upper unit, the hole holding the given shifted smoothing. -/
noncomputable def topUnitFamily : ShiftedDotted R (a + b) ⥤
    ∀ x : Σ i, Fin (![0, 1] i), ShiftedDotted R (topUnitSizes a b x.1 x.2) :=
  Functor.pi' fun x => match x with
    | ⟨⟨0, _⟩, j⟩ => j.elim0
    | ⟨⟨1, _⟩, _⟩ => 𝟭 _

/-- A family for the lower unit, the hole holding the given shifted smoothing. -/
noncomputable def botUnitFamily : ShiftedDotted R (a + b) ⥤
    ∀ x : Σ i, Fin (![1, 0] i), ShiftedDotted R (botUnitSizes a b x.1 x.2) :=
  Functor.pi' fun x => match x with
    | ⟨⟨0, _⟩, _⟩ => 𝟭 _
    | ⟨⟨1, _⟩, j⟩ => j.elim0

/-- The operation of the upper unit. -/
noncomputable def topUnitOp : ShiftedDotted R (a + b) ⥤ ShiftedDotted R (a + b) :=
  topUnitFamily a b ⋙ sigmaComp
    (C := fun x : Σ i, Fin (![0, 1] i) => ShiftedDotted R (topUnitSizes a b x.1 x.2))
    (Equiv.refl _) (fun i => (topUnitParts a b i).shiftedDotOp (isDrawable_topUnitParts a b i))
    ((stackArcs a b b).shiftedDotOp (isDrawable_stackArcs a b b))

/-- The operation of the lower unit. -/
noncomputable def botUnitOp : ShiftedDotted R (a + b) ⥤ ShiftedDotted R (a + b) :=
  botUnitFamily a b ⋙ sigmaComp
    (C := fun x : Σ i, Fin (![1, 0] i) => ShiftedDotted R (botUnitSizes a b x.1 x.2))
    (Equiv.refl _) (fun i => (botUnitParts a b i).shiftedDotOp (isDrawable_botUnitParts a b i))
    ((stackArcs a a b).shiftedDotOp (isDrawable_stackArcs a a b))

/-- The upper unit does nothing. -/
noncomputable def topUnitOpIso : topUnitOp (R := R) a b ≅ 𝟭 _ :=
  Functor.isoWhiskerLeft _ (ArcDiagram.shiftedDotOpComposeIso R _ _ _ _ topUnitSlot
      (topUnitSizes_eq a b) _ (ArcDiagram.isDrawable_radial _)
      (radial_pair_topUnit a b) (radial_loops_topUnit a b)) ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
      (ArcDiagram.shiftedDotOpRadialIso R (ArcDiagram.isDrawable_radial (a + b)))) ≪≫
    NatIso.ofComponents (fun X => Iso.refl X)
      (fun f => (Category.comp_id f).trans (Category.id_comp f).symm)

/-- The lower unit does nothing. -/
noncomputable def botUnitOpIso : botUnitOp (R := R) a b ≅ 𝟭 _ :=
  Functor.isoWhiskerLeft _ (ArcDiagram.shiftedDotOpComposeIso R _ _ _ _ botUnitSlot
      (botUnitSizes_eq a b) _ (ArcDiagram.isDrawable_radial _)
      (radial_pair_botUnit a b) (radial_loops_botUnit a b)) ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
      (ArcDiagram.shiftedDotOpRadialIso R (ArcDiagram.isDrawable_radial (a + b)))) ≪≫
    NatIso.ofComponents (fun X => Iso.refl X)
      (fun f => (Category.comp_id f).trans (Category.id_comp f).symm)

variable {a b}

/-- Stacking the identity tangle on top, seen in the operation of the upper unit. -/
noncomputable def stackTopUnitOpIso :
    topUnitOp (R := R) a b ≅
      stackTop a (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id b)) 0) :=
  NatIso.ofComponents (fun X => (stackOp a b b R).mapIso (Pi.isoMk fun i => match i with
      | ⟨0, _⟩ => closedObjIso _ _
      | ⟨1, _⟩ => (ArcDiagram.shiftedDotOpRadialIso R
          (ArcDiagram.isDrawable_radial (a + b))).app fun _ => X))
    fun {X Y} f => by
      refine ((stackOp a b b R).map_comp _ _).symm.trans (Eq.trans (congrArg _
        (stackSlots_hom_ext ?_ ?_)) ((stackOp a b b R).map_comp _ _))
      · exact (closedObjIso_naturality _ _).trans (Category.comp_id _).symm
      · exact (ArcDiagram.shiftedDotOpRadialIso R
          (ArcDiagram.isDrawable_radial (a + b))).hom.naturality fun _ => f

/-- Stacking the identity tangle below, seen in the operation of the lower unit. -/
noncomputable def stackBotUnitOpIso :
    botUnitOp (R := R) a b ≅
      stackBot b (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id a)) 0) :=
  NatIso.ofComponents (fun X => (stackOp a a b R).mapIso (Pi.isoMk fun i => match i with
      | ⟨0, _⟩ => (ArcDiagram.shiftedDotOpRadialIso R
          (ArcDiagram.isDrawable_radial (a + b))).app fun _ => X
      | ⟨1, _⟩ => closedObjIso _ _))
    fun {X Y} f => by
      refine ((stackOp a a b R).map_comp _ _).symm.trans (Eq.trans (congrArg _
        (stackSlots_hom_ext ?_ ?_)) ((stackOp a a b R).map_comp _ _))
      · exact (ArcDiagram.shiftedDotOpRadialIso R
          (ArcDiagram.isDrawable_radial (a + b))).hom.naturality fun _ => f
      · exact (closedObjIso_naturality _ _).trans (Category.comp_id _).symm

/-- **The identity tangle on top is a unit.** -/
noncomputable def stackTopIdIso :
    stackTop a (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id b)) 0) ≅ 𝟭 _ :=
  stackTopUnitOpIso.symm ≪≫ topUnitOpIso a b

/-- **The identity tangle below is a unit.** -/
noncomputable def stackBotIdIso :
    stackBot b (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id a)) 0) ≅ 𝟭 _ :=
  stackBotUnitOpIso.symm ≪≫ botUnitOpIso a b

end BarNatan
