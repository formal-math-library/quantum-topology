/-
Towers of layers of tangles.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ArcComposites
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CableMoves
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.WordArcs
import Canon.Lemmas.BarNatan.PlanarRadial

/-!
# Towers of tangles on `N + N` points

The tower of `L` holes, each with `N + N` points, stacks their contents, the hole `0` on top.

## Main definitions and results

* `BarNatan.towerArcs`: the diagram.
* `BarNatan.mk_tower`: its operation is the product in the monoid of stacks.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open ArcDiagram

variable {L N : ℕ}

/-- The bottom point of a layer at the column `c`. -/
abbrev layerBot (s : Fin L) (c : Fin N) : ArcEnd (Fin L) (fun _ => N + N) (N + N) :=
  Sum.inr ⟨s, boundaryEquiv N N (Sum.inl c)⟩

/-- The top point of a layer at the column `c`. -/
abbrev layerTop (s : Fin L) (c : Fin N) : ArcEnd (Fin L) (fun _ => N + N) (N + N) :=
  Sum.inr ⟨s, boundaryEquiv N N (Sum.inr c)⟩

/-- The bottom point of the square at the column `c`. -/
abbrev edgeBot (c : Fin N) : ArcEnd (Fin L) (fun _ => N + N) (N + N) :=
  Sum.inl (boundaryEquiv N N (Sum.inl c))

/-- The top point of the square at the column `c`. -/
abbrev edgeTop (c : Fin N) : ArcEnd (Fin L) (fun _ => N + N) (N + N) :=
  Sum.inl (boundaryEquiv N N (Sum.inr c))

variable (L N) in
/-- The partner of a point in a tower. -/
def towerPair : ArcEnd (Fin L) (fun _ => N + N) (N + N) → ArcEnd (Fin L) (fun _ => N + N) (N + N)
  | Sum.inl q => Sum.elim
      (fun c => if h : 0 < L then layerBot ⟨L - 1, Nat.sub_lt h Nat.one_pos⟩ c else edgeTop c)
      (fun c => if h : 0 < L then layerTop ⟨0, h⟩ c else edgeBot c) ((boundaryEquiv N N).symm q)
  | Sum.inr ⟨s, p⟩ => Sum.elim
      (fun c => if h : (s : ℕ) + 1 < L then layerTop ⟨s + 1, h⟩ c else edgeBot c)
      (fun c => if 0 < (s : ℕ) then layerBot ⟨s - 1, (Nat.sub_le _ _).trans_lt s.isLt⟩ c
        else edgeTop c) ((boundaryEquiv N N).symm p)

/-- A property of all points of a tower. -/
theorem tower_cases {motive : ArcEnd (Fin L) (fun _ => N + N) (N + N) → Prop}
    (h₁ : ∀ c, motive (edgeBot c)) (h₂ : ∀ c, motive (edgeTop c))
    (h₃ : ∀ s c, motive (layerBot s c)) (h₄ : ∀ s c, motive (layerTop s c)) : ∀ x, motive x
  | Sum.inl q => by
    obtain ⟨c | c, rfl⟩ := (boundaryEquiv N N).surjective q
    exacts [h₁ c, h₂ c]
  | Sum.inr ⟨s, p⟩ => by
    obtain ⟨c | c, rfl⟩ := (boundaryEquiv N N).surjective p
    exacts [h₃ s c, h₄ s c]

/-- The tower of `L` layers. -/
def towerArcs (L N : ℕ) : ArcDiagram (Fin L) (fun _ => N + N) (N + N) where
  pair := towerPair L N
  pair_pair x := by
    induction x using tower_cases with
    | h₁ c =>
      by_cases h : 0 < L
      · simp [towerPair, h]; omega
      · simp [towerPair, h]
    | h₂ c =>
      by_cases h : 0 < L <;> simp [towerPair, h]
    | h₃ s c =>
      by_cases h : (s : ℕ) + 1 < L
      · simp [towerPair, h]
      · have hL : 0 < L := s.pos
        simp [towerPair, h, hL, Fin.ext_iff]; omega
    | h₄ s c =>
      by_cases h : 0 < (s : ℕ)
      · have : (s : ℕ) - 1 + 1 < L := by omega
        simp [towerPair, h, this, Fin.ext_iff]; omega
      · have hL : 0 < L := s.pos
        simp [towerPair, h, hL, Fin.ext_iff]; omega
  pair_ne x := by
    induction x using tower_cases with
    | h₁ c => by_cases h : 0 < L <;> simp [towerPair, h]
    | h₂ c => by_cases h : 0 < L <;> simp [towerPair, h]
    | h₃ s c => by_cases h : (s : ℕ) + 1 < L <;> simp [towerPair, h]
    | h₄ s c => by_cases h : 0 < (s : ℕ) <;> simp [towerPair, h]
  loops := 0

/-- Two neighbouring layers are joined. -/
theorem towerArcs_pair_between {s t : Fin L} (h : (t : ℕ) = s + 1) (c : Fin N) :
    (towerArcs L N).pair (layerBot s c) = layerTop t c := by
  have hs : (s : ℕ) + 1 < L := h ▸ t.isLt
  simp [towerArcs, towerPair, hs, Fin.ext_iff, h]

/-- The top layer is joined to the top edge. -/
theorem towerArcs_pair_top {s : Fin L} (h : (s : ℕ) = 0) (c : Fin N) :
    (towerArcs L N).pair (layerTop s c) = edgeTop c := by
  simp [towerArcs, towerPair, h]

/-- The bottom layer is joined to the bottom edge. -/
theorem towerArcs_pair_bot {s : Fin L} (h : (s : ℕ) + 1 = L) (c : Fin N) :
    (towerArcs L N).pair (layerBot s c) = edgeBot c := by
  simp [towerArcs, towerPair, h]

/-- One layer on top of a tower. -/
def towerParts (L N : ℕ) :
    ∀ s : Fin 2, ArcDiagram (Fin (![1, L] s)) (fun _ => N + N) (stackSizes N N N s)
  | ⟨0, _⟩ => radial (N + N)
  | ⟨1, _⟩ => towerArcs L N

/-- The holes of a layer on a tower have as many points as those of the longer tower. -/
theorem towerSlots_sizes (L N : ℕ) : ∀ c : Fin (L + 1 + 1),
    (fun (s : Fin 2) (_ : Fin (![1, L + 1] s)) => N + N) ((letterSlots (L + 1)).symm c).1
        ((letterSlots (L + 1)).symm c).2 =
      (fun _ : Fin (L + 1 + 1) => N + N) c :=
  fun _ => rfl

/-- A point of a layer on a tower, as one of the longer tower. -/
abbrev towerJoin (L N : ℕ) :
    ArcEnd (Σ s : Fin 2, Fin (![1, L + 1] s)) (fun _ => N + N) (N + N) →
      ArcEnd (Fin (L + 2)) (fun _ => N + N) (N + N) :=
  joinEnd (ls := fun (_ : Fin 2) _ => N + N) (letterSlots (L + 1)) (towerSlots_sizes L N)

/-- The tower of one more layer is a layer on the tower. -/
theorem towerArcs_succ_pair (L N : ℕ) :
    ∀ x, (towerArcs (L + 2) N).pair
        (towerJoin L N x) =
      towerJoin L N
        (((stackArcs N N N).subst (towerParts (L + 1) N)).pair x) := by
  have up : ∀ c : Fin N, SubstRel (stackArcs N N N) (towerParts (L + 1) N)
      (Sum.inr ⟨0, Sum.inl (boundaryEquiv N N (Sum.inr c))⟩)
      (substIncl (Sum.inl (boundaryEquiv N N (Sum.inr c)))) := fun c =>
    substRel_rim_out (stackArcs_pair_upper_top N N N c)
  have down : ∀ c : Fin N, SubstRel (stackArcs N N N) (towerParts (L + 1) N)
      (Sum.inr ⟨1, Sum.inl (boundaryEquiv N N (Sum.inl c))⟩)
      (substIncl (Sum.inl (boundaryEquiv N N (Sum.inl c)))) := fun c =>
    substRel_rim_out (stackArcs_pair_lower_bottom N N N c)
  have seam : ∀ c : Fin N, SubstRel (stackArcs N N N) (towerParts (L + 1) N)
      (Sum.inr ⟨0, Sum.inl (boundaryEquiv N N (Sum.inl c))⟩)
      (Sum.inr ⟨1, Sum.inl (boundaryEquiv N N (Sum.inr c))⟩) := fun c =>
    substRel_rim_rim (stackArcs_pair_upper_bottom N N N c)
  have rad : ∀ q, SubstRel (stackArcs N N N) (towerParts (L + 1) N)
      (substIncl (Sum.inr ⟨⟨0, (0 : Fin 1)⟩, q⟩)) (Sum.inr ⟨0, Sum.inl q⟩) := fun q =>
    substRel_arc (E := towerParts (L + 1) N) (0 : Fin 2) (z := Sum.inr ⟨(0 : Fin 1), q⟩)
      (w := Sum.inl q) rfl
  have jr : ∀ y z, SubstRel (stackArcs N N N) (towerParts (L + 1) N) (substIncl y) (substIncl z) →
      JoinRel (stackArcs N N N) (towerParts (L + 1) N) (letterSlots (L + 1)) (towerSlots_sizes L N)
        (towerJoin L N y) (towerJoin L N z) :=
    fun y z hr => JoinRel.of (ls := fun (_ : Fin 2) _ => N + N) y z hr
  refine joinEnd_pair_of_joinRel (D := stackArcs N N N) (E := towerParts (L + 1) N) fun w => ?_
  induction w using tower_cases with
  | h₁ c =>
    refine ⟨layerBot ⟨L + 1, by omega⟩ c, edgeBot c, Or.inr rfl,
      jr (Sum.inr ⟨⟨1, (⟨L, by omega⟩ : Fin (L + 1))⟩, boundaryEquiv N N (Sum.inl c)⟩)
        (Sum.inl (boundaryEquiv N N (Sum.inl c))) ?_, towerArcs_pair_bot rfl c⟩
    exact (substRel_arc (E := towerParts (L + 1) N) (1 : Fin 2)
      (towerArcs_pair_bot (L := L + 1) (s := ⟨L, by omega⟩) rfl c)).trans (down c)
  | h₂ c =>
    exact ⟨layerTop 0 c, edgeTop c, Or.inr rfl,
      jr (Sum.inr ⟨⟨0, (0 : Fin 1)⟩, boundaryEquiv N N (Sum.inr c)⟩)
        (Sum.inl (boundaryEquiv N N (Sum.inr c))) ((rad _).trans (up c)),
      towerArcs_pair_top rfl c⟩
  | h₃ s c =>
    cases s using Fin.cases with
    | zero =>
      exact ⟨layerBot 0 c, layerTop 1 c, Or.inl rfl,
        jr (Sum.inr ⟨⟨0, (0 : Fin 1)⟩, boundaryEquiv N N (Sum.inl c)⟩)
          (Sum.inr ⟨⟨1, (0 : Fin (L + 1))⟩, boundaryEquiv N N (Sum.inr c)⟩)
          ((rad _).trans ((seam c).trans (substRel_arc (E := towerParts (L + 1) N) (1 : Fin 2)
            (towerArcs_pair_top (L := L + 1) (s := 0) rfl c)).symm)),
        towerArcs_pair_between rfl c⟩
    | succ s =>
      by_cases h : (s : ℕ) + 1 < L + 1
      · exact ⟨layerBot s.succ c, layerTop ⟨s + 2, by omega⟩ c, Or.inl rfl,
          jr (Sum.inr ⟨⟨1, s⟩, boundaryEquiv N N (Sum.inl c)⟩)
            (Sum.inr ⟨⟨1, (⟨s + 1, h⟩ : Fin (L + 1))⟩, boundaryEquiv N N (Sum.inr c)⟩)
            (substRel_arc (E := towerParts (L + 1) N) (1 : Fin 2)
              (towerArcs_pair_between (s := s) (t := ⟨s + 1, h⟩) rfl c)),
          towerArcs_pair_between rfl c⟩
      · exact ⟨layerBot s.succ c, edgeBot c, Or.inl rfl,
          jr (Sum.inr ⟨⟨1, s⟩, boundaryEquiv N N (Sum.inl c)⟩)
            (Sum.inl (boundaryEquiv N N (Sum.inl c)))
            ((substRel_arc (E := towerParts (L + 1) N) (1 : Fin 2)
              (towerArcs_pair_bot (s := s) (by omega) c)).trans (down c)),
          towerArcs_pair_bot (by simp; omega) c⟩
  | h₄ s c =>
    cases s using Fin.cases with
    | zero =>
      exact ⟨layerTop 0 c, edgeTop c, Or.inl rfl,
        jr (Sum.inr ⟨⟨0, (0 : Fin 1)⟩, boundaryEquiv N N (Sum.inr c)⟩)
          (Sum.inl (boundaryEquiv N N (Sum.inr c))) ((rad _).trans (up c)),
        towerArcs_pair_top rfl c⟩
    | succ s =>
      cases s using Fin.cases with
      | zero =>
        exact ⟨layerBot 0 c, layerTop 1 c, Or.inr rfl,
          jr (Sum.inr ⟨⟨0, (0 : Fin 1)⟩, boundaryEquiv N N (Sum.inl c)⟩)
            (Sum.inr ⟨⟨1, (0 : Fin (L + 1))⟩, boundaryEquiv N N (Sum.inr c)⟩)
            ((rad _).trans ((seam c).trans (substRel_arc (E := towerParts (L + 1) N) (1 : Fin 2)
              (towerArcs_pair_top (L := L + 1) (s := 0) rfl c)).symm)),
          towerArcs_pair_between rfl c⟩
      | succ s =>
        exact ⟨layerBot (s.castSucc.succ) c, layerTop s.succ.succ c, Or.inr rfl,
          jr (Sum.inr ⟨⟨1, s.castSucc⟩, boundaryEquiv N N (Sum.inl c)⟩)
            (Sum.inr ⟨⟨1, s.succ⟩, boundaryEquiv N N (Sum.inr c)⟩)
            (substRel_arc (E := towerParts (L + 1) N) (1 : Fin 2)
              (towerArcs_pair_between (s := s.castSucc) (t := s.succ) (by simp) c)),
          towerArcs_pair_between (by simp) c⟩

/-- The tower of one more layer has no closed arc. -/
theorem towerArcs_succ_loops (L N : ℕ) :
    (towerArcs (L + 2) N).loops = ((stackArcs N N N).subst (towerParts (L + 1) N)).loops := by
  rw [subst_loops_of_rel]
  · exact ((zero_add _).trans (Finset.sum_eq_zero fun s _ => match s with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl)).symm
  · intro ⟨s, hs⟩ p
    match s, hs, p with
    | 0, _, p =>
      exact ⟨Sum.inr ⟨⟨0, (0 : Fin 1)⟩, p⟩, (substRel_arc (E := towerParts (L + 1) N) (0 : Fin 2)
        (z := Sum.inl p) (w := Sum.inr ⟨(0 : Fin 1), p⟩) rfl)⟩
    | 1, _, p =>
      obtain ⟨c | c, rfl⟩ := (boundaryEquiv N N).surjective p
      · exact ⟨Sum.inr ⟨⟨1, (⟨L, by omega⟩ : Fin (L + 1))⟩, boundaryEquiv N N (Sum.inl c)⟩,
          (substRel_arc (E := towerParts (L + 1) N) (1 : Fin 2)
            (towerArcs_pair_bot (L := L + 1) (s := ⟨L, by omega⟩) rfl c)).symm⟩
      · exact ⟨Sum.inr ⟨⟨1, (0 : Fin (L + 1))⟩, boundaryEquiv N N (Sum.inr c)⟩,
          (substRel_arc (E := towerParts (L + 1) N) (1 : Fin 2)
            (towerArcs_pair_top (L := L + 1) (s := 0) rfl c)).symm⟩

/-- The tower of one layer is the radial diagram. -/
theorem towerArcs_one (N : ℕ) : towerArcs 1 N = radial (N + N) := by
  refine ArcDiagram.ext (fun x => ?_) rfl
  induction x using tower_cases with
  | h₁ c => simp [towerArcs, towerPair, radial]
  | h₂ c => simp [towerArcs, towerPair, radial]
  | h₃ s c => obtain rfl : s = 0 := Subsingleton.elim _ _; simp [towerArcs, towerPair, radial]
  | h₄ s c => obtain rfl : s = 0 := Subsingleton.elim _ _; simp [towerArcs, towerPair, radial]

/-- A layer on a tower can be drawn. -/
theorem isDrawable_towerParts {L : ℕ} (h : (towerArcs L N).IsDrawable) :
    ∀ s, (towerParts L N s).IsDrawable
  | ⟨0, _⟩ => isDrawable_radial (N + N)
  | ⟨1, _⟩ => h

/-- A tower can be drawn. -/
theorem isDrawable_towerArcs : ∀ L : ℕ, (towerArcs (L + 1) N).IsDrawable := by
  intro L
  induction L with
  | zero => exact towerArcs_one N ▸ isDrawable_radial (N + N)
  | succ L ih =>
    exact IsDrawable.of_joinEnd (D := stackArcs N N N) (E := towerParts (L + 1) N)
      (isDrawable_stackArcs N N N) (isDrawable_towerParts ih)
      (letterSlots (L + 1)) (towerSlots_sizes L N) (towerArcs (L + 2) N) (towerArcs_succ_pair L N)
      (towerArcs_succ_loops L N)

variable {R : Type} [CommRing R]

/-- **The operation of a tower is the product.** -/
theorem mk_tower : ∀ (L : ℕ) (Ω : Fin (L + 1) → BddTangleComplex R N),
    StackClass.mk (⟨boundedAboveOperation ((towerArcs (L + 1) N).shiftedDotOp
        (isDrawable_towerArcs L)) (isSlotAdditive_shiftedDotOp R _ (isDrawable_towerArcs L))
        (Or.inl rfl) (fun s => (Ω s).1) fun s => (Ω s).2,
        boundedAbove_boundedAboveOperation _ _ _ _ _⟩ : BddTangleComplex R N) =
      (List.ofFn fun s => StackClass.mk (Ω s)).prod
  | 0, Ω => by
    obtain ⟨e⟩ := nonempty_boundedAboveOperation_radial (R := R) (isDrawable_radial (N + N))
      (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) (Ω 0).1 (Ω 0).2
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    refine StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso ?_⟩
    have key : ∀ (D : ArcDiagram (Fin 1) (fun _ => N + N) (N + N)) (hD : D.IsDrawable)
        (h : D = radial (N + N)),
        Nonempty (boundedAboveOperation (D.shiftedDotOp hD)
          (isSlotAdditive_shiftedDotOp R _ hD) (Or.inl rfl : StepsByOne (ComplexShape.up ℤ))
          (fun s => (Ω s).1) (fun s => (Ω s).2) ≅ (Ω 0).1) := by
      rintro D hD rfl
      refine ⟨boundedAboveMapIso _ _ _ _ (fun s => eqToIso (congrArg (fun s => (Ω s).1)
        (Subsingleton.elim s 0))) ≪≫ e⟩
    exact (key _ _ (towerArcs_one N)).some
  | L + 1, Ω => by
    rw [List.ofFn_succ, List.prod_cons, ← mk_tower L fun s => Ω s.succ, ← StackClass.mk_stack]
    refine StackClass.mk_eq_mk.2 ?_
    obtain ⟨e₀⟩ := nonempty_boundedAboveOperation_radial (R := R) (isDrawable_radial (N + N))
      (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) (Ω 0).1 (Ω 0).2
    let Ω₂ : ∀ (s : Fin 2) (_ : Fin (![1, L + 1] s)),
        CochainComplex (Mat_ (ShiftedDotted R (N + N))) ℤ := fun
      | ⟨0, _⟩ => fun _ => (Ω 0).1
      | ⟨1, _⟩ => fun (j : Fin (L + 1)) => (Ω j.succ).1
    have hΩ₂ : ∀ s j, boundedAbove (Ω₂ s j) := fun
      | ⟨0, _⟩ => fun _ => (Ω 0).2
      | ⟨1, _⟩ => fun (j : Fin (L + 1)) => (Ω j.succ).2
    obtain ⟨e⟩ := nonempty_boundedAboveOperation_compose (R := R) (stackArcs N N N)
      (isDrawable_stackArcs N N N) (towerParts (L + 1) N)
      (isDrawable_towerParts (isDrawable_towerArcs L))
      (letterSlots (L + 1)) (towerSlots_sizes L N) (towerArcs (L + 2) N)
        (isDrawable_towerArcs (L + 1))
      (towerArcs_succ_pair L N) (towerArcs_succ_loops L N)
      (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) Ω₂ hΩ₂ (fun s => (Ω s).1) (fun s => (Ω s).2)
      fun c => by
        cases c using Fin.cases with
        | zero => rfl
        | succ c => exact HEq.rfl
    refine ⟨HomotopyEquiv.ofIso (e ≪≫ boundedAboveMapIso
      (hF := isSlotAdditive_stackOp) (hc := Or.inl rfl) _ _ ?_)⟩
    intro ⟨s, hs⟩
    match s, hs with
    | 0, _ => exact e₀
    | 1, _ => exact Iso.refl _

end BarNatan
