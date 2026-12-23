/-
The regions of a code drawn in the plane, known by their winding numbers.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.Pieces
import Canon.Lemmas.Jordan.CurveTheorem
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The regions of a drawing

The parts of a drawn code are its connected pieces and its simple closed curves without
crossings.  A region of the plane cut along the drawing is known by its winding numbers about all
parts.  With the pieces they form a tree: there is one region more than there are faces and closed
curves, less the pieces, and every region is joined to the outer one across arcs and curves.

## Main definitions and results

* `Diagram.RawPD.ComplexDrawing.PartData`: the pieces and the free curves of a drawing.
* `Diagram.RawPD.ComplexDrawing.PartData.sideValue`, `innerValue`, `outerValue`: the regions on
  the right of the darts and on the two sides of a free curve.
* `Diagram.RawPD.ComplexDrawing.PartData.card_values`: the number of regions.
* `Diagram.RawPD.ComplexDrawing.PartData.eq_of_colouring`: connectedness of the plane.
-/

open Set Bornology Filter

noncomputable section

namespace Diagram.RawPD.ComplexDrawing

variable {P : RawPD} {o : P.Orientation} {k : ℕ}

/-- The parts of a drawing: a map of the crossings onto the connected pieces, and a list without
repetition of curves that are simple and carry no dart. -/
def PartData (A : P.ComplexDrawing o k) (ι : Type) (L : ℕ) : Type :=
  { p : (P.Crossing → ι) × (Fin L → Fin k) //
    P.IsPieceMap p.1 ∧ Function.Surjective p.1 ∧ Function.Injective p.2 ∧
      (∀ d j, A.comp d ≠ p.2 j) ∧ ∀ j t, A.IsSimple (p.2 j) t }

namespace PartData

variable {A : P.ComplexDrawing o k} {ι : Type} {L : ℕ} (M : A.PartData ι L)

/-- The piece of a crossing. -/
abbrev piece : P.Crossing → ι := M.1.1

/-- The curves without crossings. -/
abbrev free : Fin L → Fin k := M.1.2

/-- The pieces are the connected pieces. -/
theorem isPieceMap : P.IsPieceMap M.piece := M.2.1

/-- Every piece has a crossing. -/
theorem piece_surjective : Function.Surjective M.piece := M.2.2.1

/-- Different numbers stand for different curves. -/
theorem free_injective : Function.Injective M.free := M.2.2.2.1

/-- A free curve carries no dart. -/
theorem comp_ne_free : ∀ d j, A.comp d ≠ M.free j := M.2.2.2.2.1

/-- A free curve is simple and meets no other curve. -/
theorem isSimple_free : ∀ j t, A.IsSimple (M.free j) t := M.2.2.2.2.2

/-- The image of a free curve. -/
def loopSet (j : Fin L) : Set ℂ := range (A.curve (M.free j))

/-- The parts of the drawing as sets. -/
def partSet : ι ⊕ Fin L → Set ℂ := Sum.elim (A.pieceSet M.piece) M.loopSet

open Classical in
/-- The winding numbers of a part about a point. -/
def partWinding : ι ⊕ Fin L → ℂ → (P.Dart → ℤ) → ℤ :=
  Sum.elim (A.pieceWinding M.piece)
    fun j q => if q ∈ Jordan.inside (M.loopSet j) then 1 else 0

/-- A point on each part. -/
def partPoint : ι ⊕ Fin L → ℂ :=
  Sum.elim (fun i => A.point (Function.surjInv M.piece_surjective i, 0))
    fun j => A.curve (M.free j) 0

/-- A free curve as a simple closed curve. -/
theorem exists_loop (j : Fin L) : ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧
    range γ = M.loopSet j := by
  have hper := A.periodic (M.free j)
  refine ⟨hper.lift ∘ AddCircle.homeomorphCircle'.symm,
    ?_, ?_, ?_⟩
  · refine Continuous.comp ?_ (Homeomorph.continuous _)
    exact continuous_coinduced_dom.2 (A.continuous_curve (M.free j))
  · refine Function.Injective.comp ?_ (Homeomorph.injective _)
    rintro ⟨s⟩ ⟨t⟩ h
    obtain ⟨-, m, hm⟩ := M.isSimple_free j t (M.free j) s h
    refine QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨m, ?_⟩)
    rw [zsmul_eq_mul, hm]
  · rw [range_comp, Homeomorph.range_coe, image_univ]
    exact Set.range_quot_lift _

theorem isCompact_loopSet (j : Fin L) : IsCompact (M.loopSet j) := by
  obtain ⟨γ, hγ, -, h⟩ := M.exists_loop j
  exact h ▸ isCompact_range hγ

theorem partPoint_mem (i : ι ⊕ Fin L) : M.partPoint i ∈ M.partSet i := by
  rcases i with i | j
  · have h := point_mem_pieceSet (A := A) M.isPieceMap (Function.surjInv M.piece_surjective i, 0)
    rwa [Function.surjInv_eq M.piece_surjective i] at h
  · exact mem_range_self _

/-- The parts of a drawing with their winding numbers form a family of pieces of the plane. -/
theorem isPieceFamily : PlaneMap.IsPieceFamily M.partSet M.partWinding where
  isCompact i := by
    rcases i with i | j
    exacts [isCompact_pieceSet i, M.isCompact_loopSet j]
  isConnected i := by
    rcases i with i | j
    · obtain ⟨c, rfl⟩ := M.piece_surjective i
      exact isConnected_pieceSet M.isPieceMap c
    · obtain ⟨γ, hγ, -, h⟩ := M.exists_loop j
      show IsConnected (M.loopSet j)
      exact h ▸ isConnected_range hγ
  disjoint := by
    have hmix : ∀ i j, Disjoint (A.pieceSet M.piece i) (M.loopSet j) := fun i j => by
      refine disjoint_left.2 fun y hy hyj => ?_
      obtain ⟨d, -, t, -, rfl⟩ := mem_iUnion₂.1 hy
      obtain ⟨s, hs⟩ := hyj
      exact M.comp_ne_free d j (M.isSimple_free j s (A.comp d) t hs.symm).1
    rintro (i | j) (i' | j') hne
    · exact disjoint_pieceSet M.isPieceMap fun h => hne (congrArg Sum.inl h)
    · exact hmix i j'
    · exact (hmix i' j).symm
    · refine disjoint_left.2 fun y hy hy' => hne (congrArg Sum.inr (M.free_injective ?_))
      obtain ⟨s, rfl⟩ := hy
      obtain ⟨s', hs'⟩ := hy'
      exact (M.isSimple_free j s _ s' hs').1.symm
  eq_of_isPreconnected i S hS hdisj x hx y hy := by
    rcases i with i | j
    · exact pieceWinding_eq_of_isPreconnected i S hS hdisj x hx y hy
    · have key : ∀ x ∈ S, ∀ y ∈ S, x ∈ Jordan.inside (M.loopSet j) →
          y ∈ Jordan.inside (M.loopSet j) := fun x hx y hy h =>
        Jordan.connectedComponentIn_subset_inside h
          (hS.subset_connectedComponentIn hx (fun q hq hq' => hdisj.le_bot ⟨hq, hq'⟩) hy)
      classical
      exact if_congr ⟨key x hx y hy, key y hy x hx⟩ rfl rfl
  eventually_eq_zero i := by
    rcases i with i | j
    · exact eventually_pieceWinding_eq_zero i
    · obtain ⟨R, hR⟩ := (M.isCompact_loopSet j).isBounded.subset_closedBall (0 : ℂ)
      filter_upwards [(Metric.isBounded_closedBall : IsBounded (Metric.closedBall (0 : ℂ) R))]
        with q hq
      exact if_neg fun h => (Jordan.disjoint_inside_outside _).le_bot
        ⟨h, Jordan.compl_closedBall_subset_outside hR hq⟩

variable [DecidableEq ι]

/-- The winding numbers of the region on the right of a dart. -/
def sideValue (d : P.Dart) : ι ⊕ Fin L → (P.Dart → ℤ) → ℤ :=
  PlaneMap.nestedValue (V := fun _ : ι ⊕ Fin L => (P.Dart → ℤ) → ℤ) M.partWinding M.partPoint
    (.inl (M.piece d.1)) (A.rightWinding M.piece d)

/-- The winding numbers of the region just inside a free curve. -/
def innerValue (j : Fin L) : ι ⊕ Fin L → (P.Dart → ℤ) → ℤ :=
  PlaneMap.nestedValue (V := fun _ : ι ⊕ Fin L => (P.Dart → ℤ) → ℤ) M.partWinding M.partPoint
    (.inr j) 1

/-- The winding numbers of the region just outside a free curve. -/
def outerValue (j : Fin L) : ι ⊕ Fin L → (P.Dart → ℤ) → ℤ :=
  PlaneMap.nestedValue (V := fun _ : ι ⊕ Fin L => (P.Dart → ℤ) → ℤ) M.partWinding M.partPoint
    (.inr j) 0

/-- The winding numbers of all regions next to the drawing, and of the outer one. -/
def values : Set (ι ⊕ Fin L → (P.Dart → ℤ) → ℤ) :=
  insert 0 (range M.sideValue ∪ range M.innerValue ∪ range M.outerValue)

theorem sideValue_mem (d : P.Dart) : M.sideValue d ∈ M.values :=
  .inr (.inl (.inl (mem_range_self d)))

theorem innerValue_mem (j : Fin L) : M.innerValue j ∈ M.values :=
  .inr (.inl (.inr (mem_range_self j)))

theorem outerValue_mem (j : Fin L) : M.outerValue j ∈ M.values :=
  .inr (.inr (mem_range_self j))

/-- Around a face the region on the right does not change. -/
theorem sideValue_rot_edge (d : P.Dart) : M.sideValue (P.rot (P.edge d)) = M.sideValue d := by
  have h : M.piece (P.rot (P.edge d)).1 = M.piece d.1 := M.isPieceMap.edge d
  rw [sideValue, sideValue, h, rightWinding_rot_edge M.isPieceMap]

omit [DecidableEq ι] in
/-- Every piece has a dart with the outside of the piece on its right. -/
theorem exists_rightWinding_eq_zero (i : ι) :
    ∃ d : P.Dart, M.piece d.1 = i ∧ A.rightWinding M.piece d = 0 := by
  obtain ⟨c, rfl⟩ := M.piece_surjective i
  obtain ⟨y, hy, hy'⟩ := ((eventually_pieceWinding_eq_zero (A := A) (π := M.piece)
    (M.piece c)).and (show ∀ᶠ y in cobounded ℂ, y ∉ A.pieceSet M.piece (M.piece c) from
      (isCompact_pieceSet (A := A) _).isBounded)).exists
  obtain ⟨d, hd, he⟩ := exists_rightWinding_eq M.isPieceMap c hy'
  exact ⟨d, hd, he ▸ hy⟩

private theorem nestedValue_self (i : ι ⊕ Fin L) (a : (P.Dart → ℤ) → ℤ) :
    PlaneMap.nestedValue (V := fun _ : ι ⊕ Fin L => (P.Dart → ℤ) → ℤ) M.partWinding M.partPoint
      i a i = a := by
  simp [PlaneMap.nestedValue]

omit [DecidableEq ι] in
/-- A nonzero value inside a part is the value of one of the regions next to it. -/
private theorem nestedValue_eq_side_or_inner {i : ι ⊕ Fin L} {x : ℂ} (hx : x ∉ M.partSet i)
    (hne : M.partWinding i x ≠ 0) :
    (∃ d, i = .inl (M.piece d.1) ∧ A.rightWinding M.piece d = M.partWinding i x) ∨
      ∃ j, i = .inr j ∧ M.partWinding i x = 1 := by
  rcases i with i | j
  · obtain ⟨c, rfl⟩ := M.piece_surjective i
    obtain ⟨d, hd, he⟩ := exists_rightWinding_eq M.isPieceMap c hx
    exact .inl ⟨d, by rw [hd], he.symm⟩
  · refine .inr ⟨j, rfl, ?_⟩
    classical
    have hne' : (if x ∈ Jordan.inside (M.loopSet j) then (1 : (P.Dart → ℤ) → ℤ) else 0) ≠ 0 := hne
    exact if_pos (by_contra fun h => hne' (if_neg h))

/-- The inner regions and the outer one: the faces of the pieces with nonzero winding numbers, and
the free curves. -/
private abbrev InnerIndex : Type :=
  {φ : Quotient (Equiv.Perm.SameCycle.setoid (P.rotPerm * P.edgePerm)) //
    ∃ d, ⟦d⟧ = φ ∧ A.rightWinding M.piece d ≠ 0} ⊕ Fin L

private def indexPart : M.InnerIndex → ι ⊕ Fin L :=
  Sum.elim (fun φ => .inl (M.piece (Quotient.out φ.1).1)) Sum.inr

private def indexValue : M.InnerIndex → (P.Dart → ℤ) → ℤ :=
  Sum.elim (fun φ => A.rightWinding M.piece (Quotient.out φ.1)) fun _ => 1

omit [DecidableEq ι] in
private theorem indexValue_ne_zero (x : M.InnerIndex) : M.indexValue x ≠ 0 := by
  rcases x with ⟨φ, d, rfl, hd⟩ | j
  · show A.rightWinding M.piece _ ≠ 0
    rwa [rightWinding_eq_of_sameCycle M.isPieceMap (Quotient.mk_out
      (s := Equiv.Perm.SameCycle.setoid (P.rotPerm * P.edgePerm)) d)]
  · exact fun h => one_ne_zero (congrFun h 0 : (1 : ℤ) = 0)

private def regionOf : Option M.InnerIndex → ι ⊕ Fin L → (P.Dart → ℤ) → ℤ
  | none => 0
  | some x => PlaneMap.nestedValue (V := fun _ : ι ⊕ Fin L => (P.Dart → ℤ) → ℤ) M.partWinding
      M.partPoint (M.indexPart x) (M.indexValue x)

private theorem sideValue_mem_range_of_ne {d : P.Dart} (hd : A.rightWinding M.piece d ≠ 0) :
    M.sideValue d ∈ range M.regionOf := by
  refine ⟨some (.inl ⟨⟦d⟧, d, rfl, hd⟩), ?_⟩
  have hcyc := Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid (P.rotPerm * P.edgePerm)) d
  obtain ⟨n, hn⟩ := hcyc.symm.exists_nat_pow_eq
  have hpiece : M.piece (Quotient.out
      (Quotient.mk (Equiv.Perm.SameCycle.setoid (P.rotPerm * P.edgePerm)) d)).1 = M.piece d.1 := by
    rw [← hn]
    clear hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact (M.isPieceMap.edge _).trans ih
  show PlaneMap.nestedValue (V := fun _ : ι ⊕ Fin L => (P.Dart → ℤ) → ℤ) _ _ (Sum.inl _)
    (A.rightWinding M.piece _) = _
  rw [sideValue, hpiece, rightWinding_eq_of_sameCycle M.isPieceMap hcyc]

private theorem innerValue_mem_range (j : Fin L) : M.innerValue j ∈ range M.regionOf :=
  ⟨some (.inr j), rfl⟩

variable [Fintype ι]

private theorem outer_mem_range (i : ι ⊕ Fin L) :
    PlaneMap.nestedValue (V := fun _ : ι ⊕ Fin L => (P.Dart → ℤ) → ℤ) M.partWinding M.partPoint
      i 0 ∈ range M.regionOf := by
  by_cases hne : ∃ j ≠ i, M.partWinding j (M.partPoint i) ≠ 0
  · obtain ⟨m, hm, hmw, he⟩ :=
      M.isPieceFamily.exists_outer_eq_nestedValue M.partPoint_mem i hne
    rw [he]
    have hx : M.partPoint i ∉ M.partSet m := fun h =>
      (M.isPieceFamily.disjoint m i hm).le_bot ⟨h, M.partPoint_mem i⟩
    rcases M.nestedValue_eq_side_or_inner hx hmw with ⟨d, rfl, hd⟩ | ⟨j, rfl, hj⟩
    · rw [← hd]
      exact M.sideValue_mem_range_of_ne (hd ▸ hmw)
    · rw [hj]
      exact M.innerValue_mem_range j
  · refine ⟨none, funext fun j => ?_⟩
    by_cases hji : j = i
    · subst hji; exact (M.nestedValue_self j 0).symm
    · rw [PlaneMap.nestedValue, Function.update_of_ne hji]
      exact (not_not.1 fun h => hne ⟨j, hji, h⟩).symm

private theorem range_regionOf : range M.regionOf = M.values := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_ | ⟨φ | j⟩, rfl⟩
    exacts [.inl rfl, M.sideValue_mem _, M.innerValue_mem j]
  · rintro v (rfl | (⟨d, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · exact ⟨none, rfl⟩
    · by_cases hd : A.rightWinding M.piece d = 0
      · rw [sideValue, hd]
        exact M.outer_mem_range _
      · exact M.sideValue_mem_range_of_ne hd
    · exact M.innerValue_mem_range j
    · exact M.outer_mem_range _

omit [Fintype ι] in
private theorem regionOf_injective : Function.Injective M.regionOf := by
  have hpart : ∀ x, M.regionOf (some x) (M.indexPart x) = M.indexValue x := fun x =>
    M.nestedValue_self _ _
  rintro (_ | x) (_ | y) h
  · rfl
  · exact absurd ((hpart y).symm.trans (congrFun h.symm _)) (M.indexValue_ne_zero y)
  · exact absurd ((hpart x).symm.trans (congrFun h _)) (M.indexValue_ne_zero x)
  have hxy := M.isPieceFamily.nestedValue_inj M.partPoint_mem (M.indexValue_ne_zero x)
    (M.indexValue_ne_zero y) h
  have hval : M.indexValue x = M.indexValue y := by rw [← hpart, ← hpart, h, hxy]
  refine congrArg some ?_
  rcases x with φ | i <;> rcases y with ψ | j
  · refine congrArg Sum.inl (Subtype.ext ?_)
    rw [← φ.1.out_eq, ← ψ.1.out_eq]
    exact Quotient.sound (sameCycle_of_rightWinding_eq M.isPieceMap (Sum.inl.inj hxy) hval)
  · cases hxy
  · cases hxy
  · exact congrArg Sum.inr (Sum.inr.inj hxy)

omit [Fintype ι] in
theorem finite_values : M.values.Finite :=
  ((finite_range _).union (finite_range _) |>.union (finite_range _)).insert _

/-- **The number of regions**: one more than the faces and the free curves, less the pieces. -/
theorem card_values : M.values.ncard + Fintype.card ι =
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (P.rotPerm * P.edgePerm))) + L + 1 := by
  classical
  rw [← M.range_regionOf, Set.ncard_range_of_injective M.regionOf_injective,
      Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
  choose d₀ hd₀ hd₀' using M.exists_rightWinding_eq_zero
  have hz : Fintype.card {φ : Quotient (Equiv.Perm.SameCycle.setoid (P.rotPerm * P.edgePerm)) //
      ¬ ∃ d, ⟦d⟧ = φ ∧ A.rightWinding M.piece d ≠ 0} = Fintype.card ι := by
    have hnot : ∀ i, ¬ ∃ d, Quotient.mk (Equiv.Perm.SameCycle.setoid (P.rotPerm * P.edgePerm)) d =
        ⟦d₀ i⟧ ∧ A.rightWinding M.piece d ≠ 0 := fun i ⟨d, hd, hd'⟩ =>
      hd' ((rightWinding_eq_of_sameCycle M.isPieceMap (Quotient.exact hd)).trans (hd₀' i))
    refine (Fintype.card_congr (Equiv.ofBijective (fun i => ⟨⟦d₀ i⟧, hnot i⟩) ⟨?_, ?_⟩)).symm
    · intro i i' h
      obtain ⟨n, hn⟩ := (Quotient.exact (congrArg Subtype.val h)).exists_nat_pow_eq
      rw [← hd₀ i, ← hd₀ i', ← hn]
      clear hn h
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        exact ih.trans (M.isPieceMap.edge _).symm
    · rintro ⟨φ, hφ⟩
      obtain ⟨d, rfl⟩ := Quotient.exists_rep φ
      refine ⟨M.piece d.1, Subtype.ext (Quotient.sound ?_)⟩
      have hd : A.rightWinding M.piece d = 0 := by_contra fun h => hφ ⟨d, rfl, h⟩
      exact sameCycle_of_rightWinding_eq M.isPieceMap (hd₀ _) ((hd₀' _).trans hd.symm)
  rw [Fintype.card_subtype_compl] at hz
  have hle := Fintype.card_subtype_le fun φ :
    Quotient (Equiv.Perm.SameCycle.setoid (P.rotPerm * P.edgePerm)) =>
      ∃ d, ⟦d⟧ = φ ∧ A.rightWinding M.piece d ≠ 0
  omega

/-- **The plane is connected**: a colouring of the regions that agrees across every arc and free
curve is constant. -/
theorem eq_of_colouring {α : Type*} (f : (ι ⊕ Fin L → (P.Dart → ℤ) → ℤ) → α)
    (hedge : ∀ d, f (M.sideValue (P.edge d)) = f (M.sideValue d))
    (hloop : ∀ j, f (M.innerValue j) = f (M.outerValue j)) :
    ∀ v ∈ M.values, f v = f 0 := by
  classical
  have hrot : ∀ d, f (M.sideValue (P.rot d)) = f (M.sideValue d) := fun d => by
    have h := M.sideValue_rot_edge (P.edge d)
    rw [P.edge_edge] at h
    rw [h, hedge]
  have hslot : ∀ (c : P.Crossing) (s : ZMod 4), f (M.sideValue (c, s)) =
      f (M.sideValue (c, 0)) := by
    intro c s
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ZMod 4) = s := ⟨s.val, ZMod.natCast_rightInverse s⟩
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (hrot (c, (n : ZMod 4))).trans ih
  have hpiece : ∀ d d' : P.Dart, M.piece d.1 = M.piece d'.1 →
      f (M.sideValue d) = f (M.sideValue d') := by
    intro d d' h
    refine (hslot d.1 d.2).trans (Eq.trans ?_ (hslot d'.1 d'.2).symm)
    have hj := M.isPieceMap.joined d.1 d'.1 h
    clear h
    generalize d'.1 = c' at hj ⊢
    induction hj with
    | refl => rfl
    | @tail a b _ hab ih =>
      obtain ⟨s, rfl⟩ := hab
      refine ih.trans ?_
      rw [← hslot a s, ← hedge (a, s)]
      exact hslot _ _
  have hinner : ∀ x : Option M.InnerIndex, f (M.regionOf x) = f 0 := by
    suffices ∀ n, ∀ x, (Finset.univ.filter fun i => M.regionOf x i ≠ 0).card = n →
        f (M.regionOf x) = f 0 from fun x => this _ x rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro (_ | x) hx
      · rfl
      have houter : f (M.regionOf (some x)) = f (PlaneMap.nestedValue
          (V := fun _ : ι ⊕ Fin L => (P.Dart → ℤ) → ℤ) M.partWinding M.partPoint
          (M.indexPart x) 0) := by
        rcases x with φ | j
        · obtain ⟨d, hd, hd'⟩ := M.exists_rightWinding_eq_zero (M.piece (Quotient.out φ.1).1)
          refine (hpiece (Quotient.out φ.1) d hd.symm).trans ?_
          show f (M.sideValue d) = f (PlaneMap.nestedValue _ _ (Sum.inl _) 0)
          rw [sideValue, hd, hd']
        · exact hloop j
      obtain ⟨y, hy⟩ := M.outer_mem_range (M.indexPart x)
      rw [houter, ← hy]
      refine ih _ ?_ y rfl
      rw [← hx]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2
        ⟨M.indexPart x, ?_, ?_⟩)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hy] at hi ⊢
        by_cases h : i = M.indexPart x
        · subst h
          exact fun h => M.indexValue_ne_zero x ((M.nestedValue_self _ _).symm.trans h)
        · simp only [regionOf, PlaneMap.nestedValue, Function.update_of_ne h] at hi ⊢
          exact hi
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h => M.indexValue_ne_zero x ((M.nestedValue_self _ _).symm.trans h)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hy, not_not]
        exact M.nestedValue_self _ _
  intro v hv
  obtain ⟨x, rfl⟩ := M.range_regionOf.symm ▸ hv
  exact hinner x

end PartData

end Diagram.RawPD.ComplexDrawing

end
