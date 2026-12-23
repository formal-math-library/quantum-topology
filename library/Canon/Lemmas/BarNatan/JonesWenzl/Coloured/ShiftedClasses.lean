import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CableMoves
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlTangle
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.RefineHole
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ShiftedStacks

/-!
# Moved complexes in the monoid of stacks

A complex moved by `d` in both degrees is, up to homotopy equivalence, the product of the moved
identity tangle and the complex.  The moved identity tangles are central and multiply by adding
the moves.

## Main definitions

* `BarNatan.BddTangleComplex.shift`: a complex moved by the same number in both degrees.
* `BarNatan.shiftClass`: the class of the moved identity tangle.

## Main results

* `BarNatan.mk_shift`: the class of a moved complex.
* `BarNatan.shiftClass_add`, `BarNatan.shiftClass_commute`: the products of moved identities.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open ShiftedDotted

/-- Two functors in turn on a moved complex are the other two in turn, on summands. -/
def shiftedSquareIso.{v, u} {A B B' C : Type u} [Category.{v} A] [Preadditive A] [Category.{v} B]
    [Preadditive B] [Category.{v} B'] [Preadditive B'] [Category.{v} C] [Preadditive C]
    {c : ComplexShape ℤ} {F : A ⥤ B} {G : B ⥤ C} {F' : A ⥤ B'} {G' : B' ⥤ C} [F.Additive]
    [G.Additive] [F'.Additive] [G'.Additive] (η : F ⋙ G ≅ F' ⋙ G') (a : ℤ) (hc : StepsByOne c)
    (K : HomologicalComplex (Mat_ A) c) :
    (haveI := additive_mapMat G;
      (G.mapMat_.mapHomologicalComplex c).obj (shiftedComplex F a hc K)) ≅
      shiftedComplex G' a hc
        (haveI := additive_mapMat F'; (F'.mapMat_.mapHomologicalComplex c).obj K) :=
  HomologicalComplex.isoOfSummandEquiv (fun _ => Equiv.refl _)
    (fun p x => η.app ((K.X (p - a)).X x))
    fun p q _ x y => η.hom.naturality (K.d (p - a) (q - a) x y)

/-- A move of the summands of one hole is a move of those of the operation. -/
def oneHoleShiftIso {R : Type} [CommRing R] {k k' : ℕ} (D : ArcDiagram (Fin 1) (fun _ => k) k')
    (hD : D.IsDrawable) (s : ℤ) :
    shiftBy R k s ⋙ oneHoleOp D hD ≅ oneHoleOp D hD ⋙ shiftBy R k' s :=
  NatIso.ofComponents
    (fun X => eqToIso (ShiftedDotted.eq_of_obj_eq rfl
      ((Fin.sum_univ_one fun _ : Fin 1 => X.obj.shift + s).trans
        (congrArg (· + s) (Fin.sum_univ_one fun _ : Fin 1 => X.obj.shift).symm))))
    fun {X Y} f => by
      simp only [eqToIso.hom]
      refine ShiftedDotted.eqToHom_square _ _ _ _ ?_
      exact HEq.rfl

variable {R : Type} [CommRing R] {N : ℕ}

/-- A complex moved by `d` in both degrees. -/
def BddTangleComplex.shift (X : BddTangleComplex R N) (d : ℤ) : BddTangleComplex R N :=
  ⟨shiftedComplex (shiftBy R (N + N) d) d (Or.inl rfl) X.1,
    boundedAbove_shiftedComplex _ _ _ X.2⟩

/-- The slots of a product of two moved complexes. -/
theorem nonempty_shift_stack (X Y : BddTangleComplex R N) (d e : ℤ) :
    Nonempty (((X.shift d).stack (Y.shift e)).1 ≅ ((X.stack Y).shift (d + e)).1) := by
  have hc : StepsByOne (ComplexShape.up ℤ) := Or.inl rfl
  let s : Fin 2 → ℤ := fun i => match i with
    | ⟨0, _⟩ => d
    | ⟨1, _⟩ => e
  obtain ⟨e₁⟩ := nonempty_boundedAboveOperation_shift
    (fun i => shiftBy R (stackSizes N N N i) (s i)) (shiftBy R (N + N) (∑ i, s i))
    ((stackArcs N N N).shiftedDotOpShiftIso (isDrawable_stackArcs N N N) s)
    (isSlotAdditive_stackOp (R := R) (a := N) (b := N) (c := N))
    (isSlotAdditive_stackOp (R := R) (a := N) (b := N) (c := N)) hc s
    (stackFamily X.1 Y.1) (boundedAbove_stackFamily X.2 Y.2)
  have hs : ∑ i, s i = d + e := Fin.sum_univ_two s
  rw [hs] at e₁
  refine ⟨boundedAboveMapIso (hF := isSlotAdditive_stackOp) (hc := hc) _ _ ?_ ≪≫ e₁⟩
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact Iso.refl _
  | 1, _ => exact Iso.refl _

/-- A complex moved by `0` is the complex. -/
theorem mk_shift_zero (X : BddTangleComplex R N) :
    StackClass.mk (X.shift 0) = StackClass.mk X :=
  StackClass.mk_eq_mk.2
    ((nonempty_shiftedComplex_zero (N + N) (Or.inl rfl) X.1).map HomotopyEquiv.ofIso)

variable (R N) in
/-- The class of the identity tangle moved by `d` in both degrees. -/
def shiftClass (d : ℤ) : StackClass R N := StackClass.mk (BddTangleComplex.id.shift d)

/-- The products of classes of moved complexes. -/
theorem mk_shift_mul (X Y : BddTangleComplex R N) (d e : ℤ) :
    StackClass.mk (X.shift d) * StackClass.mk (Y.shift e) =
      StackClass.mk ((X.stack Y).shift (d + e)) := by
  rw [← StackClass.mk_stack]
  exact StackClass.mk_eq_mk.2 ((nonempty_shift_stack X Y d e).map HomotopyEquiv.ofIso)

/-- Isomorphic complexes are moved to isomorphic complexes. -/
theorem mk_shift_congr {X Y : BddTangleComplex R N} (f : X.1 ≅ Y.1) (d : ℤ) :
    StackClass.mk (X.shift d) = StackClass.mk (Y.shift d) :=
  StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso
    (shiftedComplexMapIso (shiftBy R (N + N) d) d (Or.inl rfl) f)⟩

/-- **The class of a moved complex.** -/
theorem mk_shift (X : BddTangleComplex R N) (d : ℤ) :
    StackClass.mk (X.shift d) = shiftClass R N d * StackClass.mk X := by
  obtain ⟨f⟩ := nonempty_stackComplex_id_left (Or.inl rfl) X.1 BddTangleComplex.id.2 X.2
  rw [shiftClass, ← mk_shift_zero X, mk_shift_mul, add_zero,
    mk_shift_congr (X := BddTangleComplex.id.stack X) (Y := X) f]

/-- The moved identity on the other side. -/
theorem mk_shift' (X : BddTangleComplex R N) (d : ℤ) :
    StackClass.mk (X.shift d) = StackClass.mk X * shiftClass R N d := by
  obtain ⟨f⟩ := nonempty_stackComplex_id_right (Or.inl rfl) X.1 X.2 BddTangleComplex.id.2
  rw [shiftClass, ← mk_shift_zero X, mk_shift_mul, zero_add,
    mk_shift_congr (X := X.stack BddTangleComplex.id) (Y := X) f]

/-- **Moved identities are central.** -/
theorem shiftClass_commute (d : ℤ) (x : StackClass R N) : Commute (shiftClass R N d) x := by
  obtain ⟨X⟩ := x
  exact (mk_shift X d).symm.trans (mk_shift' X d)

/-- No move. -/
theorem shiftClass_zero : shiftClass R N 0 = 1 := by
  rw [shiftClass, mk_shift_zero, StackClass.mk_id]

/-- **Moves add up.** -/
theorem shiftClass_add (d e : ℤ) :
    shiftClass R N (d + e) = shiftClass R N d * shiftClass R N e := by
  obtain ⟨f⟩ := nonempty_stackComplex_id_left (R := R) (Or.inl rfl) BddTangleComplex.id.1
    BddTangleComplex.id.2 (BddTangleComplex.id (R := R) (N := N)).2
  rw [shiftClass, shiftClass, shiftClass, mk_shift_mul,
    mk_shift_congr (X := BddTangleComplex.id.stack BddTangleComplex.id) f]

end BarNatan

end
