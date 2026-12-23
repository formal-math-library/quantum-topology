/-
The surfaces of the cyclic closed third move that go through the cap of the small circle.
-/
import Canon.Lemmas.ClarkMorrisonWalker.AloneCircle
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveMap
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveMinimal
import Canon.Lemmas.ClarkMorrisonWalker.GluedComponents
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ComponentEuler

/-!
# Surfaces through the cap of the small circle

From the state with the small circle the map of the cyclic closed third move goes by the cap of that
circle, a saddle and a slide.  Such a surface has the cap as a component, and joins the points on
each nested arc.

## Main results

* `ClarkMorrisonWalker.CyclicClosure.exists_componentEuler_capCircle`.
* `ClarkMorrisonWalker.CyclicClosure.compOf_capCircle`.
-/

noncomputable section

namespace ClarkMorrisonWalker.CyclicClosure

open BarNatan CategoryTheory Sum Diagram Diagram.PD DisorientedSurface TableLabels

set_option synthInstance.maxSize 32768

/-- The small circle has all its darts on the triangle. -/
theorem exists_smallCircle : ∃ C : (S₀ circ₀).Circle, ∀ u : frame₀.toCode.1.Dart,
    frame₀.toCode.1.dartCircle circ₀ u = C.1 → outerArc₀ u = 3 := by
  have hno : ∀ c, ¬frame₀.toCode.1.IsDisorientedAt frame₀.toCode.2 circ₀ c := by decide +kernel
  have he : ∀ d : frame₀.toCode.1.Dart, decide (outerArc₀ (frame₀.toCode.1.edge d) = 3) =
      decide (outerArc₀ d = 3) := by
    decide +kernel
  have hs : ∀ d : frame₀.toCode.1.Dart, decide (outerArc₀ (frame₀.toCode.1.smooth circ₀ d) = 3) =
      decide (outerArc₀ d = 3) := by
    decide +kernel
  obtain ⟨d, hd⟩ : ∃ d : frame₀.toCode.1.Dart, outerArc₀ d = 3 := by decide +kernel
  refine ⟨⟨frame₀.toCode.1.dartCircle circ₀ d, fun e he => absurd he (hno e.1)⟩, fun u hu => ?_⟩
  have key := Relation.EqvGen.rec (motive := fun x y _ => decide (outerArc₀ x = 3) =
      decide (outerArc₀ y = 3)) (fun x y h => by
        rcases h with rfl | rfl
        exacts [(he x).symm, (hs x).symm]) (fun _ => rfl)
    (fun _ _ _ e => e.symm) (fun _ _ _ _ _ e e' => e.trans e')
    ((frame₀.toCode.1.dartCircle_eq_iff_circleSetoid circ₀ u d).1 hu)
  exact of_decide_eq_true (key.trans (decide_eq_true hd))

/-- **The cap stays a component** of every surface that begins with it. -/
theorem exists_componentEuler_capCircle {U : DisorientedSmoothing}
    (g : DisorientedSurface (S₀ low₀) U) :
    ∃ c, (capCircle.comp g).componentEuler ((capCircle.comp g).endComp (inl c)) = 1 := by
  obtain ⟨C, hC⟩ := exists_smallCircle
  have hfar : ∀ u v, awayFromCircle u v = true → outerArc₀ u ≠ 3 := by decide +kernel
  have h₁ : capCircle.componentEuler (capCircle.endComp (inl (Quot.mk _ (inl C)))) = 1 := by
    refine componentEuler_ofJoins_circle isSeamPairing_capCircle (inl C) ?_
    rintro a b ⟨_, _, ⟨u, v, rfl, rfl, huv⟩, ha, hb⟩
    rcases ha with ⟨ha⟩
    rcases hb with _ | ⟨hb⟩
    exact ⟨fun e => hfar u v huv (hC u (by cases inl_injective e; exact ha)), inr_ne_inl⟩
  have hle := capCircle.componentEuler_add_le (k := capCircle.endComp (inl (Quot.mk _ (inl C))))
  have : Subsingleton {c // capCircle.endComp c = capCircle.endComp (inl (Quot.mk _ (inl C)))} :=
    Finite.card_le_one_iff_subsingleton.1 (by omega)
  refine ⟨Quot.mk _ (inl C), (componentEuler_comp_of_alone g fun e he => ?_).trans h₁⟩
  exact inr_ne_inl (congrArg Subtype.val (Subsingleton.elim
    (⟨inr e, he⟩ : {c // capCircle.endComp c = capCircle.endComp (inl (Quot.mk _ (inl C)))})
      ⟨_, rfl⟩))

/-- A surface between states joins what it is told to join. -/
theorem compOf_stateSurface {D D' : PD} {o : D.Orientation} {o' : D'.Orientation} {s : D.State}
    {s' : D'.State} {mate : D.StateMark o s ⊕ D'.StateMark o' s' →
      D.StateMark o s ⊕ D'.StateMark o' s'} (hm : IsSeamPairing (stateMate mate))
    {join : TwoPoint D D' → TwoPoint D D' → Prop} {p q x y} (hpq : join p q)
    (hx : LiftRel (D.LiesOnPiece o s) (D'.LiesOnPiece o' s') p x)
    (hy : LiftRel (D.LiesOnPiece o s) (D'.LiesOnPiece o' s') q y) :
    (stateSurface hm join).compOf ((stateSurface hm join).regionOf
        (endPiece (stateSurface hm join).seamOf x)) =
      (stateSurface hm join).compOf ((stateSurface hm join).regionOf
        (endPiece (stateSurface hm join).seamOf y)) :=
  congrArg (stateSurface hm join).compOf (Quot.sound (.inr ⟨x, y, ⟨p, q, hpq, hx, hy⟩, rfl, rfl⟩))

/-- **The cap, a saddle and a slide join the points on each nested arc.** -/
theorem compOf_capCircle {a : frame₀.toCode.1.State} {b : frame₁.toCode.1.State}
    {mate : frame₀.toCode.1.StateMark frame₀.toCode.2 a ⊕ frame₁.toCode.1.StateMark frame₁.toCode.2 b →
      frame₀.toCode.1.StateMark frame₀.toCode.2 a ⊕ frame₁.toCode.1.StateMark frame₁.toCode.2 b}
    (hm : IsSeamPairing (stateMate mate)) {p q x y} (hpq : dartJoin sameArc₀₁ p q)
    (hx : LiftRel (frame₀.toCode.1.LiesOnPiece frame₀.toCode.2 circ₀)
      (frame₁.toCode.1.LiesOnPiece frame₁.toCode.2 b) p x)
    (hy : LiftRel (frame₀.toCode.1.LiesOnPiece frame₀.toCode.2 circ₀)
      (frame₁.toCode.1.LiesOnPiece frame₁.toCode.2 b) q y) :
    let Y := capCircle.comp ((frame₀.toCode.1.saddleSurface frame₀.toCode.2 low₀ a).comp
      (stateSurface hm (dartJoin sameArc₀₁)))
    Y.compOf (Y.regionOf (endPiece Y.seamOf x)) = Y.compOf (Y.regionOf (endPiece Y.seamOf y)) := by
  obtain ⟨u, v, rfl, rfl, huv⟩ := hpq
  have hfar : ∀ u v, sameArc₀₁ u v = true → awayFromCircle u u = true := by decide +kernel
  rcases hx with ⟨hx⟩
  rcases hy with _ | ⟨hy⟩
  obtain ⟨m, hu⟩ := exists_liesOn (o := frame₀.toCode.2) (s := low₀) (inl u)
  obtain ⟨m', hu'⟩ := exists_liesOn (o := frame₀.toCode.2) (s := a) (inl u)
  exact compOf_comp_eq _ _
    (compOf_stateSurface _ ⟨u, u, rfl, rfl, hfar u v huv⟩ (.inl hx) (.inr hu))
    (compOf_comp_eq _ _ (compOf_stateSurface _ ⟨inl u, rfl, rfl⟩ (.inl hu) (.inr hu'))
      (compOf_stateSurface _ ⟨u, v, rfl, rfl, huv⟩ (.inl hu') (.inr hy)))

end ClarkMorrisonWalker.CyclicClosure
