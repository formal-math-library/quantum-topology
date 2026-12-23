import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.SnakeAlgebra

/-!
# Invertible snakes stay invertible

In a dual pair an arrow with the ends of `T` whose first snake is invertible has an invertible
second snake.  Hence a pairing with invertible snakes keeps them when the arrow out of the unit
is followed by a product of invertible arrows.

## Main results

* `HigherCat.PointedMorita.SquareData.Pairing.IsDual.isIso_snake'`
* `HigherCat.PointedMorita.SquareData.Pairing.isIso_snakes_comp_tenM`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita.SquareData.Pairing

variable {C : SquareData.{u}} {n : ℕ} {D : Pairing C n}

/-- In a dual pair the second snake is invertible when the first is. -/
theorem IsDual.isIso_snake' (hD : D.IsDual) (T : C.Mor n) (hs : C.src T = C.unit n)
    (ht : C.tgt T = C.ten D.Y D.X) (h : C.IsIso (D.withT T hs ht).snake) :
    C.IsIso (D.withT T hs ht).snake' := by
  set g := (D.withT T hs ht).snake
  have gs : C.src g = D.X := src_snake _
  have gt : C.tgt g = D.X := tgt_snake _
  obtain ⟨g', k, k', e, e'⟩ := h
  have gs' : C.src g' = D.X := k.symm.trans gt
  have gt' : C.tgt g' = D.X := k'.trans gs
  have snake_slide : ∀ (a : C.Mor n) (as : C.src a = D.X) (at' : C.tgt a = D.X),
      (D.slideT a as at').snake = a := fun a as at' => by
    rw [D.snake_slideT a as at', C.comp_congr hD.snake_eq rfl, C.one_comp']
  -- composites of second snakes of slides are slides of composites in the other order
  have key : ∀ (a b : C.Mor n) (as : C.src a = D.X) (at' : C.tgt a = D.X) (bs : C.src b = D.X)
      (bt : C.tgt b = D.X),
      C.comp (D.slideT a as at').snake' (D.slideT b bs bt).snake'
          ((tgt_snake' (D.slideT a as at')).trans (src_snake' (D.slideT b bs bt)).symm) =
        (D.slideT (C.comp b a (bt.trans as.symm)) ((C.src_comp _ _ _).trans bs)
          ((C.tgt_comp _ _ _).trans at')).snake' := by
    intro a b as at' bs bt
    refine ((D.slideT b bs bt).snake'_comp_snake' (D.slideT a as at').T
      (D.slideT a as at').src_T (D.slideT a as at').tgt_T).trans ?_
    have hx : ((D.slideT b bs bt).withT (D.slideT a as at').T (D.slideT a as at').src_T
      (D.slideT a as at').tgt_T).snake = a := snake_slide a as at'
    unfold slideT withT at hx ⊢
    congr 2
    refine (C.comp_congr rfl (congrArg (C.tenM _) hx) _).trans ?_
    rw [C.assoc _ _ _ _ (by
        rw [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, bt, as]),
      C.comp_congr rfl (C.tenM_one_comp _ _ _ _).symm]
  have slide_eq : ∀ (a : C.Mor n) (as : C.src a = D.X) (at' : C.tgt a = D.X), a = C.one D.X →
      (D.slideT a as at').snake' = C.one D.Y := by
    rintro a as at' rfl
    refine Eq.trans ?_ hD.snake'_eq
    unfold slideT withT
    congr 2
    exact (C.comp_congr rfl (C.tenM_one _ _) _).trans (C.comp_one' _)
  have hT : (D.slideT g gs gt).snake' = (D.withT T hs ht).snake' := by
    unfold slideT withT
    congr 2
    exact (hD.eq_comp_snake T hs ht).symm
  rw [← hT]
  refine ⟨(D.slideT g' gs' gt').snake', (tgt_snake' (D.slideT g gs gt)).trans
    (src_snake' (D.slideT g' gs' gt')).symm, (tgt_snake' (D.slideT g' gs' gt')).trans
      (src_snake' (D.slideT g gs gt)).symm, ?_, ?_⟩
  · rw [key g g' gs gt gs' gt']
    exact (slide_eq _ _ _ (e'.trans (congrArg C.one gt))).trans
      (congrArg C.one (src_snake' (D.slideT g gs gt)).symm)
  · rw [key g' g gs' gt' gs gt]
    exact (slide_eq _ _ _ (e.trans (congrArg C.one gs))).trans
      (congrArg C.one (tgt_snake' (D.slideT g gs gt)).symm)

/-- Invertible snakes stay invertible when the arrow out of the unit is followed by a product of
invertible arrows. -/
theorem isIso_snakes_comp_tenM (D : Pairing C n) (h : C.IsIso D.snake) (h' : C.IsIso D.snake')
    {r v : C.Mor n} (hr : C.IsIso r) (rs : C.src r = D.Y) (rt : C.tgt r = D.Y) (hv : C.IsIso v)
    (vs : C.src v = D.X) (vt : C.tgt v = D.X) (T : C.Mor n) (hs : C.src T = C.unit n)
    (ht : C.tgt T = C.ten D.Y D.X)
    (e : T = C.comp D.T (C.tenM r v) (by rw [D.tgt_T, C.src_tenM, rs, vs])) :
    C.IsIso (D.withT T hs ht).snake ∧ C.IsIso (D.withT T hs ht).snake' := by
  obtain ⟨U, us, ut, hU, -, hD⟩ := D.exists_isDual h h'
  obtain ⟨U', hU', Ut', hi, eU, -⟩ := hU.exists_inv
  have Us' : C.src U' = D.X := hU'.symm.trans ut
  rw [us] at Ut' eU
  have kv : C.tgt U' = C.src v := Ut'.trans vs.symm
  have k : C.IsIso ((D.slideT U us ut).withT T hs ht).snake := by
    refine hD.isIso_snake_comp (C.isIso_one (C.unit n))
      ((C.tgt_one _).trans (D.slideT U us ut).src_T.symm) hr rs rt (hi.comp hv kv)
      ((C.src_comp _ _ _).trans Us') ((C.tgt_comp _ _ _).trans vt) T hs ht ?_
    rw [C.one_comp', e]
    change _ = C.comp (C.comp D.T (C.tenM (C.one D.Y) U) _) _ _
    rw [C.assoc _ _ _ _ (by
      rw [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_comp, hU', rs])]
    refine C.comp_congr rfl ?_ _
    rw [← C.tenM_comp _ _ _ _ (by rw [C.tgt_one, rs]) (by rw [C.src_comp, hU']), C.one_comp',
      ← C.assoc _ _ _ hU' kv, C.comp_congr eU rfl, C.one_comp']
  exact ⟨k, hD.isIso_snake' T hs ht k⟩

end HigherCat.PointedMorita.SquareData.Pairing
