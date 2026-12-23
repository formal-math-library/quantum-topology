import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.SnakeAlgebra

/-!
# Pairings along isomorphisms

A pairing moved along isomorphisms of its two chains has as snakes the conjugates of the snakes.

## Main results

* `HigherCat.PointedMorita.SquareData.Pairing.isIso_snakes_transport`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita.SquareData.Pairing

variable {C : SquareData.{u}} {n : ℕ} (D : Pairing C n)

/-- Moved along isomorphisms, invertible snakes stay invertible. -/
theorem isIso_snakes_transport (h : C.IsIso D.snake) (h' : C.IsIso D.snake')
    {w w' k k' : C.Mor n} (hw : C.IsIso w) (hw' : C.IsIso w') (hk : C.IsIso k) (hk' : C.IsIso k')
    (ws : C.src w = D.X) (wt : C.tgt w' = D.X) (ks : C.src k = D.Y) (kt : C.tgt k' = D.Y)
    (ww : C.tgt w = C.src w') (kk : C.tgt k = C.src k')
    (ew : C.comp w w' ww = C.one D.X) (ek : C.comp k k' kk = C.one D.Y) (D' : Pairing C n)
    (X' : D'.X = C.tgt w) (Y' : D'.Y = C.tgt k)
    (eS : D'.S = C.comp (C.tenM w' k') D.S (by rw [C.tgt_tenM, wt, kt, D.src_S]))
    (eT : D'.T = C.comp D.T (C.tenM k w) (by rw [D.tgt_T, C.src_tenM, ks, ws])) :
    C.IsIso D'.snake ∧ C.IsIso D'.snake' := by
  obtain ⟨X₁, Y₁, S₁, T₁, hS, hS', hT, hT'⟩ := D'
  change X₁ = C.tgt w at X'
  change Y₁ = C.tgt k at Y'
  subst X' Y' eS eT
  constructor
  · have a₁ : C.tgt w' = C.src D.snake := wt.trans D.src_snake.symm
    have a₂ : C.tgt D.snake = C.src w := D.tgt_snake.trans ws.symm
    have h₁ : C.tgt (C.comp w' D.snake a₁) = C.src w := (C.tgt_comp _ _ _).trans a₂
    refine Eq.mpr (congrArg C.IsIso (?_ : _ = C.comp (C.comp w' D.snake a₁) w h₁))
      ((hw'.comp h a₁).comp hw h₁)
    unfold snake
    simp only
    rw [C.comp_congr (C.tenM_one_comp _ _ _ _) (C.comp_tenM_one _ _ _ _), C.assoc _ _ _ _ (by
        simp only [C.src_comp, C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, ← ww, ← kk,
          C.ten_assoc]),
      C.comp_congr rfl (C.assoc (C.tenM (C.one (C.tgt w)) (C.tenM k w))
        (C.tenM (C.tenM w' k') (C.one (C.tgt w))) _ (by
          simp only [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, ← ww, ← kk, C.ten_assoc]) (by
          simp only [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, wt, kt, D.src_S])).symm]
    have e₁ : ∀ g, C.comp (C.tenM (C.one (C.tgt w)) (C.tenM k w))
        (C.tenM (C.tenM w' k') (C.one (C.tgt w))) g =
          C.tenM w' (C.tenM (C.one D.Y) w) := fun g => by
      rw [C.comp_congr rfl (C.tenM_assoc _ _ _), ← C.tenM_comp _ _ _ _ (by rw [C.tgt_one, ww]) (by
        rw [C.tgt_tenM, C.src_tenM, C.src_one, kk]), C.one_comp']
      refine congrArg (C.tenM w') ((C.tenM_comp _ _ _ _ kk (C.src_one _).symm).symm.trans ?_)
      rw [ek, C.comp_one']
    rw [C.comp_congr rfl (C.comp_congr (e₁ _) rfl _)]
    -- `(1 ⊗ T) ; (w' ⊗ 1 ⊗ w) ; (S ⊗ 1)`
    have e₂ : ∀ g, C.comp (C.tenM (C.one (C.tgt w)) D.T) (C.tenM w' (C.tenM (C.one D.Y) w)) g =
        C.comp (C.comp w' (C.tenM (C.one D.X) D.T) (by
            rw [C.src_tenM, C.src_one, D.src_T, C.ten_unit, wt]))
          (C.tenM (C.one (C.ten D.X D.Y)) w) (by
            simp only [C.tgt_comp, C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, D.tgt_T, ws,
              C.ten_assoc]) := fun g => by
      have hT₂ : C.tgt D.T = C.src (C.tenM (C.one D.Y) w) := by
        rw [D.tgt_T, C.src_tenM, C.src_one, ws]
      have key : C.comp w' (C.tenM (C.one D.X) D.T) (by
          rw [C.src_tenM, C.src_one, D.src_T, C.ten_unit, wt]) = C.tenM w' D.T :=
        ((C.comp_congr (by rw [D.src_T, C.tenM_unit]) (by rw [wt]) _).trans
          (C.tenM_eq_first w' D.T).symm)
      rw [C.comp_congr key rfl,
        C.comp_congr rfl ((congrArg (C.tenM · w) (C.tenM_one _ _).symm).trans
        (C.tenM_assoc _ _ _)), ← C.tenM_comp _ _ _ _ (by rw [C.tgt_one, ww]) hT₂, C.one_comp',
        ← C.tenM_comp _ _ _ _ (by rw [C.src_one, wt]) hT₂, C.comp_one']
    have g₁ : C.tgt (C.tenM (C.one (C.tgt w)) D.T) =
        C.src (C.tenM w' (C.tenM (C.one D.Y) w)) := by
      simp only [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, D.tgt_T, ws, ww]
    rw [← C.assoc _ _ _ g₁ (by
        simp only [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, D.src_S, wt, C.ten_assoc]),
      C.comp_congr (e₂ g₁) rfl, C.assoc _ _ _ _ (by
        simp only [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, D.src_S])]
    refine Eq.trans ?_ (C.assoc w' D.snake w a₁ a₂).symm
    rw [C.assoc w' _ _ _ (by
      simp only [C.src_comp, C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, D.tgt_T, ws,
        C.ten_assoc])]
    refine C.comp_congr rfl ?_ _
    unfold snake
    rw [C.assoc _ _ w _ (by rw [C.tgt_tenM, C.tgt_one, D.tgt_S, C.unit_ten, ws])]
    refine C.comp_congr rfl ?_ _
    have hs : C.tgt (C.one (C.ten D.X D.Y)) = C.src D.S := by rw [C.tgt_one, D.src_S]
    rw [← C.tenM_comp _ _ _ _ hs (C.src_one _).symm, C.one_comp', C.comp_one', C.tenM_eq_first]
    exact C.comp_congr (by rw [ws]) (by rw [D.tgt_S, C.unit_tenM]) _
  · have a₁ : C.tgt k' = C.src D.snake' := kt.trans D.src_snake'.symm
    have a₂ : C.tgt D.snake' = C.src k := D.tgt_snake'.trans ks.symm
    have h₁ : C.tgt (C.comp k' D.snake' a₁) = C.src k := (C.tgt_comp _ _ _).trans a₂
    refine Eq.mpr (congrArg C.IsIso (?_ : _ = C.comp (C.comp k' D.snake' a₁) k h₁))
      ((hk'.comp h' a₁).comp hk h₁)
    unfold snake'
    simp only
    rw [C.comp_congr (C.comp_tenM_one _ _ _ _) (C.tenM_one_comp _ _ _ _), C.assoc _ _ _ _ (by
        simp only [C.src_comp, C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, ← ww, ← kk,
          C.ten_assoc]),
      C.comp_congr rfl (C.assoc (C.tenM (C.tenM k w) (C.one (C.tgt k)))
        (C.tenM (C.one (C.tgt k)) (C.tenM w' k')) _ (by
          simp only [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, ← ww, ← kk, C.ten_assoc]) (by
          simp only [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, wt, kt, D.src_S])).symm]
    have e₁ : ∀ g, C.comp (C.tenM (C.tenM k w) (C.one (C.tgt k)))
        (C.tenM (C.one (C.tgt k)) (C.tenM w' k')) g =
          C.tenM k (C.tenM (C.one D.X) k') := fun g => by
      rw [C.comp_congr (C.tenM_assoc _ _ _) rfl, ← C.tenM_comp _ _ _ _ (C.src_one _).symm (by
        rw [C.tgt_tenM, C.src_tenM, C.tgt_one, ww, kk]), C.comp_one']
      refine congrArg (C.tenM k) ((C.tenM_comp _ _ _ _ ww (by rw [C.tgt_one, kk])).symm.trans ?_)
      rw [ew, C.one_comp']
    rw [C.comp_congr rfl (C.comp_congr (e₁ _) rfl _)]
    have e₂ : ∀ g, C.comp (C.tenM D.T (C.one (C.tgt k))) (C.tenM k (C.tenM (C.one D.X) k')) g =
        C.comp (C.comp k' (C.tenM D.T (C.one D.Y)) (by
            rw [C.src_tenM, C.src_one, D.src_T, C.unit_ten, kt]))
          (C.tenM k (C.one (C.ten D.X D.Y))) (by
            simp only [C.tgt_comp, C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, D.tgt_T, ks,
              C.ten_assoc]) := fun g => by
      have hT₂ : C.tgt D.T = C.src (C.tenM k (C.one D.X)) := by
        rw [D.tgt_T, C.src_tenM, C.src_one, ks]
      have key : C.comp k' (C.tenM D.T (C.one D.Y)) (by
          rw [C.src_tenM, C.src_one, D.src_T, C.unit_ten, kt]) = C.tenM D.T k' :=
        ((C.comp_congr (by rw [D.src_T, C.unit_tenM]) (by rw [kt]) _).trans
          (C.tenM_eq_second D.T k').symm)
      rw [C.comp_congr key rfl, C.comp_congr rfl ((congrArg (C.tenM k) (C.tenM_one _ _).symm).trans
        (C.tenM_assoc _ _ _).symm), ← C.tenM_comp _ _ _ _ hT₂ (by rw [C.src_one, kt]), C.comp_one',
        C.comp_congr rfl (C.tenM_assoc _ _ _).symm,
        ← C.tenM_comp _ _ _ _ hT₂ (by rw [C.tgt_one, kk]),
        C.one_comp']
    have g₁ : C.tgt (C.tenM D.T (C.one (C.tgt k))) =
        C.src (C.tenM k (C.tenM (C.one D.X) k')) := by
      simp only [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, D.tgt_T, ks, kk, C.ten_assoc]
    rw [← C.assoc _ _ _ g₁ (by
        simp only [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, D.src_S, kt]),
      C.comp_congr (e₂ g₁) rfl, C.assoc _ _ _ _ (by
        simp only [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, D.src_S])]
    refine Eq.trans ?_ (C.assoc k' D.snake' k a₁ a₂).symm
    rw [C.assoc k' _ _ _ (by
      simp only [C.src_comp, C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, D.tgt_T, ks,
        C.ten_assoc])]
    refine C.comp_congr rfl ?_ _
    unfold snake'
    rw [C.assoc _ _ k _ (by rw [C.tgt_tenM, C.tgt_one, D.tgt_S, C.ten_unit, ks])]
    refine C.comp_congr rfl ?_ _
    have hs : C.tgt (C.one (C.ten D.X D.Y)) = C.src D.S := by rw [C.tgt_one, D.src_S]
    rw [← C.tenM_comp _ _ _ _ (C.src_one _).symm hs, C.one_comp', C.comp_one', C.tenM_eq_second]
    exact C.comp_congr (by rw [ks]) (by rw [D.tgt_S, C.tenM_unit]) _

variable {D}

end HigherCat.PointedMorita.SquareData.Pairing
