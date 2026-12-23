import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.SnakeAlgebra

/-!
# The middle of a snake between two faces

Two faces, each a tensor product of an isomorphism with an arrow of a pairing up to isomorphisms,
whose composite is invertible, leave an invertible arrow: the two arrows of the pairing with an
endomorphism between them, in the shape of one of the snakes.

## Main results

* `HigherCat.PointedMorita.SquareData.Pairing.isIso_middle`,
  `HigherCat.PointedMorita.SquareData.Pairing.isIso_middle'`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita.SquareData.Pairing

variable {C : SquareData.{u}} {n : ℕ} (D : Pairing C n)

/-- Two faces with a cup and a cap up to isomorphisms leave one invertible arrow in the middle
of the first snake. -/
theorem isIso_middle {l m p q q' r' m' r'' : C.Mor n} (hl : C.IsIso l) (hm : C.IsIso m)
    (hp : C.IsIso p) (hr' : C.IsIso r') (hm' : C.IsIso m') (hr'' : C.IsIso r'')
    (hlp : C.tgt l = C.src p) (pt : C.tgt p = D.X) (qt : C.tgt q = D.Y)
    (hq : C.tgt q' = C.src q) (qs' : C.src q' = D.Y) (rs' : C.src r' = D.X)
    (hr : C.tgt r' = C.src r'') (mt : C.tgt m = C.unit n) (ms' : C.src m' = C.unit n)
    (h₁ : C.tgt m = C.src D.T) (h₂ : C.tgt (C.comp m D.T h₁) = C.src (C.tenM q' r'))
    (h₃ : C.tgt (C.tenM p q) = C.src D.S)
    (h₄ : C.tgt (C.comp (C.tenM p q) D.S h₃) = C.src m')
    (h : ∀ g, C.IsIso (C.comp (C.tenM l (C.comp (C.comp m D.T h₁) (C.tenM q' r') h₂))
      (C.tenM (C.comp (C.comp (C.tenM p q) D.S h₃) m' h₄) r'') g)) :
    ∀ g g', C.IsIso (C.comp (C.comp (C.tenM (C.one D.X) D.T)
      (C.tenM (C.one D.X) (C.tenM (C.comp q' q hq) (C.one D.X))) g)
      (C.tenM D.S (C.one D.X)) g') := by
  intro g g'
  let b := C.comp q' q hq
  let M := C.comp (C.comp (C.tenM (C.one D.X) D.T)
      (C.tenM (C.one D.X) (C.tenM b (C.one D.X))) g) (C.tenM D.S (C.one D.X)) g'
  let L := C.tenM (C.comp l p hlp) m
  let R := C.tenM m' (C.comp r' r'' hr)
  have bs : C.src b = D.Y := (C.src_comp _ _ _).trans qs'
  have bt : C.tgt b = D.Y := (C.tgt_comp _ _ _).trans qt
  have Ms : C.src M = D.X := by
    simp only [M, C.src_comp, C.src_tenM, C.src_one, D.src_T, C.ten_unit]
  have Mt : C.tgt M = D.X := by
    simp only [M, C.tgt_comp, C.tgt_tenM, C.tgt_one, D.tgt_S, C.unit_ten]
  have hL : C.tgt L = C.src M := by rw [Ms, C.tgt_tenM, C.tgt_comp, pt, mt, C.ten_unit]
  have hR : C.tgt M = C.src R := by rw [Mt, C.src_tenM, C.src_comp, rs', ms', C.unit_ten]
  have g₀ : C.tgt (C.tenM l (C.comp (C.comp m D.T h₁) (C.tenM q' r') h₂)) =
      C.src (C.tenM (C.comp (C.comp (C.tenM p q) D.S h₃) m' h₄) r'') := by
    rw [C.tgt_tenM, C.src_tenM, C.tgt_comp, C.src_comp, C.src_comp, C.tgt_tenM, C.src_tenM, hlp,
      hq, hr, C.ten_assoc]
  -- the first and the second face, with their outer isomorphisms split off
  have u₁ : C.tgt D.T = C.src (C.tenM q' r') := by rw [D.tgt_T, C.src_tenM, qs', rs']
  let TQ := C.comp D.T (C.tenM q' r') u₁
  let Q := C.tenM (C.tenM p q) (C.one (C.tgt r'))
  let S' := C.tenM D.S (C.one (C.tgt r'))
  have v₁ : C.tgt l = C.src (C.one (C.src p)) := by rw [C.src_one, hlp]
  have v₂ : C.tgt m = C.src TQ := by rw [C.src_comp, D.src_T, mt]
  have F₁ : C.tenM l (C.comp (C.comp m D.T h₁) (C.tenM q' r') h₂) =
      C.comp (C.tenM l m) (C.tenM (C.one (C.src p)) TQ)
        (by rw [C.tgt_tenM, C.src_tenM, v₁, v₂]) := by
    rw [← C.tenM_comp _ _ _ _ v₁ v₂, C.comp_one', C.assoc m D.T _ h₁ u₁]
  have w₁ : C.tgt Q = C.src S' := by
    rw [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, h₃]
  have w₂ : C.tgt S' = C.src (C.tenM m' r'') := by
    rw [C.tgt_tenM, C.src_tenM, C.tgt_one, D.tgt_S, ms', hr]
  have F₂ : C.tenM (C.comp (C.comp (C.tenM p q) D.S h₃) m' h₄) r'' =
      C.comp (C.comp Q S' w₁) (C.tenM m' r'') (by rw [C.tgt_comp, w₂]) := by
    have k₁ : C.tgt (C.one (C.tgt r')) = C.src (C.one (C.tgt r')) := by rw [C.tgt_one, C.src_one]
    refine Eq.trans ?_ (C.comp_congr ((congrArg (C.tenM _) (C.comp_one' k₁).symm).trans
      (C.tenM_comp (C.tenM p q) D.S (C.one (C.tgt r')) (C.one (C.tgt r')) h₃ k₁)) rfl
      (by rw [C.tgt_tenM, C.src_tenM, C.tgt_comp, C.tgt_one, D.tgt_S, ms', hr]))
    rw [← C.tenM_comp _ _ _ _ h₄ (by rw [C.tgt_one, hr]), C.one_comp']
  -- the middle
  let P₁ := C.tenM p (C.one (C.unit n))
  have x₁ : C.tgt P₁ = C.src M := by
    rw [Ms, C.tgt_tenM, C.tgt_one, pt, C.ten_unit]
  have x₂ : C.tgt (C.comp P₁ M x₁) = C.src r' := by rw [C.tgt_comp, Mt, rs']
  have y₁ : C.tgt (C.tenM (C.one (C.src p)) TQ) = C.src Q := by
    rw [C.tgt_tenM, C.src_tenM, C.src_tenM, C.tgt_one, C.tgt_comp, C.tgt_tenM, C.src_one, hq,
      C.ten_assoc]
  have core : C.comp (C.comp (C.tenM (C.one (C.src p)) TQ) Q y₁) S'
      (by rw [C.tgt_comp, w₁]) = C.comp (C.comp P₁ M x₁) r' x₂ := by
    have z₁ : C.tgt D.T = C.src (C.tenM b r') := by rw [D.tgt_T, C.src_tenM, bs, rs']
    have e₁ : C.comp (C.tenM (C.one (C.src p)) TQ) Q y₁ =
        C.tenM p (C.comp D.T (C.tenM b r') z₁) := by
      have a₁ : C.tgt (C.one (C.src p)) = C.src p := C.tgt_one _
      have a₂ : C.tgt TQ = C.src (C.tenM q (C.one (C.tgt r'))) := by
        rw [C.tgt_comp, C.tgt_tenM, C.src_tenM, C.src_one, hq]
      refine (C.comp_congr rfl (C.tenM_assoc _ _ _) _).trans ?_
      rw [← C.tenM_comp _ _ _ _ a₁ a₂, C.one_comp', C.assoc _ _ _ u₁ (by
        rw [C.tgt_tenM, C.src_tenM, C.src_one, hq]),
        C.comp_congr rfl (C.tenM_comp _ _ _ _ hq (C.src_one _).symm).symm]
      exact congrArg (C.tenM p) (C.comp_congr rfl
        (congrArg₂ C.tenM rfl (C.comp_one' _)) _)
    have z₂ : C.tgt D.T = C.src (C.tenM b (C.one D.X)) := by
      rw [D.tgt_T, C.src_tenM, C.src_one, bs]
    let U := C.tenM p (C.comp D.T (C.tenM b (C.one D.X)) z₂)
    have z₃ : C.tgt U = C.src (C.tenM D.S (C.one D.X)) := by
      rw [C.tgt_tenM, C.tgt_comp, C.tgt_tenM, C.src_tenM, C.src_one, C.tgt_one, D.src_S, pt, bt,
        C.ten_assoc]
    have e₂ : C.comp P₁ M x₁ = C.comp U (C.tenM D.S (C.one D.X)) z₃ := by
      refine (C.assoc _ _ _ (by
        rw [C.tgt_tenM, C.src_comp, C.src_tenM, C.src_one, C.tgt_one, pt, D.src_T]) _).symm.trans
        (C.comp_congr ?_ rfl _)
      rw [C.comp_congr rfl (C.tenM_comp (C.one D.X) (C.one D.X) D.T (C.tenM b (C.one D.X))
        (by rw [C.tgt_one, C.src_one]) z₂).symm, ← C.tenM_comp _ _ _ _
        (by rw [C.src_comp, C.src_one, pt]) (by rw [C.src_comp, C.tgt_one, D.src_T])]
      exact congrArg₂ C.tenM ((C.comp_congr rfl (C.one_comp' _) _).trans (C.comp_one' _))
        (C.one_comp' _)
    have z₄ : C.tgt (C.tenM D.S (C.one D.X)) = C.src r' := by
      rw [C.tgt_tenM, C.tgt_one, D.tgt_S, C.unit_ten, rs']
    let V := C.tenM (C.one (C.ten D.X D.Y)) r'
    have z₅ : C.tgt V = C.src S' := by
      rw [C.tgt_tenM, C.tgt_one, C.src_tenM, C.src_one, D.src_S]
    have e₃ : C.comp (C.tenM D.S (C.one D.X)) r' z₄ = C.comp V S' z₅ := by
      have k₁ : C.tgt (C.tenM D.S (C.one D.X)) = C.src (C.tenM (C.one (C.unit n)) r') := by
        rw [C.unit_tenM, z₄]
      refine (C.comp_congr rfl (C.unit_tenM r').symm _).trans ?_
      rw [← C.tenM_comp _ _ _ _ (by rw [D.tgt_S, C.src_one]) (by rw [C.tgt_one, rs']),
        C.comp_one', C.one_comp',
        ← C.tenM_comp _ _ _ _ (by rw [C.tgt_one, D.src_S]) (C.src_one _).symm, C.one_comp',
        C.comp_one']
    have z₆ : C.tgt U = C.src V := by
      rw [z₃, C.src_tenM, C.src_tenM, C.src_one, C.src_one, D.src_S, rs']
    have e₄ : C.comp U V z₆ = C.tenM p (C.comp D.T (C.tenM b r') z₁) := by
      have a₂ : C.tgt (C.comp D.T (C.tenM b (C.one D.X)) z₂) = C.src (C.tenM (C.one D.Y) r') := by
        rw [C.tgt_comp, C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, bt, rs']
      refine (C.comp_congr rfl (((congrArg₂ C.tenM (C.tenM_one _ _).symm rfl)).trans
        (C.tenM_assoc _ _ _)) _).trans ?_
      rw [← C.tenM_comp _ _ _ _ (by rw [pt, C.src_one]) a₂, C.comp_one', C.assoc _ _ _ z₂ (by
        rw [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, bt, rs']),
        C.comp_congr rfl (C.tenM_comp _ _ _ _ (by rw [bt, C.src_one])
          (by rw [C.tgt_one, rs'])).symm]
      exact congrArg (C.tenM p) (C.comp_congr rfl
        (congrArg₂ C.tenM (C.comp_one' _) (C.one_comp' _)) _)
    rw [C.comp_congr e₁ rfl, C.comp_congr e₂ rfl, C.assoc U _ r' z₃ z₄, C.comp_congr rfl e₃,
      ← C.assoc U V S' z₆ z₅, C.comp_congr e₄ rfl]
  have hMR : C.IsIso (C.comp (C.comp L M hL) R ((C.tgt_comp _ _ _).trans hR)) := by
    refine Eq.mp (congrArg C.IsIso ?_) (h g₀)
    rw [C.comp_congr F₁ F₂]
    have eL : L = C.comp (C.tenM l m) P₁
        (by rw [C.tgt_tenM, C.src_tenM, C.src_one, hlp, mt]) := by
      rw [← C.tenM_comp _ _ _ _ hlp (by rw [C.src_one, mt]), C.comp_one']
    have eR : R = C.comp r' (C.tenM m' r'')
        (by rw [C.src_tenM, ms', C.unit_ten, hr]) := by
      refine Eq.trans ?_ (C.comp_congr (C.unit_tenM r') rfl
        (by rw [C.tgt_tenM, C.src_tenM, C.tgt_one, ms', hr]))
      rw [← C.tenM_comp _ _ _ _ (by rw [C.tgt_one, ms']) hr, C.one_comp']
    rw [C.comp_congr (C.comp_congr eL rfl hL) eR]
    have a₁ : C.tgt (C.tenM l m) = C.src (C.tenM (C.one (C.src p)) TQ) := by
      rw [C.tgt_tenM, C.src_tenM, v₁, v₂]
    have a₂ : C.tgt (C.tenM l m) = C.src P₁ := by
      rw [C.tgt_tenM, C.src_tenM, C.src_one, hlp, mt]
    calc _ = C.comp (C.tenM l m) (C.comp (C.comp (C.comp (C.tenM (C.one (C.src p)) TQ) Q y₁) S'
          (by rw [C.tgt_comp, w₁])) (C.tenM m' r'') (by rw [C.tgt_comp, w₂]))
          (by rw [C.src_comp, C.src_comp, C.src_comp, a₁]) := by
            rw [C.assoc _ _ _ a₁ (by rw [C.src_comp, C.src_comp, y₁])]
            refine C.comp_congr rfl ?_ _
            rw [← C.assoc _ (C.comp Q S' w₁) _ (by rw [C.src_comp, y₁]) (by rw [C.tgt_comp, w₂])]
            exact C.comp_congr (C.assoc _ Q S' y₁ w₁).symm rfl _
      _ = C.comp (C.tenM l m) (C.comp (C.comp (C.comp P₁ M x₁) r' x₂) (C.tenM m' r'')
          (by rw [C.tgt_comp, C.src_tenM, ms', C.unit_ten, hr]))
          (by rw [C.src_comp, C.src_comp, C.src_comp, a₂]) :=
            C.comp_congr rfl (C.comp_congr core rfl _) _
      _ = _ := by
            have k₁ : C.tgt r' = C.src (C.tenM m' r'') := by
              rw [C.src_tenM, ms', C.unit_ten, hr]
            have k₂ : C.tgt (C.comp P₁ M x₁) = C.src (C.comp r' (C.tenM m' r'') k₁) := by
              rw [C.src_comp, x₂]
            exact (C.comp_congr rfl (C.assoc (C.comp P₁ M x₁) r' _ x₂ k₁) _).trans
              ((C.assoc _ _ _ (a₂.trans (C.src_comp P₁ M x₁).symm) k₂).symm.trans
                (C.comp_congr (C.assoc _ P₁ M a₂ x₁).symm rfl _))
  exact ((hl.comp hp hlp).tenM hm).of_comp_left
    ((hm'.tenM (hr'.comp hr'' hr)).of_comp_right hMR)

/-- Two faces with a cup and a cap up to isomorphisms leave one invertible arrow in the middle
of the second snake. -/
theorem isIso_middle' {l m p q q' r' m' r'' : C.Mor n} (hl : C.IsIso l) (hm : C.IsIso m)
    (hq₀ : C.IsIso q) (hq' : C.IsIso q') (hm' : C.IsIso m') (hr'' : C.IsIso r'')
    (hlq : C.tgt l = C.src q) (qt : C.tgt q = D.Y) (pt : C.tgt p = D.X)
    (hr : C.tgt r' = C.src p) (rs' : C.src r' = D.X) (qs' : C.src q' = D.Y)
    (hq : C.tgt q' = C.src r'') (mt : C.tgt m = C.unit n) (ms' : C.src m' = C.unit n)
    (h₁ : C.tgt m = C.src D.T) (h₂ : C.tgt (C.comp m D.T h₁) = C.src (C.tenM q' r'))
    (h₃ : C.tgt (C.tenM p q) = C.src D.S)
    (h₄ : C.tgt (C.comp (C.tenM p q) D.S h₃) = C.src m')
    (h : ∀ g, C.IsIso (C.comp (C.tenM (C.comp (C.comp m D.T h₁) (C.tenM q' r') h₂) l)
      (C.tenM r'' (C.comp (C.comp (C.tenM p q) D.S h₃) m' h₄)) g)) :
    ∀ g g', C.IsIso (C.comp (C.comp (C.tenM D.T (C.one D.Y))
      (C.tenM (C.tenM (C.one D.Y) (C.comp r' p hr)) (C.one D.Y)) g)
      (C.tenM (C.one D.Y) D.S) g') := by
  intro g g'
  let b := C.comp r' p hr
  let M := C.comp (C.comp (C.tenM D.T (C.one D.Y))
      (C.tenM (C.tenM (C.one D.Y) b) (C.one D.Y)) g) (C.tenM (C.one D.Y) D.S) g'
  let L := C.tenM m (C.comp l q hlq)
  let R := C.tenM (C.comp q' r'' hq) m'
  have bs : C.src b = D.X := (C.src_comp _ _ _).trans rs'
  have bt : C.tgt b = D.X := (C.tgt_comp _ _ _).trans pt
  have Ms : C.src M = D.Y := by
    simp only [M, C.src_comp, C.src_tenM, C.src_one, D.src_T, C.unit_ten]
  have Mt : C.tgt M = D.Y := by
    simp only [M, C.tgt_comp, C.tgt_tenM, C.tgt_one, D.tgt_S, C.ten_unit]
  have hL : C.tgt L = C.src M := by rw [Ms, C.tgt_tenM, C.tgt_comp, qt, mt, C.unit_ten]
  have hR : C.tgt M = C.src R := by rw [Mt, C.src_tenM, C.src_comp, qs', ms', C.ten_unit]
  have g₀ : C.tgt (C.tenM (C.comp (C.comp m D.T h₁) (C.tenM q' r') h₂) l) =
      C.src (C.tenM r'' (C.comp (C.comp (C.tenM p q) D.S h₃) m' h₄)) := by
    rw [C.tgt_tenM, C.src_tenM, C.tgt_comp, C.src_comp, C.src_comp, C.tgt_tenM, C.src_tenM, hlq,
      hr, hq, C.ten_assoc]
  -- the first and the second face, with their outer isomorphisms split off
  have u₁ : C.tgt D.T = C.src (C.tenM q' r') := by rw [D.tgt_T, C.src_tenM, qs', rs']
  let TQ := C.comp D.T (C.tenM q' r') u₁
  let Q := C.tenM (C.one (C.tgt q')) (C.tenM p q)
  let S' := C.tenM (C.one (C.tgt q')) D.S
  have v₁ : C.tgt l = C.src (C.one (C.src q)) := by rw [C.src_one, hlq]
  have v₂ : C.tgt m = C.src TQ := by rw [C.src_comp, D.src_T, mt]
  have F₁ : C.tenM (C.comp (C.comp m D.T h₁) (C.tenM q' r') h₂) l =
      C.comp (C.tenM m l) (C.tenM TQ (C.one (C.src q)))
        (by rw [C.tgt_tenM, C.src_tenM, v₁, v₂]) := by
    rw [← C.tenM_comp _ _ _ _ v₂ v₁, C.comp_one', C.assoc m D.T _ h₁ u₁]
  have w₁ : C.tgt Q = C.src S' := by
    rw [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, h₃]
  have w₂ : C.tgt S' = C.src (C.tenM r'' m') := by
    rw [C.tgt_tenM, C.src_tenM, C.tgt_one, D.tgt_S, ms', hq]
  have F₂ : C.tenM r'' (C.comp (C.comp (C.tenM p q) D.S h₃) m' h₄) =
      C.comp (C.comp Q S' w₁) (C.tenM r'' m') (by rw [C.tgt_comp, w₂]) := by
    have k₁ : C.tgt (C.one (C.tgt q')) = C.src (C.one (C.tgt q')) := by rw [C.tgt_one, C.src_one]
    refine Eq.trans ?_ (C.comp_congr ((congrArg (C.tenM · _) (C.comp_one' k₁).symm).trans
      (C.tenM_comp (C.one (C.tgt q')) (C.one (C.tgt q')) (C.tenM p q) D.S k₁ h₃)) rfl
      (by rw [C.tgt_tenM, C.src_tenM, C.tgt_comp, C.tgt_one, D.tgt_S, ms', hq]))
    rw [← C.tenM_comp _ _ _ _ (by rw [C.tgt_one, hq]) h₄, C.one_comp']
  -- the middle
  let P₁ := C.tenM (C.one (C.unit n)) q
  have x₁ : C.tgt P₁ = C.src M := by
    rw [Ms, C.tgt_tenM, C.tgt_one, qt, C.unit_ten]
  have x₂ : C.tgt (C.comp P₁ M x₁) = C.src q' := by rw [C.tgt_comp, Mt, qs']
  have y₁ : C.tgt (C.tenM TQ (C.one (C.src q))) = C.src Q := by
    rw [C.tgt_tenM, C.src_tenM, C.src_tenM, C.tgt_one, C.tgt_comp, C.tgt_tenM, C.src_one, hr,
      C.ten_assoc]
  have core : C.comp (C.comp (C.tenM TQ (C.one (C.src q))) Q y₁) S'
      (by rw [C.tgt_comp, w₁]) = C.comp (C.comp P₁ M x₁) q' x₂ := by
    have z₁ : C.tgt D.T = C.src (C.tenM q' b) := by rw [D.tgt_T, C.src_tenM, bs, qs']
    have e₁ : C.comp (C.tenM TQ (C.one (C.src q))) Q y₁ =
        C.tenM (C.comp D.T (C.tenM q' b) z₁) q := by
      have a₁ : C.tgt (C.one (C.src q)) = C.src q := C.tgt_one _
      have a₂ : C.tgt TQ = C.src (C.tenM (C.one (C.tgt q')) p) := by
        rw [C.tgt_comp, C.tgt_tenM, C.src_tenM, C.src_one, hr]
      refine (C.comp_congr rfl (C.tenM_assoc _ _ _).symm _).trans ?_
      rw [← C.tenM_comp _ _ _ _ a₂ a₁, C.one_comp', C.assoc _ _ _ u₁ (by
        rw [C.tgt_tenM, C.src_tenM, C.src_one, hr]),
        C.comp_congr rfl (C.tenM_comp _ _ _ _ (C.src_one _).symm hr).symm]
      exact congrArg (C.tenM · q) (C.comp_congr rfl
        (congrArg₂ C.tenM (C.comp_one' _) rfl) _)
    have z₂ : C.tgt D.T = C.src (C.tenM (C.one D.Y) b) := by
      rw [D.tgt_T, C.src_tenM, C.src_one, bs]
    let U := C.tenM (C.comp D.T (C.tenM (C.one D.Y) b) z₂) q
    have z₃ : C.tgt U = C.src (C.tenM (C.one D.Y) D.S) := by
      rw [C.tgt_tenM, C.tgt_comp, C.tgt_tenM, C.src_tenM, C.src_one, C.tgt_one, D.src_S, qt, bt,
        C.ten_assoc]
    have e₂ : C.comp P₁ M x₁ = C.comp U (C.tenM (C.one D.Y) D.S) z₃ := by
      refine (C.assoc _ _ _ (by
        rw [C.tgt_tenM, C.src_comp, C.src_tenM, C.src_one, C.tgt_one, qt, D.src_T]) _).symm.trans
        (C.comp_congr ?_ rfl _)
      rw [C.comp_congr rfl (C.tenM_comp D.T (C.tenM (C.one D.Y) b) (C.one D.Y) (C.one D.Y)
        z₂ (by rw [C.tgt_one, C.src_one])).symm, ← C.tenM_comp _ _ _ _
        (by rw [C.src_comp, C.tgt_one, D.src_T]) (by rw [C.src_comp, C.src_one, qt])]
      exact congrArg₂ C.tenM (C.one_comp' _)
        ((C.comp_congr rfl (C.one_comp' _) _).trans (C.comp_one' _))
    have z₄ : C.tgt (C.tenM (C.one D.Y) D.S) = C.src q' := by
      rw [C.tgt_tenM, C.tgt_one, D.tgt_S, C.ten_unit, qs']
    let V := C.tenM q' (C.one (C.ten D.X D.Y))
    have z₅ : C.tgt V = C.src S' := by
      rw [C.tgt_tenM, C.tgt_one, C.src_tenM, C.src_one, D.src_S]
    have e₃ : C.comp (C.tenM (C.one D.Y) D.S) q' z₄ = C.comp V S' z₅ := by
      refine (C.comp_congr rfl (C.tenM_unit q').symm _).trans ?_
      rw [← C.tenM_comp _ _ _ _ (by rw [C.tgt_one, qs']) (by rw [D.tgt_S, C.src_one]),
        C.comp_one', C.one_comp',
        ← C.tenM_comp _ _ _ _ (C.src_one _).symm (by rw [C.tgt_one, D.src_S]), C.one_comp',
        C.comp_one']
    have z₆ : C.tgt U = C.src V := by
      rw [z₃, C.src_tenM, C.src_tenM, C.src_one, C.src_one, D.src_S, qs']
    have e₄ : C.comp U V z₆ = C.tenM (C.comp D.T (C.tenM q' b) z₁) q := by
      have a₂ : C.tgt (C.comp D.T (C.tenM (C.one D.Y) b) z₂) = C.src (C.tenM q' (C.one D.X)) := by
        rw [C.tgt_comp, C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, bt, qs']
      refine (C.comp_congr rfl (((congrArg₂ C.tenM rfl (C.tenM_one _ _).symm)).trans
        (C.tenM_assoc _ _ _).symm) _).trans ?_
      rw [← C.tenM_comp _ _ _ _ a₂ (by rw [qt, C.src_one]), C.comp_one', C.assoc _ _ _ z₂ (by
        rw [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, bt, qs']),
        C.comp_congr rfl (C.tenM_comp _ _ _ _ (by rw [C.tgt_one, qs'])
          (by rw [bt, C.src_one])).symm]
      exact congrArg (C.tenM · q) (C.comp_congr rfl
        (congrArg₂ C.tenM (C.one_comp' _) (C.comp_one' _)) _)
    rw [C.comp_congr e₁ rfl, C.comp_congr e₂ rfl, C.assoc U _ q' z₃ z₄, C.comp_congr rfl e₃,
      ← C.assoc U V S' z₆ z₅, C.comp_congr e₄ rfl]
  have hMR : C.IsIso (C.comp (C.comp L M hL) R ((C.tgt_comp _ _ _).trans hR)) := by
    refine Eq.mp (congrArg C.IsIso ?_) (h g₀)
    rw [C.comp_congr F₁ F₂]
    have eL : L = C.comp (C.tenM m l) P₁
        (by rw [C.tgt_tenM, C.src_tenM, C.src_one, hlq, mt]) := by
      rw [← C.tenM_comp _ _ _ _ (by rw [C.src_one, mt]) hlq, C.comp_one']
    have eR : R = C.comp q' (C.tenM r'' m')
        (by rw [C.src_tenM, ms', C.ten_unit, hq]) := by
      refine Eq.trans ?_ (C.comp_congr (C.tenM_unit q') rfl
        (by rw [C.tgt_tenM, C.src_tenM, C.tgt_one, ms', hq]))
      rw [← C.tenM_comp _ _ _ _ hq (by rw [C.tgt_one, ms']), C.one_comp']
    rw [C.comp_congr (C.comp_congr eL rfl hL) eR]
    have a₁ : C.tgt (C.tenM m l) = C.src (C.tenM TQ (C.one (C.src q))) := by
      rw [C.tgt_tenM, C.src_tenM, v₁, v₂]
    have a₂ : C.tgt (C.tenM m l) = C.src P₁ := by
      rw [C.tgt_tenM, C.src_tenM, C.src_one, hlq, mt]
    calc _ = C.comp (C.tenM m l) (C.comp (C.comp (C.comp (C.tenM TQ (C.one (C.src q))) Q y₁) S'
          (by rw [C.tgt_comp, w₁])) (C.tenM r'' m') (by rw [C.tgt_comp, w₂]))
          (by rw [C.src_comp, C.src_comp, C.src_comp, a₁]) := by
            rw [C.assoc _ _ _ a₁ (by rw [C.src_comp, C.src_comp, y₁])]
            refine C.comp_congr rfl ?_ _
            rw [← C.assoc _ (C.comp Q S' w₁) _ (by rw [C.src_comp, y₁]) (by rw [C.tgt_comp, w₂])]
            exact C.comp_congr (C.assoc _ Q S' y₁ w₁).symm rfl _
      _ = C.comp (C.tenM m l) (C.comp (C.comp (C.comp P₁ M x₁) q' x₂) (C.tenM r'' m')
          (by rw [C.tgt_comp, C.src_tenM, ms', C.ten_unit, hq]))
          (by rw [C.src_comp, C.src_comp, C.src_comp, a₂]) :=
            C.comp_congr rfl (C.comp_congr core rfl _) _
      _ = _ := by
            have k₁ : C.tgt q' = C.src (C.tenM r'' m') := by
              rw [C.src_tenM, ms', C.ten_unit, hq]
            have k₂ : C.tgt (C.comp P₁ M x₁) = C.src (C.comp q' (C.tenM r'' m') k₁) := by
              rw [C.src_comp, x₂]
            exact (C.comp_congr rfl (C.assoc (C.comp P₁ M x₁) q' _ x₂ k₁) _).trans
              ((C.assoc _ _ _ (a₂.trans (C.src_comp P₁ M x₁).symm) k₂).symm.trans
                (C.comp_congr (C.assoc _ P₁ M a₂ x₁).symm rfl _))
  exact (hm.tenM (hl.comp hq₀ hlq)).of_comp_left
    (((hq'.comp hr'' hq).tenM hm').of_comp_right hMR)

end HigherCat.PointedMorita.SquareData.Pairing
