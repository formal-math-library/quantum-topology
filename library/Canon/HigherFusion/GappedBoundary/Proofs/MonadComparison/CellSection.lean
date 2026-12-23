import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CellAlgebra
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CellShapes

/-!
# A section over the cells of the monad

Let a presheaf over the cells of the walking right module have the product property and let `a`
lie over the action step. If whiskering by the module and composing with `a` is a bijection from
the elements over the monad's steps to one letter to those over the module's steps to none, the
presheaf has a section over the cells of the monad.

## Main results

* `HigherFusion.exists_section_monadCells₂`
-/

noncomputable section

open CategoryTheory Simplicial Opposite

namespace HigherFusion

namespace CellElements

open Canon (MultiSimplex)

variable {D : (MultiSimplex 2)ᵒᵖ ⥤ Type} {p : D ⟶ rightModuleCells₂}

/-- The fibre sizes of a face are those of the segment and rows. -/
theorem fibreSizes_face {a b : ℕ} (y : D.obj (op (biIndex a b))) (i j : Fin (a + 1)) (hij : i ≤ j)
    (r s : Fin (b + 1)) (hrs : r ≤ s) :
    (gridOf (p.app _ (face y i j hij r s hrs))).fibreSizes 0 1 (Fin.zero_le _) 0 1
        (Fin.zero_le _) = (gridOf (p.app _ y)).fibreSizes i j hij r s hrs := by
  rw [gridOf_face]
  rfl

variable (hp : IsProductOverSteps p)

include hp

/-- Whiskering by the module and composing with `a`, as composites. -/
theorem isWhiskerComp_iff {a c d : D.obj (op (biIndex 1 1))} {n : ℕ} (ha : Shaped p a 2 1 0)
    (hc : Shaped p c 1 n 1) :
    IsWhiskerComp a c d ↔ d = vcomp (hcomp c (idModule hp 0)) a := by
  constructor
  · rintro ⟨x, y, rfl, he, hxy, rfl, rfl⟩
    let e : D.obj (op (biIndex 1 1)) := face x 1 2 (by decide) 0 1 (Fin.zero_le _)
    have he' : IsIdentityStep e := he
    obtain ⟨_, -, -, hl⟩ := exists_row_of_isIdentityStep (p := p) he'
    have top : face x 0 2 (Fin.zero_le _) 0 1 (Fin.zero_le _) =
        face y 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _) := hxy.symm
    have ha' : Shaped p (face y 0 1 (Fin.zero_le _) 1 2 (by decide)) 2 1 0 := ha
    have hc' : Shaped p (face x 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _)) 1 n 1 := hc
    have o₁ := congrArg (fun z => (gridOf (p.app _ z)).obj 1) top
    simp only [face_obj_one] at o₁
    have l₁ := congrArg (fun z => stepLen (gridOf (p.app _ z)) 1) top
    simp only [face_len_one] at l₁
    have a₁ := ha'.obj_one
    have a₀ := ha'.len_zero
    have c₁ := hc'.obj_one
    have c₀ := hc'.len_one
    simp only [face_obj_one, face_len_zero, face_len_one, if_true,
      show ((1 : Fin 3) = 2) = False by decide, if_false, Nat.add_zero] at a₁ a₀ c₁ c₀
    have hx := (gridOf (p.app _ x)).len_add 1 0 1 2
      (Fin.zero_le _) (by decide)
    have hlen : stepLen (gridOf (p.app _ e)) 1 = 1 := by
      rw [face_len_one]
      omega
    have hs : Shaped p e 2 0 0 := shaped_mk ((face_obj_zero _ _ _ _ _ _ _ _).trans c₁)
      ((face_obj_one _ _ _ _ _ _ _ _).trans (o₁.trans a₁)) ((hl 0).trans ((hl 1).symm.trans hlen))
      hlen
    rw [← eq_of_isIdentityStep hp he' (isIdentityStep_idModule hp 0) hs (shaped_idModule hp 0)]
    refine Eq.trans ?_ (congrArg (fun z => vcomp z (face y 0 1 (Fin.zero_le _) 1 2 (by decide)))
      (top.symm.trans (hcomp_face hp x 0 1 2 (Fin.zero_le _) (by decide) 0 1
        (Fin.zero_le _)).symm))
    exact (vcomp_face hp y 0 1 (Fin.zero_le _) 0 1 2 (Fin.zero_le _) (by decide)).symm
  · rintro rfl
    obtain ⟨x, hx₀, hx₁⟩ := exists_hcomp hp hc (shaped_idModule hp 0)
    have hh : hcomp c (idModule hp 0) = face x 0 2 (Fin.zero_le _) 0 1 (Fin.zero_le _) := by
      rw [← hx₀, ← hx₁, hcomp_face hp]
    obtain ⟨y, hy₀, hy₁⟩ := exists_vcomp hp (hc.hcomp hp (shaped_idModule hp 0)) ha
    have he := isIdentityStep_idModule hp 0
    rw [← hx₁] at he
    refine ⟨x, y, hx₀, he, hy₀.trans hh, hy₁, ?_⟩
    exact (vcomp_face hp y 0 1 (Fin.zero_le _) 0 1 2 (Fin.zero_le _) (by decide)).symm.trans
      (by rw [hy₀, hy₁])

variable {a : D.obj (op (biIndex 1 1))} (ha : Shaped p a 2 1 0)
  {c : ℕ → D.obj (op (biIndex 1 1))} (hc : ∀ n, Shaped p (c n) 1 n 1)
  (hca : ∀ n, vcomp (hcomp (c n) (idModule hp 0)) a = actionPower hp a n)
  (hinj : ∀ n x, Shaped p x 1 n 1 →
    vcomp (hcomp x (idModule hp 0)) a = actionPower hp a n → x = c n)

include hc

/-- The fibre sizes of a product are its list. -/
theorem fibreSizes_product (L : List ℕ) :
    (gridOf (p.app _ (product hp c L))).fibreSizes 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _) =
      L := by
  induction L with
  | nil =>
    refine List.eq_nil_of_length_eq_zero ((MonadModulesCell.length_fibreSizes _ _ _).trans ?_)
    exact (shaped_product hp hc []).len_one
  | cons k L ih =>
    obtain ⟨w, hw₀, hw₁⟩ := exists_hcomp hp (hc k) (shaped_product hp hc L)
    have hk : (gridOf (p.app _ (c k))).fibreSizes 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _) =
        [k] := by
      obtain ⟨m, hm⟩ := List.length_eq_one_iff.1
        ((MonadModulesCell.length_fibreSizes _ (Fin.zero_le _) (Fin.zero_le _)).trans
          (hc k).len_one)
      have hs := (gridOf (p.app _ (c k))).sum_fibreSizes (i := 0) (j := 1) (Fin.zero_le _)
        (r := 0) (s := 1) (Fin.zero_le _)
      rw [hm, List.sum_singleton] at hs
      rw [hm, hs.trans (hc k).len_zero]
      rfl
    rw [← hw₀, fibreSizes_face] at hk
    rw [← hw₁, fibreSizes_face] at ih
    rw [product, ← hw₀, ← hw₁, hcomp_face hp, fibreSizes_face,
      MonadModulesCell.fibreSizes_append _ (Fin.zero_le _) (by decide : (1 : Fin 3) ≤ 2), hk, ih]
    rfl

/-- The product of the fibre sizes of a step of the monad lies over it. -/
theorem app_product_fibreSizes (v : rightModuleCells₂.obj (op (biIndex 1 1)))
    (hv : ∀ k, (gridOf v).obj k = 1) :
    p.app _ (product hp c ((gridOf v).fibreSizes 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _))) =
      v := by
  let L := (gridOf v).fibreSizes 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _)
  have h := shaped_product hp hc L
  refine Subtype.ext (MonadModulesCell.eq_of_fibreSizes (funext fun k => ?_) (fun r => ?_)
    (fibreSizes_product hp hc L))
  · fin_cases k
    exacts [h.obj_zero.trans (hv 0).symm, h.obj_one.trans (hv 1).symm]
  · fin_cases r
    · exact h.len_zero.trans (MonadModulesCell.sum_fibreSizes _ _ _)
    · exact h.len_one.trans (MonadModulesCell.length_fibreSizes _ _ _)

include ha hca hinj

/-- **An element whose steps are products has products as all its faces.** -/
theorem face_eq_product {k l : ℕ} (y : D.obj (op (biIndex k l)))
    (hobj : ∀ i, (gridOf (p.app _ y)).obj i = 1)
    (hstep : ∀ (i : Fin k) (r : Fin l), D.map (stepAt (K := biIndex k l) i r).op y =
      product hp c ((gridOf (p.app _ y)).fibreSizes i.castSucc i.succ (Fin.castSucc_le_succ i)
        r.castSucc r.succ (Fin.castSucc_le_succ r)))
    (i j : Fin (k + 1)) (hij : i ≤ j) (r s : Fin (l + 1)) (hrs : r ≤ s) :
    face y i j hij r s hrs =
      product hp c ((gridOf (p.app _ y)).fibreSizes i j hij r s hrs) := by
  let P := fun i j hij r s hrs => face y i j hij r s hrs =
    product hp c ((gridOf (p.app _ y)).fibreSizes i j hij r s hrs)
  have one : ∀ i j hij (r : Fin l), P i j hij r.castSucc r.succ (Fin.castSucc_le_succ r) := by
    intro i j hij r
    induction j using Fin.induction with
    | zero =>
      obtain rfl : i = 0 := le_antisymm hij (Fin.zero_le _)
      change face y 0 0 le_rfl _ _ _ = _
      rw [MonadModulesCell.fibreSizes_refl]
      exact face_segments_refl hp (hobj _) _ _ _ (isIdentityStep_idMonad hp 0)
        (shaped_idMonad hp 0)
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · change face y _ _ le_rfl _ _ _ = _
        rw [MonadModulesCell.fibreSizes_refl]
        exact face_segments_refl hp (hobj _) _ _ _ (isIdentityStep_idMonad hp 0)
          (shaped_idMonad hp 0)
      · have hi : i ≤ j.castSucc := Fin.le_castSucc_iff.2 hlt
        change face y i j.succ _ _ _ _ = _
        rw [MonadModulesCell.fibreSizes_append _ hi (Fin.castSucc_le_succ j), product_append hp hc,
          ← hcomp_face hp y i j.castSucc j.succ hi (Fin.castSucc_le_succ j), ih hi]
        exact congrArg _ (hstep j r)
  have self : ∀ r, P i j hij r r le_rfl := fun r => by
    change face y i j hij r r le_rfl = _
    rw [MonadModulesCell.fibreSizes_self, product_replicate_one hp hinj]
    refine eq_of_isIdentityStep hp (isIdentityStep_face _ _ _ _ _) (isIdentityStep_idMonad hp _)
      (shaped_mk ?_ ?_ ?_ ?_) (shaped_idMonad hp _)
    · exact (face_obj_zero _ _ _ _ _ _ _ _).trans (hobj i)
    · exact (face_obj_one _ _ _ _ _ _ _ _).trans (hobj j)
    · exact face_len_zero _ _ _ _ _ _ _ _
    · exact face_len_one _ _ _ _ _ _ _ _
  change P i j hij r s hrs
  induction s using Fin.induction with
  | zero =>
    obtain rfl : r = 0 := le_antisymm hrs (Fin.zero_le _)
    exact self 0
  | succ s ih =>
    rcases eq_or_lt_of_le hrs with rfl | hlt
    · exact self _
    · have hr : r ≤ s.castSucc := Fin.le_castSucc_iff.2 hlt
      obtain ⟨L, h₁, h₂, h₃⟩ := (gridOf (p.app _ y)).exists_fibreSizes_groups hij hr
        (Fin.castSucc_le_succ s)
      change face y i j hij r s.succ _ = _
      rw [← vcomp_face hp y i j hij r s.castSucc s.succ hr (Fin.castSucc_le_succ s), ih hr,
        one i j hij s, ← h₁, ← h₂, ← h₃, product_flatten_vcomp hp ha hc hca hinj]

end CellElements

open CellElements

/-- **A section over the cells of the monad.** With the product property, an element over the
action step after which whiskering by the module is bijective on the elements over the monad's
steps to one letter gives a section over the monad's cells. -/
theorem exists_section_monadCells₂ {D : (Canon.MultiSimplex 2)ᵒᵖ ⥤ Type}
    (p : D ⟶ rightModuleCells₂) (hp : IsProductOverSteps p)
    (a : D.obj (op (biIndex 1 1))) (ha : HasShape (p.app _ a) 2 1 0)
    (hbij : ∀ (n : ℕ) (d : D.obj (op (biIndex 1 1))), HasShape (p.app _ d) 2 n 0 →
      ∃! c : D.obj (op (biIndex 1 1)), HasShape (p.app _ c) 1 n 1 ∧ IsWhiskerComp a c d) :
    ∃ s : monadCells₂ ⟶ D, s ≫ p = monadCells₂Incl := by
  have sa : Shaped p a 2 1 0 := ha
  choose c hcs hcu using fun n => hbij n _ (shaped_actionPower hp sa n)
  have hc : ∀ n, Shaped p (c n) 1 n 1 := fun n => (hcs n).1
  have hca : ∀ n, vcomp (hcomp (c n) (idModule hp 0)) a = actionPower hp a n := fun n =>
    ((isWhiskerComp_iff hp sa (hc n)).1 (hcs n).2).symm
  have hinj : ∀ n x, Shaped p x 1 n 1 →
      vcomp (hcomp x (idModule hp 0)) a = actionPower hp a n → x = c n := fun n x hx e =>
    hcu n x ⟨hx, (isWhiskerComp_iff hp sa hx).2 e.symm⟩
  let st := fun (K : Canon.MultiSimplex 2) (w : monadCells₂.obj (op K)) (i : Fin (K 0).len)
      (r : Fin (K 1).len) => product hp c (w.1.fibreSizes i.castSucc i.succ
    (Fin.castSucc_le_succ i) r.castSucc r.succ (Fin.castSucc_le_succ r))
  have hst : ∀ K w i r, p.app _ (st K w i r) =
      rightModuleCells₂.map (stepAt i r).op (monadCells₂Incl.app _ w) := fun K w i r =>
    app_product_fibreSizes hp hc (rightModuleCells₂.map (stepAt i r).op (monadCells₂Incl.app _ w))
      fun _ => w.2 _
  choose σ hσ using fun K w =>
    (hp K (monadCells₂Incl.app _ w) (st K w) (hst K w)).exists
  have hu : ∀ K w y, p.app _ y = monadCells₂Incl.app _ w →
      (∀ i r, D.map (stepAt i r).op y = st K w i r) → y = σ K w := fun K w y h h' =>
    (hp K (monadCells₂Incl.app _ w) (st K w) (hst K w)).unique ⟨h, h'⟩ (hσ K w)
  refine ⟨{ app := fun K => ↾fun w => σ K.unop w, naturality := fun K K' f => ?_ },
    NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun w => (hσ K.unop w).1)⟩
  refine ConcreteCategory.hom_ext _ _ fun w => ?_
  obtain ⟨K⟩ := K
  obtain ⟨K'⟩ := K'
  obtain ⟨k, l, rfl⟩ : ∃ k l, K = biIndex k l := ⟨(K 0).len, (K 1).len, funext fun i => by
    fin_cases i <;> rfl⟩
  refine (hu K' (monadCells₂.map f w) (D.map f (σ _ w)) ?_ fun i r => ?_).symm
  · exact (ConcreteCategory.congr_hom (p.naturality f) (σ _ w)).trans
      ((congrArg (rightModuleCells₂.map f) (hσ _ w).1).trans
        (ConcreteCategory.congr_hom (monadCells₂Incl.naturality f) w).symm)
  · have hy := (hσ _ w).1
    have hall := face_eq_product hp sa hc hca hinj (σ (biIndex k l) w)
      (fun i => by rw [hy]; exact w.2 i) (fun i r => by rw [hy]; exact (hσ _ w).2 i r)
      ((f.unop 0).toOrderHom i.castSucc) ((f.unop 0).toOrderHom i.succ)
      ((f.unop 0).toOrderHom.monotone (Fin.castSucc_le_succ i))
      ((f.unop 1).toOrderHom r.castSucc) ((f.unop 1).toOrderHom r.succ)
      ((f.unop 1).toOrderHom.monotone (Fin.castSucc_le_succ r))
    rw [hy] at hall
    refine Eq.trans ?_ hall
    refine ((ConcreteCategory.congr_hom (D.map_comp _ _) (σ _ w)).symm).trans ?_
    refine congrArg (fun g => D.map (Quiver.Hom.op g) (σ _ w)) (funext fun m => ?_)
    fin_cases m <;> exact SimplexCategory.Hom.ext_one_left _ _

end HigherFusion
