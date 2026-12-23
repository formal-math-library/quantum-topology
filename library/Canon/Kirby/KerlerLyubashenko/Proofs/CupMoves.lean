/-
A minimum turned round, and two neighbouring minima on one loop.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.Exchange
import Canon.Kirby.KerlerLyubashenko.Proofs.Reversed
import Canon.Lyubashenko.Proofs.Contraction.CupFlip
import Canon.Lyubashenko.Proofs.Contraction.ClosingSwap
import Canon.Lyubashenko.Proofs.Contraction.ReversalLines

/-!
# Minima turned round

A strand that points down in the colour `X` is one that points up in the dual colour, so an arc
closed by an element fixed by the reversals is closed alike from either side.  Hence a minimum may
be turned round by a curl and a crossing.  Of two neighbouring minima on one nested loop either
may close it.

## Main results

* `Kirby.KL.exists_lift_reverse`: closing from either side.
* `Kirby.KL.sim_cup_flip`: a minimum turned round.
* `Kirby.KL.eqv_loop_adjacent`: neighbouring minima on one loop commute.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

/-- A curl and a crossing that turn the minimum below them round. -/
def flipOps (k : ℕ) : List Op := [.cup (k + 1), .cross k true, .cap (k + 1), .cross k true]

/-- The pairing below the curl and the crossing. -/
def flipMate (k : ℕ) (m : ℕ → ℕ) : ℕ → ℕ :=
  (Op.cup (k + 1)).mate ((Op.cross k true).mate ((Op.cap (k + 1)).mate
    ((Op.cross k true).mate m)))

theorem pairing_flipMate {n k : ℕ} {m : ℕ → ℕ} (hk : k + 1 < n) (hm : Pairing n m) :
    Pairing n (flipMate k m) :=
  (((hm.opMate (x := .cross k true) hk).opMate (x := .cap (k + 1))
    (show k + 1 ≤ n by omega)).opMate (x := .cross k true) (show k + 1 < n + 2 by omega)).opMate
      (x := .cup (k + 1)) (show k + 1 + 1 < n + 2 by omega)

/-- The lines below the curl and the crossing. -/
theorem fit_flip {κ : Type u} {n : ℕ} {m : ℕ → ℕ} (hm : Pairing n m)
    {l r : List (TangleEnd κ)} {a b : TangleEnd κ} (hk : l.length + 1 < n)
    (hT : Fit n m (l ++ b :: a :: r)) :
    Fit n (flipMate l.length m) (l ++ a :: b :: r) ∧
      Fit (n + 2) ((Op.cross l.length true).mate ((Op.cap (l.length + 1)).mate
        ((Op.cross l.length true).mate m))) (l ++ a :: a :: a.flip :: b :: r) := by
  have h₁ : Fit n ((Op.cross l.length true).mate m) (l ++ ([a, b] ++ r)) :=
    Op.fit_below (x := .cross l.length true) hk hm rfl ⟨a, b, rfl, rfl⟩ hT
  have hm₁ := hm.opMate (x := .cross l.length true) hk
  have hc : (Op.cap (l.length + 1)).Ok n := show l.length + 1 ≤ n by omega
  have h₂ : Fit (n + 2) ((Op.cap (l.length + 1)).mate ((Op.cross l.length true).mate m))
      ((l ++ [a]) ++ ([a, a.flip] ++ b :: r)) :=
    Op.fit_below (x := .cap (l.length + 1)) hc hm₁ (by simp [Op.pos]) ⟨rfl, a, rfl⟩
      (by simpa using h₁)
  have hm₂ := hm₁.opMate hc
  have hx : (Op.cross l.length true).Ok (n + 2) := show l.length + 1 < n + 2 by omega
  have h₃ : Fit (n + 2) ((Op.cross l.length true).mate ((Op.cap (l.length + 1)).mate
      ((Op.cross l.length true).mate m))) (l ++ ([a, a] ++ a.flip :: b :: r)) :=
    Op.fit_below hx hm₂ rfl ⟨a, a, rfl, rfl⟩ (by simpa using h₂)
  have h₄ : Fit n (flipMate l.length m) ((l ++ [a]) ++ ([] ++ b :: r)) :=
    Op.fit_below (x := .cup (l.length + 1)) (show l.length + 1 + 1 < n + 2 by omega)
      (hm₂.opMate hx) (by simp [Op.pos]) ⟨rfl, a, rfl⟩ (by simpa using h₃)
  exact ⟨by simpa using h₄, by simpa using h₃⟩

/-- The minimum of the curl continues its strand. -/
theorem flip_not_closes {n k : ℕ} {m : ℕ → ℕ} (hk : k + 1 < n) (hm : Pairing n m) :
    ¬ (Op.cup (k + 1)).Closes ((Op.cross k true).mate ((Op.cap (k + 1)).mate
      ((Op.cross k true).mate m))) := by
  have hne := (hm.crossM hk).ne k (by omega)
  simp only [Op.Closes, Op.mate, crossM, capM, ins2, del2, Equiv.swap_apply_def] at hne ⊢
  grind

/-- The curl and the crossing pair the ends as the crossing does. -/
theorem flipMate_eq {n k : ℕ} {m : ℕ → ℕ} (hk : k + 1 < n) (hm : Pairing n m) :
    ∀ z < n, flipMate k m z = crossM k m z := fun z hz =>
  (Pairing.ext_fit (hm.crossM hk) (pairing_flipMate hk hm) (fun L hL => by
    obtain ⟨l, s, t, r, rfl, hl, ⟨a, b, rfl, rfl⟩, hT⟩ :=
      Op.fit_above (0, true) (x := .cross k true) hk hm hL
    obtain rfl : l.length = k := hl
    exact (fit_flip hm hk hT).1) z hz).symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- The coevaluations for the two directions differ by the twisted braiding, either way round. -/
theorem evalEq_cup_round : ∀ a : TangleEnd C,
    Same [⟨[], .cup a, []⟩]
      [⟨[], .cup a.flip, []⟩, arrowS [] [a] (a := a.flip) (b := a.flip)
        (twist (endObject id a.flip)).hom, ⟨[], .crossing a.flip a true, []⟩]
  | (c, false) => evalEq_cup_turn c
  | (c, true) => by
    refine ⟨[], [(c, true), (c, false)], ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    change 𝟙 (endsObject id []) ≫ Slice.eval id boxMap ⟨[], .cup (c, true), []⟩ ≫
        𝟙 (endsObject id [(c, true), (c, false)]) =
      𝟙 (endsObject id []) ≫ Slice.eval id boxMap ⟨[], .cup (c, false), []⟩ ≫
        𝟙 (endsObject id [(c, false), (c, true)]) ≫
          Slice.eval id boxMap (arrowS [] [(c, true)] (a := (c, false)) (b := (c, false))
            (twist (cᘁ : C)).hom) ≫ 𝟙 (endsObject id [(c, false), (c, true)]) ≫
          Slice.eval id boxMap ⟨[], .crossing (c, false) (c, true) true, []⟩ ≫
        𝟙 (endsObject id [(c, true), (c, false)])
    simp only [arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, crossingMap, cupMap,
      Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
      tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    dsimp [endObject, TangleEnd.flip]
    calc
      _ = 𝟙 _ ⊗≫ η_ c (cᘁ : C) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
        rw [coevaluation_eq_twisted, ← BraidedCategory.braiding_naturality_left]
        monoidal

variable [HasZeroMorphisms C]

/-- An isomorphism on a strand may be cancelled. -/
theorem eq_of_pullW_arrowS {a b : TangleEnd C} (f : endObject id a ≅ endObject id b)
    (l r : List (TangleEnd C)) {K K' : Val C}
    (e : pullW [arrowS l r f.hom] K (l ++ a :: r) = pullW [arrowS l r f.hom] K' (l ++ a :: r)) :
    K (l ++ b :: r) = K' (l ++ b :: r) := by
  have hK : ∀ G : Val C, pullW [arrowS l r f.hom] G (l ++ a :: r) =
      (arrowS l r f.hom).eval id boxMap ≫ G (l ++ b :: r) := fun G => pullW_singleton_src _ G
  rw [hK, hK] at e
  have key : ∀ (g : lineObj [a] ≅ lineObj [b]), IsIso (padEnds id l r g.hom) := fun g => by
    rw [padEnds_eq_padIso]; infer_instance
  have : IsIso ((arrowS l r f.hom).eval id boxMap) := key (whiskerRightIso f (𝟙_ C))
  exact (Iso.cancel_iso_hom_left (@asIso _ _ _ _ _ this) _ _).1 e

variable {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {h : 𝟭 C ⟶ 𝟭 C}

omit [HasZeroMorphisms C] in
/-- The leg of a reversed pair, read through the duality isomorphism. -/
theorem evalEq_leg_reverse {γ : F ⟶ F} (X : C)
    (hγ : (Xᘁ : C) ◁ (doubleDualBackIso X).hom ≫ j X ≫ γ =
      (twist (Xᘁ : C)).hom ▷ ((Xᘁ : C)ᘁ : C) ≫ (β_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)).hom ≫ j (Xᘁ : C)) :
    Same
      [arrowS [] [((Xᘁ : C), false)] (a := (X, false)) (b := ((Xᘁ : C), true)) (𝟙 (Xᘁ : C)),
        legS j [] [] true (Xᘁ : C)]
      [arrowS [(X, false)] [] (a := ((Xᘁ : C), false)) (b := (X, true)) (doubleDualBackIso X).hom,
        legS j [] [] false X,
        ⟨[], .coupon (show Box C [(F, true)] [(F, true)] from γ ▷ 𝟙_ C), []⟩] := by
  refine ⟨[(X, false), ((Xᘁ : C), false)], [(F, true)], ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  change 𝟙 (endsObject id [(X, false), ((Xᘁ : C), false)]) ≫
      Slice.eval id boxMap (arrowS [] [((Xᘁ : C), false)] (a := (X, false))
        (b := ((Xᘁ : C), true)) (𝟙 (Xᘁ : C))) ≫
      𝟙 (endsObject id [((Xᘁ : C), true), ((Xᘁ : C), false)]) ≫
      Slice.eval id boxMap (legS j [] [] true (Xᘁ : C)) ≫ 𝟙 (endsObject id [(F, true)]) =
    𝟙 (endsObject id [(X, false), ((Xᘁ : C), false)]) ≫
      Slice.eval id boxMap (arrowS [(X, false)] [] (a := ((Xᘁ : C), false)) (b := (X, true))
        (doubleDualBackIso X).hom) ≫
      𝟙 (endsObject id [(X, false), (X, true)]) ≫
      Slice.eval id boxMap (legS j [] [] false X) ≫ 𝟙 (endsObject id [(F, true)]) ≫
      Slice.eval id boxMap ⟨[], .coupon (show Box C [(F, true)] [(F, true)] from γ ▷ 𝟙_ C), []⟩ ≫
      𝟙 (endsObject id [(F, true)])
  simp only [legS, legBox, pairIso, arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval,
    Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
    tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp [endObject]
  simp only [whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ ((twist (Xᘁ : C)).hom ▷ ((Xᘁ : C)ᘁ : C) ≫
        (β_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)).hom ≫ j (Xᘁ : C)) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← hγ]; monoidal

/-- An arc is closed alike from either side by an element fixed by the reversals. -/
theorem exists_lift_reverse (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α) {s : St C}
    (hs : Good s) {l r : List (TangleEnd C)} (hi : l.length + 1 < s.n)
    (hc : s.m l.length = l.length + 1) (hN : Fit (s.n - 2) (cupM l.length s.m) (l ++ r)) :
    ∃ H, IsLift j l r false s.val H ∧
      pullW [pointS l r α] H (l ++ r) = closeV j α l.length true s.val (l ++ r) := by
  obtain ⟨γ, -, hγ, -, hleg, -⟩ := hα
  obtain ⟨H₀, hH₀⟩ := hs.exists_lift_close hj hi hc hN
  refine ⟨pullW [⟨l, .coupon (show Box C [(F, true)] [(F, true)] from γ ▷ 𝟙_ C), r⟩] H₀,
    fun X => ?_, ?_⟩
  · have hT : Fit s.n s.m (l ++ (X, false) :: (X, true) :: r) := by
      have := Fit.insert2_close hs.pairing hi hc hN (X, false)
      rwa [insert2_append] at this
    have hF : FitExcept s.n s.m l.length (l ++ (X, false) :: ((Xᘁ : C), false) :: r) :=
      Fit.fitExcept_pair hs.pairing rfl hi hc hT
    have key := hs.dinat _ _ (turns_reverse X) l.length (by omega) _ hF (by simp)
      (by rw [hc, List.getElem?_append_right (by omega)]; simp [TangleEnd.flip])
    rw [hc] at key
    have key₂ : pullW [arrowS (l ++ [(X, false)]) r (a := ((Xᘁ : C), false)) (b := (X, true))
          (doubleDualBackIso X).hom] s.val (l ++ (X, false) :: ((Xᘁ : C), false) :: r) =
        pullW [arrowS l (((Xᘁ : C), false) :: r) (a := (X, false)) (b := ((Xᘁ : C), true))
          (𝟙 (Xᘁ : C))] s.val (l ++ (X, false) :: ((Xᘁ : C), false) :: r) := by
      refine Eq.trans ?_ (key.symm.trans (arrV_append (a := (X, false)) (b := ((Xᘁ : C), true))
        (𝟙 (Xᘁ : C)) s.val l (((Xᘁ : C), false) :: r)))
      rw [show l.length + 1 = (l ++ [(X, false)]).length by simp]
      exact eq_of_line_eq (L' := (l ++ [(X, false)]) ++ ((Xᘁ : C), false) :: r) (by simp)
        (arrV_append _ _ _ _).symm
    have p : IsPath (l ++ (X, false) :: ((Xᘁ : C), false) :: r)
        [arrowS l (((Xᘁ : C), false) :: r) (a := (X, false)) (b := ((Xᘁ : C), true))
          (𝟙 (Xᘁ : C))] (l ++ ((Xᘁ : C), true) :: ((Xᘁ : C), false) :: r) := ⟨rfl, rfl⟩
    rw [← pullW_congr p (hH₀ (Xᘁ : C)), pullW_run] at key₂
    have e := pullW_eq_of_evalEq (evalEq_leg_reverse X (hleg X)) l r
      (L := l ++ (X, false) :: ((Xᘁ : C), false) :: r) (t := l ++ (F, true) :: r)
      (t' := l ++ (F, true) :: r)
      (by simp [IsPath, legS, arrowS, Slice.src, Slice.tgt, Slice.whisker, Generator.src,
        Generator.tgt])
      (by simp [IsPath, legS, arrowS, Slice.src, Slice.tgt, Slice.whisker, Generator.src,
        Generator.tgt]) H₀
    simp only [List.map_cons, List.map_nil, Slice.whisker, legS, arrowS, List.append_nil,
      List.nil_append, List.singleton_append] at e key₂
    have e' := key₂.trans e
    refine (eq_of_pullW_arrowS (a := ((Xᘁ : C), false)) (b := (X, true))
      (doubleDualBackIso X) (l ++ [(X, false)]) r
      (K := pullW [legS j l r false X]
        (pullW [⟨l, .coupon (show Box C [(F, true)] [(F, true)] from γ ▷ 𝟙_ C), r⟩] H₀))
      (K' := s.val) ?_ |> fun e => eq_of_line_eq (by simp) e)
    refine eq_of_line_eq (L' := l ++ (X, false) :: ((Xᘁ : C), false) :: r) (by simp) ?_
    exact e'.symm
  · rw [closeV_eq hj hH₀, pullW_run]
    refine (pullW_coupon_comp l r (s := []) (t := [(F, true)]) (u := [(F, true)])
      (α ≫ (ρ_ F).inv) (γ ▷ 𝟙_ C) H₀).symm.trans ?_
    have e : (α ≫ (ρ_ F).inv) ≫ γ ▷ 𝟙_ C = α ≫ (ρ_ F).inv := by
      rw [Category.assoc, ← rightUnitor_inv_naturality, reassoc_of% hγ]
    exact congrArg (fun f => pullW [(⟨l, .coupon (show Box C [] [(F, true)] from f), r⟩ : Sl C)] H₀
      (l ++ r)) e

theorem mate_run_flip (k : ℕ) (s : St C) :
    (run j α h (flipOps k) s).m = flipMate k s.m := by
  simp only [flipOps, run, mate_step, flipMate]

/-- The value of the curl and the crossing. -/
theorem val_flip {s : St C} (hj : IsRightDualCoend F j) (hs : Good s) {l r : List (TangleEnd C)}
    {a b : TangleEnd C} (hk : l.length + 1 < s.n) (hT : Fit s.n s.m (l ++ b :: a :: r)) :
    (run j α h (flipOps l.length) s).val (l ++ a :: b :: r) =
      pullW [arrowS l (b :: r) (a := a) (b := a) (twist (endObject id a)).hom,
        ⟨l, .crossing a b true, r⟩] s.val (l ++ a :: b :: r) := by
  have hcap : (Op.cap (l.length + 1)).Ok s.n := show l.length + 1 ≤ s.n by omega
  have hx : (Op.cross l.length true).Ok (s.n + 2) := show l.length + 1 < s.n + 2 by omega
  have hs₁ : Good (step j α h (.cross l.length true) s) := hs.step hj (x := .cross _ _) hk
  have hs₂ : Good (step j α h (.cap (l.length + 1)) (step j α h (.cross l.length true) s)) :=
    hs₁.step hj hcap
  have hs₃ : Good (step j α h (.cross l.length true) (step j α h (.cap (l.length + 1))
      (step j α h (.cross l.length true) s))) := hs₂.step hj hx
  have h₁ : Fit s.n ((Op.cross l.length true).mate s.m) (l ++ ([a, b] ++ r)) :=
    Op.fit_below (x := .cross l.length true) hk hs.pairing rfl ⟨a, b, rfl, rfl⟩ hT
  have h₂ : Fit (s.n + 2) ((Op.cap (l.length + 1)).mate ((Op.cross l.length true).mate s.m))
      ((l ++ [a]) ++ ([a, a.flip] ++ b :: r)) :=
    Op.fit_below (x := .cap (l.length + 1)) hcap (hs.pairing.opMate (x := .cross l.length true) hk)
      (by simp [Op.pos]) ⟨rfl, a, rfl⟩
      (by simpa using h₁)
  have e₁ := Op.val_eq_pullW (j := j) (α := α) (h := h) hs.pairing (x := .cross l.length true)
    hk id (G := .crossing a b true) ⟨a, b, rfl⟩ rfl hT
  have e₂ := Op.val_eq_pullW (j := j) (α := α) (h := h) hs₁.pairing (x := .cap (l.length + 1))
    hcap id (G := .cap a) ⟨a, rfl⟩ (l := l ++ [a]) (r := b :: r) (by simp [Op.pos])
    (by simpa [n_step, mate_step, Op.width, Generator.tgt] using h₁)
  have e₃ := Op.val_eq_pullW (j := j) (α := α) (h := h) hs₂.pairing (x := .cross l.length true)
    hx id (G := .crossing a a true) ⟨a, a, rfl⟩ (l := l) (r := a.flip :: b :: r) rfl
    (by simpa [n_step, mate_step, Op.width, Generator.tgt] using h₂)
  have e₄ := Op.val_eq_pullW (j := j) (α := α) (h := h) hs₃.pairing (x := .cup (l.length + 1))
    (show l.length + 1 + 1 < s.n + 2 by omega) (flip_not_closes hk hs.pairing)
    (G := .cup a) ⟨a, rfl⟩ (l := l ++ [a]) (r := b :: r) (by simp [Op.pos])
    (by simpa [n_step, mate_step, Op.width, Generator.tgt] using (fit_flip hs.pairing hk hT).2)
  show (step j α h (.cup (l.length + 1)) _).val _ = _
  refine (eq_of_line_eq (L' := (l ++ [a]) ++ ([] ++ b :: r)) (by simp) e₄).trans ?_
  have p₄ : IsPath (l ++ a :: b :: r) [(⟨l ++ [a], .cup a, b :: r⟩ : Sl C)]
      (l ++ a :: a :: a.flip :: b :: r) :=
    ⟨by simp [Slice.src, Generator.src], by simp [IsPath, Slice.tgt, Generator.tgt]⟩
  have p₃ : IsPath (l ++ a :: a :: a.flip :: b :: r)
      [(⟨l, .crossing a a true, a.flip :: b :: r⟩ : Sl C)]
      (l ++ a :: a :: a.flip :: b :: r) := ⟨rfl, rfl⟩
  have p₂ : IsPath (l ++ a :: a :: a.flip :: b :: r)
      [(⟨l ++ [a], .cap a, b :: r⟩ : Sl C)] (l ++ a :: b :: r) :=
    ⟨by simp [Slice.src, Generator.src], by simp [IsPath, Slice.tgt, Generator.tgt]⟩
  refine (pullW_cons_congr p₄ (e₃.trans (pullW_cons_congr p₃
    ((eq_of_line_eq (L' := (l ++ [a]) ++ ([a, a.flip] ++ b :: r)) (by simp) e₂).trans
      (pullW_cons_congr p₂ e₁))))).trans ?_
  have e := pullW_eq_of_evalEq (evalEq_curl_twist (C := C) a) l (b :: r)
    (L := l ++ a :: b :: r) (t := l ++ a :: b :: r) (t' := l ++ a :: b :: r)
    (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt, arrowS])
    (pullW [⟨l, .crossing a b true, r⟩] s.val)
  simpa [Slice.whisker, arrowS] using e

/-- A minimum may be turned round by a curl and a crossing. -/
theorem sim_cup_flip (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α) {n k : ℕ}
    (hk : k + 1 < n) : Sim j α h n [.cup k] (.cup k :: flipOps k) := by
  have hok : OkW (.cup k :: flipOps k) n := by
    simp only [flipOps, OkW, widthW, Op.width, Op.Ok, and_true]; omega
  refine ⟨⟨hk, trivial⟩, hok, by simp only [flipOps, widthW, Op.width]; omega,
    fun s hs hn => ?_⟩
  subst hn
  have hm := hs.pairing
  have hF : Good (run j α h (flipOps k) s) := hs.run hj hok.2
  have hFn : (run j α h (flipOps k) s).n = s.n := by
    rw [n_run]; simp only [flipOps, widthW, Op.width]; omega
  have hFm := mate_run_flip (j := j) (α := α) (h := h) k s
  have hmate : ∀ z < s.n - 2, cupM k s.m z = cupM k (flipMate k s.m) z := by
    refine Pairing.ext_fit (hm.cupM hk) ((pairing_flipMate hk hm).cupM hk) fun L hL => ?_
    obtain ⟨l, t₀, t, r, rfl, hl, ⟨rfl, a, rfl⟩, hT⟩ :=
      Op.fit_above (0, true) (x := .cup k) hk hm hL
    obtain rfl : l.length = k := hl
    exact Op.fit_below (x := .cup l.length) (t := [a.flip, a]) hk (pairing_flipMate hk hm)
      rfl ⟨rfl, a.flip, by simp⟩ (fit_flip hm hk hT).1
  refine ⟨by show s.n - 2 = (run j α h (flipOps k) s).n - 2; rw [hFn], fun z hz => ?_,
    fun L hL => ?_⟩
  · show cupM k s.m z = cupM k (run j α h (flipOps k) s).m z
    rw [hFm]
    exact hmate z hz
  change Fit (s.n - 2) (cupM k s.m) L at hL
  obtain ⟨l, G, r, rfl, hl, ⟨a, rfl⟩, hT⟩ :=
    Op.exists_slice (h := h) (x := .cup k) hk hm hL
  obtain rfl : l.length = k := hl
  have hT' : Fit s.n s.m (l ++ a :: a.flip :: r) := hT
  show (step j α h (.cup l.length) s).val _ =
    (step j α h (.cup l.length) (run j α h (flipOps l.length) s)).val _
  have hk' : flipMate l.length s.m l.length =
      Equiv.swap l.length (l.length + 1) (s.m (l.length + 1)) := by
    rw [flipMate_eq hk hm _ (by omega)]
    simp [crossM]
  have hi₁ := hm.inv (l.length + 1) hk
  by_cases hc : s.m l.length = l.length + 1
  · -- the minimum closes an arc
    have hc' : (run j α h (flipOps l.length) s).m l.length = l.length + 1 := by
      have e := hm.inv l.length (by omega)
      rw [hc] at e
      rw [hFm, hk', e, Equiv.swap_apply_left]
    rw [val_cup_close hc, val_cup_close hc']
    obtain ⟨H, hH, e⟩ := exists_lift_reverse hj hα hs (l := l) (r := r) hk hc hL
    have hH' : IsLift j l r true (run j α h (flipOps l.length) s).val H := by
      intro X
      have hTX := Fit.insert2_close hm hk hc (show Fit (s.n - 2) (cupM l.length s.m) (l ++ r)
        from hL) (X, false)
      rw [insert2_append] at hTX
      refine Eq.trans ?_ (eq_of_line_eq (L' := l ++ (X, true) :: (X, false) :: r) (by simp)
        (val_flip (h := h) hj hs (a := (X, true)) (b := (X, false)) hk hTX).symm)
      have p : IsPath (l ++ (X, true) :: (X, false) :: r)
          [arrowS l ((X, false) :: r) (a := (X, true)) (b := (X, true)) (twist X).hom,
            (⟨l, .crossing (X, true) (X, false) true, r⟩ : Sl C)]
          (l ++ (X, false) :: (X, true) :: r) := ⟨rfl, rfl, rfl⟩
      have hX' := hH X
      simp only [List.cons_append, List.nil_append] at hX' ⊢
      refine Eq.trans ?_ (pullW_congr p hX')
      rw [pullW_run]
      have e := pullW_eq_of_evalEq (evalEq_leg_turn (j := j) X) l r
        (L := l ++ (X, true) :: (X, false) :: r) (t := l ++ (F, true) :: r)
        (t' := l ++ (F, true) :: r)
        (by simp [IsPath, legS, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
        (by simp [IsPath, legS, arrowS, Slice.src, Slice.tgt, Slice.whisker, Generator.src,
          Generator.tgt]) H
      simpa [Slice.whisker, legS, arrowS] using e
    exact e.symm.trans (closeV_eq hj hH').symm
  · -- the minimum continues an arc
    have hc₁ : s.m (l.length + 1) ≠ l.length := fun e => hc (by rwa [e] at hi₁)
    have hc' : ¬ (Op.cup l.length).Closes (run j α h (flipOps l.length) s).m := fun e => by
      change (run j α h (flipOps l.length) s).m l.length = l.length + 1 at e
      rw [hFm, hk', Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at e
      exact hc₁ e
    have hT₁ : Fit s.n (flipMate l.length s.m) (l ++ a.flip :: a.flip.flip :: r) := by
      rw [TangleEnd.flip_flip]; exact (fit_flip hm hk hT').1
    have e₁ := Op.val_eq_pullW (j := j) (α := α) (h := h) hm (x := .cup l.length) hk hc
      (G := .cup a) ⟨a, rfl⟩ rfl hT
    have e₂ := Op.val_eq_pullW (j := j) (α := α) (h := h) hF.pairing (x := .cup l.length)
      (show l.length + 1 < _ by rw [hFn]; exact hk) hc' (G := .cup a.flip) ⟨a.flip, rfl⟩
      (l := l) (r := r) rfl (by rw [hFn, hFm]; exact hT₁)
    refine e₁.trans (Eq.trans ?_ e₂.symm)
    have p : IsPath (l ++ r) [(⟨l, .cup a.flip, r⟩ : Sl C)] (l ++ a.flip :: a :: r) :=
      ⟨rfl, by simp [IsPath, Slice.tgt, Generator.tgt]⟩
    refine Eq.trans ?_ (pullW_cons_congr p
      (val_flip (h := h) hj hs (a := a.flip) (b := a) hk hT')).symm
    have e := pullW_eq_of_evalEq (evalEq_cup_round a) l r
      (L := l ++ r) (t := l ++ a :: a.flip :: r) (t' := l ++ a :: a.flip :: r)
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
      (by simp [IsPath, arrowS, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
      s.val
    simpa [Slice.whisker, arrowS, Generator.src] using e

/-- Of two neighbouring minima on one nested loop either may close it. -/
theorem eqv_loop_adjacent (hj : IsRightDualCoend F j) {s : St C} (hs : Good s) {i : ℕ}
    (hi : i + 3 < s.n) (h₀ : s.m i = i + 3) (h₁ : s.m (i + 1) = i + 2) :
    Eqv (run j α h [.cup i, .cup (i + 2)] s) (run j α h [.cup i, .cup i] s) := by
  have hm := hs.pairing
  have h₂ : s.m (i + 2) = i + 1 := by rw [← h₁, hm.inv _ (by omega)]
  have h₃ : s.m (i + 3) = i := by rw [← h₀, hm.inv _ (by omega)]
  have hy : (Op.cup (i + 2)).Ok s.n := show i + 2 + 1 < s.n by omega
  have hmate := mate_exchange hm (x := .cup i) (y := .cup (i + 2)) (Nat.le_refl _) hy
  refine ⟨by simp only [run, n_step]; rfl, fun z hz => ?_, fun L hL => ?_⟩
  · simp only [run, n_step] at hz
    simp only [run, mate_step]
    exact hmate z hz
  simp only [run, n_step, mate_step] at hL
  change Fit (s.n - 2 - 2) (cupM i (cupM (i + 2) s.m)) L at hL
  have hA : cupM (i + 2) s.m i = i + 1 := by
    simp only [cupM, ins2, del2]; grind
  have hB : cupM i s.m i = i + 1 := by
    simp only [cupM, ins2, del2]; grind
  have hsA : Good (step j α h (.cup (i + 2)) s) := hs.step hj hy
  have hsB : Good (step j α h (.cup i) s) := hs.step hj (show i + 1 < s.n by omega)
  obtain ⟨l, r, rfl, rfl⟩ : ∃ l r, L = l ++ r ∧ l.length = i :=
    ⟨L.take i, L.drop i, (List.take_append_drop _ _).symm, by have := hL.1; simp; omega⟩
  have hLB : Fit (s.n - 2 - 2) (cupM l.length (cupM l.length s.m)) (l ++ r) :=
    ⟨hL.1, fun z hz => by
      rw [show cupM l.length (cupM l.length s.m) z = cupM l.length (cupM (l.length + 2) s.m) z from
        (hmate z hz).symm]
      exact hL.2 z hz⟩
  have hT : ∀ X : C, Fit s.n s.m (l ++ (fourLine X X X X ++ r)) := fun X => by
    have h' := Fit.insert2_close (hm.cupM hy) (show l.length + 1 < s.n - 2 by omega) hA hL (X, true)
    rw [insert2_append] at h'
    obtain ⟨l', G, r', e, hl', ⟨a, rfl⟩, hT⟩ :=
      Op.exists_slice (h := h) (x := .cup (l.length + 2)) hy hm h'
    obtain ⟨rfl, rfl⟩ : l' = l ++ [(X, true), (X, false)] ∧ r' = r := by
      obtain ⟨e₁, e₂⟩ := List.append_inj
        (show (l ++ [(X, true), (X, false)]) ++ r = l' ++ r' by
          simpa [TangleEnd.flip, Generator.src] using e)
        (by simpa [Op.pos] using hl'.symm)
      exact ⟨e₁.symm, e₂.symm⟩
    have ea := hT.2 (l.length + 1) (by omega)
    rw [h₁] at ea
    simp only [List.append_assoc, List.cons_append, List.nil_append] at ea
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)] at ea
    simp [Generator.tgt] at ea
    subst ea
    simpa [fourLine, Generator.tgt, TangleEnd.flip] using hT
  have hfour : ∀ (A V V' B : C), (A = B → FitExcept s.n s.m (l.length + 2)
      (l ++ (fourLine A V V' B ++ r))) ∧
      (V = V' → FitExcept s.n s.m l.length (l ++ (fourLine A V V' B ++ r))) := by
    intro A V V' B
    have hlen : (l ++ (fourLine A V V' B ++ r)).length = (l ++ (fourLine A A A A ++ r)).length := by
      simp
    have hrest : ∀ y < s.n, (y < l.length ∨ l.length + 4 ≤ y) →
        (l ++ (fourLine A V V' B ++ r))[s.m y]? =
          (l ++ (fourLine A V V' B ++ r))[y]?.map TangleEnd.flip := by
      intro y hy' hy''
      have agree : ∀ z, (z < l.length ∨ l.length + 4 ≤ z) →
          (l ++ (fourLine A V V' B ++ r))[z]? = (l ++ (fourLine A A A A ++ r))[z]? := by
        rintro z (hz | hz)
        · rw [List.getElem?_append_left hz, List.getElem?_append_left hz]
        · obtain ⟨q, rfl⟩ : ∃ q, z = l.length + (q + 4) := ⟨z - l.length - 4, by omega⟩
          simp [List.getElem?_append_right]
      have hmy : s.m y < l.length ∨ l.length + 4 ≤ s.m y := by
        by_contra hne
        have := hm.inv y hy'
        have hcases : s.m y = l.length ∨ s.m y = l.length + 1 ∨ s.m y = l.length + 2 ∨
            s.m y = l.length + 3 := by omega
        rcases hcases with e | e | e | e <;> rw [e] at this <;> omega
      rw [agree y hy'', agree _ hmy]
      exact (hT A).2 y hy'
    refine ⟨fun e => ⟨hlen ▸ (hT A).1, fun y hy' n₀ n₁ => ?_⟩,
      fun e => ⟨hlen ▸ (hT A).1, fun y hy' n₀ n₁ => ?_⟩⟩
    · rw [h₂] at n₁
      by_cases hy'' : y < l.length ∨ l.length + 4 ≤ y
      · exact hrest y hy' hy''
      obtain rfl | rfl : y = l.length ∨ y = l.length + 3 := by omega
      · simp [h₀, e, TangleEnd.flip]
      · simp [h₃, e, TangleEnd.flip]
    · rw [h₀] at n₁
      by_cases hy'' : y < l.length ∨ l.length + 4 ≤ y
      · exact hrest y hy' hy''
      obtain rfl | rfl : y = l.length + 1 ∨ y = l.length + 2 := by omega
      · simp [h₁, e, TangleEnd.flip]
      · simp [h₂, e, TangleEnd.flip]
  show (step j α h (.cup l.length) (step j α h (.cup (l.length + 2)) s)).val _ =
    (step j α h (.cup l.length) (step j α h (.cup l.length) s)).val _
  rw [val_cup_close (show (step j α h (.cup (l.length + 2)) s).m l.length = l.length + 1 from hA),
    val_cup_close (show (step j α h (.cup l.length) s).m l.length = l.length + 1 from hB)]
  obtain ⟨H₁, hH₁⟩ := hsA.exists_lift_close hj (show l.length + 1 < s.n - 2 by omega) hA hL
  obtain ⟨H₂, hH₂⟩ := hsB.exists_lift_close hj (show l.length + 1 < s.n - 2 by omega) hB hLB
  refine closeV_swap hj l r s.val _ _ ?_ ?_ (fun X => ?_) (fun X => ?_) hH₁ hH₂
  · intro A B f V
    have key := hs.dinat (a := (A, true)) (b := (B, true)) f (rightAdjointMate f) (turns_arrow f)
      l.length (by omega) _ ((hfour A V V B).2 rfl) (by simp)
      (by rw [h₀]; simp [TangleEnd.flip])
    rw [h₀] at key
    refine (arrV_append (a := (A, true)) (b := (B, true)) f _ l _).symm.trans (key.trans ?_)
    rw [show l.length + 3 = (l ++ [(A, true), (V, false), (V, true)]).length by simp,
      show l ++ (fourLine A V V B ++ r) =
        (l ++ [(A, true), (V, false), (V, true)]) ++ (B, false) :: r by simp]
    exact arrV_append (a := (B, false)) (b := (A, false)) (rightAdjointMate f) _ _ r
  · intro U A B f
    have key := hs.dinat (a := (A, true)) (b := (B, true)) f (rightAdjointMate f) (turns_arrow f)
      (l.length + 2) (by omega) _ ((hfour U B A U).1 rfl)
      (by simp)
      (by rw [h₂]; simp [TangleEnd.flip])
    rw [h₂] at key
    have e' : arrV (l.length + 1) (a := (B, false)) (b := (A, false)) (rightAdjointMate f) s.val
        (l ++ (fourLine U B A U ++ r)) =
        pullW [downS (l ++ [(U, true)]) ((A, true) :: (U, false) :: r) f] s.val
          (l ++ (fourLine U B A U ++ r)) := by
      rw [show l.length + 1 = (l ++ [(U, true)]).length by simp,
        show l ++ (fourLine U B A U ++ r) =
          (l ++ [(U, true)]) ++ (B, false) :: (A, true) :: (U, false) :: r by simp]
      exact arrV_append (a := (B, false)) (b := (A, false)) (rightAdjointMate f) _ _ _
    have e'' : arrV (l.length + 2) (a := (A, true)) (b := (B, true)) f s.val
        (l ++ (fourLine U B A U ++ r)) =
        pullW [upS (l ++ [(U, true), (B, false)]) ((U, false) :: r) f] s.val
          (l ++ (fourLine U B A U ++ r)) := by
      rw [show l.length + 2 = (l ++ [(U, true), (B, false)]).length by simp,
        show l ++ (fourLine U B A U ++ r) =
          (l ++ [(U, true), (B, false)]) ++ (A, true) :: (U, false) :: r by simp]
      exact arrV_append (a := (A, true)) (b := (B, true)) f _ _ _
    exact e'.symm.trans (key.symm.trans e'')
  · have e := Op.val_eq_pullW (j := j) (α := α) (h := h) hm (x := .cup (l.length + 2)) hy
      (fun e => by change s.m (l.length + 2) = l.length + 2 + 1 at e; rw [h₂] at e; omega)
      (G := .cup (X, true)) ⟨_, rfl⟩ (l := l ++ [(X, true), (X, false)]) (r := r) (by simp [Op.pos])
      (by simpa [fourLine, Generator.tgt, TangleEnd.flip] using hT X)
    exact eq_of_line_eq (L' := (l ++ [(X, true), (X, false)]) ++ ([] ++ r)) (by simp) e
  · have e := Op.val_eq_pullW (j := j) (α := α) (h := h) hm (x := .cup l.length)
      (show l.length + 1 < s.n by omega) (fun e => by
        change s.m l.length = l.length + 1 at e; omega)
      (G := .cup (X, true)) ⟨_, rfl⟩ (l := l) (r := (X, true) :: (X, false) :: r) rfl
      (by simpa [fourLine, Generator.tgt, TangleEnd.flip] using hT X)
    exact e

end Kirby.KL
