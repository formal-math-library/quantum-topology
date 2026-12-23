/-
Values of crossings of bundles and of words beside further pairs.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.MarkedStrand
import Canon.Kirby.KerlerLyubashenko.Proofs.TopFamilies
import Canon.Kirby.KerlerLyubashenko.Proofs.Values

/-!
# Values beside further pairs and of crossings of bundles

A word keeps one more pair at the right of its ends on its leg, so its value beside further copies
of the coend is its value padded by an identity.  A crossing of bundles of pairs carries their legs
along, so its value is the braiding of the powers of the coend.  Diagrams side by side have the
tensor product of the values.

## Main definitions

* `Kirby.KL.lineSplit`: a line of copies of the coend split in two.
* `Kirby.KL.tensorBox`: two morphisms of such lines side by side.

## Main results

* `Kirby.KL.IsValue.tensorRight`: values beside further pairs on the right.
* `Kirby.KL.isValue_crossOps`: the value of a crossing of bundles.
* `Kirby.KL.IsValue.tensorLeft`: values beside further pairs on the left.
* `Kirby.KL.IsValue.tensor`: the value of two diagrams side by side.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

section Lines

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem coendLine_add (F : C) (g k : ℕ) :
    coendLine F (g + k) = coendLine F g ++ coendLine F k :=
  List.replicate_add g k _

/-- A line of copies of the coend split in two. -/
def lineSplit (F : C) (g k : ℕ) :
    lineObj (coendLine F (g + k)) ≅ lineObj (coendLine F g) ⊗ lineObj (coendLine F k) :=
  eqToIso (congrArg lineObj (coendLine_add F g k)) ≪≫
    tensorListAppendIso (endObject id) (coendLine F g) (coendLine F k)

/-- Two morphisms of lines of copies of the coend side by side. -/
def tensorBox {F : C} {g g' k k' : ℕ} (G : Box C (coendLine F g) (coendLine F g'))
    (G' : Box C (coendLine F k) (coendLine F k')) :
    Box C (coendLine F (g + k)) (coendLine F (g' + k')) :=
  (lineSplit F g k).hom ≫ (G ⊗ₘ G') ≫ (lineSplit F g' k').inv

/-- The pairs of ends with the given left ends. -/
def pairsLine (ps : List (TangleEnd C)) : List (TangleEnd C) :=
  ps.flatMap fun c => [c, c.flip]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem length_pairsLine : ∀ ps : List (TangleEnd C), (pairsLine ps).length = 2 * ps.length
  | [] => rfl
  | c :: ps => by
    have := length_pairsLine ps
    simp only [pairsLine, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at this ⊢
    omega

end Lines

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- A word has the value of one coupon. -/
theorem same_coupon {s t : List (TangleEnd C)} {w : List (Sl C)} (h : IsPath s w t) :
    Same w [⟨[], .coupon (evalPath id boxMap w h : Box C s t), []⟩] := by
  let d : SlicedTangle C (Box C) s t :=
    couponDiagram (evalPath id boxMap w h : Box C s t)
  exact ⟨s, t, h, d.isPath, (eval_couponDiagram id boxMap
    (evalPath id boxMap w h : Box C s t)).symm⟩

variable [HasZeroMorphisms C]

/-- A word between two sides pulls back as its coupon. -/
theorem pullW_merge {s t : List (TangleEnd C)} {w : List (Sl C)} (h : IsPath s w t)
    (l r : List (TangleEnd C)) (K : Val C) :
    pullW (w.map (Slice.whisker · l r)) K (l ++ (s ++ r)) =
      pullW [⟨l, .coupon (evalPath id boxMap w h : Box C s t), r⟩] K (l ++ (s ++ r)) := by
  have e := pullW_eq_of_evalEq (same_coupon h) l r (h.whisker l r)
    (L := l ++ (s ++ r)) (t' := l ++ (t ++ r))
    (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt]) K
  simpa [Slice.whisker] using e

/-- A word after a side pulls back as its coupon. -/
theorem pullW_merge_right {s t : List (TangleEnd C)} {w : List (Sl C)} (h : IsPath s w t)
    (l : List (TangleEnd C)) (K : Val C) :
    pullW (w.map (Slice.whisker · l [])) K (l ++ s) =
      pullW [⟨l, .coupon (evalPath id boxMap w h : Box C s t), []⟩] K (l ++ s) :=
  eq_of_line_eq (show l ++ s = l ++ (s ++ []) by simp) (pullW_merge h l [] K)

/-- Coupons on equal lines pull back alike. -/
theorem pullW_cast {s s' t t' : List (TangleEnd C)} (hs : s' = s) (ht : t = t') (G : Box C s t)
    (l r : List (TangleEnd C)) (K : Val C) :
    pullW [⟨l, .coupon (eqToHom (congrArg lineObj hs) ≫ G ≫
      eqToHom (congrArg lineObj ht) : Box C s' t'), r⟩] K = pullW [⟨l, .coupon G, r⟩] K := by
  subst hs ht
  simp

variable {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {h : 𝟭 C ⟶ 𝟭 C}

/-- One more pair at the right of the ends of good states that agree. -/
theorem Eqv.legStep_run (hj : IsRightDualCoend F j) {s S : St C} {w : List Op} (hs : Good s)
    (hw : OkW w s.n) (e : Eqv (KL.run j α h w s) S) :
    Eqv (KL.run j α h w (KL.legStep j s)) (KL.legStep j S) := by
  have hW : widthW w (s.n + 2) = widthW w s.n + 2 := (okW_mono hw 2).2
  have hn : (KL.run j α h w s).n = widthW w s.n := n_run j α h w s
  have hn' : (KL.run j α h w (KL.legStep j s)).n = widthW w s.n + 2 :=
    (n_run j α h w _).trans hW
  have hgood : Good (KL.run j α h w s) := hs.run hj hw
  have key : ∀ (a : TangleEnd C) (r : List (TangleEnd C)),
      Along (t := a :: a.flip :: r) (u := (F, true) :: r)
        (evalPath id boxMap [(⟨[], .coupon (pairLeg j a), r⟩ : Sl C)]
          (show IsPath (a :: a.flip :: r) _ ((F, true) :: r) from ⟨rfl, rfl⟩))
        2 (fun y => 1 - y) (KL.run j α h w s) (KL.run j α h w (KL.legStep j s)) := by
    intro a r
    refine Along.run hj ?_ hs hw
    refine ⟨rfl, fun x hx => ?_, fun y hy => ?_, fun p hp _ => ?_⟩
    · show capM s.n s.m x = s.m x
      have := hs.pairing.lt x hx
      simp only [capM, if_neg (show x ≠ s.n by omega), if_neg (show x ≠ s.n + 1 by omega), del2,
        if_pos hx, ins2, if_pos this]
    · show capM s.n s.m (s.n + y) = s.n + (1 - y)
      obtain rfl | rfl : y = 0 ∨ y = 1 := by omega
      · simp [capM]
      · simp [capM]
    show pre (legT j _ s.n) s.val _ = _
    rw [← hp, legT_append]
    have := pullW_merge_right (show IsPath (a :: a.flip :: r)
      [(⟨[], .coupon (pairLeg j a), r⟩ : Sl C)] ((F, true) :: r) from ⟨rfl, rfl⟩) p s.val
    simpa [Slice.whisker] using this
  have hm : ∀ x < widthW w s.n + 2,
      (KL.run j α h w (KL.legStep j s)).m x = capM S.n S.m x := by
    intro x hx
    have hk := key noEnd []
    have hSn : S.n = widthW w s.n := e.width.symm.trans hn
    rcases Nat.lt_or_ge x (widthW w s.n) with hlt | hge
    · have := hgood.pairing.lt x (hn ▸ hlt)
      rw [hk.mate x (hn ▸ hlt), e.mate x (hn ▸ hlt)]
      rw [e.mate x (hn ▸ hlt), hn] at this
      simp only [capM, hSn, if_neg (show x ≠ widthW w s.n by omega),
        if_neg (show x ≠ widthW w s.n + 1 by omega), del2, if_pos hlt, ins2, if_pos this]
    · obtain ⟨y, rfl⟩ : ∃ y, x = widthW w s.n + y := ⟨x - widthW w s.n, by omega⟩
      have := hk.upper y (by omega)
      rw [hn] at this
      rw [this]
      obtain rfl | rfl : y = 0 ∨ y = 1 := by omega
      · simp [capM, hSn]
      · simp [capM, hSn]
  refine ⟨hn'.trans (by show _ = S.n + 2; rw [← e.width, hn]), fun x hx => hm x (hn' ▸ hx),
    fun L hL => ?_⟩
  rw [hn'] at hL
  have hL' : Fit (widthW w s.n + 2) (capM (widthW w s.n) (KL.run j α h w s).m) L := by
    refine ⟨hL.1, fun x hx => ?_⟩
    have := hL.2 x hx
    rw [hm x hx] at this
    convert this using 2
    have hSn : S.n = widthW w s.n := e.width.symm.trans hn
    unfold capM
    rw [hSn]
    split_ifs
    · rfl
    · rfl
    · rw [e.mate _ (by rw [hn]; unfold del2; split_ifs <;> omega)]
  obtain ⟨p, c, r, rfl, hp, hfit⟩ := exists_lastPair (hn ▸ hgood.pairing) hL'
  rw [(key c r).val_eq p (hn ▸ hp) (hn ▸ hfit)]
  show _ = pre (legT j _ S.n) S.val _
  rw [show S.n = p.length by rw [hp, ← e.width, hn], legT_append]
  have := pullW_merge_right (show IsPath (c :: c.flip :: r)
    [(⟨[], .coupon (pairLeg j c), r⟩ : Sl C)] ((F, true) :: r) from ⟨rfl, rfl⟩) p
      (KL.run j α h w s).val
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil] at this
  rw [← this]
  refine pre_congr _ (e.val_eq _ ?_)
  rw [hn]
  simpa [Slice.tgt, Generator.tgt] using
    (fit_append (hn ▸ hgood.pairing) hp ((F, true) :: r)).2 hfit

/-- A morphism on copies of the coend beside further copies. -/
theorem headV_tensorRight {g g' : ℕ} (G : Box C (coendLine F g) (coendLine F g')) (k : ℕ)
    (K : Val C) (t : List (TangleEnd C)) :
    headV (tensorBox G (𝟙 (lineObj (coendLine F k)) : Box C (coendLine F k) (coendLine F k))) K
        (coendLine F (g + k) ++ t) =
      headV G K (coendLine F (g + k) ++ t) := by
  simp only [headV, List.drop_left]
  have e : (coendLine F (g + k) ++ t).drop (coendLine F g).length = coendLine F k ++ t := by
    rw [coendLine_add, List.append_assoc, List.drop_left]
  rw [e]
  have hb : tensorBox G (𝟙 (lineObj (coendLine F k)) : Box C (coendLine F k) (coendLine F k)) =
      eqToHom (congrArg lineObj (coendLine_add F g k)) ≫
        evalPath id boxMap [(⟨[], .coupon G, coendLine F k⟩ : Sl C)]
          (show IsPath (coendLine F g ++ coendLine F k) _ (coendLine F g' ++ coendLine F k) from
            ⟨rfl, rfl⟩) ≫
        eqToHom (congrArg lineObj (coendLine_add F g' k).symm) := by
    have he := eval_whiskerRight id boxMap (couponDiagram G) (coendLine F k)
    rw [eval_couponDiagram] at he
    refine Eq.trans ?_ (congrArg (fun z => eqToHom (congrArg lineObj (coendLine_add F g k)) ≫ z ≫
      eqToHom (congrArg lineObj (coendLine_add F g' k).symm)) he.symm)
    simp only [tensorBox, lineSplit, padRight, tensorHom_id, Iso.trans_hom, Iso.trans_inv,
      eqToIso.hom, eqToIso.inv, Category.assoc, boxMap]
  rw [hb, pullW_cast (coendLine_add F g k) (coendLine_add F g' k).symm]
  refine eq_of_line_eq (show coendLine F (g + k) ++ t =
    [] ++ ((coendLine F g ++ coendLine F k) ++ t) by rw [coendLine_add]; rfl) ?_
  exact (pullW_merge _ [] t K).symm

/-- A word keeps its value beside further pairs on the right. -/
theorem IsValue.tensorRight (hj : IsRightDualCoend F j) {g g' : ℕ} {w : List Op}
    {G : Box C (coendLine F g) (coendLine F g')} (e : IsValue j α h g g' w G) :
    ∀ k, IsValue j α h (g + k) (g' + k) w
      (tensorBox G (𝟙 (lineObj (coendLine F k)) : Box C (coendLine F k) (coendLine F k))) := by
  have key : ∀ k (K : Val C), OkW w (2 * (g' + k)) ∧
      Eqv (KL.run j α h w (top j (g' + k) K)) (top j (g + k) (headV G K)) := by
    intro k
    induction k with
    | zero => exact fun K => ⟨e.ok, e.eqv K⟩
    | succ k ih =>
      intro K
      obtain ⟨hok, he⟩ := ih K
      exact ⟨(okW_mono hok 2).1,
        Eqv.legStep_run hj (good_top hj _ K) (by rw [n_top]; exact hok) he⟩
  intro k
  refine ⟨(key k fun _ => 0).1, fun K => (key k K).2.trans (top_congr hj fun t => ?_)⟩
  exact (headV_tensorRight G k K t).symm

/-- The legs on a line of pairs are one coupon. -/
theorem exists_legs (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) : ∀ ps : List (TangleEnd C),
    ∃ Φ : Box C (pairsLine ps) (coendLine F ps.length),
      ∀ (g : ℕ) (K : Val C) (l t : List (TangleEnd C)), l.length = 2 * g →
        (top j (g + ps.length) K).val (l ++ (pairsLine ps ++ t)) =
          pullW [⟨l, .coupon Φ, t⟩] (top j g K).val (l ++ (pairsLine ps ++ t)) := by
  intro ps
  induction ps using List.reverseRecOn with
  | nil =>
    refine ⟨evalPath id boxMap ([] : List (Sl C)) rfl, fun g K l t _ => ?_⟩
    have := pullW_merge (show IsPath ([] : List (TangleEnd C)) [] [] from rfl) l t (top j g K).val
    exact this
  | append_singleton ps c ih =>
    obtain ⟨Φ, hΦ⟩ := ih
    have ep : pairsLine (ps ++ [c]) = pairsLine ps ++ [c, c.flip] := by
      simp [pairsLine, List.flatMap_append]
    have el : coendLine F ps.length ++ [(F, true)] = coendLine F (ps ++ [c]).length := by
      simp [coendLine, List.replicate_succ']
    let w : List (Sl C) := [⟨pairsLine ps, .coupon (pairLeg j c), []⟩, ⟨[], .coupon Φ, [(F, true)]⟩]
    have hw : IsPath (pairsLine ps ++ [c, c.flip]) w (coendLine F ps.length ++ [(F, true)]) := by
      simp [w, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    refine ⟨eqToHom (congrArg lineObj ep) ≫ evalPath id boxMap w hw ≫
      eqToHom (congrArg lineObj el), fun g K l t hl => ?_⟩
    rw [pullW_cast ep el]
    refine eq_of_line_eq (show l ++ (pairsLine (ps ++ [c]) ++ t) =
      l ++ ((pairsLine ps ++ [c, c.flip]) ++ t) by rw [ep]) ?_
    rw [← pullW_merge hw l t]
    rw [show g + (ps ++ [c]).length = g + ps.length + 1 by simp; omega]
    refine (eq_of_line_eq (show l ++ ((pairsLine ps ++ [c, c.flip]) ++ t) =
      (l ++ pairsLine ps) ++ c :: c.flip :: t by simp) (val_top_succ (g + ps.length) K
        (by simp [length_pairsLine]; omega) c t)).trans ?_
    simp only [w, List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
      pullW_cons, pullW_nil]
    refine pre_congr _ (eq_of_line_eq (show _ = l ++ (pairsLine ps ++ ((F, true) :: t)) by
      simp [Slice.tgt, Generator.tgt]) ?_)
    exact hΦ g K l ((F, true) :: t) hl

/-- The place above a crossing of bundles of an end below it. -/
def blockUp (i a b x : ℕ) : ℕ :=
  if i ≤ x ∧ x < i + a then x + b else if i + a ≤ x ∧ x < i + a + b then x - a else x

/-- The pairing below a crossing of bundles. -/
theorem mate_crossOps (o : Bool) (i b : ℕ) : ∀ (a : ℕ) (s : St C) (x : ℕ),
    (run j α h (crossOps o i a b) s).m x = blockUp i b a (s.m (blockUp i a b x))
  | 0, s, x => by
    show s.m x = _
    have e₁ : ∀ y, blockUp i 0 b y = y ∧ blockUp i b 0 y = y := fun y => by
      simp only [blockUp]; split_ifs <;> omega
    rw [(e₁ x).1, (e₁ _).2]
  | a + 1, s, x => by
    rw [crossOps, append_run]
    show (run j α h (passOps o (i + a) b) _).m x = _
    rw [mate_passOps, mate_crossOps o i b a]
    have e₁ : blockUp i a b (passUp (i + a) b x) = blockUp i (a + 1) b x := by
      simp only [blockUp, passUp]; split_ifs <;> omega
    have e₂ : ∀ y, passDown (i + a) b (blockUp i b a y) = blockUp i b (a + 1) y := fun y => by
      simp only [blockUp, passDown]; split_ifs <;> omega
    rw [e₁, e₂]

/-- A line that fits a top state begins with pairs. -/
theorem exists_pairsLine (hj : IsRightDualCoend F j) : ∀ (g : ℕ) (K : Val C)
    {L : List (TangleEnd C)}, Fit (2 * g) (top j g K).m L →
      ∃ ps t, L = pairsLine ps ++ t ∧ ps.length = g
  | 0, _, L, _ => ⟨[], L, rfl, rfl⟩
  | g + 1, K, L, hL => by
    rw [m_top_succ, show 2 * (g + 1) = 2 * g + 2 by omega] at hL
    obtain ⟨p, c, r, rfl, hp, hfit⟩ := exists_lastPair (pairing_top hj g K) hL
    obtain ⟨ps, t, rfl, hps⟩ := exists_pairsLine hj g K hfit
    obtain rfl : t = [] := by
      simp [length_pairsLine, hps] at hp
      exact hp
    refine ⟨ps ++ [c], r, ?_, by simp [hps]⟩
    simp [pairsLine, List.flatMap_append]

/-- The partners at the top. -/
theorem m_top_cases (hj : IsRightDualCoend F j) (g : ℕ) (K : Val C) {x : ℕ} (hx : x < 2 * g) :
    (top j g K).m x = if x % 2 = 0 then x + 1 else x - 1 := by
  by_cases hx2 : x % 2 = 0
  · obtain ⟨i, rfl⟩ : ∃ i, x = 2 * i := ⟨x / 2, by omega⟩
    rw [if_pos hx2, m_top g K (by omega)]
  · obtain ⟨i, rfl⟩ : ∃ i, x = 2 * i + 1 := ⟨x / 2, by omega⟩
    have h₀ := (pairing_top hj g K).inv (2 * i) (by omega)
    rw [m_top g K (show i < g by omega)] at h₀
    rw [if_neg hx2, h₀]
    omega

/-- The braiding of two powers of the coend, or its inverse, on lines. -/
def braidBox (F : C) (o : Bool) (a b : ℕ) : Box C (coendLine F (a + b)) (coendLine F (b + a)) :=
  (lineSplit F a b).hom ≫ overUnder (lineObj (coendLine F a)) (lineObj (coendLine F b)) o ≫
    (lineSplit F b a).inv

omit [HasZeroMorphisms C] in
/-- The legs pass a crossing of bundles. -/
theorem same_legs_braid {F : C} (o : Bool) {u v : List (TangleEnd C)} {a b : ℕ}
    (Φ : Box C u (coendLine F a)) (Ψ : Box C v (coendLine F b)) :
    Same (braidWord o u v ++
        [⟨v, .coupon Φ, []⟩, ⟨[], .coupon Ψ, coendLine F a⟩])
      ([⟨u, .coupon Ψ, []⟩, ⟨[], .coupon Φ, coendLine F b⟩] ++
        braidWord o (coendLine F a) (coendLine F b)) := by
  let d₁ := (⟨braidWord o u v, isPath_braidWord o u v⟩ : SlicedTangle C (Box C) _ _).comp
    (((couponDiagram Φ).whiskerLeft v).comp ((couponDiagram Ψ).whiskerRight (coendLine F a)))
  let d₂ := (((couponDiagram Ψ).whiskerLeft u).comp
    ((couponDiagram Φ).whiskerRight (coendLine F b))).comp
      (⟨braidWord o (coendLine F a) (coendLine F b), isPath_braidWord o _ _⟩ :
        SlicedTangle C (Box C) _ _)
  have e : d₁.eval id boxMap = d₂.eval id boxMap := by
    simp only [d₁, d₂, eval_comp, eval_crossingDiagram, eval_whiskerLeft, eval_whiskerRight,
      eval_couponDiagram, padLeft, padRight, boxMap, Category.assoc, Iso.inv_hom_id_assoc]
    refine congrArg (_ ≫ ·) ?_
    rw [← tensorHom_def'_assoc, ← tensorHom_def'_assoc]
    cases o
    · exact (BraidedCategory.braiding_inv_naturality_assoc Φ Ψ _).symm
    · exact (BraidedCategory.braiding_naturality_assoc Φ Ψ _).symm
  have hs : Same d₁.slices d₂.slices := ⟨_, _, d₁.isPath, d₂.isPath, e⟩
  simpa [d₁, d₂, SlicedTangle.comp, SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight,
    SlicedTangle.ofGenerator, Slice.whisker] using hs

/-- The value of a crossing of bundles of pairs is the braiding. -/
theorem isValue_crossOps (hj : IsRightDualCoend F j) (o : Bool) (a b : ℕ) :
    IsValue j α h (a + b) (b + a) (crossOps o 0 (2 * a) (2 * b)) (braidBox F o a b) := by
  obtain ⟨hok, hw⟩ := crossOps_ok o 0 (2 * b) (2 * (b + a)) (2 * a) (by omega)
  refine ⟨hok, fun K => ?_⟩
  have hn : (run j α h (crossOps o 0 (2 * a) (2 * b)) (top j (b + a) K)).n = 2 * (a + b) := by
    rw [n_run, n_top, hw]; omega
  have hm : ∀ x < 2 * (a + b), (run j α h (crossOps o 0 (2 * a) (2 * b)) (top j (b + a) K)).m x =
      (top j (a + b) (headV (braidBox F o a b) K)).m x := by
    intro x hx
    rw [mate_crossOps, m_top_cases hj (a + b) _ hx,
      m_top_cases hj (b + a) K (by unfold blockUp; split_ifs <;> omega)]
    simp only [blockUp]
    split_ifs <;> omega
  refine ⟨hn.trans (n_top (a + b) _).symm, fun x hx => hm x (hn ▸ hx), fun L hL => ?_⟩
  rw [hn] at hL
  obtain ⟨ps, t, rfl, hps⟩ := exists_pairsLine hj (a + b) (headV (braidBox F o a b) K)
    (L := L) ⟨hL.1, fun x hx => by rw [← hm x hx]; exact hL.2 x hx⟩
  obtain ⟨ps, qs, rfl, ha, hb⟩ : ∃ ps' qs, ps = ps' ++ qs ∧ ps'.length = a ∧ qs.length = b :=
    ⟨ps.take a, ps.drop a, (List.take_append_drop a ps).symm, by simp; omega, by simp; omega⟩
  subst ha hb
  obtain ⟨Φ, hΦ⟩ := exists_legs j ps
  obtain ⟨Ψ, hΨ⟩ := exists_legs j qs
  rw [show pairsLine (ps ++ qs) ++ t = pairsLine ps ++ (pairsLine qs ++ t) by
    simp [pairsLine, List.flatMap_append]]
  have hT : (top j (ps.length + qs.length) (headV (braidBox F o ps.length qs.length) K)).val
      (pairsLine ps ++ (pairsLine qs ++ t)) =
        pullW [⟨pairsLine ps, .coupon Ψ, t⟩, ⟨[], .coupon Φ, coendLine F qs.length ++ t⟩]
          (headV (braidBox F o ps.length qs.length) K) (pairsLine ps ++ (pairsLine qs ++ t)) := by
    refine (hΨ ps.length _ _ t (length_pairsLine ps)).trans ?_
    simp only [pullW_cons, pullW_nil]
    refine pre_congr _ ?_
    have := hΦ 0 (headV (braidBox F o ps.length qs.length) K) [] (coendLine F qs.length ++ t) rfl
    rw [Nat.zero_add] at this
    simpa [Slice.tgt, Generator.tgt, top] using this
  have hS : (top j (qs.length + ps.length) K).val (pairsLine qs ++ (pairsLine ps ++ t)) =
      pullW [⟨pairsLine qs, .coupon Φ, t⟩, ⟨[], .coupon Ψ, coendLine F ps.length ++ t⟩] K
        (pairsLine qs ++ (pairsLine ps ++ t)) := by
    refine (hΦ qs.length _ _ t (length_pairsLine qs)).trans ?_
    simp only [pullW_cons, pullW_nil]
    refine pre_congr _ ?_
    have := hΨ 0 K [] (coendLine F ps.length ++ t) rfl
    rw [Nat.zero_add] at this
    simpa [Slice.tgt, Generator.tgt, top] using this
  have hB : IsPath (pairsLine ps ++ (pairsLine qs ++ t))
      ((braidWord (Coupon := Box C) o (pairsLine ps) (pairsLine qs)).map (Slice.whisker · [] t))
      (pairsLine qs ++ (pairsLine ps ++ t)) := by
    have := (isPath_braidWord (Coupon := Box C) o (pairsLine ps) (pairsLine qs)).whisker [] t
    simpa using this
  have hV : (run j α h (crossOps o 0 (2 * ps.length) (2 * qs.length))
      (top j (qs.length + ps.length) K)).val (pairsLine ps ++ (pairsLine qs ++ t)) =
      pullW ((braidWord o (pairsLine ps) (pairsLine qs)).map (Slice.whisker · [] t))
        (top j (qs.length + ps.length) K).val (pairsLine ps ++ (pairsLine qs ++ t)) := by
    have := val_crossOps (j := j) (α := α) (h := h) o (pairsLine ps)
      (top j (qs.length + ps.length) K) [] (pairsLine qs) t
    rw [length_pairsLine, length_pairsLine] at this
    exact this
  rw [hV, hT, pullW_congr hB hS, pullW_run]
  have e := pullW_eq_of_evalEq (same_legs_braid (F := F) o Φ Ψ) [] t
    (L := pairsLine ps ++ (pairsLine qs ++ t))
    (t := coendLine F qs.length ++ (coendLine F ps.length ++ t))
    (t' := coendLine F qs.length ++ (coendLine F ps.length ++ t))
    (by
      rw [List.map_append]
      refine IsPath.append hB ?_
      simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
    (by
      rw [List.map_append]
      refine IsPath.append (t := coendLine F ps.length ++ (coendLine F qs.length ++ t))
        (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt]) ?_
      have := (isPath_braidWord (Coupon := Box C) o (coendLine F ps.length)
        (coendLine F qs.length)).whisker [] t
      simpa only [List.nil_append, List.append_assoc] using this) K
  simp only [List.map_append, List.map_cons, List.map_nil, Slice.whisker, List.nil_append] at e ⊢
  refine e.trans ?_
  rw [pullW_append]
  refine pullW_congr (t := coendLine F ps.length ++ (coendLine F qs.length ++ t))
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) ?_
  simp only [headV]
  have hd : (coendLine F ps.length ++ (coendLine F qs.length ++ t)).drop
      (coendLine F (ps.length + qs.length)).length = t := by
    rw [coendLine_add, ← List.append_assoc, List.drop_left]
  rw [hd]
  have hb : braidBox F o ps.length qs.length =
      eqToHom (congrArg lineObj (coendLine_add F ps.length qs.length)) ≫
        evalPath id boxMap (braidWord (Coupon := Box C) o (coendLine F ps.length)
          (coendLine F qs.length)) (isPath_braidWord o _ _) ≫
        eqToHom (congrArg lineObj (coendLine_add F qs.length ps.length).symm) := by
    refine Eq.trans ?_ (congrArg (fun z => eqToHom (congrArg lineObj
      (coendLine_add F ps.length qs.length)) ≫ z ≫ eqToHom (congrArg lineObj
        (coendLine_add F qs.length ps.length).symm))
      (eval_crossingDiagram id boxMap o (coendLine F ps.length) (coendLine F qs.length)).symm)
    simp [braidBox, lineSplit]
  rw [hb, pullW_cast (coendLine_add F ps.length qs.length)
    (coendLine_add F qs.length ps.length).symm]
  refine eq_of_line_eq (L' := [] ++ ((coendLine F ps.length ++ coendLine F qs.length) ++ t))
    (List.append_assoc _ _ _).symm ?_
  exact pullW_merge _ [] t K

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem tensorBox_comp {g g' g'' k k' k'' : ℕ} (G : Box C (coendLine F g) (coendLine F g'))
    (G' : Box C (coendLine F k) (coendLine F k'))
    (H : Box C (coendLine F g') (coendLine F g''))
    (H' : Box C (coendLine F k') (coendLine F k'')) :
    (tensorBox G G' ≫ tensorBox H H' : Box C (coendLine F (g + k)) (coendLine F (g'' + k''))) =
      tensorBox (G ≫ H : Box C (coendLine F g) (coendLine F g''))
        (G' ≫ H' : Box C (coendLine F k) (coendLine F k'')) := by
  simp [tensorBox, tensorHom_comp_tensorHom_assoc]

omit [Canon.RibbonCategory C] [HasZeroMorphisms C] in
/-- The braidings carry a morphism from the left factor to the right one. -/
theorem braidBox_conj (g : ℕ) {k k' : ℕ} (G' : Box C (coendLine F k) (coendLine F k')) :
    ((braidBox F false g k ≫
        tensorBox G' (𝟙 (lineObj (coendLine F g)) : Box C (coendLine F g) (coendLine F g))) ≫
        braidBox F true k' g : Box C (coendLine F (g + k)) (coendLine F (g + k'))) =
      tensorBox (𝟙 (lineObj (coendLine F g)) : Box C (coendLine F g) (coendLine F g)) G' := by
  simp [braidBox, tensorBox, overUnder]

/-- A diagram keeps its value beside further pairs on the left. -/
theorem IsValue.tensorLeft (hj : IsRightDualCoend F j) (hrev : IsReversalFixed j α) {k k' : ℕ}
    {f : KirbyDiagram (2 * k) (2 * k')} {G' : Box C (coendLine F k) (coendLine F k')}
    (e : IsValue j α h k k' (ops f 0) G') (g : ℕ) :
    IsValue j α h (g + k) (g + k') (ops f (2 * g))
      (tensorBox (𝟙 (lineObj (coendLine F g)) : Box C (coendLine F g) (coendLine F g)) G') := by
  have hv := ((isValue_crossOps (α := α) (h := h) hj false g k).append hj
    (e.tensorRight hj g)).append hj (isValue_crossOps hj true k' g)
  rw [braidBox_conj] at hv
  refine hv.congr hj ?_
  have hn : 2 * (g + k') = 0 + (2 * g + 2 * k') + 0 := by omega
  have e₁ := sim_crossing_natural (h := h) hj hrev f (KirbyDiagram.id (2 * g)) 0 0
  simp only [ops, List.append_nil, List.nil_append, Nat.zero_add, Nat.add_zero] at e₁
  rw [← Nat.mul_add] at e₁
  have e₂ := sim_inv_crossing (h := h) hj hrev (2 * k) (2 * g) 0 0
  simp only [ops, Nat.zero_add, Nat.add_zero] at e₂
  obtain ⟨hf, hf'⟩ := ops_ok_of_eq f (o := 2 * g) (r := 0) (n := 2 * (g + k')) (by omega)
  obtain ⟨hc, -⟩ := crossOps_ok_of_le (o := false) (i := 0) (a := 2 * g) (b := 2 * k)
    (n := 2 * g + 2 * k) (by omega)
  have k₂ := Sim.right hj hf (hf'.trans (Nat.add_zero _)) e₂
  have k₁ := e₁.left hj (w := crossOps false 0 (2 * g) (2 * k)) (m := 2 * g + 2 * k)
    (by rw [e₁.width, widthW_append, hf', Nat.add_zero, (crossOps_ok_of_le (by omega)).2]) hc
  simp only [List.append_assoc, List.nil_append] at k₁ k₂ ⊢
  exact k₁.trans k₂

/-- The value of two diagrams side by side is the tensor product of their values. -/
theorem IsValue.tensor (hj : IsRightDualCoend F j) (hrev : IsReversalFixed j α) {g g' k k' : ℕ}
    {f : KirbyDiagram (2 * g) (2 * g')} {f' : KirbyDiagram (2 * k) (2 * k')}
    {G : Box C (coendLine F g) (coendLine F g')} {G' : Box C (coendLine F k) (coendLine F k')}
    (e : IsValue j α h g g' (ops f 0) G) (e' : IsValue j α h k k' (ops f' 0) G') :
    IsValue j α h (g + k) (g' + k') (ops (f.tensor f') 0) (tensorBox G G') := by
  have hv := (e.tensorRight hj k).append hj (e'.tensorLeft hj hrev g')
  rw [tensorBox_comp, Category.comp_id, Category.id_comp] at hv
  simpa only [ops, Nat.zero_add] using hv

end Kirby.KL
