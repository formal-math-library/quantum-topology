/-
The values of the small structure morphisms of the handle.
-/
import Canon.Kirby.HandlebodyGenerators
import Canon.Kirby.KerlerLyubashenko.Proofs.BundleKink
import Canon.Kirby.KerlerLyubashenko.Proofs.CancelPair
import Canon.Kirby.KerlerLyubashenko.Proofs.EndAction
import Canon.Kirby.KerlerLyubashenko.Proofs.Factor
import Canon.Kirby.KerlerLyubashenko.Proofs.Passing
import Canon.Lyubashenko.Proofs.Contraction.KinkValue

/-!
# Values of small diagrams

The diagrams of the unit, the counit, the integral form and element and the ribbon morphism of the
handle carry top states to top states along the maps of the end, read through an isomorphism `e`
of the end with the coend that is the action on the point of the coend.

## Main results

* `Kirby.KL.isValue_unit`, `Kirby.KL.isValue_cointegral`, `Kirby.KL.isValue_counit`,
  `Kirby.KL.isValue_integral`, `Kirby.KL.isValue_ribbon`.
-/

open CategoryTheory MonoidalCategory Limits ExactPairing
open Canon Canon.SlicedTangle TensorCat
open Lyubashenko.Contraction CategoryTheory.RibbonCategory.EndConstruction

noncomputable section

namespace Kirby.KL

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {h : 𝟭 C ⟶ 𝟭 C}

/-- A word at the head of a line is the coupon of its value. -/
theorem pullW_word_head {s t : List (TangleEnd C)} {w : List (Sl C)} (p : IsPath s w t)
    (r : List (TangleEnd C)) (K : Val C) :
    pullW (w.map (Slice.whisker · [] r)) K (s ++ r) =
      pullW [⟨[], .coupon (show Box C s t from evalPath id boxMap w p), r⟩] K (s ++ r) := by
  refine (pullW_of_isPath (p.whisker [] r) K).trans ?_
  rw [evalPath_whisker id boxMap [] r p]
  exact (pullW_singleton_src
    (⟨[], .coupon (show Box C s t from evalPath id boxMap w p), r⟩ : Sl C) K).symm

/-- The leg before a morphism out of the coend is one coupon. -/
theorem pullW_leg_headV {t : List (TangleEnd C)} (G : Box C (coendLine F 1) t) (X : C)
    (r : List (TangleEnd C)) (K : Val C) :
    pullW [legS j [] r true X] (headV G K) (pairLine true X X ++ r) =
      pullW [⟨[], .coupon (show Box C (pairLine true X X) t from legBox j true X ≫ G), r⟩] K
        (pairLine true X X ++ r) := by
  refine Eq.trans (pullW_congr (t := (F, true) :: r)
    (show IsPath (pairLine true X X ++ r) [legS j [] r true X] ((F, true) :: r) from ⟨rfl, rfl⟩)
    (K' := fun L => pullW [⟨[], .coupon G, r⟩] K L) ?_) ((pullW_run _ _ _ _).trans
      (pullW_coupon_comp [] r (legBox j true X) G K).symm)
  rfl

/-- A state of one pair is a top state as soon as it is one on upward colours. -/
theorem eqv_top_one (hj : IsRightDualCoend F j) {s : St C} (hs : Good s) (hn : s.n = 2)
    (hm : s.m 0 = 1) {K : Val C}
    (hval : ∀ (X : C) (r : List (TangleEnd C)),
      s.val (pairLine true X X ++ r) = pullW [legS j [] r true X] K (pairLine true X X ++ r)) :
    Eqv s (top j 1 K) := by
  obtain ⟨K₁, e⟩ := hs.exists_eqv_top hj 1 hn fun i hi => by
    obtain rfl : i = 0 := by omega
    exact hm
  refine e.trans (top_congr hj fun t => ?_)
  refine IsLift.ext hj (l := []) (r := t) (d := true) (K := s.val) (fun X => ?_)
    (fun X => (hval X t).symm)
  have hfit : Fit s.n s.m ([] ++ (pairLine true X X ++ t)) := by
    refine ⟨by simp [hn], fun x hx => ?_⟩
    rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
    · simp [hm, TangleEnd.flip]
    · rw [show s.m 1 = 0 by rw [← hm]; exact hs.pairing.inv 0 (by omega)]
      simp [TangleEnd.flip]
  refine Eq.trans ?_ (e.val_eq _ hfit).symm
  have := val_top_succ (j := j) 0 K₁ (p := []) rfl (X, true) t
  rw [pairLeg_up] at this
  exact this.symm

/-- A word that leaves one pair has as value what it is on upward colours. -/
theorem isValue_of_pair (hj : IsRightDualCoend F j) {g' : ℕ} {w : List Op}
    {G : Box C (coendLine F 1) (coendLine F g')} (hok : OkW w (2 * g'))
    (hn : widthW w (2 * g') = 2) (hm : ∀ K, (run j α h w (top j g' K)).m 0 = 1)
    (hval : ∀ (K : Val C) (X : C) (r : List (TangleEnd C)),
      (run j α h w (top j g' K)).val (pairLine true X X ++ r) =
        pullW [⟨[], .coupon (show Box C (pairLine true X X) (coendLine F g') from
          legBox j true X ≫ G), r⟩] K (pairLine true X X ++ r)) :
    IsValue j α h 1 g' w G :=
  ⟨hok, fun K => eqv_top_one hj ((good_top hj g' K).run hj (by rw [n_top]; exact hok))
    (by rw [n_run, n_top, hn]) (hm K)
    fun X r => (hval K X r).trans (pullW_leg_headV G X r K).symm⟩

/-- A word that leaves no end has as value what it is on every line. -/
theorem isValue_of_empty {g' : ℕ} {w : List Op} {G : Box C (coendLine F 0) (coendLine F g')}
    (hok : OkW w (2 * g')) (hn : widthW w (2 * g') = 0)
    (hval : ∀ (K : Val C) (r : List (TangleEnd C)),
      (run j α h w (top j g' K)).val r = pullW [⟨[], .coupon G, r⟩] K r) :
    IsValue j α h 0 g' w G :=
  ⟨hok, fun K => ⟨by rw [n_run, n_top, hn]; rfl,
    fun x hx => by rw [n_run, n_top, hn] at hx; omega,
    fun r _ => by simpa [top, headV] using hval K r⟩⟩

/-- The closing of the pair of one top leg puts in the point. -/
theorem closeV_leg (hj : IsRightDualCoend F j) {t : List (TangleEnd C)}
    (G : Box C (coendLine F 1) t) {K K' : Val C} (r : List (TangleEnd C))
    (hK : ∀ X : C, K' (pairLine true X X ++ r) =
      pullW [⟨[], .coupon (show Box C (pairLine true X X) t from legBox j true X ≫ G), r⟩] K
        (pairLine true X X ++ r)) :
    closeV j α 0 true K' r =
      pullW [⟨[], .coupon (show Box C [] t from (α ≫ (ρ_ F).inv) ≫ G), r⟩] K r := by
  refine (closeV_eq (α := α) hj (l := []) (r := r) (H := headV G K)
    (fun X => (pullW_leg_headV G X r K).trans (hK X).symm)).trans ?_
  refine (pullW_congr (show IsPath r [pointS [] r α] ((F, true) :: r) from ⟨rfl, rfl⟩)
    (K' := fun L => pullW [⟨[], .coupon G, r⟩] K L) ?_).trans ((pullW_run _ _ _ _).trans
      (pullW_coupon_comp [] r (show lineObj [] ⟶ lineObj [(F, true)] from α ≫ (ρ_ F).inv) G K).symm)
  rfl

variable [CategoryTheory.RibbonCategory C] {E : CategoryTheory.RibbonCategory.LyubashenkoEnd C}
  (hj : IsRightDualCoend F j) (e : E.obj ≅ F)

include hj

/-- The unit: an arc that closes on itself puts in the point. -/
theorem isValue_unit (hψ : actOn hj E α = e.hom) :
    IsValue j α h 0 1 (ops KirbyDiagram.cup 0)
      (show lineObj (coendLine F 0) ⟶ lineObj (coendLine F 1) from E.one ≫ (oneIso e).hom) := by
  refine isValue_of_empty ⟨show 0 + 1 < 2 by omega, trivial⟩ rfl fun K r => ?_
  have hG : (α ≫ (ρ_ F).inv) ≫ 𝟙 (F ⊗ 𝟙_ C) = E.one ≫ e.hom ≫ (ρ_ F).inv := by
    rw [← hψ, reassoc_of% one_actOn hj E α, Category.comp_id]
  refine Eq.trans ?_ (congrFun (congrArg (fun f : lineObj ([] : List (TangleEnd C)) ⟶
    lineObj [(F, true)] => pullW [(⟨[], .coupon f, r⟩ : Sl C)] K) hG) r)
  exact closeV_leg hj (𝟙 _) r fun X => by
    have := val_top_succ (j := j) 0 K (p := []) rfl (X, true) r
    rw [pairLeg_up] at this
    refine this.trans (congrFun (congrArg (fun f : lineObj (pairLine true X X) ⟶ lineObj [(F, true)]
      => pullW [(⟨[], .coupon f, r⟩ : Sl C)] K) (Category.comp_id _).symm) _)

/-- The integral form: a maximum. -/
theorem isValue_integral (l : E.obj ⟶ 𝟙_ C)
    (hl : ∀ X : C, legU j X ≫ e.inv ≫ l = Canon.RibbonCategory.leftEvaluation X) :
    IsValue j α h 1 0 (ops KirbyDiagram.cap 0)
      (show lineObj (coendLine F 1) ⟶ lineObj (coendLine F 0) from (oneIso e).inv ≫ l) := by
  refine isValue_of_pair hj ⟨le_rfl, trivial⟩ rfl (fun K => rfl) fun K X r => ?_
  show pre (capS ([] ++ (X, true) :: (X, false) :: r) ([] : List (TangleEnd C)).length) K _ = _
  rw [capS_append, pre_gen]
  refine congrFun (congrArg (fun f : lineObj (pairLine true X X) ⟶ lineObj [] =>
    pullW [(⟨[], .coupon f, r⟩ : Sl C)] K) ?_) _
  show X ◁ (ρ_ (Xᘁ : C)).hom ≫ Canon.RibbonCategory.leftEvaluation X = _
  rw [← pairLeg_up, pairLeg_up_eq, ← hl]
  change _ = (X ◁ (ρ_ (Xᘁ : C)).hom ≫ legU j X ≫ (ρ_ F).inv) ≫ ((ρ_ F).hom ≫ e.inv) ≫ l
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The counit: a maximum through a dotted unknot. -/
theorem isValue_counit
    (h8 : ∀ X Y : C, legU j X ≫ e.inv ≫ E.π Y =
      ((ρ_ (X ⊗ (Xᘁ : C))).inv ≫ (X ⊗ (Xᘁ : C)) ◁ η_ Y (Yᘁ : C)) ⊗≫
        (X ◁ (show (Xᘁ : C) ⊗ Y ⟶ (Xᘁ : C) ⊗ Y from h.app _)) ▷ (Yᘁ : C) ⊗≫
          Canon.RibbonCategory.leftEvaluation X ▷ (Y ⊗ (Yᘁ : C)) ≫
            (λ_ (Y ⊗ (Yᘁ : C))).hom) :
    IsValue j α h 1 0 (ops (((KirbyDiagram.id 1).tensor (KirbyDiagram.ring 1)).comp
      KirbyDiagram.cap) 0)
      (show lineObj (coendLine F 1) ⟶ lineObj (coendLine F 0) from (oneIso e).inv ≫ E.counit) := by
  refine isValue_of_pair hj ⟨show 1 + 1 ≤ 2 from le_rfl, le_rfl, trivial⟩ rfl (fun K => rfl)
    fun K X r => ?_
  show pre (ringS h (pairLine true X X ++ r) ([(X, true)] : List (TangleEnd C)).length
    ([(X, false)] : List (TangleEnd C)).length) (fun L => pre (capS L 0) K L) _ = _
  rw [show pairLine true X X ++ r = [(X, true)] ++ ([(X, false)] ++ r) from rfl, ringS_append]
  have p : IsPath (pairLine true X X) [(natS h [(X, false)]).whisker [(X, true)] [],
      ⟨[], .cap (X, true), []⟩] [] :=
    ⟨rfl, rfl, rfl⟩
  refine Eq.trans ?_ ((pullW_word_head p r K).trans (congrFun (congrArg
    (fun f : lineObj (pairLine true X X) ⟶ lineObj [] =>
      pullW [(⟨[], .coupon f, r⟩ : Sl C)] K) ?_) _))
  · exact pre_congr _ rfl
  let n : (Xᘁ : C) ⟶ (Xᘁ : C) := h.app _
  have hn : (show (Xᘁ : C) ⊗ 𝟙_ C ⟶ (Xᘁ : C) ⊗ 𝟙_ C from h.app _) =
      (ρ_ (Xᘁ : C)).hom ≫ n ≫ (ρ_ (Xᘁ : C)).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact (h.naturality (ρ_ (Xᘁ : C)).hom).symm
  have key : legU j X ≫ e.inv ≫ E.counit =
      X ◁ n ≫ Canon.RibbonCategory.leftEvaluation X := by
    have := @isIso_coevaluation_unit C _ _ _ (RightRigidCategory.rightDual (𝟙_ C)).exact
    have h₁ := h8 X (𝟙_ C)
    rw [E.counit_π, hn] at h₁
    refine (cancel_mono (@ExactPairing.coevaluation C _ _ (𝟙_ C) _
      (RightRigidCategory.rightDual (𝟙_ C)).exact)).1 ?_
    simp only [Category.assoc]
    refine h₁.trans ?_
    calc _ = 𝟙 _ ⊗≫ ((X ⊗ (Xᘁ : C)) ◁ (@ExactPairing.coevaluation C _ _ (𝟙_ C) _
            (RightRigidCategory.rightDual (𝟙_ C)).exact) ≫
          (X ◁ n ≫ Canon.RibbonCategory.leftEvaluation X) ▷ _) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  rw [← pairLeg_up, pairLeg_up_eq]
  change 𝟙 (endsObject _root_.id (pairLine true X X)) ≫
      Slice.eval _root_.id boxMap ((natS h [(X, false)]).whisker [(X, true)] []) ≫
      𝟙 (endsObject _root_.id [(X, true), (X, false)]) ≫
      Slice.eval _root_.id boxMap ⟨[], .cap (X, true), []⟩ ≫ 𝟙 (endsObject _root_.id []) =
    (X ◁ (ρ_ (Xᘁ : C)).hom ≫ legU j X ≫ (ρ_ F).inv) ≫ ((ρ_ F).hom ≫ e.inv) ≫ E.counit
  simp only [Category.assoc, Iso.inv_hom_id_assoc, key]
  simp only [natS, Slice.whisker, boxMap, Slice.eval, padEnds, Generator.eval, capMap,
    Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append,
    tensorList_cons, tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  dsimp [endObject, TangleEnd.flip]
  rw [show h.app _ = _ from hn]
  monoidal

/-- The integral element: an arc that closes on itself through a dotted unknot. -/
theorem isValue_cointegral (hψ : actOn hj E α = e.hom) (L : 𝟙_ C ⟶ E.obj)
    (hL : ∀ Y : C, L ≫ E.π Y = η_ Y (Yᘁ : C) ≫ h.app Y ▷ (Yᘁ : C))
    (hturn : ∀ (U V : C) (p : U ⊗ V ⟶ 𝟙_ C), h.app U ▷ V ≫ p = U ◁ h.app V ≫ p) :
    IsValue j α h 0 1 (ops (KirbyDiagram.cup.comp
      ((KirbyDiagram.id 1).tensor (KirbyDiagram.ring 1))) 0)
      (show lineObj (coendLine F 0) ⟶ lineObj (coendLine F 1) from L ≫ (oneIso e).hom) := by
  refine isValue_of_empty ⟨show 0 + 1 < 2 by omega, show 1 + 1 ≤ 2 from le_rfl, trivial⟩ rfl
    fun K r => ?_
  let G : Box C (coendLine F 1) (coendLine F 1) :=
    (ρ_ F).hom ≫ strandMap hj h ≫ (ρ_ F).inv
  have hG : (α ≫ (ρ_ F).inv) ≫ (ρ_ F).hom ≫ strandMap hj h ≫ (ρ_ F).inv =
      L ≫ e.hom ≫ (ρ_ F).inv := by
    rw [← hψ, reassoc_of% comp_actOn hj E L α h hL, Category.assoc, Iso.inv_hom_id_assoc]
  refine Eq.trans ?_ (congrFun (congrArg (fun f : lineObj ([] : List (TangleEnd C)) ⟶
    lineObj [(F, true)] => pullW [(⟨[], .coupon f, r⟩ : Sl C)] K) hG) r)
  refine closeV_leg hj G r fun X => ?_
  show pre (ringS h (pairLine true X X ++ r) ([(X, true)] : List (TangleEnd C)).length
    ([(X, false)] : List (TangleEnd C)).length) (top j 1 K).val _ = _
  rw [show pairLine true X X ++ r = [(X, true)] ++ ([(X, false)] ++ r) from rfl, ringS_append]
  have p : IsPath (pairLine true X X) [(natS h [(X, false)]).whisker [(X, true)] [],
      ⟨[], .coupon (legBox j true X), []⟩] [(F, true)] :=
    ⟨rfl, rfl, rfl⟩
  refine Eq.trans ?_ ((pullW_word_head p r K).trans (congrFun (congrArg
    (fun f : lineObj (pairLine true X X) ⟶ lineObj [(F, true)] =>
      pullW [(⟨[], .coupon f, r⟩ : Sl C)] K) ?_) _))
  · refine pre_congr _ ?_
    have := val_top_succ (j := j) 0 K (p := []) rfl (X, true) r
    rw [pairLeg_up] at this
    exact this
  rw [← pairLeg_up, pairLeg_up_eq]
  let n : (Xᘁ : C) ⟶ (Xᘁ : C) := h.app _
  have hn : (show (Xᘁ : C) ⊗ 𝟙_ C ⟶ (Xᘁ : C) ⊗ 𝟙_ C from h.app _) =
      (ρ_ (Xᘁ : C)).hom ≫ n ≫ (ρ_ (Xᘁ : C)).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact (h.naturality (ρ_ (Xᘁ : C)).hom).symm
  change 𝟙 (endsObject _root_.id (pairLine true X X)) ≫
      Slice.eval _root_.id boxMap ((natS h [(X, false)]).whisker [(X, true)] []) ≫
      𝟙 (endsObject _root_.id [(X, true), (X, false)]) ≫
      Slice.eval _root_.id boxMap ⟨[], .coupon (show Box C (pairLine true X X) [(F, true)] from
        X ◁ (ρ_ (Xᘁ : C)).hom ≫ legU j X ≫ (ρ_ F).inv), []⟩ ≫
      𝟙 (endsObject _root_.id [(F, true)]) =
    (X ◁ (ρ_ (Xᘁ : C)).hom ≫ legU j X ≫ (ρ_ F).inv) ≫ (ρ_ F).hom ≫ strandMap hj h ≫ (ρ_ F).inv
  simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% legU_strandMap hj h X]
  simp only [natS, Slice.whisker, boxMap, Slice.eval, padEnds, Generator.eval,
    Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append,
    tensorList_cons, tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  dsimp [endObject, TangleEnd.flip]
  rw [show h.app _ = _ from hn]
  calc _ = 𝟙 _ ⊗≫ ((X ◁ n) ≫ legU j X) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [show n = rightAdjointMate (h.app X) from app_rightDual hturn X, ← legU_natural hj]
      monoidal

/-- The twist as a natural endomorphism of the identity. -/
def twistEnd : 𝟭 C ⟶ 𝟭 C where
  app X := (BalancedCategory.twist X).hom
  naturality _ _ f := BalancedCategory.twist_naturality f

/-- The ribbon morphism: a curl. -/
theorem isValue_ribbon (hψ : actOn hj E α = e.hom)
    (hθ : ∀ X : C, Canon.RibbonCategory.twist X = BalancedCategory.twist X) :
    IsValue j α h 1 1 (ops ((KirbyDiagram.bundleKink true 1).tensor (KirbyDiagram.id 1)) 0)
      (show lineObj (coendLine F 1) ⟶ lineObj (coendLine F 1) from
        (oneIso e).inv ≫ E.ribbon.hom ≫ (oneIso e).hom) := by
  have hops : ops ((KirbyDiagram.bundleKink true 1).tensor (KirbyDiagram.id 1)) 0 =
      kinkOps true 0 1 := by
    rw [ops, ops_bundleKink_eq true 0 1 (by omega)]
    exact List.append_nil _
  rw [hops]
  have hok : OkW (kinkOps true 0 1) 2 ∧ widthW (kinkOps true 0 1) 2 = 2 := by
    rw [← ops_bundleKink_eq true 0 1 (by omega)]
    exact ops_ok (KirbyDiagram.bundleKink true 1) 0 1
  refine isValue_of_pair hj hok.1 hok.2 (fun K => ?_) fun K X r => ?_
  · rw [kink_mate (j := j) (α := α) (h := h) true (by omega) (good_top hj 1 K).pairing
      (by rw [n_top]; omega) 0 (by rw [n_top]; omega)]
    exact m_top 1 K (i := 0) (by omega)
  have hfit : Fit (top j 1 K).n (top j 1 K).m
      ([] ++ ([(X, true)] ++ (X, false) :: r)) := by
    rw [n_top, m_top_succ]
    exact fit_capM (pairing_top hj 0 K) (p := []) rfl
      ⟨le_rfl, fun x hx => absurd hx (Nat.not_lt_zero _)⟩ (X, true) r
  refine (kink_read (j := j) (α := α) (h := h) true (s := [(X, true)]) (l := [])
    (r := (X, false) :: r)
    (by simp) (good_top hj 1 K).pairing (by rw [n_top]; simp) hfit).trans ?_
  have p : IsPath (pairLine true X X) ((kinkW true [(X, true)]).map
      (Slice.whisker · [] [(X, false)]) ++ [⟨[], .coupon (legBox j true X), []⟩]) [(F, true)] :=
    ((isPath_kinkW true [(X, true)]).whisker [] [(X, false)]).append ⟨rfl, rfl⟩
  refine Eq.trans ?_ ((pullW_word_head p r K).trans (congrFun (congrArg
    (fun f : lineObj (pairLine true X X) ⟶ lineObj [(F, true)] =>
      pullW [(⟨[], .coupon f, r⟩ : Sl C)] K) ?_) _))
  · rw [List.map_append, List.map_map, pullW_append]
    rw [show ((Slice.whisker · [] r) ∘ (Slice.whisker · [] [(X, false)])) =
        fun x : Sl C => x.whisker [] ((X, false) :: r) from funext fun x => by simp [Slice.whisker]]
    refine pullW_congr ((isPath_kinkW true [(X, true)]).whisker [] ((X, false) :: r)) ?_
    have := val_top_succ (j := j) 0 K (p := []) rfl (X, true) r
    rw [pairLeg_up] at this
    exact this
  have ek : evalPath _root_.id boxMap ((kinkW true [(X, true)]).map
      (Slice.whisker · [] [(X, false)])) ((isPath_kinkW true [(X, true)]).whisker [] [(X, false)]) =
      padEnds _root_.id [] [(X, false)] (s := [(X, true)]) (t := [(X, true)])
        ((Canon.RibbonCategory.twist X).hom ▷ 𝟙_ C) :=
    (evalPath_whisker _root_.id boxMap [] [(X, false)] (isPath_kinkW true [(X, true)]) _).trans
      (congrArg (padEnds _root_.id [] [(X, false)]) (evalPath_kinkWord true X))
  rw [evalPath_append _root_.id boxMap ((isPath_kinkW true [(X, true)]).whisker [] [(X, false)])
    (show IsPath (pairLine true X X) [(⟨[], .coupon (legBox j true X), []⟩ : Sl C)] [(F, true)] from
      ⟨rfl, rfl⟩), ek, ← pairLeg_up, pairLeg_up_eq]
  change padEnds _root_.id [] [(X, false)] (s := [(X, true)]) (t := [(X, true)])
        ((Canon.RibbonCategory.twist X).hom ▷ 𝟙_ C) ≫
      𝟙 (endsObject _root_.id (pairLine true X X)) ≫
        Slice.eval _root_.id boxMap ⟨[], .coupon (show Box C (pairLine true X X) [(F, true)] from
          X ◁ (ρ_ (Xᘁ : C)).hom ≫ legU j X ≫ (ρ_ F).inv), []⟩ ≫
        𝟙 (endsObject _root_.id [(F, true)]) =
    (X ◁ (ρ_ (Xᘁ : C)).hom ≫ legU j X ≫ (ρ_ F).inv) ≫
      ((ρ_ F).hom ≫ e.inv) ≫ E.ribbon.hom ≫ e.hom ≫ (ρ_ F).inv
  rw [← hψ, reassoc_of% ribbon_actOn hj E α twistEnd (fun _ => rfl), hψ]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% legU_strandMap hj twistEnd X]
  rw [show twistEnd.app X = (Canon.RibbonCategory.twist X).hom from (congrArg Iso.hom (hθ X)).symm]
  simp only [boxMap, Slice.eval, padEnds, Generator.eval,
    Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append,
    tensorList_cons, tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  dsimp [endObject, TangleEnd.flip]
  monoidal

end Kirby.KL
