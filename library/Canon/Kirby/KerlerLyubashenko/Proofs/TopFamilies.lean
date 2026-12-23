/-
The families of top states.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.Top

/-!
# Families above top states

A top state is natural in the strands beyond its ends, and it determines its family on the lines
that begin with its copies of the coend.

## Main results

* `Kirby.KL.top_along`: a coupon beyond the copies of the coend passes the legs.
* `Kirby.KL.top_inj`: a top state determines its family.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

/-- A pair at the end of a line that fits gives a line that fits. -/
theorem fit_capM {κ : Type u} {n : ℕ} {m : ℕ → ℕ} (hm : Pairing n m) {p : List (TangleEnd κ)}
    (hp : p.length = n) (hfit : Fit n m p) (c : TangleEnd κ) (r : List (TangleEnd κ)) :
    Fit (n + 2) (capM n m) (p ++ c :: c.flip :: r) := by
  subst hp
  refine ⟨by simp, fun x hx => ?_⟩
  rcases lt_trichotomy x p.length with hlt | rfl | hgt
  · have h₁ := hm.lt x hlt
    simp only [capM, if_neg (show x ≠ p.length by omega), if_neg (show x ≠ p.length + 1 by omega),
      del2, if_pos hlt, ins2, if_pos h₁]
    rw [List.getElem?_append_left h₁, List.getElem?_append_left hlt]
    exact hfit.2 x hlt
  · simp [capM]
  · obtain rfl : x = p.length + 1 := by omega
    simp [capM]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {h : 𝟭 C ⟶ 𝟭 C}

/-- The last pair of a line that fits below one more pair. -/
theorem exists_lastPair {κ : Type u} {n : ℕ} {m : ℕ → ℕ} {L : List (TangleEnd κ)}
    (hm : Pairing n m) (hL : Fit (n + 2) (capM n m) L) : ∃ p c r,
      L = p ++ c :: c.flip :: r ∧ p.length = n ∧ Fit n m p := by
  have hl := hL.1
  have hd := Fit.capEnds le_rfl hL
  have he := Fit.erase2 le_rfl hL
  have hp : (L.take n).length = n := by simp; omega
  refine ⟨L.take n, L[n], L.drop (n + 2), ?_, hp, ?_⟩
  · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hd
    simp only [Option.map_some, Option.some.injEq] at hd
    rw [← hd, List.getElem_cons_drop, List.getElem_cons_drop, List.take_append_drop]
  · exact (fit_append hm hp (L.drop (n + 2))).1 he

theorem pairing_top (hj : IsRightDualCoend F j) (g : ℕ) (K : Val C) :
    Pairing (2 * g) (top j g K).m := n_top (j := j) g K ▸ (good_top hj g K).pairing

theorem m_top_succ (g : ℕ) (K : Val C) :
    (top j (g + 1) K).m = capM (2 * g) (top j g K).m := by
  show capM (top j g K).n (top j g K).m = _
  rw [n_top]

theorem m_top_congr : ∀ (g : ℕ) (K K' : Val C), (top j g K).m = (top j g K').m
  | 0, _, _ => rfl
  | g + 1, K, K' => by rw [m_top_succ, m_top_succ, m_top_congr g K K']

theorem m_top : ∀ (g : ℕ) (K : Val C) {i : ℕ}, i < g → (top j g K).m (2 * i) = 2 * i + 1
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | g + 1, K, i, hi => by
    rw [m_top_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · simp only [capM, if_neg (show 2 * i ≠ 2 * g by omega),
        if_neg (show 2 * i ≠ 2 * g + 1 by omega), del2,
        if_pos (show 2 * i < 2 * g by omega), m_top g K hi, ins2,
        if_pos (show 2 * i + 1 < 2 * g by omega)]
    · simp [capM]

/-- A top state on a line is the leg on the last pair before the top state of one pair less. -/
theorem val_top_succ (g : ℕ) (K : Val C) {p : List (TangleEnd C)} (hp : p.length = 2 * g)
    (c : TangleEnd C) (r : List (TangleEnd C)) :
    (top j (g + 1) K).val (p ++ c :: c.flip :: r) =
      pullW [⟨p, .coupon (pairLeg j c), r⟩] (top j g K).val (p ++ c :: c.flip :: r) := by
  show pre (legT j _ (top j g K).n) _ _ = pre _ _ _
  rw [n_top, ← hp, legT_append]
  rfl

theorem top_val_along (hj : IsRightDualCoend F j) {t u : List (TangleEnd C)} (ψ : Box C t u)
    {K K₁ : Val C} : ∀ (g : ℕ) (m : List (TangleEnd C)),
    K (coendLine F g ++ m ++ t) =
        pullW [⟨coendLine F g ++ m, .coupon ψ, []⟩] K₁ (coendLine F g ++ m ++ t) →
      ∀ p : List (TangleEnd C), p.length = 2 * g → Fit (2 * g) (top j g K₁).m p →
        (top j g K).val (p ++ m ++ t) =
          pullW [⟨p ++ m, .coupon ψ, []⟩] (top j g K₁).val (p ++ m ++ t)
  | 0, m, hK, p, hp, _ => by
    obtain rfl := List.length_eq_zero_iff.1 hp
    simpa [coendLine, top] using hK
  | g + 1, m, hK, p, hp, hfit => by
    rw [m_top_succ, show 2 * (g + 1) = 2 * g + 2 by omega] at hfit
    obtain ⟨p, c, r, rfl, hl, hfit'⟩ := exists_lastPair (pairing_top hj g K₁) hfit
    obtain rfl : r = [] := by
      simp at hp; exact List.length_eq_zero_iff.1 (by omega)
    have ih := top_val_along hj ψ (K := K) (K₁ := K₁) g ((F, true) :: m)
      (by rw [coendLine_append]; exact hK) p hl hfit'
    have key := pre_beyond ψ (.coupon (pairLeg j c)) p m
      (x := ⟨p, .coupon (pairLeg j c), m ++ t⟩) (y := fun L => legT j L (top j g K₁).n)
      (p := p ++ [c, c.flip] ++ m) (p' := p ++ (F, true) :: m) rfl
      (by rw [n_top, ← hl, show p ++ [c, c.flip] ++ m ++ u = p ++ c :: c.flip :: (m ++ u) by simp,
        legT_append])
      (by simp [Generator.src]) (by simp [Generator.tgt]) ih
    refine Eq.trans ?_ key
    exact eq_of_line_eq (show p ++ [c, c.flip] ++ m ++ t = p ++ c :: c.flip :: (m ++ t) by simp)
      (val_top_succ g K hl c (m ++ t))

/-- A coupon beyond the copies of the coend passes the legs. -/
theorem top_along (hj : IsRightDualCoend F j) {t u : List (TangleEnd C)} (ψ : Box C t u)
    {g : ℕ} {K K₁ : Val C}
    (hK : K (coendLine F g ++ t) =
      pullW [⟨coendLine F g, .coupon ψ, []⟩] K₁ (coendLine F g ++ t)) :
    Along ψ 0 id (top j g K₁) (top j g K) := by
  refine ⟨by rw [n_top, n_top]; rfl, fun x _ => congrFun (m_top_congr g K K₁) x,
    fun y hy => absurd hy (Nat.not_lt_zero _), fun p hp hfit => ?_⟩
  rw [n_top] at hp hfit
  have := top_val_along hj ψ (K := K) (K₁ := K₁) g [] (by rw [List.append_nil]; exact hK) p hp hfit
  rw [List.append_nil] at this
  exact this

/-- A coupon that is an identity changes nothing. -/
theorem pullW_coupon_id (p s : List (TangleEnd C)) (K : Val C) :
    pullW [⟨p, .coupon (show Box C s s from 𝟙 _), []⟩] K (p ++ s) = K (p ++ s) := by
  have e : ∀ s' : List (TangleEnd C), s' = s ++ [] →
      pullW [⟨p, .coupon (show Box C s s from 𝟙 _), []⟩] K (p ++ s') = K (p ++ s') := by
    rintro _ rfl
    have h : IsPath (p ++ (s ++ [])) [(⟨p, .coupon (show Box C s s from 𝟙 _), []⟩ : Sl C)]
        (p ++ (s ++ [])) := ⟨rfl, rfl⟩
    rw [pullW_of_isPath h]
    change (𝟙 (endsObject id (p ++ (s ++ []))) ≫
        Slice.eval id boxMap (⟨p, .coupon (show Box C s s from 𝟙 _), []⟩ : Sl C) ≫
        𝟙 (endsObject id (p ++ (s ++ [])))) ≫ K _ = _
    rw [show Slice.eval id boxMap (⟨p, .coupon (show Box C s s from 𝟙 _), []⟩ : Sl C) = 𝟙 _ by
      change padEnds id p [] (boxMap (show Box C s s from 𝟙 _)) = _
      simp only [padEnds, boxMap]
      rw [id_whiskerRight, Category.id_comp, Iso.hom_inv_id, whiskerLeft_id]
      exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Iso.hom_inv_id _)]
    exact (congrArg (· ≫ K _) ((Category.id_comp _).trans (Category.id_comp _))).trans
      (Category.id_comp _)
  exact e s (List.append_nil s).symm

/-- Top states of families that agree on the lines with their copies of the coend agree. -/
theorem top_congr (hj : IsRightDualCoend F j) {g : ℕ} {K K' : Val C}
    (hK : ∀ t, K (coendLine F g ++ t) = K' (coendLine F g ++ t)) :
    Eqv (top j g K) (top j g K') := by
  refine ⟨by rw [n_top, n_top], fun x _ => congrFun (m_top_congr g K K') x, fun L hL => ?_⟩
  have hn : (top j g K).n = 2 * g := n_top g K
  rw [hn] at hL
  have hp : (L.take (2 * g)).length = 2 * g := by simp; have := hL.1; omega
  have e := (top_along (g := g) hj
    (show Box C (L.drop (2 * g)) (L.drop (2 * g)) from 𝟙 _) (K₁ := K') (K := K)
    ((hK (L.drop (2 * g))).trans (pullW_coupon_id _ _ K').symm)).val_eq
    (L.take (2 * g)) (by rw [n_top]; exact hp) (by
      rw [n_top]
      refine (fit_append (pairing_top hj g K') hp (L.drop (2 * g))).1 ?_
      rw [List.take_append_drop, m_top_congr g K' K]
      exact hL)
  exact eq_of_line_eq (List.take_append_drop (2 * g) L).symm
    (e.trans (pullW_coupon_id _ _ (top j g K').val))

theorem top_val_inj (hj : IsRightDualCoend F j) {K K' : Val C} :
    ∀ (g : ℕ) (m : List (TangleEnd C)),
    (∀ p : List (TangleEnd C), p.length = 2 * g → Fit (2 * g) (top j g K).m p →
        (top j g K).val (p ++ m) = (top j g K').val (p ++ m)) →
      K (coendLine F g ++ m) = K' (coendLine F g ++ m)
  | 0, m, hm => hm [] rfl ⟨le_rfl, fun _ hx => absurd hx (Nat.not_lt_zero _)⟩
  | g + 1, m, hm => by
    rw [← coendLine_append]
    refine top_val_inj hj g _ fun p hp hfit => ?_
    exact IsLift.ext hj (K := fun L => (top j (g + 1) K).val L)
      (fun X => by
        have := val_top_succ (j := j) g K hp (X, true) m
        rw [pairLeg_up] at this
        exact this.symm)
      (fun X => by
        have := val_top_succ (j := j) g K' hp (X, true) m
        rw [pairLeg_up] at this
        have hf := fit_capM (pairing_top hj g K) hp hfit (X, true) []
        have e := hm (p ++ [(X, true), (X, false)]) (by simp; omega) (by
          rw [m_top_succ]; simpa [TangleEnd.flip, show 2 * (g + 1) = 2 * g + 2 by omega] using hf)
        refine Eq.trans ?_ (eq_of_line_eq (show p ++ (pairLine true X X ++ m) =
          p ++ [(X, true), (X, false)] ++ m by simp) e).symm
        exact this.symm)

/-- A top state determines its family on the lines with its copies of the coend. -/
theorem top_inj (hj : IsRightDualCoend F j) {g : ℕ} {K K' : Val C}
    (e : Eqv (top j g K) (top j g K')) (t : List (TangleEnd C)) :
    K (coendLine F g ++ t) = K' (coendLine F g ++ t) :=
  top_val_inj hj g t fun p hp hfit => e.val_eq _ (by
    rw [n_top]
    exact (fit_append (pairing_top hj g K) hp t).2 hfit)

end Kirby.KL
