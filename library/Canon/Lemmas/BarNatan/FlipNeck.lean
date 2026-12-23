/-
The relation `4Tu` on cobordisms between circles given by labelled loops, and what it says
about cut ports.
-/
import Canon.Lemmas.BarNatan.CircleFlip

/-!
# Necks

For a cobordism between collections of circles given by labelled loops, the composites with the
tubes of `4Tu` are computed, and two consequences of `4Tu` are read off: twice a cobordism is
the sum of the two ways of cutting a port off (`BarNatan.Cobordism.homMk_neck`), and the
relation between the four ways of cutting a pair of pants (`BarNatan.Cobordism.homMk_pants`).
-/

open CategoryTheory Finset

namespace BarNatan

namespace Cobordism

variable {O O' : Smoothing 0} {L M : Type} [DecidableEq L] [DecidableEq M]

/-- A port of the composite with a tube, as a port of the upper cobordism. -/
def tubePort (O O' : Smoothing 0) (n : ℕ) :
    O.Loop ⊕ O'.Loop → (O.addLoops n).Loop ⊕ O'.Loop :=
  Sum.map (O.oldLoop n) id

/-- The further loop `j` as a port of the upper cobordism. -/
def tubeNew (O O' : Smoothing 0) {n : ℕ} (j : Fin n) : (O.addLoops n).Loop ⊕ O'.Loop :=
  Sum.inl (O.newLoop j)

/-- **A tube of `4Tu` below a labelled cobordism.**  `ν` merges at most the labels of the two
further loops of the tube; the genus adds up, and grows by one when the two labels agree. -/
theorem tube_comp_surf {a b : Fin 4} (hab : a ≠ b)
    (F : (O.addLoops 4).Loop ⊕ O'.Loop → M) (Γ : M → ℕ) (cl : Multiset ℕ) (ν : M → L)
    (g : O.Loop ⊕ O'.Loop → L) (δ : L → ℕ) (hg : ∀ x, g x = ν (F (tubePort O O' 4 x)))
    (hb : ν (F (tubeNew O O' a)) = ν (F (tubeNew O O' b)))
    (hker : ∀ u u', ν (F u) = ν (F u') → F u = F u' ∨
      (F u = F (tubeNew O O' a) ∧ F u' = F (tubeNew O O' b)) ∨
      (F u = F (tubeNew O O' b) ∧ F u' = F (tubeNew O O' a)))
    (hδ : ∀ u, δ (ν (F u)) = if ν (F u) = ν (F (tubeNew O O' a)) then
      (if F (tubeNew O O' a) = F (tubeNew O O' b) then Γ (F (tubeNew O O' a)) + 1
        else Γ (F (tubeNew O O' a)) + Γ (F (tubeNew O O' b))) else Γ (F u)) :
    (Cobordism.tube O a b).comp (surf F Γ cl) = surf g δ
      (cl + ((univ.image fun j : Fin 4 => ν (F (tubeNew O O' j))).filter
        fun q => ∀ x, g x ≠ q).val.map δ) := by
  rw [tube_eq_capSurf O hab]
  set lab : Fin 4 → {j : Fin 4 // j ≠ b} :=
    fun j => if hj : j = b then ⟨a, hab⟩ else ⟨j, hj⟩
  have hlab : Function.Surjective lab := fun j => ⟨j.1, dif_neg j.2⟩
  have h1 : ∀ j, ν (F (tubeNew O O' (lab j).1)) = ν (F (tubeNew O O' j)) := by
    intro j
    by_cases hj : j = b
    · subst hj
      simpa [lab] using hb
    · simp [lab, hj]
  rw [capSurf_comp_surf lab hlab F Γ cl ν (fun j => ν (F (tubeNew O O' j.1))) δ h1 ?_ ?_]
  · congr 1
    · funext x
      rw [hg]
      rcases x with x | x <;> rfl
    · congr 2
      apply congrArg Finset.val
      simp only [h1]
      refine filter_congr fun q _ => ?_
      simp only [Sum.forall, hg]
      rfl
  · intro u u' h
    rcases hker u u' h with e | ⟨e, e'⟩ | ⟨e, e'⟩
    · exact Or.inl e
    · refine Or.inr ⟨a, b, ?_, e.symm, e'.symm⟩
      simp [lab, hab]
    · refine Or.inr ⟨b, a, ?_, e.symm, e'.symm⟩
      simp [lab, hab]
  · intro u
    set q := ν (F u) with hq
    have hcard : ((univ.filter fun j : Fin 4 => ν (F (tubeNew O O' (lab j).1)) = q).card : ℤ) =
        (univ.filter fun j : {j : Fin 4 // j ≠ b} => ν (F (tubeNew O O' j.1)) = q).card +
          if ν (F (tubeNew O O' a)) = q then 1 else 0 := by
      simp only [h1]
      rw [natCast_card_filter, natCast_card_filter, ← add_sum_erase _ _ (mem_univ b), hb,
        add_comm]
      congr 1
      exact Finset.sum_subtype (univ.erase b) (fun j => by simp)
        fun j => if ν (F (tubeNew O O' j)) = q then (1 : ℤ) else 0
    rw [hcard, hδ u]
    by_cases hqa : q = ν (F (tubeNew O O' a))
    · rw [if_pos hqa, if_pos hqa.symm]
      have hset : (univ.image F).filter (fun m => ν m = q) =
          {F (tubeNew O O' a), F (tubeNew O O' b)} := by
        ext m
        simp only [mem_filter, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro ⟨⟨v, rfl⟩, hv⟩
          rcases hker v (tubeNew O O' a) (hv.trans hqa) with e | ⟨e, -⟩ | ⟨e, -⟩
          · exact Or.inl e
          · exact Or.inl e
          · exact Or.inr e
        · rintro (rfl | rfl)
          · exact ⟨⟨_, rfl⟩, hqa.symm⟩
          · exact ⟨⟨_, rfl⟩, (hqa.trans hb).symm⟩
      rw [hset]
      by_cases hs : F (tubeNew O O' a) = F (tubeNew O O' b)
      · rw [if_pos hs, ← hs]
        simp only [mem_singleton, insert_eq_of_mem, sum_singleton]
        push_cast
        ring
      · rw [if_neg hs, sum_pair hs]
        push_cast
        ring
    · rw [if_neg hqa, if_neg (Ne.symm hqa)]
      have hset : (univ.image F).filter (fun m => ν m = q) = {F u} := by
        ext m
        simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨⟨v, rfl⟩, hv⟩
          rcases hker v u hv with e | ⟨-, e⟩ | ⟨-, e⟩
          · exact e
          · exact absurd ((congrArg ν e).trans hb.symm) hqa
          · exact absurd (congrArg ν e) hqa
        · rintro rfl
          exact ⟨⟨u, rfl⟩, rfl⟩
      rw [hset, sum_singleton]
      ring

/-- A composite with a tube that closes nothing up. -/
theorem tube_comp_surf_of_kept {a b : Fin 4} (hab : a ≠ b)
    (F : (O.addLoops 4).Loop ⊕ O'.Loop → M) (Γ : M → ℕ) (cl : Multiset ℕ) (ν : M → L)
    (g : O.Loop ⊕ O'.Loop → L) (δ : L → ℕ) (hg : ∀ x, g x = ν (F (tubePort O O' 4 x)))
    (hb : ν (F (tubeNew O O' a)) = ν (F (tubeNew O O' b)))
    (hker : ∀ u u', ν (F u) = ν (F u') → F u = F u' ∨
      (F u = F (tubeNew O O' a) ∧ F u' = F (tubeNew O O' b)) ∨
      (F u = F (tubeNew O O' b) ∧ F u' = F (tubeNew O O' a)))
    (hδ : ∀ u, δ (ν (F u)) = if ν (F u) = ν (F (tubeNew O O' a)) then
      (if F (tubeNew O O' a) = F (tubeNew O O' b) then Γ (F (tubeNew O O' a)) + 1
        else Γ (F (tubeNew O O' a)) + Γ (F (tubeNew O O' b))) else Γ (F u))
    (hkept : ∀ j, ∃ x, g x = ν (F (tubeNew O O' j))) :
    (Cobordism.tube O a b).comp (surf F Γ cl) = surf g δ cl := by
  rw [tube_comp_surf hab F Γ cl ν g δ hg hb hker hδ, filter_eq_empty_iff.2 fun q hq hall => ?_]
  · simp
  · obtain ⟨j, -, rfl⟩ := mem_image.1 hq
    obtain ⟨x, hx⟩ := hkept j
    exact hall x hx

/-- The labels of the auxiliary cobordism for cutting the port `x` off. -/
def neckLabel (f : O.Loop ⊕ O'.Loop → L) (x : O.Loop ⊕ O'.Loop) :
    (O.addLoops 4).Loop ⊕ O'.Loop → Option L :=
  Sum.elim
    (fun m => Sum.elim (fun y => cutAt f x (Sum.inl y)) (![none, none, some (f x), some (f x)])
      (O.splitLoop m))
    fun y => cutAt f x (Sum.inr y)

omit [DecidableEq L] in
/-- An old port keeps its label. -/
theorem neckLabel_old (f : O.Loop ⊕ O'.Loop → L) (x y : O.Loop ⊕ O'.Loop) :
    neckLabel f x (tubePort O O' 4 y) = cutAt f x y := by
  rcases y with y | y <;> rfl

/-- **The neck relation**: twice a cobordism is the sum of the two ways of cutting a port
off. -/
theorem homMk_neck (f : O.Loop ⊕ O'.Loop → L) (γ : L → ℕ) (cl : Multiset ℕ)
    (x : O.Loop ⊕ O'.Loop) :
    Cob3l.homMk (cut f γ cl x 0 1) + Cob3l.homMk (cut f γ cl x 1 0) =
      Cob3l.homMk (surf f γ cl) + Cob3l.homMk (surf f γ cl) := by
  have h := Cob3l.homMk_fourTu
    (surf (neckLabel f x) (fun c : Option L => c.elim 0 γ) cl)
  have hx : cutAt f x x = none := if_pos rfl
  have hcl : ∀ d : ℕ,
      ((univ.image fun j : Fin 4 => neckLabel f x (tubeNew O O' j)).filter
        fun q => ∀ y, cutAt f x y ≠ q).val.map (cutGenus γ (f x) (1 - d) d) =
      cutClosed f γ x d := by
    intro d
    have himg : (univ.image fun j : Fin 4 => neckLabel f x (tubeNew O O' j)) =
        {none, some (f x)} := by
      ext q
      simp only [mem_image, mem_univ, true_and, Fin.exists_fin_succ, mem_insert, mem_singleton]
      simp [neckLabel, tubeNew, eq_comm]
    rw [himg, filter_insert, filter_singleton, if_neg fun hall => hall x hx]
    unfold cutClosed
    by_cases hal : ∀ y, f y = f x → y = x
    · rw [if_pos hal, if_pos fun y hy => by
        simp only [cutAt] at hy
        split_ifs at hy with hy'
        exact hy' (hal y (Option.some.inj hy))]
      simp
    · rw [if_neg hal, if_neg]
      · simp
      · push Not at hal ⊢
        obtain ⟨y, hy, hyx⟩ := hal
        exact ⟨y, by simp [cutAt, hyx, hy]⟩
  have hE : (Cobordism.tube O 0 1).comp (surf (neckLabel f x) (fun c : Option L => c.elim 0 γ) cl)
      = cut f γ cl x 1 0 := by
    rw [tube_comp_surf (a := 0) (b := 1) (ν := id) (g := cutAt f x)
      (δ := cutGenus γ (f x) 1 0) (by decide) (neckLabel f x) (fun c : Option L => c.elim 0 γ) cl
      (fun y => (neckLabel_old f x y).symm) rfl (fun u u' e => Or.inl e) ?_, cut]
    · exact congrArg (surf _ _) (congrArg (cl + ·) (hcl 0))
    · intro u
      rcases hu : neckLabel f x u with _ | c
      · simp [neckLabel, tubeNew]
      · simp [neckLabel, tubeNew]
  have hD : (Cobordism.tube O 2 3).comp (surf (neckLabel f x) (fun c : Option L => c.elim 0 γ) cl)
      = cut f γ cl x 0 1 := by
    rw [tube_comp_surf (a := 2) (b := 3) (ν := id) (g := cutAt f x)
      (δ := cutGenus γ (f x) 0 1) (by decide) (neckLabel f x) (fun c : Option L => c.elim 0 γ) cl
      (fun y => (neckLabel_old f x y).symm) rfl (fun u u' e => Or.inl e) ?_, cut]
    · exact congrArg (surf _ _) (congrArg (cl + ·) (hcl 1))
    · intro u
      rcases hu : neckLabel f x u with _ | c
      · simp [neckLabel, tubeNew]
      · by_cases hc : c = f x <;> simp [neckLabel, tubeNew, hc]
  have hC : ∀ a b : Fin 4, (a = 0 ∧ b = 2 ∨ a = 1 ∧ b = 3) →
      (Cobordism.tube O a b).comp (surf (neckLabel f x) (fun c : Option L => c.elim 0 γ) cl)
        = surf f γ cl := by
    intro a b hab
    have ha : neckLabel f x (tubeNew O O' a) = none := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hb : neckLabel f x (tubeNew O O' b) = some (f x) := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    refine tube_comp_surf_of_kept (ν := fun c : Option L => c.getD (f x))
      (by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) _ _ _ f γ ?_ ?_ ?_ ?_ ?_
    · intro y
      rw [neckLabel_old]
      by_cases hy : y = x <;> simp [cutAt, hy]
    · simp only [ha, hb, Option.getD_none, Option.getD_some]
    · intro u u' e
      rw [ha, hb]
      revert e
      generalize neckLabel f x u = p
      generalize neckLabel f x u' = p'
      intro e
      rcases p with _ | c <;> rcases p' with _ | c' <;>
        simp only [Option.getD_none, Option.getD_some] at e <;> simp [e]
    · intro u
      rw [ha, hb]
      generalize neckLabel f x u = p
      rcases p with _ | c
      · simp
      · by_cases hc : c = f x <;> simp [hc]
    · intro j
      refine ⟨x, ?_⟩
      fin_cases j <;> rfl
  rw [hE, hD, hC 0 2 (Or.inl ⟨rfl, rfl⟩), hC 1 3 (Or.inr ⟨rfl, rfl⟩)] at h
  rw [add_comm]
  exact h

section Pants

variable (f : O.Loop ⊕ O'.Loop → L) (γ : L → ℕ) (cl : Multiset ℕ) (x y z : O.Loop ⊕ O'.Loop)

/-- The labels of the auxiliary cobordism for a pair of pants with the legs `x`, `y`, `z`. -/
def pantsLabel : (O.addLoops 4).Loop ⊕ O'.Loop → Fin 3 ⊕ L :=
  let old := fun u : O.Loop ⊕ O'.Loop =>
    if u = x then Sum.inl 0 else if u = y then Sum.inl 1 else if u = z then Sum.inl 2
    else Sum.inr (f u)
  Sum.elim (fun m => Sum.elim (fun u => old (Sum.inl u))
    (![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 2]) (O.splitLoop m)) fun u => old (Sum.inr u)

/-- **The relation `4Tu` for a pair of pants** with the legs `x`, `y`, `z`: cutting `z` off
towards the handle plus cutting it into a handle, a disk and a handle, is cutting `y` off
towards the handle plus cutting `x` off away from it. -/
theorem homMk_pants (hyx : y ≠ x) (hzx : z ≠ x) (hzy : z ≠ y)
    (hx : ∀ u, f u = f x ↔ u = x ∨ u = y ∨ u = z) (hγ : γ (f x) = 0) :
    Cob3l.homMk (cut f γ cl z 0 1) +
        Cob3l.homMk (cut (cutAt f x) (cutGenus γ (f x) 1 0) cl y 0 1) =
      Cob3l.homMk (cut f γ cl y 0 1) + Cob3l.homMk (cut f γ cl x 1 0) := by
  have fy : f y = f x := (hx y).2 (Or.inr (Or.inl rfl))
  have fz : f z = f x := (hx z).2 (Or.inr (Or.inr rfl))
  set G : Fin 3 ⊕ L → ℕ := Sum.elim ![1, 0, 0] γ with hG
  have hnew : ∀ j, pantsLabel f x y z (tubeNew O O' j) =
      Sum.inl ((![0, 1, 2, 2] : Fin 4 → Fin 3) j) := by
    intro j
    fin_cases j <;> rfl
  have hold : ∀ u, pantsLabel f x y z (tubePort O O' 4 u) =
      if u = x then Sum.inl 0 else if u = y then Sum.inl 1 else if u = z then Sum.inl 2
      else Sum.inr (f u) := by
    rintro (u | u) <;> rfl
  have hother : ∀ v c, pantsLabel f x y z v = Sum.inr c → c ≠ f x := by
    intro v c hv
    have hex : (∃ u, v = tubePort O O' 4 u) ∨ ∃ j, v = tubeNew O O' j := by
      rcases v with m | u
      · rcases O.addLoops_cases m with ⟨u, rfl⟩ | ⟨j, rfl⟩
        · exact Or.inl ⟨Sum.inl u, rfl⟩
        · exact Or.inr ⟨j, rfl⟩
      · exact Or.inl ⟨Sum.inr u, rfl⟩
    rcases hex with ⟨u, rfl⟩ | ⟨j, rfl⟩
    · rw [hold] at hv
      split_ifs at hv with h1 h2 h3
      intro hc
      rcases (hx u).1 ((Sum.inr.inj hv).trans hc) with e | e | e
      · exact h1 e
      · exact h2 e
      · exact h3 e
    · rw [hnew] at hv
      exact absurd hv Sum.inl_ne_inr
  have hnocl : ∀ w, w = x ∨ w = y ∨ w = z → ∀ d, cutClosed f γ w d = 0 := by
    intro w hw d
    refine if_neg fun hal => ?_
    have fw : f w = f x := (hx w).2 hw
    have hxw := hal x fw.symm
    have hyw := hal y (fy.trans fw.symm)
    exact hyx (hyw.trans hxw.symm)
  have key : ∀ {K : Type} [DecidableEq K] (a b : Fin 4) (g : O.Loop ⊕ O'.Loop → K) (δ : K → ℕ)
      (w : Fin 3 → K) (e : L → K) (p q : Fin 3), a ≠ b →
      (![0, 1, 2, 2] : Fin 4 → Fin 3) a = p → (![0, 1, 2, 2] : Fin 4 → Fin 3) b = q →
      g x = w 0 → g y = w 1 → g z = w 2 →
      (∀ u, u ≠ x → u ≠ y → u ≠ z → g u = e (f u)) →
      w p = w q →
      (∀ i i', w i = w i' → i = i' ∨ (i = p ∧ i' = q) ∨ (i = q ∧ i' = p)) →
      (∀ i c, c ≠ f x → w i ≠ e c) → Function.Injective e →
      (∀ i, δ (w i) = if w i = w p then
        (if p = q then (![1, 0, 0] : Fin 3 → ℕ) p + 1
          else (![1, 0, 0] : Fin 3 → ℕ) p + (![1, 0, 0] : Fin 3 → ℕ) q)
        else (![1, 0, 0] : Fin 3 → ℕ) i) →
      (∀ c, c ≠ f x → δ (e c) = γ c) →
      (Cobordism.tube O a b).comp (surf (pantsLabel f x y z) G cl) = surf g δ cl := by
    intro K _ a b g δ w e p q hab hp hq gx gy gz gu hw hk hwe he hd hde
    refine tube_comp_surf_of_kept hab _ G cl (Sum.elim w e) g δ ?_ ?_ ?_ ?_ ?_
    · intro u
      rw [hold]
      split_ifs with h1 h2 h3
      · rw [h1, gx]; rfl
      · rw [h2, gy]; rfl
      · rw [h3, gz]; rfl
      · exact gu u h1 h2 h3
    · rw [hnew, hnew, hp, hq]
      exact hw
    · intro u u' heq
      have ho := hother u
      have ho' := hother u'
      rw [hnew, hnew, hp, hq]
      revert heq ho ho'
      generalize pantsLabel f x y z u = P
      generalize pantsLabel f x y z u' = P'
      intro heq ho ho'
      rcases P with i | c <;> rcases P' with i' | c'
      · rcases hk i i' heq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact absurd heq (hwe i c' (ho' c' rfl))
      · exact absurd heq.symm (hwe i' c (ho c rfl))
      · exact Or.inl (congrArg Sum.inr (he heq))
    · intro u
      have ho := hother u
      rw [hnew, hnew, hp, hq]
      revert ho
      generalize pantsLabel f x y z u = P
      intro ho
      rcases P with i | c
      · simpa [hG, Sum.inl.injEq] using hd i
      · simp only [Sum.elim_inr, Sum.elim_inl, hG]
        rw [if_neg fun hc => hwe p c (ho c rfl) hc.symm]
        exact hde c (ho c rfl)
    · intro j
      refine ⟨![x, y, z, z] j, ?_⟩
      rw [hnew]
      fin_cases j
      · exact gx
      · exact gy
      · exact gz
      · exact gz
  have h01 : (Cobordism.tube O 0 1).comp (surf (pantsLabel f x y z) G cl) = cut f γ cl z 0 1 := by
    rw [cut, hnocl z (by simp), add_zero]
    refine key 0 1 _ _ ![some (f x), some (f x), none] some 0 1 (by decide) rfl rfl ?_ ?_ ?_ ?_
      rfl ?_ ?_ (Option.some_injective L) ?_ ?_
    · simp [cutAt, hzx.symm]
    · simp [cutAt, hzy.symm, fy]
    · simp [cutAt]
    · intro u _ _ h3
      simp [cutAt, h3]
    · intro i i'
      fin_cases i <;> fin_cases i' <;> simp
    · intro i c hc
      fin_cases i <;> simp [Ne.symm hc]
    · intro i
      fin_cases i <;> simp [cutGenus, fz, hγ]
    · intro c hc
      simp [cutGenus, fz, hc]
  have h23 : (Cobordism.tube O 2 3).comp (surf (pantsLabel f x y z) G cl) =
      cut (cutAt f x) (cutGenus γ (f x) 1 0) cl y 0 1 := by
    have hy' : cutAt f x y = some (f x) := by simp [cutAt, hyx, fy]
    have hnc : cutClosed (cutAt f x) (cutGenus γ (f x) 1 0) y 1 = 0 := by
      refine if_neg fun hal => hzy (hal z ?_)
      simp [cutAt, hzx, hyx, fy, fz]
    rw [cut, hnc, add_zero, hy']
    refine key 2 3 _ _ ![some none, none, some (some (f x))] (fun c => some (some c)) 2 2
      (by decide) rfl rfl ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_
    · simp [cutAt, hyx.symm]
    · simp [cutAt]
    · simp [cutAt, hzy, hzx, fz]
    · intro u h1 h2 _
      simp [cutAt, h1, h2]
    · intro i i'
      fin_cases i <;> fin_cases i' <;> simp
    · intro i c hc
      fin_cases i <;> simp [Ne.symm hc]
    · intro c c' hc
      exact Option.some.inj (Option.some.inj hc)
    · intro i
      fin_cases i <;> simp [cutGenus, hγ]
    · intro c hc
      simp [cutGenus, hc]
  have h02 : (Cobordism.tube O 0 2).comp (surf (pantsLabel f x y z) G cl) = cut f γ cl y 0 1 := by
    rw [cut, hnocl y (by simp), add_zero]
    refine key 0 2 _ _ ![some (f x), none, some (f x)] some 0 2 (by decide) rfl rfl ?_ ?_ ?_ ?_
      rfl ?_ ?_ (Option.some_injective L) ?_ ?_
    · simp [cutAt, hyx.symm]
    · simp [cutAt]
    · simp [cutAt, hzy, fz]
    · intro u _ h2 _
      simp [cutAt, h2]
    · intro i i'
      fin_cases i <;> fin_cases i' <;> simp
    · intro i c hc
      fin_cases i <;> simp [Ne.symm hc]
    · intro i
      fin_cases i <;> simp [cutGenus, fy, hγ]
    · intro c hc
      simp [cutGenus, fy, hc]
  have h13 : (Cobordism.tube O 1 3).comp (surf (pantsLabel f x y z) G cl) = cut f γ cl x 1 0 := by
    rw [cut, hnocl x (by simp), add_zero]
    refine key 1 3 _ _ ![none, some (f x), some (f x)] some 1 2 (by decide) rfl rfl ?_ ?_ ?_ ?_
      rfl ?_ ?_ (Option.some_injective L) ?_ ?_
    · simp [cutAt]
    · simp [cutAt, hyx, fy]
    · simp [cutAt, hzx, fz]
    · intro u h1 _ _
      simp [cutAt, h1]
    · intro i i'
      fin_cases i <;> fin_cases i' <;> simp
    · intro i c hc
      fin_cases i <;> simp [Ne.symm hc]
    · intro i
      fin_cases i <;> simp [cutGenus, hγ]
    · intro c hc
      simp [cutGenus]
  have h := Cob3l.homMk_fourTu (surf (pantsLabel f x y z) G cl)
  rw [h01, h23, h02, h13] at h
  exact h

end Pants

end Cobordism

end BarNatan
