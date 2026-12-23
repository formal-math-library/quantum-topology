/-
The sign of two vertices joined by one edge.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.SplitParameters
import Mathlib.Order.WithBot

/-!
# The sign of a subgraph of two vertices and one edge

Sorting two vertices with their fields into the two vertices, the two ends of an edge and the
other fields in a given order takes, up to a sign that depends on degrees alone, the signs of the
left derivatives at the two ends and that of sorting the product of the derivatives, the terms of
the master equation.

## Main results

* `BVBFV.sortingSign_append_swap`: exchanging two groups.
* `BVBFV.sortingSign_singleEdge`: **the sign.**

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace BVBFV

section Generic

variable {α : Type*} [LinearOrder α]

/-- Exchanging two groups with different keys costs the product of their degrees. -/
theorem sortingSign_append_swap {x y : List (ℤ × α)} (h : ∀ a ∈ x, ∀ b ∈ y, a.2 ≠ b.2) :
    sortingSign (x ++ y) = sortingSign (y ++ x) * (degreeTotal x * degreeTotal y).negOnePow := by
  rw [sortingSign_append, sortingSign_append, ← crossParity_add_swap h, Int.negOnePow_add]
  have := Int.units_mul_self (crossParity y x).negOnePow
  calc sortingSign x * sortingSign y * (crossParity x y).negOnePow
      = sortingSign x * sortingSign y * (crossParity x y).negOnePow *
          ((crossParity y x).negOnePow * (crossParity y x).negOnePow) := by rw [this, mul_one]
    _ = _ := by ac_rfl

/-- One factor of each of two groups moved to the front, in this order. -/
theorem sortingSign_move_two (pre post pre' post' : List (ℤ × α)) (a b : ℤ × α)
    (ha : ∀ y ∈ pre, y.2 ≠ a.2) (hb : ∀ y ∈ pre ++ post ++ pre', y.2 ≠ b.2) :
    sortingSign (pre ++ a :: post ++ (pre' ++ b :: post')) =
      (a.1 * degreeTotal pre).negOnePow *
        ((b.1 * degreeTotal (pre ++ post ++ pre')).negOnePow *
          sortingSign (a :: b :: (pre ++ post ++ (pre' ++ post')))) := by
  rw [List.append_assoc, List.cons_append, sortingSign_move_front pre _ a ha]
  congr 1
  have h1 := sortingSign_move_front (pre ++ post ++ pre') post' b hb
  simp only [List.cons_append, List.append_assoc] at h1 ⊢
  rw [sortingSign_cons a, h1, sortingSign_cons a (b :: _)]
  rw [crossParity_perm_right (l₂ := b :: (pre ++ (post ++ (pre' ++ post'))))
    (by simpa [List.append_assoc] using
      (List.perm_middle (a := b) (l₁ := pre ++ post ++ pre') (l₂ := post')))]
  ac_rfl

end Generic

/-- A list without one of its items. -/
theorem filterMap_ne_eq {I : Type*} [DecidableEq I] {L pre post : List I} {a : I}
    (hL : L = pre ++ a :: post) (hn : L.Nodup) {β : Type*} (f : {p // p ≠ a} → β) (g : I → β)
    (hg : ∀ p, g p.1 = f p) :
    L.filterMap (fun p => if h : p ≠ a then some (f ⟨p, h⟩) else none) = (pre ++ post).map g := by
  subst hL
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hn
  have hsome : ∀ l : List I, (∀ p ∈ l, p ≠ a) →
      l.filterMap (fun p => if h : p ≠ a then some (f ⟨p, h⟩) else none) = l.map g := fun l hl => by
    rw [← List.filterMap_eq_map]
    refine List.filterMap_congr fun p hp => ?_
    simp only [dif_pos (hl p hp), Function.comp_apply, ← hg ⟨p, hl p hp⟩]
  rw [List.filterMap_append, List.filterMap_cons, List.map_append,
    hsome pre fun p hp => hn.2.2 p hp a (Or.inl rfl), hsome post fun p hp h => hn.2.1.1 (h ▸ hp)]
  simp

/-- **The sign of two vertices joined by one edge**: the signs in the term of the master equation
with these derivatives, up to a sign that depends on degrees alone. -/
theorem sortingSign_singleEdge {m m' N : ℕ} (ds : Fin m → ℤ) (dt : Fin m' → ℤ) (cs ct : ℤ)
    (a : Fin m) (b : Fin m') (σ : {p // p ≠ a} ⊕ {p // p ≠ b} → Fin N)
    {ks kt : ℕ} (hks : ks < 2) (hkt : kt < 2)
    {key : Fin m → ℕ} {key' : Fin m' → ℕ} {A B : ℕ} (hA : 2 ≤ A) (hB : A + 1 < B)
    (hka : key a = A) (hkb : key' b = A + 1)
    (hkey : ∀ p (h : p ≠ a), key p = B + (σ (Sum.inl ⟨p, h⟩)).1)
    (hkey' : ∀ p (h : p ≠ b), key' p = B + (σ (Sum.inr ⟨p, h⟩)).1) :
    sortingSign (((cs, ks) :: (List.finRange m).map fun p => (ds p, key p)) ++
        ((ct, kt) :: (List.finRange m').map fun p => (dt p, key' p))) =
      sortingSign ((cs, 1) :: (List.finRange m).map fun p => (ds p, if p = a then 0 else 1)) *
        sortingSign ((ct, 1) :: (List.finRange m').map fun p => (dt p, if p = b then 0 else 1)) *
        sortingSign (α := WithBot (Fin N))
          ((cs, ⊥) :: (List.finRange m).filterMap (fun p => if h : p ≠ a then
              some (ds p, ((σ (Sum.inl ⟨p, h⟩) : Fin N) : WithBot (Fin N))) else none) ++
            (ct, ⊥) :: (List.finRange m').filterMap (fun p => if h : p ≠ b then
              some (dt p, ((σ (Sum.inr ⟨p, h⟩) : Fin N) : WithBot (Fin N))) else none)) *
        ((ds a + dt b) * (cs + ct) +
          dt b * (cs + ((List.finRange m).map ds).sum - ds a) +
            if kt < ks then cs * ct else 0).negOnePow := by
  classical
  obtain ⟨pre, post, hS⟩ := List.append_of_mem (List.mem_finRange a)
  obtain ⟨pre', post', hT⟩ := List.append_of_mem (List.mem_finRange b)
  have hnS : (pre ++ a :: post).Nodup := hS ▸ List.nodup_finRange m
  have hnT : (pre' ++ b :: post').Nodup := hT ▸ List.nodup_finRange m'
  have hpre : ∀ p ∈ pre ++ post, p ≠ a := fun p hp h => by
    simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hnS
    rcases List.mem_append.1 hp with hp | hp
    · exact hnS.2.2 p hp a (Or.inl rfl) h
    · exact hnS.2.1.1 (h ▸ hp)
  have hpre' : ∀ p ∈ pre' ++ post', p ≠ b := fun p hp h => by
    simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hnT
    rcases List.mem_append.1 hp with hp | hp
    · exact hnT.2.2 p hp b (Or.inl rfl) h
    · exact hnT.2.1.1 (h ▸ hp)
  let U := pre ++ post
  let U' := pre' ++ post'
  let top : Fin m → WithBot (Fin N) := fun p => if h : p ≠ a then (σ (Sum.inl ⟨p, h⟩) : Fin N) else ⊥
  let top' : Fin m' → WithBot (Fin N) :=
    fun p => if h : p ≠ b then (σ (Sum.inr ⟨p, h⟩) : Fin N) else ⊥
  let X := U.map fun p => (ds p, key p)
  let X' := U'.map fun p => (dt p, key' p)
  have hX : ∀ x ∈ X ++ X', B ≤ x.2 := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    · have := hkey p (hpre p hp); show B ≤ key p; omega
    · have := hkey' p (hpre' p hp); show B ≤ key' p; omega
  -- the derivatives
  have hd : ∀ {k : ℕ} (d : Fin k → ℤ) (c : ℤ) (x : Fin k) (l l' : List (Fin k)),
      List.finRange k = l ++ x :: l' → (∀ p ∈ l ++ l', p ≠ x) →
      sortingSign ((c, 1) :: (List.finRange k).map fun p => (d p, if p = x then 0 else 1)) =
        (d x * (c + (l.map d).sum)).negOnePow := by
    intro k d c x l l' he hne
    rw [he, List.map_append, List.map_cons, if_pos rfl, ← List.cons_append,
      sortingSign_move_front _ _ _ (fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact Nat.one_ne_zero
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
          simp [hne p (List.mem_append_left _ hp)]),
      sortingSign_eq_one (by
        refine List.pairwise_cons.2 ⟨fun y _ => Nat.zero_le _, ?_⟩
        refine List.pairwise_iff_getElem.2 fun i i' hi hi' _ => le_of_eq ?_
        have h1 : ∀ y ∈ (c, 1) :: (l.map fun p => (d p, if p = x then 0 else 1)) ++
            l'.map (fun p => (d p, if p = x then 0 else 1)), (y : ℤ × ℕ).2 = 1 := fun y hy => by
          simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hy
          rcases hy with rfl | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
          · rfl
          · simp [hne p (List.mem_append_left _ hp)]
          · simp [hne p (List.mem_append_right _ hp)]
        exact (h1 _ (List.getElem_mem hi)).trans (h1 _ (List.getElem_mem hi')).symm), mul_one]
    simp [degreeTotal, Function.comp_def]
  rw [hd ds cs a pre post hS hpre, hd dt ct b pre' post' hT hpre']
  -- the product of the derivatives
  have hthird : ∀ {k : ℕ} (d : Fin k → ℤ) (x : Fin k) (l l' : List (Fin k))
      (ρ : {p // p ≠ x} → Fin N) (ρ' : Fin k → WithBot (Fin N)),
      List.finRange k = l ++ x :: l' → (∀ p, ρ' p.1 = (ρ p : Fin N)) →
      (List.finRange k).filterMap (fun p => if h : p ≠ x then
          some (d p, ((ρ ⟨p, h⟩ : Fin N) : WithBot (Fin N))) else none) =
        (l ++ l').map fun p => (d p, ρ' p) := by
    intro k d x l l' ρ ρ' he hρ
    exact filterMap_ne_eq he (List.nodup_finRange k)
      (fun p => (d p.1, ((ρ p : Fin N) : WithBot (Fin N)))) _ fun p => by simp [hρ p]
  rw [hthird ds a pre post (fun p => σ (Sum.inl p)) top hS (fun p => by simp [top, p.2]),
    hthird dt b pre' post' (fun p => σ (Sum.inr p)) top' hT (fun p => by simp [top', p.2])]
  -- both lists behind their first two factors
  have hcore : sortingSign ((cs, ks) :: X ++ (ct, kt) :: X') =
      (if kt < ks then cs * ct else 0).negOnePow *
        sortingSign (((cs, ⊥) : ℤ × WithBot (Fin N)) :: U.map (fun p => (ds p, top p)) ++
          (ct, ⊥) :: U'.map fun p => (dt p, top' p)) := by
    let deg : Option (Fin m ⊕ Fin m') → ℤ := fun z => z.elim ct (Sum.elim ds dt)
    let L : List (Option (Fin m ⊕ Fin m')) :=
      U.map (some ∘ Sum.inl) ++ none :: U'.map (some ∘ Sum.inr)
    let f : Option (Fin m ⊕ Fin m') → ℕ := fun z => z.elim kt (Sum.elim key key')
    let g : Option (Fin m ⊕ Fin m') → WithBot (Fin N) := fun z => z.elim ⊥ (Sum.elim top top')
    have hf : X ++ (ct, kt) :: X' = keyed deg f L := by
      simp [L, keyed, X, X', deg, f, Function.comp_def]
    have hg : U.map (fun p => (ds p, top p)) ++ (ct, ⊥) :: U'.map (fun p => (dt p, top' p)) =
        keyed deg g L := by
      simp [L, keyed, deg, g, Function.comp_def]
    have hval : ∀ z ∈ L, (z = none ∧ f z = kt ∧ g z = ⊥) ∨
        ∃ i : Fin N, f z = B + i.1 ∧ g z = (i : WithBot (Fin N)) := by
      intro z hz
      simp only [L, List.mem_append, List.mem_cons, List.mem_map, Function.comp_apply] at hz
      rcases hz with ⟨p, hp, rfl⟩ | rfl | ⟨p, hp, rfl⟩
      · exact Or.inr ⟨σ (Sum.inl ⟨p, hpre p (by simpa [U] using hp)⟩),
          hkey p (hpre p (by simpa [U] using hp)), by simp [g, top, hpre p (by simpa [U] using hp)]⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr ⟨σ (Sum.inr ⟨p, hpre' p (by simpa [U'] using hp)⟩),
          hkey' p (hpre' p (by simpa [U'] using hp)),
          by simp [g, top', hpre' p (by simpa [U'] using hp)]⟩
    have hlow : crossParity [((cs : ℤ), ks)] (keyed deg f L) = if kt < ks then cs * ct else 0 := by
      have hfil : (keyed deg f L).filter (fun y => y.2 < ks) =
          if kt < ks then [(ct, kt)] else [] := by
        rw [← hf, List.filter_append, List.filter_cons]
        have h0 : ∀ l : List (ℤ × ℕ), (∀ x ∈ l, B ≤ x.2) →
            l.filter (fun y => y.2 < ks) = [] := fun l hl =>
          List.filter_eq_nil_iff.2 fun x hx => by have := hl x hx; simp; omega
        rw [h0 X fun x hx => hX x (List.mem_append_left _ hx),
          h0 X' fun x hx => hX x (List.mem_append_right _ hx)]
        by_cases hc : kt < ks <;> simp [hc]
      simp only [crossParity, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hfil]
      split_ifs <;> simp
    rw [List.cons_append, List.cons_append, sortingSign_cons, hf, hlow, sortingSign_cons, hg,
      crossParity_eq_zero (l := [((cs : ℤ), (⊥ : WithBot (Fin N)))]) (fun x hx y _ => by
        simp only [List.mem_singleton] at hx; subst hx; exact bot_le),
      Int.negOnePow_zero, mul_one, mul_comm, sortingSign_congr_key deg (f := f) (g := g) L]
    intro x hx y hy
    rcases hval x hx with ⟨rfl, e1, e2⟩ | ⟨i, e1, e2⟩ <;>
      rcases hval y hy with ⟨rfl, e1', e2'⟩ | ⟨i', e1', e2'⟩
    · simp
    all_goals rw [e1, e1', e2, e2']
    · exact iff_of_true (by omega) (WithBot.bot_lt_coe _)
    · exact iff_of_false (by omega) (by simp)
    · rw [WithBot.coe_lt_coe, Fin.lt_def]; omega
  -- the two ends first
  have hsplit : ((cs, ks) :: (List.finRange m).map fun p => (ds p, key p)) ++
        ((ct, kt) :: (List.finRange m').map fun p => (dt p, key' p)) =
      ((cs, ks) :: pre.map fun p => (ds p, key p)) ++
          (ds a, key a) :: (post.map fun p => (ds p, key p)) ++
        (((ct, kt) :: pre'.map fun p => (dt p, key' p)) ++
          (dt b, key' b) :: post'.map fun p => (dt p, key' p)) := by
    rw [hS, hT]; simp
  rw [hsplit, sortingSign_move_two _ _ _ _ _ _ ?ha ?hb]
  case ha =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · show ks ≠ key a; omega
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      have := hkey p (hpre p (List.mem_append_left _ hp))
      show key p ≠ key a
      omega
  case hb =>
    intro y hy
    simp only [List.mem_append, List.mem_cons, List.mem_map] at hy
    rcases hy with ((rfl | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | rfl | ⟨p, hp, rfl⟩
    · show ks ≠ key' b; omega
    · have := hkey p (hpre p (List.mem_append_left _ hp))
      show key p ≠ key' b
      omega
    · have := hkey p (hpre p (List.mem_append_right _ hp))
      show key p ≠ key' b
      omega
    · show kt ≠ key' b; omega
    · have := hkey' p (hpre' p (List.mem_append_left _ hp))
      show key' p ≠ key' b
      omega
  rw [show ((cs, ks) :: pre.map fun p => (ds p, key p)) ++ (post.map fun p => (ds p, key p)) ++
      (((ct, kt) :: pre'.map fun p => (dt p, key' p)) ++ post'.map fun p => (dt p, key' p)) =
        (cs, ks) :: X ++ (ct, kt) :: X' by simp [X, X', U, U'],
    sortingSign_cons, sortingSign_cons, hcore]
  have hfilter : ((cs, ks) :: X ++ (ct, kt) :: X').filter (fun y => y.2 < A + 1) =
      [(cs, ks), (ct, kt)] := by
    have h0 : ∀ l : List (ℤ × ℕ), (∀ x ∈ l, B ≤ x.2) →
        l.filter (fun y => y.2 < A + 1) = [] := fun l hl =>
      List.filter_eq_nil_iff.2 fun x hx => by have := hl x hx; simp; omega
    rw [List.filter_append, List.filter_cons, List.filter_cons,
      h0 X fun x hx => hX x (List.mem_append_left _ hx),
      h0 X' fun x hx => hX x (List.mem_append_right _ hx)]
    simp [show ks < A + 1 by omega, show kt < A + 1 by omega]
  have hfilterA : ((cs, ks) :: X ++ (ct, kt) :: X').filter (fun y => y.2 < A) =
      [(cs, ks), (ct, kt)] := by
    have h0 : ∀ l : List (ℤ × ℕ), (∀ x ∈ l, B ≤ x.2) →
        l.filter (fun y => y.2 < A) = [] := fun l hl =>
      List.filter_eq_nil_iff.2 fun x hx => by have := hl x hx; simp; omega
    rw [List.filter_append, List.filter_cons, List.filter_cons,
      h0 X fun x hx => hX x (List.mem_append_left _ hx),
      h0 X' fun x hx => hX x (List.mem_append_right _ hx)]
    simp [show ks < A by omega, show kt < A by omega]
  have hca : crossParity [(ds a, key a)] ((dt b, key' b) :: ((cs, ks) :: X ++ (ct, kt) :: X')) =
      ds a * (cs + ct) := by
    simp only [crossParity, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hka, hkb]
    rw [List.filter_cons, hfilterA]
    simp
  have hcb : crossParity [(dt b, key' b)] ((cs, ks) :: X ++ (ct, kt) :: X') = dt b * (cs + ct) := by
    simp only [crossParity, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hkb, hfilter]
  rw [hca, hcb]
  simp only [degreeTotal, List.map_append, List.map_cons, List.sum_cons, List.sum_append,
    List.map_map, Function.comp_def, hS, U, U']
  generalize sortingSign (α := WithBot (Fin N)) _ = core
  calc _ = core * ((ds a * (cs + (pre.map ds).sum)) +
        dt b * (cs + (pre.map ds).sum + (post.map ds).sum + (ct + (pre'.map dt).sum)) +
        (if kt < ks then cs * ct else 0) + dt b * (cs + ct) + ds a * (cs + ct)).negOnePow := by
        simp only [Int.negOnePow_add]; ac_rfl
    _ = core * ((ds a * (cs + (pre.map ds).sum) + dt b * (ct + (pre'.map dt).sum)) +
          ((ds a + dt b) * (cs + ct) +
            dt b * (cs + ((pre.map ds).sum + (ds a + (post.map ds).sum)) - ds a) +
            if kt < ks then cs * ct else 0)).negOnePow := by
        congr 2; ring
    _ = _ := by simp only [Int.negOnePow_add]; ac_rfl

end BVBFV
