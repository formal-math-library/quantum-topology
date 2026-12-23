/-
States that differ by a coupon on the strands beyond their ends.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.Words

/-!
# The strands beyond the ends of a state

A line may go on to the right of the ends of a state.  Two states are related along a coupon on
these strands when one is the other pulled back along it; the strands beyond may hold ends with
arcs among themselves.  Every word of pieces keeps this relation.

## Main definitions

* `Kirby.KL.Along`: one state is another pulled back along a coupon beyond its ends.

## Main results

* `Kirby.KL.Along.run`: words of pieces keep states related along a coupon.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

theorem fit_append {κ : Type u} {n : ℕ} {m : ℕ → ℕ} (hm : Pairing n m) {p : List (TangleEnd κ)}
    (hp : p.length = n) (t : List (TangleEnd κ)) : Fit n m (p ++ t) ↔ Fit n m p := by
  subst hp
  have e : ∀ x < p.length, (p ++ t)[m x]? = p[m x]? ∧ (p ++ t)[x]? = p[x]? := fun x hx =>
    ⟨List.getElem?_append_left (hm.lt x hx), List.getElem?_append_left hx⟩
  refine ⟨fun h => ⟨le_rfl, fun x hx => ?_⟩, fun h => ⟨by simp, fun x hx => ?_⟩⟩
  · rw [← (e x hx).1, ← (e x hx).2]; exact h.2 x hx
  · rw [(e x hx).1, (e x hx).2]; exact h.2 x hx

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [RightRigidCategory C] in
theorem endAt_append {p t : List (TangleEnd C)} {i : ℕ} (hi : i < p.length) :
    endAt (p ++ t) i = endAt p i := by
  simp [endAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

variable [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {h : 𝟭 C ⟶ 𝟭 C}

/-- The second state has `d` more ends, paired among themselves by `q`, and where the strands
beyond the ends of the first state are `t` it is the first pulled back along the coupon. -/
structure Along {t u : List (TangleEnd C)} (ψ : Box C t u) (d : ℕ) (q : ℕ → ℕ) (s s' : St C) :
    Prop where
  /-- The numbers of ends. -/
  width : s'.n = s.n + d
  /-- The pairings agree. -/
  mate : ∀ x < s.n, s'.m x = s.m x
  /-- The pairing of the further ends. -/
  upper : ∀ y < d, s'.m (s.n + y) = s.n + q y
  /-- The family is the pullback. -/
  val_eq : ∀ p : List (TangleEnd C), p.length = s.n → Fit s.n s.m p →
    s'.val (p ++ t) = pullW [⟨p, .coupon ψ, []⟩] s.val (p ++ t)

variable {t u : List (TangleEnd C)}

/-- A slice before the ends passes a coupon beyond them. -/
theorem pre_coupon_beyond (ψ : Box C t u) (g : Generator C (Box C)) (l m : List (TangleEnd C))
    {K K' : Val C}
    (hK : K' (l ++ (g.tgt ++ (m ++ t))) =
      pullW [⟨l ++ (g.tgt ++ m), .coupon ψ, []⟩] K (l ++ (g.tgt ++ (m ++ t)))) :
    pre ⟨l, g, m ++ t⟩ K' (l ++ (g.src ++ (m ++ t))) =
      pullW [⟨l ++ (g.src ++ m), .coupon ψ, []⟩, ⟨l, g, m ++ u⟩] K
        (l ++ (g.src ++ (m ++ t))) := by
  have hp : IsPath (l ++ (g.src ++ (m ++ t))) [(⟨l, g, m ++ t⟩ : Sl C)]
      (l ++ (g.tgt ++ (m ++ t))) := ⟨rfl, rfl⟩
  refine (pullW_congr hp hK).trans ((pullW_run _ _ _ _).trans ?_)
  have key : ∀ t' u' : List (TangleEnd C), t' = t ++ [] → u' = u ++ [] →
      pullW [⟨l, g, m ++ t'⟩, ⟨l ++ (g.tgt ++ m), .coupon ψ, []⟩] K (l ++ (g.src ++ (m ++ t'))) =
        pullW [⟨l ++ (g.src ++ m), .coupon ψ, []⟩, ⟨l, g, m ++ u'⟩] K
          (l ++ (g.src ++ (m ++ t'))) := by
    rintro _ _ rfl rfl
    exact pullW_interchange g (.coupon ψ) l m [] K
  exact key t u (List.append_nil t).symm (List.append_nil u).symm

/-- A piece given by a slice before the ends keeps the pullback along a coupon beyond them. -/
theorem pre_beyond (ψ : Box C t u) (g : Generator C (Box C)) (l m : List (TangleEnd C))
    {x : Sl C} {y : List (TangleEnd C) → Sl C} {p p' : List (TangleEnd C)}
    (hx : x = ⟨l, g, m ++ t⟩) (hy : y (p ++ u) = ⟨l, g, m ++ u⟩) (hp : p = l ++ (g.src ++ m))
    (hp' : p' = l ++ (g.tgt ++ m)) {K K' : Val C}
    (hK : K' (p' ++ t) = pullW [⟨p', .coupon ψ, []⟩] K (p' ++ t)) :
    pre x K' (p ++ t) = pullW [⟨p, .coupon ψ, []⟩] (fun L => pre (y L) K L) (p ++ t) := by
  subst hx hp hp'
  refine (eq_of_line_eq (show l ++ (g.src ++ m) ++ t = l ++ (g.src ++ (m ++ t)) by simp) ?_).trans
    (pullW_congr (show IsPath (l ++ (g.src ++ m) ++ t)
        [(⟨l ++ (g.src ++ m), .coupon ψ, []⟩ : Sl C)] (l ++ (g.src ++ m) ++ u) from
      ⟨by simp [Slice.src, Generator.src], by simp [IsPath, Slice.tgt, Generator.tgt]⟩)
      (congrArg (fun z => pre z K (l ++ (g.src ++ m) ++ u)) hy.symm))
  refine (pre_coupon_beyond ψ g l m (K := K) ?_).trans ?_
  swap
  · exact (pullW_run [⟨l ++ (g.src ++ m), .coupon ψ, []⟩] [_] K _).symm
  exact eq_of_line_eq (show l ++ (g.tgt ++ (m ++ t)) = l ++ (g.tgt ++ m) ++ t by simp) hK

variable {ψ : Box C t u} {d : ℕ} {q : ℕ → ℕ} {s s' : St C}

theorem Along.crossStep (e : Along ψ d q s s') {i : ℕ} (o : Bool)
    (hi : i + 1 < s.n) : Along ψ d q (step j α h (.cross i o) s) (step j α h (.cross i o) s') := by
  refine ⟨e.width, fun x hx => ?_, fun y hy => ?_, fun p hp hfit => ?_⟩
  · show crossM i s'.m x = crossM i s.m x
    unfold crossM
    rw [e.mate _ (swap_lt hi hx)]
  · show crossM i s'.m (s.n + y) = _
    unfold crossM
    rw [Equiv.swap_apply_of_ne_of_ne (x := s.n + y) (by omega) (by omega), e.upper y hy,
      Equiv.swap_apply_of_ne_of_ne (x := s.n + q y) (by omega) (by omega)]
    rfl
  change p.length = s.n at hp
  have hsw := e.val_eq (swapAt p i) (by rw [length_swapAt, hp]) (Fit.swapAt hi hfit)
  obtain ⟨l, a, b, r, rfl, rfl⟩ : ∃ l a b r, p = l ++ a :: b :: r ∧ l.length = i := by
    refine ⟨p.take i, p[i], p[i + 1], p.drop (i + 2), ?_, by simp; omega⟩
    rw [List.getElem_cons_drop, List.getElem_cons_drop, List.take_append_drop]
  rw [show swapAt (l ++ a :: b :: r) l.length = l ++ b :: a :: r from swapAt_append l r a b] at hsw
  change pre (crossS (l ++ a :: b :: r ++ t) l.length o) s'.val _ = _
  have hc : ∀ v : List (TangleEnd C), crossS (l ++ a :: b :: r ++ v) l.length o =
      ⟨l, .crossing a b o, r ++ v⟩ := fun v => by
    rw [List.append_assoc, List.cons_append, List.cons_append, crossS_append]
  exact pre_beyond ψ (.crossing a b o) l r (y := fun L => crossS L l.length o) (hc t) (hc u)
    rfl rfl hsw

theorem Along.capStep (e : Along ψ d q s s') {i : ℕ} (hi : i ≤ s.n) :
    Along ψ d q (step j α h (.cap i) s) (step j α h (.cap i) s') := by
  refine ⟨by show s'.n + 2 = s.n + 2 + d; have := e.width; omega, fun x hx => ?_, fun y hy => ?_,
    fun p hp hfit => ?_⟩
  · change x < s.n + 2 at hx
    show capM i s'.m x = capM i s.m x
    unfold capM
    split_ifs
    · rfl
    · rfl
    · rw [e.mate _ (by unfold del2; split_ifs <;> omega)]
  · show capM i s'.m (s.n + 2 + y) = s.n + 2 + q y
    unfold capM
    rw [if_neg (by omega), if_neg (by omega),
      show del2 i (s.n + 2 + y) = s.n + y by unfold del2; split_ifs <;> omega, e.upper y hy]
    unfold ins2; split_ifs <;> omega
  change p.length = s.n + 2 at hp
  have her := e.val_eq (erase2 p i) (by rw [length_erase2 (by omega)]; omega) (Fit.erase2 hi hfit)
  have hab := Fit.capEnds hi hfit
  obtain ⟨l, a, b, r, rfl, rfl⟩ : ∃ l a b r, p = l ++ a :: b :: r ∧ l.length = i := by
    refine ⟨p.take i, p[i], p[i + 1], p.drop (i + 2), ?_, by simp; omega⟩
    rw [List.getElem_cons_drop, List.getElem_cons_drop, List.take_append_drop]
  obtain rfl : b = a.flip := by simpa using hab
  rw [show erase2 (l ++ a :: a.flip :: r) l.length = l ++ r by
    simp [erase2, ← List.drop_drop]] at her
  change pre (capS (l ++ a :: a.flip :: r ++ t) l.length) s'.val _ = _
  have hc : ∀ v : List (TangleEnd C), capS (l ++ a :: a.flip :: r ++ v) l.length =
      ⟨l, .cap a, r ++ v⟩ := fun v => by
    rw [List.append_assoc, List.cons_append, List.cons_append, capS_append]
  exact pre_beyond ψ (.cap a) l r (y := fun L => capS L l.length) (hc t) (hc u) rfl rfl her

theorem Along.ringStep (e : Along ψ d q s s') {i k : ℕ} (hi : i + k ≤ s.n) :
    Along ψ d q (step j α h (.ring i k) s) (step j α h (.ring i k) s') := by
  refine ⟨e.width, e.mate, e.upper, fun p hp hfit => ?_⟩
  change p.length = s.n at hp
  have hv := e.val_eq p hp hfit
  obtain ⟨l, c, r, rfl, rfl, rfl⟩ : ∃ l c r, p = l ++ (c ++ r) ∧ l.length = i ∧ c.length = k :=
    ⟨p.take i, (p.drop i).take k, p.drop (i + k), by
      rw [← List.drop_drop, List.take_append_drop, List.take_append_drop],
      by simp; omega, by simp; omega⟩
  change pre (ringS h (l ++ (c ++ r) ++ t) l.length c.length) s'.val _ = _
  have hc : ∀ v : List (TangleEnd C), ringS h (l ++ (c ++ r) ++ v) l.length c.length =
      ⟨l, .coupon (show Box C c c from h.app _), r ++ v⟩ := fun v => by
    rw [List.append_assoc, List.append_assoc, ringS_append]
    simp [natS, Slice.whisker]
  exact pre_beyond ψ (.coupon (show Box C c c from h.app _)) l r
    (y := fun L => ringS h L l.length c.length) (hc t) (hc u) rfl rfl hv

theorem Along.cupStep (hj : IsRightDualCoend F j) (e : Along ψ d q s s') (hs : Good s) {i : ℕ}
    (hi : i + 1 < s.n) : Along ψ d q (step j α h (.cup i) s) (step j α h (.cup i) s') := by
  have hmi : s'.m i = s.m i := e.mate i (by omega)
  refine ⟨by show s'.n - 2 = s.n - 2 + d; have := e.width; omega, fun x hx => ?_, fun y hy => ?_,
    fun p hp hfit => ?_⟩
  · change x < s.n - 2 at hx
    show cupM i s'.m x = cupM i s.m x
    unfold cupM
    rw [e.mate _ (ins2_lt hi hx), hmi, e.mate _ hi]
  · show cupM i s'.m (s.n - 2 + y) = s.n - 2 + q y
    unfold cupM
    rw [show ins2 i (s.n - 2 + y) = s.n + y by unfold ins2; split_ifs <;> omega, e.upper y hy,
      if_neg (by omega), if_neg (by omega)]
    unfold del2; split_ifs <;> omega
  change p.length = s.n - 2 at hp
  change Fit (s.n - 2) (cupM i s.m) p at hfit
  have hm' : Pairing (s.n - 2) (cupM i s.m) := hs.pairing.cupM hi
  have hins : ∀ c c' : TangleEnd C, insert2 p i c c' = p.take i ++ c :: c' :: p.drop i :=
    fun _ _ => rfl
  change (if s'.m i = i + 1 then closeV j α i true s'.val
      else fun L => pre (cupS L i (joinEnd i s'.m L)) s'.val L) (p ++ t) =
    pullW [⟨p, .coupon ψ, []⟩] (if s.m i = i + 1 then closeV j α i true s.val
      else fun L => pre (cupS L i (joinEnd i s.m L)) s.val L) (p ++ t)
  obtain ⟨l, r, rfl, rfl⟩ : ∃ l r, p = l ++ r ∧ l.length = i :=
    ⟨p.take i, p.drop i, (List.take_append_drop i p).symm, by simp; omega⟩
  by_cases hc : s.m l.length = l.length + 1
  · rw [if_pos (hmi.trans hc), if_pos hc]
    have hfu : Fit (s.n - 2) (cupM l.length s.m) ((l ++ r) ++ u) :=
      (fit_append hm' hp u).2 hfit
    obtain ⟨H, hH⟩ := hs.exists_isLift hj hi hc (N := (l ++ r) ++ u) hfu.1
      fun y hy _ _ c => (Fit.insert2_close hs.pairing hi hc hfu c).2 y hy
    rw [show ((l ++ r) ++ u).take l.length = l by simp,
      show ((l ++ r) ++ u).drop l.length = r ++ u by simp] at hH
    have key := closeV_slice_right (α := α) hj (.coupon ψ) l r [] true (K := s.val) (K₀ := s'.val)
      (H := H) (fun X => ?_) (by simpa [Generator.tgt] using hH)
    · exact eq_of_line_eq (show l ++ r ++ t = l ++ (r ++ (t ++ [])) by simp) key
    have hf := Fit.insert2_close hs.pairing hi hc hfit (X, true)
    have := e.val_eq (l ++ (X, true) :: (X, false) :: r) (by simp at hp ⊢; omega)
      (by simpa [insert2, TangleEnd.flip] using hf)
    exact eq_of_line_eq (show l ++ (pairLine true X X ++ (r ++ (t ++ []))) =
      l ++ (X, true) :: (X, false) :: r ++ t by simp) this
  · rw [if_neg (hmi ▸ hc), if_neg hc]
    have hdl : del2 l.length (s.m l.length) < (l ++ r).length := hp ▸
      del2_lt hi (hs.pairing.lt _ (by omega)) (hs.pairing.ne _ (by omega)) hc
    have hj' : ∀ v : List (TangleEnd C), cupS (l ++ r ++ v) l.length
        (joinEnd l.length s.m (l ++ r ++ v)) =
          ⟨l, .cup (joinEnd l.length s.m (l ++ r)), r ++ v⟩ := fun v => by
      rw [show joinEnd l.length s.m (l ++ r ++ v) = joinEnd l.length s.m (l ++ r) by
        simp only [joinEnd]; rw [endAt_append hdl]]
      simp [cupS]
    have hfj := Fit.insert2_join hs.pairing hi hc hfit
    have hv := e.val_eq _ (by rw [length_insert2 (by simp)]; omega) hfj
    change pre (cupS (l ++ r ++ t) l.length (joinEnd l.length s'.m (l ++ r ++ t))) s'.val _ = _
    rw [show joinEnd l.length s'.m (l ++ r ++ t) = joinEnd l.length s.m (l ++ r ++ t) by
      simp only [joinEnd, hmi]]
    exact pre_beyond ψ (.cup (joinEnd l.length s.m (l ++ r))) l r
      (y := fun L => cupS L l.length (joinEnd l.length s.m L)) (hj' t) (hj' u)
      (by simp [Generator.src]) (by simp [Generator.tgt, insert2]) hv

/-- A piece keeps states related along a coupon beyond their ends. -/
theorem Along.step (hj : IsRightDualCoend F j) (e : Along ψ d q s s') (hs : Good s) :
    ∀ {x : Op}, x.Ok s.n → Along ψ d q (KL.step j α h x s) (KL.step j α h x s')
  | .cross _ o, hx => e.crossStep o hx
  | .cap _, hx => e.capStep hx
  | .cup _, hx => e.cupStep hj hs hx
  | .ring _ _, hx => e.ringStep hx

/-- Words of pieces keep states related along a coupon beyond their ends. -/
theorem Along.run (hj : IsRightDualCoend F j) : ∀ {w : List Op} {s s' : St C}, Along ψ d q s s' →
    Good s → OkW w s.n → Along ψ d q (KL.run j α h w s) (KL.run j α h w s')
  | [], _, _, e, _, _ => e
  | x :: w, s, s', e, hs, hw => by
    refine (Along.run hj (w := w) e hs hw.2).step hj (hs.run hj hw.2) ?_
    rw [n_run]
    exact hw.1

end Kirby.KL
