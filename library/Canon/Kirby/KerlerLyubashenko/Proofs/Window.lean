/-
A piece in a window of a line between two translated sides.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.Words
import Canon.Lyubashenko.Proofs.Contraction.WordInterchange

/-!
# Pieces between translated sides

Two states agree on a window of their lines up to words of slices on the two sides.  A piece in
the window keeps this relation: its slice passes the words, and so does the closing of an arc.

## Main results

* `Kirby.KL.pullW_middle`: a word in the middle passes words on the two sides.
* `Kirby.KL.window_step`: a piece in the window keeps the relation of the families.
* `Kirby.KL.crossM_map`, `Kirby.KL.capM_map`, `Kirby.KL.cupM_map`: pairings below pieces commute
  with maps of places that commute with the pieces.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

/-- A piece moved to the right. -/
def Op.shift (c : ℕ) : Op → Op
  | .cross i o => .cross (c + i) o
  | .cap i => .cap (c + i)
  | .cup i => .cup (c + i)
  | .ring i k => .ring (c + i) k

/-- Pairings below crossings commute with a map that commutes with the exchange of the places. -/
theorem crossM_map {i i' : ℕ} {m m' : ℕ → ℕ} {ι : ℕ → ℕ} {x : ℕ}
    (hx : ι (Equiv.swap i (i + 1) x) = Equiv.swap i' (i' + 1) (ι x))
    (hm : ι (Equiv.swap i (i + 1) (m (Equiv.swap i (i + 1) x))) =
      Equiv.swap i' (i' + 1) (ι (m (Equiv.swap i (i + 1) x))))
    (h : m' (ι (Equiv.swap i (i + 1) x)) = ι (m (Equiv.swap i (i + 1) x))) :
    crossM i' m' (ι x) = ι (crossM i m x) := by
  rw [crossM, crossM, hm, ← h, hx]

/-- Pairings below maxima commute with maps that commute with the insertion of the places. -/
theorem capM_map {i i' : ℕ} {m m' : ℕ → ℕ} {ι ι' : ℕ → ℕ} {x : ℕ}
    (hi : ι' i = i') (hi₁ : ι' (i + 1) = i' + 1)
    (hins : x ≠ i → x ≠ i + 1 → ι' x = ins2 i' (ι (del2 i x)) ∧
      ι' (ins2 i (m (del2 i x))) = ins2 i' (ι (m (del2 i x))) ∧
      m' (ι (del2 i x)) = ι (m (del2 i x))) :
    capM i' m' (ι' x) = ι' (capM i m x) := by
  by_cases h : x = i
  · subst h; simp [capM, hi, hi₁]
  by_cases h' : x = i + 1
  · subst h'; simp [capM, hi, hi₁]
  obtain ⟨e, e', hm⟩ := hins h h'
  simp [capM, h, h', e, e', hm, ins2_ne', del2_ins2']

/-- Pairings below minima commute with maps that commute with the removal of the places. -/
theorem cupM_map {n i i' : ℕ} {m m' : ℕ → ℕ} {ι ι' : ℕ → ℕ} {S : ℕ → Prop} {x : ℕ}
    (hm : Pairing n m) (hi : i + 1 < n) (hS : ∀ y < n, S y → S (m y))
    (hSi : S i) (hSi₁ : S (i + 1))
    (hmap : ∀ y < n, S y → m' (ι y) = ι (m y))
    (hi' : ι i = i') (hi₁ : ι (i + 1) = i' + 1)
    (hins : ∀ y < n - 2, S (ins2 i y) → ι (ins2 i y) = ins2 i' (ι' y))
    (hx : x < n - 2) (hxS : S (ins2 i x)) :
    cupM i' m' (ι' x) = ι' (cupM i m x) := by
  have hx' := ins2_lt hi hx
  have e := hmap _ hx' hxS
  rw [hins x hx hxS] at e
  have hq := (hm.cupM hi).lt x hx
  rcases cupM_cases hm hi hx with h | ⟨h, -, h'⟩ | ⟨h, -, h'⟩
  · have hS' : S (ins2 i (cupM i m x)) := h ▸ hS _ hx' hxS
    rw [h, hins _ hq hS'] at e
    simp [cupM, e, ins2_ne', del2_ins2']
  · have e' := hmap _ hi hSi₁
    rw [hi₁, h', hins _ hq (h' ▸ hS _ hi hSi₁)] at e'
    rw [h, hi'] at e
    simp [cupM, e, e', del2_ins2']
  · have e' := hmap _ (by omega : i < n) hSi
    rw [hi', h', hins _ hq (h' ▸ hS _ (by omega) hSi)] at e'
    rw [h, hi₁] at e
    simp [cupM, e, e', del2_ins2']

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {h : 𝟭 C ⟶ 𝟭 C}

/-- A word in the middle of a line passes words on the two sides. -/
theorem pullW_middle {P P' Q Q' M M' : List (TangleEnd C)} {u v w : List (Sl C)}
    (hu : IsPath P' u P) (hv : IsPath Q' v Q) (hw : IsPath M w M') (K : Val C) :
    pullW (w.map (Slice.whisker · P' Q')) (pullW (u.map (Slice.whisker · [] (M' ++ Q')))
        (pullW (v.map (Slice.whisker · (P ++ M') [])) K)) (P' ++ (M ++ Q')) =
      pullW (u.map (Slice.whisker · [] (M ++ Q'))) (pullW (v.map (Slice.whisker · (P ++ M) []))
        (pullW (w.map (Slice.whisker · P Q)) K)) (P' ++ (M ++ Q')) := by
  have e₁ := pullW_exchange hu hw [] Q' (pullW (v.map (Slice.whisker · (P ++ M') [])) K)
  simp only [List.nil_append] at e₁
  refine e₁.symm.trans (pullW_congr (hu.whisker [] (M ++ Q')) ?_)
  have e₂ := pullW_exchange hw hv P [] K
  simp only [List.nil_append, List.append_nil] at e₂ ⊢
  exact eq_of_line_eq (by simp) e₂

/-- A single slice in the middle passes words on the two sides. -/
theorem pre_middle {P P' Q Q' : List (TangleEnd C)} {u v : List (Sl C)}
    (hu : IsPath P' u P) (hv : IsPath Q' v Q) (l r : List (TangleEnd C))
    (G : Generator C (Box C)) {K K₁ : Val C}
    (e : K (P' ++ ((l ++ (G.tgt ++ r)) ++ Q')) =
      pullW (u.map (Slice.whisker · [] ((l ++ (G.tgt ++ r)) ++ Q')))
        (pullW (v.map (Slice.whisker · (P ++ (l ++ (G.tgt ++ r))) [])) K₁)
        (P' ++ ((l ++ (G.tgt ++ r)) ++ Q'))) :
    pre ⟨P' ++ l, G, r ++ Q'⟩ K (P' ++ ((l ++ (G.src ++ r)) ++ Q')) =
      pullW (u.map (Slice.whisker · [] ((l ++ (G.src ++ r)) ++ Q')))
        (pullW (v.map (Slice.whisker · (P ++ (l ++ (G.src ++ r))) []))
          (pre ⟨P ++ l, G, r ++ Q⟩ K₁)) (P' ++ ((l ++ (G.src ++ r)) ++ Q')) := by
  have hw : IsPath (l ++ (G.src ++ r)) [(⟨l, G, r⟩ : Sl C)] (l ++ (G.tgt ++ r)) := ⟨rfl, rfl⟩
  refine Eq.trans ?_ (pullW_middle hu hv hw K₁)
  exact pullW_congr (w := [_]) (t := P' ++ ((l ++ (G.tgt ++ r)) ++ Q'))
    ⟨by simp [Slice.src], by simp [IsPath, Slice.tgt]⟩ e

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem exists_split_two_at {β : Type*} {M : List β} {i : ℕ} (hi : i + 1 < M.length) :
    ∃ l a b r, M = l ++ a :: b :: r ∧ l.length = i := by
  obtain ⟨l, r, e, e'⟩ := exists_split (L := M) (p := i) (a := M[i]) (by simp)
  cases r with
  | nil =>
    have := congrArg List.length e
    simp at this
    omega
  | cons b r => exact ⟨l, _, b, r, e, e'⟩

/-- **A piece in a window keeps the relation of two families.** -/
theorem window_step (hj : IsRightDualCoend F j) {P P' Q Q' : List (TangleEnd C)}
    {u v : List (Sl C)} (hu : IsPath P' u P) (hv : IsPath Q' v Q) {Sk S₁ : St C} (h₁ : Good S₁)
    {x : Op} {w : ℕ} (hx : x.Ok w) (hw : P.length + w ≤ S₁.n) {M : List (TangleEnd C)}
    (hM : M.length = x.width w)
    (hfit : Fit (step j α h (x.shift P.length) S₁).n (step j α h (x.shift P.length) S₁).m
      (P ++ (M ++ Q)))
    (hcup : ∀ i, x = .cup i →
      (Sk.m (P'.length + i) = P'.length + i + 1 ↔ S₁.m (P.length + i) = P.length + i + 1) ∧
      (S₁.m (P.length + i) ≠ P.length + i + 1 →
        joinEnd (P'.length + i) Sk.m (P' ++ (M ++ Q')) =
          joinEnd (P.length + i) S₁.m (P ++ (M ++ Q))))
    (hval : ∀ M' : List (TangleEnd C), M'.length = w → Fit S₁.n S₁.m (P ++ (M' ++ Q)) →
      Sk.val (P' ++ (M' ++ Q')) = pullW (u.map (Slice.whisker · [] (M' ++ Q')))
        (pullW (v.map (Slice.whisker · (P ++ M') [])) S₁.val) (P' ++ (M' ++ Q'))) :
    (step j α h (x.shift P'.length) Sk).val (P' ++ (M ++ Q')) =
      pullW (u.map (Slice.whisker · [] (M ++ Q'))) (pullW (v.map (Slice.whisker · (P ++ M) []))
        (step j α h (x.shift P.length) S₁).val) (P' ++ (M ++ Q')) := by
  -- the merged family at the merged line, read through a fixed slice
  have key : ∀ (l r : List (TangleEnd C)) (G : Generator C (Box C)) (S : List (TangleEnd C) → Sl C)
      (K : Val C), M = l ++ (G.src ++ r) → (l ++ (G.tgt ++ r)).length = w →
      Fit S₁.n S₁.m (P ++ ((l ++ (G.tgt ++ r)) ++ Q)) →
      K = (fun L => pre (S L) S₁.val L) →
      S (P ++ (M ++ Q)) = ⟨P ++ l, G, r ++ Q⟩ →
      pre ⟨P' ++ l, G, r ++ Q'⟩ Sk.val (P' ++ (M ++ Q')) =
        pullW (u.map (Slice.whisker · [] (M ++ Q')))
          (pullW (v.map (Slice.whisker · (P ++ M) [])) K) (P' ++ (M ++ Q')) := by
    rintro l r G S K rfl hl hf rfl hS
    refine (pre_middle hu hv l r G (hval _ hl hf)).trans
      (pullW_congr (hu.whisker [] _) ?_)
    have p : IsPath (P ++ ((l ++ (G.src ++ r)) ++ Q'))
        (v.map (Slice.whisker · (P ++ (l ++ (G.src ++ r))) [])) (P ++ ((l ++ (G.src ++ r)) ++ Q))
            := by
      have p₀ := hv.whisker (P ++ (l ++ (G.src ++ r))) []
      simpa [List.append_assoc] using p₀
    exact eq_of_line_eq (by simp) (pullW_congr p (K := pre ⟨P ++ l, G, r ++ Q⟩ S₁.val)
      (K' := fun L => pre (S L) S₁.val L) (by simp only [hS]))
  cases x with
  | cross i o =>
    change i + 1 < w at hx
    change M.length = w at hM
    obtain ⟨l, a, b, r, rfl, rfl⟩ := exists_split_two_at (M := M) (i := i) (by omega)
    have e : ∀ (A B : List (TangleEnd C)), crossS (A ++ ((l ++ a :: b :: r) ++ B))
        (A.length + l.length) o = ⟨A ++ l, .crossing a b o, r ++ B⟩ := fun A B => by
      rw [← crossS_append (A ++ l) (r ++ B) a b o]; simp
    show pre (crossS _ _ o) _ _ = _
    rw [e P' Q']
    refine key l r (.crossing a b o) (fun L => crossS L (P.length + l.length) o) _
      (by simp [Generator.src]) (by simp [Generator.tgt] at hM ⊢; omega) ?_ rfl (e P Q)
    have := Fit.swapAt (i := P.length + l.length) (n := S₁.n) (m := S₁.m) (by omega) hfit
    rwa [show P ++ ((l ++ a :: b :: r) ++ Q) = (P ++ l) ++ a :: b :: (r ++ Q) by simp,
      show P.length + l.length = (P ++ l).length by simp, swapAt_append,
      show (P ++ l) ++ b :: a :: (r ++ Q) =
        P ++ ((l ++ ((Generator.crossing (Coupon := Box C) a b o).tgt ++ r)) ++ Q) by
        simp [Generator.tgt]] at this
  | cap i =>
    change i ≤ w at hx
    change M.length = w + 2 at hM
    obtain ⟨l, a, b, r, rfl, rfl⟩ := exists_split_two_at (M := M) (i := i) (by omega)
    have hc := Fit.capEnds (n := S₁.n) (i := P.length + l.length) (by omega) hfit
    obtain rfl : b = a.flip := by
      rw [show P ++ ((l ++ a :: b :: r) ++ Q) = (P ++ l) ++ a :: b :: (r ++ Q) by simp,
        show P.length + l.length = (P ++ l).length by simp,
        List.getElem?_append_right (show (P ++ l).length ≤ (P ++ l).length + 1 by omega)] at hc
      simpa using hc
    have e : ∀ (A B : List (TangleEnd C)), capS (A ++ ((l ++ a :: a.flip :: r) ++ B))
        (A.length + l.length) = ⟨A ++ l, .cap a, r ++ B⟩ := fun A B => by
      rw [← capS_append (A ++ l) (r ++ B) a a.flip]; simp
    show pre (capS _ _) _ _ = _
    rw [e P' Q']
    refine key l r (.cap a) (fun L => capS L (P.length + l.length)) _
      (by simp [Generator.src]) (by simp [Generator.tgt] at hM ⊢; omega) ?_ rfl (e P Q)
    have := Fit.erase2 (n := S₁.n) (i := P.length + l.length) (by omega) hfit
    rwa [show P ++ ((l ++ a :: a.flip :: r) ++ Q) = (P ++ l) ++ a :: a.flip :: (r ++ Q) by simp,
      show P.length + l.length = (P ++ l).length by simp, erase2_append,
      show (P ++ l) ++ (r ++ Q) =
        P ++ ((l ++ ((Generator.cap (Coupon := Box C) a).tgt ++ r)) ++ Q) by
        simp [Generator.tgt]] at this
  | ring i k =>
    change i + k ≤ w at hx
    change M.length = w at hM
    obtain ⟨l, s, r, rfl, rfl, rfl⟩ : ∃ l s r, M = l ++ (s ++ r) ∧ l.length = i ∧ s.length = k :=
      ⟨M.take i, (M.drop i).take k, M.drop (i + k), by
        rw [← List.drop_drop, List.take_append_drop, List.take_append_drop],
        by simp; omega, by simp; omega⟩
    have e : ∀ (A B : List (TangleEnd C)), ringS h (A ++ ((l ++ (s ++ r)) ++ B))
        (A.length + l.length) s.length =
          ⟨A ++ l, .coupon (show Box C s s from h.app _), r ++ B⟩ := fun A B => by
      have := ringS_append h (A ++ l) s (r ++ B)
      simpa [natS, Slice.whisker, List.append_assoc] using this
    show pre (ringS h _ _ _) _ _ = _
    rw [e P' Q']
    exact key l r (.coupon (show Box C s s from h.app _))
      (fun L => ringS h L (P.length + l.length) s.length) _ rfl
      (by simpa [Generator.tgt] using hM) hfit rfl (e P Q)
  | cup i =>
    change i + 1 < w at hx
    change M.length = w - 2 at hM
    obtain ⟨hiff, hjoin⟩ := hcup i rfl
    obtain ⟨l, r, rfl, rfl⟩ : ∃ l r, M = l ++ r ∧ l.length = i :=
      ⟨M.take i, M.drop i, (List.take_append_drop i M).symm, by simp; omega⟩
    have hlr : l.length + r.length = w - 2 := by simpa using hM
    show (if _ then _ else _ : Val C) _ = _
    by_cases hc : S₁.m (P.length + l.length) = P.length + l.length + 1
    · simp only [if_pos (hiff.2 hc), step, Op.shift, if_pos hc]
      have hN : ∀ c : TangleEnd C, Fit S₁.n S₁.m (insert2 (P ++ ((l ++ r) ++ Q))
          (P.length + l.length) c c.flip) := fun c =>
        Fit.insert2_close h₁.pairing (by omega) hc hfit c
      obtain ⟨H, hH⟩ := h₁.exists_isLift hj (i := P.length + l.length) (by omega) hc
        (N := P ++ ((l ++ r) ++ Q)) hfit.1 fun y hy _ _ c => (hN c).2 y hy
      obtain ⟨e₁, e₂⟩ := take_drop_length (P ++ l) (r ++ Q)
      rw [show P.length + l.length = (P ++ l).length by simp,
        show P ++ ((l ++ r) ++ Q) = (P ++ l) ++ (r ++ Q) by simp, e₁, e₂] at hH
      have hu' := hu.whisker [] l
      have hv' := hv.whisker r []
      simp only [List.nil_append, List.append_nil] at hu' hv'
      have := closeV_words (α := α) hj hu' hv' true (K₀ := Sk.val) hH fun X => ?_
      · rw [show P'.length + l.length = (P' ++ l).length by simp,
          show P.length + l.length = (P ++ l).length by simp,
          show P' ++ ((l ++ r) ++ Q') = (P' ++ l) ++ (r ++ Q') by simp, this]
        simp [Function.comp_def, Slice.whisker, List.append_assoc]
      · have hf := hN (X, true)
        rw [show P.length + l.length = (P ++ l).length by simp,
          show P ++ ((l ++ r) ++ Q) = (P ++ l) ++ (r ++ Q) by simp,
          insert2_append] at hf
        have := hval (l ++ (X, true) :: (X, false) :: r) (by simp; omega)
          (by simpa [TangleEnd.flip, List.append_assoc] using hf)
        refine eq_of_line_eq (L' := P' ++ ((l ++ (X, true) :: (X, false) :: r) ++ Q')) (by simp) ?_
        simpa [Function.comp_def, Slice.whisker, List.append_assoc] using this
    · simp only [if_neg (fun e => hc (hiff.1 e)), step, Op.shift, if_neg hc]
      rw [hjoin hc]
      have e : ∀ (A B : List (TangleEnd C)) (c : TangleEnd C),
          cupS (A ++ ((l ++ r) ++ B)) (A.length + l.length) c = ⟨A ++ l, .cup c, r ++ B⟩ :=
        fun A B c => by rw [← cupS_append (A ++ l) (r ++ B) c]; simp
      rw [e P' Q']
      refine key l r (.cup _)
        (fun L => cupS L (P.length + l.length) (joinEnd (P.length + l.length) S₁.m L)) _
        (by simp [Generator.src]) (by simp [Generator.tgt]; omega) ?_ rfl (e P Q _)
      have := Fit.insert2_join (i := P.length + l.length) h₁.pairing (by omega) hc hfit
      generalize joinEnd (P.length + l.length) S₁.m (P ++ ((l ++ r) ++ Q)) = c at this ⊢
      rwa [show P ++ ((l ++ r) ++ Q) = (P ++ l) ++ (r ++ Q) by simp,
        show P.length + l.length = (P ++ l).length by simp, insert2_append,
        show (P ++ l) ++ c :: c.flip :: (r ++ Q) =
          P ++ ((l ++ ((Generator.cup (Coupon := Box C) c).tgt ++ r)) ++ Q) by
          simp [Generator.tgt]] at this

end Kirby.KL

end
