import Canon.DGGPR.StateSpace.Proofs.Words.Coaction
import Canon.DGGPR.StateSpace.Proofs.Words.Family
import Canon.DGGPR.StateSpace.Proofs.Words.ValueExchange

/-!
# The coaction on a red strand as a natural family of plain words

A bichrome coupon is read through the coaction of the coend on its red strand.  Beside a strand of a
projective colour the coaction has plain words: a coupon on the projective strand and crossings.
Any two of them may be exchanged, and together they form a natural family.

## Main definitions

* `DGGPR.SameBetween`: two words between the same lines with one value.
* `DGGPR.IsCoactionWord`: a plain word in the place of the coaction.

## Main results

* `DGGPR.isCoactionWord_fingerWord`: there is such a word beside a projective strand.
* `DGGPR.isFamily_of_isCoactionWord`: **the words form a natural family**.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction Lyubashenko.Bichrome

noncomputable section

namespace DGGPR

universe w v u

section Copies

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {red : κ → Prop}

/-- A strand that passes recoloured strands is a recoloured copy. -/
theorem alike_passRight_of_length (x x' : TangleEnd κ) (o : Bool) :
    ∀ {s s' : List (TangleEnd κ)}, s.length = s'.length →
      List.Forall₂ (Alike (Coupon := Coupon) red) (passRight x o s) (passRight x' o s')
  | [], [], _ => .nil
  | b :: s, b' :: s', h => by
    have h' : s.length = s'.length := by simpa using h
    simp only [passRight]
    exact .cons (.crossing _ _ _ _ o rfl h')
      (alike_map_whisker (alike_passRight_of_length x x' o h') rfl rfl)

/-- Bundles of recoloured strands cross in a recoloured copy. -/
theorem alike_braidWord (o : Bool) {t t' : List (TangleEnd κ)} (ht : t.length = t'.length) :
    ∀ {s s' : List (TangleEnd κ)}, s.length = s'.length →
      List.Forall₂ (Alike (Coupon := Coupon) red) (braidWord o s t) (braidWord o s' t')
  | [], [], _ => .nil
  | a :: s, a' :: s', h => by
    have h' : s.length = s'.length := by simpa using h
    simp only [braidWord]
    exact List.rel_append (alike_map_whisker (l := [a]) (l' := [a']) (r := []) (r' := [])
      (alike_braidWord o ht h') rfl rfl) (alike_map_whisker (l := []) (l' := []) (r := s) (r' := s')
        (alike_passRight_of_length a a' o ht) rfl h')

end Copies

section Same

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] {S T U : List (TangleEnd C)}
  {w w' w'' : List (Sl C)}

/-- Two words between the same lines with one value. -/
def SameBetween (S T : List (TangleEnd C)) (w w' : List (Sl C)) : Prop :=
  ∃ (h : IsPath S w T) (h' : IsPath S w' T), evalPath id boxMap w h = evalPath id boxMap w' h'

/-- A word has the value of itself. -/
theorem SameBetween.refl (h : IsPath S w T) : SameBetween S T w w := ⟨h, h, rfl⟩

/-- The relation is symmetric. -/
theorem SameBetween.symm (e : SameBetween S T w w') : SameBetween S T w' w :=
  ⟨e.2.1, e.1, e.2.2.symm⟩

/-- The relation is transitive. -/
theorem SameBetween.trans (e : SameBetween S T w w') (e' : SameBetween S T w' w'') :
    SameBetween S T w w'' :=
  ⟨e.1, e'.2.1, e.2.2.trans e'.2.2⟩

/-- The words have one value. -/
theorem SameBetween.same (e : SameBetween S T w w') : Same w w' := ⟨S, T, e.1, e.2.1, e.2.2⟩

/-- Isotopic words have one value. -/
theorem SameBetween.of_isotopic (e : WordIsotopic S T w w') : SameBetween S T w w' :=
  ⟨e.1, e.2.1, eval_eq_of_equivalent (respectsCouponMoves (id : C → C) boxMap) e.2.2⟩

/-- Words above words of one value. -/
theorem SameBetween.append {v v' : List (Sl C)} (e : SameBetween S T w w')
    (e' : SameBetween T U v v') : SameBetween S U (w ++ v) (w' ++ v') := by
  obtain ⟨p, p', e⟩ := e
  obtain ⟨q, q', e'⟩ := e'
  refine ⟨p.append q, p'.append q', ?_⟩
  rw [evalPath_append id boxMap p q, evalPath_append id boxMap p' q', e, e']

/-- Words of one value between further strands. -/
theorem SameBetween.whisker (e : SameBetween S T w w') (l r : List (TangleEnd C)) :
    SameBetween (l ++ (S ++ r)) (l ++ (T ++ r)) (w.map (Slice.whisker · l r))
      (w'.map (Slice.whisker · l r)) := by
  obtain ⟨p, p', e⟩ := e
  refine ⟨p.whisker l r, p'.whisker l r, ?_⟩
  rw [evalPath_whisker id boxMap l r p, evalPath_whisker id boxMap l r p', e]

/-- Words with one value that start on one line end on one line. -/
theorem sameBetween_of_same (e : Same w w') (h : IsPath S w T) (h' : IsPath S w' T) :
    SameBetween S T w w' := by
  have key : ∀ {v v' : List (Sl C)} (p : IsPath S v T) (p' : IsPath S v' T),
      v = w.map (Slice.whisker · [] []) → v' = w'.map (Slice.whisker · [] []) →
        evalPath id boxMap v p = evalPath id boxMap v' p' := by
    rintro _ _ p p' rfl rfl
    obtain ⟨_, he⟩ := evalEq_step id boxMap e [] [] p p'
    simpa using he
  exact ⟨h, h', key h h' (map_whisker_nil w).symm (map_whisker_nil w').symm⟩

end Same

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] {F G : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {red : C → Prop}
  {p : TangleEnd C}

/-- The finger has the value of the coaction. -/
theorem sameBetween_fingerWord {h : Box C [p] [(G, false), (G, true), (F, true), p]}
    {e : TangleEnd C} (he : Same (emissionWord h e) [⟨[], .coupon (coactionBox j e), [p]⟩])
    (L : List (TangleEnd C)) :
    SameBetween (e :: (L ++ [p])) (e :: (F, true) :: (L ++ [p])) (fingerWord h e L)
      [⟨[], .coupon (coactionBox j e), L ++ [p]⟩] := by
  have hb : IsPath [e] [(⟨[], .coupon (coactionBox j e), []⟩ : Sl C)] [e, (F, true)] := ⟨rfl, rfl⟩
  have h₁ : IsPath (e :: (L ++ [p])) ((braidWord (Coupon := Box C) true L [p]).map
      (Slice.whisker · [e] [])) (e :: p :: L) := by
    simpa using (isPath_braidWord (Coupon := Box C) true L [p]).whisker [e] []
  have h₂ : IsPath (e :: (F, true) :: p :: L) ((braidWord (Coupon := Box C) false [p] L).map
      (Slice.whisker · [e, (F, true)] [])) (e :: (F, true) :: (L ++ [p])) := by
    simpa using (isPath_braidWord (Coupon := Box C) false [p] L).whisker [e, (F, true)] []
  have e₁ : SameBetween [e, p] [e, (F, true), p] (emissionWord h e)
      [⟨[], .coupon (coactionBox j e), [p]⟩] :=
    sameBetween_of_same he (isPath_emissionWord h e) ⟨rfl, rfl⟩
  have e₂ := (SameBetween.refl h₁).append (((by simpa [Slice.whisker] using e₁.whisker [] L :
    SameBetween (e :: p :: L) (e :: (F, true) :: p :: L)
      ((emissionWord h e).map (Slice.whisker · [] L)) [⟨[], .coupon (coactionBox j e), p :: L⟩]
        )).append (SameBetween.refl h₂))
  refine e₂.trans (.of_isotopic ?_)
  have e₃ := (wordIsotopic_comm hb (isPath_braidWord (Coupon := Box C) false [p] L) []).appendLeft
    (v := (braidWord true L [p]).map (Slice.whisker · [e] [])) (u := e :: (L ++ [p]))
    (by simpa using h₁)
  have e₄ := ((wordIsotopic_braidWord_back (Coupon := Box C) true L [p]).whisker [e] []).appendRight
    (v := [⟨[], .coupon (coactionBox j e), L ++ [p]⟩]) (u := e :: (F, true) :: (L ++ [p]))
    ⟨by simp [Slice.src, Generator.src], by simp [IsPath, Slice.tgt, Generator.tgt]⟩
  simp only [List.map_cons, List.map_nil, List.map_append, Slice.whisker, List.append_nil,
    List.nil_append, List.append_assoc, List.cons_append, Bool.not_true] at e₃ e₄ ⊢
  exact e₃.trans e₄

variable (red j) in
/-- The plain word `w` **takes the place of the coaction** on the strand at `e` beside the line `M`:
for every recolouring of the red strands a recoloured copy of it has the value of the coaction. -/
structure IsCoactionWord (e : TangleEnd C) (M : List (TangleEnd C)) (w : List (Sl C)) : Prop where
  plain : IsPlain red (e :: M) (e :: (F, true) :: M) w
  copy {e' : TangleEnd C} {M' : List (TangleEnd C)} (h : Recoloured red (e :: M) (e' :: M')) :
    ∃ w', List.Forall₂ (Alike red) w w' ∧
      SameBetween (e' :: M') (e' :: (F, true) :: M') w' [⟨[], .coupon (coactionBox j e'), M'⟩]

variable {e : TangleEnd C} {M : List (TangleEnd C)} {w w' : List (Sl C)}

/-- Further strands on the right. -/
theorem IsCoactionWord.right (hw : IsCoactionWord j red e M w) (K : List (TangleEnd C)) :
    IsCoactionWord j red e (M ++ K) (w.map (Slice.whisker · [] K)) where
  plain := by simpa using hw.plain.right K
  copy {e' M'} h := by
    obtain ⟨l, r, h', hl, hr⟩ := Recoloured.of_append (S := e :: M) (S' := K) (L := e' :: M') h
    obtain ⟨M₀, rfl, rfl⟩ : ∃ M₀, l = e' :: M₀ ∧ M' = M₀ ++ r := by
      cases hl with
      | cons _ _ => simp at h'; exact ⟨_, by rw [h'.1], h'.2⟩
    obtain ⟨w', a, e₁⟩ := hw.copy hl
    refine ⟨w'.map (Slice.whisker · [] r), alike_map_whisker a rfl hr.length_eq.symm, ?_⟩
    simpa [Slice.whisker] using e₁.whisker [] r

/-- A finger takes the place of the coaction. -/
theorem isCoactionWord_fingerWord {h : Box C [p] [(G, false), (G, true), (F, true), p]}
    (hh : ∀ e, Same (emissionWord h e) [⟨[], .coupon (coactionBox j e), [p]⟩]) (hp : ¬ red p.1)
    (hG : ¬ red G) (hF : ¬ red F) (e : TangleEnd C) (L : List (TangleEnd C)) :
    IsCoactionWord j red e (L ++ [p]) (fingerWord h e L) where
  plain := isPlain_fingerWord h hp hG hF e L
  copy {e' M'} h' := by
    obtain ⟨l, r, hM, hl, hr⟩ := Recoloured.of_append (S := e :: L) (S' := [p]) (L := e' :: M') h'
    obtain ⟨L', rfl, rfl⟩ : ∃ L', l = e' :: L' ∧ M' = L' ++ r := by
      cases hl with
      | cons _ _ => simp at hM; exact ⟨_, by rw [hM.1], hM.2⟩
    obtain rfl : r = [p] := hr.eq_of_blue (by simpa using hp)
    have hL : L.length = L'.length := by simpa using hl.length_eq.symm
    refine ⟨fingerWord h e' L', ?_, sameBetween_fingerWord (hh e') L'⟩
    refine List.rel_append (alike_map_whisker (l := [e]) (l' := [e']) (r := []) (r' := [])
      (alike_braidWord true rfl hL) rfl rfl) (List.rel_append
        (alike_map_whisker (l := []) (l' := []) (r := L) (r' := L') ?_ rfl hL)
        (alike_map_whisker (l := [e, (F, true)]) (l' := [e', (F, true)]) (r := []) (r' := [])
          (alike_braidWord false hL rfl) rfl rfl))
    exact .cons (.lowered rfl rfl rfl) (.cons (.crossing _ _ _ _ true rfl rfl)
      (.cons (.crossing _ _ _ _ true rfl rfl) (.cons (.cap _ _ rfl rfl) .nil)))

variable [HasZeroMorphisms C] {hj : IsRightDualCoend F j} {α : 𝟙_ C ⟶ F} {I : ObjectProperty C}
  {hI : ModifiedTrace.IsIdeal I} {k : Type w} [Zero k]
  {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}
  {ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
    t P (f ≫ g) = t Q (g ≫ f)}

/-- **Words in the place of the coaction may be exchanged**, beside a based strand. -/
theorem IsCoactionWord.rel (hM : IsBased (fun X => ¬ red X ∧ I X) M)
    (hw : IsCoactionWord j red e M w) (hw' : IsCoactionWord j red e M w') :
    (valueExchange hj α red hI ht).Rel (e :: M) (e :: (F, true) :: M) w w' := by
  refine valueExchange_of_copies ((hM.append_left [e]).append_right _) hw.plain hw'.plain
    fun L hL => ?_
  obtain ⟨e', M', rfl⟩ : ∃ e' M', L = e' :: M' := by cases hL; exact ⟨_, _, rfl⟩
  obtain ⟨v, a, s⟩ := hw.copy hL
  obtain ⟨v', a', s'⟩ := hw'.copy hL
  exact ⟨_, v, v', a, a', s.1, s'.1, (s.trans s'.symm).same⟩

/-- **The words in the place of the coaction form a natural family.** -/
theorem isFamily_of_isCoactionWord (hG : ¬ red G) (hF : ¬ red F)
    (hh : ∀ p : TangleEnd C, ¬ red p.1 → I p.1 →
      ∃ h : Box C [p] [(G, false), (G, true), (F, true), p],
        ∀ e, Same (emissionWord h e) [⟨[], .coupon (coactionBox j e), [p]⟩])
    {f : List (TangleEnd C) → List (Sl C)}
    (hf : ∀ M, IsBased (fun X => ¬ red X ∧ I X) M → IsCoactionWord j red e M (f M)) :
    IsFamily (valueExchange hj α red hI ht) [e] [e, (F, true)] f where
  plain hM := (hf _ hM).plain
  append K hM := by
    simpa using IsCoactionWord.rel (hM.append_right K) (hf _ (hM.append_right K))
      ((hf _ hM).right K)
  natural {M N u} hM hN hu := by
    have hb := (hM.append_left [e]).append_right (e :: (F, true) :: N)
    have pl : IsPlain red (e :: M) (e :: (F, true) :: N) (f M ++ u.map
        (Slice.whisker · [e, (F, true)] [])) :=
      (hf _ hM).plain.append (by simpa using hu.left [e, (F, true)])
    have pr : IsPlain red (e :: M) (e :: (F, true) :: N) (u.map (Slice.whisker · [e] []) ++ f N) :=
      IsPlain.append (by simpa using hu.left [e]) (hf _ hN).plain
    -- beside a strand on the right of everything the words are fingers
    have key : ∀ K, IsBased (fun X => ¬ red X ∧ I X) K →
        (valueExchange hj α red hI ht).Rel (e :: (M ++ K)) (e :: (F, true) :: (N ++ K))
          ((f M ++ u.map (Slice.whisker · [e, (F, true)] [])).map (Slice.whisker · [] K))
          ((u.map (Slice.whisker · [e] []) ++ f N).map (Slice.whisker · [] K)) := by
      rintro K ⟨p, hp, hpr, hpI⟩
      obtain ⟨A, B, rfl⟩ := List.append_of_mem hp
      obtain ⟨h, hh⟩ := hh p hpr hpI
      have hK : IsBased (fun X => ¬ red X ∧ I X) (A ++ p :: B) := ⟨p, hp, hpr, hpI⟩
      have finger : ∀ {L : List (TangleEnd C)}, IsBased (fun X => ¬ red X ∧ I X) L →
          (valueExchange hj α red hI ht).Rel (e :: (L ++ (A ++ p :: B)))
            (e :: (F, true) :: (L ++ (A ++ p :: B))) ((f L).map (Slice.whisker · [] (A ++ p :: B)))
            ((fingerWord h e (L ++ A)).map (Slice.whisker · [] B)) := fun {L} hL =>
        IsCoactionWord.rel (hL.append_right _) ((hf _ hL).right _) (by
          simpa using (isCoactionWord_fingerWord hh hpr hG hF e (L ++ A)).right B)
      have pu : IsPlain red (M ++ A) (N ++ A) (u.map (Slice.whisker · [] A)) := hu.right A
      have h₁ := Exchange.append_right (finger hM) (U := e :: (F, true) :: (N ++ (A ++ p :: B)))
        (v := u.map (Slice.whisker · [e, (F, true)] (A ++ p :: B)))
        (by simpa using hu.whisker [e, (F, true)] (A ++ p :: B))
      have h₂ := Exchange.append_left (S := e :: (M ++ (A ++ p :: B)))
        (u := u.map (Slice.whisker · [e] (A ++ p :: B)))
        (by simpa using hu.whisker [e] (A ++ p :: B)) (finger hN)
      have h₃ := (wordIsotopic_fingerWord h e pu.path).whisker [] B
      simp only [List.map_append, map_whisker_map_whisker, List.append_nil, List.nil_append,
        List.append_assoc, List.cons_append] at h₁ h₂ h₃ ⊢
      exact (valueExchange hj α red hI ht).trans h₁ ((valueExchange hj α red hI ht).trans
        ((valueExchange hj α red hI ht).isotopic (((hK.append_left (e :: M))).append_right _)
          (Exchange.plain_right h₁) h₃) ((valueExchange hj α red hI ht).symm h₂))
    refine Exchange.cancel_right hb pl pr ?_
    simpa using key _ ((hM.append_left [e]).append_left (dualEnds ([e] ++ M)))

end DGGPR

end
