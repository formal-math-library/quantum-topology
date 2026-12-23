import Canon.DGGPR.StateSpace.Proofs.Words.Exchange
import Canon.Lyubashenko.Proofs.Bichrome.Invariance

/-!
# Words that may be exchanged in closed words without changing the value

Two plain words between the same lines are related when, in every closed plain word, the one may be
put for the other: the colour of the ideal is kept, and so is the value.  This is an exchange
relation.  Beside a blue strand of the ideal two words are related as soon as their recoloured
copies have one value.

## Main definitions

* `DGGPR.valueExchange`: the exchange relation of the value.

## Main results

* `DGGPR.valueExchange_of_copies`: words with recoloured copies of one value.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction Lyubashenko.Bichrome

noncomputable section

namespace DGGPR

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} (hj : IsRightDualCoend F j) (α : 𝟙_ C ⟶ F)
  (red : C → Prop) {I : ObjectProperty C} (hI : ModifiedTrace.IsIdeal I) {k : Type w} [Zero k]
  {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}
  (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
    t P (f ≫ g) = t Q (g ≫ f))

/-- The second word may be put for the first in every closed plain word. -/
def IsExchangeable (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F)
    (t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k) (S T : List (TangleEnd C))
    (u v : List (Sl C)) : Prop :=
  ∀ (l r : List (TangleEnd C)) (b a : List (Sl C)), IsPlain red [] (l ++ (S ++ r)) b →
    IsPlain red (l ++ (T ++ r)) [] a →
    IsAdmissible red I (b ++ (u.map (Slice.whisker · l r) ++ a)) →
    IsAdmissible red I (b ++ (v.map (Slice.whisker · l r) ++ a)) ∧
      value j α red t (b ++ (u.map (Slice.whisker · l r) ++ a)) =
        value j α red t (b ++ (v.map (Slice.whisker · l r) ++ a))

/-- **The exchange relation of the value.** -/
def valueExchange : Exchange (Box C) red fun X => ¬ red X ∧ I X where
  Rel S T u v := IsPlain red S T u ∧ IsPlain red S T v ∧
    IsExchangeable α red j t S T u v ∧ IsExchangeable α red j t S T v u
  plain_left h := h.1
  refl h := ⟨h, h, fun _ _ _ _ _ _ ha => ⟨ha, rfl⟩, fun _ _ _ _ _ _ ha => ⟨ha, rfl⟩⟩
  symm h := ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
  trans h h' := by
    refine ⟨h.1, h'.2.1, fun l r b a hb ha hu => ?_, fun l r b a hb ha hu => ?_⟩
    · obtain ⟨h₁, e₁⟩ := h.2.2.1 l r b a hb ha hu
      obtain ⟨h₂, e₂⟩ := h'.2.2.1 l r b a hb ha h₁
      exact ⟨h₂, e₁.trans e₂⟩
    · obtain ⟨h₁, e₁⟩ := h'.2.2.2 l r b a hb ha hu
      obtain ⟨h₂, e₂⟩ := h.2.2.2 l r b a hb ha h₁
      exact ⟨h₂, e₁.trans e₂⟩
  append := by
    have key : ∀ {S T U : List (TangleEnd C)} {u u' v v' : List (Sl C)}, IsPlain red S T u' →
        IsPlain red T U v → IsExchangeable α red j t S T u u' →
        IsExchangeable α red j t T U v v' → IsExchangeable α red j t S U (u ++ v) (u' ++ v') := by
      intro S T U u u' v v' pu pv h h' l r b a hb ha hu
      obtain ⟨h₁, e₁⟩ := h l r b (v.map (Slice.whisker · l r) ++ a) hb ((pv.whisker l r).append ha)
        (by simpa using hu)
      obtain ⟨h₂, e₂⟩ := h' l r (b ++ u'.map (Slice.whisker · l r)) a (hb.append (pu.whisker l r))
        ha (by simpa using h₁)
      simp only [List.map_append, List.append_assoc] at e₁ e₂ h₂ ⊢
      exact ⟨h₂, e₁.trans e₂⟩
    intro S T U u u' v v' h h'
    exact ⟨h.1.append h'.1, h.2.1.append h'.2.1, key h.2.1 h'.1 h.2.2.1 h'.2.2.1,
      key h.1 h'.2.1 h.2.2.2 h'.2.2.2⟩
  whisker {S T u v} l r h := by
    have key : ∀ {u v : List (Sl C)}, IsExchangeable α red j t S T u v →
        IsExchangeable α red j t (l ++ (S ++ r)) (l ++ (T ++ r)) (u.map (Slice.whisker · l r))
          (v.map (Slice.whisker · l r)) := by
      intro u v h l' r' b a hb ha
      simp only [map_whisker_map_whisker]
      exact h (l' ++ l) (r ++ r') b a (by simpa using hb) (by simpa using ha)
    exact ⟨h.1.whisker l r, h.2.1.whisker l r, key h.2.2.1, key h.2.2.2⟩
  isotopic _ hu h := by
    have key : ∀ {S T : List (TangleEnd C)} {u v : List (Sl C)}, WordIsotopic S T u v →
        IsExchangeable α red j t S T u v := by
      intro S T u v h l r b a hb ha hu
      obtain ⟨p, p', e⟩ := ((h.whisker l r).appendRight ha.path).appendLeft hb.path
      have := value_eq_of_equivalent (red := red) (α := α) (t := t) hj hI ht e
      exact ⟨this.1.1 hu, this.2 hu⟩
    exact ⟨hu, hu.of_isotopic h, key h, key h.symm⟩

variable {hj α red hI ht}

/-- Related closed words have one value. -/
theorem value_eq_of_rel {Z Z' : List (Sl C)}
    (h : (valueExchange hj α red hI ht).Rel [] [] Z Z') (hZ : IsAdmissible red I Z) :
    IsAdmissible red I Z' ∧ value j α red t Z = value j α red t Z' := by
  simpa using h.2.2.1 [] [] [] [] (.nil _) (.nil _) (by simpa using hZ)

/-- **Words whose recoloured copies have one value may be exchanged**, beside a blue strand of the
ideal. -/
theorem valueExchange_of_copies {S T : List (TangleEnd C)} {u u' : List (Sl C)}
    (hb : IsBased (fun X => ¬ red X ∧ I X) (S ++ T)) (hu : IsPlain red S T u)
    (hu' : IsPlain red S T u')
    (h : ∀ L, Recoloured red S L → ∃ (T' : List (TangleEnd C)) (v v' : List (Sl C)),
      List.Forall₂ (Alike red) u v ∧ List.Forall₂ (Alike red) u' v' ∧
      IsPath L v T' ∧ IsPath L v' T' ∧ Same v v') :
    (valueExchange hj α red hI ht).Rel S T u u' := by
  have key : ∀ {u u' : List (Sl C)}, IsPlain red S T u → IsPlain red S T u' →
      (∀ L, Recoloured red S L → ∃ (T' : List (TangleEnd C)) (v v' : List (Sl C)),
        List.Forall₂ (Alike red) u v ∧ List.Forall₂ (Alike red) u' v' ∧
        IsPath L v T' ∧ IsPath L v' T' ∧ Same v v') →
      IsExchangeable α red j t S T u u' := by
    intro u u' hu hu' h l r b a pb pa _
    obtain ⟨c, hc, hcr, hcI⟩ := hb
    have sb := isSeparated_iff.2 pb.blue
    have sa := isSeparated_iff.2 pa.blue
    have su := isSeparated_iff.2 (hu.whisker l r).blue
    have su' := isSeparated_iff.2 (hu'.whisker l r).blue
    have hrel : ∀ {a' : List (Sl C)}, IsPath (l ++ (T ++ r)) a' [] → IsSeparated red a' →
        RelatedMiddles j α red (l ++ (S ++ r)) (u.map (Slice.whisker · l r))
          (u'.map (Slice.whisker · l r)) a' := fun ha' sa' =>
      relatedMiddles_of_same hu.path hu'.path l r ha' su su' sa' h
    have adm : ∀ {v : List (Sl C)}, IsSeparated red (v.map (Slice.whisker · l r)) →
        (∃ d ∈ (nf red (b ++ v.map (Slice.whisker · l r))).ends, I d.1) →
        IsAdmissible red I (b ++ (v.map (Slice.whisker · l r) ++ a)) := by
      rintro v sv ⟨d, hd, hdI⟩
      refine ⟨isSeparated_append.2 ⟨sb, isSeparated_append.2 ⟨sv, sa⟩⟩, d, ?_, hdI⟩
      rw [← List.append_assoc, nf_append]
      exact List.mem_append_left _ hd
    rcases List.mem_append.1 hc with hc | hc
    · -- the strand comes from below
      rcases exists_mem_ends (red := red) pb.path (a := c) (by simp [hc]) hcr with
        ⟨d, hd, -⟩ | ⟨d, hd, hd'⟩
      · exact absurd hd List.not_mem_nil
      have hdI : I d.1 := hd'.symm ▸ hcI
      refine ⟨adm su' ⟨d, by rw [nf_append]; exact List.mem_append_left _ hd, hdI⟩, ?_⟩
      exact value_eq_of_related hj hI ht pb.path (hu.path.whisker l r) (hu'.path.whisker l r)
        pa.path sb su su' sa (hrel pa.path sa) (List.mem_append_left _ hd) hdI
    · -- the strand goes on above
      obtain ⟨p, q, hpq⟩ := List.append_of_mem (show c ∈ l ++ (T ++ r) by simp [hc])
      have low : ∀ {v : List (Sl C)}, IsPlain red S T v →
          ∃ d ∈ (nf red (b ++ v.map (Slice.whisker · l r))).ends, I d.1 := by
        intro v hv
        rcases exists_mem_ends (red := red) (pb.path.append (hv.path.whisker l r)) (a := c)
          (by simp [hc]) hcr with ⟨d, hd, -⟩ | ⟨d, hd, hd'⟩
        · exact absurd hd List.not_mem_nil
        · exact ⟨d, hd, hd'.symm ▸ hcI⟩
      refine ⟨adm su' (low hu'), ?_⟩
      have ins : ∀ {v : List (Sl C)}, IsPlain red S T v →
          value j α red t (b ++ (v.map (Slice.whisker · l r) ++ a)) =
            value j α red t (b ++ (v.map (Slice.whisker · l r) ++ idSlice p q c :: a)) := by
        intro v hv
        obtain ⟨d, hd, hdI⟩ := low hv
        have := value_insert_id (α := α) (t := t) hj hI ht
          (hpq ▸ pb.path.append (hv.path.whisker l r)) (hpq ▸ pa.path)
          (isSeparated_append.2 ⟨sb, isSeparated_iff.2 (hv.whisker l r).blue⟩) sa hcr
          (List.mem_append_left _ hd) hdI
        simpa using this
      have sa' : IsSeparated red (idSlice p q c :: a) :=
        isSeparated_append.2 ⟨isSeparated_idSlice p q hcr, sa⟩
      have pa' : IsPath (l ++ (T ++ r)) (idSlice p q c :: a) [] := by
        rw [hpq]
        exact (isPath_idSlice p q c).append (hpq ▸ pa.path)
      rw [ins hu, ins hu']
      exact value_eq_of_related hj hI ht pb.path (hu.path.whisker l r) (hu'.path.whisker l r)
        pa' sb su su' sa' (hrel pa' sa') (c := c) (List.mem_append_right _ (by
          rw [nf, low_of_keep_none (x := idSlice p q c) rfl]
          simp [Normal.below, block, idSlice, Generator.tgt])) hcI
  refine ⟨hu, hu', key hu hu' h, key hu' hu fun L hL => ?_⟩
  obtain ⟨T', v, v', a, a', p, p', e⟩ := h L hL
  obtain ⟨s, t, q, q', e⟩ := e
  exact ⟨T', v', v, a', a, p', p, s, t, q', q, e.symm⟩

end DGGPR
