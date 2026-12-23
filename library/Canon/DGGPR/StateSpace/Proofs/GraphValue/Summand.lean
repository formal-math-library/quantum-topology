import Canon.DGGPR.StateSpace.Proofs.GraphValue.Words

/-!
# A summand as the label of a cycle

When the colour of a cycle is a direct sum of two objects, the morphism of a word is a sum over
choices of a summand at every end of that colour. A choice contributes nothing unless it is carried
along crossings, extrema and coupons. If only the constant choices are carried along, the morphism
for a summand is that for the sum, read on the line of the summand.

## Main results

* `DGGPR.chainEval_eq_zero_of_not_agree`: choices that differ at a coupon give zero.
* `DGGPR.lineIncl_evalPath`: the morphism for a summand.
* `DGGPR.evalPath_eq_summand`: the value of a closed word for a summand.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle Canon.ColourSplit

noncomputable section

universe w w' v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] {κ : Type w} {δ : κ} {F : κ → C} {Fb : Bool → κ → C} (D : ColourSplit δ F Fb)
  [MonoidalPreadditive C] [BraidedCategory C] [Canon.RibbonCategory C]
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))
  {Gb : ∀ b, ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t →
    (endsObject (Fb b) s ⟶ endsObject (Fb b) t)}

/-- Choices that give zero at an elementary tangle give zero at its slice. -/
theorem idem_slice_idem_eq_zero_of_gen (x : Slice κ Coupon) {S T : List Bool}
    (hS : S ∈ patterns δ x.src) (hT : T ∈ patterns δ x.tgt)
    (h : ∀ M ∈ patterns δ x.gen.src, ∀ N ∈ patterns δ x.gen.tgt,
      (S.drop x.left.length).take x.gen.src.length = M →
      (T.drop x.left.length).take x.gen.tgt.length = N →
        D.lineIdem x.gen.src M ≫ x.gen.eval F G ≫ D.lineIdem x.gen.tgt N = 0) :
    D.lineIdem x.src S ≫ x.eval F G ≫ D.lineIdem x.tgt T = 0 := by
  obtain ⟨A, hA, R, hR, rfl⟩ := mem_patterns_append hS
  obtain ⟨M, hM, B, hB, rfl⟩ := mem_patterns_append hR
  obtain ⟨A', hA', R', hR', rfl⟩ := mem_patterns_append hT
  obtain ⟨N, hN, B', hB', rfl⟩ := mem_patterns_append hR'
  have lA := length_of_mem_patterns hA
  have lA' := length_of_mem_patterns hA'
  have lM := length_of_mem_patterns hM
  have lN := length_of_mem_patterns hN
  refine (whiskerLeft_sandwich _ (tensorListAppendIso (endObject F) x.left (x.gen.src ++ x.right))
    _ (tensorListAppendIso (endObject F) x.left (x.gen.tgt ++ x.right))
    (D.lineIdem_append _ _ _ lA) (D.lineIdem_append _ _ _ lA') _).trans ?_
  rw [whiskerRight_sandwich _ (tensorListAppendIso (endObject F) x.gen.src x.right) _
    (tensorListAppendIso (endObject F) x.gen.tgt x.right)
    (D.lineIdem_append _ _ _ lM) (D.lineIdem_append _ _ _ lN),
    h M hM N hN (by simp [← lA, ← lM]) (by simp [← lA', ← lN])]
  simp
  rfl

variable (hG₀ : ∀ ⦃s t : List (TangleEnd κ)⦄ (f : Coupon s t), ∀ M ∈ patterns δ s,
  ∀ N ∈ patterns δ t, (¬ ∃ b, M = constPattern δ b s ∧ N = constPattern δ b t) →
    D.lineIdem s M ≫ G f ≫ D.lineIdem t N = 0)

include hG₀ in
/-- **Choices that differ at a coupon give zero**, if they do so for the coupon alone. -/
theorem chainEval_eq_zero_of_not_agree : ∀ {s t : List (TangleEnd κ)} (w : List (Slice κ Coupon))
    (h : IsPath s w t) {S : List Bool} {Us : List (List Bool)}, S ∈ patterns δ s →
    Us ∈ chains δ w → ¬ AgreeAtCoupons δ S w Us → D.chainEval G w h S Us = 0
  | _, _, [], _, S, Us, _, hU, hc => by
    obtain rfl : Us = [] := Finset.mem_singleton.1 hU
    exact absurd trivial hc
  | _, _, x :: w, h, S, Us, hS, hU, hc => by
    obtain ⟨rfl, h'⟩ := h
    obtain ⟨⟨U, Us⟩, hp, rfl⟩ := Finset.mem_image.1 hU
    obtain ⟨hU, hUs⟩ := Finset.mem_product.1 hp
    simp only [chainEval, List.headI, List.tail_cons, eqToHom_refl, Category.id_comp]
    by_cases hx : AgreeAtCoupons δ U w Us
    · obtain ⟨l, g, r⟩ := x
      have hx' : ¬ ∀ (s t : List (TangleEnd κ)) (f : Coupon s t), g = .coupon f →
          ∃ b, (S.drop l.length).take s.length = constPattern δ b s ∧
            (U.drop l.length).take t.length = constPattern δ b t := fun hx' => hc ⟨hx', hx⟩
      push Not at hx'
      obtain ⟨s, t, f, rfl, hf⟩ := hx'
      rw [← D.lineIdem_chainEval G w h' U Us, ← Category.assoc (Slice.eval _ _ _),
        ← Category.assoc (D.lineIdem _ S)]
      rw [idem_slice_idem_eq_zero_of_gen D G ⟨l, .coupon f, r⟩ hS hU fun M hM N hN eM eN =>
        hG₀ f M hM N hN fun ⟨b, hb⟩ => hf b (eM.trans hb.1) (eN.trans hb.2), Limits.zero_comp]
    · rw [chainEval_eq_zero_of_not_agree w h' hU hUs hx]
      simp

variable (hG : ∀ b ⦃s t : List (TangleEnd κ)⦄ (box : Coupon s t),
  D.lineIncl b s ≫ G box ≫ D.lineProj b t = Gb b box)

include hG in
/-- **The value of a closed word for a summand** is that for the sum, if only the constant choices
are carried along and the other summand has the value zero. -/
theorem evalPath_eq_summand {w : List (Slice κ Coupon)} (h : IsPath [] w [])
    (hconst : ∀ Us ∈ chains δ w, IsChain [] w Us → ∃ b, Us = constChain δ b w)
    (h₀ : evalPath (Fb false) (Gb false) w h = 0) :
    evalPath F G w h = evalPath (Fb true) (Gb true) w h := by
  have e := D.sum_chainEval G w h []
  rw [Finset.sum_eq_single_of_mem _ (constChain_mem true w) fun Us hU hne => ?_] at e
  · rw [← Category.id_comp (evalPath F G w h)]
    exact e.symm.trans ((D.chainEval_constChain G hG true w h).trans
      ((Category.id_comp _).trans (Category.comp_id _)))
  · by_cases hc : IsChain [] w Us
    · obtain ⟨_ | _, rfl⟩ := hconst Us hU hc
      · refine (D.chainEval_constChain G hG false w h).trans ?_
        rw [h₀, Limits.zero_comp, Limits.comp_zero]
      · exact absurd rfl hne
    · exact D.chainEval_eq_zero G w h (by simp [patterns]) hU hc

include hG₀ hG in
/-- **The morphism for a summand** is that for the sum on the line of the summand, if only the
constant choices are carried along from it. -/
theorem lineIncl_evalPath (b : Bool) {s t : List (TangleEnd κ)} (w : List (Slice κ Coupon))
    (h : IsPath s w t)
    (hconst : ∀ Us ∈ chains δ w, IsChain (constPattern δ b s) w Us →
      AgreeAtCoupons δ (constPattern δ b s) w Us → Us = constChain δ b w) :
    D.lineIncl b s ≫ evalPath F G w h = evalPath (Fb b) (Gb b) w h ≫ D.lineIncl b t := by
  have e₁ : D.lineIdem s (constPattern δ b s) ≫ evalPath F G w h =
      D.chainEval G w h (constPattern δ b s) (constChain δ b w) := by
    rw [← D.sum_chainEval G w h]
    refine Finset.sum_eq_single_of_mem _ (constChain_mem b w) fun Us hU hne => ?_
    by_cases h₁ : IsChain (constPattern δ b s) w Us
    · exact chainEval_eq_zero_of_not_agree D G hG₀ w h (constPattern_mem b s) hU
        fun h₂ => hne (hconst Us hU h₁ h₂)
    · exact D.chainEval_eq_zero G w h (constPattern_mem b s) hU h₁
  rw [D.chainEval_constChain G hG b w h, ← D.lineProj_incl] at e₁
  have e₂ := congrArg (D.lineIncl b s ≫ ·) e₁
  simp only [← Category.assoc, D.lineIncl_proj, Category.id_comp] at e₂
  exact e₂

end DGGPR

end
