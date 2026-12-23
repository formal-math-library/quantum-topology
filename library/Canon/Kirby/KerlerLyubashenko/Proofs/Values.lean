/-
Existence and uniqueness of values.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.Factor

/-!
# Values exist and are unique

A word that leaves pairs of neighbours below every top state has one morphism as its value.  The
morphism is read off from the evaluation of the copies of the coend at the top with a further
strand of their dual; every family is that evaluation behind a coupon on the strands beyond.

## Main results

* `Kirby.KL.exists_isValue`: values exist.
* `Kirby.KL.IsValue.unique`: values are unique.
* `Kirby.KL.IsValue.congr`: words that act alike have the same values.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- Every morphism into the unit is the second evaluation behind one on the right factor. -/
theorem exists_whiskerLeft_leftEvaluation {A W : C} (k : A ⊗ W ⟶ 𝟙_ C) :
    ∃ f : W ⟶ (Aᘁ : C), A ◁ f ≫ leftEvaluation A = k := by
  let : ExactPairing (Aᘁ : C) A := leftExactPairing A
  refine ⟨tensorLeftHomEquiv W (Aᘁ : C) A (𝟙_ C) k ≫ (ρ_ (Aᘁ : C)).hom, ?_⟩
  refine Eq.trans ?_ ((tensorLeftHomEquiv W (Aᘁ : C) A (𝟙_ C)).symm_apply_apply k)
  generalize tensorLeftHomEquiv W (Aᘁ : C) A (𝟙_ C) k = f
  rw [← leftExactPairing_evaluation, tensorLeftHomEquiv]
  simp only [Equiv.coe_fn_symm_mk]
  monoidal

/-- Morphisms into an object correspond to their evaluations with its dual. -/
theorem existsUnique_whiskerRight_leftEvaluation {A W : C} (k : W ⊗ (Aᘁ : C) ⟶ 𝟙_ C) :
    ∃! f : W ⟶ A, f ▷ (Aᘁ : C) ≫ leftEvaluation A = k := by
  let : ExactPairing (Aᘁ : C) A := leftExactPairing A
  let eq := tensorRightHomEquiv W (Aᘁ : C) A (𝟙_ C)
  have key : ∀ f : W ⟶ A, eq.symm (f ≫ (λ_ A).inv) = f ▷ (Aᘁ : C) ≫ leftEvaluation A := by
    intro f
    simp only [eq, tensorRightHomEquiv, Equiv.coe_fn_symm_mk, ← leftExactPairing_evaluation]
    monoidal
  refine ⟨eq k ≫ (λ_ A).hom, ?_, fun f hf => ?_⟩
  · simp only [← key, Category.assoc, Iso.hom_inv_id, Category.comp_id, Equiv.symm_apply_apply]
  · have hk : eq k = f ≫ (λ_ A).inv := by rw [← hf, ← key, Equiv.apply_symm_apply]
    simp [hk]

variable [HasZeroMorphisms C] {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}
  {h : 𝟭 C ⟶ 𝟭 C}

/-- The strand beyond the copies of the coend. -/
abbrev dualEnd (F : C) (g : ℕ) : TangleEnd C := (lineObj (coendLine F g), false)

/-- The evaluation of the copies of the coend with the strand beyond them. -/
def evalK (F : C) (g : ℕ) : Val C :=
  single (coendLine F g ++ [dualEnd F g])
    ((tensorListAppendIso (endObject id) (coendLine F g) [dualEnd F g]).hom ≫
      lineObj (coendLine F g) ◁ (ρ_ ((lineObj (coendLine F g) : C)ᘁ : C)).hom ≫
        leftEvaluation (lineObj (coendLine F g)))

/-- Coupons on the first copies of the coend correspond to their evaluations. -/
theorem existsUnique_headV_evalK (g g' : ℕ)
    (k : lineObj (coendLine F g ++ [dualEnd F g']) ⟶ 𝟙_ C) :
    ∃! G : Box C (coendLine F g) (coendLine F g'),
      headV G (evalK F g') (coendLine F g ++ [dualEnd F g']) = k := by
  have key : ∀ G : Box C (coendLine F g) (coendLine F g'),
      headV G (evalK F g') (coendLine F g ++ [dualEnd F g']) =
        ((tensorListAppendIso (endObject id) (coendLine F g) [dualEnd F g']).hom ≫
          lineObj (coendLine F g) ◁ (ρ_ ((lineObj (coendLine F g') : C)ᘁ : C)).hom) ≫
          (show lineObj (coendLine F g) ⟶ lineObj (coendLine F g') from G) ▷
              ((lineObj (coendLine F g') : C)ᘁ : C) ≫
            leftEvaluation (lineObj (coendLine F g')) := by
    intro G
    simp only [headV, List.drop_left]
    refine (pullW_of_isPath (show IsPath (coendLine F g ++ [dualEnd F g'])
      [(⟨[], .coupon G, [dualEnd F g']⟩ : Sl C)] (coendLine F g' ++ [dualEnd F g']) from
        ⟨rfl, rfl⟩) _).trans ?_
    change (𝟙 (lineObj (coendLine F g ++ [dualEnd F g'])) ≫
        padEnds id [] [dualEnd F g'] (boxMap G) ≫
        𝟙 (lineObj (coendLine F g' ++ [dualEnd F g']))) ≫
      evalK F g' (coendLine F g' ++ [dualEnd F g']) = _
    rw [evalK, single_self]
    simp only [padEnds, boxMap, tensorListAppendIso_nil, Iso.symm_hom, Iso.symm_inv,
      Category.assoc, Category.id_comp]
    have k₂ : ∀ {X Y P Q Dl D : C} (a : X ≅ P ⊗ Dl) (b : Y ≅ Q ⊗ Dl) (G : P ⟶ Q) (r : Dl ⟶ D)
        (ev : Q ⊗ D ⟶ 𝟙_ C),
        ((λ_ X).inv ≫ 𝟙_ C ◁ (a.hom ≫ G ▷ Dl ≫ b.inv) ≫ (λ_ Y).hom) ≫
            𝟙 Y ≫ b.hom ≫ Q ◁ r ≫ ev = a.hom ≫ P ◁ r ≫ G ▷ D ≫ ev := by
      intros
      simp [← whisker_exchange_assoc]
    exact k₂ _ _ _ _ _
  obtain ⟨G, hG, hu⟩ := existsUnique_whiskerRight_leftEvaluation
    (A := lineObj (coendLine F g')) (W := lineObj (coendLine F g))
    (((tensorListAppendIso (endObject id) (coendLine F g) [dualEnd F g']) ≪≫
      whiskerLeftIso _ (ρ_ ((lineObj (coendLine F g') : C)ᘁ : C))).inv ≫ k)
  refine ⟨G, ?_, fun G' hG' => hu G' ?_⟩
  · dsimp only
    rw [key G, hG]
    exact Iso.hom_inv_id_assoc (tensorListAppendIso (endObject id) (coendLine F g) [dualEnd F g'] ≪≫
      whiskerLeftIso _ (ρ_ _)) k
  · dsimp only at hG' ⊢
    rw [key G'] at hG'
    exact (Iso.eq_inv_comp _).2 hG'

/-- Every value on a line with copies of the coend is the evaluation behind a coupon. -/
theorem exists_coupon_evalK (g : ℕ) (t : List (TangleEnd C))
    (k : lineObj (coendLine F g ++ t) ⟶ 𝟙_ C) :
    ∃ ψ : Box C t [dualEnd F g],
      pullW [⟨coendLine F g, .coupon ψ, []⟩] (evalK F g) (coendLine F g ++ t) = k := by
  have key : ∀ t' : List (TangleEnd C), t' = t ++ [] →
      ∀ k : lineObj (coendLine F g ++ t') ⟶ 𝟙_ C, ∃ ψ : Box C t [dualEnd F g],
        pullW [⟨coendLine F g, .coupon ψ, []⟩] (evalK F g) (coendLine F g ++ t') = k := by
    rintro _ rfl k
    let B := tensorListAppendIso (endObject id) t ([] : List (TangleEnd C))
    let B' := tensorListAppendIso (endObject id) [dualEnd F g] ([] : List (TangleEnd C))
    let A := tensorListAppendIso (endObject id) (coendLine F g) (t ++ [])
    obtain ⟨f, hf⟩ := exists_whiskerLeft_leftEvaluation (A := lineObj (coendLine F g)) (A.inv ≫ k)
    refine ⟨((ρ_ (lineObj t)).inv ≫ B.inv) ≫ (f ≫ (ρ_ _).inv) ≫ B'.hom ≫
      (ρ_ (lineObj [dualEnd F g])).hom, ?_⟩
    refine (pullW_of_isPath (show IsPath (coendLine F g ++ (t ++ []))
      [(⟨coendLine F g, .coupon (show Box C t [dualEnd F g] from ((ρ_ (lineObj t)).inv ≫ B.inv) ≫
        (f ≫ (ρ_ _).inv) ≫ B'.hom ≫ (ρ_ (lineObj [dualEnd F g])).hom), []⟩ : Sl C)]
      (coendLine F g ++ [dualEnd F g]) from ⟨rfl, rfl⟩) _).trans ?_
    change (𝟙 (lineObj (coendLine F g ++ (t ++ []))) ≫ padEnds id (coendLine F g) [] (boxMap (s :=
        t) (t := [dualEnd F g]) _) ≫
        𝟙 (lineObj (coendLine F g ++ [dualEnd F g]))) ≫
      evalK F g (coendLine F g ++ [dualEnd F g]) = _
    rw [evalK, single_self]
    have k₃ : ∀ {T S U V X Y P D : C} (A : X ≅ P ⊗ T) (B : T ≅ U ⊗ 𝟙_ C) (B' : S ≅ V ⊗ 𝟙_ C)
        (A' : Y ≅ P ⊗ S) (f : T ⟶ D) (r : S ≅ D) (ev : P ⊗ D ⟶ 𝟙_ C),
        (𝟙 X ≫ (A.hom ≫ P ◁ (B.hom ≫ (((ρ_ U).inv ≫ B.inv) ≫ (f ≫ r.inv) ≫ B'.hom ≫
              (ρ_ V).hom) ▷ 𝟙_ C ≫ B'.inv) ≫ A'.inv) ≫ 𝟙 Y) ≫ A'.hom ≫ P ◁ r.hom ≫ ev =
          A.hom ≫ P ◁ f ≫ ev := by
      intros
      simp [MonoidalCategory.whiskerRight_id]
    refine (k₃ A B B' _ f (ρ_ _) _).trans ?_
    rw [hf]
    exact Iso.hom_inv_id_assoc A k
  exact key t (List.append_nil t).symm k

/-- The value is determined. -/
theorem IsValue.unique (hj : IsRightDualCoend F j) {g g' : ℕ} {w : List Op}
    {G G' : Box C (coendLine F g) (coendLine F g')} (e : IsValue j α h g g' w G)
    (e' : IsValue j α h g g' w G') : G = G' := by
  have := top_inj hj ((e.eqv (evalK F g')).symm.trans (e'.eqv (evalK F g'))) [dualEnd F g']
  exact (existsUnique_headV_evalK g g' _).unique this rfl

/-- Words that act alike have the same values. -/
theorem IsValue.congr (hj : IsRightDualCoend F j) {g g' : ℕ} {w w' : List Op}
    {G : Box C (coendLine F g) (coendLine F g')} (e : IsValue j α h g g' w G)
    (hw : Sim j α h (2 * g') w w') : IsValue j α h g g' w' G :=
  ⟨hw.ok', fun K => ((hw.eqv _ (good_top hj g' K) (n_top g' K)).symm).trans (e.eqv K)⟩

/-- A word that leaves pairs of neighbours below every top state has a value. -/
theorem exists_isValue (hj : IsRightDualCoend F j) {g g' : ℕ} {w : List Op}
    (hw : OkW w (2 * g')) (hwid : widthW w (2 * g') = 2 * g)
    (hstd : ∀ K : Val C, ∀ i < g, (run j α h w (top j g' K)).m (2 * i) = 2 * i + 1) :
    ∃ G, IsValue j α h g g' w G := by
  have hgood : ∀ K : Val C, Good (run j α h w (top j g' K)) ∧
      ∃ K' : Val C, Eqv (run j α h w (top j g' K)) (top j g K') := fun K => by
    have hs := (good_top hj g' K).run hj (α := α) (h := h) (w := w) (by rw [n_top]; exact hw)
    exact ⟨hs, hs.exists_eqv_top hj g (by rw [n_run, n_top, hwid]) (hstd K)⟩
  obtain ⟨hs₀, K₀, e₀⟩ := hgood (evalK F g')
  obtain ⟨G, hG, -⟩ := existsUnique_headV_evalK g g' (K₀ (coendLine F g ++ [dualEnd F g']))
  refine ⟨G, hw, fun K => ?_⟩
  obtain ⟨hs, K', e'⟩ := hgood K
  refine e'.trans (top_congr hj fun t => ?_)
  obtain ⟨ψ, hψ⟩ := exists_coupon_evalK g' t (K (coendLine F g' ++ t))
  have ha := (top_along (g := g') hj ψ (K := K) (K₁ := evalK F g') hψ.symm).run hj
    (α := α) (h := h) (good_top hj g' _) (w := w) (by rw [n_top]; exact hw)
  -- the family below is the pullback of the one below the evaluation
  let K'' : Val C := fun L => pullW [⟨coendLine F g, .coupon ψ, []⟩] K₀ L
  have hb := top_along (g := g) hj ψ (K := K'') (K₁ := K₀) rfl
  have hn : (run j α h w (top j g' (evalK F g'))).n = 2 * g := by rw [n_run, n_top, hwid]
  have hKt : K' (coendLine F g ++ t) = K'' (coendLine F g ++ t) := by
    refine top_val_inj hj g t fun p hp hfit => ?_
    have hm : ∀ x < 2 * g, (top j g K₀).m x = (top j g K').m x := fun x _ =>
      congrFun (m_top_congr g K₀ K') x
    have hfit₀ : Fit (2 * g) (top j g K₀).m p :=
      ⟨hfit.1, fun x hx => (hm x hx).symm ▸ hfit.2 x hx⟩
    have hfit₁ : Fit (run j α h w (top j g' (evalK F g'))).n
        (run j α h w (top j g' (evalK F g'))).m p := by
      refine ⟨by rw [hn]; exact hfit₀.1, fun x hx => ?_⟩
      rw [e₀.mate x hx]
      exact hfit₀.2 x (hn ▸ hx)
    have hp' : p.length = (run j α h w (top j g' (evalK F g'))).n := hp.trans hn.symm
    calc (top j g K').val (p ++ t)
        = (run j α h w (top j g' K)).val (p ++ t) := by
          refine (e'.val_eq _ ?_).symm
          have hn' : (run j α h w (top j g' K)).n = 2 * g := by rw [n_run, n_top, hwid]
          refine (fit_append hs.pairing (hp.trans hn'.symm) t).2 ⟨by rw [hn']; exact hfit.1,
            fun x hx => ?_⟩
          rw [e'.mate x hx]
          exact hfit.2 x (hn' ▸ hx)
      _ = pullW [⟨p, .coupon ψ, []⟩] (run j α h w (top j g' (evalK F g'))).val (p ++ t) :=
          ha.val_eq p hp' hfit₁
      _ = pullW [⟨p, .coupon ψ, []⟩] (top j g K₀).val (p ++ t) := by
          refine pullW_congr (show IsPath (p ++ t) [(⟨p, .coupon ψ, []⟩ : Sl C)]
            (p ++ [dualEnd F g']) from ⟨by simp [Slice.src, Generator.src],
              by simp [IsPath, Slice.tgt, Generator.tgt]⟩) ?_
          exact e₀.val_eq _ ((fit_append hs₀.pairing hp' _).2 hfit₁)
      _ = (top j g K'').val (p ++ t) :=
          (hb.val_eq p (hp.trans (n_top g K₀).symm) (by rw [n_top]; exact hfit₀)).symm
  rw [hKt]
  have hpath : IsPath (coendLine F g ++ t) [(⟨coendLine F g, .coupon ψ, []⟩ : Sl C)]
      (coendLine F g ++ [dualEnd F g']) :=
    ⟨by simp [Slice.src, Generator.src], by simp [IsPath, Slice.tgt, Generator.tgt]⟩
  refine (pullW_congr hpath hG.symm).trans ?_
  have hpath' : IsPath (coendLine F g ++ t) [(⟨[], .coupon G, t⟩ : Sl C)]
      (coendLine F g' ++ t) := ⟨rfl, rfl⟩
  simp only [headV, List.drop_left]
  refine Eq.trans ?_ (pullW_congr hpath' hψ)
  have key : ∀ t' u' : List (TangleEnd C), t' = t ++ [] → u' = [dualEnd F g'] ++ [] →
      pullW [⟨[], .coupon G, t'⟩, ⟨coendLine F g', .coupon ψ, []⟩] (evalK F g')
          (coendLine F g ++ t') =
        pullW [⟨coendLine F g, .coupon ψ, []⟩, ⟨[], .coupon G, u'⟩] (evalK F g')
          (coendLine F g ++ t') := by
    rintro _ _ rfl rfl
    have e := pullW_interchange (.coupon G) (.coupon ψ) [] [] [] (evalK F g')
    simpa [Generator.src, Generator.tgt] using e
  refine Eq.trans ?_ ((key t [dualEnd F g'] (List.append_nil t).symm
    (List.append_nil _).symm).symm.trans (pullW_run [_] [_] _ _).symm)
  refine (pullW_congr hpath ?_).trans (pullW_run [_] [_] _ _)
  simp only [headV, List.drop_left]

end Kirby.KL
