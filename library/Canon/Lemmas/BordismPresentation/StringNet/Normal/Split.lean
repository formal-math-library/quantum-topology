import Canon.Lemmas.BordismPresentation.StringNet.Normal.SquareLocal

/-!
# Splitting the value of a rectangle

All but finitely many vertical lines cut a rectangle with a square value into columns, and all
but finitely many horizontal ones into rows.

## Main results

* `BordismPresentation.StringNets.IsSquareValue.exists_three_columns`.
* `BordismPresentation.StringNets.IsSquareValue.exists_two_rows`.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Gluing side by side does not see equalities of the lists. -/
theorem hGlue_heq {b₁ X t₁ l b₂ r t₂ X' b₁' Y t₁' l' b₂' r' t₂' Y' : List (C × Bool)}
    (hb₁ : b₁ = b₁') (hX : X = Y) (ht₁ : t₁ = t₁') (hl : l = l') (hb₂ : b₂ = b₂') (hr : r = r')
    (ht₂ : t₂ = t₂') (hX' : X' = Y') (e : X' = oppositeLine X) (e' : Y' = oppositeLine Y)
    {c₁ : 𝟙_ C ⟶ lineObj (b₁ ++ (X ++ (t₁ ++ l)))}
    {c₁' : 𝟙_ C ⟶ lineObj (b₁' ++ (Y ++ (t₁' ++ l')))}
    {c₂ : 𝟙_ C ⟶ lineObj (b₂ ++ (r ++ (t₂ ++ X')))}
    {c₂' : 𝟙_ C ⟶ lineObj (b₂' ++ (r' ++ (t₂' ++ Y')))} (h₁ : HEq c₁ c₁') (h₂ : HEq c₂ c₂') :
    HEq (hGlue e c₁ c₂) (hGlue e' c₁' c₂') := by
  subst hb₁ hX ht₁ hl hb₂ hr ht₂ hX'
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  rfl

/-- Gluing one above the other does not see equalities of the lists. -/
theorem vGlue_heq {b r₁ X l₁ X' r₂ t l₂ b' r₁' Y l₁' Y' r₂' t' l₂' : List (C × Bool)}
    (hb : b = b') (hr₁ : r₁ = r₁') (hX : X = Y) (hl₁ : l₁ = l₁') (hX' : X' = Y') (hr₂ : r₂ = r₂')
    (ht : t = t') (hl₂ : l₂ = l₂') (e : X' = oppositeLine X) (e' : Y' = oppositeLine Y)
    {c₁ : 𝟙_ C ⟶ lineObj (b ++ (r₁ ++ (X ++ l₁)))}
    {c₁' : 𝟙_ C ⟶ lineObj (b' ++ (r₁' ++ (Y ++ l₁')))}
    {c₂ : 𝟙_ C ⟶ lineObj (X' ++ (r₂ ++ (t ++ l₂)))}
    {c₂' : 𝟙_ C ⟶ lineObj (Y' ++ (r₂' ++ (t' ++ l₂')))} (h₁ : HEq c₁ c₁') (h₂ : HEq c₂ c₂') :
    HEq (vGlue e c₁ c₂) (vGlue e' c₁' c₂') := by
  subst hb hr₁ hX hl₁ hX' hr₂ ht hl₂
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  rfl

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}
  {k : ℂ → S} {x₀ x₁ y₀ y₁ : ℝ}

/-- The parts of a rectangle cut by a vertical line are discs. -/
theorem isEmbeddedDisc_columns (hd : IsEmbeddedDisc σ U (k ∘ rectMap x₀ x₁ y₀ y₁)) {p : ℝ}
    (h0 : x₀ < p) (h1 : p < x₁) : IsEmbeddedDisc σ U (k ∘ rectMap x₀ p y₀ y₁) ∧
      IsEmbeddedDisc σ U (k ∘ rectMap p x₁ y₀ y₁) := by
  have hne : (x₁ - x₀) ≠ 0 := by linarith
  set a := (p - x₀) / (x₁ - x₀) with ha
  have e : x₀ + (x₁ - x₀) * a = p := by rw [ha, mul_div_cancel₀ _ hne]; ring
  have ha0 : 0 < a := div_pos (by linarith) (by linarith)
  have ha1 : a < 1 := (div_lt_one (by linarith)).2 (by linarith)
  obtain ⟨e₁, e₂⟩ := rectMap_comp_stretchRe x₀ x₁ y₀ y₁ a
  rw [e] at e₁ e₂
  constructor
  · rw [← e₁, ← Function.comp_assoc]
    exact isEmbeddedDisc_comp_affine hd _ (by rwa [det_stretchRe])
      (mapsTo_iff_image_subset.2 ((image_stretchRe ha0 ha1).1.trans_subset inter_subset_left))
  · rw [← e₂, ← Function.comp_assoc]
    exact isEmbeddedDisc_comp_affine hd _ (by rw [det_stretchRe]; linarith)
      (mapsTo_iff_image_subset.2 ((image_stretchRe ha0 ha1).2.trans_subset inter_subset_left))

variable [T2Space S] {b r t l : List (C × Bool)} {c : 𝟙_ C ⟶ lineObj (b ++ (r ++ (t ++ l)))}

/-- **Three columns.** -/
theorem IsSquareValue.exists_three_columns (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U (k ∘ rectMap x₀ x₁ y₀ y₁))
    (H : IsSquareValue G.toGraphData (k ∘ rectMap x₀ x₁ y₀ y₁) b r t l c) :
    ∃ B : Set ℝ, B.Finite ∧ ∀ p ∉ B, x₀ < p → p < x₁ → ∃ B' : Set ℝ, B'.Finite ∧
      ∀ q ∉ B', p < q → q < x₁ → ∃ (bl X₁ tl ll bm X₂ tm X₁' br rr tr X₂' : List (C × Bool))
        (cl : 𝟙_ C ⟶ lineObj (bl ++ (X₁ ++ (tl ++ ll))))
        (cm : 𝟙_ C ⟶ lineObj (bm ++ (X₂ ++ (tm ++ X₁'))))
        (cr : 𝟙_ C ⟶ lineObj (br ++ (rr ++ (tr ++ X₂'))))
        (e₁ : X₁' = oppositeLine X₁) (e₂ : X₂' = oppositeLine X₂),
        IsSquareValue G.toGraphData (k ∘ rectMap x₀ p y₀ y₁) bl X₁ tl ll cl ∧
        IsSquareValue G.toGraphData (k ∘ rectMap p q y₀ y₁) bm X₂ tm X₁' cm ∧
        IsSquareValue G.toGraphData (k ∘ rectMap q x₁ y₀ y₁) br rr tr X₂' cr ∧
        b = bl ++ (bm ++ br) ∧ r = rr ∧ t = (tr ++ tm) ++ tl ∧ l = ll ∧
        HEq c (hGlue e₁ cl (hGlue e₂ cm cr)) := by
  obtain ⟨B, hB, hcol⟩ := H.exists_columns hC G hd
  refine ⟨(fun a => x₀ + (x₁ - x₀) * a) '' B, hB.image _, fun p hp h0 h1 => ?_⟩
  have hne : (x₁ - x₀) ≠ 0 := by linarith
  set a := (p - x₀) / (x₁ - x₀) with ha
  have e : x₀ + (x₁ - x₀) * a = p := by rw [ha, mul_div_cancel₀ _ hne]; ring
  obtain ⟨bl, X₁, tl, ll, bR, rR, tR, X₁', cl, cR, e₁, Hl, HR, eb, er, et, el, ec⟩ :=
    hcol a (fun h => hp ⟨a, h, e⟩) (div_pos (by linarith) (by linarith))
      ((div_lt_one (by linarith)).2 (by linarith))
  obtain ⟨s₁, s₂⟩ := rectMap_comp_stretchRe x₀ x₁ y₀ y₁ a
  rw [e] at s₁ s₂
  rw [Function.comp_assoc, s₁] at Hl
  rw [Function.comp_assoc, s₂] at HR
  obtain ⟨B', hB', hcol'⟩ := HR.exists_columns hC G (isEmbeddedDisc_columns hd h0 h1).2
  refine ⟨(fun a => p + (x₁ - p) * a) '' B', hB'.image _, fun q hq h2 h3 => ?_⟩
  have hne' : (x₁ - p) ≠ 0 := by linarith
  set a' := (q - p) / (x₁ - p) with ha'
  have e' : p + (x₁ - p) * a' = q := by rw [ha', mul_div_cancel₀ _ hne']; ring
  obtain ⟨bm, X₂, tm, lm, br, rr, tr, X₂', cm, cr, e₂, Hm, Hr, eb', er', et', el', ec'⟩ :=
    hcol' a' (fun h => hq ⟨a', h, e'⟩) (div_pos (by linarith) (by linarith))
      ((div_lt_one (by linarith)).2 (by linarith))
  obtain ⟨s₁', s₂'⟩ := rectMap_comp_stretchRe p x₁ y₀ y₁ a'
  rw [e'] at s₁' s₂'
  rw [Function.comp_assoc, s₁'] at Hm
  rw [Function.comp_assoc, s₂'] at Hr
  subst eb er et el eb' er' et' el'
  exact ⟨bl, X₁, tl, _, bm, X₂, tm, _, br, _, tr, X₂', cl, cm, cr, e₁, e₂, Hl, Hm, Hr, rfl, rfl,
    rfl, rfl, ec.trans (hGlue_heq rfl rfl rfl rfl rfl rfl rfl rfl e₁ e₁ HEq.rfl ec')⟩

/-- **Two rows.** -/
theorem IsSquareValue.exists_two_rows (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U (k ∘ rectMap x₀ x₁ y₀ y₁))
    (H : IsSquareValue G.toGraphData (k ∘ rectMap x₀ x₁ y₀ y₁) b r t l c) :
    ∃ B : Set ℝ, B.Finite ∧ ∀ p ∉ B, y₀ < p → p < y₁ →
      ∃ (b₁ r₁ X l₁ X' r₂ t₂ l₂ : List (C × Bool))
        (c₁ : 𝟙_ C ⟶ lineObj (b₁ ++ (r₁ ++ (X ++ l₁))))
        (c₂ : 𝟙_ C ⟶ lineObj (X' ++ (r₂ ++ (t₂ ++ l₂)))) (eX : X' = oppositeLine X),
        IsSquareValue G.toGraphData (k ∘ rectMap x₀ x₁ y₀ p) b₁ r₁ X l₁ c₁ ∧
        IsSquareValue G.toGraphData (k ∘ rectMap x₀ x₁ p y₁) X' r₂ t₂ l₂ c₂ ∧
        b = b₁ ∧ r = r₁ ++ r₂ ∧ t = t₂ ∧ l = l₂ ++ l₁ ∧ HEq c (vGlue eX c₁ c₂) := by
  obtain ⟨B, hB, hrow⟩ := H.exists_rows hC G hd
  refine ⟨(fun a => y₀ + (y₁ - y₀) * a) '' B, hB.image _, fun p hp h0 h1 => ?_⟩
  have hne : (y₁ - y₀) ≠ 0 := by linarith
  set a := (p - y₀) / (y₁ - y₀) with ha
  have e : y₀ + (y₁ - y₀) * a = p := by rw [ha, mul_div_cancel₀ _ hne]; ring
  obtain ⟨b₁, r₁, X, l₁, X', r₂, t₂, l₂, c₁, c₂, eX, H₁, H₂, h⟩ :=
    hrow a (fun h => hp ⟨a, h, e⟩) (div_pos (by linarith) (by linarith))
      ((div_lt_one (by linarith)).2 (by linarith))
  obtain ⟨s₁, s₂⟩ := rectMap_comp_stretchIm x₀ x₁ y₀ y₁ a
  rw [e] at s₁ s₂
  rw [Function.comp_assoc, s₁] at H₁
  rw [Function.comp_assoc, s₂] at H₂
  exact ⟨b₁, r₁, X, l₁, X', r₂, t₂, l₂, c₁, c₂, eX, H₁, H₂, h⟩

end BordismPresentation.StringNets
