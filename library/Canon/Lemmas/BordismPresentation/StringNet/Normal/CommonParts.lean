import Canon.Lemmas.BordismPresentation.StringNet.Normal.Reading
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Split

/-!
# Common parts of squares

Finitely many graphs that agree outside a closed set have the same values in the columns and rows
that miss it.

## Main results

* `BordismPresentation.StringNets.exists_common_columns`: the outer two of three columns.
* `BordismPresentation.StringNets.exists_common_upper`, `exists_common_lower`: one of two rows.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}
  {ι : Type w} [Finite ι] {k : ℂ → S} {x₀ x₁ y₀ y₁ : ℝ} {K : Set S}
  {b r t l : ι → List (C × Bool)}

omit [T2Space S] in
/-- The parts of a rectangle cut by a horizontal line are discs. -/
theorem isEmbeddedDisc_rows (hd : IsEmbeddedDisc σ U (k ∘ rectMap x₀ x₁ y₀ y₁)) {p : ℝ}
    (h0 : y₀ < p) (h1 : p < y₁) : IsEmbeddedDisc σ U (k ∘ rectMap x₀ x₁ y₀ p) ∧
      IsEmbeddedDisc σ U (k ∘ rectMap x₀ x₁ p y₁) := by
  have hne : (y₁ - y₀) ≠ 0 := by linarith
  set a := (p - y₀) / (y₁ - y₀) with ha
  have e : y₀ + (y₁ - y₀) * a = p := by rw [ha, mul_div_cancel₀ _ hne]; ring
  have ha0 : 0 < a := div_pos (by linarith) (by linarith)
  have ha1 : a < 1 := (div_lt_one (by linarith)).2 (by linarith)
  obtain ⟨e₁, e₂⟩ := rectMap_comp_stretchIm x₀ x₁ y₀ y₁ a
  rw [e] at e₁ e₂
  have det : ∀ a c : ℝ, LinearMap.det (stretchIm a c).linear = a := fun a c => by
    rw [det_eq_cross]
    simp [stretchIm, cross]
  constructor
  · rw [← e₁, ← Function.comp_assoc]
    refine isEmbeddedDisc_comp_affine hd _ (by rwa [det]) fun z hz => ?_
    obtain ⟨⟨u, u'⟩, v, v'⟩ := hz
    rw [stretchIm_apply]
    exact ⟨⟨u, u'⟩, by simp; nlinarith, by simp; nlinarith⟩
  · rw [← e₂, ← Function.comp_assoc]
    refine isEmbeddedDisc_comp_affine hd _ (by rw [det]; linarith) fun z hz => ?_
    obtain ⟨⟨u, u'⟩, v, v'⟩ := hz
    rw [stretchIm_apply]
    exact ⟨⟨u, u'⟩, by simp; nlinarith, by simp; nlinarith⟩

/-- **The outer columns are common.** -/
theorem exists_common_columns (hC : IsUnitCentral C) (G : ι → ColouredGraph C σ U') (i₀ : ι)
    (hd : IsEmbeddedDisc σ U (k ∘ rectMap x₀ x₁ y₀ y₁)) (hK : IsClosed K)
    (ha : ∀ i, (G i₀).toGraphData.AgreeOutside (G i).toGraphData K)
    {c : ∀ i, 𝟙_ C ⟶ lineObj (b i ++ (r i ++ (t i ++ l i)))}
    (H : ∀ i, IsSquareValue (G i).toGraphData (k ∘ rectMap x₀ x₁ y₀ y₁) (b i) (r i) (t i) (l i)
      (c i)) :
    ∃ B : Set ℝ, B.Finite ∧ ∀ p ∉ B, x₀ < p → p < x₁ → ∃ B' : Set ℝ, B'.Finite ∧
      ∀ q ∉ B', p < q → q < x₁ →
        Disjoint ((k ∘ rectMap x₀ p y₀ y₁) '' unitSquare) K →
        Disjoint ((k ∘ rectMap q x₁ y₀ y₁) '' unitSquare) K →
        ∃ (bl X₁ tl ll X₂ X₁' br rr tr X₂' : List (C × Bool))
          (cl : 𝟙_ C ⟶ lineObj (bl ++ (X₁ ++ (tl ++ ll))))
          (cr : 𝟙_ C ⟶ lineObj (br ++ (rr ++ (tr ++ X₂'))))
          (e₁ : X₁' = oppositeLine X₁) (e₂ : X₂' = oppositeLine X₂),
          (∀ i, IsSquareValue (G i).toGraphData (k ∘ rectMap x₀ p y₀ y₁) bl X₁ tl ll cl ∧
            IsSquareValue (G i).toGraphData (k ∘ rectMap q x₁ y₀ y₁) br rr tr X₂' cr) ∧
          ∀ i, ∃ (bm tm : List (C × Bool)) (cm : 𝟙_ C ⟶ lineObj (bm ++ (X₂ ++ (tm ++ X₁')))),
            IsSquareValue (G i).toGraphData (k ∘ rectMap p q y₀ y₁) bm X₂ tm X₁' cm ∧
            b i = bl ++ (bm ++ br) ∧ r i = rr ∧ t i = (tr ++ tm) ++ tl ∧ l i = ll ∧
            HEq (c i) (hGlue e₁ cl (hGlue e₂ cm cr)) := by
  choose B hB hcol using fun i => (H i).exists_three_columns hC (G i) hd
  refine ⟨⋃ i, B i, finite_iUnion hB, fun p hp h0 h1 => ?_⟩
  choose B' hB' hcol' using fun i => hcol i p (fun h => hp (mem_iUnion.2 ⟨i, h⟩)) h0 h1
  refine ⟨⋃ i, B' i, finite_iUnion hB', fun q hq h2 h3 hl hr => ?_⟩
  obtain ⟨bl, X₁, tl, ll, -, X₂, -, X₁', br, rr, tr, X₂', cl, -, cr, e₁, e₂, Hl, -, Hr, -⟩ :=
    hcol' i₀ q (fun h => hq (mem_iUnion.2 ⟨i₀, h⟩)) h2 h3
  refine ⟨bl, X₁, tl, ll, X₂, X₁', br, rr, tr, X₂', cl, cr, e₁, e₂,
    fun i => ⟨Hl.of_agreeOutside (G i) hK (ha i) hl, Hr.of_agreeOutside (G i) hK (ha i) hr⟩,
    fun i => ?_⟩
  obtain ⟨bl', Y₁, tl', ll', bm, Y₂, tm, Y₁', br', rr', tr', Y₂', cl', cm, cr', f₁, f₂, Kl, Km, Kr,
      eb, er, et, el, ec⟩ := hcol' i q (fun h => hq (mem_iUnion.2 ⟨i, h⟩)) h2 h3
  obtain ⟨dl, dr⟩ := isEmbeddedDisc_columns hd (h0.trans h2) h3
  obtain ⟨rfl, rfl, rfl, rfl, hcl⟩ := Kl.eq hC (G i) (isEmbeddedDisc_columns hd h0 h1).1
    (Hl.of_agreeOutside (G i) hK (ha i) hl)
  obtain ⟨rfl, rfl, rfl, rfl, hcr⟩ := Kr.eq hC (G i) dr (Hr.of_agreeOutside (G i) hK (ha i) hr)
  obtain rfl := eq_of_heq hcl
  obtain rfl := eq_of_heq hcr
  obtain rfl := f₁.trans e₁.symm
  obtain rfl := oppositeLine_injective (f₂.symm.trans e₂)
  exact ⟨bm, tm, cm, Km, eb, er, et, el, ec⟩

/-- **The upper row is common.** -/
theorem exists_common_upper (hC : IsUnitCentral C) (G : ι → ColouredGraph C σ U') (i₀ : ι)
    (hd : IsEmbeddedDisc σ U (k ∘ rectMap x₀ x₁ y₀ y₁)) (hK : IsClosed K)
    (ha : ∀ i, (G i₀).toGraphData.AgreeOutside (G i).toGraphData K)
    {c : ∀ i, 𝟙_ C ⟶ lineObj (b i ++ (r i ++ (t i ++ l i)))}
    (H : ∀ i, IsSquareValue (G i).toGraphData (k ∘ rectMap x₀ x₁ y₀ y₁) (b i) (r i) (t i) (l i)
      (c i)) :
    ∃ B : Set ℝ, B.Finite ∧ ∀ p ∉ B, y₀ < p → p < y₁ →
      Disjoint ((k ∘ rectMap x₀ x₁ p y₁) '' unitSquare) K →
      ∃ (X X' r₂ t₂ l₂ : List (C × Bool)) (c₂ : 𝟙_ C ⟶ lineObj (X' ++ (r₂ ++ (t₂ ++ l₂))))
        (eX : X' = oppositeLine X),
        (∀ i, IsSquareValue (G i).toGraphData (k ∘ rectMap x₀ x₁ p y₁) X' r₂ t₂ l₂ c₂) ∧
        ∀ i, ∃ (r₁ l₁ : List (C × Bool)) (c₁ : 𝟙_ C ⟶ lineObj (b i ++ (r₁ ++ (X ++ l₁)))),
          IsSquareValue (G i).toGraphData (k ∘ rectMap x₀ x₁ y₀ p) (b i) r₁ X l₁ c₁ ∧
          r i = r₁ ++ r₂ ∧ t i = t₂ ∧ l i = l₂ ++ l₁ ∧ HEq (c i) (vGlue eX c₁ c₂) := by
  choose B hB hrow using fun i => (H i).exists_two_rows hC (G i) hd
  refine ⟨⋃ i, B i, finite_iUnion hB, fun p hp h0 h1 hu => ?_⟩
  obtain ⟨-, -, X, -, X', r₂, t₂, l₂, -, c₂, eX, -, H₂, -⟩ :=
    hrow i₀ p (fun h => hp (mem_iUnion.2 ⟨i₀, h⟩)) h0 h1
  refine ⟨X, X', r₂, t₂, l₂, c₂, eX, fun i => H₂.of_agreeOutside (G i) hK (ha i) hu, fun i => ?_⟩
  obtain ⟨b₁, r₁, Y, l₁, Y', r₂', t₂', l₂', c₁, c₂', fX, K₁, K₂, rfl, er, et, el, ec⟩ :=
    hrow i p (fun h => hp (mem_iUnion.2 ⟨i, h⟩)) h0 h1
  obtain ⟨rfl, rfl, rfl, rfl, hc₂⟩ := K₂.eq hC (G i) (isEmbeddedDisc_rows hd h0 h1).2
    (H₂.of_agreeOutside (G i) hK (ha i) hu)
  obtain rfl := eq_of_heq hc₂
  obtain rfl := oppositeLine_injective (fX.symm.trans eX)
  exact ⟨r₁, l₁, c₁, K₁, er, et, el, ec⟩

/-- **The lower row is common.** -/
theorem exists_common_lower (hC : IsUnitCentral C) (G : ι → ColouredGraph C σ U') (i₀ : ι)
    (hd : IsEmbeddedDisc σ U (k ∘ rectMap x₀ x₁ y₀ y₁)) (hK : IsClosed K)
    (ha : ∀ i, (G i₀).toGraphData.AgreeOutside (G i).toGraphData K)
    {c : ∀ i, 𝟙_ C ⟶ lineObj (b i ++ (r i ++ (t i ++ l i)))}
    (H : ∀ i, IsSquareValue (G i).toGraphData (k ∘ rectMap x₀ x₁ y₀ y₁) (b i) (r i) (t i) (l i)
      (c i)) :
    ∃ B : Set ℝ, B.Finite ∧ ∀ p ∉ B, y₀ < p → p < y₁ →
      Disjoint ((k ∘ rectMap x₀ x₁ y₀ p) '' unitSquare) K →
      ∃ (b₁ r₁ X l₁ X' : List (C × Bool)) (c₁ : 𝟙_ C ⟶ lineObj (b₁ ++ (r₁ ++ (X ++ l₁))))
        (eX : X' = oppositeLine X),
        (∀ i, IsSquareValue (G i).toGraphData (k ∘ rectMap x₀ x₁ y₀ p) b₁ r₁ X l₁ c₁) ∧
        ∀ i, ∃ (r₂ l₂ : List (C × Bool)) (c₂ : 𝟙_ C ⟶ lineObj (X' ++ (r₂ ++ (t i ++ l₂)))),
          IsSquareValue (G i).toGraphData (k ∘ rectMap x₀ x₁ p y₁) X' r₂ (t i) l₂ c₂ ∧
          b i = b₁ ∧ r i = r₁ ++ r₂ ∧ l i = l₂ ++ l₁ ∧ HEq (c i) (vGlue eX c₁ c₂) := by
  choose B hB hrow using fun i => (H i).exists_two_rows hC (G i) hd
  refine ⟨⋃ i, B i, finite_iUnion hB, fun p hp h0 h1 hlo => ?_⟩
  obtain ⟨b₁, r₁, X, l₁, X', -, -, -, c₁, -, eX, H₁, -⟩ :=
    hrow i₀ p (fun h => hp (mem_iUnion.2 ⟨i₀, h⟩)) h0 h1
  refine ⟨b₁, r₁, X, l₁, X', c₁, eX, fun i => H₁.of_agreeOutside (G i) hK (ha i) hlo, fun i => ?_⟩
  obtain ⟨b₁', r₁', Y, l₁', Y', r₂, t₂, l₂, c₁', c₂, fX, K₁, K₂, eb, er, rfl, el, ec⟩ :=
    hrow i p (fun h => hp (mem_iUnion.2 ⟨i, h⟩)) h0 h1
  obtain ⟨rfl, rfl, rfl, rfl, hc₁⟩ := K₁.eq hC (G i) (isEmbeddedDisc_rows hd h0 h1).1
    (H₁.of_agreeOutside (G i) hK (ha i) hlo)
  obtain rfl := eq_of_heq hc₁
  obtain rfl := fX.trans eX.symm
  exact ⟨r₂, l₂, c₂, K₂, eb, er, el, ec⟩

end BordismPresentation.StringNets
