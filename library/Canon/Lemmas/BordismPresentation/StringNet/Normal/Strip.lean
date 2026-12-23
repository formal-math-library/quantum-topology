import Canon.Lemmas.BordismPresentation.StringNet.Normal.CommonParts
import Canon.Lemmas.BordismPresentation.StringNet.Normal.WindowFormula

/-!
# The strip of a side for several graphs

Strips of finitely many graphs that agree outside a closed set over the middle of a side are one
value followed by the morphisms of the squares over the middle on the block of the side.

## Main result

* `BordismPresentation.StringNets.exists_strip`.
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
  {b r l : ι → List (C × Bool)} {t : List (C × Bool)}

/-- **The strip of a side.** -/
theorem exists_strip (hC : IsUnitCentral C) (G : ι → ColouredGraph C σ U') (i₀ : ι)
    (hd : IsEmbeddedDisc σ U (k ∘ rectMap x₀ x₁ y₀ y₁)) (hK : IsClosed K)
    (ha : ∀ i, (G i₀).toGraphData.AgreeOutside (G i).toGraphData K)
    {c : ∀ i, 𝟙_ C ⟶ lineObj (b i ++ (r i ++ (t ++ l i)))}
    (H : ∀ i, IsSquareValue (G i).toGraphData (k ∘ rectMap x₀ x₁ y₀ y₁) (b i) (r i) t (l i)
      (c i)) :
    ∃ B : Set ℝ, B.Finite ∧ ∀ p ∉ B, x₀ < p → p < x₁ → ∃ B' : Set ℝ, B'.Finite ∧
      ∀ q ∉ B', p < q → q < x₁ →
        Disjoint ((k ∘ rectMap x₀ p y₀ y₁) '' unitSquare) K →
        Disjoint ((k ∘ rectMap q x₁ y₀ y₁) '' unitSquare) K →
        ∃ (bl br X₂ τ X₁' rr ll : List (C × Bool))
          (S₀ : 𝟙_ C ⟶ lineObj ((bl ++ (oppositeLine (X₂ ++ (τ ++ X₁')) ++ br)) ++
            (rr ++ (t ++ ll)))),
          (∀ i, (∃ (X tl : List (C × Bool)) (cl : 𝟙_ C ⟶ lineObj (bl ++ (X ++ (tl ++ ll)))),
              IsSquareValue (G i).toGraphData (k ∘ rectMap x₀ p y₀ y₁) bl X tl ll cl) ∧
            ∃ (tr X' : List (C × Bool)) (cr : 𝟙_ C ⟶ lineObj (br ++ (rr ++ (tr ++ X')))),
              IsSquareValue (G i).toGraphData (k ∘ rectMap q x₁ y₀ y₁) br rr tr X' cr) ∧
          ∀ i, ∃ (T : List (C × Bool))
            (cp : 𝟙_ C ⟶ lineObj (oppositeLine T ++ (X₂ ++ (τ ++ X₁')))),
            IsSquareValue (G i).toGraphData (k ∘ rectMap p q y₀ y₁) (oppositeLine T) X₂ τ X₁' cp ∧
            b i = bl ++ (oppositeLine T ++ br) ∧ r i = rr ∧ l i = ll ∧
            HEq (c i) (S₀ ≫ inWord (o := lineLetter)
              (L' := (bl ++ (oppositeLine T ++ br)) ++ (rr ++ (t ++ ll))) [] (rr ++ (t ++ ll))
              rfl rfl (inWord (o := lineLetter) (L' := bl ++ (oppositeLine T ++ br)) bl br rfl rfl
                (windowMate cp))) := by
  obtain ⟨B, hB, hcol⟩ := exists_common_columns hC G i₀ hd hK ha H
  refine ⟨B, hB, fun p hp h0 h1 => ?_⟩
  obtain ⟨B', hB', hcol'⟩ := hcol p hp h0 h1
  refine ⟨B', hB', fun q hq h2 h3 hl hr => ?_⟩
  obtain ⟨bl, X₁, tl, ll, X₂, X₁', br, rr, tr, X₂', cl, cr, e₁, e₂, hout, hmid⟩ :=
    hcol' q hq h2 h3 hl hr
  obtain ⟨-, τ, -, -, -, -, et₀, -, -⟩ := hmid i₀
  subst et₀
  refine ⟨bl, br, X₂, τ, X₁', rr, ll,
    hGlue e₁ cl (hGlue e₂ (linePairing.cup (X₂ ++ (τ ++ X₁'))) cr),
    fun i => ⟨⟨X₁, tl, cl, (hout i).1⟩, tr, X₂', cr, (hout i).2⟩, fun i => ?_⟩
  obtain ⟨bm, tm, cm, Hm, eb, er, et, el, ec⟩ := hmid i
  obtain rfl : τ = tm := List.append_cancel_left (List.append_cancel_right et)
  obtain ⟨T, rfl⟩ : ∃ T, bm = oppositeLine T :=
    ⟨oppositeLine bm, (linePairing.revFlip_revFlip' bm).symm⟩
  exact ⟨T, cm, Hm, eb, er, el, ec.trans (heq_of_eq (strip_eq e₁ e₂ cl cm cr))⟩

end BordismPresentation.StringNets
