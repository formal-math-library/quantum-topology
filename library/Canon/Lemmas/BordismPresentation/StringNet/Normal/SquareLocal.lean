import Canon.Lemmas.BordismPresentation.StringNet.Normal.Columns
import Canon.Lemmas.BordismPresentation.StringNet.Value.Congr
import Mathlib.Data.Set.Card

/-!
# Squares in a disc

The value of a square depends only on the graph in it, the number of legs on each of its sides is
that of the points of the graph there, and after a half turn the value is turned.

## Main definitions and results

* `BordismPresentation.StringNets.rectMap`: the coordinates of a rectangle.
* `BordismPresentation.StringNets.IsSquareValue.congr`, `of_agreeOutside`: locality.
* `BordismPresentation.StringNets.IsSquareValue.length_bottom` and its companions.
* `BordismPresentation.StringNets.IsSquareValue.halfTurn`.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

/-- The coordinates of the rectangle `[x₀, x₁] × [y₀, y₁]`. -/
noncomputable def rectMap (x₀ x₁ y₀ y₁ : ℝ) : ℂ →ᵃ[ℝ] ℂ :=
  (stretchRe (x₁ - x₀) x₀).comp (stretchIm (y₁ - y₀) y₀)

theorem rectMap_apply (x₀ x₁ y₀ y₁ : ℝ) (z : ℂ) :
    rectMap x₀ x₁ y₀ y₁ z = ⟨x₀ + (x₁ - x₀) * z.re, y₀ + (y₁ - y₀) * z.im⟩ := by
  simp [rectMap, stretchRe_apply, stretchIm_apply]

/-- The left and the right part of a rectangle. -/
theorem rectMap_comp_stretchRe (x₀ x₁ y₀ y₁ a : ℝ) :
    (rectMap x₀ x₁ y₀ y₁ : ℂ → ℂ) ∘ stretchRe a 0 = rectMap x₀ (x₀ + (x₁ - x₀) * a) y₀ y₁ ∧
      (rectMap x₀ x₁ y₀ y₁ : ℂ → ℂ) ∘ stretchRe (1 - a) a =
        rectMap (x₀ + (x₁ - x₀) * a) x₁ y₀ y₁ := by
  constructor <;> funext z <;> simp only [Function.comp_apply, stretchRe_apply, rectMap_apply] <;>
    apply Complex.ext <;> simp <;> ring

/-- The lower and the upper part of a rectangle. -/
theorem rectMap_comp_stretchIm (x₀ x₁ y₀ y₁ a : ℝ) :
    (rectMap x₀ x₁ y₀ y₁ : ℂ → ℂ) ∘ stretchIm a 0 = rectMap x₀ x₁ y₀ (y₀ + (y₁ - y₀) * a) ∧
      (rectMap x₀ x₁ y₀ y₁ : ℂ → ℂ) ∘ stretchIm (1 - a) a =
        rectMap x₀ x₁ (y₀ + (y₁ - y₀) * a) y₁ := by
  constructor <;> funext z <;> simp only [Function.comp_apply, stretchIm_apply, rectMap_apply] <;>
    apply Complex.ext <;> simp <;> ring

theorem rectMap_unit : (rectMap 0 1 0 1 : ℂ → ℂ) = id :=
  funext fun z => by simp [rectMap_apply]

/-- A rectangle in the image of the square. -/
theorem rectMap_mem {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) {z : ℂ} (hz : z ∈ unitSquare) :
    rectMap x₀ x₁ y₀ y₁ z ∈ Icc x₀ x₁ ×ℂ Icc y₀ y₁ := by
  obtain ⟨⟨a, b⟩, c, d⟩ := hz
  rw [rectMap_apply]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> nlinarith

theorem quarterTurn_quarterTurn (z : ℂ) : quarterTurn (quarterTurn z) = ⟨1, 1⟩ - z := by
  rw [quarterTurn_apply, quarterTurn_apply]
  apply Complex.ext <;> simp

theorem quarterTurn_mem {z : ℂ} (hz : z ∈ unitSquare) : quarterTurn z ∈ unitSquare := by
  obtain ⟨⟨a, a'⟩, e, e'⟩ := hz
  rw [quarterTurn_apply]
  exact ⟨⟨by simp; linarith, by simp; linarith⟩, a, a'⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} {b r t l : List (C × Bool)}
  {c : 𝟙_ C ⟶ lineObj (b ++ (r ++ (t ++ l)))}

/-- **The square read after a half turn.** -/
theorem IsSquareValue.halfTurn {G : GraphData C S} {h : ℂ → S}
    (H : IsSquareValue G h b r t l c) :
    IsSquareValue G (h ∘ fun z => ⟨1, 1⟩ - z) t l b r
      (linePairing.turn (b ++ r) (t ++ l) (List.append_assoc b r _).symm
        (show t ++ (l ++ (b ++ r)) = (t ++ l) ++ (b ++ r) by simp) c) := by
  have K := H.unquarter.unquarter
  rw [Function.comp_assoc, show (quarterTurn : ℂ → ℂ) ∘ quarterTurn = fun z => ⟨1, 1⟩ - z from
    funext quarterTurn_quarterTurn] at K
  obtain ⟨Lb, Lr, Lt, Ll, hs, eb, er, et, el, hv⟩ := K
  refine ⟨Lb, Lr, Lt, Ll, hs, eb, er, et, el, hasValue_congr hv rfl _ _
    ((comp_castLine_heq _ _).trans ?_)⟩
  have key := linePairing.turn_append (U := b) (V := r) (W := t ++ l) (L := b ++ (r ++ (t ++ l)))
    rfl (L' := r ++ (t ++ (l ++ b))) (by simp) (by simp) (L'' := t ++ (l ++ (b ++ r))) (by simp)
    (by simp) (by simp) c
  refine HEq.trans (heq_of_eq ?_) (heq_of_eq key)
  refine eq_of_heq ?_
  congr 1
  all_goals simp

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' U₂ : Set S} {h : ℂ → S}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The value of a square depends on its disc on the square alone. -/
theorem IsSquareValue.congr {G : GraphData C S} {h' : ℂ → S} (H : IsSquareValue G h b r t l c)
    (e : EqOn h h' unitSquare) : IsSquareValue G h' b r t l c := by
  obtain ⟨Lb, Lr, Lt, Ll, hs, eb, er, et, el, hv⟩ := H
  exact ⟨Lb, Lr, Lt, Ll, hs, eb, er, et, el, hasValue_congr_map hv isPiece_unitSquare e⟩

/-- The value of a square off a set where two graphs differ is a value of both. -/
theorem IsSquareValue.of_agreeOutside {G : ColouredGraph C σ U'} (G' : ColouredGraph C σ U₂)
    {K : Set S} (hK : IsClosed K) (ha : G.toGraphData.AgreeOutside G'.toGraphData K)
    (hdis : Disjoint (h '' unitSquare) K) (H : IsSquareValue G.toGraphData h b r t l c) :
    IsSquareValue G'.toGraphData h b r t l c := by
  obtain ⟨Lb, Lr, Lt, Ll, hs, eb, er, et, el, hv⟩ := H
  exact ⟨Lb, Lr, Lt, Ll, hs, eb, er, et, el,
    hasValue_of_agreeOutside hK ha hv isPiece_unitSquare hdis⟩

/-- A disc turned by quarter turns. -/
theorem isEmbeddedDisc_quarterTurn (hd : IsEmbeddedDisc σ U h) :
    IsEmbeddedDisc σ U (h ∘ quarterTurn) :=
  isEmbeddedDisc_comp_affine hd _ (by simp [det_quarterTurn]) fun _ hz =>
    quarterTurn_mem hz

variable [T2Space S]

/-- The legs on the bottom are the points of the graph there. -/
theorem IsSquareValue.length_bottom (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    (H : IsSquareValue G.toGraphData h b r t l c) :
    b.length = {x ∈ Ioo (0 : ℝ) 1 | h ⟨x, 0⟩ ∈ G.support}.ncard := by
  classical
  obtain ⟨Lb, Lr, Lt, Ll, hs, rfl, _, _, _, hv⟩ := H
  have HL := hasLegs_of_hasValue G hd hv isPiece_unitSquare
  have hnd : (Lb.map fun x => x.point.re).Nodup :=
    List.pairwise_map.2 (hs.bottom_order.imp fun h => h.ne)
  have hmem : {x ∈ Ioo (0 : ℝ) 1 | h ⟨x, 0⟩ ∈ G.support} =
      ↑(Lb.map fun x => x.point.re).toFinset := by
    ext u
    simp only [List.coe_toFinset, List.mem_map, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨u0, u1⟩, hu⟩
      obtain ⟨x, hx, hxu⟩ := HL.exists_leg ⟨u, 0⟩ ⟨subset_closure ⟨⟨u0.le, u1.le⟩, le_rfl,
        zero_le_one⟩, by rw [interior_unitSquare]; exact fun h => lt_irrefl _ h.2.1⟩ hu
      simp only [List.mem_append] at hx
      rcases hx with hx | hx | hx | hx
      · exact ⟨x, hx, by rw [hxu]⟩
      · have := (hs.right x hx).1
        rw [hxu] at this
        exact absurd this u1.ne
      · have := (hs.top x hx).1
        rw [hxu] at this
        exact absurd this zero_ne_one
      · have := (hs.left x hx).1
        rw [hxu] at this
        exact absurd this u0.ne'
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨e, hi⟩ := hs.bottom x hx
      refine ⟨hi, ?_⟩
      have e' : (⟨x.point.re, 0⟩ : ℂ) = x.point := Complex.ext rfl e.symm
      rw [e']
      exact mem_support_of_isLegAt (HL.isLegAt x (List.mem_append_left _ hx))
  rw [hmem, ncard_coe_finset, List.toFinset_card_of_nodup hnd, List.length_map, List.length_map]

/-- The legs on the right side are the points of the graph there. -/
theorem IsSquareValue.length_right (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    (H : IsSquareValue G.toGraphData h b r t l c) :
    r.length = {x ∈ Ioo (0 : ℝ) 1 | h ⟨1, x⟩ ∈ G.support}.ncard := by
  rw [H.unquarter.length_bottom G (isEmbeddedDisc_quarterTurn hd)]
  simp [quarterTurn_apply]

/-- The legs on the top are the points of the graph there. -/
theorem IsSquareValue.length_top (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    (H : IsSquareValue G.toGraphData h b r t l c) :
    t.length = {x ∈ Ioo (0 : ℝ) 1 | h ⟨x, 1⟩ ∈ G.support}.ncard := by
  rw [H.unquarter.length_right G (isEmbeddedDisc_quarterTurn hd),
    ← ncard_image_of_injective _ (sub_right_injective (b := (1 : ℝ)))]
  congr 1
  ext u
  simp only [mem_image, mem_ofPred_eq, Function.comp_apply, quarterTurn_apply, mem_Ioo]
  constructor
  · rintro ⟨x, ⟨⟨a, b⟩, hx⟩, rfl⟩
    exact ⟨⟨by linarith, by linarith⟩, hx⟩
  · rintro ⟨⟨a, b⟩, hx⟩
    exact ⟨1 - u, ⟨⟨by linarith, by linarith⟩, by simpa using hx⟩, by ring⟩

end BordismPresentation.StringNets
