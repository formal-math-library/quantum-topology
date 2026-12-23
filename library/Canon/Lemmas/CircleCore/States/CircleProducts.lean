/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HigherFusion.GappedBoundary.CircleValue.Discs
import Canon.Lemmas.CircleCore.States.ContinuationProducts
import Canon.Lemmas.CircleCore.States.PairBeside

/-!
# Products in a row and in a column

Two states on the bounding circle come from two families of discs, and these lie above each other,
in a row, or beside each other, in a column. Products of states in a row and products of states in a
column are products of states in a braided category if they agree where both are defined, and if
they differ by the braiding when the order of the factors changes.

## Main definitions and results

* `AdditionalLemmas.CircleCore.HoldsOnPairs`: a property of surfaces in two colours whose discs are in a
  given order.
* `AdditionalLemmas.CircleCore.PairValues.AreBraided`: the laws of products in a row and in a column.
* `AdditionalLemmas.CircleCore.PairValues.AreBraided.products`: the products of states on the bounding
  circle.
-/

universe v w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion
open AdditionalLemmas.Discs

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {h : IsAdapted f x} {B : Type w} [Category.{v} B] [MonoidalCategory B]
  {F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B}

variable (f) in
/-- The property `A` holds for surfaces in two colours whose discs are in the order `o`. -/
structure HoldsOnPairs (o : Set ((ℝ × ℝ) × ℝ × ℝ) → Set ((ℝ × ℝ) × ℝ × ℝ) → Prop)
    (A : ∀ {b}, (Bord 2 b).Obj → Prop) : Prop where
  pair {v : Filled f 2 0 0} {r₁ r₂ r : Chain (Fill f circle) 0} {c₁ : Continuation f r₁}
    {c₂ : Continuation f r₂} {c : Continuation f r} (hp : IsPair v c₁ c₂ c)
    (h : o c₁.surface.discs c₂.surface.discs) : A v.bordism
  raised {U : Filled f 2 1 0} {r₁ r₂ r : Chain (Fill f circle) 0} {c₁ c₁' : Continuation f r₁}
    {c₂ c₂' : Continuation f r₂} {c c' : Continuation f r} (h₁ : IsRaised (U.fold ![1, 0]) c₁ c₁')
    (h₂ : IsRaised (U.fold ![0, 1]) c₂ c₂') (h₃ : IsRaised (U.fold ![1, 1]) c c')
    (h : o c₁'.surface.discs c₂'.surface.discs) : A U.bordism

/-- A line runs between surfaces in two colours whose discs lie above each other. -/
theorem holdsOnPairs_isAbove : HoldsOnPairs f IsAbove IsSeparated where
  pair hp h := isSeparated_of_pair (objMap_bordism hp.first) (objMap_bordism hp.second)
    (objMap_bordism hp.union) h
  raised := by
    rintro U r₁ r₂ r c₁ c₁' c₂ c₂' c c' ⟨K₁, a₁, b₁, d₁⟩ ⟨K₂, a₂, b₂, d₂⟩ ⟨K, a, b, d⟩ h
    exact isSeparated_of_raised (objMap_bordism b₁) (objMap_bordism d₁) (objMap_bordism b₂)
      (objMap_bordism d₂) (objMap_bordism b) (objMap_bordism d) (objMap_bordism a₁)
      (objMap_bordism a₂) (objMap_bordism a) h

/-- Surfaces in two colours lie beside each other if their discs do. -/
theorem holdsOnPairs_isLeftOf : HoldsOnPairs f IsLeftOf IsSideBySide where
  pair hp h := isSideBySide_of_pair (objMap_bordism hp.first) (objMap_bordism hp.second)
    (objMap_bordism hp.union) h
  raised := by
    rintro U r₁ r₂ r c₁ c₁' c₂ c₂' c c' ⟨K₁, a₁, b₁, d₁⟩ ⟨K₂, a₂, b₂, d₂⟩ ⟨K, a, b, d⟩ h
    exact isSideBySide_of_raised (objMap_bordism b₁) (objMap_bordism d₁) (objMap_bordism b₂)
      (objMap_bordism d₂) (objMap_bordism b) (objMap_bordism d) (objMap_bordism a₁)
      (objMap_bordism a₂) (objMap_bordism a) h

section Surfaces

variable {r : Chain (Fill f circle) 0} {c c' : Continuation f r}

/-- Isotopic continuations have the same discs. -/
theorem discs_eq_of_isIsotopic (h : IsIsotopic c c') : c.surface.discs = c'.surface.discs := by
  obtain ⟨P, -, h₀, h₁, -⟩ := h
  exact h₀.1.trans h₁.1.symm

/-- The discs of a surface lie in those of its upper part. -/
theorem region_subset_of_isRaised {u : Filled f 1 1 0} (h : IsRaised u c c') :
    region c.surface.discs ⊆ region c'.surface.discs := by
  obtain ⟨K, -, h₁, h₀⟩ := h
  exact region_subset (objMap_bordism h₁) (objMap_bordism h₀)

end Surfaces

/-- Products that differ by the braiding still do so if all objects are replaced. -/
theorem braiding_of_iso {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {X₁ X₂ X Y₁ Y₂ Y : C} (a₁ : X₁ ≅ Y₁) (a₂ : X₂ ≅ Y₂) (a : X ≅ Y) {m : Y₁ ⊗ Y₂ ≅ Y}
    {m' : Y₂ ⊗ Y₁ ≅ Y} (h : m.hom = (β_ _ _).hom ≫ m'.hom) :
    ((a₁ ⊗ᵢ a₂) ≪≫ m ≪≫ a.symm).hom = (β_ _ _).hom ≫ ((a₂ ⊗ᵢ a₁) ≪≫ m' ≪≫ a.symm).hom := by
  simp [h, BraidedCategory.braiding_naturality_assoc]

namespace PairValues

variable {A A' : ∀ {b}, (Bord 2 b).Obj → Prop} (P : PairValues h F A) (P' : PairValues h F A')

section Product

variable {v : Filled f 2 0 0} {hv : A v.bordism} {r₁ r₂ r w₁ w₂ w : Filled f 1 0 0}
  {h₁ : v.fold ![1, 0] = w₁} {h₂ : v.fold ![0, 1] = w₂} {h₃ : v.fold ![1, 1] = w}
  {e₁ : SheetOver w₁.bordism} {e₂ : SheetOver w₂.bordism} {e : SheetOver w.bordism}

/-- Products that agree in the colours agree along surfaces. -/
theorem product_eq_product {hv' : A' v.bordism}
    (H : P.iso hv h₁ h₂ h₃ e₁ e₂ e = P'.iso hv' h₁ h₂ h₃ e₁ e₂ e) (p₁ : Ascent r₁ w₁)
    (p₂ : Ascent r₂ w₂) (p : Ascent r w) (d₁ : SheetOver r₁.bordism) (d₂ : SheetOver r₂.bordism)
    (d : SheetOver r.bordism) : P.product hv h₁ h₂ h₃ p₁ p₂ p d₁ d₂ d =
      P'.product hv' h₁ h₂ h₃ p₁ p₂ p d₁ d₂ d := by
  rw [P.product_eq hv h₁ h₂ h₃ p₁ p₂ p d₁ d₂ d e₁ e₂ e, H,
    ← P'.product_eq hv' h₁ h₂ h₃ p₁ p₂ p d₁ d₂ d e₁ e₂ e]

/-- Products that differ by the braiding in the colours do so along surfaces. -/
theorem product_eq_braiding [BraidedCategory B] {v' : Filled f 2 0 0} {hv' : A' v'.bordism}
    {h₁' : v'.fold ![1, 0] = w₂} {h₂' : v'.fold ![0, 1] = w₁} {h₃' : v'.fold ![1, 1] = w}
    (H : (P.iso hv h₁ h₂ h₃ e₁ e₂ e).hom =
      (β_ _ _).hom ≫ (P'.iso hv' h₁' h₂' h₃' e₂ e₁ e).hom) (p₁ : Ascent r₁ w₁)
    (p₂ : Ascent r₂ w₂) (p : Ascent r w) (d₁ : SheetOver r₁.bordism) (d₂ : SheetOver r₂.bordism)
    (d : SheetOver r.bordism) : (P.product hv h₁ h₂ h₃ p₁ p₂ p d₁ d₂ d).hom =
      (β_ _ _).hom ≫ (P'.product hv' h₁' h₂' h₃' p₂ p₁ p d₂ d₁ d).hom := by
  rw [P.product_eq hv h₁ h₂ h₃ p₁ p₂ p d₁ d₂ d e₁ e₂ e,
    P'.product_eq hv' h₁' h₂' h₃' p₂ p₁ p d₂ d₁ d e₂ e₁ e]
  exact braiding_of_iso _ _ _ H

end Product

variable (D : SheetOver circle) {v : Filled f 2 0 0} {r₁ r₂ r : Chain (Fill f circle) 0}
  {c₁ : Continuation f r₁} {c₂ : Continuation f r₂} {c : Continuation f r}

/-- Products that agree in the colours agree on the bounding circle. -/
theorem ofPair_congr (hp : IsPair v c₁ c₂ c) {hv : A v.bordism} {hv' : A' v.bordism}
    {e₁ : SheetOver (v.fold ![1, 0]).bordism} {e₂ : SheetOver (v.fold ![0, 1]).bordism}
    {e : SheetOver (v.fold ![1, 1]).bordism}
    (H : P.iso hv rfl rfl rfl e₁ e₂ e = P'.iso hv' rfl rfl rfl e₁ e₂ e) :
    P.ofPair D hp hv = P'.ofPair D hp hv' :=
  P.product_eq_product P' H (ascent c₁ hp.first) (ascent c₂ hp.second) (ascent c hp.union) D D D

/-- Products that differ by the braiding in the colours do so on the bounding circle. -/
theorem ofPair_eq_braiding [BraidedCategory B] (hp : IsPair v c₁ c₂ c)
    (hp' : IsPair (v.fold ![2, 1]) c₂ c₁ c) {hv : A v.bordism} {hv' : A' (v.fold ![2, 1]).bordism}
    {w₁ w₂ w : Filled f 1 0 0} (g₁ : c₁.chain.face 1 = w₁) (g₂ : c₂.chain.face 1 = w₂)
    (g : c.chain.face 1 = w) {h₁ : v.fold ![1, 0] = w₁} {h₂ : v.fold ![0, 1] = w₂}
    {h₃ : v.fold ![1, 1] = w} {h₁' : (v.fold ![2, 1]).fold ![1, 0] = w₂}
    {h₂' : (v.fold ![2, 1]).fold ![0, 1] = w₁} {h₃' : (v.fold ![2, 1]).fold ![1, 1] = w}
    {e₁ : SheetOver w₁.bordism} {e₂ : SheetOver w₂.bordism} {e : SheetOver w.bordism}
    (H : (P.iso hv h₁ h₂ h₃ e₁ e₂ e).hom =
      (β_ _ _).hom ≫ (P'.iso hv' h₁' h₂' h₃' e₂ e₁ e).hom) :
    (P.ofPair D hp hv).hom = (β_ _ _).hom ≫ (P'.ofPair D hp' hv').hom := by
  have key := P.product_eq_braiding P' H (ascent c₁ g₁) (ascent c₂ g₂) (ascent c g) D D D
  rwa [P.ofPair_eq D hp hv, P'.ofPair_eq D hp' hv'] at key

/-- The products `P` in a row are associative, agree with the products `P'` in a column where both
are defined, and differ from them by the braiding if the factors change their places. -/
structure AreBraided [BraidedCategory B] : Prop where
  assoc {v : Filled f 3 0 0} {r₁ r₂ r₃ r₁₂ r₂₃ r : Chain (Fill f circle) 0}
    {c₁ : Continuation f r₁} {c₂ : Continuation f r₂} {c₃ : Continuation f r₃}
    {c₁₂ : Continuation f r₁₂} {c₂₃ : Continuation f r₂₃} {c : Continuation f r} :
    IsPair (v.fold ![1, 2, 0]) c₁ c₂ c₁₂ → IsPair (v.fold ![0, 1, 2]) c₂ c₃ c₂₃ →
      IsPair (v.fold ![1, 1, 2]) c₁₂ c₃ c → IsPair (v.fold ![1, 2, 2]) c₁ c₂₃ c →
        IsAbove c₁.surface.discs c₂.surface.discs → IsAbove c₂.surface.discs c₃.surface.discs →
          IsAbove c₁₂.surface.discs c₃.surface.discs → IsAbove c₁.surface.discs c₂₃.surface.discs →
            P.IsAssocAt v
  eq {v : Filled f 2 0 0} (hv : A v.bordism) (hv' : A' v.bordism) : ∃ e₁ e₂ e,
    P.iso hv rfl rfl rfl e₁ e₂ e = P'.iso hv' rfl rfl rfl e₁ e₂ e
  eq_braiding {v : Filled f 2 0 0} (hv : A v.bordism) (hv' : A' (v.fold ![2, 1]).bordism)
    {w₁ w₂ w : Filled f 1 0 0} (h₁ : v.fold ![1, 0] = w₁) (h₂ : v.fold ![0, 1] = w₂)
    (h₃ : v.fold ![1, 1] = w) (h₁' : (v.fold ![2, 1]).fold ![1, 0] = w₂)
    (h₂' : (v.fold ![2, 1]).fold ![0, 1] = w₁) (h₃' : (v.fold ![2, 1]).fold ![1, 1] = w) :
    ∃ e₁ e₂ e, (P.iso hv h₁ h₂ h₃ e₁ e₂ e).hom = (β_ _ _).hom ≫ (P'.iso hv' h₁' h₂' h₃' e₂ e₁ e).hom

section Products

variable (hA : HoldsOnPairs f IsAbove A) (hA' : HoldsOnPairs f IsLeftOf A')

open Classical in
/-- The product of two states: that in a row if their discs lie above each other, and otherwise that
in a column. -/
def ordered (hp : IsPair v c₁ c₂ c) : (D.value h F).obj (hoCat.mk r₁) ⊗
    (D.value h F).obj (hoCat.mk r₂) ≅ (D.value h F).obj (hoCat.mk r) :=
  if o : IsAbove c₁.surface.discs c₂.surface.discs then P.ofPair D hp (hA.pair hp o)
  else P'.ofPair D hp (hA'.pair hp (hp.order.resolve_left o))

/-- The product of two states whose discs lie above each other is that in a row. -/
theorem ordered_of_isAbove (hp : IsPair v c₁ c₂ c)
    (o : IsAbove c₁.surface.discs c₂.surface.discs) :
    P.ordered P' D hA hA' hp = P.ofPair D hp (hA.pair hp o) :=
  dif_pos o

variable {P P'} [BraidedCategory B] (H : P.AreBraided P')

include H in
/-- The product of two states whose discs lie beside each other is that in a column. -/
theorem AreBraided.ordered_of_isLeftOf (hp : IsPair v c₁ c₂ c)
    (o : IsLeftOf c₁.surface.discs c₂.surface.discs) :
    P.ordered P' D hA hA' hp = P'.ofPair D hp (hA'.pair hp o) := by
  by_cases o' : IsAbove c₁.surface.discs c₂.surface.discs
  · obtain ⟨e₁, e₂, e, H⟩ := H.eq (hA.pair hp o') (hA'.pair hp o)
    exact (P.ordered_of_isAbove P' D hA hA' hp o').trans (P.ofPair_congr P' D hp H)
  · exact dif_neg o'

/-- **The products of states on the bounding circle.** -/
def AreBraided.products (hd : ∀ {r} {c : Continuation f r}, c.surface.discs = ∅ →
    (c.chain.face 1).cell.1 ∈ (unitCells R _ _).obj _ →
      Nonempty (𝟙_ B ≅ (D.value h F).obj (hoCat.mk r))) :
    Products f (fun r => (D.value h F).obj (hoCat.mk r)) fun r => (D.value h F).map r.hom where
  product := P.ordered P' D hA hA'
  natural {v r₁ r₂ r c₁ c₂ c} hp := by
    obtain o | o := hp.order
    · rw [P.ordered_of_isAbove P' D hA hA' _ o, P.ordered_of_isAbove P' D hA hA' _ o]
      exact P.ofPair_natural D hp _
    · rw [H.ordered_of_isLeftOf D hA hA' _ o, H.ordered_of_isLeftOf D hA hA' _ o]
      exact P'.ofPair_natural D hp _
  isotopy {v r₁ r₂ r c₁ c₁' c₂ c₂' c c'} hp hp' i₁ i₂ i := by
    have e₁ := discs_eq_of_isIsotopic i₁
    have e₂ := discs_eq_of_isIsotopic i₂
    obtain o | o := hp.order
    · rw [P.ordered_of_isAbove P' D hA hA' _ o, P.ordered_of_isAbove P' D hA hA' _ (e₁ ▸ e₂ ▸ o)]
      exact P.ofPair_isotopy D hp hp' _ i₁ i₂ i
    · rw [H.ordered_of_isLeftOf D hA hA' _ o, H.ordered_of_isLeftOf D hA hA' _ (e₁ ▸ e₂ ▸ o)]
      exact P'.ofPair_isotopy D hp hp' _ i₁ i₂ i
  raise {U r₁ r₂ r c₁ c₁' c₂ c₂' c c'} hp hp' i₁ i₂ i := by
    obtain o' | o' := hp'.order
    · have o : IsAbove c₁.surface.discs c₂.surface.discs := by
        obtain ⟨a, a', ha, h₁, h₂⟩ := o'
        exact ⟨a, a', ha, fun q hq => h₁ q (region_subset_of_isRaised i₁ hq),
          fun q hq => h₂ q (region_subset_of_isRaised i₂ hq)⟩
      rw [P.ordered_of_isAbove P' D hA hA' _ o, P.ordered_of_isAbove P' D hA hA' _ o']
      exact P.ofPair_raise D hp hp' (hA.raised i₁ i₂ i o') _ _ i₁ i₂ i
    · have o : IsLeftOf c₁.surface.discs c₂.surface.discs := by
        obtain ⟨a, a', ha, h₁, h₂⟩ := o'
        exact ⟨a, a', ha, fun q hq => h₁ q (region_subset_of_isRaised i₁ hq),
          fun q hq => h₂ q (region_subset_of_isRaised i₂ hq)⟩
      rw [H.ordered_of_isLeftOf D hA hA' _ o, H.ordered_of_isLeftOf D hA hA' _ o']
      exact P'.ofPair_raise D hp hp' (hA'.raised i₁ i₂ i o') _ _ i₁ i₂ i
  assoc {v r₁ r₂ r₃ r₁₂ r₂₃ r c₁ c₂ c₃ c₁₂ c₂₃ c} h₁₂ h₂₃ hp hp' o₁₂ o₂₃ o o' := by
    rw [P.ordered_of_isAbove P' D hA hA' _ o₁₂, P.ordered_of_isAbove P' D hA hA' _ o₂₃,
      P.ordered_of_isAbove P' D hA hA' _ o, P.ordered_of_isAbove P' D hA hA' _ o']
    exact P.ofPair_assoc D h₁₂ h₂₃ hp hp' _ _ _ _ (H.assoc h₁₂ h₂₃ hp hp' o₁₂ o₂₃ o o')
  braiding {v r₁ r₂ r c₁ c₂ c} hp hp' o o' := by
    rw [P.ordered_of_isAbove P' D hA hA' _ o, H.ordered_of_isLeftOf D hA hA' _ o']
    obtain ⟨e₁, e₂, e, H⟩ := H.eq_braiding (hA.pair hp o) (hA'.pair hp' o') hp.first.symm
      hp.second.symm hp.union.symm hp'.first.symm hp'.second.symm hp'.union.symm
    exact P.ofPair_eq_braiding P' D hp hp' rfl rfl rfl H
  disc := hd

end Products

end PairValues

end AdditionalLemmas.CircleCore

end
