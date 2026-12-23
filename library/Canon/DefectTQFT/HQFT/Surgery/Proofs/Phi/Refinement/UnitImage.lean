/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.ImageLabels
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.UnitRow

/-!
# Unit coupons under images of graphs

An image of a graph carries coupons coloured by units and identities to such coupons, and
conversely.

## Main results

* `ShortProofs.SurgeryHQFT.rowUnitIso_map_hom`: renaming the labels of a row of units.
* `ShortProofs.SurgeryHQFT.isUnitCoupon_image_iff`: units and identities under an image.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C) {ι ι' : Type}

/-- Renaming the labels of a row of units. -/
theorem rowUnitIso_map_hom (V : ι' → C) (j : ι → ι') : ∀ (r : List (G × ι))
    (h : ∀ a ∈ r.map (Prod.map id j), V a.2 = 𝟙_ C) (h' : ∀ a ∈ r, V (j a.2) = 𝟙_ C),
    (rowUnitIso S V (r.map (Prod.map id j)) h).hom =
      eqToHom (rowObj_map S V j r) ≫ (rowUnitIso S (fun a => V (j a)) r h').hom
  | [], _, _ => (Category.id_comp _).symm
  | a :: r, h, h' => by
    have ih := rowUnitIso_map_hom V j r (fun b hb => h b (List.mem_cons_of_mem _ hb))
      fun b hb => h' b (List.mem_cons_of_mem _ hb)
    have he : ∀ {A R R' T U : C} (f : A ⟶ 𝟙_ C) (h : R ⟶ T) (e : R = R') (g : R' ⟶ T)
        (l : 𝟙_ C ⊗ T ⟶ U), h = eqToHom e ≫ g →
        (f ⊗ₘ h) ≫ l = eqToHom (congrArg (A ⊗ ·) e) ≫ (f ⊗ₘ g) ≫ l := by
      intro A R R' T U f h e g l heq
      subst e
      simp at heq
      simp [heq]
    exact he _ _ (rowObj_map S V j r) _ _ ih

/-- Renaming the labels of a row of units, for the inverses. -/
theorem rowUnitIso_map_inv (V : ι' → C) (j : ι → ι') (r : List (G × ι))
    (h : ∀ a ∈ r.map (Prod.map id j), V a.2 = 𝟙_ C) (h' : ∀ a ∈ r, V (j a.2) = 𝟙_ C) :
    (rowUnitIso S V (r.map (Prod.map id j)) h).inv =
      (rowUnitIso S (fun a => V (j a)) r h').inv ≫ eqToHom (rowObj_map S V j r).symm := by
  rw [Iso.inv_eq_inv (rowUnitIso S V _ h) (eqToIso (rowObj_map S V j r) ≪≫
    rowUnitIso S (fun a => V (j a)) r h') |>.2 (rowUnitIso_map_hom S V j r h h')]
  rfl

variable {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The colours at a coupon are units and its morphism is the identity of units. -/
def IsUnitCoupon (P : Filling S φ) (c : Fin P.graph.coupons) : Prop :=
  ∃ (h : ∀ a ∈ P.colouring.inputs c, P.colouring.colour a.2 = 𝟙_ C)
    (h' : ∀ a ∈ P.colouring.outputs c, P.colouring.colour a.2 = 𝟙_ C),
    P.colouring.hom c =
      (rowUnitIso S P.colouring.colour _ h).hom ≫ (rowUnitIso S P.colouring.colour _ h').inv

variable {S} {P Q : Filling S φ} {i : P.bare.W → Q.bare.W}

/-- An image keeps and reflects the coupons of units. -/
theorem isUnitCoupon_image_iff (F : P.GraphImage Q i) (c : Fin P.graph.coupons) :
    IsUnitCoupon S Q (F.index c) ↔ IsUnitCoupon S P c := by
  let j := FurtherProofs.HQFTComparison.arcImage F
  have hi := FurtherProofs.HQFTComparison.inputs_image F c
  have ho := FurtherProofs.HQFTComparison.outputs_image F c
  have hV : (fun a => Q.colouring.colour (j a)) = P.colouring.colour := funext F.colour_eq
  obtain ⟨p, q, hpq⟩ := F.hom_eq c
  have key : ∀ (V : P.graph.Arc → C), (fun a => Q.colouring.colour (j a)) = V →
      ∀ {r s : List (G × P.graph.Arc)} {r' s' : List (G × Q.graph.Arc)},
      r' = r.map (Prod.map id j) → s' = s.map (Prod.map id j) →
      ∀ (f : rowObj S V r ⟶ rowObj S V s)
        (f' : rowObj S Q.colouring.colour r' ⟶ rowObj S Q.colouring.colour s')
        (p : rowObj S Q.colouring.colour r' = rowObj S V r)
        (q : rowObj S V s = rowObj S Q.colouring.colour s'), f' = eqToHom p ≫ f ≫ eqToHom q →
      ((∃ h h', f' = (rowUnitIso S Q.colouring.colour r' h).hom ≫
          (rowUnitIso S Q.colouring.colour s' h').inv) ↔
        ∃ h h', f = (rowUnitIso S V r h).hom ≫ (rowUnitIso S V s h').inv) := by
    rintro V rfl r s r' s' rfl rfl f f' p q rfl
    have hmem : ∀ {l : List (G × P.graph.Arc)},
        (∀ a ∈ l.map (Prod.map id j), Q.colouring.colour a.2 = 𝟙_ C) →
          ∀ a ∈ l, Q.colouring.colour (j a.2) = 𝟙_ C := fun h a ha =>
      h _ (List.mem_map_of_mem ha)
    have hmem' : ∀ {l : List (G × P.graph.Arc)},
        (∀ a ∈ l, Q.colouring.colour (j a.2) = 𝟙_ C) →
          ∀ a ∈ l.map (Prod.map id j), Q.colouring.colour a.2 = 𝟙_ C := fun h a ha => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact h b hb
    constructor
    · rintro ⟨h, h', e⟩
      refine ⟨hmem h, hmem h', ?_⟩
      rw [rowUnitIso_map_hom S _ j r h (hmem h), rowUnitIso_map_inv S _ j s h' (hmem h')] at e
      rw [← cancel_epi (eqToHom p), ← cancel_mono (eqToHom q)]
      simpa using e
    · rintro ⟨h, h', rfl⟩
      refine ⟨hmem' h, hmem' h', ?_⟩
      rw [rowUnitIso_map_hom S _ j r (hmem' h) h, rowUnitIso_map_inv S _ j s (hmem' h') h']
      simp
  exact key _ hV hi ho _ _ p q hpq

end ShortProofs.SurgeryHQFT

end
