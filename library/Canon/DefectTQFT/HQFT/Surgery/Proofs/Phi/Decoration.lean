/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.NeutralFilling
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.Filling
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.Renaming

/-!
# Images of fillings coloured by products

An image of graphs that carries second colourings to each other is one of the fillings coloured
by products.

## Main definitions

* `ShortProofs.SurgeryHQFT.graphImageProd`: the image of the fillings coloured by products.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
open TensorCat.Grading (Crossing Anchor)
open FurtherProofs.HQFTComparison

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P Q : Filling S φ}
  {i : P.bare.W → Q.bare.W}

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C]
  (a : ∀ g, Anchor k S.grading g) (cr : ∀ (g : G) (A : S.grading.GCentre), Crossing S.grading g A)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] in
/-- Products of equal objects are equal. -/
theorem prodObj_congr {U U' Y Y' : C} (hY : S.grading.component 1 Y)
    (hY' : S.grading.component 1 Y') (e : U = U') (e' : Y = Y') :
    prodObj S U Y hY = prodObj S U' Y' hY' := by
  subst e e'
  rfl

/-- The morphism of a coupon coloured by products, with renamed labels. -/
theorem exists_prodHom_map {ι ι' : Type} (j : ι' → ι) {V Y : ι → C}
    {hY : ∀ l, S.grading.component 1 (Y l)} {V' Y' : ι' → C}
    {hY' : ∀ l, S.grading.component 1 (Y' l)} (eV : ∀ l, V (j l) = V' l)
    (eY : ∀ l, Y (j l) = Y' l) {m m' : ℕ} {ins outs : Fin m → List (G × ι)}
    {ins' outs' : Fin m' → List (G × ι')} {f : ∀ c, rowObj S V (ins c) ⟶ rowObj S V (outs c)}
    {f' : ∀ c, rowObj S V' (ins' c) ⟶ rowObj S V' (outs' c)}
    {g : ∀ c, neutralRowObj Y (ins c) ⟶ neutralRowObj Y (outs c)}
    {g' : ∀ c, neutralRowObj Y' (ins' c) ⟶ neutralRowObj Y' (outs' c)} (c : Fin m) (c' : Fin m')
    (hi : ins c = (ins' c').map (Prod.map id j)) (ho : outs c = (outs' c').map (Prod.map id j))
    (hf : ∃ h h', f c = eqToHom h ≫ f' c' ≫ eqToHom h')
    (hg : ∃ h h', g c = eqToHom h ≫ g' c' ≫ eqToHom h') :
    ∃ h h', prodHom S V Y hY a cr ins outs f g c =
      eqToHom h ≫ prodHom S V' Y' hY' a cr ins' outs' f' g' c' ≫ eqToHom h' := by
  obtain rfl : (fun l => V (j l)) = V' := funext eV
  obtain rfl : (fun l => Y (j l)) = Y' := funext eY
  obtain ⟨h₁, h₁', hf⟩ := hf
  obtain ⟨h₂, h₂', hg⟩ := hg
  have key := rowObj_map_prodHom S a cr V Y hY j ins' outs' f' g' c'
  refine ⟨(congrArg (rowObj (Crossing.structure' a cr) (prodColour S V Y hY)) hi).trans
      (rowObj_map (Crossing.structure' a cr) (prodColour S V Y hY) j _),
    ((congrArg (rowObj (Crossing.structure' a cr) (prodColour S V Y hY)) ho).trans
      (rowObj_map (Crossing.structure' a cr) (prodColour S V Y hY) j _)).symm, ?_⟩
  have move : ∀ {r r' : List (G × ι)} (e : r' = r) {s s' : List (G × ι)} (e' : s' = s)
      (p : rowObj S V r ⟶ rowObj S V s) (q : neutralRowObj Y r ⟶ neutralRowObj Y s),
      (rowProdIso S V Y hY a cr r').hom ≫ prodMap S (neutralRowObj_mem S Y hY r')
          (neutralRowObj_mem S Y hY s') (eqToHom (congrArg (rowObj S V) e) ≫ p ≫
            eqToHom (congrArg (rowObj S V) e').symm)
          (eqToHom (congrArg (neutralRowObj Y) e) ≫ q ≫
            eqToHom (congrArg (neutralRowObj Y) e').symm) ≫
          (rowProdIso S V Y hY a cr s').inv =
        eqToHom (congrArg (rowObj (Crossing.structure' a cr) (prodColour S V Y hY)) e) ≫
          ((rowProdIso S V Y hY a cr r).hom ≫ prodMap S (neutralRowObj_mem S Y hY r)
            (neutralRowObj_mem S Y hY s) p q ≫ (rowProdIso S V Y hY a cr s).inv) ≫
          eqToHom (congrArg (rowObj (Crossing.structure' a cr) (prodColour S V Y hY)) e').symm := by
    intro r r' e s s' e' p q
    subst e e'
    simp
  rw [prodHom, hf, hg]
  have h := move hi ho (eqToHom (rowObj_map S V j (ins' c')) ≫ f' c' ≫
      eqToHom (rowObj_map S V j (outs' c')).symm)
    (eqToHom (neutralRowObj_map Y j (ins' c')) ≫ g' c' ≫
      eqToHom (neutralRowObj_map Y j (outs' c')).symm)
  simp only [prodHom] at key
  rw [← key] at h
  simpa [prodHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc] using h

/-- The fillings coloured by corresponding products are images. -/
def graphImageProd (F : P.GraphImage Q i) {A : NeutralDecoration P} {B : NeutralDecoration Q}
    (h : GraphImage.IsCorresponding F A B) :
    (prodFilling a cr P A).GraphImage (prodFilling a cr Q B) i where
  index := F.index
  index_injective := F.index_injective
  size_eq := F.size_eq
  perm_eq := F.perm_eq
  coupon_eq := F.coupon_eq
  arc_eq := F.arc_eq
  map_eq := F.map_eq
  arcTrack_eq := F.arcTrack_eq
  couponTrack_eq := F.couponTrack_eq
  colour_eq e := prodObj_congr _ _ (F.colour_eq e) (h.colour_eq e)
  hom_eq c := exists_prodHom_map a cr (arcImage F) F.colour_eq h.colour_eq (F.index c) c
    (inputs_image F c) (outputs_image F c) (F.hom_eq c) (h.hom_eq c)

end ShortProofs.SurgeryHQFT

end
