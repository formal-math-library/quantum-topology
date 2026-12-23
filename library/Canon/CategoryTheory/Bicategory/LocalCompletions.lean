/-
The idempotent completion and the additive completion of a bicategory, as one pair.
-/
import Canon.CategoryTheory.Bicategory.Linear.Completion

/-!
# The idempotent completion and the additive completion of a bicategory

For a bicategory `B` the pair `Bicategory.localCompletions B` consists of

* the bicategory structure of the idempotent completion of `B`, on the type
  `LocalIdempotentCompletion B` of the objects of `B`: the categories of 1-morphisms are the
  Karoubi envelopes of those of `B`;
* when the 2-morphisms of `B` can be added and whiskering by a 1-morphism is additive, the
  bicategory structure of the additive completion of `B`, on the type `LocalAdditiveCompletion B`
  of the objects of `B`: the 1-morphisms are the finite formal direct sums of 1-morphisms of
  `B`, the 2-morphisms are the matrices of 2-morphisms of `B`, and the composition extends that
  of `B` biadditively.

The laws of the additive completion are those proved for the matrices of 2-morphisms in
`Canon.CategoryTheory.Bicategory.Linear.Completion`.
-/

namespace CategoryTheory.Bicategory

universe w v u

/-- The objects of the additive completion of a bicategory `B`: they are the objects of `B`. -/
def LocalAdditiveCompletion (B : Type u) : Type u := B

section Additive

variable {B : Type u} [Bicategory.{w, v} B]

/-- The object of `B` that an object of the additive completion of `B` is. -/
def LocalAdditiveCompletion.as (a : LocalAdditiveCompletion B) : B := a

variable [∀ a b : B, Preadditive (a ⟶ b)] [∀ (a b c : B) (f : a ⟶ b), (precomp c f).Additive]
  [∀ (a b c : B) (g : b ⟶ c), (postcomp a g).Additive]

/-- Whiskering is additive when the functors of composition with a 1-morphism, on either side,
are additive. -/
theorem whiskeringAdditive_of_additive_precomp_postcomp : WhiskeringAdditive B :=
  ⟨fun f _ _ _ _ => (precomp _ f).map_add, fun _ _ h => (postcomp _ h).map_add⟩

open LocalAdditiveCompletion in
/-- The additive completion of a bicategory `B` in which the 2-morphisms can be added and
composition with a 1-morphism, on either side, is additive: the bicategory with the objects of
`B` whose 1-morphisms from `a` to `b` are the finite families `(fᵢ)` of 1-morphisms of `B` from
`a` to `b`, read as formal direct sums, and whose 2-morphisms from `(fᵢ)` to `(f'ᵢ')` are the
matrices `φ` of 2-morphisms `φ i i' : fᵢ ⟶ f'ᵢ'` of `B`, composed by matrix multiplication.

The identity 1-morphism of `a` is the one-member family of `𝟙 a`. The composite of `(fᵢ)` and
`(gⱼ)` is the family of the composites `fᵢ ≫ gⱼ` over the pairs `(i, j)`. Whiskering a matrix
`ψ` on the left by `(fᵢ)` gives the matrix whose entry at `(i, j)`, `(i', j')` is the horizontal
composite of the `(i, i')` entry of the identity matrix and of `ψ j j'`, and likewise on the
right. The entries of the associators and of the unitors are those of `B` between corresponding
indices and zero elsewhere. -/
noncomputable instance localCompletions.additive : Bicategory (LocalAdditiveCompletion B) where
  Hom a b := Mat_ (as a ⟶ as b)
  id a := { ι := Unit, X := fun _ => 𝟙 (as a) }
  comp F G := { ι := F.ι × G.ι, X := fun x => F.X x.1 ≫ G.X x.2 }
  homCategory _ _ := inferInstance
  whiskerLeft F _ _ ψ := fun x y => hcomp₂ ((𝟙 F : Mat_.Hom F F) x.1 y.1) (ψ x.2 y.2)
  whiskerRight φ G := fun x y => hcomp₂ (φ x.1 y.1) ((𝟙 G : Mat_.Hom G G) x.2 y.2)
  associator F G H :=
    { hom := fun x y => hcomp₂ (hcomp₂ ((𝟙 F : Mat_.Hom F F) x.1.1 y.1)
        ((𝟙 G : Mat_.Hom G G) x.1.2 y.2.1)) ((𝟙 H : Mat_.Hom H H) x.2 y.2.2) ≫
        (α_ (F.X y.1) (G.X y.2.1) (H.X y.2.2)).hom
      inv := fun x y => hcomp₂ ((𝟙 F : Mat_.Hom F F) x.1 y.1.1)
        (hcomp₂ ((𝟙 G : Mat_.Hom G G) x.2.1 y.1.2) ((𝟙 H : Mat_.Hom H H) x.2.2 y.2)) ≫
        (α_ (F.X y.1.1) (G.X y.1.2) (H.X y.2)).inv
      hom_inv_id :=
        haveI := whiskeringAdditive_of_additive_precomp_postcomp (B := B)
        LocalMat.associator_hom_inv F G H
      inv_hom_id :=
        haveI := whiskeringAdditive_of_additive_precomp_postcomp (B := B)
        LocalMat.associator_inv_hom F G H }
  leftUnitor G :=
    { hom := fun x y => (λ_ (G.X x.2)).hom ≫ (𝟙 G : Mat_.Hom G G) x.2 y
      inv := fun y x => (𝟙 G : Mat_.Hom G G) y x.2 ≫ (λ_ (G.X x.2)).inv
      hom_inv_id :=
        haveI := whiskeringAdditive_of_additive_precomp_postcomp (B := B)
        LocalMat.leftUnitor_hom_inv G
      inv_hom_id := LocalMat.leftUnitor_inv_hom G }
  rightUnitor F :=
    { hom := fun x y => (ρ_ (F.X x.1)).hom ≫ (𝟙 F : Mat_.Hom F F) x.1 y
      inv := fun y x => (𝟙 F : Mat_.Hom F F) y x.1 ≫ (ρ_ (F.X x.1)).inv
      hom_inv_id :=
        haveI := whiskeringAdditive_of_additive_precomp_postcomp (B := B)
        LocalMat.rightUnitor_hom_inv F
      inv_hom_id := LocalMat.rightUnitor_inv_hom F }
  whiskerLeft_id F G :=
    haveI := whiskeringAdditive_of_additive_precomp_postcomp (B := B)
    LocalMat.whiskerLeftMat_id F G
  whiskerLeft_comp F _ _ _ ψ ψ' :=
    haveI := whiskeringAdditive_of_additive_precomp_postcomp (B := B)
    LocalMat.whiskerLeftMat_comp F _ _ _ ψ ψ'
  id_whiskerLeft ψ := LocalMat.id_whiskerLeftMat _ _ ψ
  comp_whiskerLeft F G _ _ χ :=
    haveI := whiskeringAdditive_of_additive_precomp_postcomp (B := B)
    LocalMat.comp_whiskerLeftMat F G _ _ χ
  id_whiskerRight F G :=
    haveI := whiskeringAdditive_of_additive_precomp_postcomp (B := B)
    LocalMat.id_whiskerRightMat F G
  comp_whiskerRight φ φ' G :=
    haveI := whiskeringAdditive_of_additive_precomp_postcomp (B := B)
    LocalMat.comp_whiskerRightMat _ _ _ G φ φ'
  whiskerRight_id φ := LocalMat.whiskerRightMat_id _ _ φ
  whiskerRight_comp φ G H :=
    haveI := whiskeringAdditive_of_additive_precomp_postcomp (B := B)
    LocalMat.whiskerRightMat_comp _ _ G H φ
  whisker_assoc F _ _ ψ H :=
    haveI := whiskeringAdditive_of_additive_precomp_postcomp (B := B)
    LocalMat.whisker_assocMat F _ _ H ψ
  whisker_exchange φ ψ :=
    haveI := whiskeringAdditive_of_additive_precomp_postcomp (B := B)
    LocalMat.whisker_exchangeMat _ _ _ _ φ ψ
  pentagon F G H K :=
    haveI := whiskeringAdditive_of_additive_precomp_postcomp (B := B)
    LocalMat.pentagonMat F G H K
  triangle F G :=
    haveI := whiskeringAdditive_of_additive_precomp_postcomp (B := B)
    LocalMat.triangleMat F G

/-- The 2-morphisms between two 1-morphisms of the additive completion are added entrywise. -/
instance localCompletions.additivePreadditive (a b : LocalAdditiveCompletion B) :
    Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive (Mat_ (a.as ⟶ b.as)))

/-- Every finite family of parallel 1-morphisms of the additive completion has a direct sum. -/
instance localCompletions.additiveHasFiniteBiproducts (a b : LocalAdditiveCompletion B) :
    Limits.HasFiniteBiproducts (a ⟶ b) :=
  inferInstanceAs (Limits.HasFiniteBiproducts (Mat_ (a.as ⟶ b.as)))

end Additive

/-- The idempotent completion `E^p` and the additive completion `E^(+)` of a bicategory `B`: the
pair of their bicategory structures, on the types `LocalIdempotentCompletion B` and
`LocalAdditiveCompletion B` of the objects of `B`.

* In the first, a 1-morphism is a pair `(f, e)` of a 1-morphism `f` of `B` and an idempotent
  2-morphism `e` on it, a 2-morphism from `(f, e)` to `(f', e')` is a 2-morphism `φ` of `B` with
  `e ≫ φ ≫ e' = φ`, and the compositions, identities, associators and unitors are those of `B`,
  composed with the idempotents.
* The second is given when the 2-morphisms between two 1-morphisms of `B` form an abelian group
  and vertical composition and whiskering are additive. A 1-morphism is a finite family `(fᵢ)`
  of 1-morphisms of `B`, a formal direct sum, and a 2-morphism from `(fᵢ)` to `(f'ᵢ')` is a
  matrix of 2-morphisms `fᵢ ⟶ f'ᵢ'`, composed by matrix multiplication. The identity of `a` is
  the one-member family of `𝟙 a`, the composite of `(fᵢ)` and `(gⱼ)` is the family of the
  `fᵢ ≫ gⱼ`, and the horizontal composites, associators and unitors have those of `B` as entries.

See more: muger-subfactors-categories-i p.6
See more: muger-subfactors-categories-i p.5
Convention: composition is diagrammatic, `f ≫ g` is the source's `g ∘ f`; a matrix `φ` from `(fᵢ)` to `(f'ᵢ')` is indexed as in Mathlib's `Mat_`, source index first: `φ i i'` is the source's entry in row `i'`, column `i`; additive whiskering is additivity of the functors `precomp`, `postcomp`. -/
noncomputable def localCompletions (B : Type u) [Bicategory.{w, v} B] :
    Bicategory.{w, max v w} (LocalIdempotentCompletion B) ×
      (∀ [∀ a b : B, Preadditive (a ⟶ b)] [∀ (a b c : B) (f : a ⟶ b), (precomp c f).Additive]
        [∀ (a b c : B) (g : b ⟶ c), (postcomp a g).Additive],
        Bicategory.{w, max 1 v} (LocalAdditiveCompletion B)) :=
  (LocalIdempotentCompletion.bicategory, localCompletions.additive)

end CategoryTheory.Bicategory
