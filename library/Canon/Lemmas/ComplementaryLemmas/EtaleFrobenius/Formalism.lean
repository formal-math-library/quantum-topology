import Canon.Lemmas.ComplementaryLemmas.EtaleFrobenius.Cartesian
import Canon.Lemmas.ComplementaryLemmas.EtaleFrobenius.Slices

universe u

open CategoryTheory Limits AlgebraicGeometry

/-!
# The Frobenius structure on étale schemes

Étale schemes over a base, with base change and fibre products, form a pullback–tensor formalism
(they are the representable étale sheaves of sets). For a scheme `X` over a finite field with `q`
elements and an étale scheme `U` over `X`, the `q`-th power Frobenius morphism of `U` identifies `U`
with the inverse image of `U` under the Frobenius morphism of `X`. The inverse isomorphism is the
Frobenius isomorphism `F*` of the sheaf `U`.

## Main results

* `ComplementaryLemmas.EtaleFrobenius.frobeniusIso`: the Frobenius isomorphism, natural in the sheaf.
* `ComplementaryLemmas.EtaleFrobenius.map_frobeniusIso`: it is compatible with inverse images.
* `ComplementaryLemmas.EtaleFrobenius.isMonoidal_frobeniusIso`: it is compatible with products.
* `ComplementaryLemmas.EtaleFrobenius.eq_frobeniusIso`: it is the only natural family of isomorphisms that
  is compatible with inverse images.
-/

noncomputable section

namespace ComplementaryLemmas.EtaleFrobenius

open SliceFormalism

variable (p : ℕ) [Fact p.Prime]

variable {F : Type u} [Field F] [Fintype F] [CharP F p]

/-- The class of étale morphisms. -/
abbrev etaleMorphisms : MorphismProperty Scheme.{u} := @Etale

/-- The Frobenius morphism of an étale scheme `U` over `X`, as an isomorphism from `U` to its
inverse image under the Frobenius morphism of `X`, inverted. -/
def frobeniusIsoApp {X : Scheme.{u}} (s : X ⟶ Spec (.of F)) (U : Slice etaleMorphisms X) :
    (pull etaleMorphisms (Scheme.frobeniusOver p s)).obj U ≅ U :=
  have : Etale U.obj.hom := U.2
  ObjectProperty.isoMk _ (Over.isoMk ((isPullback_proj (Scheme.frobeniusOver p s) U).isoIsPullback
    _ _ (isPullback_frobeniusOver p U.obj.hom s)) (IsPullback.isoIsPullback_hom_snd ..))

/-- The Frobenius isomorphism of `U`, inverted and followed by the projection to `U`, is the
Frobenius morphism of `U`. -/
theorem frobeniusIsoApp_inv {X : Scheme.{u}} (s : X ⟶ Spec (.of F)) (U : Slice etaleMorphisms X) :
    (frobeniusIsoApp p s U).inv.hom.left ≫ proj etaleMorphisms (Scheme.frobeniusOver p s) U =
      Scheme.frobeniusOver p (U.obj.hom ≫ s) :=
  IsPullback.isoIsPullback_inv_fst ..

/-- The Frobenius isomorphism `F* : Fr_q^* ≅ 𝟭` on étale schemes over `X`. -/
def frobeniusIso {X : Scheme.{u}} (s : X ⟶ Spec (.of F)) :
    (formalism etaleMorphisms).inverseImage (Scheme.frobeniusOver p s) ≅
      𝟭 ((formalism etaleMorphisms).Fiber X) :=
  (NatIso.ofComponents (F := 𝟭 (Slice etaleMorphisms X))
    (G := pull etaleMorphisms (Scheme.frobeniusOver p s))
    (fun U => (frobeniusIsoApp p s U).symm) fun {U V} g => hom_ext_proj (by
      change (g.hom.left ≫ (frobeniusIsoApp p s V).inv.hom.left) ≫ _ =
        ((frobeniusIsoApp p s U).inv.hom.left ≫ ((pull etaleMorphisms _).map g).hom.left) ≫ _
      rw [Category.assoc, Category.assoc, frobeniusIsoApp_inv, pull_map_left_proj,
        reassoc_of% frobeniusIsoApp_inv, ← frobeniusOver_comp]
      congr 2
      rw [← Category.assoc]
      exact congrArg (· ≫ s) (Over.w g.hom))).symm

/-- The endomorphism of `U` that belongs to the Frobenius isomorphism is the Frobenius morphism. -/
theorem endOver_frobeniusIso {X : Scheme.{u}} (s : X ⟶ Spec (.of F)) (U : Slice etaleMorphisms X) :
    endOver (frobeniusIso p s) U = Scheme.frobeniusOver p (U.obj.hom ≫ s) :=
  frobeniusIsoApp_inv p s U

/-- The Frobenius isomorphism is compatible with inverse images. -/
theorem map_frobeniusIso {X Y : Scheme.{u}} (s : X ⟶ Spec (.of F)) (f : Y ⟶ X)
    (K : (formalism etaleMorphisms).Fiber X) :
    ((formalism etaleMorphisms).inverseImage f).map ((frobeniusIso p s).hom.app K) =
      (inverseImageSquare (formalism etaleMorphisms) (frobeniusOver_comp p f s)).hom.app K ≫
        (frobeniusIso p (f ≫ s)).hom.app (((formalism etaleMorphisms).inverseImage f).obj K) := by
  refine (map_app_eq_iff (frobeniusOver_comp p f s) _ _).2 (fun U => ?_) K
  rw [endOver_frobeniusIso, endOver_frobeniusIso, ← frobeniusOver_comp]
  congr 2
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ s) (isPullback_proj f U).w.symm

/-- The Frobenius isomorphism is compatible with fibre products. -/
theorem isMonoidal_frobeniusIso {X : Scheme.{u}} (s : X ⟶ Spec (.of F)) :
    (frobeniusIso p s).hom.IsMonoidal := by
  let (X : Scheme.{u}) : CartesianMonoidalCategory ((formalism etaleMorphisms.{u}).Fiber X) :=
    inferInstanceAs (CartesianMonoidalCategory (Slice etaleMorphisms X))
  exact NatTrans.IsMonoidal.of_cartesianMonoidalCategory _ _ _

/-- The Frobenius isomorphism is the only natural family of isomorphisms `Fr_q^* ≅ 𝟭` that is
compatible with inverse images. -/
theorem eq_frobeniusIso
    (Φ : ∀ {X : Scheme.{u}} (s : X ⟶ Spec (.of F)),
      (formalism etaleMorphisms).inverseImage (Scheme.frobeniusOver p s) ≅
        𝟭 ((formalism etaleMorphisms).Fiber X))
    (h : ∀ {X Y : Scheme.{u}} (s : X ⟶ Spec (.of F)) (f : Y ⟶ X)
      (K : (formalism etaleMorphisms).Fiber X),
      ((formalism etaleMorphisms).inverseImage f).map ((Φ s).hom.app K) =
        (inverseImageSquare (formalism etaleMorphisms) (frobeniusOver_comp p f s)).hom.app K ≫
          (Φ (f ≫ s)).hom.app (((formalism etaleMorphisms).inverseImage f).obj K))
    {X : Scheme.{u}} (s : X ⟶ Spec (.of F)) : Φ s = frobeniusIso p s :=
  ext_endOver fun U => (endOver_eq (Scheme.frobeniusOver p) Φ
    (fun s f => (map_app_eq_iff (frobeniusOver_comp p f s) _ _).1 (h s f)) s U).trans
      (endOver_frobeniusIso p s U).symm

end ComplementaryLemmas.EtaleFrobenius
