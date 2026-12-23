/-
The braiding of a product of two braided tensor categories, on a product of the tensor
categories.
-/
import Canon.Lemmas.BraidedDualizability.ProductExtension.CentralProduct
import Canon.Lemmas.PrTensor.CentralFunctor

/-!
# Braidings on products

* `BraidedDualizability.exists_isProdBraided`: a product of the tensor categories underlying
  two braided tensor categories carries a braiding for which the given functor is braided.
* `BraidedDualizability.exists_braidedProduct`: so it is their product as braided tensor
  categories.
-/

universe u

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor TensDual ProductExtension
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type u} [Field k]

attribute [local instance] centerPairingOfMonoidal

/-- A last factor cancels against its inverse. -/
theorem ProductExtension.comp_cancel_last {M : Type*} [Category M] {a b c d : M} {m : a ⟶ b}
    {f : b ⟶ c}
    {i : c ⟶ d} {j : d ⟶ c} (h : i ≫ j = 𝟙 c) : (m ≫ f ≫ i) ≫ j = m ≫ f := by
  rw [Category.assoc, Category.assoc, h, Category.comp_id]

/-- A product of the tensor categories underlying two braided tensor categories carries a
braiding for which its functor is braided. -/
theorem exists_isProdBraided (X Y : BrTensCat k) {P : TensCat k}
    (B : TensCat.Product X.toTensCat Y.toTensCat P) :
    ∃ br : BraidedCategory P.carrier,
      @TensorCat.IsProdBraided X.carrier _ _ X.braided Y.carrier _ _ Y.braided P.carrier _ _ br
        B.functor B.monoidal := by
  let U : X.toTensCat.carrier ⥤ Center X.toTensCat.carrier := Center.ofBraided X.carrier
  let V : Y.toTensCat.carrier ⥤ Center Y.toTensCat.carrier := Center.ofBraided Y.carrier
  let _ : U.Monoidal := (inferInstance : (Center.ofBraided X.carrier).Monoidal)
  let _ : V.Monoidal := (inferInstance : (Center.ofBraided Y.carrier).Monoidal)
  let F : X.toTensCat.carrier × Y.toTensCat.carrier ⥤ Center P.carrier :=
    U.prod V ⋙ centerPairingOf B
  let i : B.functor ⋙ 𝟭 P.carrier ≅ F ⋙ Center.forget P.carrier :=
    NatIso.ofComponents (fun _ => Iso.refl _)
      (by intros; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  have hF : ∀ x y, (μ F x y).f = μ B.functor x y := fun x y => by
    change (μ (centerPairingOf B) _ _).f ≫ B.functor.map (Prod.mkHom (𝟙 _) (𝟙 _)) = _
    rw [centerPairingOf_μ]
    erw [B.functor.map_id, Category.comp_id]
    rfl
  have hFε : (ε F).f = ε B.functor := by
    change (ε (centerPairingOf B)).f ≫ B.functor.map (Prod.mkHom (𝟙 _) (𝟙 _)) = _
    rw [centerPairingOf_ε]
    erw [B.functor.map_id, Category.comp_id]
  have hi : NatTrans.IsMonoidal i.hom :=
    { unit := by
        change (𝟙 _ ≫ ε B.functor) ≫ 𝟙 _ = 𝟙 _ ≫ (ε F).f
        erw [Category.id_comp, Category.comp_id, Category.id_comp, hFε]
      tensor := fun x y => by
        change (𝟙 _ ≫ μ B.functor x y) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ (μ F x y).f
        erw [Category.id_comp, Category.comp_id, id_tensorHom_id, Category.id_comp,
          Category.id_comp, hF] }
  obtain ⟨b, hb, hbx, -, hμ, -⟩ := exists_centerLift B F (𝟭 P.carrier)
    ⟨inferInstance, inferInstance, inferInstance⟩ i hi
  let br : BraidedCategory P.carrier :=
    { braiding := fun p q => (b p).β q
      braiding_naturality_right := fun p _ _ f => (b p).naturality f
      braiding_naturality_left := fun f q => hb f q
      hexagon_forward := fun p q r => by
        change (α_ p q r).hom ≫ ((b p).β (q ⊗ r)).hom ≫ (α_ q r p).hom =
          ((b p).β q).hom ▷ r ≫ (α_ q p r).hom ≫ q ◁ ((b p).β r).hom
        rw [(b p).monoidal]
        simp only [Category.assoc]
        erw [Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
        rfl
      hexagon_reverse := fun p q r => by
        have h := hμ p q r
        change 𝟙 (p ⊗ q) ▷ r ≫ ((b (p ⊗ q)).β r).hom =
          ((α_ p q r).hom ≫ p ◁ ((b q).β r).hom ≫ (α_ p r q).inv ≫ ((b p).β r).hom ▷ q ≫
            (α_ r p q).hom) ≫ r ◁ 𝟙 (p ⊗ q) at h
        rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
          Category.comp_id] at h
        change (α_ p q r).inv ≫ ((b (p ⊗ q)).β r).hom ≫ (α_ r p q).inv =
          p ◁ ((b q).β r).hom ≫ (α_ p r q).inv ≫ ((b p).β r).hom ▷ q
        rw [h]
        simp }
  refine ⟨br, fun x x' y y' => ?_⟩
  have h : ((b (B.functor.obj (x, y))).β (B.functor.obj (x', y'))).hom =
      ((F.obj (x, y)).2.β (B.functor.obj (x', y'))).hom := by
    rw [hbx]
    change 𝟙 _ ▷ B.functor.obj (x', y') ≫ _ ≫ B.functor.obj (x', y') ◁ 𝟙 _ = _
    erw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
  change μ B.functor (x, y) (x', y') ≫ B.functor.map (Prod.mkHom (β_ x x').hom (β_ y y').hom) =
    ((b (B.functor.obj (x, y))).β (B.functor.obj (x', y'))).hom ≫ μ B.functor (x', y') (x, y)
  rw [h]
  have e : ((F.obj (x, y)).2.β (B.functor.obj (x', y'))).hom =
      μ B.functor (x, y) (x', y') ≫
        B.functor.map (Prod.mkHom (β_ x x').hom (β_ y y').hom) ≫
          δ B.functor (x', y') (x, y) :=
    (centerImageBraiding_β (isCocontDense_tensProduct B)
      ((pairCenter X.toTensCat.carrier Y.toTensCat.carrier).obj (U.obj x, V.obj y))
      (x', y')).trans (TensorCat.imageHalfBraiding_hom _ _ _)
  exact (comp_cancel_last (Functor.Monoidal.δ_μ B.functor (x', y') (x, y))).symm.trans
    (congrArg (· ≫ _) e.symm)

/-- A product of the tensor categories underlying two braided tensor categories carries a
braiding for which it is the product of the braided tensor categories. -/
theorem exists_braidedProduct (X Y : BrTensCat k) {P : TensCat k}
    (B : TensCat.Product X.toTensCat Y.toTensCat P) :
    ∃ Q : BrTensCat k, Nonempty (BrTensCat.Product X Y Q) :=
  (exists_isProdBraided X Y B).elim fun br h =>
    ⟨@BrTensCat.mk k _ P.carrier P.category P.preadditive P.linear P.monoidal br P.isPrTensor,
      ⟨@BrTensCat.Product.mk k _ X Y _ B.functor B.monoidal h B.isDeligneKellyProduct⟩⟩

end BraidedDualizability
