/-
Products of central algebras over given products of their braided and tensor categories.
-/
import Canon.Lemmas.BraidedDualizability.ProductExtension.Glue
import Canon.Lemmas.BraidedDualizability.ProductExtension.Pair
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.PrTensor.CentralLeftAction
import Canon.Lemmas.PrTensor.DeligneKellyPrecomp
import Canon.PrTensor.CentralProduct

/-!
# Products of central algebras

* `BraidedDualizability.centralAlgOfPair`: a central algebra from two functors to the centre
  with centralizing images.
* `BraidedDualizability.productBop`: a product with both braidings reversed.
* `BraidedDualizability.exists_centralProduct`: over any products of the sources and of the
  targets, and any product of the tensor categories, two central algebras have a product.
-/

universe u

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor TensDual ProductExtension
open Functor.LaxMonoidal Functor.OplaxMonoidal

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

variable {k : Type u} [Field k]

section OfPair

variable {A B : BrTensCat k}

/-- A central algebra from a braided functor to the centre on the first category and one from
the braiding reverse of the second whose images centralize each other: their tensor product. -/
@[reducible]
noncomputable def centralAlgOfPair (T : TensCat k) (L : A.carrier ⥤ Center T.carrier) [L.Braided]
    (R : B.carrier ⥤ Center T.carrier) [R.Monoidal]
    (hR : ∀ x y : B.carrier, μ R x y ≫ R.map (B.braided.braiding y x).inv =
      (β_ (R.obj x) (R.obj y)).hom ≫ μ R y x)
    (hc : ∀ (a : A.carrier) (b : B.carrier),
      (β_ (L.obj a) (R.obj b)).hom ≫ (β_ (R.obj b) (L.obj a)).hom = 𝟙 _)
    (hLc : IsCocontinuousLinear k (L ⋙ Center.forget T.carrier))
    (hRc : IsCocontinuousLinear k (R ⋙ Center.forget T.carrier)) : CentralAlg A B where
  toTensCat := T
  functor := L.prod (R : B.bop.carrier ⥤ Center T.carrier) ⋙ tensor (Center T.carrier)
  monoidal := (inferInstance : (L.prod R ⋙ tensor (Center T.carrier)).Monoidal)
  isProdBraided :=
    @TensorCat.isProdBraided_prod_comp_tensor (Center T.carrier) _ _ _
      A.carrier _ _ _ B.carrier _ _ (reverseBraiding B.carrier) L R _
      (@Functor.Braided.mk B.carrier _ _ (reverseBraiding B.carrier) (Center T.carrier) _ _ _
        R inferInstance hR) hc
  isCocontinuousBilinear := by
    refine IsCocontinuousBilinear.of_iso ?_
      (T.isPrTensor.isCocontinuousBilinear_curriedTensor.precomp hLc hRc)
    refine NatIso.ofComponents
      (fun a => NatIso.ofComponents (fun b => Iso.refl _) fun {b b'} g => ?_)
      fun {a a'} f => ?_
    · change (L.obj a).1 ◁ (R.map g).f ≫ 𝟙 _ = 𝟙 _ ≫ ((L.map (𝟙 a)).f ⊗ₘ (R.map g).f)
      rw [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id, Center.id_f,
        id_tensorHom]
    · ext b
      change (L.map f).f ▷ (R.obj b).1 ≫ 𝟙 _ = 𝟙 _ ≫ ((L.map f).f ⊗ₘ (R.map (𝟙 b)).f)
      rw [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id, Center.id_f,
        tensorHom_id]

end OfPair

/-- A functor of two variables that carries pairs of braidings to the braiding carries pairs of
inverse braidings to the inverse braiding. -/
theorem isProdBraided_inv {C D E : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    [Category D] [MonoidalCategory D] [BraidedCategory D] [Category E] [MonoidalCategory E]
    [BraidedCategory E] {T : C × D ⥤ E} [T.Monoidal] (hT : TensorCat.IsProdBraided T) :
    @TensorCat.IsProdBraided C _ _ (reverseBraiding C) D _ _ (reverseBraiding D) E _ _
      (reverseBraiding E) T _ := by
  intro x x' y y'
  change μ T (x, y) (x', y') ≫ T.map (Prod.mkHom (β_ x' x).inv (β_ y' y).inv) =
    (β_ (T.obj (x', y')) (T.obj (x, y))).inv ≫ μ T (x', y') (x, y)
  rw [Iso.eq_inv_comp, ← Category.assoc, ← hT x' x y' y, Category.assoc, ← T.map_comp]
  have h : Prod.mkHom (β_ x' x).hom (β_ y' y).hom ≫ Prod.mkHom (β_ x' x).inv (β_ y' y).inv =
      𝟙 ((x', y') ⊗ (x, y)) :=
    Prod.ext (β_ x' x).hom_inv_id (β_ y' y).hom_inv_id
  rw [h, T.map_id, Category.comp_id]

/-- A product of braided tensor categories, with both braidings reversed. -/
@[reducible]
def productBop {X Y P : BrTensCat k} (π : BrTensCat.Product X Y P) :
    BrTensCat.Product X.bop Y.bop P.bop where
  functor := π.functor
  monoidal := π.monoidal
  isProdBraided x x' y y' := isProdBraided_inv π.isProdBraided x x' y y'
  isDeligneKellyProduct := π.isDeligneKellyProduct

namespace ProductExtension

/-- Objects isomorphic to objects that centralize each other centralize each other. -/
theorem centralize_of_iso {W : Type*} [Category W] [MonoidalCategory W] [BraidedCategory W]
    {z z' w w' : W} (i : z' ≅ z) (j : w' ≅ w)
    (h : (β_ z w).hom ≫ (β_ w z).hom = 𝟙 _) : (β_ z' w').hom ≫ (β_ w' z').hom = 𝟙 _ := by
  rw [← cancel_mono (i.hom ⊗ₘ j.hom), Category.id_comp, Category.assoc,
    ← BraidedCategory.braiding_naturality, ← BraidedCategory.braiding_naturality_assoc, h,
    Category.comp_id]

section Centralize

variable {X X' P Y Y' Q : BrTensCat k} (π : BrTensCat.Product X X' P)
  (ρ : BrTensCat.Product Y Y' Q) {T : TensCat k} {L : P.carrier ⥤ Center T.carrier}
  {R : Q.carrier ⥤ Center T.carrier}

/-- Two cocontinuous functors on products into a centre have centralizing images when they
have on pairs. -/
theorem centralize_of_pairs (hL : IsCocontinuousLinear k (L ⋙ Center.forget T.carrier))
    (hR : IsCocontinuousLinear k (R ⋙ Center.forget T.carrier))
    (h : ∀ x y, (β_ (L.obj (π.functor.obj x)) (R.obj (ρ.functor.obj y))).hom ≫
      (β_ (R.obj (ρ.functor.obj y)) (L.obj (π.functor.obj x))).hom = 𝟙 _)
    (p : P.carrier) (q : Q.carrier) :
    (β_ (L.obj p) (R.obj q)).hom ≫ (β_ (R.obj q) (L.obj p)).hom = 𝟙 _ := by
  have := T.isPrTensor.locallyPresentable
  let B : P.carrier ⥤ Q.carrier ⥤ T.carrier :=
    (L ⋙ Center.forget T.carrier) ⋙ curriedTensor T.carrier ⋙
      (Functor.whiskeringLeft _ _ _).obj (R ⋙ Center.forget T.carrier)
  have hB : IsCocontinuousBilinear k B :=
    T.isPrTensor.isCocontinuousBilinear_curriedTensor.precomp hL hR
  let d : B ⟶ B :=
    { app := fun p =>
        { app := fun q => ((β_ (L.obj p) (R.obj q)).hom ≫ (β_ (R.obj q) (L.obj p)).hom).f
          naturality := fun q q' g => congrArg Center.Hom.f
            (show L.obj p ◁ R.map g ≫ (β_ _ (R.obj q')).hom ≫ (β_ _ (L.obj p)).hom =
              ((β_ _ (R.obj q)).hom ≫ (β_ _ (L.obj p)).hom) ≫ L.obj p ◁ R.map g by
              rw [BraidedCategory.braiding_naturality_right_assoc,
                BraidedCategory.braiding_naturality_left, Category.assoc]) }
      naturality := fun p p' f => NatTrans.ext (funext fun q => congrArg Center.Hom.f
        (show L.map f ▷ R.obj q ≫ (β_ (L.obj p') _).hom ≫ (β_ (R.obj q) _).hom =
          ((β_ (L.obj p) _).hom ≫ (β_ (R.obj q) _).hom) ≫ L.map f ▷ R.obj q by
          rw [BraidedCategory.braiding_naturality_left_assoc,
            BraidedCategory.braiding_naturality_right, Category.assoc])) }
  have hd : d = 𝟙 B := (isCocontDense_brProduct π).natTrans_ext₂ (isCocontDense_brProduct ρ)
    hB hB fun x y => congrArg Center.Hom.f (h x y)
  exact Center.ext _ _ (congrArg (fun t => (t.app p).app q) hd)

end Centralize

section Pairing

variable {C D E : TensCat k} (B : TensCat.Product C D E)

attribute [local instance] pairCenterMonoidal

/-- The functor that pairs central objects of two tensor categories in their product. -/
noncomputable abbrev centerPairingOf : Center C.carrier × Center D.carrier ⥤ Center E.carrier :=
  pairCenter C.carrier D.carrier ⋙ centerImage (isCocontDense_tensProduct B)

/-- Pairing central objects is monoidal. -/
@[instance_reducible]
noncomputable def centerPairingOfMonoidal : (centerPairingOf B).Monoidal :=
  letI := centerImageMonoidal (isCocontDense_tensProduct B)
  inferInstanceAs (pairCenter C.carrier D.carrier ⋙
    centerImage (isCocontDense_tensProduct B)).Monoidal

attribute [local instance] centerPairingOfMonoidal

/-- The tensorator of the pairing is that of the product. -/
theorem centerPairingOf_μ (Z Z' : Center C.carrier × Center D.carrier) :
    (μ (centerPairingOf B) Z Z').f = μ B.functor (Z.1.1, Z.2.1) (Z'.1.1, Z'.2.1) := by
  change (μ B.functor _ _ ≫ B.functor.map (𝟙 _)) ≫ B.functor.map (𝟙 _) = _
  erw [B.functor.map_id, Category.comp_id, Category.comp_id]
  rfl

/-- The unit map of the pairing is that of the product. -/
theorem centerPairingOf_ε : (ε (centerPairingOf B)).f = ε B.functor := by
  change (ε B.functor ≫ B.functor.map (𝟙 _)) ≫ B.functor.map (𝟙 _) = _
  erw [B.functor.map_id, Category.comp_id, Category.comp_id]

/-- Pairing central objects is braided. -/
theorem isProdBraided_centerPairingOf : TensorCat.IsProdBraided (centerPairingOf B) := by
  intro z z' w w'
  let _ := centerImageBraided (isCocontDense_tensProduct B)
  exact TensorCat.comp_braided_braiding (pairCenter C.carrier D.carrier)
    (centerImage (isCocontDense_tensProduct B)) (isProdBraided_pairCenter C.carrier D.carrier)
    z z' w w'

end Pairing

section Product

variable {X X' XX Y Y' YY : BrTensCat k} (C : CentralAlg X Y) (C' : CentralAlg X' Y')
  {E : TensCat k} (B : TensCat.Product C.toTensCat C'.toTensCat E)

attribute [local instance] exchangeMonoidal pairBraiding centerPairingOfMonoidal

/-- The pairs of the values of two central functors, in the centre of the product. -/
noncomputable abbrev pairedCentral :
    (X.carrier × X'.carrier) × (Y.bop.carrier × Y'.bop.carrier) ⥤ Center E.carrier :=
  exchange X.carrier X'.carrier Y.bop.carrier Y'.bop.carrier ⋙
    C.functor.prod C'.functor ⋙ centerPairingOf B

/-- The paired central functors are braided. -/
theorem isProdBraided_pairedCentral : TensorCat.IsProdBraided (pairedCentral C C' B) :=
  isProdBraided_exchange C.functor C'.functor (centerPairingOf B) C.isProdBraided
    C'.isProdBraided (isProdBraided_centerPairingOf B)

/-- A product of tensor categories of two cocontinuous linear functors is cocontinuous
bilinear. -/
theorem isCocontinuousBilinear_slot {M M' : Type (u + 1)} [Category.{u} M] [Preadditive M]
    [Linear k M] [Category.{u} M'] [Preadditive M'] [Linear k M'] {F : M × M' ⥤ E.carrier}
    {U : M ⥤ C.carrier} {U' : M' ⥤ C'.carrier} (hU : IsCocontinuousLinear k U)
    (hU' : IsCocontinuousLinear k U') (e : U.prod U' ⋙ B.functor ≅ F) :
    IsCocontinuousBilinear k (Functor.curry.obj F) :=
  (B.isDeligneKellyProduct.isCocontinuousBilinear.precomp hU hU').of_iso
    (NatIso.ofComponents (fun m => NatIso.ofComponents (fun m' => e.app (m, m'))
        fun {a b} g => by
          change B.functor.map (Prod.mkHom (𝟙 (U.obj m)) (U'.map g)) ≫ e.hom.app (m, b) =
            e.hom.app (m, a) ≫ F.map (Prod.mkHom (𝟙 m) g)
          rw [← U.map_id m]
          exact e.hom.naturality (Prod.mkHom (𝟙 m) g))
      fun {a b} f => by
        ext m'
        change B.functor.map (Prod.mkHom (U.map f) (𝟙 (U'.obj m'))) ≫ e.hom.app (b, m') =
          e.hom.app (a, m') ≫ F.map (Prod.mkHom f (𝟙 m'))
        rw [← U'.map_id m']
        exact e.hom.naturality (Prod.mkHom f (𝟙 m')))

end Product

end ProductExtension

section Product

variable {X X' XX Y Y' YY : BrTensCat k} (PX : BrTensCat.Product X X' XX)
  (PY : BrTensCat.Product Y Y' YY) (C : CentralAlg X Y) (C' : CentralAlg X' Y')
  {E : TensCat k}

attribute [local instance] exchangeMonoidal pairBraiding centerPairingOfMonoidal

/-- Over any products of the sources, of the targets and of the tensor categories, two central
algebras have a product. -/
theorem exists_centralProduct (B : TensCat.Product C.toTensCat C'.toTensCat E) :
    ∃ Z : CentralAlg XX YY, Z.toTensCat = E ∧ Nonempty (CentralAlg.Product C C' PX PY Z) := by
  let Ψ := pairedCentral C C' B
  have hΨ : TensorCat.IsProdBraided Ψ := isProdBraided_pairedCentral C C' B
  let F : X.carrier × X'.carrier ⥤ Center E.carrier :=
    Prod.sectL _ (𝟙_ (Y.bop.carrier × Y'.bop.carrier)) ⋙ Ψ
  let G : Y.bop.carrier × Y'.bop.carrier ⥤ Center E.carrier :=
    Prod.sectR (𝟙_ (X.carrier × X'.carrier)) _ ⋙ Ψ
  obtain ⟨eL⟩ := nonempty_pairExtension PX F
    (fun x x' y y' => PrTensorLemmas.braided_sectL hΨ (x, y) (x', y'))
    (isCocontinuousBilinear_slot C C' B (PrTensorLemmas.isCocontinuousLinear_left_forget C)
      (PrTensorLemmas.isCocontinuousLinear_left_forget C')
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (by intros; exact (Category.comp_id _).trans (Category.id_comp _).symm)))
  obtain ⟨eR⟩ := nonempty_pairExtension (productBop PY) G
    (fun x x' y y' => PrTensorLemmas.braided_sectR hΨ (x, y) (x', y'))
    (isCocontinuousBilinear_slot C C' B (C.isCocontinuousBilinear.1 (𝟙_ X.carrier))
      (C'.isCocontinuousBilinear.1 (𝟙_ X'.carrier))
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (by intros; exact (Category.comp_id _).trans (Category.id_comp _).symm)))
  let L := eL.functor
  let _ : L.Braided := { toMonoidal := eL.monoidal, braided := eL.map_braiding }
  let R : YY.carrier ⥤ Center E.carrier := eR.functor
  let _ : R.Monoidal := eR.monoidal
  have hc := centralize_of_pairs PX PY (L := L) (R := R) eL.isCocontinuousLinear
    eR.isCocontinuousLinear fun x y => centralize_of_iso (eL.iso.app x) (eR.iso.app y)
      (PrTensorLemmas.centralize_sectL_sectR hΨ x y)
  let Z : CentralAlg XX YY := centralAlgOfPair E L R eR.map_braiding hc
    eL.isCocontinuousLinear eR.isCocontinuousLinear
  let θ : (productBop PY).functor ⋙ eR.functor ≅
      Prod.sectR (𝟙_ (X.carrier × X'.carrier)) _ ⋙ Ψ := eR.iso
  have := eL.isMonoidal_iso
  have : NatTrans.IsMonoidal θ.hom := eR.isMonoidal_iso
  let Γ := glueIso (Ψ := Ψ) (I := PX.functor) (J := (productBop PY).functor) eL.iso θ
  refine ⟨Z, rfl, ⟨{ toProduct := B
                     centralIso := fun p p' =>
                       (Center.forget _).mapIso (Γ.app ((p.1, p'.1), (p.2, p'.2)))
                     centralIso_naturality := ?_
                     centralIso_tensor := ?_
                     centralIso_unit := ?_
                     centralIso_halfBraiding := ?_ }⟩⟩
  · intro p q p' q' f f'
    exact congrArg Center.Hom.f
      (Γ.hom.naturality (Prod.mkHom (Prod.mkHom f.1 f'.1) (Prod.mkHom f.2 f'.2)))
  · intro p q p' q'
    have h := congrArg Center.Hom.f
      (glueIso_tensor (Ψ := Ψ) (I := PX.functor) (J := (productBop PY).functor) eL.iso θ hΨ
        ((p.1, p'.1), (p.2, p'.2)) ((q.1, q'.1), (q.2, q'.2)))
    have e : (μ Ψ ((p.1, p'.1), (p.2, p'.2)) ((q.1, q'.1), (q.2, q'.2))).f =
        μ B.functor ((C.functor.obj p).1, (C'.functor.obj p').1)
            ((C.functor.obj q).1, (C'.functor.obj q').1) ≫
          B.functor.map (Prod.mkHom (μ C.functor p q).f (μ C'.functor p' q').f) :=
      (congrArg Center.Hom.f (μ_exchange_comp C.functor C'.functor (centerPairingOf B) _ _)).trans
        (congrArg (· ≫ _) (centerPairingOf_μ B _ _))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e.symm).trans h)
  · have h := congrArg Center.Hom.f
      (glueIso_unit (Ψ := Ψ) (I := PX.functor) (J := (productBop PY).functor) eL.iso θ hΨ)
    have e : (ε Ψ).f = ε B.functor ≫
        B.functor.map (Prod.mkHom (ε C.functor).f (ε C'.functor).f) :=
      (congrArg Center.Hom.f (ε_exchange_comp C.functor C'.functor (centerPairingOf B))).trans
        (congrArg (· ≫ _) (centerPairingOf_ε B))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e.symm).trans h)
  · intro p p' c c'
    have h := (Γ.hom.app ((p.1, p'.1), (p.2, p'.2))).comm (B.functor.obj (c, c'))
    refine h.trans ((congrArg (· ≫ _) ((centerImageBraiding_β (isCocontDense_tensProduct B)
      ((pairCenter C.carrier C'.carrier).obj (C.functor.obj p, C'.functor.obj p')) (c, c')).trans
        (TensorCat.imageHalfBraiding_hom _ _ _))).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

end Product

end BraidedDualizability
