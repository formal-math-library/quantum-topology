/-
Braided tensor categories as products with vector spaces.
-/
import Canon.BraidedDualizability.Product
import Canon.Lemmas.BraidedDualizability.ProductSwap
import Canon.Lemmas.PrTensor.CenterAction
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.PrTensor.UnitFunctor
import Canon.Lemmas.PrTensor.VectProduct

/-!
# Unit products

* `BraidedDualizability.isDeligneKellyProduct_flip`: the two variables may be exchanged.
* `BraidedDualizability.exists_brLeftUnitProduct`, `exists_brRightUnitProduct`: a braided
  tensor category is its product with vector spaces, by unit constraints.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal PrTensor

universe u

/-- The two variables of a Deligne–Kelly product may be exchanged. -/
theorem isDeligneKellyProduct_flip {k : Type u} [Field k]
    {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
    {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
    {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
    {T : M ⥤ N ⥤ P} (h : IsDeligneKellyProduct k T) : IsDeligneKellyProduct k T.flip where
  isLocallyPresentable := h.isLocallyPresentable
  isCocontinuousBilinear := h.isCocontinuousBilinear.symm
  isEquivalence L _ _ _ _ := by
    have := h.isEquivalence L
    let Φ := postcompBilinear k L T h.isCocontinuousBilinear
    refine { faithful := ⟨fun {G G'} α β hαβ => ?_⟩, full := ⟨fun {G G'} θ => ?_⟩,
             essSurj := ⟨fun F => ?_⟩ }
    · refine Φ.map_injective (InducedCategory.hom_ext ?_)
      ext m n
      exact congrArg (fun τ => (τ.hom.app n).app m) hαβ
    · let θ' : Φ.obj G ⟶ Φ.obj G' := ObjectProperty.homMk ((flipFunctor N M L).map θ.hom)
      refine ⟨Φ.preimage θ', InducedCategory.hom_ext ?_⟩
      ext n m
      exact congrArg (fun τ => (τ.hom.app m).app n) (Φ.map_preimage θ')
    · let F' : (cocontinuousBilinear k M N L).FullSubcategory :=
        ⟨F.obj.flip, F.property.symm⟩
      exact ⟨Φ.objPreimage F', ⟨ObjectProperty.isoMk _ ((flipFunctor M N L).mapIso
        ((cocontinuousBilinear k M N L).ι.mapIso (Φ.objObjPreimageIso F')))⟩⟩

section Action

universe v₁ v₂ u₁ u₂

variable {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M] {V : Type u₂} [Category.{v₂} V]
  [MonoidalCategory V]

attribute [local instance] PrTensorLemmas.actCenterMonoidal

/-- Crossing a retraction onto the unit object past an object and multiplying is applying the
retraction twice. -/
theorem unit_crossing {c c' z y : M} (b : z ⊗ c' ⟶ c' ⊗ z) (w : z ⟶ 𝟙_ M) (m : z ⊗ z ⟶ y)
    (r : y ⟶ z) (hb : b ≫ c' ◁ w = w ▷ c' ≫ (λ_ c').hom ≫ (ρ_ c').inv)
    (hm : m ≫ r ≫ w = (w ⊗ₘ w) ≫ (λ_ (𝟙_ M)).hom) :
    ((α_ c z (c' ⊗ z)).hom ≫ c ◁ (α_ z c' z).inv ≫ c ◁ b ▷ z ≫ c ◁ (α_ c' z z).hom ≫
        (α_ c c' (z ⊗ z)).inv) ≫
        (c ⊗ c') ◁ m ≫ (c ⊗ c') ◁ r ≫ (c ⊗ c') ◁ w ≫ (ρ_ (c ⊗ c')).hom =
      (c ◁ w ≫ (ρ_ c).hom) ⊗ₘ (c' ◁ w ≫ (ρ_ c').hom) := by
  have h : (c ⊗ c') ◁ m ≫ (c ⊗ c') ◁ r ≫ (c ⊗ c') ◁ w ≫ (ρ_ (c ⊗ c')).hom =
      (c ⊗ c') ◁ ((w ⊗ₘ w) ≫ (λ_ (𝟙_ M)).hom) ≫ (ρ_ (c ⊗ c')).hom := by
    rw [← hm]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h, tensorHom_def w w]
  calc
    _ = 𝟙 _ ⊗≫ c ◁ (b ≫ c' ◁ w) ▷ z ⊗≫ c ◁ c' ◁ w ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [hb, tensorHom_def]
      monoidal

/-- A split morphism out of the unit object, applied on the right, is cancelled. -/
theorem unit_counit {z : M} (e : 𝟙_ M ⟶ z) (w : z ⟶ 𝟙_ M) (h : e ≫ w = 𝟙 _) :
    ((λ_ (𝟙_ M)).inv ≫ (𝟙 (𝟙_ M) ⊗ₘ e)) ≫ 𝟙_ M ◁ w ≫ (ρ_ (𝟙_ M)).hom = 𝟙 _ := by
  rw [id_tensorHom, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h]
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, ← unitors_equal, Iso.inv_hom_id]

open Functor.OplaxMonoidal in
/-- The action of a monoidal category `V` through a monoidal functor to the centre is a right
unit constraint at the unit of `V`. -/
theorem isRightUnitProduct_act (R : V ⥤ Center M) [R.Monoidal] :
    IsRightUnitProduct ((𝟭 M).prod R ⋙ PrTensorLemmas.actCenter M) := by
  refine ⟨fun c => whiskerLeftIso c ((Center.forget M).mapIso (Functor.Monoidal.εIso R).symm) ≪≫
    ρ_ c, fun {c c'} f => ?_, fun c c' => ?_, ?_⟩
  · change (f ⊗ₘ (R.map (𝟙 (𝟙_ V))).f) ≫ c' ◁ (η R).f ≫ (ρ_ c').hom =
      (c ◁ (η R).f ≫ (ρ_ c).hom) ≫ f
    rw [R.map_id, Center.id_f, tensorHom_id]
    refine ((whisker_exchange_assoc f (η R).f (ρ_ c').hom).symm).trans ?_
    exact (congrArg (c ◁ (η R).f ≫ ·) (rightUnitor_naturality f)).trans (Category.assoc _ _ _).symm
  · rw [Functor.LaxMonoidal.comp_μ, PrTensorLemmas.actCenter_μ]
    have hunit : μ R (𝟙_ V) (𝟙_ V) ≫ R.map (λ_ (𝟙_ V)).hom ≫ η R =
        (η R ⊗ₘ η R) ≫ (λ_ (𝟙_ (Center M))).hom := by
      rw [Functor.Monoidal.map_leftUnitor, Category.assoc, Category.assoc,
        Functor.Monoidal.μ_δ_assoc, ← leftUnitor_naturality, tensorHom_def, Category.assoc]
    have hb : ((R.obj (𝟙_ V)).2.β c').hom ≫ c' ◁ (η R).f =
        (η R).f ▷ c' ≫ (λ_ c').hom ≫ (ρ_ c').inv :=
      ((η R).comm c').symm.trans (congrArg ((η R).f ▷ c' ≫ ·) rfl)
    change (PrTensorLemmas.actCenterμ c (R.obj (𝟙_ V)) c' (R.obj (𝟙_ V)) ≫
        (𝟙 (c ⊗ c') ⊗ₘ (μ R (𝟙_ V) (𝟙_ V)).f)) ≫
        (𝟙 (c ⊗ c') ⊗ₘ (R.map (λ_ (𝟙_ V)).hom).f) ≫ (c ⊗ c') ◁ (η R).f ≫ (ρ_ (c ⊗ c')).hom =
      (c ◁ (η R).f ≫ (ρ_ c).hom) ⊗ₘ (c' ◁ (η R).f ≫ (ρ_ c').hom)
    have hm : (μ R (𝟙_ V) (𝟙_ V)).f ≫ (R.map (λ_ (𝟙_ V)).hom).f ≫ (η R).f =
        ((η R).f ⊗ₘ (η R).f) ≫ (λ_ (𝟙_ M)).hom := congrArg Center.Hom.f hunit
    refine Eq.trans ?_ (@unit_crossing M _ _ c c' (R.obj (𝟙_ V)).1
      (R.obj (𝟙_ V ⊗ 𝟙_ V)).1
      ((R.obj (𝟙_ V)).2.β c').hom (η R).f (μ R (𝟙_ V) (𝟙_ V)).f
      (R.map (λ_ (𝟙_ V)).hom).f hb hm)
    rw [id_tensorHom]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (congrArg (· ≫ _) (id_tensorHom _ _)))
  · rw [Functor.LaxMonoidal.comp_ε, PrTensorLemmas.actCenter_ε]
    change ((λ_ (𝟙_ M)).inv ≫ (𝟙 (𝟙_ M) ⊗ₘ (ε R).f)) ≫ 𝟙_ M ◁ (η R).f ≫ (ρ_ (𝟙_ M)).hom = 𝟙 _
    exact unit_counit _ _ (congrArg Center.Hom.f (Functor.Monoidal.ε_η R))

variable [BraidedCategory M]

open Functor.OplaxMonoidal in
/-- The action of a monoidal category `V` on a braided category through a monoidal functor is a
left unit constraint at the unit of `V`. -/
theorem isLeftUnitProduct_prod_tensor (F : V ⥤ M) [F.Monoidal] :
    IsLeftUnitProduct (F.prod (𝟭 M) ⋙ tensor M) := by
  refine ⟨fun x => whiskerRightIso (Functor.Monoidal.εIso F).symm x ≪≫ λ_ x,
    fun {x y} f => ?_, fun x y => ?_, ?_⟩
  · change (F.map (𝟙 (𝟙_ V)) ⊗ₘ f) ≫ η F ▷ y ≫ (λ_ y).hom = (η F ▷ x ≫ (λ_ x).hom) ≫ f
    rw [F.map_id, id_tensorHom, whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]
  · have hunit : μ F (𝟙_ V) (𝟙_ V) ≫ F.map (λ_ (𝟙_ V)).hom ≫ η F =
        (η F ⊗ₘ η F) ≫ (λ_ (𝟙_ M)).hom := by
      rw [Functor.Monoidal.map_leftUnitor, Category.assoc, Category.assoc,
        Functor.Monoidal.μ_δ_assoc, ← leftUnitor_naturality, tensorHom_def, Category.assoc]
    rw [Functor.LaxMonoidal.comp_μ]
    change (tensorμ (F.obj (𝟙_ V)) x (F.obj (𝟙_ V)) y ≫ (μ F (𝟙_ V) (𝟙_ V) ⊗ₘ 𝟙 (x ⊗ y))) ≫
        (F.map (λ_ (𝟙_ V)).hom ⊗ₘ 𝟙 (x ⊗ y)) ≫ η F ▷ (x ⊗ y) ≫ (λ_ (x ⊗ y)).hom =
      (η F ▷ x ≫ (λ_ x).hom) ⊗ₘ (η F ▷ y ≫ (λ_ y).hom)
    simp only [tensorHom_id, Category.assoc, ← comp_whiskerRight_assoc]
    rw [hunit, comp_whiskerRight_assoc, ← tensorHom_id (η F ⊗ₘ η F),
      ← id_tensorHom_id x y, ← tensorμ_natural_assoc]
    simp only [tensorHom_id, MonoidalCategory.tensorμ, braiding_tensorUnit_right,
      ← tensorHom_comp_tensorHom]
    monoidal
  · rw [Functor.LaxMonoidal.comp_ε]
    change ((λ_ (𝟙_ M)).inv ≫ (ε F ⊗ₘ 𝟙 (𝟙_ M))) ≫ η F ▷ 𝟙_ M ≫ (λ_ (𝟙_ M)).hom = 𝟙 _
    rw [tensorHom_id, Category.assoc, ← comp_whiskerRight_assoc, Functor.Monoidal.ε_η]
    simp

end Action

variable {k : Type u} [Field k]

attribute [local instance] PrTensorLemmas.actCenterMonoidal TensorCat.monoidalProdSwap

/-- A braided tensor category is its product with vector spaces on the left, by a unit
constraint. -/
theorem exists_brLeftUnitProduct (A : BrTensCat k) :
    ∃ U : BrTensCat.Product (BrTensCat.vect k) A A, IsLeftUnitProduct U.functor := by
  have h := A.isPrTensor
  obtain ⟨κ, hκ, h'⟩ := IsLocallyPresentable.exists_cardinal (C := A.carrier)
    (self := h.locallyPresentable)
  have : HasCoproducts.{u} A.carrier := fun J => inferInstance
  have := h.monoidalPreadditiveB
  have := h.monoidalLinear
  have := h.preservesColimits_tensorRight
  have := h.locallyPresentable
  let F := PrTensorLemmas.unitFunctor k A.carrier
  let T := PrTensorLemmas.unitTensor k A.carrier
  obtain ⟨hl, hr⟩ := h.isCocontinuousBilinear_curriedTensor
  have hF : IsCocontinuousLinear k F := ⟨inferInstance, inferInstance, inferInstance⟩
  have hT : IsCocontinuousBilinear k (Functor.curry.obj T) := by
    refine ⟨fun V => ?_, fun x => ?_⟩
    · let e : (curriedTensor A.carrier).obj (F.obj V) ≅ (Functor.curry.obj T).obj V :=
        NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
          change F.obj V ◁ f ≫ 𝟙 _ = 𝟙 _ ≫ (F.map (𝟙 V) ⊗ₘ f)
          simp
      exact PrTensor.IsCocontinuousLinear.of_iso e (hl (F.obj V))
    · let e : F ⋙ (curriedTensor A.carrier).flip.obj x ≅ (Functor.curry.obj T).flip.obj x :=
        NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
          change F.map f ▷ x ≫ 𝟙 _ = 𝟙 _ ≫ (F.map f ⊗ₘ 𝟙 x)
          simp
      exact PrTensor.IsCocontinuousLinear.of_iso e (hF.comp k (hr x))
  exact ⟨{ functor := T
           monoidal := (inferInstance : (PrTensorLemmas.unitTensor k A.carrier).Monoidal)
           isProdBraided := PrTensorLemmas.isProdBraided_unitTensor k A.carrier
           isDeligneKellyProduct := PrTensorLemmas.isDeligneKellyProduct_of_unit k _ hT
             (PrTensorLemmas.unitTensorUnitIso k A.carrier) },
    isLeftUnitProduct_prod_tensor F⟩

/-- A braided tensor category is its product with vector spaces on the right, by a unit
constraint. -/
theorem exists_brRightUnitProduct (A : BrTensCat k) :
    ∃ U : BrTensCat.Product A (BrTensCat.vect k) A, IsRightUnitProduct U.functor := by
  obtain ⟨U, hU⟩ := exists_brLeftUnitProduct A
  exact ⟨{ functor :=
            CategoryTheory.Prod.swap A.carrier (BrTensCat.vect k).carrier ⋙ U.functor
           monoidal := inferInstance
           isProdBraided := fun X X' Y Y' => by
             rw [swap_comp_μ, swap_comp_μ]
             exact U.isProdBraided Y Y' X X'
           isDeligneKellyProduct := isDeligneKellyProduct_flip U.isDeligneKellyProduct },
    isRightUnitProduct_swap hU⟩

end BraidedDualizability
