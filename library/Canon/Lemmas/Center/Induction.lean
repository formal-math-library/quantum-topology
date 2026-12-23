/-
Induction to the Drinfeld centre: the left adjoint of the forgetful functor on objects.
-/
import Canon.Lemmas.Center.HalfBraiding
import Canon.Lemmas.Center.LaxHalfBraiding

/-!
# Induction to the Drinfeld centre

Let `C` be a rigid linear monoidal category with a finite split semisimple family `X`
(`CenterInduction.IsSplitSemisimple`) and right duals `X' i` of the `X i`. For every object `V`
the object `⨁ᵢ X' i ⊗ V ⊗ X i` with the half-braiding `sigma` is an object
`CenterInduction.induction X' V h` of the Drinfeld centre `Center C`, and morphisms out of it in
the centre correspond to morphisms out of `V` in `C`:

`CenterInduction.inductionHomEquiv : (induction X' V h ⟶ Y) ≃ (V ⟶ Y.1)`.

So `induction` is the value on `V` of a left adjoint of the forgetful functor `Center C ⥤ C`.
No pivotal structure and no dimensions are involved.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple

universe v u w

namespace CenterInduction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Center

variable [Preadditive C] [MonoidalPreadditive C]
variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable (V : C) [HasBiproduct (summand X X' V)] (h : IsSplitSemisimple k X)

section Object

variable [RigidCategory C]

/-- The half-braiding on `⨁ᵢ X' i ⊗ V ⊗ X i`. -/
noncomputable def halfBraiding : HalfBraiding (indObj X X' V) where
  β U :=
    { hom := sigma X' V h U Uᘁ
      inv := tau X' V h (ᘁU) U
      hom_inv_id := sigma_tau X' V h (ᘁU) U Uᘁ
      inv_hom_id := tau_sigma X' V h (ᘁU) U Uᘁ }
  monoidal U W := by
    have key := sigma_natural X' V h (U ⊗ W) (U ⊗ W)ᘁ (U ⊗ W) (Wᘁ ⊗ Uᘁ) (𝟙 _)
    rw [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp,
      Category.comp_id] at key
    change sigma X' V h (U ⊗ W) (U ⊗ W)ᘁ = _
    rw [← key, sigma_tensor]
  naturality f := sigma_natural X' V h _ _ _ _ f

/-- The induction of `V` to the Drinfeld centre: the object `⨁ᵢ X' i ⊗ V ⊗ X i` with its
half-braiding. -/
noncomputable def induction : Center C :=
  ⟨indObj X X' V, halfBraiding X' V h⟩

/-- The half-braiding of the induction, computed with any right dual of `U`. -/
theorem induction_β_hom (U U' : C) [ExactPairing U U'] :
    ((induction X' V h).2.β U).hom = sigma X' V h U U' := by
  have key := sigma_natural X' V h U U' U Uᘁ (𝟙 _)
  rw [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp,
    Category.comp_id] at key
  exact key

end Object

section Adjunction

variable {V} {T : C} (b : HalfBraiding T)

/-- The component on `Z' ⊗ V ⊗ Z` of the morphism out of the induction that corresponds to
`Φ : V ⟶ T`: apply `Φ`, move `T` past `Z` with the half-braiding of `Y`, and evaluate. -/
def adjComp (Φ : V ⟶ T) (Z Z' : C) [ExactPairing Z Z'] : Z' ⊗ V ⊗ Z ⟶ T :=
  Z' ◁ (Φ ▷ Z ≫ (b.β Z).hom) ≫ (α_ Z' Z T).inv ≫ ε_ Z Z' ▷ T ≫ (λ_ T).hom

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The components `adjComp` are dinatural in `Z`. -/
theorem adjComp_dinatural (Φ : V ⟶ T) (Z Z' W W' : C) [ExactPairing Z Z'] [ExactPairing W W']
    (f : Z ⟶ W) :
    dmap V (rightMate Z Z' W W' f) (𝟙 Z) ≫ adjComp b Φ Z Z' =
      dmap V (𝟙 W') f ≫ adjComp b Φ W W' := by
  dsimp only [dmap, adjComp]
  calc
    _ = W' ◁ (Φ ▷ Z ≫ (b.β Z).hom) ⊗≫ (rightMate Z Z' W W' f ▷ Z ≫ ε_ Z Z') ▷ T ⊗≫ 𝟙 _ := by
      simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id]
      rw [← whisker_exchange_assoc]
      monoidal
    _ = W' ◁ (Φ ▷ Z ≫ (b.β Z).hom ≫ f ▷ T) ⊗≫ ε_ W W' ▷ T ⊗≫ 𝟙 _ := by
      rw [rightMate_evaluation]; monoidal
    _ = W' ◁ ((Φ ▷ Z ≫ T ◁ f) ≫ (b.β W).hom) ⊗≫ ε_ W W' ▷ T ⊗≫ 𝟙 _ := by
      rw [Category.assoc, HalfBraiding.naturality]
    _ = _ := by
      rw [← whisker_exchange]; monoidal

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Compatibility of `adjComp` with the half-braiding of `Y`. -/
theorem adjComp_whiskerRight_β (Φ : V ⟶ T) (U U' Z Z' : C) [ExactPairing U U']
    [ExactPairing Z Z'] :
    adjComp b Φ Z Z' ▷ U ≫ (b.β U).hom =
      pushR V U U' Z' Z U ≫ U ◁ adjComp b Φ (Z ⊗ U) (U' ⊗ Z') := by
  have hM : adjComp b Φ Z Z' ▷ U ≫ (b.β U).hom =
      𝟙 _ ⊗≫ Z' ◁ Φ ▷ Z ▷ U ⊗≫ Z' ◁ (b.β Z).hom ▷ U ⊗≫
        (ε_ Z Z' ▷ (T ⊗ U) ≫ 𝟙_ C ◁ (b.β U).hom) ⊗≫ 𝟙 _ := by
    dsimp only [adjComp]; monoidal
  calc
    _ = 𝟙 _ ⊗≫ (adjComp b Φ Z Z' ▷ U ≫ (b.β U).hom) ⊗≫
          (η_ U U' ▷ U ⊗≫ U ◁ ε_ U U') ▷ T ⊗≫ 𝟙 _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (adjComp b Φ Z Z' ▷ U ≫ (b.β U).hom) ≫ η_ U U' ▷ (U ⊗ T)) ⊗≫
          U ◁ ε_ U U' ▷ T ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ U U' ▷ ((Z' ⊗ V ⊗ Z) ⊗ U) ≫
          (U ⊗ U') ◁ (adjComp b Φ Z Z' ▷ U ≫ (b.β U).hom)) ⊗≫
          U ◁ ε_ U U' ▷ T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ η_ U U' ▷ ((Z' ⊗ V ⊗ Z) ⊗ U) ⊗≫ U ◁ U' ◁ Z' ◁ Φ ▷ Z ▷ U ⊗≫
          U ◁ U' ◁ Z' ◁ (b.β Z).hom ▷ U ⊗≫
          U ◁ U' ◁ (ε_ Z Z' ▷ (T ⊗ U) ≫ 𝟙_ C ◁ (b.β U).hom) ⊗≫
          U ◁ ε_ U U' ▷ T ⊗≫ 𝟙 _ := by
      rw [hM]; monoidal
    _ = 𝟙 _ ⊗≫ η_ U U' ▷ ((Z' ⊗ V ⊗ Z) ⊗ U) ⊗≫ U ◁ U' ◁ Z' ◁ Φ ▷ Z ▷ U ⊗≫
          U ◁ U' ◁ Z' ◁ (b.β Z).hom ▷ U ⊗≫
          U ◁ U' ◁ ((Z' ⊗ Z) ◁ (b.β U).hom ≫ ε_ Z Z' ▷ (U ⊗ T)) ⊗≫
          U ◁ ε_ U U' ▷ T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      dsimp only [adjComp, pushR]
      rw [HalfBraiding.monoidal, ExactPairing.tensor_evaluation]
      monoidal

variable (V) in
/-- The morphism `⨁ᵢ X' i ⊗ V ⊗ X i ⟶ T` that corresponds to `Φ : V ⟶ T`. -/
noncomputable def adjHom (Φ : V ⟶ T) : indObj X X' V ⟶ T :=
  ∑ i, prj X X' V i ≫ adjComp b Φ (X i) (X' i)

/-- The morphism `adjHom` restricted along a canonical morphism. -/
theorem iota_adjHom (Φ : V ⟶ T) (Z Z' : C) [ExactPairing Z Z'] :
    iota X' V h Z Z' ≫ adjHom X' V b Φ = adjComp b Φ Z Z' :=
  map_iota_desc X' V (𝟭 C) h (fun Z Z' _ => adjComp b Φ Z Z')
    (fun Z Z' W W' _ _ f => adjComp_dinatural b Φ Z Z' W W' f) Z Z'

/-- The morphism `adjHom` intertwines the half-braidings. -/
theorem adjHom_comm (Φ : V ⟶ T) (U U' : C) [ExactPairing U U'] :
    adjHom X' V b Φ ▷ U ≫ (b.β U).hom = sigma X' V h U U' ≫ U ◁ adjHom X' V b Φ := by
  apply indObj_whiskerRight_hom_ext X' V h
  intro i
  rw [← Category.assoc, ← comp_whiskerRight, iota_adjHom X' h b Φ (X i) (X' i),
    ← Category.assoc, iota_whiskerRight_sigma X' V h U U' (X i) (X' i), braidComp,
    Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    iota_adjHom X' h b Φ (X i ⊗ U) (U' ⊗ X' i),
    adjComp_whiskerRight_β b Φ U U' (X i) (X' i)]

variable (V) in
/-- The unit of the induction: the inclusion of `V ≅ 𝟙 ⊗ V ⊗ 𝟙` by the canonical morphism of
the unit object. -/
noncomputable def inductionUnit : V ⟶ indObj X X' V :=
  (λ_ V).inv ≫ 𝟙_ C ◁ (ρ_ V).inv ≫ iota X' V h (𝟙_ C) (𝟙_ C)

/-- The morphism that corresponds to `Φ` restricts to `Φ` along the unit. -/
theorem inductionUnit_adjHom (Φ : V ⟶ T) :
    inductionUnit X' V h ≫ adjHom X' V b Φ = Φ := by
  rw [inductionUnit, Category.assoc, Category.assoc, iota_adjHom X' h b Φ (𝟙_ C) (𝟙_ C)]
  dsimp only [adjComp]
  rw [HalfBraiding.β_unit_hom]
  have : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  rw [this]
  monoidal

omit [Fintype ι] in
/-- The canonical morphisms of `𝟙 ⊗ Z` and of `Z` correspond under the unitors. -/
theorem iota_leftUnitor (Z Z' : C) [ExactPairing Z Z'] :
    dmap V (ρ_ Z').hom (λ_ Z).hom ≫ iota X' V h Z Z' =
      iota X' V h (𝟙_ C ⊗ Z) (Z' ⊗ 𝟙_ C) := by
  have key := iota_dinatural X' V h (𝟙_ C ⊗ Z) (Z' ⊗ 𝟙_ C) Z Z' (λ_ Z).hom
  rw [rightMate_leftUnitor_hom] at key
  calc
    _ = dmap V (ρ_ Z').hom (𝟙 _) ≫ dmap V (𝟙 _) (λ_ Z).hom ≫ iota X' V h Z Z' := by
      rw [dmap_comp_assoc, Category.id_comp, Category.comp_id]
    _ = _ := by
      rw [← key, dmap_comp_assoc, Category.id_comp, Iso.hom_inv_id, dmap_id, Category.id_comp]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A zigzag identity used for the counit of the induction. -/
theorem zigzag_unit (V Z Z' : C) [ExactPairing Z Z'] :
    Z' ◁ (((λ_ V).inv ≫ 𝟙_ C ◁ (ρ_ V).inv) ▷ Z ≫ pushR V Z Z' (𝟙_ C) (𝟙_ C) Z ≫
        Z ◁ dmap V (ρ_ Z').hom (λ_ Z).hom) ≫
      (α_ Z' Z (Z' ⊗ V ⊗ Z)).inv ≫ ε_ Z Z' ▷ (Z' ⊗ V ⊗ Z) ≫ (λ_ (Z' ⊗ V ⊗ Z)).hom = 𝟙 _ := by
  dsimp only [dmap, pushR]
  calc
    _ = 𝟙 _ ⊗≫ (Z' ◁ η_ Z Z' ⊗≫ ε_ Z Z' ▷ Z') ▷ (V ⊗ Z) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- A morphism out of `⨁ᵢ X' i ⊗ V ⊗ X i` which intertwines the half-braidings is recovered
from its restriction along the unit. -/
theorem adjHom_inductionUnit (Ψ : indObj X X' V ⟶ T)
    (hΨ : ∀ i, Ψ ▷ X i ≫ (b.β (X i)).hom = sigma X' V h (X i) (X' i) ≫ X i ◁ Ψ) :
    adjHom X' V b (inductionUnit X' V h ≫ Ψ) = Ψ := by
  apply map_indObj_hom_ext X' V (𝟭 C)
  intro i
  change inj X X' V i ≫ _ = inj X X' V i ≫ _
  rw [← iota_family X' V h i, iota_adjHom X' h b _ (X i) (X' i)]
  have h1 : (inductionUnit X' V h ≫ Ψ) ▷ X i ≫ (b.β (X i)).hom =
      (((λ_ V).inv ≫ 𝟙_ C ◁ (ρ_ V).inv) ▷ X i ≫ pushR V (X i) (X' i) (𝟙_ C) (𝟙_ C) (X i) ≫
        X i ◁ dmap V (ρ_ (X' i)).hom (λ_ (X i)).hom) ≫
        X i ◁ (iota X' V h (X i) (X' i) ≫ Ψ) := by
    rw [comp_whiskerRight, Category.assoc, hΨ i, inductionUnit, ← Category.assoc (λ_ V).inv,
      comp_whiskerRight, Category.assoc, ← Category.assoc (iota X' V h (𝟙_ C) (𝟙_ C) ▷ X i),
      iota_whiskerRight_sigma X' V h (X i) (X' i) (𝟙_ C) (𝟙_ C), braidComp,
      ← iota_leftUnitor X' h (X i) (X' i)]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  dsimp only [adjComp]
  rw [h1]
  calc
    _ = (X' i ◁ (((λ_ V).inv ≫ 𝟙_ C ◁ (ρ_ V).inv) ▷ X i ≫
          pushR V (X i) (X' i) (𝟙_ C) (𝟙_ C) (X i) ≫
            X i ◁ dmap V (ρ_ (X' i)).hom (λ_ (X i)).hom) ≫
          (α_ (X' i) (X i) (X' i ⊗ V ⊗ X i)).inv) ≫
          (ε_ (X i) (X' i) ▷ (X' i ⊗ V ⊗ X i) ≫ 𝟙_ C ◁ (iota X' V h (X i) (X' i) ≫ Ψ)) ≫
          (λ_ T).hom := by
      rw [← whisker_exchange]
      simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp,
        associator_inv_naturality_right_assoc]
    _ = (X' i ◁ (((λ_ V).inv ≫ 𝟙_ C ◁ (ρ_ V).inv) ▷ X i ≫
          pushR V (X i) (X' i) (𝟙_ C) (𝟙_ C) (X i) ≫
            X i ◁ dmap V (ρ_ (X' i)).hom (λ_ (X i)).hom) ≫
          (α_ (X' i) (X i) (X' i ⊗ V ⊗ X i)).inv ≫ ε_ (X i) (X' i) ▷ (X' i ⊗ V ⊗ X i) ≫
          (λ_ (X' i ⊗ V ⊗ X i)).hom) ≫ iota X' V h (X i) (X' i) ≫ Ψ := by
      simp only [Category.assoc, leftUnitor_naturality]
    _ = _ := by
      rw [zigzag_unit, Category.id_comp]

omit [Fintype ι] [HasBiproduct (summand X X' V)] in
/-- The components `adjComp` are additive in the morphism. -/
theorem adjComp_add (Φ₁ Φ₂ : V ⟶ T) (Z Z' : C) [ExactPairing Z Z'] :
    adjComp b (Φ₁ + Φ₂) Z Z' = adjComp b Φ₁ Z Z' + adjComp b Φ₂ Z Z' := by
  simp [adjComp]

omit [Fintype ι] [HasBiproduct (summand X X' V)] in
/-- The components `adjComp` commute with scalars. -/
theorem adjComp_smul (c : k) (Φ : V ⟶ T) (Z Z' : C) [ExactPairing Z Z'] :
    adjComp b (c • Φ) Z Z' = c • adjComp b Φ Z Z' := by
  simp [adjComp]

/-- `adjHom` is additive. -/
theorem adjHom_add (Φ₁ Φ₂ : V ⟶ T) :
    adjHom (X := X) X' V b (Φ₁ + Φ₂) = adjHom X' V b Φ₁ + adjHom X' V b Φ₂ := by
  rw [adjHom, adjHom, adjHom, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [adjComp_add, Preadditive.comp_add]

/-- `adjHom` commutes with scalars. -/
theorem adjHom_smul (c : k) (Φ : V ⟶ T) :
    adjHom (X := X) X' V b (c • Φ) = c • adjHom X' V b Φ := by
  rw [adjHom, adjHom, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [adjComp_smul, Linear.comp_smul]

section Equiv

variable [RigidCategory C] (Y : Center C)

/-- The morphism of the centre out of the induction of `V` that corresponds to
`Φ : V ⟶ Y.1`. -/
noncomputable def inductionDesc (Φ : V ⟶ Y.1) : induction X' V h ⟶ Y where
  f := adjHom X' V Y.2 Φ
  comm U := adjHom_comm X' h Y.2 Φ U Uᘁ

/-- **Induction is left adjoint to the forgetful functor.** Morphisms in the Drinfeld centre
from the induction of `V` to `Y` correspond to morphisms `V ⟶ Y.1` in `C`, by restriction along
the unit. -/
noncomputable def inductionHomEquiv : (induction X' V h ⟶ Y) ≃ (V ⟶ Y.1) where
  toFun Ψ := inductionUnit X' V h ≫ Ψ.f
  invFun Φ := inductionDesc X' h Y Φ
  left_inv Ψ := by
    apply Center.ext
    refine adjHom_inductionUnit X' h Y.2 Ψ.f fun i => ?_
    have := Ψ.comm (X i)
    rwa [induction_β_hom X' V h (X i) (X' i)] at this
  right_inv Φ := inductionUnit_adjHom X' h Y.2 Φ

/-- The correspondence is natural in the object of the centre. -/
theorem inductionHomEquiv_comp {Y₁ Y₂ : Center C} (Ψ : induction X' V h ⟶ Y₁) (g : Y₁ ⟶ Y₂) :
    inductionHomEquiv X' h Y₂ (Ψ ≫ g) = inductionHomEquiv X' h Y₁ Ψ ≫ g.f :=
  (Category.assoc _ _ _).symm

/-- The underlying morphism of `inductionDesc`. -/
theorem inductionDesc_f (Φ : V ⟶ Y.1) :
    (inductionDesc X' h Y Φ).f = adjHom X' V Y.2 Φ :=
  rfl

end Equiv

end Adjunction

end Center

end CenterInduction
