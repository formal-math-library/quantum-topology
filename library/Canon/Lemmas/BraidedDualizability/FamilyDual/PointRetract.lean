/-
The vector spaces as a retract of families of vector spaces, by a point of the index set.
-/
import Canon.Lemmas.BraidedDualizability.FamilyDual.CentralComposite
import Canon.Lemmas.BraidedDualizability.FamilyDual.Regular
import Canon.Lemmas.PrTensor.RegularFunctorLaws
import Canon.Lemmas.PrTensor.Tensor
import Canon.PrTensor.RegularAlgebra

/-!
# The retraction given by a point

* `FamilyDual.nonempty_pointRetract`: for a point `i` of an index set, the vector spaces at `i`,
  as central algebras from the vector spaces to the families and back, have the regular central
  algebra of the vector spaces as a composite.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor PrTensorLemmas

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction

universe u

attribute [local instance] famPreadditive famLinear
attribute [local instance] endofunctorMonoidalCategory PrTensor.sectLMonoidal
  PrTensor.sectRMonoidal CentralAlg.leftAction CentralAlg.rightAction

variable {k : Type u} [Field k] {I : Type u}

variable (k) in
/-- The tensor product of the values at the point, of two families on a point. -/
abbrev pairVect : Fam k PUnit.{u + 1} × Fam k PUnit.{u + 1} ⥤ ModuleCat.{u} k :=
  pairAt PUnit.unit PUnit.unit

/-- The tensor product of the values at the point is cocontinuous bilinear. -/
theorem isCocontinuousBilinear_pairAt :
    IsCocontinuousBilinear k
      (Functor.curry.obj (pairVect k)) :=
  ⟨fun x => (isCocontinuousLinear_comp_tensorLeft (isCocontinuousLinear_eval PUnit.unit)
      (x PUnit.unit)).of_iso (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm),
    fun y => (isCocontinuousLinear_comp_tensorRight (isCocontinuousLinear_eval PUnit.unit)
      (y PUnit.unit)).of_iso (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm)⟩

variable (k) (i : I)

/-- The index map of the point. -/
abbrev pointIndex : PUnit.{u + 1} → I := fun _ => i

/-- The vector spaces at a point, from the vector spaces to the families and back, with values
multiplied in the vector spaces: balanced over the families. -/
noncomputable def pointBalanced :
    letI : MonoidalRightAction (Fam k I) (Fam k PUnit.{u + 1}) :=
      (famAlgLeft (k := k) (pointIndex i)).rightAction
    letI : MonoidalLeftAction (Fam k I) (Fam k PUnit.{u + 1}) :=
      (famAlgRight (k := k) (pointIndex i)).leftAction
    TensorCat.BalancedFunctor k (Fam k I) (Fam k PUnit.{u + 1}) (Fam k PUnit.{u + 1})
      (ModuleCat.{u} k) :=
  letI : MonoidalRightAction (Fam k I) (Fam k PUnit.{u + 1}) :=
    (famAlgLeft (k := k) (pointIndex i)).rightAction
  letI : MonoidalLeftAction (Fam k I) (Fam k PUnit.{u + 1}) :=
    (famAlgRight (k := k) (pointIndex i)).leftAction
  letI := (famAlg (k := k) (id : PUnit.{u + 1} → PUnit.{u + 1}) (pointIndex i)).rightAction
  letI := (famAlg (k := k) (pointIndex i) (id : PUnit.{u + 1} → PUnit.{u + 1})).leftAction
  let B := compositeBalanced (k := k) (S₁ := PUnit.{u + 1}) (S₂ := PUnit.{u + 1})
    (J := PUnit.{u + 1}) id
    (pointIndex i) (pointIndex i) id id id fun _ => rfl
  { functor := Functor.curry.obj (pairVect.{u} k)
    isRightExactBilinear := (isCocontinuousBilinear_pairAt.{u} (k := k)).isRightExactBilinear
    balancing := fun c w d => move (c PUnit.unit) (d PUnit.unit) (Iso.refl (w i))
    balancing_naturality := fun φ χ ψ => congrFun (B.balancing_naturality φ χ ψ) PUnit.unit
    pentagon := fun c w w' d => congrFun (B.pentagon c w w' d) PUnit.unit
    triangle := fun c d => congrFun (B.triangle c d) PUnit.unit }

/-- It is universal. -/
theorem isRelativeDeligneKellyProduct_pointBalanced :
    letI : MonoidalRightAction (Fam k I) (Fam k PUnit.{u + 1}) :=
      (famAlgLeft (k := k) (pointIndex i)).rightAction
    letI : MonoidalLeftAction (Fam k I) (Fam k PUnit.{u + 1}) :=
      (famAlgRight (k := k) (pointIndex i)).leftAction
    IsRelativeDeligneKellyProduct k (pointBalanced k i) := by
  let : MonoidalRightAction (Fam k I) (Fam k PUnit.{u + 1}) :=
    (famAlgLeft (k := k) (pointIndex i)).rightAction
  let : MonoidalLeftAction (Fam k I) (Fam k PUnit.{u + 1}) :=
    (famAlgRight (k := k) (pointIndex i)).leftAction
  have hi : Function.Injective (pointIndex i : PUnit.{u + 1} → I) := fun _ _ _ => rfl
  have hcounit := isIso_pullbackExtendAdj_counit (k := k) hi
  have hS : IsCocontinuousLinear k (unitEquivalence k).functor :=
    isCocontinuousLinear_of_eval fun _ => (isCocontinuousLinear_id k).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm)
  let β : eval (k := k) PUnit.unit ≅
      (pointBalanced k i).functor.flip.obj (𝟙_ (Fam k PUnit.{u + 1})) :=
    NatIso.ofComponents (fun x => (ρ_ (x PUnit.unit)).symm) fun {x y} φ => by
      change φ PUnit.unit ≫ (ρ_ _).inv =
        (ρ_ _).inv ≫ (φ PUnit.unit ⊗ₘ 𝟙 (𝟙_ (ModuleCat.{u} k)))
      rw [tensorHom_id, rightUnitor_inv_naturality]
  let ρ : pullback (k := k) (pointIndex i) ≅
      (MonoidalLeftAction.curriedAction (Fam k I) (Fam k PUnit.{u + 1})).flip.obj
        (𝟙_ (Fam k PUnit.{u + 1})) :=
    NatIso.ofComponents (fun w => isoMk fun r => (ρ_ _ ≪≫ ρ_ (w i)).symm) fun {w z} χ =>
      funext fun r => by
        change χ i ≫ (ρ_ (z i)).inv ≫ (ρ_ _).inv =
          ((ρ_ (w i)).inv ≫ (ρ_ _).inv) ≫ (χ i ⊗ₘ 𝟙 (𝟙_ (ModuleCat.{u} k))) ▷ 𝟙_ _
        rw [tensorHom_id, Category.assoc, ← rightUnitor_inv_naturality,
          rightUnitor_inv_naturality_assoc]
  let adjS := (unitEquivalence k).symm.toAdjunction.ofNatIsoLeft β
  let adjL := (pullbackExtendAdj (k := k) (pointIndex i)).ofNatIsoLeft ρ
  have : IsIso adjS.counit := inferInstance
  have : (extend (k := k) (pointIndex i)).Full :=
    (pullbackExtendAdj (k := k) (pointIndex i)).fullyFaithfulROfIsIsoCounit.full
  have : (extend (k := k) (pointIndex i)).Faithful :=
    (pullbackExtendAdj (k := k) (pointIndex i)).fullyFaithfulROfIsIsoCounit.faithful
  have : IsIso adjL.counit := inferInstance
  refine isRelativeDeligneKellyProduct_of_adjoints (pointBalanced k i)
    (isPrTensor_moduleCat k).locallyPresentable isCocontinuousBilinear_pairAt
    (𝟙_ (Fam k PUnit.{u + 1})) hS adjS adjL fun x y => ?_
  have : (eval (k := k) (PUnit.unit : PUnit.{u + 1})).IsEquivalence :=
    inferInstanceAs (unitEquivalence k).symm.functor.IsEquivalence
  have := Functor.isEquivalence_of_iso β
  have hu : IsIso adjS.unit := inferInstance
  rw [Adjunction.homEquiv_unit]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (NatIso.isIso_app_of_isIso adjS.unit _)
    (@Functor.map_isIso _ _ _ _ _ _ _ _ (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
      (@Functor.map_isIso _ _ _ _ _ _ _ _ (NatIso.isIso_app_of_isIso adjL.counit y))))

/-- The tensor product of the values at the point, as a functor of two variables, on pairs. -/
theorem uncurry_pairAt_map {p q : Fam k PUnit.{u + 1} × Fam k PUnit.{u + 1}} (φ : p ⟶ q) :
    (Functor.uncurry.obj (Functor.curry.obj (pairVect k))).map φ =
      (pairVect k).map φ :=
  congrFun (uncurry_curry_map (k := k) id id φ) PUnit.unit

/-- The tensor product of the values at the point is monoidal as a functor of two variables. -/
@[instance_reducible]
noncomputable def pairAtCurryMonoidal :
    (Functor.uncurry.obj (Functor.curry.obj
      (pairVect k))).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso (pairVect k)
      μIso := fun p q => Functor.Monoidal.μIso (pairVect k) p q
      μIso_hom_natural_left := fun φ r => by
        rw [uncurry_pairAt_map, uncurry_pairAt_map]
        exact μ_natural_left (pairVect k) φ r
      μIso_hom_natural_right := fun r φ => by
        rw [uncurry_pairAt_map, uncurry_pairAt_map]
        exact μ_natural_right (pairVect k) r φ
      associativity := fun p q r => by
        rw [uncurry_pairAt_map]
        exact associativity (pairVect k) p q r
      left_unitality := fun p => by
        rw [uncurry_pairAt_map]
        exact left_unitality (pairVect k) p
      right_unitality := fun p => by
        rw [uncurry_pairAt_map]
        exact right_unitality (pairVect k) p }

/-- `(a ⊗ 𝟙) ⊗ (𝟙 ⊗ b) ≅ a ⊗ b`, naturally. -/
noncomputable def pointCentralIso :
    (((famAlgLeft (k := k) (pointIndex i)).left ⋙ Center.forget (Fam k PUnit.{u + 1})).prod
      ((famAlgRight (k := k) (pointIndex i)).right ⋙ Center.forget (Fam k PUnit.{u + 1}))) ⋙
        Functor.uncurry.obj (Functor.curry.obj (pairVect k)) ≅
      (CentralAlg.regular (BrTensCat.vect k)).functor ⋙ Center.forget (ModuleCat.{u} k) :=
  NatIso.ofComponents
    (fun p : ModuleCat.{u} k × ModuleCat.{u} k => ρ_ p.1 ⊗ᵢ λ_ p.2) fun {p q} φ => by
    change (((φ.1 ⊗ₘ 𝟙 (𝟙_ _)) ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ (𝟙 (𝟙_ _) ⊗ₘ φ.2))) ≫
        ((ρ_ q.1).hom ⊗ₘ (λ_ q.2).hom) =
      ((ρ_ p.1).hom ⊗ₘ (λ_ p.2).hom) ≫ (φ.1 ⊗ₘ φ.2)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
      tensorHom_comp_tensorHom, tensorHom_id, id_tensorHom, rightUnitor_naturality,
      leftUnitor_naturality]

/-- The vector spaces are a retract of the families: the composite, over the families, of the
vector spaces at a point as central algebras out of and into the vector spaces is the regular
central algebra. -/
theorem nonempty_pointRetract :
    Nonempty (CentralAlg.Composite (famAlgLeft (k := k) (pointIndex i))
      (famAlgRight (k := k) (pointIndex i)) (CentralAlg.regular (BrTensCat.vect k))) := by
  let c := centralComposite (k := k) (S₁ := PUnit.{u + 1}) (S₂ := PUnit.{u + 1}) id
    (pointIndex i) (pointIndex i) id id id (fun _ => rfl) Function.injective_id
    (fun _ _ _ => rfl) fun r _ _ => ⟨r, rfl⟩
  refine ⟨{ balanced := pointBalanced k i
            isRelativeDeligneKellyProduct := isRelativeDeligneKellyProduct_pointBalanced k i
            monoidal := pairAtCurryMonoidal k
            balancing_tensor_left := fun c₁ c₂ a d₁ d₂ =>
              congrFun (c.balancing_tensor_left c₁ c₂ a d₁ d₂) PUnit.unit
            balancing_tensor_right := fun c₁ c₂ a d₁ d₂ =>
              congrFun (c.balancing_tensor_right c₁ c₂ a d₁ d₂) PUnit.unit
            centralIso := pointCentralIso k i
            centralIso_isMonoidal := ?_
            centralIso_halfBraiding := ?_ }⟩
  · apply @isMonoidal_mk k _ (BrTensCat.vect k) (famBr k I) (BrTensCat.vect k)
      (famAlgLeft (pointIndex i)) (famAlgRight (pointIndex i))
      (CentralAlg.regular (BrTensCat.vect k)) _ (pairAtCurryMonoidal k)
    · change ((λ_ (𝟙_ (ModuleCat.{u} k))).inv ≫
          (((𝟙 _ ≫ (𝟙 _ ≫ (λ_ (𝟙_ _)).inv) ≫ (𝟙 (𝟙_ _) ⊗ₘ 𝟙 (𝟙_ _))) ⊗ₘ 𝟙 _) ≫
            (𝟙 _ ⊗ₘ (𝟙 _ ≫ (𝟙 _ ≫ (λ_ (𝟙_ _)).inv) ≫ (𝟙 (𝟙_ _) ⊗ₘ 𝟙 (𝟙_ _)))))) ≫
          ((ρ_ (𝟙_ _)).hom ⊗ₘ (λ_ (𝟙_ _)).hom) =
        (𝟙 _ ≫ (@ε _ _ _ _ _ _ (regularFunctor (ModuleCat.{u} k))
          (regularFunctorMonoidal (ModuleCat.{u} k)).toLaxMonoidal).f)
      rw [regularFunctor_ε_f, unitors_unit, Category.id_comp, Category.id_comp]
      exact (Category.id_comp _).symm
    · intro (p : ModuleCat.{u} k × ModuleCat.{u} k) (q : ModuleCat.{u} k × ModuleCat.{u} k)
      change (tensorμ (p.1 ⊗ 𝟙_ _) (𝟙_ _ ⊗ p.2) (q.1 ⊗ 𝟙_ _) (𝟙_ _ ⊗ q.2) ≫
          (((𝟙 _ ≫ (𝟙 _ ≫ tensorμ p.1 (𝟙_ _) q.1 (𝟙_ _)) ≫
              (𝟙 _ ⊗ₘ (λ_ (𝟙_ _)).hom)) ⊗ₘ 𝟙 _) ≫
            (𝟙 _ ⊗ₘ (𝟙 _ ≫ (𝟙 _ ≫ tensorμ (𝟙_ _) p.2 (𝟙_ _) q.2) ≫
              ((λ_ (𝟙_ _)).hom ⊗ₘ 𝟙 _))))) ≫
          ((ρ_ (p.1 ⊗ q.1)).hom ⊗ₘ (λ_ (p.2 ⊗ q.2)).hom) =
        (((ρ_ p.1).hom ⊗ₘ (λ_ p.2).hom) ⊗ₘ ((ρ_ q.1).hom ⊗ₘ (λ_ q.2).hom)) ≫
          (𝟙 _ ≫ (@μ _ _ _ _ _ _ (regularFunctor (ModuleCat.{u} k))
            (regularFunctorMonoidal (ModuleCat.{u} k)).toLaxMonoidal p q).f)
      rw [regularFunctor_μ_f, tensorμ_reverse, unitors_tensor, Category.id_comp]
      rfl
  · intro (p : ModuleCat.{u} k × ModuleCat.{u} k) (c : Fam k PUnit.{u + 1})
      (d : Fam k PUnit.{u + 1})
    have hβ : ∀ x y z : ModuleCat.{u} k,
        (((regularFunctor (ModuleCat.{u} k)).obj (x, y)).2.β z).hom = (β_ (x ⊗ y) z).hom := by
      intro x y z
      rw [regularFunctor_obj_β_hom, braiding_inv, BraidedCategory.braiding_tensor_left_hom]
    change ((ρ_ p.1).hom ⊗ₘ (λ_ p.2).hom) ▷ (c PUnit.unit ⊗ d PUnit.unit) ≫
        (((regularFunctor (ModuleCat.{u} k)).obj (p.1, p.2)).2.β
          (c PUnit.unit ⊗ d PUnit.unit)).hom =
      tensorμ (p.1 ⊗ 𝟙_ _) (𝟙_ _ ⊗ p.2) (c PUnit.unit) (d PUnit.unit) ≫
        (((β_ (p.1 ⊗ 𝟙_ _) (c PUnit.unit)).hom ⊗ₘ 𝟙 _) ≫
          (𝟙 _ ⊗ₘ (β_ (𝟙_ _ ⊗ p.2) (d PUnit.unit)).hom)) ≫
          tensorδ (c PUnit.unit) (d PUnit.unit) (p.1 ⊗ 𝟙_ _) (𝟙_ _ ⊗ p.2) ≫
            (c PUnit.unit ⊗ d PUnit.unit) ◁ ((ρ_ p.1).hom ⊗ₘ (λ_ p.2).hom)
    rw [hβ]
    exact tensor_halfBraiding _ _ _ _

end BraidedDualizability.FamilyDual
