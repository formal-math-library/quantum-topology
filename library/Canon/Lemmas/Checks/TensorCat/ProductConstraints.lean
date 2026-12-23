/-
The constraints of the product of finite tensor categories as monoidal natural isomorphisms.
-/
import Canon.Lemmas.TensorCat.Dual.UnitProduct
import Canon.Lemmas.TensorCat.Picard.InversionExample
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.TensorCat.TC.Product
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Products.Associator

/-!
# The constraints of the product of finite tensor categories

The Deligne tensor product of finite tensor categories is given by presentations `C × D → E`.  The
relations `IsAssociative`, `IsRightUnit` and `IsLeftUnit` single out the presentations that belong
to the associativity and unit constraints.  Here each is an isomorphism of monoidal functors in
the sense of Mathlib, and not every presentation satisfies it.

## Main results

* `Checks.ProductConstraints.isAssociative_iff`, `Checks.ProductConstraints.isRightUnit_iff`,
  `Checks.ProductConstraints.isLeftUnit_iff`: the relations as monoidal natural isomorphisms.
* `Checks.ProductConstraints.isRightUnit_postcomp_iff`: which other presentations of `C ⊠ Vect`
  belong to the unit constraint.
* `Checks.ProductConstraints.exists_not_isRightUnit`: on the lines of `ℤ/3` one does not.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Prod

universe w v u

namespace Checks.ProductConstraints

section Strict

variable {A : Type*} [Category* A] [MonoidalCategory A]

/-- The associativity of identity comparison maps. -/
theorem assoc_id (X Y Z : A) : 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom =
    (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ Y ⊗ Z) := by simp

/-- The left unitality of identity comparison maps. -/
theorem left_id (X : A) : (λ_ X).hom = 𝟙 (𝟙_ A) ▷ X ≫ 𝟙 (𝟙_ A ⊗ X) ≫ (λ_ X).hom := by simp

/-- The right unitality of identity comparison maps. -/
theorem right_id (X : A) : (ρ_ X).hom = X ◁ 𝟙 (𝟙_ A) ≫ 𝟙 (X ⊗ 𝟙_ A) ≫ (ρ_ X).hom := by simp

end Strict

section Insertion

variable (C D : Type*) [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]

/-- The functor `c ↦ (c, 1)` with its monoidal structure. -/
@[instance_reducible]
def sectLMonoidal : (Prod.sectL C (𝟙_ D)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun X Y =>
        { hom := (𝟙 (X ⊗ Y)) ×ₘ (λ_ (𝟙_ D)).hom
          inv := (𝟙 (X ⊗ Y)) ×ₘ (λ_ (𝟙_ D)).inv
          hom_inv_id := Prod.hom_ext (Category.comp_id (𝟙 (X ⊗ Y))) (Iso.hom_inv_id _)
          inv_hom_id := Prod.hom_ext (Category.comp_id (𝟙 (X ⊗ Y))) (Iso.inv_hom_id _) }
      μIso_hom_natural_left := fun {X Y} f X' => Prod.hom_ext
        (show f ▷ X' ≫ 𝟙 (Y ⊗ X') = 𝟙 (X ⊗ X') ≫ f ▷ X' by simp)
        (show 𝟙 (𝟙_ D) ▷ 𝟙_ D ≫ (λ_ (𝟙_ D)).hom = (λ_ (𝟙_ D)).hom ≫ 𝟙 (𝟙_ D) by simp)
      μIso_hom_natural_right := fun {X Y} X' f => Prod.hom_ext
        (show X' ◁ f ≫ 𝟙 (X' ⊗ Y) = 𝟙 (X' ⊗ X) ≫ X' ◁ f by simp)
        (show 𝟙_ D ◁ 𝟙 (𝟙_ D) ≫ (λ_ (𝟙_ D)).hom = (λ_ (𝟙_ D)).hom ≫ 𝟙 (𝟙_ D) by simp)
      associativity := fun X Y Z => Prod.hom_ext
        (assoc_id X Y Z)
        (show (λ_ (𝟙_ D)).hom ▷ 𝟙_ D ≫ (λ_ (𝟙_ D)).hom ≫ 𝟙 (𝟙_ D) =
          (α_ (𝟙_ D) (𝟙_ D) (𝟙_ D)).hom ≫ 𝟙_ D ◁ (λ_ (𝟙_ D)).hom ≫ (λ_ (𝟙_ D)).hom by
            simp [unitors_equal])
      left_unitality := fun X => Prod.hom_ext
        (left_id X)
        (show (λ_ (𝟙_ D)).hom = 𝟙 (𝟙_ D) ▷ 𝟙_ D ≫ (λ_ (𝟙_ D)).hom ≫ 𝟙 (𝟙_ D) by simp)
      right_unitality := fun X => Prod.hom_ext
        (right_id X)
        (show (ρ_ (𝟙_ D)).hom = 𝟙_ D ◁ 𝟙 (𝟙_ D) ≫ (λ_ (𝟙_ D)).hom ≫ 𝟙 (𝟙_ D) by
          simp [unitors_equal]) }

/-- The functor `d ↦ (1, d)` with its monoidal structure. -/
@[instance_reducible]
def sectRMonoidal : (Prod.sectR (𝟙_ C) D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun X Y =>
        { hom := (λ_ (𝟙_ C)).hom ×ₘ (𝟙 (X ⊗ Y))
          inv := (λ_ (𝟙_ C)).inv ×ₘ (𝟙 (X ⊗ Y))
          hom_inv_id := Prod.hom_ext (Iso.hom_inv_id _) (Category.comp_id (𝟙 (X ⊗ Y)))
          inv_hom_id := Prod.hom_ext (Iso.inv_hom_id _) (Category.comp_id (𝟙 (X ⊗ Y))) }
      μIso_hom_natural_left := fun {X Y} f X' => Prod.hom_ext
        (show 𝟙 (𝟙_ C) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C) by simp)
        (show f ▷ X' ≫ 𝟙 (Y ⊗ X') = 𝟙 (X ⊗ X') ≫ f ▷ X' by simp)
      μIso_hom_natural_right := fun {X Y} X' f => Prod.hom_ext
        (show 𝟙_ C ◁ 𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C) by simp)
        (show X' ◁ f ≫ 𝟙 (X' ⊗ Y) = 𝟙 (X' ⊗ X) ≫ X' ◁ f by simp)
      associativity := fun X Y Z => Prod.hom_ext
        (show (λ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C) =
          (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom by
            simp [unitors_equal])
        (assoc_id X Y Z)
      left_unitality := fun X => Prod.hom_ext
        (show (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C) by simp)
        (left_id X)
      right_unitality := fun X => Prod.hom_ext
        (show (ρ_ (𝟙_ C)).hom = 𝟙_ C ◁ 𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C) by
          simp [unitors_equal])
        (right_id X) }

/-- The functor `(c, (d, e)) ↦ ((c, d), e)` with its monoidal structure. -/
@[instance_reducible]
def inverseAssociatorMonoidal (E : Type*) [Category* E] [MonoidalCategory E] :
    (prod.inverseAssociator C D E).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f X' =>
        (Category.comp_id ((prod.inverseAssociator C D E).map (f ▷ X'))).trans
          (Category.id_comp _).symm
      μIso_hom_natural_right := fun X' f =>
        (Category.comp_id ((prod.inverseAssociator C D E).map (X' ◁ f))).trans
          (Category.id_comp _).symm
      associativity := fun X Y Z => Prod.hom_ext
        (Prod.hom_ext (assoc_id X.1 Y.1 Z.1) (assoc_id X.2.1 Y.2.1 Z.2.1))
        (assoc_id X.2.2 Y.2.2 Z.2.2)
      left_unitality := fun X => Prod.hom_ext
        (Prod.hom_ext (left_id X.1) (left_id X.2.1)) (left_id X.2.2)
      right_unitality := fun X => Prod.hom_ext
        (Prod.hom_ext (right_id X.1) (right_id X.2.1)) (right_id X.2.2) }

end Insertion

attribute [local instance] sectLMonoidal sectRMonoidal inverseAssociatorMonoidal

variable {k : Type w} [Field k]

open Functor.LaxMonoidal

/-- A presentation of `C` as `C ⊠ Vect` is that of the right unit constraint exactly when the
functor `c ↦ c ⊠ k` is isomorphic to the identity as a monoidal functor. -/
theorem isRightUnit_iff {C : FinTensorCat.{w, w, w + 1} k}
    (T : FinTensorCat.Product C (FinTensorCat.vect k) C) :
    T.IsRightUnit ↔
      ∃ e : Prod.sectL C.carrier (𝟙_ (FinTensorCat.vect k).carrier) ⋙ T.functor ≅ 𝟭 C.carrier,
        NatTrans.IsMonoidal e.hom := by
  have hunit : ∀ f : T.functor.obj (𝟙_ C.carrier, 𝟙_ (FinTensorCat.vect k).carrier) ⟶ 𝟙_ C.carrier,
      ε (Prod.sectL C.carrier (𝟙_ (FinTensorCat.vect k).carrier) ⋙ T.functor) ≫ f =
        ε T.functor ≫ f := fun f => by
    rw [comp_ε]
    exact congrArg (· ≫ f) ((congrArg _ (T.functor.map_id _)).trans (Category.comp_id _))
  constructor
  · rintro ⟨ψ, hn, hμ, hε⟩
    refine ⟨NatIso.ofComponents ψ hn, ⟨(hunit _).trans hε, fun X Y => ?_⟩⟩
    rw [comp_μ, Category.assoc]
    exact (hμ X Y).trans (Category.comp_id _).symm
  · rintro ⟨e, he⟩
    refine ⟨fun c => e.app c, fun f => e.hom.naturality f, fun c c' => ?_,
      (hunit _).symm.trans he.unit⟩
    have := he.tensor c c'
    rw [comp_μ, Category.assoc] at this
    exact this.trans (Category.comp_id _)

/-- A presentation of `C` as `Vect ⊠ C` is that of the left unit constraint exactly when the
functor `c ↦ k ⊠ c` is isomorphic to the identity as a monoidal functor. -/
theorem isLeftUnit_iff {C : FinTensorCat.{w, w, w + 1} k}
    (T : FinTensorCat.Product (FinTensorCat.vect k) C C) :
    T.IsLeftUnit ↔
      ∃ e : Prod.sectR (𝟙_ (FinTensorCat.vect k).carrier) C.carrier ⋙ T.functor ≅ 𝟭 C.carrier,
        NatTrans.IsMonoidal e.hom := by
  have hunit : ∀ f : T.functor.obj (𝟙_ (FinTensorCat.vect k).carrier, 𝟙_ C.carrier) ⟶ 𝟙_ C.carrier,
      ε (Prod.sectR (𝟙_ (FinTensorCat.vect k).carrier) C.carrier ⋙ T.functor) ≫ f =
        ε T.functor ≫ f := fun f => by
    rw [comp_ε]
    exact congrArg (· ≫ f) ((congrArg _ (T.functor.map_id _)).trans (Category.comp_id _))
  constructor
  · rintro ⟨ψ, hn, hμ, hε⟩
    refine ⟨NatIso.ofComponents ψ hn, ⟨(hunit _).trans hε, fun X Y => ?_⟩⟩
    rw [comp_μ, Category.assoc]
    exact (hμ X Y).trans (Category.comp_id _).symm
  · rintro ⟨e, he⟩
    refine ⟨fun c => e.app c, fun f => e.hom.naturality f, fun c c' => ?_,
      (hunit _).symm.trans he.unit⟩
    have := he.tensor c c'
    rw [comp_μ, Category.assoc] at this
    exact this.trans (Category.comp_id _)

/-- Presentations of `W` as `C₁ ⊠ (C₂ ⊠ C₃)` and as `(C₁ ⊠ C₂) ⊠ C₃` are identified by the
associativity constraint exactly when the functors `(c₁, c₂, c₃) ↦ c₁ ⊠ (c₂ ⊠ c₃)` and
`(c₁, c₂, c₃) ↦ (c₁ ⊠ c₂) ⊠ c₃` are isomorphic as monoidal functors. -/
theorem isAssociative_iff {C₁ C₂ C₃ E₁₂ E₂₃ W : FinTensorCat.{w, v, u} k}
    (T₁₂ : FinTensorCat.Product C₁ C₂ E₁₂) (T₂₃ : FinTensorCat.Product C₂ C₃ E₂₃)
    (T : FinTensorCat.Product C₁ E₂₃ W) (T' : FinTensorCat.Product E₁₂ C₃ W) :
    T₁₂.IsAssociative T₂₃ T T' ↔
      ∃ e : (𝟭 C₁.carrier).prod T₂₃.functor ⋙ T.functor ≅
          prod.inverseAssociator C₁.carrier C₂.carrier C₃.carrier ⋙
            T₁₂.functor.prod (𝟭 C₃.carrier) ⋙ T'.functor,
        NatTrans.IsMonoidal e.hom := by
  let F := (𝟭 C₁.carrier).prod T₂₃.functor ⋙ T.functor
  let G := prod.inverseAssociator C₁.carrier C₂.carrier C₃.carrier ⋙
    T₁₂.functor.prod (𝟭 C₃.carrier) ⋙ T'.functor
  have hμ : ∀ X Y : C₁.carrier × C₂.carrier × C₃.carrier,
      μ G X Y = μ T'.functor (T₁₂.functor.obj (X.1, X.2.1), X.2.2)
          (T₁₂.functor.obj (Y.1, Y.2.1), Y.2.2) ≫
        T'.functor.map (μ T₁₂.functor (X.1, X.2.1) (Y.1, Y.2.1) ×ₘ 𝟙 (X.2.2 ⊗ Y.2.2)) :=
    fun X Y => by
      refine (comp_μ _ _ X Y).trans ?_
      refine (congrArg _ ((T₁₂.functor.prod (𝟭 C₃.carrier) ⋙ T'.functor).map_id _)).trans ?_
      exact (Category.comp_id _).trans (comp_μ _ _ _ _)
  have hε : ε G = ε T'.functor ≫
      T'.functor.map (ε T₁₂.functor ×ₘ 𝟙 (𝟙_ C₃.carrier)) := by
    refine (comp_ε _ _).trans ?_
    refine (congrArg _ ((T₁₂.functor.prod (𝟭 C₃.carrier) ⋙ T'.functor).map_id _)).trans ?_
    exact (Category.comp_id _).trans (comp_ε _ _)
  constructor
  · rintro ⟨φ, hn, hμ', hε'⟩
    refine ⟨NatIso.ofComponents (fun X => φ X.1 X.2.1 X.2.2) fun f => hn f.1 f.2.1 f.2.2,
      ⟨?_, fun X Y => ?_⟩⟩
    · rw [comp_ε, Category.assoc]
      exact hε'.trans hε.symm
    · rw [comp_μ, Category.assoc]
      exact (hμ' X.1 Y.1 X.2.1 Y.2.1 X.2.2 Y.2.2).trans (congrArg _ (hμ X Y).symm)
  · rintro ⟨e, he⟩
    refine ⟨fun c₁ c₂ c₃ => e.app (c₁, c₂, c₃),
      fun f₁ f₂ f₃ => e.hom.naturality (f₁ ×ₘ f₂ ×ₘ f₃), fun c₁ c₁' c₂ c₂' c₃ c₃' => ?_, ?_⟩
    · have := he.tensor (c₁, c₂, c₃) (c₁', c₂', c₃')
      rw [comp_μ, Category.assoc] at this
      exact this.trans (congrArg _ (hμ _ _))
    · have := he.unit
      rw [comp_ε, Category.assoc] at this
      exact this.trans hε

section Postcomp

variable {C D E E' : FinTensorCat.{w, v, u} k}

/-- A presentation of a product followed by a monoidal equivalence. -/
def postcomp (T : FinTensorCat.Product C D E) (F : E.carrier ⥤ E'.carrier) [F.Monoidal]
    [F.IsEquivalence] (hF : IsRightExactLinear k F) : FinTensorCat.Product C D E' where
  functor := T.functor ⋙ F
  isDeligneTensorProduct := (T.isDeligneTensorProduct.postcomp_of_isEquivalence F hF).of_iso
    (NatIso.ofComponents fun c => NatIso.ofComponents fun d => Iso.refl _)

end Postcomp

/-- The presentation of the right unit constraint followed by a monoidal autoequivalence is again
that of the right unit constraint exactly when the autoequivalence is isomorphic to the identity
as a monoidal functor. -/
theorem isRightUnit_postcomp_iff {C : FinTensorCat.{w, w, w + 1} k}
    {T : FinTensorCat.Product C (FinTensorCat.vect k) C} (hT : T.IsRightUnit)
    (F : C.carrier ⥤ C.carrier) [F.Monoidal] [F.IsEquivalence] (hF : IsRightExactLinear k F) :
    (postcomp T F hF).IsRightUnit ↔ ∃ e : F ≅ 𝟭 C.carrier, NatTrans.IsMonoidal e.hom := by
  obtain ⟨e₀, h₀⟩ := (isRightUnit_iff T).1 hT
  let S := Prod.sectL C.carrier (𝟙_ (FinTensorCat.vect k).carrier)
  let i : S ⋙ T.functor ⋙ F ≅ F :=
    (Functor.associator S T.functor F).symm ≪≫ Functor.isoWhiskerRight e₀ F ≪≫ F.leftUnitor
  have hi : NatTrans.IsMonoidal i.hom :=
    inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator S T.functor F).inv ≫
      Functor.whiskerRight e₀.hom F ≫ F.leftUnitor.hom))
  rw [isRightUnit_iff]
  constructor
  · rintro ⟨e, he⟩
    let e' : S ⋙ T.functor ⋙ F ≅ 𝟭 C.carrier := e
    have he' : NatTrans.IsMonoidal e'.hom := he
    exact ⟨i.symm ≪≫ e', inferInstanceAs (NatTrans.IsMonoidal (i.inv ≫ e'.hom))⟩
  · rintro ⟨e, he⟩
    exact ⟨i ≪≫ e, inferInstanceAs (NatTrans.IsMonoidal (i.hom ≫ e.hom))⟩

open InversionExample in
/-- Not every presentation of a finite tensor category as its product with `Vect` is that of the
unit constraint: on the lines of `ℤ/3` follow it by inversion. -/
theorem exists_not_isRightUnit :
    ∃ (C : FinTensorCat.{0, 0, 1} ℂ) (T T' : FinTensorCat.Product C (FinTensorCat.vect ℂ) C),
      T.IsRightUnit ∧ ¬ T'.IsRightUnit := by
  let _ : inversionFunctor.Monoidal := VecG.pushforward_monoidal inversion.toCocycleHom
  have hs : inversionFunctor.EssSurj := ⟨fun X =>
    (VecG.essImage_pushforward_iff _ X).2 fun i => ⟨(X.deg i)⁻¹, inv_inv _⟩⟩
  have hfaith : inversionFunctor.Faithful := VecG.pushforward_faithful _
  have hf : inversionFunctor.Full := VecG.pushforward_full _ (MulEquiv.inv _).injective
  have heq : inversionFunctor.IsEquivalence := {}
  refine ⟨lines, lines.rightUnitProduct, postcomp lines.rightUnitProduct inversionFunctor
    ⟨VecG.pushforward_additive _, VecG.pushforward_linear _, inferInstance⟩,
    lines.rightUnitProduct_isRightUnit, fun h => ?_⟩
  obtain ⟨e, -⟩ := (isRightUnit_postcomp_iff lines.rightUnitProduct_isRightUnit _ _).1 h
  let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  have e' : VecG.single ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle cocycle) g⁻¹ ≅
      VecG.single ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle cocycle) g :=
    e.app (VecG.single ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle cocycle) g)
  obtain ⟨i, hi⟩ := VecG.exists_deg_eq_of_iso e' PUnit.unit
  exact absurd (show g⁻¹ = g from hi) (by decide)

end Checks.ProductConstraints
