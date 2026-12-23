import Canon.DefectTQFT.RTDefect.RegionProduct
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.Embedding
import Canon.Lemmas.DefectTQFT.RTDefect.UnitLabel

/-!
# Transparent walls in the constructed products

The unit labels a wall, and the functor of two sides extends to the constructed folded product.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat
open scoped TensorProduct

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)]
  [∀ i, BraidedCategory (C i)] [∀ i, RightRigidCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (h : ∀ i, IsTwist (θ i)) (hs : ∀ i, IsSplitSemisimple k (C i))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

attribute [local instance] FrobeniusObj.instTensorUnit

/-- The unit as the label of a wall. -/
def unitSurface (i j : ι) :
    SurfaceLabel (constructedFoldedProduct (k := k) (h i) (h j) (hs i) (hs j)) where
  obj := 𝟙_ _
  isDeltaSeparableSymmetric :=
    isDeltaSeparableSymmetric_tensorUnit
      (constructedFoldedProduct (k := k) (h i) (h j) (hs i) (hs j)).isTwist

omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)]
  [∀ i, RightRigidCategory (C i)] in
/-- The tensor product of two factors is bilinear. -/
theorem exists_linearMap_sides {n : ℕ} (f : Fin n → ι) (s t : Fin n) (X X' : C (f s))
    (Y Y' : C (f t)) :
    ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) →ₗ[k] (((E f).sides s t).obj (X, Y) ⟶
        ((E f).sides s t).obj (X', Y')),
      ∀ a b, e (a ⊗ₜ[k] b) = ((E f).sides s t).map (Prod.mkHom a b) :=
  ⟨TensorProduct.lift ((tensorHomₗ k (((E f).slot s).obj X) (((E f).slot s).obj X')
      (((E f).slot t).obj Y) (((E f).slot t).obj Y')).compl₁₂
        (((E f).slot s).mapLinearMap k) (((E f).slot t).mapLinearMap k)),
    fun a b => TensorProduct.lift.tmul a b⟩

/-- The functor of two sides extends to the folded product. -/
theorem exists_sides_extension {n : ℕ} (f : Fin n → ι) (s t : Fin n) (neg : Bool) :
    ∃ (Φ : (constructedFoldedProduct (k := k) (h (f s)) (h (f t))
        (hs (f s)) (hs (f t))).carrier ⥤ (E f).carrier)
      (_ : Φ.Monoidal) (_ : Φ.Additive) (_ : Φ.Linear k),
      if neg then ∃ e : (constructedFoldedProduct (k := k) (h (f s)) (h (f t))
        (hs (f s)) (hs (f t))).pairing ⋙ Φ ≅
          (E f).sidesSwapped s t, letI := monoidalSwap (C (f s)) (C (f t))
          NatTrans.IsMonoidal e.hom
      else ∃ e : (constructedFoldedProduct (k := k) (h (f s)) (h (f t))
        (hs (f s)) (hs (f t))).pairing ⋙ Φ ≅
          (E f).sides s t, NatTrans.IsMonoidal e.hom := by
  have := (E f).hasFiniteBiproducts
  let _ : Functor.Monoidal (C := C (f s)) ((E f).slot s) := ((E f).slotBraided s).toMonoidal
  let _ : Functor.Monoidal (C := C (f t)) ((E f).slot t) := ((E f).slotBraided t).toMonoidal
  cases neg
  · exact exists_pairing_extension (h (f s)) (h (f t)) (hs (f s)) (hs (f t))
      ((E f).sides s t)
      (exists_linearMap_sides E f s t)
  · let _ := monoidalSwap (C (f s)) (C (f t))
    refine exists_pairing_extension (h (f s)) (h (f t)) (hs (f s)) (hs (f t))
      ((E f).sidesSwapped s t)
      fun X X' Y Y' => ?_
    obtain ⟨e, he⟩ := exists_linearMap_sides E f t s Y Y' X X'
    exact ⟨e ∘ₗ (TensorProduct.comm k _ _).toLinearMap, fun a b => he b a⟩

/-- The inverse unit comparison as an action of the unit on any object. -/
theorem unitAct_mul {A : Type (v + 1)} [Category.{v} A] [MonoidalCategory A]
    {B : Type (v + 1)} [Category.{v} B] [MonoidalCategory B] (F : A ⥤ B) [F.Monoidal] {M : B} :
    (Functor.LaxMonoidal.μ F (𝟙_ A) (𝟙_ A) ≫ F.map (λ_ (𝟙_ A)).hom) ▷ M ≫
        Functor.OplaxMonoidal.η F ▷ M ≫ (λ_ M).hom =
      (α_ _ _ _).hom ≫ F.obj (𝟙_ A) ◁ (Functor.OplaxMonoidal.η F ▷ M ≫ (λ_ M).hom) ≫
        Functor.OplaxMonoidal.η F ▷ M ≫ (λ_ M).hom := by
  have hμ : Functor.LaxMonoidal.μ F (𝟙_ A) (𝟙_ A) ≫ F.map (λ_ (𝟙_ A)).hom =
      Functor.OplaxMonoidal.η F ▷ F.obj (𝟙_ A) ≫ (λ_ _).hom := by
    rw [← cancel_epi (Functor.LaxMonoidal.ε F ▷ F.obj (𝟙_ A)),
      ← Functor.LaxMonoidal.left_unitality, ← comp_whiskerRight_assoc, Functor.Monoidal.ε_η,
      id_whiskerRight, Category.id_comp]
  rw [hμ, whisker_exchange_assoc, leftUnitor_naturality]
  monoidal

/-- Unit actions of two walls commute. -/
theorem unitAct_comm {B : Type (v + 1)} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
    {X Y : B} (p : X ≅ 𝟙_ B) (q : Y ≅ 𝟙_ B) {M : B} :
    X ◁ (q.hom ▷ M ≫ (λ_ M).hom) ≫ p.hom ▷ M ≫ (λ_ M).hom =
      (α_ _ _ _).inv ≫ (β_ X Y).hom ▷ M ≫ (α_ _ _ _).hom ≫
        Y ◁ (p.hom ▷ M ≫ (λ_ M).hom) ≫ q.hom ▷ M ≫ (λ_ M).hom := by
  have h : (β_ X Y).hom ≫ (q.hom ⊗ₘ p.hom) = p.hom ⊗ₘ q.hom := by
    rw [← BraidedCategory.braiding_naturality]
    simp [unitors_inv_equal]
  have e : ∀ {X Y : B} (a : X ⟶ 𝟙_ B) (b : Y ⟶ 𝟙_ B),
      X ◁ (b ▷ M ≫ (λ_ M).hom) ≫ a ▷ M ≫ (λ_ M).hom =
        (α_ _ _ _).inv ≫ (a ⊗ₘ b) ▷ M ≫ (λ_ (𝟙_ B)).hom ▷ M ≫ (λ_ M).hom := fun a b => by
    rw [whisker_exchange_assoc, tensorHom_def]
    monoidal
  rw [e p.hom q.hom, e q.hom p.hom, Iso.hom_inv_id_assoc, ← h, comp_whiskerRight_assoc]

end DefectTQFT.RTDefect

end
