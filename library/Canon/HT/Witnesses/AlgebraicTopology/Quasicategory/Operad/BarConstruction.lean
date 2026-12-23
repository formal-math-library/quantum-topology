import Canon.AlgebraicTopology.Quasicategory.Operad.BarConstruction
import Canon.AlgebraicTopology.Quasicategory.Operad.Monoidal

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.BarConstruction

open CategoryTheory Limits SSet MonoidalCategory

noncomputable section

/-- Reassociation data for the tensor products of a symmetric monoidal category over the fibres of
maps of pointed finite sets. -/
private structure TensorReassociation (C : Type) [Category.{0} C] [MonoidalCategory C]
    [SymmetricCategory C] where
  μ {n m l : ℕ} (f : FinPointed.of n ⟶ FinPointed.of m) (g : FinPointed.of m ⟶ FinPointed.of l)
    (X : Fin n → C) (k : Fin l) : fibreTensor (f ≫ g) X k ≅ fibreTensor g (fibreTensor f X) k
  μ_natural {n m l : ℕ} (f : FinPointed.of n ⟶ FinPointed.of m)
    (g : FinPointed.of m ⟶ FinPointed.of l) {X Y : Fin n → C} (φ : ∀ i, X i ⟶ Y i) (k : Fin l) :
    listTensorMap φ _ ≫ (μ f g Y k).hom =
      (μ f g X k).hom ≫ listTensorMap (fun j => listTensorMap φ (FinPointed.fibreList f j)) _
  μ_assoc {n m l r : ℕ} (f : FinPointed.of n ⟶ FinPointed.of m)
    (g : FinPointed.of m ⟶ FinPointed.of l) (h : FinPointed.of l ⟶ FinPointed.of r)
    (X : Fin n → C) (s : Fin r) :
    (μ (f ≫ g) h X s).hom ≫ listTensorMap (fun k => (μ f g X k).hom) _ =
      (μ f (g ≫ h) X s).hom ≫ (μ g h (fibreTensor f X) s).hom
  μ_id_left {m l : ℕ} (g : FinPointed.of m ⟶ FinPointed.of l) (X : Fin m → C) (k : Fin l) :
    (μ (𝟙 _) g X k).hom ≫ listTensorMap (fibreTensorIdHom X) _ = 𝟙 _
  μ_id_right {n m : ℕ} (f : FinPointed.of n ⟶ FinPointed.of m) (X : Fin n → C) (j : Fin m) :
    (μ f (𝟙 _) X j).hom ≫ fibreTensorIdHom (fibreTensor f X) j = 𝟙 _
  μ_swap (X : Fin 2 → C) : (μ FinPointed.swap (FinPointed.fold 2) X 0).hom =
    (X 0 ◁ (ρ_ (X 1)).hom) ≫ (β_ (X 0) (X 1)).hom ≫
      ((ρ_ (X 1)).inv ⊗ₘ ((ρ_ (X 0)).inv ≫ (ρ_ _).inv))

section

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]

private theorem listTensorMap_comp_aux {n : ℕ} {X Y Z : Fin n → C} (φ : ∀ i, X i ⟶ Y i)
    (ψ : ∀ i, Y i ⟶ Z i) (l : List (Fin n)) :
    listTensorMap (fun i => φ i ≫ ψ i) l = listTensorMap φ l ≫ listTensorMap ψ l := by
  induction l with
  | nil => simp [listTensorMap]
  | cons a l ih => simp only [listTensorMap, ih, MonoidalCategory.tensorHom_comp_tensorHom]

private theorem fibreTensorIdHom_natural_aux {n : ℕ} {X Y : Fin n → C} (φ : ∀ i, X i ⟶ Y i)
    (j : Fin n) :
    listTensorMap φ (FinPointed.fibreList (𝟙 (FinPointed.of n)) j) ≫ fibreTensorIdHom Y j =
      fibreTensorIdHom X j ≫ φ j := by
  have key : ∀ (l : List (Fin n)) (h : l = [j]),
      listTensorMap φ l ≫ listTensorSingletonHom Y h = listTensorSingletonHom X h ≫ φ j := by
    rintro _ rfl
    simp [listTensorSingletonHom, listTensorMap]
    exact MonoidalCategory.rightUnitor_naturality (φ j)
  exact key _ _

/-- The objects of `C^⊗`: the finite families of objects of `C`. -/
private def TensorReassociation.Total (_ : TensorReassociation C) : Type :=
  Σ n : ℕ, Fin n → C

private instance (R : TensorReassociation C) : Category.{0} R.Total where
  Hom A B := Σ f : FinPointed.of A.1 ⟶ FinPointed.of B.1, ∀ j, fibreTensor f A.2 j ⟶ B.2 j
  id A := ⟨𝟙 _, fibreTensorIdHom A.2⟩
  comp {A _ _} f g :=
    ⟨f.1 ≫ g.1, fun k => (R.μ f.1 g.1 A.2 k).hom ≫ listTensorMap f.2 _ ≫ g.2 k⟩
  id_comp {A _} f := Sigma.ext rfl (heq_of_eq (funext fun k =>
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f.2 k) (R.μ_id_left f.1 A.2 k)).trans (Category.id_comp _))))
  comp_id {A _} f := Sigma.ext rfl (heq_of_eq (funext fun k =>
    (congrArg ((R.μ f.1 (𝟙 _) A.2 k).hom ≫ ·) (fibreTensorIdHom_natural_aux f.2 k)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ f.2 k) (R.μ_id_right f.1 A.2 k)).trans (Category.id_comp _)))))
  assoc {A B _ _} f g h := by
    refine Sigma.ext rfl (heq_of_eq (funext fun s => ?_))
    have h₁ := R.μ_assoc f.1 g.1 h.1 A.2 s
    have h₂ := R.μ_natural g.1 h.1 f.2 s
    change (R.μ (f.1 ≫ g.1) h.1 A.2 s).hom ≫
        listTensorMap (fun k => (R.μ f.1 g.1 A.2 k).hom ≫ listTensorMap f.2 _ ≫ g.2 k) _ ≫ h.2 s =
      (R.μ f.1 (g.1 ≫ h.1) A.2 s).hom ≫ listTensorMap f.2 _ ≫
        (R.μ g.1 h.1 B.2 s).hom ≫ listTensorMap g.2 _ ≫ h.2 s
    rw [listTensorMap_comp_aux, listTensorMap_comp_aux]
    simp only [Category.assoc]
    rw [reassoc_of% h₁, reassoc_of% h₂]
    exact Category.assoc _ _ _

/-- The projection from `C^⊗` to the category of pointed finite sets. -/
private def TensorReassociation.forget (R : TensorReassociation C) : R.Total ⥤ FinPointed where
  obj A := FinPointed.of A.1
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

end

/-- The associative tensor `C^⊗ → N(Assoc^⊗)` of a symmetric monoidal category with reassociation
data `R`: the pullback of `N(C^⊗) → N(Fin∗)` along `assProj`. This is the carrier that a model of
`ScalarRestriction` and the other structures of this module needs. It is not yet a model. -/
def assTensor {C : Type} [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
    (R : TensorReassociation C) :
    pullback (uliftFunctor.{0}.map (nerveMap R.forget)) assProj.{0} ⟶ assNerve.{0} :=
  pullback.snd _ _

end

end HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.BarConstruction
