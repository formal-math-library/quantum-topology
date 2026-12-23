/-
The representations of the group of a graded extension inside its centre.
-/
import Canon.Lemmas.TensorCat.Gauging.GradedExt
import Canon.Lemmas.TensorCat.Gauging.RepEmbedding
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.GradedExtension
import Canon.TensorCat.GroupAction.Examples

/-!
# The centre of a graded extension contains the representations of the group

Let `D` be a linear monoidal category with a grading by a group `G`. A finite dimensional
representation `V` of `G` gives the multiple `V ⊗ 𝟙` of the unit object, with the half-braiding
that passes a vector over an object of degree `g` and moves it by `g⁻¹`. This is a braided functor
from the representations of `G` to the centre of `D`. It is full when every component of the
grading is nonzero, and so the centre of a `G`-extension contains the category of representations
of `G`, which the forgetful functor sends to the multiples of the unit object.

* `Checks.ExtensionCentre.centralFunctor`: the functor.
* `Checks.ExtensionCentre.exists_rep_center`: the statement for the extensions of a fusion category.
-/

noncomputable section

namespace Checks.ExtensionCentre

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.Gauging

universe w v u

section Coordinates

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {V : Type*} [AddCommGroup V] [Module k V] {X : C}

/-- The coordinates of a vector of a multiple of the unit object. -/
theorem comp_eq_repr_smul {n : ℕ} (b : Module.Basis (Fin n) k V) {π : Fin n → (X ⟶ 𝟙_ C)}
    {ι : V →ₗ[k] (𝟙_ C ⟶ X)} (hπ : ∀ i j, ι (b i) ≫ π j = if i = j then 𝟙 (𝟙_ C) else 0)
    (x : V) (j : Fin n) : ι x ≫ π j = b.repr x j • 𝟙 (𝟙_ C) := by
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum, Preadditive.sum_comp, Finset.sum_eq_single j]
  · rw [map_smul, Linear.smul_comp, hπ, if_pos rfl]
  · intro i _ hij
    rw [map_smul, Linear.smul_comp, hπ, if_neg hij, smul_zero]
  · simp

/-- A morphism between the images of the unit object under two linear functors extends to the
images of a multiple of the unit object, along any linear map of the vectors. -/
theorem exists_map_comp_eq {ι : V →ₗ[k] (𝟙_ C ⟶ X)} (h : IsUnitMultiple ι) (F F' : C ⥤ C)
    [F.Additive] [F.Linear k] [F'.Additive] [F'.Linear k] (t : F.obj (𝟙_ C) ⟶ F'.obj (𝟙_ C))
    (σ : V →ₗ[k] V) : ∃ f : F.obj X ⟶ F'.obj X, ∀ x,
      F.map (ι x) ≫ f = t ≫ F'.map (ι (σ x)) := by
  obtain ⟨n, b, π, hπ, -⟩ := h
  refine ⟨∑ i, F.map (π i) ≫ t ≫ F'.map (ι (σ (b i))), fun x => ?_⟩
  simp only [Preadditive.comp_sum, ← F.map_comp_assoc, comp_eq_repr_smul b hπ, F.map_smul,
    F.map_id, Linear.smul_comp, Category.id_comp]
  conv_rhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, Functor.map_sum, Functor.map_smul, Preadditive.comp_sum,
    Linear.comp_smul]

end Coordinates

section Exchange

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (γ : Grading G C)
  {V : Type*} [AddCommGroup V] [Module k V] {A : C} {ι : V →ₗ[k] (𝟙_ C ⟶ A)}

include γ in
/-- Morphisms out of the product of a multiple of the unit object and any object are tested on
vectors and homogeneous objects. -/
theorem left_hom_ext (h : IsUnitMultiple ι) {X Z : C} {f f' : A ⊗ X ⟶ Z}
    (hf : ∀ (g : G) (W : C), γ.component g W → ∀ (j : W ⟶ X) (x : V),
      (ι x ⊗ₘ j) ≫ f = (ι x ⊗ₘ j) ≫ f') : f = f' :=
  haveI := γ.monoidalPreadditive
  γ.whiskerLeft_hom_ext fun g W hW j => h.map_hom_ext (tensorRight W) fun x => by
    have := hf g W hW j x
    rwa [MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc] at this

include γ in
/-- Morphisms out of the product of any object and a multiple of the unit object are tested on
vectors and homogeneous objects. -/
theorem right_hom_ext (h : IsUnitMultiple ι) {X Z : C} {f f' : X ⊗ A ⟶ Z}
    (hf : ∀ (g : G) (W : C), γ.component g W → ∀ (j : W ⟶ X) (x : V),
      (j ⊗ₘ ι x) ≫ f = (j ⊗ₘ ι x) ≫ f') : f = f' :=
  haveI := γ.monoidalPreadditive
  γ.whiskerRight_hom_ext fun g W hW j => h.map_hom_ext (tensorLeft W) fun x => by
    have := hf g W hW j x
    rwa [MonoidalCategory.tensorHom_def', Category.assoc, Category.assoc] at this

/-- A natural transformation between the values of two bilinear functors at the unit object
extends to a multiple of the unit object, the vectors being moved by an operator that depends on
the degree of the second argument. -/
theorem exists_exchange (h : IsUnitMultiple ι) (P Q : C ⥤ C ⥤ C) [∀ W, (P.flip.obj W).Additive]
    [∀ W, (P.flip.obj W).Linear k] [∀ W, (Q.flip.obj W).Additive]
    [∀ W, (Q.flip.obj W).Linear k] [(P.obj A).Additive] [(Q.obj A).Additive]
    (t : P.obj (𝟙_ C) ⟶ Q.obj (𝟙_ C)) (σ : G → V →ₗ[k] V) (X : C) :
    ∃ f : (P.obj A).obj X ⟶ (Q.obj A).obj X, ∀ (g : G) (W : C), γ.component g W →
      ∀ (j : W ⟶ X) (x : V), (P.map (ι x)).app W ≫ (P.obj A).map j ≫ f =
        t.app W ≫ (Q.map (ι (σ g x))).app W ≫ (Q.obj A).map j := by
  choose θ hθ using fun (g : G) (W : C) =>
    exists_map_comp_eq h (P.flip.obj W) (Q.flip.obj W) (t.app W) (σ g)
  obtain ⟨f, hf, -⟩ := γ.existsUnique_extension (P.obj A) (Q.obj A) (fun g W _ => θ g W)
    (fun g W W' _ _ f => h.map_hom_ext (P.flip.obj W) fun x => by
      have h1 := hθ g W x
      have h2 := hθ g W' x
      dsimp at h1 h2 ⊢
      rw [reassoc_of% h1, ← NatTrans.naturality_assoc, h2, NatTrans.naturality_assoc,
        NatTrans.naturality]) X
  refine ⟨f, fun g W hW j x => ?_⟩
  rw [hf g W hW j]
  have h1 := hθ g W x
  dsimp at h1
  rw [reassoc_of% h1]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **The half-braiding of a representation.** A multiple of the unit object on whose vectors the
group acts has a half-braiding that passes a vector over an object of degree `g` and moves it by
`g⁻¹`. -/
theorem exists_halfBraiding (h : IsUnitMultiple ι) (r : Representation k G V) :
    ∃ b : HalfBraiding A, ∀ (g : G) (W : C), γ.component g W → ∀ (X : C) (j : W ⟶ X) (x : V),
      (ι x ⊗ₘ j) ≫ (b.β X).hom = (λ_ W).hom ≫ (ρ_ W).inv ≫ (j ⊗ₘ ι (r g⁻¹ x)) := by
  let P := curriedTensor C
  have (W : C) : (P.flip.obj W).Additive := inferInstanceAs (tensorRight W).Additive
  have (W : C) : (P.flip.obj W).Linear k := inferInstanceAs ((tensorRight W).Linear k)
  have (W : C) : (P.flip.flip.obj W).Additive := inferInstanceAs (tensorLeft W).Additive
  have (W : C) : (P.flip.flip.obj W).Linear k := inferInstanceAs ((tensorLeft W).Linear k)
  have : (P.obj A).Additive := inferInstanceAs (tensorLeft A).Additive
  have : (P.flip.obj A).Additive := inferInstanceAs (tensorRight A).Additive
  obtain ⟨f, hf⟩ : ∃ f : ∀ X, A ⊗ X ⟶ X ⊗ A, ∀ (X : C) (g : G) (W : C), γ.component g W →
      ∀ (j : W ⟶ X) (x : V),
        (ι x ⊗ₘ j) ≫ f X = (λ_ W).hom ≫ (ρ_ W).inv ≫ (j ⊗ₘ ι (r g⁻¹ x)) := by
    choose f hf using exists_exchange γ h P P.flip
      ((leftUnitorNatIso C).hom ≫ (rightUnitorNatIso C).inv) fun g => r g⁻¹
    refine ⟨f, fun X g W hW j x => ?_⟩
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def']
    simpa [P] using hf X g W hW j x
  obtain ⟨f', hf'⟩ : ∃ f' : ∀ X, X ⊗ A ⟶ A ⊗ X, ∀ (X : C) (g : G) (W : C), γ.component g W →
      ∀ (j : W ⟶ X) (x : V),
        (j ⊗ₘ ι x) ≫ f' X = (ρ_ W).hom ≫ (λ_ W).inv ≫ (ι (r g x) ⊗ₘ j) := by
    choose f' hf' using exists_exchange γ h P.flip P
      ((rightUnitorNatIso C).hom ≫ (leftUnitorNatIso C).inv) fun g => r g
    refine ⟨f', fun X g W hW j x => ?_⟩
    rw [MonoidalCategory.tensorHom_def' j, MonoidalCategory.tensorHom_def (ι (r g x))]
    simpa [P] using hf' X g W hW j x
  refine ⟨{ β := fun X => ⟨f X, f' X, ?_, ?_⟩, monoidal := fun U U' => ?_,
            naturality := fun {X Y} a => ?_ }, fun g W hW X => hf X g W hW⟩
  · refine left_hom_ext γ h fun g W hW j x => ?_
    rw [reassoc_of% hf X g W hW, hf' X g W hW]
    simp
  · refine right_hom_ext γ h fun g W hW j x => ?_
    rw [reassoc_of% hf' X g W hW, hf X g W hW]
    simp
  · refine γ.map_hom_ext (tensorRight U' ⋙ tensorLeft A) fun g W hW j =>
      γ.map_hom_ext (tensorLeft W ⋙ tensorLeft A) fun g' W' hW' j' =>
        h.map_hom_ext (tensorRight (W ⊗ W')) fun x => ?_
    have e (Z : C) (φ : A ⊗ U ⊗ U' ⟶ Z) : ι x ▷ (W ⊗ W') ≫ A ◁ W ◁ j' ≫ A ◁ j ▷ U' ≫ φ =
        (ι x ⊗ₘ (j ⊗ₘ j')) ≫ φ := by
      rw [← whiskerLeft_comp_assoc, ← MonoidalCategory.tensorHom_def' j j',
        MonoidalCategory.tensorHom_def (ι x), Category.assoc]
    refine (e _ _).trans (Eq.trans ?_ (e _ _).symm)
    rw [hf (U ⊗ U') (g * g') _ (γ.tensor_mem hW hW'), associator_inv_naturality_assoc,
      ← tensorHom_id, tensorHom_comp_tensorHom_assoc, hf U g W hW, Category.comp_id]
    have e1 : ((λ_ W).hom ≫ (ρ_ W).inv ≫ (j ⊗ₘ ι (r g⁻¹ x))) ⊗ₘ j' =
        ((λ_ W).hom ≫ (ρ_ W).inv) ▷ W' ≫ ((j ⊗ₘ ι (r g⁻¹ x)) ⊗ₘ j') := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc]
    have e2 : (j ⊗ₘ (λ_ W').hom ≫ (ρ_ W').inv ≫ (j' ⊗ₘ ι (r g'⁻¹ (r g⁻¹ x)))) =
        W ◁ ((λ_ W').hom ≫ (ρ_ W').inv) ≫ (j ⊗ₘ (j' ⊗ₘ ι (r g'⁻¹ (r g⁻¹ x)))) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc]
    rw [e1, Category.assoc, associator_naturality_assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, hf U' g' W' hW', Category.comp_id, e2, Category.assoc,
      associator_inv_naturality, mul_inv_rev, map_mul]
    monoidal
  · refine left_hom_ext γ h fun g W hW j x => ?_
    have h1 := hf X g W hW j x
    have h2 := hf Y g W hW (j ≫ a) x
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, h2, reassoc_of% h1,
      ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]

end Exchange

section Vectors

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (γ : Grading G C)
  {V W : Type w} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The vectors `ι` of a central object are equivariant for the operators `r g` when its
half-braiding passes them over the objects of degree `g` and moves them by `r g⁻¹`. -/
def IsEquivariant (Z : DrinfeldCenter C) (r : G → V →ₗ[k] V)
    (ι : V →ₗ[k] (𝟙_ C ⟶ (DrinfeldCenter.forget C).obj Z)) : Prop :=
  ∀ (g : G) (U : C), γ.component g U → ∀ (X : C) (j : U ⟶ X) (x : V),
    (ι x ⊗ₘ j) ≫ (Z.halfBraiding X).hom = (λ_ U).hom ≫ (ρ_ U).inv ≫ (j ⊗ₘ ι (r g⁻¹ x))

variable {γ} {Z Z' : DrinfeldCenter C} {r : G → V →ₗ[k] V} {r' : G → W →ₗ[k] W}
  {ι : V →ₗ[k] (𝟙_ C ⟶ (DrinfeldCenter.forget C).obj Z)}
  {ι' : W →ₗ[k] (𝟙_ C ⟶ (DrinfeldCenter.forget C).obj Z')}

/-- A morphism that carries equivariant vectors to equivariant vectors and intertwines the
operators commutes with the half-braidings. -/
theorem IsEquivariant.comm (h : IsEquivariant γ Z r ι) (h' : IsEquivariant γ Z' r' ι')
    (hι : IsUnitMultiple ι)
    (f : (DrinfeldCenter.forget C).obj Z ⟶ (DrinfeldCenter.forget C).obj Z') (φ : V →ₗ[k] W)
    (hf : ∀ x, ι x ≫ f = ι' (φ x)) (hφ : ∀ g x, φ (r g x) = r' g (φ x)) (X : C) :
    f ▷ X ≫ (Z'.halfBraiding X).hom = (Z.halfBraiding X).hom ≫ X ◁ f :=
  left_hom_ext γ hι fun g U hU j x => by
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, hf, Category.comp_id, h' g U hU,
      reassoc_of% h g U hU X j x, ← id_tensorHom, tensorHom_comp_tensorHom, hf, Category.comp_id,
      hφ]

/-- The scalars are equivariant vectors of the unit object. -/
theorem isEquivariant_unitVec [MonoidalPreadditive C] [MonoidalLinear k C] :
    IsEquivariant γ (𝟙_ (DrinfeldCenter C)) (fun _ => LinearMap.id) (unitVec k C) := by
  intro g U hU X j a
  change ((a • 𝟙 (𝟙_ C)) ⊗ₘ j) ≫ (λ_ X).hom ≫ (ρ_ X).inv =
    (λ_ U).hom ≫ (ρ_ U).inv ≫ (j ⊗ₘ (a • 𝟙 (𝟙_ C)))
  simp [MonoidalCategory.tensorHom_def]

/-- The exchanges of two multiples of the unit object with an object compose to the exchange of
their tensor product. -/
theorem tensorVec_comp_exchange [MonoidalPreadditive C] [MonoidalLinear k C] {A A' U X : C}
    (κ : V →ₗ[k] (𝟙_ C ⟶ A)) (κ' : W →ₗ[k] (𝟙_ C ⟶ A')) (j : U ⟶ X) {b : A ⊗ X ⟶ X ⊗ A}
    {b' : A' ⊗ X ⟶ X ⊗ A'} {s : V →ₗ[k] V} {s' : W →ₗ[k] W}
    (hb : ∀ x, (κ x ⊗ₘ j) ≫ b = (λ_ U).hom ≫ (ρ_ U).inv ≫ (j ⊗ₘ κ (s x)))
    (hb' : ∀ y, (κ' y ⊗ₘ j) ≫ b' = (λ_ U).hom ≫ (ρ_ U).inv ≫ (j ⊗ₘ κ' (s' y)))
    (z : TensorProduct k V W) :
    (tensorVec κ κ' z ⊗ₘ j) ≫ (α_ _ _ _).hom ≫ A ◁ b' ≫ (α_ _ _ _).inv ≫ b ▷ A' ≫
        (α_ _ _ _).hom =
      (λ_ U).hom ≫ (ρ_ U).inv ≫ (j ⊗ₘ tensorVec κ κ' (TensorProduct.map s s' z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, MonoidalPreadditive.add_tensor,
      MonoidalPreadditive.tensor_add, Preadditive.add_comp, ha, hb, Preadditive.comp_add]
  | tmul x y =>
    have e1 : ((λ_ (𝟙_ C)).inv ≫ (κ x ⊗ₘ κ' y)) ⊗ₘ j =
        (λ_ (𝟙_ C)).inv ▷ U ≫ ((κ x ⊗ₘ κ' y) ⊗ₘ j) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    have e2 : κ x ⊗ₘ ((λ_ U).hom ≫ (ρ_ U).inv ≫ (j ⊗ₘ κ' (s' y))) =
        𝟙_ C ◁ ((λ_ U).hom ≫ (ρ_ U).inv) ≫ (κ x ⊗ₘ (j ⊗ₘ κ' (s' y))) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc]
    have e3 : ((λ_ U).hom ≫ (ρ_ U).inv ≫ (j ⊗ₘ κ (s x))) ⊗ₘ κ' (s' y) =
        ((λ_ U).hom ≫ (ρ_ U).inv) ▷ 𝟙_ C ≫ ((j ⊗ₘ κ (s x)) ⊗ₘ κ' (s' y)) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc]
    have e4 : j ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (κ (s x) ⊗ₘ κ' (s' y))) =
        U ◁ (λ_ (𝟙_ C)).inv ≫ (j ⊗ₘ (κ (s x) ⊗ₘ κ' (s' y))) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    rw [TensorProduct.map_tmul, tensorVec_tmul, tensorVec_tmul, e1, e4, Category.assoc,
      associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, hb',
      Category.comp_id, e2, Category.assoc, associator_inv_naturality_assoc, ← tensorHom_id b,
      tensorHom_comp_tensorHom_assoc, hb, Category.comp_id, e3, Category.assoc,
      associator_naturality]
    monoidal

/-- The tensor products of equivariant vectors are equivariant. -/
theorem IsEquivariant.tensor [MonoidalPreadditive C] [MonoidalLinear k C]
    (h : IsEquivariant γ Z r ι) (h' : IsEquivariant γ Z' r' ι') :
    IsEquivariant γ (Z ⊗ Z') (fun g => TensorProduct.map (r g) (r' g)) (tensorVec ι ι') :=
  fun g U hU X j => tensorVec_comp_exchange ι ι' j (h g U hU X j) (h' g U hU X j)

end Vectors

section Functor

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [HasFiniteBiproducts C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (γ : Grading G C)

/-- The multiple `V ⊗ 𝟙` of the unit object by a representation, as a central object. -/
def centralObj (V : Rep.FinDim k G) : DrinfeldCenter C :=
  .mk (repObjCarrier V) (exists_halfBraiding γ (isUnitMultiple_repVec V) V.obj.ρ).choose

/-- Its vectors are equivariant. -/
theorem isEquivariant_repVec (V : Rep.FinDim k G) :
    IsEquivariant γ (centralObj γ V) (fun g => V.obj.ρ g) (repVec C V) :=
  (exists_halfBraiding γ (isUnitMultiple_repVec V) V.obj.ρ).choose_spec

/-- The functor `V ↦ V ⊗ 𝟙` to the centre of a graded category. -/
def centralFunctor : Rep.FinDim k G ⥤ DrinfeldCenter C where
  obj := centralObj γ
  map {V W} f := DrinfeldCenter.homMk (repMap f) <|
    (isEquivariant_repVec γ V).comm (isEquivariant_repVec γ W) (isUnitMultiple_repVec V) _
      f.hom.hom.toLinearMap (repVec_comp_repMap f) fun g x => Rep.hom_comm_apply f.hom g x
  map_id V := DrinfeldCenter.hom_ext (repMap_id V)
  map_comp f f' := DrinfeldCenter.hom_ext (repMap_comp f f')

instance : (centralFunctor (k := k) γ).Additive where
  map_add {_ _ f f'} := DrinfeldCenter.hom_ext (repMap_add f f')

instance : (centralFunctor (k := k) γ).Linear k where
  map_smul f a := DrinfeldCenter.hom_ext (repMap_smul a f)

/-- An isomorphism of central objects from one of `C` that commutes with the half-braidings. -/
def isoMk {X Y : DrinfeldCenter C}
    (e : (DrinfeldCenter.forget C).obj X ≅ (DrinfeldCenter.forget C).obj Y)
    (comm : ∀ U : C, e.hom ▷ U ≫ (Y.halfBraiding U).hom = (X.halfBraiding U).hom ≫ U ◁ e.hom) :
    X ≅ Y :=
  haveI : IsIso ((DrinfeldCenter.forget C).map (DrinfeldCenter.homMk e.hom comm)) :=
    inferInstanceAs (IsIso e.hom)
  haveI := isIso_of_reflects_iso (DrinfeldCenter.homMk e.hom comm) (DrinfeldCenter.forget C)
  asIso (DrinfeldCenter.homMk e.hom comm)

/-- The functor `V ↦ V ⊗ 𝟙` to the centre is monoidal. -/
instance centralFunctorMonoidal : (centralFunctor (k := k) γ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoMk (Y := centralObj γ (𝟙_ (Rep.FinDim k G))) repεIso
        (isEquivariant_unitVec.comm (isEquivariant_repVec γ (𝟙_ _)) isUnitMultiple_unitVec _
          LinearMap.id (fun x => IsUnitMultiple.comp_compare_hom _ _ x) fun _ _ => rfl)
      μIso V W := isoMk (X := centralObj γ V ⊗ centralObj γ W) (Y := centralObj γ (V ⊗ W))
        (repμIso V W)
        (((isEquivariant_repVec γ V).tensor (isEquivariant_repVec γ W)).comm
          (isEquivariant_repVec γ (V ⊗ W))
          ((isUnitMultiple_repVec V).tensor (isUnitMultiple_repVec W)) _
          LinearMap.id (fun x => IsUnitMultiple.comp_compare_hom _ _ x) fun _ _ => rfl)
      μIso_hom_natural_left f W := DrinfeldCenter.hom_ext (repμIso_natural_left f W)
      μIso_hom_natural_right W f := DrinfeldCenter.hom_ext (repμIso_natural_right W f)
      associativity U V W := DrinfeldCenter.hom_ext (repμIso_associativity U V W)
      left_unitality V := DrinfeldCenter.hom_ext (repμIso_left_unitality V)
      right_unitality V := DrinfeldCenter.hom_ext (repμIso_right_unitality V) }

/-- The functor `V ↦ V ⊗ 𝟙` to the centre is braided. -/
instance centralFunctorBraided : (centralFunctor (k := k) γ).Braided where
  braided V W := DrinfeldCenter.hom_ext <| by
    have key : ∀ φ : repObjCarrier (C := C) V ⊗ repObjCarrier W ⟶
        repObjCarrier W ⊗ repObjCarrier V,
        (∀ x y, (repVec C V x ⊗ₘ repVec C W y) ≫ φ = (λ_ (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).inv ≫
          (repVec C W y ⊗ₘ repVec C V (V.obj.ρ 1⁻¹ x))) →
        (repμIso (C := C) V W).hom ≫ repMap (β_ V W).hom = φ ≫ (repμIso W V).hom := by
      refine fun φ hφ => repCarrier_tensor_hom_ext fun x y => ?_
      rw [repVec_tensor_comp_repμIso_assoc, repVec_comp_repMap,
        Rep.FinDim.braiding_hom_hom_tmul, reassoc_of% hφ x y, inv_one, map_one,
        Iso.inv_hom_id_assoc, ← unitors_inv_equal, Module.End.one_apply,
        repVec_tensor_comp_repμIso]
    exact key _ fun x y => isEquivariant_repVec γ V 1 _ γ.unit_mem _ (repVec C W y) x

omit [HasFiniteBiproducts C] in
/-- Morphisms from the unit object to a multiple of it that agree after the product with a
nonzero object are equal. -/
theorem eq_of_whiskerLeft_eq {V : Type*} [AddCommGroup V] [Module k V] {A U : C}
    {ι : V →ₗ[k] (𝟙_ C ⟶ A)} (h : IsUnitMultiple ι) (hU : ¬ IsZero U)
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) {f f' : 𝟙_ C ⟶ A}
    (hf : U ◁ f = U ◁ f') : f = f' := by
  obtain ⟨n, b, π, -, htot⟩ := h
  rw [← sub_eq_zero, ← Category.comp_id (f - f'), ← htot, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨a, ha⟩ := hunit.2 ((f - f') ≫ π i)
  replace ha : a • 𝟙 (𝟙_ C) = (f - f') ≫ π i :=
    (Algebra.algebraMap_eq_smul_one (A := End (𝟙_ C)) a).symm.trans ha
  have hsub : U ◁ (f - f') = 0 := (tensorLeft U).map_sub.trans (sub_eq_zero.2 hf)
  have h0 : a • 𝟙 (U ⊗ 𝟙_ C) = 0 := by
    rw [← MonoidalCategory.whiskerLeft_id, ← MonoidalLinear.whiskerLeft_smul, ha,
      MonoidalCategory.whiskerLeft_comp, hsub, zero_comp]
  have ha0 : a = 0 := by
    by_contra hne
    refine hU (IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 ?_) (ρ_ U).symm)
    rw [← one_smul k (𝟙 _), ← inv_mul_cancel₀ hne, mul_smul, h0, smul_zero]
  rw [← Category.assoc, ← ha, ha0, zero_smul, zero_comp]

/-- The functor `V ↦ V ⊗ 𝟙` to the centre is full for a faithful grading, and faithful. -/
theorem centralFunctor_fullyFaithful (hγ : γ.IsFaithful)
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    (centralFunctor (k := k) γ).Full ∧ (centralFunctor (k := k) γ).Faithful := by
  let T := GroupAction.trivial G C
  obtain ⟨hfull, hfaith⟩ := repFunctor_fullyFaithful (k := k) T hunit
  refine ⟨⟨fun {V W} c => ?_⟩, ⟨fun {V W f f'} h => (repFunctor (k := k) T).map_injective
    (Equivariant.hom_ext (congrArg (DrinfeldCenter.forget C).map h))⟩⟩
  obtain ⟨f, hf⟩ : ∃ f : repObjCarrier (C := C) V ⟶ repObjCarrier W,
    f = (DrinfeldCenter.forget C).map c := ⟨_, rfl⟩
  have hmove (g : G) (x : V.obj.V) (y : W.obj.V) (hy : repVec C W y = repVec C V x ≫ f) :
      repVec C W (W.obj.ρ g y) = repVec C V (V.obj.ρ g x) ≫ f := by
    obtain ⟨U, hU, hU0⟩ := hγ g⁻¹
    refine eq_of_whiskerLeft_eq (isUnitMultiple_repVec W) hU0 hunit ?_
    have key : ∀ (a : repObjCarrier (C := C) V ⊗ U ⟶ U ⊗ repObjCarrier V)
        (b : repObjCarrier (C := C) W ⊗ U ⟶ U ⊗ repObjCarrier W),
        (repVec C V x ⊗ₘ 𝟙 U) ≫ a =
          (λ_ U).hom ≫ (ρ_ U).inv ≫ (𝟙 U ⊗ₘ repVec C V (V.obj.ρ g⁻¹⁻¹ x)) →
        (repVec C W y ⊗ₘ 𝟙 U) ≫ b =
          (λ_ U).hom ≫ (ρ_ U).inv ≫ (𝟙 U ⊗ₘ repVec C W (W.obj.ρ g⁻¹⁻¹ y)) →
        f ▷ U ≫ b = a ≫ U ◁ f →
        U ◁ repVec C W (W.obj.ρ g y) = U ◁ (repVec C V (V.obj.ρ g x) ≫ f) := by
      intro a b h1 h2 h3
      have h4 := congrArg (repVec C V x ▷ U ≫ ·) h3
      simp only [tensorHom_id, id_tensorHom, inv_inv] at h1 h2
      simpa only [← comp_whiskerRight_assoc, ← hy, h2, reassoc_of% h1, cancel_epi,
        ← MonoidalCategory.whiskerLeft_comp] using h4
    exact key _ _ (isEquivariant_repVec γ V g⁻¹ U hU U (𝟙 U) x)
      (isEquivariant_repVec γ W g⁻¹ U hU U (𝟙 U) y)
      (hf ▸ DrinfeldCenter.halfBraiding_comm c U)
  have hf' : Equivariant.IsHom (repObj T V) (repObj T W) f := fun g =>
    (isUnitMultiple_repVec V).map_hom_ext (T.F g) fun x => by
      obtain ⟨y, hy⟩ := ((isUnitMultiple_repVec W).bijective hunit).2 (repVec C V x ≫ f)
      change (T.F g).map (repVec C V x) ≫ (T.F g).map f ≫ (repU T W g).hom =
        (T.F g).map (repVec C V x) ≫ (repU T V g).hom ≫ f
      rw [← Functor.map_comp_assoc, ← hy, map_repVec_comp_repU, map_repVec_comp_repU_assoc,
        hmove g x y hy]
  obtain ⟨φ, hφ⟩ := (repFunctor (k := k) T).map_surjective ⟨f, hf'⟩
  exact ⟨φ, DrinfeldCenter.hom_ext ((congrArg Subtype.val hφ).trans hf)⟩

end Functor

/-- A multiple of the unit object is a direct sum of copies of it. -/
theorem exists_bicone {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] {V : Type*} [AddCommGroup V] [Module k V] {A : C}
    {ι : V →ₗ[k] (𝟙_ C ⟶ A)} (h : IsUnitMultiple ι) :
    ∃ (n : ℕ) (b : Bicone fun _ : Fin n => 𝟙_ C), b.pt = A ∧ Nonempty b.IsBilimit := by
  obtain ⟨n, b, π, hπ, htot⟩ := h
  exact ⟨n, ⟨A, π, fun i => ι (b i), fun i j => by simp [hπ]⟩, rfl, ⟨isBilimitOfTotal _ htot⟩⟩

/-- **The centre of a `G`-extension contains `Rep(G)`**: a braided linear functor from the
representations of `G` to the centre is full and faithful, and its values are direct sums of copies
of the unit object, with half-braidings of their own. -/
theorem exists_rep_center {k : Type w} [Field k] {G : Type w} [Group G]
    {C : FinTensorCat.{w, w, w + 1} k} (E : GradedExtension C G) :
    ∃ (F : Rep.FinDim k G ⥤ DrinfeldCenter E.total.carrier) (_ : F.Braided),
      F.Additive ∧ F.Linear k ∧ F.Full ∧ F.Faithful ∧
        ∀ V, ∃ (n : ℕ) (b : Bicone fun _ : Fin n => 𝟙_ E.total.carrier),
          b.pt = (DrinfeldCenter.forget E.total.carrier).obj (F.obj V) ∧
            Nonempty b.IsBilimit := by
  have := IsLocallyFinite.hasFiniteBiproducts k E.total.carrier
  obtain ⟨hfull, hfaith⟩ := centralFunctor_fullyFaithful (k := k) E.grading E.isFaithful
    E.isFusion.unit_end
  exact ⟨centralFunctor E.grading, inferInstance, inferInstance, inferInstance, hfull, hfaith,
    fun V => exists_bicone (isUnitMultiple_repVec V)⟩

end Checks.ExtensionCentre
