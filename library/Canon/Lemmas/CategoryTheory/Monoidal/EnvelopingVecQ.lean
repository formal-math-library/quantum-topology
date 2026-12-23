import Canon.CategoryTheory.Bicategory.FullyDualizable
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The finite-dimensional rational vector spaces as their own enveloping category

The category `V` of finite-dimensional rational vector spaces is a Deligne tensor product of
itself with itself, by the tensor product functor: a functor of two variables on `V`, linear in
each, is determined by its restriction to the pairs `(X, 𝟙)`, because every object is a finite
direct sum of copies of the unit object. With the symmetry, this makes `V` an enveloping
category of itself (`EnvelopingVecQ.envelopingV`), and the action of `V` on itself by the tensor
product is the bimodule action for this structure, by the natural isomorphism
`EnvelopingVecQ.bimIso`.
-/

namespace EnvelopingVecQ

open CategoryTheory MonoidalCategory

noncomputable section

/-- The category of finite-dimensional rational vector spaces. -/
abbrev V := FGModuleCat.{0} ℚ

/-- The scalar by which an endomorphism of the unit object, the line `ℚ`, acts: its value
at `1`. -/
def scal (c : 𝟙_ V ⟶ 𝟙_ V) : ℚ := c.hom.hom (1 : ℚ)

/-- The linear map under a finite sum of morphisms is the sum of the linear maps under the
morphisms. -/
theorem hom_hom_sum {X Y : V} {ι : Type} (S : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ S, f i).hom.hom = ∑ i ∈ S, (f i).hom.hom := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-- An endomorphism of the unit object is its scalar times the identity. -/
theorem eq_scal_smul (c : 𝟙_ V ⟶ 𝟙_ V) : c = scal c • 𝟙 _ := by
  apply FGModuleCat.hom_ext; apply LinearMap.ext; intro (x : ℚ)
  change c.hom.hom x = scal c • x
  have : x = x • (1 : ℚ) := by simp
  rw [this, map_smul]; simp [scal, mul_comm]

/-- The morphism from the unit object to `Y` that sends `1` to the `i`-th vector of the chosen
basis of `Y`. -/
def bι (Y : V) (i : Fin (Module.finrank ℚ Y)) : 𝟙_ V ⟶ Y :=
  ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ Y (Module.finBasis ℚ Y i)))

/-- The `i`-th coordinate of `Y` in its chosen basis, a morphism to the unit object. -/
def bπ (Y : V) (i : Fin (Module.finrank ℚ Y)) : Y ⟶ 𝟙_ V :=
  ObjectProperty.homMk (ModuleCat.ofHom ((Module.finBasis ℚ Y).coord i))

/-- The identity of `Y` is the sum, over the chosen basis, of the coordinates followed by the
basis vectors. -/
theorem sum_bπ_bι (Y : V) : ∑ i, bπ Y i ≫ bι Y i = 𝟙 Y := by
  ext y
  rw [hom_hom_sum]
  simp only [LinearMap.sum_apply]
  change ∑ i, (Module.finBasis ℚ Y).coord i y • Module.finBasis ℚ Y i = y
  exact (Module.finBasis ℚ Y).sum_repr y

/-- The `j`-th coordinate of the `i`-th basis vector is the identity of the unit object when
`i = j` and zero otherwise. -/
theorem bι_bπ (Y : V) (i j) : bι Y i ≫ bπ Y j = if i = j then 𝟙 _ else 0 := by
  apply FGModuleCat.hom_ext; apply LinearMap.ext; intro (x : ℚ)
  change ((Module.finBasis ℚ Y).coord j) (x • Module.finBasis ℚ Y i) = _
  split_ifs with h
  · subst h; simp
  · simp [h]

/-- A morphism from `Y` to the unit object is the combination of the coordinates of `Y` whose
coefficients are its values on the basis vectors. -/
theorem eq_sum_bπ {Y : V} (g : Y ⟶ 𝟙_ V) : g = ∑ i, scal (bι Y i ≫ g) • bπ Y i := by
  conv_lhs => rw [← Category.id_comp g, ← sum_bπ_bι, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Category.assoc]
  nth_rw 1 [eq_scal_smul (bι Y i ≫ g)]
  rw [Linear.comp_smul, Category.comp_id]

/-- A morphism from the unit object to `Y` is the combination of the basis vectors of `Y`
whose coefficients are its coordinates. -/
theorem eq_sum_bι {Y : V} (g : 𝟙_ V ⟶ Y) : g = ∑ j, scal (g ≫ bπ Y j) • bι Y j := by
  conv_lhs => rw [← Category.comp_id g, ← sum_bπ_bι, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Category.assoc]
  nth_rw 1 [eq_scal_smul (g ≫ bπ Y i)]
  rw [Linear.smul_comp, Category.id_comp]

section Deligne
variable {A : Type 1} [Category.{0} A] [Preadditive A] (F : V ⥤ V ⥤ A)

/-- For a functor `F` of two variables, the morphism from the value of `F` at `(X ⊗ Y, 𝟙)` to
its value at `(X, Y)` that moves `Y` from the first variable to the second, one basis vector of
`Y` at a time. -/
def Φ (X Y : V) : (F.flip.obj (𝟙_ V)).obj (X ⊗ Y) ⟶ (F.obj X).obj Y :=
  ∑ i, (F.flip.obj (𝟙_ V)).map (X ◁ bπ Y i ≫ (ρ_ X).hom) ≫ (F.obj X).map (bι Y i)

/-- For a functor `F` of two variables, the morphism from the value of `F` at `(X, Y)` to its
value at `(X ⊗ Y, 𝟙)` that moves `Y` from the second variable to the first, one basis vector of
`Y` at a time. -/
def Ψ (X Y : V) : (F.obj X).obj Y ⟶ (F.flip.obj (𝟙_ V)).obj (X ⊗ Y) :=
  ∑ i, (F.obj X).map (bπ Y i) ≫ (F.flip.obj (𝟙_ V)).map ((ρ_ X).inv ≫ X ◁ bι Y i)

/-- The morphisms `Φ` are natural in the first variable. -/
theorem Φ_natX {X X' : V} (g : X ⟶ X') (Y : V) :
    (F.flip.obj (𝟙_ V)).map (g ▷ Y) ≫ Φ F X' Y = Φ F X Y ≫ (F.map g).app Y := by
  simp only [Φ, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← _root_.CategoryTheory.Functor.map_comp_assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality,
    show X ◁ bπ Y i ≫ (ρ_ X).hom ≫ g = (X ◁ bπ Y i ≫ (ρ_ X).hom) ≫ g by
      simp only [Category.assoc], _root_.CategoryTheory.Functor.map_comp_assoc]
  congr 1
  exact ((F.map g).naturality (bι Y i)).symm

variable [∀ X, (F.obj X).Additive] [∀ Y, (F.flip.obj Y).Additive]

/-- For a functor additive in each variable, `Φ` followed by `Ψ` is the identity. -/
theorem Φ_Ψ (X Y : V) : Φ F X Y ≫ Ψ F X Y = 𝟙 _ := by
  simp only [Φ, Ψ, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  simp only [← _root_.CategoryTheory.Functor.map_comp_assoc, bι_bπ]
  simp only [apply_ite (F.obj X).map, _root_.CategoryTheory.Functor.map_zero, ite_comp,
    Limits.zero_comp, comp_ite, Limits.comp_zero]
  simp only [(F.obj X).map_id, Category.id_comp, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, ← _root_.CategoryTheory.Functor.map_comp]
  rw [← _root_.CategoryTheory.Functor.map_sum, ← (F.flip.obj (𝟙_ V)).map_id]
  congr 1
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← whiskerLeft_sum, sum_bπ_bι, MonoidalCategory.whiskerLeft_id]

/-- For a functor additive in each variable, `Ψ` followed by `Φ` is the identity. -/
theorem Ψ_Φ (X Y : V) : Ψ F X Y ≫ Φ F X Y = 𝟙 _ := by
  simp only [Φ, Ψ, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  have h (i j) : (F.flip.obj (𝟙_ V)).map ((ρ_ X).inv ≫ X ◁ bι Y i) ≫
      (F.flip.obj (𝟙_ V)).map (X ◁ bπ Y j ≫ (ρ_ X).hom) = if i = j then 𝟙 _ else 0 := by
    rw [← _root_.CategoryTheory.Functor.map_comp]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, bι_bπ]
    split_ifs
    · simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id,
        _root_.CategoryTheory.Functor.map_id]
    · simp only [MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero,
        _root_.CategoryTheory.Functor.map_zero]
  simp only [reassoc_of% h, ite_comp, Category.id_comp, Limits.zero_comp, comp_ite,
    Limits.comp_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    ← _root_.CategoryTheory.Functor.map_comp]
  rw [← _root_.CategoryTheory.Functor.map_sum, sum_bπ_bι, _root_.CategoryTheory.Functor.map_id]

variable [Linear ℚ A] [∀ X, (F.obj X).Linear ℚ] [∀ Y, (F.flip.obj Y).Linear ℚ]

/-- For a functor linear in each variable, the morphisms `Φ` are natural in the second
variable. -/
theorem Φ_natY (X : V) {Y Y' : V} (f : Y ⟶ Y') :
    (F.flip.obj (𝟙_ V)).map (X ◁ f) ≫ Φ F X Y' = Φ F X Y ≫ (F.obj X).map f := by
  simp only [Φ, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  have h1 (j) : (F.flip.obj (𝟙_ V)).map (X ◁ f) ≫
      (F.flip.obj (𝟙_ V)).map (X ◁ bπ Y' j ≫ (ρ_ X).hom) = ∑ i,
        scal (bι Y i ≫ f ≫ bπ Y' j) • (F.flip.obj (𝟙_ V)).map (X ◁ bπ Y i ≫ (ρ_ X).hom) := by
    rw [← _root_.CategoryTheory.Functor.map_comp, ← MonoidalCategory.whiskerLeft_comp_assoc]
    conv_lhs => rw [eq_sum_bπ (f ≫ bπ Y' j)]
    simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
      Preadditive.sum_comp, Linear.smul_comp, _root_.CategoryTheory.Functor.map_sum,
      _root_.CategoryTheory.Functor.map_smul]
  have h2 (i) : (F.obj X).map (bι Y i) ≫ (F.obj X).map f =
      ∑ j, scal (bι Y i ≫ f ≫ bπ Y' j) • (F.obj X).map (bι Y' j) := by
    rw [← _root_.CategoryTheory.Functor.map_comp]
    conv_lhs => rw [eq_sum_bι (bι Y i ≫ f)]
    simp only [_root_.CategoryTheory.Functor.map_sum, _root_.CategoryTheory.Functor.map_smul,
      Category.assoc]
  simp only [← Category.assoc, h1]
  simp only [Category.assoc, h2, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
    Linear.comp_smul]
  exact Finset.sum_comm

end Deligne

section FF
variable {A : Type 1} [Category.{0} A] [Preadditive A] {G G' : V ⥤ A} [G.Additive]

/-- A natural transformation between functors `Y ↦ G (X ⊗ Y)` and `Y ↦ G' (X ⊗ Y)`, with `G`
additive, is determined by its component at the unit object. -/
theorem app_eq_sum (X : V) (θ : tensorLeft X ⋙ G ⟶ tensorLeft X ⋙ G') (Y : V) :
    θ.app Y = ∑ i, G.map (X ◁ bπ Y i) ≫ θ.app (𝟙_ V) ≫ G'.map (X ◁ bι Y i) := by
  have h (i) : G.map (X ◁ bι Y i) ≫ θ.app Y = θ.app (𝟙_ V) ≫ G'.map (X ◁ bι Y i) :=
    θ.naturality (bι Y i)
  simp only [← h]
  simp only [← _root_.CategoryTheory.Functor.map_comp_assoc, ← MonoidalCategory.whiskerLeft_comp]
  rw [← Preadditive.sum_comp, ← _root_.CategoryTheory.Functor.map_sum, ← whiskerLeft_sum,
    sum_bπ_bι, MonoidalCategory.whiskerLeft_id, _root_.CategoryTheory.Functor.map_id,
    Category.id_comp]

/-- The unit constraint of `X ⊗ 𝟙` is inverse to the inverse unit constraint of `X` tensored
with the unit object. -/
theorem rho_tensor_unit' (X : V) : (ρ_ X).inv ▷ 𝟙_ V ≫ (ρ_ (X ⊗ 𝟙_ V)).hom = 𝟙 _ := by
  monoidal

/-- A natural transformation between the functors of two variables `(X, Y) ↦ G (X ⊗ Y)` and
`(X, Y) ↦ G' (X ⊗ Y)` gives a natural transformation from `G` to `G'`, by its components at the
pairs `(X, 𝟙)`. -/
def descNat (t : curriedTensor V ⋙ (Functor.whiskeringRight V V A).obj G ⟶
    curriedTensor V ⋙ (Functor.whiskeringRight V V A).obj G') : G ⟶ G' where
  app X := G.map (ρ_ X).inv ≫ (t.app X).app (𝟙_ V) ≫ G'.map (ρ_ X).hom
  naturality X X' f := by
    have h := congr_arg (fun θ => θ.app (𝟙_ V)) (t.naturality f)
    simp only [NatTrans.comp_app] at h
    change G.map (f ▷ 𝟙_ V) ≫ _ = _ ≫ G'.map (f ▷ 𝟙_ V) at h
    rw [← _root_.CategoryTheory.Functor.map_comp_assoc, rightUnitor_inv_naturality,
      _root_.CategoryTheory.Functor.map_comp_assoc, reassoc_of% h, Category.assoc, Category.assoc,
      ← _root_.CategoryTheory.Functor.map_comp, ← _root_.CategoryTheory.Functor.map_comp,
      rightUnitor_naturality]

/-- The natural transformation `descNat t` gives `t` back on the functors of two variables. -/
theorem descNat_spec [G'.Additive] (t : curriedTensor V ⋙ (Functor.whiskeringRight V V A).obj G ⟶
    curriedTensor V ⋙ (Functor.whiskeringRight V V A).obj G') :
    Functor.whiskerLeft (curriedTensor V) ((Functor.whiskeringRight V V A).map (descNat t)) =
      t := by
  ext X Y
  change (descNat t).app (X ⊗ Y) = (t.app X).app Y
  refine (app_eq_sum X (Functor.whiskerLeft (tensorLeft X) (descNat t)) Y).trans ?_
  rw [app_eq_sum X (t.app X) Y]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  change G.map (ρ_ (X ⊗ 𝟙_ V)).inv ≫ (t.app (X ⊗ 𝟙_ V)).app (𝟙_ V) ≫
    G'.map (ρ_ (X ⊗ 𝟙_ V)).hom = _
  have h := congr_arg (fun θ => θ.app (𝟙_ V)) (t.naturality (ρ_ X).inv)
  simp only [NatTrans.comp_app] at h
  change G.map ((ρ_ X).inv ▷ 𝟙_ V) ≫ _ = _ ≫ G'.map ((ρ_ X).inv ▷ 𝟙_ V) at h
  have e : (ρ_ (X ⊗ 𝟙_ V)).inv = (ρ_ X).inv ▷ 𝟙_ V := by monoidal
  rw [e, reassoc_of% h, ← _root_.CategoryTheory.Functor.map_comp, rho_tensor_unit',
    _root_.CategoryTheory.Functor.map_id, Category.comp_id]

end FF

/-- Tensoring on the left with a finite-dimensional rational vector space is linear and right
exact. -/
theorem isRightExactLinear_tensorLeft (X : V) : (tensorLeft X).IsRightExactLinear ℚ :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Tensoring on the left with `Y` is isomorphic to tensoring on the right with `Y`, by the
symmetry. -/
def tensorRightIsoLeft (Y : V) : tensorLeft Y ≅ tensorRight Y :=
  NatIso.ofComponents (fun X => β_ Y X) (fun f => BraidedCategory.braiding_naturality_right Y f)

/-- Tensoring on the right with a finite-dimensional rational vector space has a right
adjoint. -/
theorem isLeftAdjoint_tensorRight (Y : V) : (tensorRight Y).IsLeftAdjoint :=
  Functor.isLeftAdjoint_of_iso (tensorRightIsoLeft Y)

/-- Tensoring on the right with a finite-dimensional rational vector space is linear and right
exact. -/
theorem isRightExactLinear_tensorRight (Y : V) : (tensorRight Y).IsRightExactLinear ℚ :=
  have := isLeftAdjoint_tensorRight Y
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The category of finite-dimensional rational vector spaces is a Deligne tensor product of
itself with itself, by the tensor product functor. -/
def deligneV : DeligneTensorProduct ℚ V V V where
  tensor := curriedTensor V
  tensor_left X := isRightExactLinear_tensorLeft X
  tensor_right Y := isRightExactLinear_tensorRight Y
  essSurj A _ _ _ F hF hF' := by
    have : ∀ X, (F.obj X).Additive := fun X => (hF X).1
    have : ∀ X, (F.obj X).Linear ℚ := fun X => (hF X).2.1
    have : ∀ Y, (F.flip.obj Y).Additive := fun Y => (hF' Y).1
    have : ∀ Y, (F.flip.obj Y).Linear ℚ := fun Y => (hF' Y).2.1
    refine ⟨F.flip.obj (𝟙_ V), hF' _, ⟨NatIso.ofComponents (fun X => NatIso.ofComponents
      (fun Y => Iso.mk (Φ F X Y) (Ψ F X Y) (Φ_Ψ F X Y) (Ψ_Φ F X Y))
        (fun f => Φ_natY F X f)) (fun g => ?_)⟩⟩
    ext Y
    exact Φ_natX F g Y
  fullyFaithful A _ _ _ G G' hG hG' := by
    have : G.Additive := hG.1
    have : G'.Additive := hG'.1
    refine ⟨fun η η' h => ?_, fun t => ⟨descNat t, descNat_spec t⟩⟩
    ext X
    have h' := congr_arg (fun θ => (θ.app X).app (𝟙_ V)) h
    change η.app (X ⊗ 𝟙_ V) = η'.app (X ⊗ 𝟙_ V) at h'
    rw [← cancel_epi (G.map (ρ_ X).hom), η.naturality, η'.naturality, h']

/-- On the product of `V` with its monoidal opposite, the tensor product functor is the
uncurried form of the curried tensor product. -/
def uncurryIso : Functor.prod (𝟭 V) (unmopFunctor V) ⋙ tensor V ≅
    Functor.prod (𝟭 V) (unmopFunctor V) ⋙ Functor.uncurry.obj (curriedTensor V) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact MonoidalCategory.tensorHom_def _ _)

/-- The category of finite-dimensional rational vector spaces is an enveloping category of
itself: the tensor product functor is monoidal on the product of `V` with its monoidal opposite,
by the symmetry. -/
def envelopingV : EnvelopingCategory ℚ V V where
  toDeligneTensorProduct := deligneV
  tensorMonoidal := Functor.Monoidal.transport uncurryIso
  tensorLeft_rightExact X := isRightExactLinear_tensorLeft X
  tensorRight_rightExact X := isRightExactLinear_tensorRight X

/-- The tensorator of the enveloping structure of the vector spaces: the interchange of the
middle factors, followed by the symmetry on the last two factors. -/
theorem envelopingV_μ (X Y X' Y' : V) : letI := envelopingV.tensorMonoidal
    Functor.LaxMonoidal.μ (Functor.prod (𝟭 V) (unmopFunctor V) ⋙
      Functor.uncurry.obj envelopingV.tensor) (X, MonoidalOpposite.mop Y)
        (X', MonoidalOpposite.mop Y') = tensorμ X Y X' Y' ≫ (X ⊗ X') ◁ (β_ Y Y').hom := by
  refine (Functor.Monoidal.transport_μ uncurryIso _ _).trans ?_
  simp only [uncurryIso, NatIso.ofComponents_inv_app, NatIso.ofComponents_hom_app, Iso.refl_inv,
    Iso.refl_hom, Category.comp_id, Functor.LaxMonoidal.comp_μ, tensor_μ]
  change (𝟙 (X ⊗ Y) ⊗ₘ 𝟙 (X' ⊗ Y')) ≫ tensorμ X Y X' Y' ≫ (𝟙 (X ⊗ X') ⊗ₘ (β_ Y Y').hom) = _
  rw [id_tensorHom_id, Category.id_comp, id_tensorHom]

/-- The unit comparison of the enveloping structure of the vector spaces is the inverse unit
constraint of the unit object. -/
theorem envelopingV_ε : letI := envelopingV.tensorMonoidal
    Functor.LaxMonoidal.ε (Functor.prod (𝟭 V) (unmopFunctor V) ⋙
      Functor.uncurry.obj envelopingV.tensor) = (λ_ (𝟙_ V)).inv := by
  refine (Functor.Monoidal.transport_ε uncurryIso).trans ?_
  simp only [uncurryIso, NatIso.ofComponents_hom_app, Iso.refl_hom, Category.comp_id,
    Functor.LaxMonoidal.comp_ε, tensor_ε]
  change _ ≫ (𝟙 (𝟙_ V) ⊗ₘ 𝟙 (𝟙_ V)) = _
  rw [id_tensorHom_id, Category.comp_id]

/-- The isomorphism `(X ⊗ Y) ⊗ W ≅ (X ⊗ W) ⊗ Y` that exchanges the last two factors. -/
def bim (X Y W : V) : (X ⊗ Y) ⊗ W ≅ (X ⊗ W) ⊗ Y :=
  α_ X Y W ≪≫ whiskerLeftIso X (β_ Y W) ≪≫ (α_ X W Y).symm

/-- The exchange of the last two factors is natural in the third factor. -/
theorem bim_natW (X Y : V) {W W' : V} (f : W ⟶ W') :
    (X ⊗ Y) ◁ f ≫ (bim X Y W').hom = (bim X Y W).hom ≫ (X ◁ f) ▷ Y := by
  apply FGModuleCat.hom_ext
  apply TensorProduct.ext_threefold
  intro x y w
  rfl

/-- The exchange of the last two factors is natural in the second factor. -/
theorem bim_natY (X : V) {Y Y' : V} (f : Y ⟶ Y') (W : V) :
    (X ◁ f) ▷ W ≫ (bim X Y' W).hom = (bim X Y W).hom ≫ (X ⊗ W) ◁ f := by
  apply FGModuleCat.hom_ext
  apply TensorProduct.ext_threefold
  intro x y w
  rfl

/-- The exchange of the last two factors is natural in the first factor. -/
theorem bim_natX {X X' : V} (f : X ⟶ X') (Y W : V) :
    (f ▷ Y) ▷ W ≫ (bim X' Y W).hom = (bim X Y W).hom ≫ (f ▷ W) ▷ Y := by
  apply FGModuleCat.hom_ext
  apply TensorProduct.ext_threefold
  intro x y w
  rfl

/-- The exchange of the last two factors carries the associativity constraint of the action by
the tensor product to the associativity constraints of the vector spaces, along the tensorator
of the enveloping structure. -/
theorem bim_assoc (X Y X' Y' W : V) :
    (tensorμ X Y X' Y' ≫ (X ⊗ X') ◁ (β_ Y Y').hom) ▷ W ≫ (bim (X ⊗ X') (Y' ⊗ Y) W).hom ≫
      (α_ ((X ⊗ X') ⊗ W) Y' Y).inv ≫ ((α_ X X' W).hom ▷ Y' ≫ (α_ X (X' ⊗ W) Y').hom) ▷ Y =
    (α_ (X ⊗ Y) (X' ⊗ Y') W).hom ≫ (X ⊗ Y) ◁ (bim X' Y' W).hom ≫
      (bim X Y ((X' ⊗ W) ⊗ Y')).hom := by
  apply FGModuleCat.hom_ext
  apply TensorProduct.ext
  apply TensorProduct.ext_fourfold'
  intro x y x' y'
  apply LinearMap.ext
  intro w
  rfl

/-- The exchange of the last two factors carries the unit constraint of the action by the
tensor product to the unit constraints of the vector spaces. -/
theorem bim_unit (W : V) :
    (λ_ (𝟙_ V)).inv ▷ W ≫ (bim (𝟙_ V) (𝟙_ V) W).hom ≫ (ρ_ _).hom ≫ (λ_ W).hom = (λ_ W).hom := by
  have hβ : (β_ (𝟙_ V) W).hom = (λ_ W).hom ≫ (ρ_ W).inv := by
    rw [← braiding_rightUnitor, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [bim, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, hβ]
  monoidal

/-- The exchanges of the last two factors, as an isomorphism of functors of three variables:
the object `X ⊗ Y` of the enveloping category acts on `W` as `(X ⊗ W) ⊗ Y`. -/
def bimIso : envelopingV.tensor ⋙ (Functor.whiskeringRight V V (V ⥤ V)).obj
      (MonoidalLeftAction.curriedAction V V) ≅
    curriedTensor V ⋙ Functor.whiskeringLeft V V V ⋙
      (Functor.whiskeringLeft V (V ⥤ V) (V ⥤ V)).obj (curriedTensor V).flip :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun Y => NatIso.ofComponents
    (fun W => bim X Y W) (fun f => bim_natW X Y f))
    (fun f => NatTrans.ext (funext fun W => bim_natY X f W)))
    (fun f => NatTrans.ext (funext fun Y => NatTrans.ext (funext fun W => bim_natX f Y W)))

/-- The action of the finite-dimensional rational vector spaces on themselves by the tensor
product has internal Homs: tensoring with a finite-dimensional vector space has a right
adjoint. -/
theorem hasInternalHom : MonoidalLeftAction.HasInternalHom V V where
  isLeftAdjoint_actionRight m :=
    Functor.isLeftAdjoint_of_iso (F := tensorLeft m)
      (NatIso.ofComponents (fun X => β_ m X)
        (fun f => BraidedCategory.braiding_naturality_right m f))

end

end EnvelopingVecQ
