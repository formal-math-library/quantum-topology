/-
Tests for the external tensor product of linear categories.
-/
import Canon.CategoryTheory.Linear.ExternalTensor
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

namespace CategoryTheory.ExternalTensorSanity

universe w w' v v₂ u₁ u₂ u

open CategoryTheory Limits TensorProduct

section General

variable (R : Type w) [CommRing R] {A : Type u₁} [Category.{v} A] [Preadditive A] [Linear R A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear R B]

/-- The pair `(M, M')` as an object of the external tensor product: the family of pairs with
one member. -/
def pair (M : A) (M' : B) : Linear.externalTensor R A B :=
  ⟨PUnit, fun _ => (Linear.TensorPair.mk M M' : Linear.TensorPair R A B)⟩

/-- The morphism `f ⊗ f'` between two pairs, as a morphism of the external tensor product: the
matrix with the one entry `f ⊗ f'`. -/
noncomputable def pairHom {M N : A} {M' N' : B} (f : M ⟶ N) (f' : M' ⟶ N') :
    pair R M M' ⟶ pair R N N' :=
  (Mat_.embedding (Linear.TensorPair R A B)).map (Linear.TensorPair.homMk f f')

/-- Characterisation: in the category of pairs the morphisms `f ⊗ f'` are composed factor by
factor, in the order of the arguments. -/
theorem homMk_comp {M N P : A} {M' N' P' : B} (f : M ⟶ N) (g : N ⟶ P) (f' : M' ⟶ N')
    (g' : N' ⟶ P') :
    (Linear.TensorPair.homMk f f' : (Linear.TensorPair.mk M M' : Linear.TensorPair R A B) ⟶ _) ≫
      Linear.TensorPair.homMk g g' = Linear.TensorPair.homMk (f ≫ g) (f' ≫ g') :=
  Linear.TensorPair.comp_tmul (Linear.TensorPair.mk M M') (Linear.TensorPair.mk N N')
    (Linear.TensorPair.mk P P') f f' g g'

/-- Characterisation: in the external tensor product the morphisms `f ⊗ f'` between pairs are
composed factor by factor: `(f ⊗ f') ≫ (g ⊗ g') = (f ≫ g) ⊗ (f' ≫ g')`. -/
theorem pairHom_comp {M N P : A} {M' N' P' : B} (f : M ⟶ N) (g : N ⟶ P) (f' : M' ⟶ N')
    (g' : N' ⟶ P') :
    pairHom R f f' ≫ pairHom R g g' = pairHom R (f ≫ g) (f' ≫ g') := by
  have h := (Mat_.embedding (Linear.TensorPair R A B)).map_comp
    (Linear.TensorPair.homMk f f') (Linear.TensorPair.homMk g g')
  rw [homMk_comp] at h
  exact h.symm

/-- Characterisation: the identity of a pair is the tensor of the two identities. -/
theorem pairHom_id (M : A) (M' : B) : pairHom R (𝟙 M) (𝟙 M') = 𝟙 (pair R M M') :=
  (Mat_.embedding (Linear.TensorPair R A B)).map_id _

/-- Characterisation: the morphism `f ⊗ f'` is additive in each of `f` and `f'`. -/
theorem pairHom_add {M N : A} {M' N' : B} (f g : M ⟶ N) (f' g' : M' ⟶ N') :
    pairHom R (f + g) f' = pairHom R f f' + pairHom R g f' ∧
      pairHom R f (f' + g') = pairHom R f f' + pairHom R f g' := by
  constructor
  · refine Mat_.hom_ext _ _ fun i j => ?_
    exact TensorProduct.add_tmul (R := R) f g f'
  · refine Mat_.hom_ext _ _ fun i j => ?_
    exact TensorProduct.tmul_add (R := R) f f' g'

/-- Characterisation: the tensor product is taken over `R`: a scalar moves from one factor of
`f ⊗ f'` to the other, and out of the tensor. -/
theorem pairHom_smul {M N : A} {M' N' : B} (r : R) (f : M ⟶ N) (f' : M' ⟶ N') :
    pairHom R (r • f) f' = r • pairHom R f f' ∧ pairHom R f (r • f') = r • pairHom R f f' := by
  constructor
  · refine Mat_.hom_ext _ _ fun i j => ?_
    exact (TensorProduct.smul_tmul' (R := R) r f f').symm
  · refine Mat_.hom_ext _ _ fun i j => ?_
    exact TensorProduct.tmul_smul (R := R) r f f'

/-- The entry of a morphism between two pairs, as a linear equivalence. -/
noncomputable def pairHomEquiv (M N : A) (M' N' : B) :
    (pair R M M' ⟶ pair R N N') ≃ₗ[R] (M ⟶ N) ⊗[R] (M' ⟶ N') where
  toFun φ := φ PUnit.unit PUnit.unit
  invFun t := (Mat_.embedding (Linear.TensorPair R A B)).map
    (t : Linear.TensorPair.mk M M' ⟶ Linear.TensorPair.mk N N')
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Characterisation: the morphisms between two pairs are the universal target of the bilinear
maps on the two morphism modules: a bilinear map `β` factors through exactly one linear map
sending each `f ⊗ f'` to `β f f'`. -/
theorem pairHom_universal {M N : A} {M' N' : B} {P : Type w'} [AddCommGroup P] [Module R P]
    (β : (M ⟶ N) →ₗ[R] (M' ⟶ N') →ₗ[R] P) :
    ∃! φ : (pair R M M' ⟶ pair R N N') →ₗ[R] P, ∀ f f', φ (pairHom R f f') = β f f' := by
  refine ⟨(TensorProduct.lift β).comp (pairHomEquiv R M N M' N').toLinearMap, fun f f' => ?_,
    fun ψ hψ => ?_⟩
  · exact TensorProduct.lift.tmul f f'
  · have h : ψ.comp (pairHomEquiv R M N M' N').symm.toLinearMap = TensorProduct.lift β :=
      TensorProduct.ext' fun f f' => (hψ f f').trans (TensorProduct.lift.tmul f f').symm
    rw [← h]
    exact LinearMap.ext fun φ => rfl

variable (A B) in
/-- Characterisation: the external tensor product has finite direct sums (in particular a zero
object, the empty family of pairs). -/
theorem hasFiniteBiproducts : HasFiniteBiproducts (Linear.externalTensor R A B) :=
  inferInstanceAs (HasFiniteBiproducts (Mat_ (Linear.TensorPair R A B)))

/-- Every object of a matrix category is the direct sum of the members of its family. -/
theorem mat_biproduct {C : Type u} [Category.{v} C] [Preadditive C] (X : Mat_ C) :
    ∃ (ι : ∀ i : X.ι, (Mat_.embedding C).obj (X.X i) ⟶ X)
      (π : ∀ i : X.ι, X ⟶ (Mat_.embedding C).obj (X.X i)),
      (∀ i, ι i ≫ π i = 𝟙 _) ∧ (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧ ∑ i, π i ≫ ι i = 𝟙 X := by
  classical
  refine ⟨fun i => biproduct.ι (fun i => (Mat_.embedding C).obj (X.X i)) i ≫
      X.isoBiproductEmbedding.inv,
    fun i => X.isoBiproductEmbedding.hom ≫
      biproduct.π (fun i => (Mat_.embedding C).obj (X.X i)) i,
    fun i => ?_, fun i j hij => ?_, ?_⟩
  · rw [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self]
  · rw [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_ne _ hij]
  · have h : ∀ i : X.ι, (X.isoBiproductEmbedding.hom ≫ biproduct.π _ i) ≫
        biproduct.ι (fun i => (Mat_.embedding C).obj (X.X i)) i ≫ X.isoBiproductEmbedding.inv =
        X.isoBiproductEmbedding.hom ≫ (biproduct.π _ i ≫
          biproduct.ι (fun i => (Mat_.embedding C).obj (X.X i)) i) ≫
          X.isoBiproductEmbedding.inv := fun i => by
      simp only [Category.assoc]
    rw [Finset.sum_congr rfl fun i _ => h i, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      biproduct.total, Category.id_comp, Iso.hom_inv_id]

/-- Characterisation: every object of the external tensor product is a finite direct sum of
pairs: it is generated under direct sums by the pairs `(M, M')`. -/
theorem exists_biproduct_pairs (X : Linear.externalTensor R A B) :
    ∃ (I : Type) (_ : Fintype I) (M : I → A) (M' : I → B)
      (ι : ∀ i, pair R (M i) (M' i) ⟶ X) (π : ∀ i, X ⟶ pair R (M i) (M' i)),
      (∀ i, ι i ≫ π i = 𝟙 _) ∧ (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧ ∑ i, π i ≫ ι i = 𝟙 X := by
  obtain ⟨ι, π, h1, h2, h3⟩ := mat_biproduct (C := Linear.TensorPair R A B) X
  exact ⟨Mat_.ι (C := Linear.TensorPair R A B) X, Mat_.fintype (C := Linear.TensorPair R A B) X,
    fun i => (Mat_.X (C := Linear.TensorPair R A B) X i).left,
    fun i => (Mat_.X (C := Linear.TensorPair R A B) X i).right, ι, π, h1, h2, h3⟩

end General

section Example

/-- Model: the pair `(ℚ², ℚ³)` of rational vector spaces, an object of the external tensor
product over `ℚ` of the category of rational vector spaces with itself. -/
def pairQ : Linear.externalTensor ℚ (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) :=
  pair ℚ (ModuleCat.of ℚ (Fin 2 → ℚ)) (ModuleCat.of ℚ (Fin 3 → ℚ))

/-- The endomorphisms of `ℚⁿ` form a space of dimension `n²`. -/
theorem finrank_end_fin (n : ℕ) :
    Module.finrank ℚ (ModuleCat.of.{0} ℚ (Fin n → ℚ) ⟶ ModuleCat.of.{0} ℚ (Fin n → ℚ)) =
      n * n := by
  rw [LinearEquiv.finrank_eq (ModuleCat.homLinearEquiv (S := ℚ))]
  show Module.finrank ℚ ((Fin n → ℚ) →ₗ[ℚ] Fin n → ℚ) = n * n
  rw [Module.finrank_linearMap, Module.finrank_fin_fun]

/-- Characterisation: the endomorphisms of the pair `(ℚ², ℚ³)` form a space of dimension
`36 = (2 · 2) · (3 · 3)`, the tensor product of the `2 × 2` and the `3 × 3` matrices. -/
theorem finrank_end_pairQ : Module.finrank ℚ (pairQ ⟶ pairQ) = 36 := by
  refine (LinearEquiv.finrank_eq (pairHomEquiv ℚ (ModuleCat.of.{0} ℚ (Fin 2 → ℚ))
    (ModuleCat.of.{0} ℚ (Fin 2 → ℚ)) (ModuleCat.of.{0} ℚ (Fin 3 → ℚ))
    (ModuleCat.of.{0} ℚ (Fin 3 → ℚ)))).trans ?_
  have : Module.Free ℚ (ModuleCat.of.{0} ℚ (Fin 2 → ℚ) ⟶ ModuleCat.of.{0} ℚ (Fin 2 → ℚ)) :=
    inferInstance
  have : Module.Free ℚ (ModuleCat.of.{0} ℚ (Fin 3 → ℚ) ⟶ ModuleCat.of.{0} ℚ (Fin 3 → ℚ)) :=
    inferInstance
  rw [Module.finrank_tensorProduct, finrank_end_fin 2, finrank_end_fin 3]

/-- Characterisation: the identity of the pair `(ℚ², ℚ³)` is not zero: the pair is not a zero
object. -/
theorem id_pairQ_ne_zero : 𝟙 pairQ ≠ 0 := by
  intro h
  have h0 : Module.finrank ℚ (pairQ ⟶ pairQ) = 0 := by
    have hs : Subsingleton (pairQ ⟶ pairQ) :=
      ⟨fun φ ψ => by rw [← Category.id_comp φ, ← Category.id_comp ψ, h, zero_comp, zero_comp]⟩
    exact Module.finrank_zero_of_subsingleton
  rw [finrank_end_pairQ] at h0
  exact absurd h0 (by norm_num)

/-- Non-instance: the product category is not the category of pairs. In the product of the
category of rational vector spaces with itself the endomorphisms of `(ℚ², ℚ³)` form a space
of dimension `13 = 4 + 9`, so they are not the endomorphisms of the pair `(ℚ², ℚ³)` in the
external tensor product. -/
theorem prod_end_not_linearEquiv :
    IsEmpty ((((ModuleCat.of ℚ (Fin 2 → ℚ), ModuleCat.of ℚ (Fin 3 → ℚ)) :
        ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) ⟶
      (ModuleCat.of ℚ (Fin 2 → ℚ), ModuleCat.of ℚ (Fin 3 → ℚ))) ≃ₗ[ℚ] (pairQ ⟶ pairQ)) := by
  refine ⟨fun e => ?_⟩
  have h := LinearEquiv.finrank_eq e
  rw [finrank_end_pairQ] at h
  have h2 := finrank_end_fin 2
  have h3 := finrank_end_fin 3
  have : Module.Free ℚ (ModuleCat.of.{0} ℚ (Fin 2 → ℚ) ⟶ ModuleCat.of.{0} ℚ (Fin 2 → ℚ)) :=
    inferInstance
  have : Module.Free ℚ (ModuleCat.of.{0} ℚ (Fin 3 → ℚ) ⟶ ModuleCat.of.{0} ℚ (Fin 3 → ℚ)) :=
    inferInstance
  have : Module.Finite ℚ (ModuleCat.of.{0} ℚ (Fin 2 → ℚ) ⟶ ModuleCat.of.{0} ℚ (Fin 2 → ℚ)) :=
    Module.finite_of_finrank_pos (by omega)
  have : Module.Finite ℚ (ModuleCat.of.{0} ℚ (Fin 3 → ℚ) ⟶ ModuleCat.of.{0} ℚ (Fin 3 → ℚ)) :=
    Module.finite_of_finrank_pos (by omega)
  have h13 : Module.finrank ℚ ((ModuleCat.of.{0} ℚ (Fin 2 → ℚ) ⟶ ModuleCat.of.{0} ℚ (Fin 2 → ℚ)) ×
      (ModuleCat.of.{0} ℚ (Fin 3 → ℚ) ⟶ ModuleCat.of.{0} ℚ (Fin 3 → ℚ))) = 13 := by
    rw [Module.finrank_prod, h2, h3]
  exact absurd (h13.symm.trans h) (by norm_num)

/-- Characterisation: the tensor product of the morphism modules is taken over the base ring.
In the external tensor product over `ℂ` of the category of complex vector spaces with itself,
`(i · 1) ⊗ 1 = 1 ⊗ (i · 1)` on the pair `(ℂ, ℂ)`; with a tensor product over `ℝ` or `ℤ` the
two would differ. -/
theorem pairHom_I_smul :
    pairHom ℂ (Complex.I • 𝟙 (ModuleCat.of.{0} ℂ ℂ)) (𝟙 (ModuleCat.of.{0} ℂ ℂ)) =
      pairHom ℂ (𝟙 (ModuleCat.of.{0} ℂ ℂ)) (Complex.I • 𝟙 (ModuleCat.of.{0} ℂ ℂ)) :=
  (pairHom_smul ℂ Complex.I (𝟙 (ModuleCat.of.{0} ℂ ℂ)) (𝟙 (ModuleCat.of.{0} ℂ ℂ))).1.trans
    (pairHom_smul ℂ Complex.I (𝟙 (ModuleCat.of.{0} ℂ ℂ)) (𝟙 (ModuleCat.of.{0} ℂ ℂ))).2.symm

/-- The endomorphism `(x₀, x₁) ↦ (x₁, 0)` of `ℚ²`. -/
def raiseQ : ModuleCat.of.{0} ℚ (Fin 2 → ℚ) ⟶ ModuleCat.of.{0} ℚ (Fin 2 → ℚ) :=
  ModuleCat.ofHom (LinearMap.pi ![LinearMap.proj 1, 0])

/-- The endomorphism `(x₀, x₁) ↦ (0, x₀)` of `ℚ²`. -/
def lowerQ : ModuleCat.of.{0} ℚ (Fin 2 → ℚ) ⟶ ModuleCat.of.{0} ℚ (Fin 2 → ℚ) :=
  ModuleCat.ofHom (LinearMap.pi ![0, LinearMap.proj 0])

/-- The `(0, 0)` entry of an endomorphism of `ℚⁿ⁺¹`, as a linear form on the endomorphisms. -/
noncomputable def entry₀₀ (n : ℕ) :
    (ModuleCat.of.{0} ℚ (Fin (n + 1) → ℚ) ⟶ ModuleCat.of.{0} ℚ (Fin (n + 1) → ℚ)) →ₗ[ℚ] ℚ where
  toFun φ := φ.hom (Pi.single 0 1) 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Non-instance: composition in the external tensor product is not commutative: on the pair
`(ℚ², ℚ³)`, `(x₀, x₁) ↦ (x₁, 0)` followed by `(x₀, x₁) ↦ (0, x₀)`, each tensored with the
identity of `ℚ³`, is not the composite in the other order. -/
theorem pairHom_comp_ne :
    pairHom ℚ raiseQ (𝟙 (ModuleCat.of.{0} ℚ (Fin 3 → ℚ))) ≫
        pairHom ℚ lowerQ (𝟙 (ModuleCat.of.{0} ℚ (Fin 3 → ℚ))) ≠
      pairHom ℚ lowerQ (𝟙 (ModuleCat.of.{0} ℚ (Fin 3 → ℚ))) ≫
        pairHom ℚ raiseQ (𝟙 (ModuleCat.of.{0} ℚ (Fin 3 → ℚ))) := by
  intro h
  rw [pairHom_comp, pairHom_comp] at h
  obtain ⟨φ, hφ, -⟩ := pairHom_universal ℚ (M := ModuleCat.of.{0} ℚ (Fin 2 → ℚ))
    (N := ModuleCat.of.{0} ℚ (Fin 2 → ℚ)) (M' := ModuleCat.of.{0} ℚ (Fin 3 → ℚ))
    (N' := ModuleCat.of.{0} ℚ (Fin 3 → ℚ)) ((LinearMap.mul ℚ ℚ).compl₁₂ (entry₀₀ 1) (entry₀₀ 2))
  have h1 := congrArg φ h
  rw [hφ, hφ] at h1
  have ha : (raiseQ ≫ lowerQ).hom (Pi.single 0 1) 0 = 0 := rfl
  have hb : (lowerQ ≫ raiseQ).hom (Pi.single 0 1) 0 = 1 :=
    Pi.single_eq_same (M := fun _ : Fin 2 => ℚ) 0 1
  have hc : (𝟙 (ModuleCat.of.{0} ℚ (Fin 3 → ℚ)) ≫ 𝟙 (ModuleCat.of.{0} ℚ (Fin 3 → ℚ))).hom
      (Pi.single 0 1) 0 = 1 :=
    Pi.single_eq_same (M := fun _ : Fin 3 => ℚ) 0 1
  have h2 : (raiseQ ≫ lowerQ).hom (Pi.single 0 1) 0 *
      (𝟙 (ModuleCat.of.{0} ℚ (Fin 3 → ℚ)) ≫ 𝟙 (ModuleCat.of.{0} ℚ (Fin 3 → ℚ))).hom
        (Pi.single 0 1) 0 =
      (lowerQ ≫ raiseQ).hom (Pi.single 0 1) 0 *
        (𝟙 (ModuleCat.of.{0} ℚ (Fin 3 → ℚ)) ≫ 𝟙 (ModuleCat.of.{0} ℚ (Fin 3 → ℚ))).hom
          (Pi.single 0 1) 0 := h1
  rw [ha, hb, hc] at h2
  norm_num at h2

/-- Characterisation: the additive closure adds a zero object where the pairs have none. Let
`L` be the full subcategory of the category of rational vector spaces on the one object `ℚ`;
the category of pairs of objects of `L` has the one object `(ℚ, ℚ)`, with non-zero identity,
and the external tensor product of `L` with itself has a zero object. -/
theorem hasZeroObject_line :
    HasZeroObject (Linear.externalTensor ℚ
      (InducedCategory (ModuleCat.{0} ℚ) (fun _ : PUnit.{2} => ModuleCat.of ℚ ℚ))
      (InducedCategory (ModuleCat.{0} ℚ) (fun _ : PUnit.{2} => ModuleCat.of ℚ ℚ))) :=
  haveI := hasFiniteBiproducts ℚ
    (InducedCategory (ModuleCat.{0} ℚ) (fun _ : PUnit.{2} => ModuleCat.of ℚ ℚ))
    (InducedCategory (ModuleCat.{0} ℚ) (fun _ : PUnit.{2} => ModuleCat.of ℚ ℚ))
  hasZeroObject_of_hasFiniteBiproducts _

/-- Non-instance: the category of pairs is not yet the external tensor product: over the
integers, the pairs of objects of the one-object category of the ring `ℤ` have no zero object
(the one pair has the non-zero identity `1 ⊗ 1`), so the additive closure adds something. -/
theorem tensorPair_not_hasZeroObject :
    ¬ HasZeroObject (Linear.TensorPair ℤ (SingleObj ℤ) (SingleObj ℤ)) := by
  intro h
  obtain ⟨X, hX⟩ := h.zero
  have h0 : 𝟙 X = 0 := hX.eq_of_src _ _
  have h1 : TensorProduct.lift (Linear.comp X.left X.left X.left)
      (𝟙 X.left ⊗ₜ[ℤ] 𝟙 X.right) = 0 :=
    (congrArg (TensorProduct.lift (Linear.comp X.left X.left X.left)) h0).trans (map_zero _)
  rw [TensorProduct.lift.tmul] at h1
  exact one_ne_zero (α := ℤ) h1

end Example

section Universal

variable (R : Type w) [CommRing R] {A B : Type u} [Category.{v} A] [Preadditive A] [Linear R A]
  [Category.{v} B] [Preadditive B] [Linear R B]

/-- The functor from the product category to the external tensor product: it sends `(M, M')`
to the pair `(M, M')` and a pair of morphisms `(f, f')` to `f ⊗ f'`. -/
noncomputable def pairFunctor : A × B ⥤ Linear.externalTensor R A B where
  obj X := pair R X.1 X.2
  map f := pairHom R f.1 f.2
  map_id X := pairHom_id R X.1 X.2
  map_comp f g := (pairHom_comp R f.1 g.1 f.2 g.2).symm

/-- A functor on the product category is bilinear over `R`: on morphisms it is additive and
homogeneous in each of the two entries. -/
def IsBilinear {D : Type u₁} [Category.{v₂} D] [Preadditive D] [Linear R D] (T : A × B ⥤ D) :
    Prop :=
  (∀ {M N : A} {M' N' : B} (f g : M ⟶ N) (f' : M' ⟶ N'),
      T.map ((f + g, f') : (M, M') ⟶ (N, N')) = T.map ((f, f') : (M, M') ⟶ (N, N')) +
        T.map ((g, f') : (M, M') ⟶ (N, N'))) ∧
    (∀ {M N : A} {M' N' : B} (r : R) (f : M ⟶ N) (f' : M' ⟶ N'),
      T.map ((r • f, f') : (M, M') ⟶ (N, N')) = r • T.map ((f, f') : (M, M') ⟶ (N, N'))) ∧
    (∀ {M N : A} {M' N' : B} (f : M ⟶ N) (f' g' : M' ⟶ N'),
      T.map ((f, f' + g') : (M, M') ⟶ (N, N')) = T.map ((f, f') : (M, M') ⟶ (N, N')) +
        T.map ((f, g') : (M, M') ⟶ (N, N'))) ∧
    ∀ {M N : A} {M' N' : B} (r : R) (f : M ⟶ N) (f' : M' ⟶ N'),
      T.map ((f, r • f') : (M, M') ⟶ (N, N')) = r • T.map ((f, f') : (M, M') ⟶ (N, N'))

/-- Characterisation: the functor `(f, f') ↦ f ⊗ f'` to the external tensor product is
bilinear. -/
theorem pairFunctor_isBilinear : IsBilinear R (pairFunctor R (A := A) (B := B)) :=
  ⟨fun f g f' => (pairHom_add R f g f' f').1, fun r f f' => (pairHom_smul R r f f').1,
    fun f f' g' => (pairHom_add R f f f' g').2, fun r f f' => (pairHom_smul R r f f').2⟩

variable {R} {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

/-- The linear map `f ⊗ f' ↦ T (f, f')` on the morphisms between two pairs, for a bilinear
functor `T` on the product category. -/
noncomputable def pairLiftMap (T : A × B ⥤ C) (hT : IsBilinear R T)
    (X Y : Linear.TensorPair R A B) :
    (X ⟶ Y) →ₗ[R] (T.obj (X.left, X.right) ⟶ T.obj (Y.left, Y.right)) :=
  TensorProduct.lift (LinearMap.mk₂ R
    (fun (f : X.left ⟶ Y.left) (f' : X.right ⟶ Y.right) =>
      T.map ((f, f') : (X.left, X.right) ⟶ (Y.left, Y.right)))
    (fun f g f' => hT.1 f g f') (fun r f f' => hT.2.1 r f f') (fun f f' g' => hT.2.2.1 f f' g')
    (fun r f f' => hT.2.2.2 r f f'))

theorem pairLiftMap_tmul (T : A × B ⥤ C) (hT : IsBilinear R T) (X Y : Linear.TensorPair R A B)
    (f : X.left ⟶ Y.left) (f' : X.right ⟶ Y.right) :
    pairLiftMap T hT X Y (f ⊗ₜ[R] f') =
      T.map ((f, f') : (X.left, X.right) ⟶ (Y.left, Y.right)) :=
  rfl

/-- The extension of a bilinear functor `T` on the product category to the category of pairs:
on morphisms it is the linear map `f ⊗ f' ↦ T (f, f')`. -/
noncomputable def pairLift (T : A × B ⥤ C) (hT : IsBilinear R T) :
    Linear.TensorPair R A B ⥤ C where
  obj X := T.obj (X.left, X.right)
  map {X Y} φ := pairLiftMap T hT X Y φ
  map_id X := by
    show pairLiftMap T hT X X (𝟙 X.left ⊗ₜ[R] 𝟙 X.right) = _
    rw [pairLiftMap_tmul]
    exact T.map_id (X.left, X.right)
  map_comp {X Y Z} φ ψ := by
    show pairLiftMap T hT X Z (Linear.TensorPair.comp X Y Z φ ψ) = _
    induction φ using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply, Limits.zero_comp]
    | add φ φ' hφ hφ' =>
      rw [map_add, LinearMap.add_apply, map_add, hφ, hφ', map_add, Preadditive.add_comp]
    | tmul f f' =>
      induction ψ using TensorProduct.induction_on with
      | zero => simp only [map_zero, Limits.comp_zero]
      | add ψ ψ' hψ hψ' => rw [map_add, map_add, hψ, hψ', map_add, Preadditive.comp_add]
      | tmul g g' =>
        rw [Linear.TensorPair.comp_tmul, pairLiftMap_tmul, pairLiftMap_tmul, pairLiftMap_tmul,
          ← T.map_comp]
        rfl

theorem pairLift_additive (T : A × B ⥤ C) (hT : IsBilinear R T) : (pairLift T hT).Additive :=
  ⟨fun {X Y} {φ ψ} => (pairLiftMap T hT X Y).map_add φ ψ⟩

theorem pairLift_linear (T : A × B ⥤ C) (hT : IsBilinear R T) :
    haveI := pairLift_additive T hT
    (pairLift T hT).Linear R :=
  haveI := pairLift_additive T hT
  ⟨fun {X Y} φ r => (pairLiftMap T hT X Y).map_smul r φ⟩

/-- The extension of a linear functor to the matrix category is linear. -/
theorem mat_lift_linear {P : Type u} [Category.{v} P] [Preadditive P] [Linear R P]
    [HasFiniteBiproducts C] (G : P ⥤ C) [G.Additive] [G.Linear R] : (Mat_.lift G).Linear R where
  map_smul {X Y} f r := by
    show biproduct.matrix (fun i j => G.map (r • f i j)) =
      r • biproduct.matrix (fun i j => G.map (f i j))
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    simp only [Category.assoc, biproduct.matrix_π, biproduct.ι_desc, Linear.comp_smul,
      Linear.smul_comp, Functor.map_smul]

/-- Characterisation (the property of the page, existence): a bilinear functor `T` on the
product category, with values in a linear category with finite direct sums, extends to a
linear functor on the external tensor product: composed with `(f, f') ↦ f ⊗ f'` it gives
`T` back, up to isomorphism. -/
theorem exists_extension [HasFiniteBiproducts C] (T : A × B ⥤ C) (hT : IsBilinear R T) :
    ∃ (F : Linear.externalTensor R A B ⥤ C) (_ : F.Additive),
      F.Linear R ∧ Nonempty (pairFunctor R ⋙ F ≅ T) := by
  have := pairLift_additive T hT
  have := pairLift_linear T hT
  refine ⟨(Mat_.lift (pairLift T hT) : Mat_ (Linear.TensorPair R A B) ⥤ C),
    Mat_.lift_additive _, mat_lift_linear _, ⟨?_⟩⟩
  exact NatIso.ofComponents
    (fun X => (Mat_.embeddingLiftIso (pairLift T hT)).app (Linear.TensorPair.mk X.1 X.2))
    (fun {X Y} f => (Mat_.embeddingLiftIso (pairLift T hT)).hom.naturality
      (Linear.TensorPair.homMk f.1 f.2))

omit [Linear R C] in
/-- Characterisation (the property of the page, uniqueness): an additive functor on the
external tensor product is determined, up to isomorphism, by its composite with
`(f, f') ↦ f ⊗ f'`. -/
theorem extension_unique [HasFiniteBiproducts C] (F G : Linear.externalTensor R A B ⥤ C)
    [F.Additive] [G.Additive] (e : pairFunctor R ⋙ F ≅ pairFunctor R ⋙ G) :
    Nonempty (F ≅ G) := by
  let F' : Mat_ (Linear.TensorPair R A B) ⥤ C := F
  let G' : Mat_ (Linear.TensorPair R A B) ⥤ C := G
  have : F'.Additive := ‹F.Additive›
  have : G'.Additive := ‹G.Additive›
  let η : ∀ X : Linear.TensorPair R A B,
      F'.obj ((Mat_.embedding (Linear.TensorPair R A B)).obj X) ≅
        G'.obj ((Mat_.embedding (Linear.TensorPair R A B)).obj X) :=
    fun X => e.app (X.left, X.right)
  have nat : ∀ {X Y : Linear.TensorPair R A B} (φ : X ⟶ Y),
      F'.map ((Mat_.embedding (Linear.TensorPair R A B)).map φ) ≫ (η Y).hom =
        (η X).hom ≫ G'.map ((Mat_.embedding (Linear.TensorPair R A B)).map φ) := by
    intro X Y φ
    induction φ using TensorProduct.induction_on with
    | zero =>
      show F'.map ((Mat_.embedding (Linear.TensorPair R A B)).map (0 : X ⟶ Y)) ≫ _ =
        _ ≫ G'.map ((Mat_.embedding (Linear.TensorPair R A B)).map (0 : X ⟶ Y))
      rw [Functor.map_zero, F'.map_zero, G'.map_zero, zero_comp, comp_zero]
    | add φ ψ hφ hψ =>
      show F'.map ((Mat_.embedding (Linear.TensorPair R A B)).map (φ + ψ : X ⟶ Y)) ≫ _ =
        _ ≫ G'.map ((Mat_.embedding (Linear.TensorPair R A B)).map (φ + ψ : X ⟶ Y))
      rw [Functor.map_add, F'.map_add, G'.map_add, Preadditive.add_comp, Preadditive.comp_add,
        hφ, hψ]
    | tmul f f' => exact e.hom.naturality ((f, f') : (X.left, X.right) ⟶ (Y.left, Y.right))
  exact ⟨Mat_.ext (F := F') (G := G') (NatIso.ofComponents η nat)⟩

end Universal

end CategoryTheory.ExternalTensorSanity
