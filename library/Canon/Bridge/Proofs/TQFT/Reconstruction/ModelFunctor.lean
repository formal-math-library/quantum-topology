/-
The braided functor of a state model.
-/
import Canon.Bridge.Proofs.TQFT.Reconstruction.ModelMatrix
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# The braided functor of a state model

If every object is isomorphic to the product of a family of colours, a state model gives a
braided functor to complex vector spaces: an object goes to the functions of the indices of its
family and a morphism to the action of its matrix.  Its value on an endomorphism of the unit is
the multiplication by the value of the seed.

## Main definitions

* `TensorReconstruction.Seed.StateModel.functor`.

## Main results

* `TensorReconstruction.Seed.StateModel.exists_braidedFunctor`.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace TensorReconstruction

universe v u

variable {G : Type}

section Index

variable (n : G → ℕ) {L M : Type} [Fintype L] [Fintype M] [DecidableEq L] [DecidableEq M]
  (c : L → G) (d : M → G)

/-- The functions of the indices of a disjoint union are the tensor product of those of the
parts. -/
def indexTensorEquiv :
    (Index n c → ℂ) ⊗[ℂ] (Index n d → ℂ) ≃ₗ[ℂ] (Index n (Sum.elim c d) → ℂ) :=
  (TensorProduct.piScalarRight ℂ ℂ (Index n c → ℂ) (Index n d)) ≪≫ₗ
    (LinearEquiv.curry ℂ ℂ (Index n d) (Index n c)).symm ≪≫ₗ
    LinearEquiv.funCongrLeft ℂ ℂ ((Equiv.prodComm _ _).trans (joinIndexEquiv n c d)).symm

variable {n c d}

omit [Fintype L] [DecidableEq L] in
/-- A pure tensor becomes the product of its two functions of the restricted indices. -/
theorem indexTensorEquiv_tmul (x : Index n c → ℂ) (y : Index n d → ℂ)
    (K : Index n (Sum.elim c d)) :
    indexTensorEquiv n c d (x ⊗ₜ y) K = x (fun l => K (Sum.inl l)) * y fun m => K (Sum.inr m) :=
  mul_comm _ _

end Index

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {X : G → C}

/-- Identifications of two objects with products of families give one of their product. -/
def pairIso {A B : C} {L M : Type} [Fintype L] [Fintype M] {c : L → G} {d : M → G}
    (a : A ≅ prodObj X c) (b : B ≅ prodObj X d) : A ⊗ B ≅ prodObj X (Sum.elim c d) :=
  tensorIso a b ≪≫ mulIso c d

/-- In paired identifications a tensor product of morphisms is the box of the two conjugated
morphisms. -/
theorem pairIso_conj {A B A' B' : C} {L M L' M' : Type} [Fintype L] [Fintype M] [Fintype L']
    [Fintype M'] {c : L → G} {d : M → G} {c' : L' → G} {d' : M' → G} (a : A ≅ prodObj X c)
    (b : B ≅ prodObj X d) (a' : A' ≅ prodObj X c') (b' : B' ≅ prodObj X d') (f : A ⟶ A')
    (g : B ⟶ B') :
    (pairIso a b).inv ≫ (f ⊗ₘ g) ≫ (pairIso a' b').hom =
      box (a.inv ≫ f ≫ a'.hom) (b.inv ≫ g ≫ b'.hom) := by
  simp [pairIso, box, tensorHom_comp_tensorHom_assoc]

/-- In paired identifications the associator is the relabelling along the associativity of
disjoint unions. -/
theorem pairIso_associator {A B D : C} {L M N : Type} [Fintype L] [Fintype M] [Fintype N]
    {c : L → G} {d : M → G} {k : N → G} (a : A ≅ prodObj X c) (b : B ≅ prodObj X d)
    (e : D ≅ prodObj X k)
    (h : ∀ l, Sum.elim c (Sum.elim d k) (Equiv.sumAssoc L M N l) =
      Sum.elim (Sum.elim c d) k l) :
    (pairIso (pairIso a b) e).inv ≫ (α_ A B D).hom ≫ (pairIso a (pairIso b e)).hom =
      (relabel (Equiv.sumAssoc L M N) h).hom := by
  rw [Iso.inv_comp_eq]
  have h₁ : (pairIso (pairIso a b) e).hom = ((a.hom ⊗ₘ b.hom) ⊗ₘ e.hom) ≫
      (mulIso c d).hom ▷ prodObj X k ≫ (mulIso (Sum.elim c d) k).hom := by
    simp only [pairIso, Iso.trans_hom, tensorIso_hom]
    rw [← tensorHom_id (mulIso c d).hom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  have h₂ : (pairIso a (pairIso b e)).hom = (a.hom ⊗ₘ (b.hom ⊗ₘ e.hom)) ≫
      prodObj X c ◁ (mulIso d k).hom ≫ (mulIso c (Sum.elim d k)).hom := by
    simp [pairIso, ← id_tensorHom, tensorHom_comp_tensorHom_assoc]
  rw [h₁, h₂, Category.assoc, Category.assoc, mulIso_assoc c d k h, associator_naturality_assoc]

namespace Seed.StateModel

variable {S : Seed X} (T : S.StateModel)

/-- The action of the matrix of a morphism between products of families. -/
def act {L M : Type} [Fintype L] [Fintype M] [DecidableEq L] {c : L → G} {d : M → G}
    (f : prodObj X c ⟶ prodObj X d) : (Index S.dim c → ℂ) →ₗ[ℂ] (Index S.dim d → ℂ) :=
  Matrix.vecMulLinear (T.matrix f)

section Act

variable {L M : Type} [Fintype L] [Fintype M] [DecidableEq L] {c : L → G} {d : M → G}

/-- The action of a morphism is multiplication of a row of functions by its matrix. -/
theorem act_apply (f : prodObj X c ⟶ prodObj X d) (x : Index S.dim c → ℂ) (J : Index S.dim d) :
    T.act f x J = ∑ I, x I * T.matrix f I J := rfl

/-- The identity of a product acts as the identity. -/
theorem act_id (x : Index S.dim c → ℂ) : T.act (𝟙 (prodObj X c)) x = x := by
  show Matrix.vecMul x _ = x
  rw [T.matrix_id, Matrix.vecMul_one]

/-- The action of a composite is the composite of the actions. -/
theorem act_comp [DecidableEq M] {N : Type} [Fintype N] {e : N → G}
    (f : prodObj X c ⟶ prodObj X d) (g : prodObj X d ⟶ prodObj X e) (x : Index S.dim c → ℂ) :
    T.act (f ≫ g) x = T.act g (T.act f x) := by
  show Matrix.vecMul x _ = Matrix.vecMul (Matrix.vecMul x _) _
  rw [Matrix.vecMul_vecMul, T.matrix_comp]

/-- A relabelling acts by pulling back the indices. -/
theorem act_relabel (σ : L ≃ M) (h : ∀ l, d (σ l) = c l) (x : Index S.dim c → ℂ)
    (J : Index S.dim d) : T.act (relabel σ h).hom x J = x (pullIndex S.dim σ h J) := by
  simp [act_apply, T.matrix_relabel, Matrix.one_apply]

/-- A box acts on a pure tensor factor by factor. -/
theorem act_box [DecidableEq M] {L' M' : Type} [Fintype L'] [Fintype M'] [DecidableEq L']
    [DecidableEq M'] {c' : L' → G} {d' : M' → G} (f : prodObj X c ⟶ prodObj X d)
    (g : prodObj X c' ⟶ prodObj X d') (x : Index S.dim c → ℂ) (y : Index S.dim c' → ℂ) :
    T.act (box f g) (indexTensorEquiv S.dim c c' (x ⊗ₜ y)) =
      indexTensorEquiv S.dim d d' (T.act f x ⊗ₜ T.act g y) := by
  funext K
  obtain ⟨⟨J, J'⟩, rfl⟩ := (joinIndexEquiv S.dim d d').surjective K
  rw [indexTensorEquiv_tmul, act_apply, ← (joinIndexEquiv S.dim c c').sum_comp,
    Fintype.sum_prod_type]
  show _ = T.act f x J * T.act g y J'
  rw [act_apply, act_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ => ?_
  rw [indexTensorEquiv_tmul]
  show x I * y I' * T.matrix (box f g) (joinIndex I I') (joinIndex J J') = _
  rw [T.matrix_box]
  ring

/-- An endomorphism of the unit acts on a product of no colours by its value under the seed. -/
theorem act_scalar [IsEmpty L] (s : 𝟙_ C ⟶ 𝟙_ C) (x : Index S.dim c → ℂ) :
    T.act ((emptyIso c).hom ≫ s ≫ (emptyIso c).inv) x = S.value s • x := by
  funext J
  rw [act_apply, Fintype.sum_unique, T.matrix_scalar, Pi.smul_apply, smul_eq_mul, mul_comm,
    Subsingleton.elim default J]

end Act

variable {num : C → ℕ} {col : ∀ A, Fin (num A) → G} (e : ∀ A, A ≅ prodObj X (col A))

/-- The coordinates of the value at an object in an identification with a product of a
family. -/
def coord {A : C} {L : Type} [Fintype L] [DecidableEq L] {c : L → G} (a : A ≅ prodObj X c) :
    (Index S.dim (col A) → ℂ) ≃ₗ[ℂ] (Index S.dim c → ℂ) :=
  LinearEquiv.ofLinearMap (T.act ((e A).inv ≫ a.hom)) (T.act (a.inv ≫ (e A).hom))
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, ← T.act_comp]
      simp [act_id])
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, ← T.act_comp]
      simp [act_id])

/-- The linear map of a morphism. -/
def mapLin {A B : C} (f : A ⟶ B) :
    (Index S.dim (col A) → ℂ) →ₗ[ℂ] (Index S.dim (col B) → ℂ) :=
  T.act ((e A).inv ≫ f ≫ (e B).hom)

/-- The linear map of an identity is the identity. -/
theorem mapLin_id (A : C) : T.mapLin e (𝟙 A) = LinearMap.id := LinearMap.ext fun x => by
  rw [mapLin, Category.id_comp, Iso.inv_hom_id, act_id, LinearMap.id_apply]

/-- The linear map of a composite is the composite of the linear maps. -/
theorem mapLin_comp {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    T.mapLin e (f ≫ g) = T.mapLin e g ∘ₗ T.mapLin e f := LinearMap.ext fun x => by
  rw [LinearMap.comp_apply, mapLin, mapLin, mapLin, ← T.act_comp]
  simp

/-- In the chosen identification of an object the coordinates are the functions themselves. -/
theorem coord_self {A : C} (x : Index S.dim (col A) → ℂ) : T.coord e (e A) x = x := by
  show T.act _ x = x
  rw [Iso.inv_hom_id, act_id]

section Coord

variable {L M : Type} [Fintype L] [Fintype M] [DecidableEq L] [DecidableEq M] {c : L → G}
  {d : M → G}

/-- The change between two identifications is the action of the connecting morphism. -/
theorem coord_symm_coord {A : C} (a : A ≅ prodObj X c) (b : A ≅ prodObj X d)
    (x : Index S.dim c → ℂ) :
    T.coord e b ((T.coord e a).symm x) = T.act (a.inv ≫ b.hom) x := by
  show T.act _ (T.act _ x) = _
  rw [← T.act_comp]
  simp

/-- A morphism in coordinates is the action of its conjugate. -/
theorem coord_mapLin {A B : C} (a : A ≅ prodObj X c) (b : B ≅ prodObj X d) (f : A ⟶ B)
    (x : Index S.dim (col A) → ℂ) :
    T.coord e b (T.mapLin e f x) = T.act (a.inv ≫ f ≫ b.hom) (T.coord e a x) := by
  show T.act _ (T.act _ x) = T.act _ (T.act _ x)
  rw [← T.act_comp, ← T.act_comp]
  simp

end Coord

/-- The tensorator of the functor. -/
def tensorator (A B : C) :
    (Index S.dim (col A) → ℂ) ⊗[ℂ] (Index S.dim (col B) → ℂ) ≃ₗ[ℂ]
      (Index S.dim (col (A ⊗ B)) → ℂ) :=
  indexTensorEquiv S.dim (col A) (col B) ≪≫ₗ (T.coord e (pairIso (e A) (e B))).symm

/-- In paired identifications the tensorator is the tensor product of the coordinates. -/
theorem coord_tensorator {A B : C} {L M : Type} [Fintype L] [Fintype M] [DecidableEq L]
    [DecidableEq M] {c : L → G} {d : M → G} (a : A ≅ prodObj X c) (b : B ≅ prodObj X d)
    (x : Index S.dim (col A) → ℂ) (y : Index S.dim (col B) → ℂ) :
    T.coord e (pairIso a b) (T.tensorator e A B (x ⊗ₜ y)) =
      indexTensorEquiv S.dim c d (T.coord e a x ⊗ₜ T.coord e b y) := by
  rw [tensorator, LinearEquiv.trans_apply, coord_symm_coord,
    show (pairIso (e A) (e B)).inv ≫ (pairIso a b).hom =
      box ((e A).inv ≫ a.hom) ((e B).inv ≫ b.hom) by
      simpa using pairIso_conj (e A) (e B) a b (𝟙 A) (𝟙 B), act_box]
  rfl

/-- The tensorator is natural: a tensor product of morphisms acts factor by factor. -/
theorem mapLin_tensorHom {A B A' B' : C} (f : A ⟶ A') (g : B ⟶ B')
    (x : Index S.dim (col A) → ℂ) (y : Index S.dim (col B) → ℂ) :
    T.mapLin e (f ⊗ₘ g) (T.tensorator e A B (x ⊗ₜ y)) =
      T.tensorator e A' B' (T.mapLin e f x ⊗ₜ T.mapLin e g y) := by
  apply (T.coord e (pairIso (e A') (e B'))).injective
  rw [T.coord_mapLin e (pairIso (e A) (e B)), pairIso_conj, coord_tensorator, coord_tensorator,
    act_box]
  simp only [coord_self]
  rfl

/-- The tensorator is compatible with the associator. -/
theorem mapLin_associator (A B D : C) (x : Index S.dim (col A) → ℂ)
    (y : Index S.dim (col B) → ℂ) (z : Index S.dim (col D) → ℂ) :
    T.mapLin e (α_ A B D).hom (T.tensorator e _ _ (T.tensorator e _ _ (x ⊗ₜ y) ⊗ₜ z)) =
      T.tensorator e _ _ (x ⊗ₜ T.tensorator e _ _ (y ⊗ₜ z)) := by
  apply (T.coord e (pairIso (e A) (pairIso (e B) (e D)))).injective
  have h : ∀ l, Sum.elim (col A) (Sum.elim (col B) (col D)) (Equiv.sumAssoc _ _ _ l) =
      Sum.elim (Sum.elim (col A) (col B)) (col D) l := by rintro ((_ | _) | _) <;> rfl
  rw [T.coord_mapLin e (pairIso (pairIso (e A) (e B)) (e D)), pairIso_associator _ _ _ h]
  simp only [coord_tensorator, coord_self]
  funext K
  rw [act_relabel]
  simp only [indexTensorEquiv_tmul]
  exact (congrArg (· * _) (indexTensorEquiv_tmul x y _)).trans
    ((mul_assoc _ _ _).trans (congrArg (_ * ·) (indexTensorEquiv_tmul y z fun m =>
        K (Sum.inr m)).symm))

/-- Under the tensorator the braiding exchanges the two factors. -/
theorem mapLin_braiding {A B : C} (x : Index S.dim (col A) → ℂ) (y : Index S.dim (col B) → ℂ) :
    T.mapLin e (β_ A B).hom (T.tensorator e A B (x ⊗ₜ y)) = T.tensorator e B A (y ⊗ₜ x) := by
  apply (T.coord e (pairIso (e B) (e A))).injective
  have h : ∀ l, Sum.elim (col B) (col A) (Equiv.sumComm _ _ l) = Sum.elim (col A) (col B) l := by
    rintro (_ | _) <;> rfl
  have hb : (pairIso (e A) (e B)).inv ≫ (β_ A B).hom ≫ (pairIso (e B) (e A)).hom =
      (relabel (Equiv.sumComm _ _) h).hom := by
    rw [← cancel_epi (pairIso (e A) (e B)).hom, Iso.hom_inv_id_assoc]
    simp only [pairIso, Iso.trans_hom, tensorIso_hom, Category.assoc]
    rw [← mulIso_comm _ _ h, BraidedCategory.braiding_naturality_assoc]
  rw [T.coord_mapLin e (pairIso (e A) (e B)), hb]
  simp only [coord_tensorator, coord_self]
  funext K
  rw [act_relabel]
  simp only [indexTensorEquiv_tmul]
  exact mul_comm _ _

/-- The identification of the unit with the product of no colours. -/
def unitFamilyIso : 𝟙_ C ≅ prodObj X (fun i : Empty => (i.elim : G)) :=
  (emptyIso _).symm

/-- The counitor of the functor. -/
def unitor : ℂ ≃ₗ[ℂ] (Index S.dim (col (𝟙_ C)) → ℂ) :=
  (LinearEquiv.funUnique (Index S.dim fun i : Empty => (i.elim : G)) ℂ ℂ).symm ≪≫ₗ
    (T.coord e (unitFamilyIso (X := X))).symm

/-- In the identification of the unit with no colours the unitor has the given scalar as
coordinate. -/
theorem coord_unitor (r : ℂ) (I : Index S.dim fun i : Empty => (i.elim : G)) :
    T.coord e (unitFamilyIso (X := X)) (T.unitor e r) I = r := by
  rw [unitor, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- The tensorator and the unitor are compatible with the left unitor. -/
theorem mapLin_leftUnitor (A : C) (r : ℂ) (x : Index S.dim (col A) → ℂ) :
    T.mapLin e (λ_ A).hom (T.tensorator e _ _ (T.unitor e r ⊗ₜ x)) = r • x := by
  apply (T.coord e (e A)).injective
  have h : ∀ l, col A (Equiv.emptySum Empty _ l) =
      Sum.elim (fun i : Empty => (i.elim : G)) (col A) l := by
    rintro (i | _)
    · exact i.elim
    · rfl
  have hu : (pairIso (unitFamilyIso (X := X)) (e A)).inv ≫ (λ_ A).hom ≫ (e A).hom =
      (relabel (Equiv.emptySum Empty _) h).hom := by
    rw [← cancel_epi (pairIso (unitFamilyIso (X := X)) (e A)).hom, Iso.hom_inv_id_assoc]
    simp only [pairIso, Iso.trans_hom, tensorIso_hom, Category.assoc]
    rw [mulIso_emptyLeft _ _ h, unitFamilyIso, ← tensorHom_id, tensorHom_comp_tensorHom_assoc]
    simp
  rw [T.coord_mapLin e (pairIso (unitFamilyIso (X := X)) (e A)), hu, coord_tensorator]
  simp only [coord_self]
  funext J
  rw [act_relabel, indexTensorEquiv_tmul]
  exact congrArg (· * x J) (T.coord_unitor e r _)

/-- The tensorator and the unitor are compatible with the right unitor. -/
theorem mapLin_rightUnitor (A : C) (r : ℂ) (x : Index S.dim (col A) → ℂ) :
    T.mapLin e (ρ_ A).hom (T.tensorator e _ _ (x ⊗ₜ T.unitor e r)) = r • x := by
  apply (T.coord e (e A)).injective
  have h : ∀ l, col A (Equiv.sumEmpty _ Empty l) =
      Sum.elim (col A) (fun i : Empty => (i.elim : G)) l := by
    rintro (_ | i)
    · rfl
    · exact i.elim
  have hu : (pairIso (e A) (unitFamilyIso (X := X))).inv ≫ (ρ_ A).hom ≫ (e A).hom =
      (relabel (Equiv.sumEmpty _ Empty) h).hom := by
    rw [← cancel_epi (pairIso (e A) (unitFamilyIso (X := X))).hom, Iso.hom_inv_id_assoc]
    simp only [pairIso, Iso.trans_hom, tensorIso_hom, Category.assoc]
    rw [mulIso_emptyRight _ _ h, unitFamilyIso, ← id_tensorHom, tensorHom_comp_tensorHom_assoc]
    simp
  rw [T.coord_mapLin e (pairIso (e A) (unitFamilyIso (X := X))), hu, coord_tensorator]
  simp only [coord_self]
  funext J
  rw [act_relabel, indexTensorEquiv_tmul]
  exact (congrArg (x J * ·) (T.coord_unitor e r _)).trans (mul_comm _ _)

/-- An endomorphism of the unit acts as multiplication by its value under the seed. -/
theorem mapLin_scalar (f : 𝟙_ C ⟶ 𝟙_ C) : T.mapLin e f = S.value f • LinearMap.id :=
  LinearMap.ext fun x => (T.coord e (unitFamilyIso (X := X))).injective <| by
    rw [T.coord_mapLin e (unitFamilyIso (X := X)), unitFamilyIso, Iso.symm_inv, Iso.symm_hom,
      T.act_scalar, LinearMap.smul_apply, LinearMap.id_apply, map_smul]

/-- The functor of a state model. -/
def functor : C ⥤ ModuleCat.{0} ℂ where
  obj A := ModuleCat.of ℂ (Index S.dim (col A) → ℂ)
  map f := ModuleCat.ofHom (T.mapLin e f)
  map_id A := ModuleCat.hom_ext (T.mapLin_id e A)
  map_comp f g := ModuleCat.hom_ext (T.mapLin_comp e f g)

/-- The monoidal structure of the functor. -/
def coreMonoidal : (T.functor e).CoreMonoidal where
  εIso := (T.unitor e).toModuleIso
  μIso A B := (T.tensorator e A B).toModuleIso
  μIso_hom_natural_left {A A'} f B := ModuleCat.MonoidalCategory.tensor_ext fun x y => by
    show T.tensorator e A' B (T.mapLin e f x ⊗ₜ y) =
      T.mapLin e (f ▷ B) (T.tensorator e A B (x ⊗ₜ y))
    have h := T.mapLin_tensorHom e f (𝟙 B) x y
    rw [tensorHom_id, mapLin_id] at h
    exact h.symm
  μIso_hom_natural_right {A A'} B f := ModuleCat.MonoidalCategory.tensor_ext fun x y => by
    show T.tensorator e B A' (x ⊗ₜ T.mapLin e f y) =
      T.mapLin e (B ◁ f) (T.tensorator e B A (x ⊗ₜ y))
    have h := T.mapLin_tensorHom e (𝟙 B) f x y
    rw [id_tensorHom, mapLin_id] at h
    exact h.symm
  associativity A B D := ModuleCat.MonoidalCategory.tensor_ext₃' fun x y z =>
    T.mapLin_associator e A B D x y z
  left_unitality A := ModuleCat.MonoidalCategory.tensor_ext fun r x =>
    (T.mapLin_leftUnitor e A r x).symm
  right_unitality A := ModuleCat.MonoidalCategory.tensor_ext fun x r =>
    (T.mapLin_rightUnitor e A r x).symm

include T in
/-- **The braided functor of a state model.** -/
theorem exists_braidedFunctor
    (hobj : ∀ A : C, ∃ (N : ℕ) (c : Fin N → G), Nonempty (A ≅ prodObj X c)) :
    ∃ (F : C ⥤ ModuleCat.{0} ℂ) (_ : F.Braided), (∀ A, FiniteDimensional ℂ (F.obj A)) ∧
      ∀ f : 𝟙_ C ⟶ 𝟙_ C, F.map f = S.value f • 𝟙 _ := by
  choose num col he using hobj
  let e : ∀ A, A ≅ prodObj X (col A) := fun A => (he A).some
  exact ⟨T.functor e, { toMonoidal := (T.coreMonoidal e).toMonoidal
                        braided := fun A B => ModuleCat.MonoidalCategory.tensor_ext fun x y =>
                          T.mapLin_braiding e x y },
    fun A => inferInstanceAs (FiniteDimensional ℂ (Index S.dim (col A) → ℂ)),
    fun f => ModuleCat.hom_ext (T.mapLin_scalar e f)⟩

end Seed.StateModel

end TensorReconstruction
