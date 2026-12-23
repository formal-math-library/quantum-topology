/-
Degrees of the faces from which the axioms of a monoidal bicategory are pasted.
-/
import Canon.Lemmas.ComplementaryLemmas.UnitCoherence.Inverses

/-!
# Degrees of pasted faces

The pasting operations in the axioms of monoidal and braided monoidal bicategories multiply
degrees. The degree of an isomorphism is an invertible scalar.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace ComplementaryLemmas.UnitCoherence

variable {M : Type u} [Bicategory.{w, v} M]

section Plain

variable {I a b c d a' b' c' d' : M} [Pointed I a] [Pointed I b] [Pointed I c] [Pointed I d]
  [Pointed I a'] [Pointed I b'] [Pointed I c'] [Pointed I d']

/-- The degree of an isomorphism, an invertible scalar. -/
noncomputable def degIso (I : M) [Pointed I a] [Pointed I b] {f g : a ⟶ b} [Marked I f]
    [Marked I g] (e : f ≅ g) : (Scalar I)ˣ :=
  ⟨deg I e.hom, deg I e.inv, deg_hom_mul_deg_inv e, deg_inv_mul_deg_hom e⟩

@[simp] theorem deg_pasteNat {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'}
    {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} [Marked I u] [Marked I v] [Marked I w] [Marked I x₁]
    [Marked I x₁'] [Marked I x₂] [Marked I x₂'] (n₁ : u ≫ x₁' ≅ x₁ ≫ v)
    (n₂ : v ≫ x₂' ≅ x₂ ≫ w) :
    deg I (pasteNat n₁ n₂).hom = deg I n₁.hom * deg I n₂.hom := by
  simp [pasteNat]

@[simp] theorem deg_idNat (f : a ⟶ b) [Marked I f] : deg I (idNat f).hom = 1 := by
  simp [idNat]

end Plain

section Tensor

variable {S : TensorAssociator M} {U : TensorUnit S} [UnitorMark U]
  {a b c d a' b' c' d' e f g e' f' : M}
  [Pointed U.unit a] [Pointed U.unit b] [Pointed U.unit c] [Pointed U.unit d]
  [Pointed U.unit a'] [Pointed U.unit b'] [Pointed U.unit c'] [Pointed U.unit d']
  [Pointed U.unit e] [Pointed U.unit f] [Pointed U.unit g] [Pointed U.unit e'] [Pointed U.unit f']

@[simp] theorem deg_tensorHomIso_hom {x x' : a ⟶ b} {y y' : c ⟶ d} [Marked U.unit x]
    [Marked U.unit x'] [Marked U.unit y] [Marked U.unit y'] (e₁ : x ≅ x') (e₂ : y ≅ y') :
    deg U.unit (S.tensorHomIso e₁ e₂).hom = deg U.unit e₁.hom * deg U.unit e₂.hom :=
  deg_tensor e₁.hom e₂.hom

@[simp] theorem deg_tensorHomIso_inv {x x' : a ⟶ b} {y y' : c ⟶ d} [Marked U.unit x]
    [Marked U.unit x'] [Marked U.unit y] [Marked U.unit y'] (e₁ : x ≅ x') (e₂ : y ≅ y') :
    deg U.unit (S.tensorHomIso e₁ e₂).inv = deg U.unit e₁.inv * deg U.unit e₂.inv :=
  deg_tensor e₁.inv e₂.inv

omit [UnitorMark U] in
@[simp] theorem deg_tensorator_inv (x : a ⟶ b) (x' : b ⟶ c) (y : a' ⟶ b') (y' : b' ⟶ c')
    [Marked U.unit x] [Marked U.unit x'] [Marked U.unit y] [Marked U.unit y'] :
    deg U.unit (tensorator S.tensor x x' y y').inv = 1 :=
  deg_inv_eq_one (deg_tensorator_hom x x' y y')

omit [UnitorMark U] in
@[simp] theorem deg_tensorIdIso_inv (a b : M) [Pointed U.unit a] [Pointed U.unit b] :
    deg U.unit (S.tensorIdIso a b).inv = 1 :=
  deg_inv_eq_one (deg_tensorIdIso_hom a b)

@[simp] theorem deg_tensorNat {u : a ⟶ a'} {u' : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'}
    {v : c ⟶ c'} {v' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'} [Marked U.unit u] [Marked U.unit u']
    [Marked U.unit x] [Marked U.unit x'] [Marked U.unit v] [Marked U.unit v'] [Marked U.unit y]
    [Marked U.unit y'] (σ : u ≫ x' ≅ x ≫ u') (τ : v ≫ y' ≅ y ≫ v') :
    deg U.unit (S.tensorNat σ τ).hom = deg U.unit σ.hom * deg U.unit τ.hom := by
  simp [TensorAssociator.tensorNat]

@[simp] theorem deg_whiskerTensorLeft_hom (a : M) [Pointed U.unit a] {x : b ⟶ c} {y : c ⟶ b}
    [Marked U.unit x] [Marked U.unit y] (i : 𝟙 b ≅ x ≫ y) :
    deg U.unit (S.whiskerTensorLeft a i).hom = deg U.unit i.hom := by
  simp [TensorAssociator.whiskerTensorLeft]

@[simp] theorem deg_whiskerTensorLeft_inv (a : M) [Pointed U.unit a] {x : b ⟶ c} {y : c ⟶ b}
    [Marked U.unit x] [Marked U.unit y] (i : 𝟙 b ≅ x ≫ y) :
    deg U.unit (S.whiskerTensorLeft a i).inv = deg U.unit i.inv := by
  simp [TensorAssociator.whiskerTensorLeft]

@[simp] theorem deg_whiskerTensorRight_hom {x : b ⟶ c} {y : c ⟶ b} [Marked U.unit x]
    [Marked U.unit y] (i : 𝟙 b ≅ x ≫ y) (a : M) [Pointed U.unit a] :
    deg U.unit (S.whiskerTensorRight i a).hom = deg U.unit i.hom := by
  simp [TensorAssociator.whiskerTensorRight]

@[simp] theorem deg_whiskerTensorRight_inv {x : b ⟶ c} {y : c ⟶ b} [Marked U.unit x]
    [Marked U.unit y] (i : 𝟙 b ≅ x ≫ y) (a : M) [Pointed U.unit a] :
    deg U.unit (S.whiskerTensorRight i a).inv = deg U.unit i.inv := by
  simp [TensorAssociator.whiskerTensorRight]

@[simp] theorem deg_tensorInterchange_hom (x : a ⟶ b) (y : c ⟶ d) [Marked U.unit x]
    [Marked U.unit y] : deg U.unit (S.tensorInterchange x y).hom = 1 := by
  simp [TensorAssociator.tensorInterchange]

@[simp] theorem deg_tensorRightIso3_hom {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'}
    {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d} [Marked U.unit x₁] [Marked U.unit x₂] [Marked U.unit x₃]
    [Marked U.unit y₁] [Marked U.unit y₂] [Marked U.unit y₃]
    (i : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) (e : M) [Pointed U.unit e] :
    deg U.unit (S.tensorRightIso3 i e).hom = deg U.unit i.hom := by
  simp [TensorAssociator.tensorRightIso3]

@[simp] theorem deg_tensorLeftIso3_hom (e : M) [Pointed U.unit e] {x₁ : a ⟶ b} {x₂ : b ⟶ c}
    {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d} [Marked U.unit x₁] [Marked U.unit x₂]
    [Marked U.unit x₃] [Marked U.unit y₁] [Marked U.unit y₂] [Marked U.unit y₃]
    (i : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) :
    deg U.unit (S.tensorLeftIso3 e i).hom = deg U.unit i.hom := by
  simp [TensorAssociator.tensorLeftIso3]

variable [AssocMark U]

@[simp] theorem deg_assocNat_inv (x : a ⟶ a') (y : b ⟶ b') (z : c ⟶ c') [Marked U.unit x]
    [Marked U.unit y] [Marked U.unit z] : deg U.unit (S.assocNat x y z).inv = 1 :=
  deg_inv_eq_one (deg_assocNat_hom x y z)

@[simp] theorem deg_assocInvNat_inv (x : a ⟶ a') (y : b ⟶ b') (z : c ⟶ c') [Marked U.unit x]
    [Marked U.unit y] [Marked U.unit z] : deg U.unit (S.assocInvNat x y z).inv = 1 :=
  deg_inv_eq_one (deg_assocInvNat_hom x y z)

end Tensor

end ComplementaryLemmas.UnitCoherence
