import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# The linear product of linear categories

For categories `C` and `D` linear over a field `F`, the category `LinearTensor F C D` has pairs of
objects as its objects. Its hom spaces are the tensor products over `F` of the hom spaces of `C`
and `D`, and two pure tensors are composed factor by factor.
-/

noncomputable section

universe w v v' u u'

namespace CategoryTheory

open scoped TensorProduct

/-- Objects of the linear product are pairs, with one entry from each of the two categories.

Convention: only the object pairs `K ⊠ L` of `K ⊗_F L`; the spaces `Hom_K ⊗_F Hom_L`, composition `compₗ`, identities `id ⊗ id` and `F`-linear structure are the `Category`, `Preadditive` and `Linear` instances on this type; the sum completion `K ⊠ L`, and with it the product of monoidal or braided factors, is the separate notion `DeligneTensor`.

See more: muger-subfactors-categories-ii p.5
See more: muger-subfactors-categories-ii p.6
See more: muger-subfactors-categories-ii p.5 -/
structure LinearTensor (F : Type w) (C : Type u) (D : Type u') where
  /-- The entry in the first category. -/
  fst : C
  /-- The entry in the second category. -/
  snd : D

namespace LinearTensor

variable {k : Type w} [Field k]
variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K]
variable {L : Type u'} [Category.{v'} L] [Preadditive L] [Linear k L]

/-- The hom space between two pairs, namely the tensor product over `k` of the hom spaces between
their first and between their second entries. -/
abbrev HomSpace (P Q : LinearTensor k K L) :=
  (P.fst ⟶ Q.fst) ⊗[k] (P.snd ⟶ Q.snd)

/-- The bilinear map that composes morphisms of the linear product, in diagrammatic order. On pure
tensors it takes `a ⊗ b` and `c ⊗ d` to `(a ≫ c) ⊗ (b ≫ d)`.

See more: muger-subfactors-categories-ii p.5
See more: muger-subfactors-categories-ii p.6
See more: muger-subfactors-categories-ii p.5 -/
def compₗ (P Q R : LinearTensor k K L) : HomSpace P Q →ₗ[k] HomSpace Q R →ₗ[k] HomSpace P R :=
  TensorProduct.curry <|
    TensorProduct.map (TensorProduct.lift <| Linear.comp (S := k) _ _ _)
        (TensorProduct.lift <| Linear.comp (S := k) _ _ _) ∘ₗ
      (TensorProduct.tensorTensorTensorComm k _ _ _ _ |>.toLinearMap)

variable {P Q R S : LinearTensor k K L}

/-- The tensor `𝟙 ⊗ 𝟙` is a left unit for the bilinear composition. -/
theorem id_compₗ (s : HomSpace P Q) : compₗ P P Q (𝟙 P.fst ⊗ₜ 𝟙 P.snd) s = s := by
  have key : compₗ P P Q (𝟙 P.fst ⊗ₜ 𝟙 P.snd) = LinearMap.id :=
    TensorProduct.ext' fun a b => by simp [compₗ]
  exact LinearMap.congr_fun key s

/-- The tensor `𝟙 ⊗ 𝟙` is a right unit for the bilinear composition. -/
theorem compₗ_id (s : HomSpace P Q) : compₗ P Q Q s (𝟙 Q.fst ⊗ₜ 𝟙 Q.snd) = s := by
  induction s using TensorProduct.induction_on with
  | tmul a b => simp [compₗ]
  | zero => simp only [LinearMap.zero_apply, map_zero]
  | add x y hx hy => simp only [LinearMap.add_apply, map_add, hx, hy]

/-- Associativity of the bilinear composition. Both sides are additive in each morphism, so pure
tensors suffice. -/
theorem compₗ_assoc (s : HomSpace P Q) (t : HomSpace Q R) (r : HomSpace R S) :
    compₗ P R S (compₗ P Q R s t) r = compₗ P Q S s (compₗ Q R S t r) := by
  induction s using TensorProduct.induction_on with
  | zero => simp only [LinearMap.zero_apply, map_zero]
  | add x y hx hy => simp only [LinearMap.add_apply, map_add, hx, hy]
  | tmul a a' =>
    induction t using TensorProduct.induction_on with
    | zero => simp only [LinearMap.zero_apply, map_zero]
    | add x y hx hy => simp only [LinearMap.add_apply, map_add, hx, hy]
    | tmul b b' =>
      induction r using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul c c' => simp [compₗ]

/-- The data of the linear product as a category: hom spaces, units and composition. -/
instance :
    CategoryStruct (LinearTensor k K L) where
  Hom M N := HomSpace M N
  id M := 𝟙 M.fst ⊗ₜ 𝟙 M.snd
  comp {M N O} a b := compₗ M N O a b

/-- The linear product is a category. -/
instance :
    Category (LinearTensor k K L) where
  assoc := compₗ_assoc
  id_comp := id_compₗ
  comp_id := compₗ_id

/-- The linear product is preadditive, with the addition of the tensor products. -/
instance :
    Preadditive (LinearTensor k K L) where
  homGroup M N := inferInstanceAs (AddCommGroup (HomSpace M N))
  add_comp M N O a a' b := LinearMap.map_add₂ (compₗ M N O) a a' b
  comp_add M N O a b b' := LinearMap.map_add (compₗ M N O a) b b'

/-- The linear product is linear over `k`, with the scalar action of the tensor products. -/
instance :
    Linear k (LinearTensor k K L) where
  homModule M N := inferInstanceAs (Module k (HomSpace M N))
  smul_comp M N O z a b := LinearMap.map_smul₂ (compₗ M N O) z a b
  comp_smul M N O a z b := LinearMap.map_smul (compₗ M N O a) z b

end LinearTensor

end CategoryTheory
