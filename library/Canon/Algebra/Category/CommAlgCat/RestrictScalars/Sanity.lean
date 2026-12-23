/-
Tests of restriction of scalars for commutative algebras.
-/
import Canon.Algebra.Category.CommAlgCat.RestrictScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions


namespace CommAlgCat.RestrictScalarsTest

universe u

noncomputable section

open CategoryTheory TensorProduct

/-- Restriction of scalars keeps the ring: `ℂ × ℂ` seen as an algebra over `ℝ` has dimension
`4`, twice its dimension over `ℂ`. -/
theorem finrank_restrictScalars_complex_prod :
    Module.finrank ℝ ((restrictScalarsAlgebraMap ℝ ℂ).obj (of ℂ (ℂ × ℂ))) = 4 := by
  have h : Module.finrank ℝ (ℂ × ℂ) = 4 := by
    rw [Module.finrank_prod, Complex.finrank_real_complex]
  exact h

/-- In the restricted algebra a scalar acts through the ring map `K → L`. -/
theorem algebraMap_restrictScalars_apply (K L : Type u) [CommRing K] [CommRing L] [Algebra K L]
    (A : CommAlgCat.{u} L) (c : K) :
    algebraMap K ((restrictScalarsAlgebraMap K L).obj A) c = algebraMap L A (algebraMap K L c) :=
  rfl

/-- Restricting twice along `K → L → M` is restricting along `K → M`. -/
theorem algebraMap_restrictScalars_trans (K L M : Type u) [CommRing K] [CommRing L] [CommRing M]
    [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M] (A : CommAlgCat.{u} M) (c : K) :
    algebraMap K ((restrictScalarsAlgebraMap K L).obj ((restrictScalarsAlgebraMap L M).obj A)) c =
      algebraMap K ((restrictScalarsAlgebraMap K M).obj A) c :=
  congrArg (algebraMap M A) (IsScalarTower.algebraMap_apply K L M c).symm

/-- The universal property: maps out of a base change `L ⊗ A` over `L` are maps of `K`-algebras
from `A` into the restricted algebra. -/
theorem nonempty_baseChange_hom_equiv (K L : Type u) [CommRing K] [CommRing L] [Algebra K L]
    (A : CommAlgCat.{u} K) (B : CommAlgCat.{u} L) :
    Nonempty ((of L (L ⊗[K] A) ⟶ B) ≃ (A ⟶ (restrictScalarsAlgebraMap K L).obj B)) :=
  letI : Algebra K B := Algebra.compHom B (algebraMap K L)
  haveI : IsScalarTower K L B := .of_algebraMap_eq' rfl
  ⟨(Equiv.mk Hom.hom ofHom (fun _ => rfl) fun _ => rfl).trans <|
    (AlgHom.liftEquiv K L A B).symm.trans
      (Equiv.mk ofHom Hom.hom (fun _ => rfl) fun _ => rfl)⟩

/-- The universal property, naturally: composition with `η : a ↦ 1 ⊗ a` carries the maps out
of the base change `L ⊗ A` over `L` one-to-one onto the maps of `A` into restricted algebras,
and it commutes with composition on the right. -/
theorem exists_unit_bijective (K L : Type u) [CommRing K] [CommRing L] [Algebra K L]
    (A : CommAlgCat.{u} K) :
    ∃ η : A ⟶ (restrictScalarsAlgebraMap K L).obj (of L (L ⊗[K] A)),
      (∀ a, η.hom a = (1 : L) ⊗ₜ[K] a) ∧
      (∀ B : CommAlgCat.{u} L, Function.Bijective fun g : of L (L ⊗[K] A) ⟶ B =>
        η ≫ (restrictScalarsAlgebraMap K L).map g) ∧
      ∀ (B B' : CommAlgCat.{u} L) (g : of L (L ⊗[K] A) ⟶ B) (h : B ⟶ B'),
        η ≫ (restrictScalarsAlgebraMap K L).map (g ≫ h) =
          (η ≫ (restrictScalarsAlgebraMap K L).map g) ≫
            (restrictScalarsAlgebraMap K L).map h := by
  let η₀ : A →ₐ[K] (restrictScalarsAlgebraMap K L).obj (of L (L ⊗[K] A)) :=
      { toFun := fun a => (1 : L) ⊗ₜ[K] a
        map_one' := rfl
        map_mul' := fun a b => by
          change (1 : L) ⊗ₜ[K] (a * b) = (1 : L) ⊗ₜ[K] a * (1 : L) ⊗ₜ[K] b
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        map_zero' := TensorProduct.tmul_zero _ _
        map_add' := TensorProduct.tmul_add _
        commutes' := fun c => by
          change (1 : L) ⊗ₜ[K] algebraMap K A c = algebraMap L (L ⊗[K] A) (algebraMap K L c)
          rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
            Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            ← Algebra.algebraMap_eq_smul_one] }
  let η : A ⟶ (restrictScalarsAlgebraMap K L).obj (of L (L ⊗[K] A)) :=
    letI : Algebra K (of L (L ⊗[K] A)) := Algebra.compHom (of L (L ⊗[K] A)) (algebraMap K L)
    ofHom η₀
  refine ⟨η, fun _ => rfl, fun B => ⟨?_, ?_⟩, fun B B' g h => by
    rw [Functor.map_comp, Category.assoc]⟩
  · intro g g' e
    refine hom_ext (AlgHom.ext fun x => ?_)
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul l a =>
      have he : g.hom ((1 : L) ⊗ₜ[K] a) = g'.hom ((1 : L) ⊗ₜ[K] a) :=
        AlgHom.congr_fun (congrArg Hom.hom e) a
      have hl : l ⊗ₜ[K] a = l • ((1 : L) ⊗ₜ[K] a) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hl, map_smul, map_smul, he]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  · intro f
    let : Algebra K B := Algebra.compHom B (algebraMap K L)
    have : IsScalarTower K L B := .of_algebraMap_eq' rfl
    let f₀ : A →ₐ[K] B := f.hom
    refine ⟨ofHom (AlgHom.liftEquiv K L A B f₀), hom_ext (AlgHom.ext fun a => ?_)⟩
    change AlgHom.liftEquiv K L A B f₀ ((1 : L) ⊗ₜ[K] a) = f₀ a
    simp

/-- A map of `L`-algebras is unchanged as a function by restriction. -/
theorem restrictScalars_map_apply (K L : Type u) [CommRing K] [CommRing L] [Algebra K L]
    {A B : CommAlgCat.{u} L} (g : A ⟶ B) (x : A) :
    ((restrictScalarsAlgebraMap K L).map g).hom x = g.hom x :=
  rfl

end

end CommAlgCat.RestrictScalarsTest
