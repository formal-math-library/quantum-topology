/-
Products of complex algebraic groups.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Basic
import Canon.ClassicalLanglands.AdjointRepresentation
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Products of complex algebraic groups

## Main definitions

* `FurtherTheorems.MooreTachikawa.prodGroup G H`: the product of two groups.
* `FurtherTheorems.MooreTachikawa.fst`, `FurtherTheorems.MooreTachikawa.snd`: its projections.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup WithConv

namespace FurtherTheorems.MooreTachikawa

/-- The image of a point of `K` under the homomorphism `K → G` given on functions by `φ`. -/
abbrev pullPoint {G K : ComplexAlgebraicGroup} (φ : G.functions →ₐc[ℂ] K.functions)
    (k : K.Point) : G.Point :=
  k.comp (φ : G.functions →ₐ[ℂ] K.functions)

/-- The product of two complex algebraic groups: its coordinate ring is the tensor product of the
coordinate rings of the factors. -/
def prodGroup (G H : ComplexAlgebraicGroup) : ComplexAlgebraicGroup where
  functions := G.functions ⊗[ℂ] H.functions
  finiteType := .trans (S := G.functions) inferInstance inferInstance

variable {G H : ComplexAlgebraicGroup}

/-- The projection of a product of groups to the first factor, on functions. -/
def fst (G H : ComplexAlgebraicGroup) : G.functions →ₐc[ℂ] (prodGroup G H).functions :=
  (Bialgebra.TensorProduct.map (BialgHom.id ℂ G.functions)
    (Bialgebra.unitBialgHom ℂ H.functions)).comp
      (Bialgebra.TensorProduct.rid ℂ ℂ G.functions).symm

/-- The projection of a product of groups to the second factor, on functions. -/
def snd (G H : ComplexAlgebraicGroup) : H.functions →ₐc[ℂ] (prodGroup G H).functions :=
  (Bialgebra.TensorProduct.map (Bialgebra.unitBialgHom ℂ G.functions)
    (BialgHom.id ℂ H.functions)).comp (Bialgebra.TensorProduct.lid ℂ H.functions).symm

theorem fst_apply (f : G.functions) : fst G H f = f ⊗ₜ[ℂ] (1 : H.functions) := by
  refine (Bialgebra.TensorProduct.map_tmul _ _ _ _).trans ?_
  rw [map_one]
  rfl

theorem snd_apply (f : H.functions) : snd G H f = (1 : G.functions) ⊗ₜ[ℂ] f := by
  refine (Bialgebra.TensorProduct.map_tmul _ _ _ _).trans ?_
  rw [map_one]
  rfl

theorem fst_mul_snd (f : G.functions) (f' : H.functions) :
    fst G H f * snd G H f' = f ⊗ₜ[ℂ] f' := by
  rw [fst_apply, snd_apply]
  refine (Algebra.TensorProduct.tmul_mul_tmul f 1 1 f').trans ?_
  rw [mul_one, one_mul]

/-- Every function on a product is a sum of products of functions on the factors. -/
theorem prodGroup_induction {p : (prodGroup G H).functions → Prop} (u : (prodGroup G H).functions)
    (zero : p 0) (mul : ∀ f f', p (fst G H f * snd G H f')) (add : ∀ u v, p u → p v → p (u + v)) :
    p u :=
  TensorProduct.induction_on (motive := p) u zero
    (fun f f' ↦ (congrArg p (fst_mul_snd f f')).mp (mul f f')) add

/-- A homomorphism on the functions on a product is determined by those on the factors. -/
theorem prodGroup_algHom_ext {A : Type*} [Semiring A] [Algebra ℂ A]
    {φ ψ : (prodGroup G H).functions →ₐ[ℂ] A} (h : ∀ f, φ (fst G H f) = ψ (fst G H f))
    (h' : ∀ f, φ (snd G H f) = ψ (snd G H f)) : φ = ψ :=
  AlgHom.ext fun u ↦ by
    induction u using prodGroup_induction with
    | zero => rw [map_zero, map_zero]
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | mul f f' => rw [map_mul, map_mul, h, h']

/-- The homomorphism on the functions on a product with given values on those on the factors. -/
def prodGroupLift {A : Type*} [CommRing A] [Algebra ℂ A] (φ : G.functions →ₐ[ℂ] A)
    (ψ : H.functions →ₐ[ℂ] A) : (prodGroup G H).functions →ₐ[ℂ] A :=
  Algebra.TensorProduct.productMap φ ψ

@[simp]
theorem prodGroupLift_fst {A : Type*} [CommRing A] [Algebra ℂ A] (φ : G.functions →ₐ[ℂ] A)
    (ψ : H.functions →ₐ[ℂ] A) (f : G.functions) : prodGroupLift φ ψ (fst G H f) = φ f :=
  (congrArg (prodGroupLift φ ψ) (fst_apply f)).trans
    (Algebra.TensorProduct.productMap_left_apply φ ψ f)

@[simp]
theorem prodGroupLift_snd {A : Type*} [CommRing A] [Algebra ℂ A] (φ : G.functions →ₐ[ℂ] A)
    (ψ : H.functions →ₐ[ℂ] A) (f : H.functions) : prodGroupLift φ ψ (snd G H f) = ψ f :=
  (congrArg (prodGroupLift φ ψ) (snd_apply f)).trans
    (Algebra.TensorProduct.productMap_right_apply φ ψ f)

/-- The first coordinate of a point of a product. -/
abbrev pointFst (p : (prodGroup G H).Point) : G.Point :=
  pullPoint (fst G H) p

/-- The second coordinate of a point of a product. -/
abbrev pointSnd (p : (prodGroup G H).Point) : H.Point :=
  pullPoint (snd G H) p

/-- The point of a product with given coordinates. -/
def pointMk (g : G.Point) (h : H.Point) : (prodGroup G H).Point :=
  prodGroupLift g h

@[simp]
theorem pointFst_pointMk (g : G.Point) (h : H.Point) : pointFst (pointMk g h) = g :=
  AlgHom.ext (prodGroupLift_fst g h)

@[simp]
theorem pointSnd_pointMk (g : G.Point) (h : H.Point) : pointSnd (pointMk g h) = h :=
  AlgHom.ext (prodGroupLift_snd g h)

/-- A tangent vector of a product is determined by its components. -/
theorem toForm_fst_mul_snd (ζ : (prodGroup G H).LieAlg) (f : G.functions) (f' : H.functions) :
    PointDerivation.toForm ℂ (prodGroup G H).functions ζ (fst G H f * snd G H f') =
      Coalgebra.counit (R := ℂ) f *
        PointDerivation.toForm ℂ H.functions (PointDerivation.map (snd G H) ζ) f' +
      PointDerivation.toForm ℂ G.functions (PointDerivation.map (fst G H) ζ) f *
        Coalgebra.counit (R := ℂ) f' := by
  rw [PointDerivation.toForm_mul, CoalgHomClass.counit_comp_apply, CoalgHomClass.counit_comp_apply]
  rfl

end FurtherTheorems.MooreTachikawa
