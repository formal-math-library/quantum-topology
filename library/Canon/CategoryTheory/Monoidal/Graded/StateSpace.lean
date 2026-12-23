import Canon.Algebra.Module.GradedModule.FilteredVectorSpace
import Canon.CategoryTheory.Monoidal.Symmetric.Opposite
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.CategoryTheory.GradedObject
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.Eigenspace.Basic

noncomputable section

open CategoryTheory MonoidalCategory DirectSum

universe u v w t

namespace TQFT

def gradedDim (K : Type u) [Field K] (r : ℕ) (V : ℤ → Type v) [∀ k, AddCommGroup (V k)]
    [∀ k, Module K (V k)] : LaurentPolynomial ℤ :=
  ∑ᶠ k : ℤ, LaurentPolynomial.C ((if Even r then (k.negOnePow : ℤ) else 1) *
    (Module.finrank K (V k) : ℤ)) * LaurentPolynomial.T k

def multidegreePairing {n : ℕ} (r : ℕ) (φ : Fin n → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (k : Fin n → ℤ) : ℂ :=
  Complex.exp (-2 * ((if Even r then r / 2 else r : ℕ) : ℂ) * (∑ i, (φ i).out * k i) *
    Real.pi * Complex.I / r)

section Eigenspaces

variable {W : Type v} [AddCommGroup W] [Module ℂ W] {n : ℕ}

def cylinderEigenspace (r : ℕ) [r.AtLeastTwo]
    (ρ : (Fin n → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) → Module.End ℂ W) (k : Fin n → ℤ) :
    Submodule ℂ W :=
  ⨅ φ, Module.End.eigenspace (ρ φ) (multidegreePairing r φ k)

def dualCylinderEigenspace (r : ℕ) [r.AtLeastTwo]
    (ρ : (Fin n → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) → Module.End ℂ W) (k : Fin n → ℤ) :
    Submodule ℂ W :=
  ⨅ φ, Module.End.eigenspace (ρ φ) (multidegreePairing r φ k)⁻¹

end Eigenspaces

def homogeneousPairing (K : Type u) [Field K] {V' V : ℤ → Type v} [∀ a, AddCommGroup (V' a)]
    [∀ a, Module K (V' a)] [∀ b, AddCommGroup (V b)] [∀ b, Module K (V b)]
    (P : ∀ a, V' a →ₗ[K] V (-a) →ₗ[K] K) : (⨁ a, V' a) →ₗ[K] (⨁ b, V b) →ₗ[K] K :=
  toModule K ℤ _ fun a => (P a).compl₂ (component K ℤ V (-a))

section FinTensor

variable {D : Type*} [Category D] [MonoidalCategory D]

def finTensor : ∀ {c : ℕ}, (Fin c → D) → D
  | 0, _ => 𝟙_ D
  | _ + 1, Z => Z 0 ⊗ finTensor fun i => Z i.succ

def finTensorμ [BraidedCategory D] : ∀ {c : ℕ} (Z W : Fin c → D),
    finTensor (fun i => Z i ⊗ W i) ⟶ finTensor Z ⊗ finTensor W
  | 0, _, _ => (λ_ (𝟙_ D)).inv
  | _ + 1, Z, W => (Z 0 ⊗ W 0) ◁ finTensorμ (fun i => Z i.succ) (fun i => W i.succ) ≫
      tensorμ (Z 0) (W 0) (finTensor fun i => Z i.succ) (finTensor fun i => W i.succ)

def finLaxμ {E : Type*} [Category E] [MonoidalCategory E] (F : D ⥤ E) [F.LaxMonoidal] :
    ∀ {c : ℕ} (Z : Fin c → D), finTensor (fun i => F.obj (Z i)) ⟶ F.obj (finTensor Z)
  | 0, _ => Functor.LaxMonoidal.ε F
  | _ + 1, Z => F.obj (Z 0) ◁ finLaxμ F (fun i => Z i.succ) ≫ Functor.LaxMonoidal.μ F _ _

end FinTensor

variable {C : Type u} [Category.{w} C] [MonoidalCategory C] (S : ℤ → C)

section Functors

variable {K : Type t} [Field K]

def gradedStateSpace (V : C ⥤ ModuleCat.{v} K) : C ⥤ GradedObject ℤ (ModuleCat.{v} K) :=
  Functor.pi' fun m => tensorRight (S (-m)) ⋙ V

@[simp] lemma gradedStateSpace_obj (V : C ⥤ ModuleCat.{v} K) (X : C) (m : ℤ) :
    (gradedStateSpace S V).obj X m = V.obj (X ⊗ S (-m)) := rfl

def dualGradedStateSpace (V' : Cᵒᵖ ⥤ ModuleCat.{v} K) : Cᵒᵖ ⥤ GradedObject ℤ (ModuleCat.{v} K) :=
  Functor.pi' fun m => (tensorRight (S m)).op ⋙ V'

def multidegreePiece (V : C ⥤ ModuleCat.{v} ℂ) (r : ℕ) [r.AtLeastTwo] (X : C) {n : ℕ}
    (ρ : ∀ m : ℤ, (Fin (n + 1) → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) →
      Module.End ℂ ((gradedStateSpace S V).obj X m)) (k : Fin n → ℤ) :
    Submodule ℂ ((gradedStateSpace S V).obj X (∑ i, k i)) :=
  cylinderEigenspace r (ρ (∑ i, k i)) (Fin.snoc (α := fun _ => ℤ) k (-∑ i, k i))

/-- The part of multidegree `k ∈ ℤⁿ` of the dual graded state space of an object `X` with `n`
components. It lies in the degree `|k| = ∑ i, k i`, so in `V' (X ⊗ S |k|)`, and consists of the
vectors of multidegree `(k, -|k|)` there: those on which each operator `ρ |k| φ` acts by the
eigenvalue that `V'` has for `(k, -|k|)`. Here `ρ m φ` stands for the value of `V'` on the cylinder
over `X ⊗ S m` twisted by the class `φ`.

Convention: Definition 5.2 prints the index of the last sphere as `-|k|`. With that index all parts with `|k| ≠ 0` are zero, and the part of multidegree `-k` lies over another surface than the part of multidegree `k` of the state space, to which Definition 5.3 makes it dual. The index is therefore `|k|` here.

See more: bcgp-non-semisimple-tqft p.34 -/
def dualMultidegreePiece (V' : Cᵒᵖ ⥤ ModuleCat.{v} ℂ) (r : ℕ) [r.AtLeastTwo] (X : C) {n : ℕ}
    (ρ : ∀ m : ℤ, (Fin (n + 1) → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) →
      Module.End ℂ ((dualGradedStateSpace S V').obj (Opposite.op X) m)) (k : Fin n → ℤ) :
    Submodule ℂ ((dualGradedStateSpace S V').obj (Opposite.op X) (∑ i, k i)) :=
  dualCylinderEigenspace r (ρ (∑ i, k i)) (Fin.snoc (α := fun _ => ℤ) k (-∑ i, k i))

end Functors

variable {K : Type v} [Field K]

section Braided

variable [BraidedCategory C]
  (glue : ∀ m n p : ℤ, m + n = p → (S m ⊗ S n ⟶ S p))
  (V : C ⥤ ModuleCat.{v} K) [V.LaxMonoidal]

def gluingMap (X Y : C) (m n p : ℤ) (h : m + n = p) :
    V.obj (X ⊗ S m) ⊗ V.obj (Y ⊗ S n) ⟶ V.obj ((X ⊗ Y) ⊗ S p) :=
  Functor.LaxMonoidal.μ V _ _ ≫ V.map (tensorμ X (S m) Y (S n) ≫ (X ⊗ Y) ◁ glue m n p h)

def gluingMapZero (e : ∀ Z : C, V.obj (Z ⊗ S 0) ≅ V.obj Z) (X Y : C) (m n : ℤ) (h : m + n = 0) :
    V.obj (X ⊗ S m) ⊗ V.obj (Y ⊗ S n) ⟶ V.obj (X ⊗ Y) :=
  gluingMap S glue V X Y m n 0 h ≫ (e (X ⊗ Y)).hom

def finGluingMap {c : ℕ}
    (glueN : ∀ (n : Fin c → ℤ) (p : ℤ), ∑ i, n i = p → (finTensor (fun i => S (n i)) ⟶ S p))
    (Z : Fin c → C) (n : Fin c → ℤ) (p : ℤ) (h : ∑ i, n i = p) :
    finTensor (fun i => V.obj (Z i ⊗ S (n i))) ⟶ V.obj (finTensor Z ⊗ S p) :=
  finLaxμ V (fun i => Z i ⊗ S (n i)) ≫
    V.map (finTensorμ Z (fun i => S (n i)) ≫ finTensor Z ◁ glueN n p h)

def finGluingMapZero {c : ℕ}
    (glueN : ∀ (n : Fin c → ℤ) (p : ℤ), ∑ i, n i = p → (finTensor (fun i => S (n i)) ⟶ S p))
    (e : ∀ Z : C, V.obj (Z ⊗ S 0) ≅ V.obj Z) (Z : Fin c → C) (n : Fin c → ℤ)
    (h : ∑ i, n i = 0) :
    finTensor (fun i => V.obj (Z i ⊗ S (n i))) ⟶ V.obj (finTensor Z) :=
  finGluingMap S V glueN Z n 0 h ≫ (e (finTensor Z)).hom

def comparisonMap (X Y : C) :
    TensorProduct K (⨁ d : ℤ, V.obj (X ⊗ S (-d))) (⨁ d : ℤ, V.obj (Y ⊗ S (-d))) →ₗ[K]
      ⨁ d : ℤ, V.obj ((X ⊗ Y) ⊗ S (-d)) :=
  toModule K (ℤ × ℤ) _
      (M := fun de => TensorProduct K (V.obj (X ⊗ S (-de.1))) (V.obj (Y ⊗ S (-de.2)))) (fun de =>
      lof K ℤ (fun f => V.obj ((X ⊗ Y) ⊗ S (-f))) (de.1 + de.2) ∘ₗ
        (gluingMap S glue V X Y (-de.1) (-de.2) (-(de.1 + de.2)) (neg_add _ _).symm).hom) ∘ₗ
    (TensorProduct.directSum K K (fun d => V.obj (X ⊗ S (-d)))
      (fun e => V.obj (Y ⊗ S (-e)))).toLinearMap

def gradedBraiding (X Y : C) (hYX : Function.Bijective (comparisonMap S glue V Y X)) :
    TensorProduct K (⨁ d : ℤ, V.obj (X ⊗ S (-d))) (⨁ d : ℤ, V.obj (Y ⊗ S (-d))) →ₗ[K]
      TensorProduct K (⨁ d : ℤ, V.obj (Y ⊗ S (-d))) (⨁ d : ℤ, V.obj (X ⊗ S (-d))) :=
  (LinearEquiv.ofBijective _ hYX).symm.toLinearMap ∘ₗ
    lmap (fun f => (V.map ((β_ X Y).hom ▷ S (-f))).hom) ∘ₗ comparisonMap S glue V X Y

end Braided

section Dual

variable [SymmetricCategory C] (split : ∀ m n p : ℤ, m + n = p → (S p ⟶ S m ⊗ S n)) (η : Kˣ)
  (V' : Cᵒᵖ ⥤ ModuleCat.{v} K) [V'.LaxMonoidal]

def dualComparisonMapInv (X Y : C) :
    TensorProduct K (⨁ a : ℤ, V'.obj (Opposite.op (X ⊗ S a)))
        (⨁ b : ℤ, V'.obj (Opposite.op (Y ⊗ S b))) →ₗ[K]
      ⨁ c : ℤ, V'.obj (Opposite.op ((X ⊗ Y) ⊗ S c)) :=
  toModule K (ℤ × ℤ) _ (M := fun ab => TensorProduct K (V'.obj (Opposite.op (X ⊗ S ab.1)))
      (V'.obj (Opposite.op (Y ⊗ S ab.2)))) (fun ab =>
      ((η⁻¹ : Kˣ) : K) • lof K ℤ (fun c => V'.obj (Opposite.op ((X ⊗ Y) ⊗ S c))) (ab.1 + ab.2) ∘ₗ
        (Functor.LaxMonoidal.μ V' (Opposite.op (X ⊗ S ab.1)) (Opposite.op (Y ⊗ S ab.2)) ≫
          V'.map ((X ⊗ Y) ◁ split ab.1 ab.2 _ rfl ≫ tensorμ X Y (S ab.1) (S ab.2)).op).hom) ∘ₗ
    (TensorProduct.directSum K K (fun a => V'.obj (Opposite.op (X ⊗ S a)))
      (fun b => V'.obj (Opposite.op (Y ⊗ S b)))).toLinearMap

def dualComparisonMap (X Y : C) (h : Function.Bijective (dualComparisonMapInv S split η V' X Y)) :
    (⨁ c : ℤ, V'.obj (Opposite.op ((X ⊗ Y) ⊗ S c))) →ₗ[K]
      TensorProduct K (⨁ a : ℤ, V'.obj (Opposite.op (X ⊗ S a)))
        (⨁ b : ℤ, V'.obj (Opposite.op (Y ⊗ S b))) :=
  (LinearEquiv.ofBijective _ h).symm.toLinearMap

def dualGradedBraiding (X Y : C)
    (hYX : Function.Bijective (dualComparisonMapInv S split η V' Y X)) :
    TensorProduct K (⨁ a : ℤ, V'.obj (Opposite.op (X ⊗ S a)))
        (⨁ b : ℤ, V'.obj (Opposite.op (Y ⊗ S b))) →ₗ[K]
      TensorProduct K (⨁ a : ℤ, V'.obj (Opposite.op (Y ⊗ S a)))
        (⨁ b : ℤ, V'.obj (Opposite.op (X ⊗ S b))) :=
  dualComparisonMap S split η V' Y X hYX ∘ₗ
    lmap (fun c => (V'.map ((β_ Y X).hom ▷ S c).op).hom) ∘ₗ dualComparisonMapInv S split η V' X Y

end Dual

end TQFT
