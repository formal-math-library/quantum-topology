import Mathlib.CategoryTheory.Products.Basic
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Vector bundles on sets

A vector bundle on a set `T` over a field `k` is a family of vector spaces `k ^ r`, given by its
ranks. The morphisms are families of matrices.

## Main definitions

* `ComplementaryLemmas.Spectral.FiniteSets.VectorBundle`: the category of vector bundles on a set.
* `ComplementaryLemmas.Spectral.FiniteSets.VectorBundle.tensor`: the tensor product.
* `ComplementaryLemmas.Spectral.FiniteSets.VectorBundle.pullback`: the pullback along a map.
-/

universe w

open CategoryTheory Matrix
open scoped Kronecker

noncomputable section

namespace ComplementaryLemmas.Spectral.FiniteSets

/-- A vector bundle on the set `T` over `k`, given by its ranks. -/
structure VectorBundle (k T : Type w) where
  /-- The rank at a point. -/
  rank : T → ℕ

namespace VectorBundle

variable {k T U V : Type w}

/-- Vector bundles with the same ranks are equal. -/
@[ext]
theorem ext {E F : VectorBundle k T} (h : ∀ x, E.rank x = F.rank x) : E = F :=
  congrArg mk (funext h)

variable [Field k]

instance : Category.{w} (VectorBundle k T) where
  Hom E F := ∀ x, Matrix (Fin (E.rank x)) (Fin (F.rank x)) k
  id _ _ := 1
  comp f g x := f x * g x
  id_comp f := funext fun x => Matrix.one_mul (f x)
  comp_id f := funext fun x => Matrix.mul_one (f x)
  assoc f g h := funext fun x => Matrix.mul_assoc (f x) (g x) (h x)

/-- The pullback of vector bundles along a map. -/
def pullback (f : U → T) : VectorBundle k T ⥤ VectorBundle k U where
  obj E := ⟨E.rank ∘ f⟩
  map φ x := φ (f x)

/-- The trivial line bundle. -/
def unit (k T : Type w) : VectorBundle k T := ⟨fun _ => 1⟩

/-- The tensor product of vector bundles. -/
def tensor : VectorBundle k T × VectorBundle k T ⥤ VectorBundle k T where
  obj p := ⟨fun x => p.1.rank x * p.2.rank x⟩
  map φ x := (φ.1 x ⊗ₖ φ.2 x).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  map_id p := funext fun x => by
    change ((1 : Matrix _ _ k) ⊗ₖ (1 : Matrix _ _ k)).submatrix _ _ = 1
    rw [one_kronecker_one, submatrix_one_equiv]
  map_comp φ ψ := funext fun x => by
    change ((φ.1 x * ψ.1 x) ⊗ₖ (φ.2 x * ψ.2 x)).submatrix _ _ = _ * _
    rw [mul_kronecker_mul, submatrix_mul_equiv]

/-- Pullback commutes with tensor products. -/
theorem pullback_tensor (f : U → T) :
    ((pullback f).prod (pullback f)) ⋙ tensor (k := k) = tensor ⋙ pullback f := rfl

/-- Isomorphic vector bundles have the same ranks. -/
theorem eq_of_iso {E F : VectorBundle k T} (e : E ≅ F) : E = F :=
  ext fun x => by
    have h₁ : e.hom x * e.inv x = 1 := congrFun e.hom_inv_id x
    have h₂ : e.inv x * e.hom x = 1 := congrFun e.inv_hom_id x
    simpa using square_of_invertible _ _ h₁ h₂

/-- A morphism is an isomorphism if its matrices are invertible. -/
theorem isIso_of_forall {E F : VectorBundle k T} {φ : E ⟶ F}
    (h : ∀ x, ∃ N : Matrix (Fin (F.rank x)) (Fin (E.rank x)) k, φ x * N = 1 ∧ N * φ x = 1) :
    IsIso φ := by
  choose N h₁ h₂ using h
  exact ⟨N, funext h₁, funext h₂⟩

/-- A morphism is an isomorphism if its pullback along a surjection is one. -/
theorem isIso_of_isIso_pullback {f : U → T} (hf : Function.Surjective f) {E F : VectorBundle k T}
    {φ : E ⟶ F} (h : IsIso ((pullback f).map φ)) : IsIso φ :=
  isIso_of_forall fun x => by
    obtain ⟨u, rfl⟩ := hf x
    exact ⟨inv ((pullback f).map φ) u, congrFun (IsIso.hom_inv_id ((pullback f).map φ)) u,
      congrFun (IsIso.inv_hom_id ((pullback f).map φ)) u⟩

/-- The evaluation of a vector bundle on itself: the standard form on each fibre. -/
def ev (E : VectorBundle k T) : tensor.obj (E, E) ⟶ unit k T := fun _ =>
  Matrix.of fun i _ => if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm i).2 then 1 else 0

/-- The evaluation of the trivial line bundle is an isomorphism. -/
theorem isIso_ev_unit : IsIso (ev (unit k T)) := by
  have h : ev (unit k T) = 𝟙 (unit k T) := funext fun x => Matrix.ext fun (i j : Fin 1) => by
    rw [Subsingleton.elim i j]
    exact (if_pos (Subsingleton.elim (α := Fin 1) _ _)).trans (one_apply_eq j).symm
  rw [h]
  exact inferInstanceAs (IsIso (𝟙 (unit k T)))

end VectorBundle

end ComplementaryLemmas.Spectral.FiniteSets
