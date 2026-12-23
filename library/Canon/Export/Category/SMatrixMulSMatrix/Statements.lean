/-
Statement: the columns of the S-matrix are characters of the fusion ring.
-/
import Canon.TensorCat.Grothendieck
import Canon.TensorCat.Modular
import Canon.TensorCat.SemisimpleSpherical

/-!
# S-matrix columns and fusion rules

In a pre-modular category with split simple objects, products in one column of the unnormalised
S-matrix expand by the fusion rules, so each column divided by a nonzero dimension is a character
of the fusion ring.
-/

open CategoryTheory MonoidalCategory

namespace Export

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- For a pre-modular category, `S r t * S s t = d t * ∑ i, N r s i * S i t`, and for `d t ≠ 0`
the map `i ↦ S i t / d t` extends to a ring homomorphism from the fusion ring to the field.

Catalogue: qt-thm-w-export-smatrix-mul-smatrix
Convention: the simple objects of a fusion category over `k` are taken split, with endomorphism ring `k`, which is automatic over an algebraically closed field and without which the formula is false. -/
theorem sMatrix_mul_sMatrix (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsPremodular k θ)
    (hsplit : ∀ X : C, Simple X → CategoryTheory.IsSimpleObject k X)
    (r s t : TensorCat.SimpleClass C) :
    TensorCat.sMatrix k θ r t * TensorCat.sMatrix k θ s t =
        TensorCat.ribbonScalarDim k θ t.out *
          ∑ᶠ i : TensorCat.SimpleClass C, (TensorCat.fusionCoeff k r.out s.out i.out : k) *
            TensorCat.sMatrix k θ i t ∧
      (TensorCat.ribbonScalarDim k θ t.out ≠ 0 →
        ∃ φ : TensorCat.GrothendieckRing C →+* k, ∀ i : TensorCat.SimpleClass C,
          φ (TensorCat.GrothendieckRing.mk i.out) =
            TensorCat.sMatrix k θ i t / TensorCat.ribbonScalarDim k θ t.out) :=
  sorry

end Export
