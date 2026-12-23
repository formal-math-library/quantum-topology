import Canon.CategoryTheory.Basic
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Homology.Opposite

universe v u

open CategoryTheory Limits Opposite

/-- The total-complex data on the opposite shapes `c₁.symm`, `c₂.symm`, `c₁₂.symm`: same index map,
signs reindexed so that, after passing back from `Cᵒᵖ`, each differential carries the sign at its
source as in `Tot⊕`. Used to define the product total complex.
See more: Dugger, A primer on homotopy colimits, §19.8, unnumbered.
Catalogue: ht-con-total-complex-of-a-double-complex. -/
noncomputable instance TotalComplexShape.symmShapes {I₁ I₂ I₁₂ : Type*} (c₁ : ComplexShape I₁)
    (c₂ : ComplexShape I₂) (c₁₂ : ComplexShape I₁₂) [TotalComplexShape c₁ c₂ c₁₂] :
    TotalComplexShape c₁.symm c₂.symm c₁₂.symm where
  π := ComplexShape.π c₁ c₂ c₁₂
  ε₁ := fun ⟨i₁, i₂⟩ => ComplexShape.ε₁ c₁ c₂ c₁₂ ⟨c₁.prev i₁, i₂⟩
  ε₂ := fun ⟨i₁, i₂⟩ => ComplexShape.ε₂ c₁ c₂ c₁₂ ⟨i₁, c₂.prev i₂⟩
  rel₁ h i₂ := ComplexShape.rel_π₁ (c₁ := c₁) c₂ c₁₂ h i₂
  rel₂ i₁ _ _ h := ComplexShape.rel_π₂ (c₂ := c₂) c₁ c₁₂ i₁ h
  ε₂_ε₁ {i₁ i₁' i₂ i₂'} h₁ h₂ := by
    have h := ComplexShape.ε₂_ε₁ (c₁ := c₁) (c₂ := c₂) c₁₂ (i₁ := i₁') (i₂ := i₂') h₁ h₂
    dsimp only
    rw [c₁.prev_eq' h₁, c₂.prev_eq' h₂]
    rw [neg_mul] at h ⊢
    rw [mul_comm (ComplexShape.ε₁ c₁ c₂ c₁₂ (i₁', i₂)), h, neg_neg, mul_comm]

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {I₁ I₂ I₁₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  (K : HomologicalComplex₂ C c₁ c₂) (c₁₂ : ComplexShape I₁₂) [TotalComplexShape c₁ c₂ c₁₂]
  [DecidableEq I₁₂]

/-- The opposite double complex `D^op` in `Cᵒᵖ`, with `(D^op)_{p,q} = op D_{p,q}` and both shapes
reversed. Used to define the product total complex.
See more: Dugger, A primer on homotopy colimits, §19.8, unnumbered.
Catalogue: ht-con-total-complex-of-a-double-complex. -/
noncomputable def opBicomplex : HomologicalComplex₂ Cᵒᵖ c₁.symm c₂.symm :=
  ((HomologicalComplex.opFunctor C c₂).mapHomologicalComplex c₁.symm).obj
    ((HomologicalComplex.opFunctor (HomologicalComplex C c₂) c₁).obj (op K))

/-- The products `∏_{π(p, q) = n} D_{p,q}` defining `Tot^Π(D)` exist (coproducts in `Cᵒᵖ`).
See more: Dugger, A primer on homotopy colimits, §19.8, unnumbered.
Catalogue: ht-con-total-complex-of-a-double-complex. -/
abbrev HasTotalProd : Prop := K.opBicomplex.HasTotal c₁₂.symm

variable [K.HasTotalProd c₁₂]

/-- The product total complex `Tot^Π(D)`, `Tot^Π(D)_n = ∏_{π(p, q) = n} D_{p,q}`, with the
differential `ε₁ d^h + ε₂ d^v` of `Tot⊕` (`HomologicalComplex₂.total`); it is `Tot⊕` of `D^op`
read back in `C`. Dugger writes `Tot⊗`; it agrees with `Tot⊕` when each fibre of `π` is finite.
See more: Dugger, A primer on homotopy colimits, §19.8, unnumbered.
Catalogue: ht-con-total-complex-of-a-double-complex. -/
noncomputable def totalProd : HomologicalComplex C c₁₂ :=
  (HomologicalComplex.unopFunctor C c₁₂.symm).obj (op (K.opBicomplex.total c₁₂.symm))

/-- The projection `Tot^Π(D)_n ⟶ D_{p,q}` onto a factor, for `π(p, q) = n`.
See more: Dugger, A primer on homotopy colimits, §19.8, unnumbered.
Catalogue: ht-con-total-complex-of-a-double-complex. -/
noncomputable def πTotalProd (i₁ : I₁) (i₂ : I₂) (i₁₂ : I₁₂)
    (h : ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂) = i₁₂) :
    (K.totalProd c₁₂).X i₁₂ ⟶ (K.X i₁).X i₂ :=
  (K.opBicomplex.ιTotal c₁₂.symm i₁ i₂ i₁₂ h).unop

end HomologicalComplex₂

namespace AlgebraicTopology

variable (A : Type u) [Category.{v} A] [Preadditive A] {ι : Type*} (c : ComplexShape ι)

/-- `X^alt`: for a simplicial object `X_*` in complexes over `A`
(Dugger: in `Ch≥0(A)`, `c = down ℕ`), the double complex `X^alt_{p,q} = (X_p)_q` whose
horizontal differential is the alternating sum
`∑ᵢ (-1)ⁱ dᵢ` of the face maps of `X_*` (taken in the additive category of complexes) and whose
vertical differential is that of each `X_p`. It is the alternating face map complex of `X_*`.
See more: Dugger, A primer on homotopy colimits, §19.8, unnumbered.
Catalogue: ht-con-the-double-complex-x-alt-from-a-simplicial-object-in-ch-0-a. -/
noncomputable def alternatingFaceMapDoubleComplex :
    SimplicialObject (HomologicalComplex A c) ⥤ HomologicalComplex₂ A (ComplexShape.down ℕ) c :=
  alternatingFaceMapComplex (HomologicalComplex A c)

/-- `Z^alt`: for a cosimplicial object `Z^*` in complexes over `A` (Dugger: in `Ch≤0(A)`, which
is `CochainComplex A ℕ`, `c = up ℕ`), the double complex `Z^alt_{p,q} = (Z^p)_q` whose horizontal
differential is the alternating sum `∑ᵢ (-1)ⁱ dⁱ` of the coface maps, raising `p`, and whose
vertical differential is that of each `Z^p`. It is the alternating coface map complex of `Z^*`.
See more: Dugger, A primer on homotopy colimits, §19.8, unnumbered.
Catalogue: ht-con-the-double-complex-z-alt-from-a-cosimplicial-object-in-ch-0. -/
noncomputable def alternatingCofaceMapDoubleComplex :
    CosimplicialObject (HomologicalComplex A c) ⥤ HomologicalComplex₂ A (ComplexShape.up ℕ) c :=
  alternatingCofaceMapComplex (HomologicalComplex A c)

end AlgebraicTopology
