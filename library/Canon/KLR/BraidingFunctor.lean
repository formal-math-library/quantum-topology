/-
The braiding functor between derived categories of graded modules over tensor product algebras,
after Webster, Knot invariants and higher representation theory, §6.1.
-/
import Canon.GradedModule.RightTensor
import Canon.Lemmas.CategoryTheory.Abelian.Pi
import Canon.Lemmas.GradedModule.RightByGroupAbelian
import Canon.Lemmas.Homology.LeftDerivedMinus
import Canon.Lemmas.KLR.BraidingBimoduleGrading
import Mathlib.Analysis.Complex.Basic

/-!
# The braiding functor

For a permutation `w` of the red strands the bimodule `B_w` is graded by the complex numbers:
the degree of a diagram is that of Stendhal diagrams, a crossing of red strands labelled `λ` and
`λ'` contributing `-⟨λ, λ'⟩`. Tensoring with it, derived on the left, is the braiding functor
`D⁻(V^λ_ℂ) ⥤ D⁻(V^{w·λ}_ℂ)`.

## Main definitions

* `KLR.ComplexGradedModules C Q lam ν`: the category `V^λ_ℂ`, for one block.
* `KLR.AllGradedModules C Q lam`: the category `V^λ_ℂ`, for all blocks.
* `KLR.BraidingBimodule.gradedBimodule B Q lam μ w ν`: the graded bimodule `B_w`.
* `KLR.braidingFunctor B Q lam μ w`: the functor `M ↦ M ⊗^L B_w` on all modules.
-/

universe u v w₁ w₂

open CategoryTheory

namespace KLR

variable {I : Type u} {k : Type v} [Field k] (C : QuantumGroup.CartanDatum I)
  (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (KLRAlgebra.IsHomogeneous C.pairing Q)] {l : ℕ} (lam : Fin l → I → ℕ)
  (ν : Multiset I)

/-- The category `V^λ_ℂ` for the block `T^λ_ν` of the tensor product algebra over the field `k`:
the right modules over `T^λ_ν` graded by the complex numbers, a homogeneous element of degree
`n` of the algebra raising the degree by the integer `n`, with the homomorphisms that preserve
the degree. The algebra has its grading by the degrees of Stendhal diagrams. The category for
the whole algebra is the product over the multisets `ν` of black labels.

The modules may have any dimension, as the projective modules that resolve them do; Webster's
`V^λ` of finite-dimensional modules is a full subcategory. -/
noncomputable abbrev ComplexGradedModules : Cat.{max u v, max u v + 1} :=
  ⟨RightGradedModuleCat (TensorProductAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν) ℂ,
    inferInstance⟩

/-- The category `V^λ_ℂ`: the right modules over the whole algebra `T^λ`, the direct sum of its
blocks `T^λ_ν`, graded by the complex numbers and unital for the idempotents of the blocks. Such
a module is a family of modules over the blocks, of any dimension and with any number of blocks
on which it is not zero: the category is larger than that of the finite-dimensional modules. -/
def AllGradedModules : Type (max u v + 1) :=
  ∀ ν : Multiset I, ComplexGradedModules C Q lam ν

noncomputable instance : Category.{max u v} (AllGradedModules C Q lam) :=
  inferInstanceAs (Category (∀ ν : Multiset I, ComplexGradedModules C Q lam ν))

noncomputable instance : Abelian (AllGradedModules C Q lam) :=
  CategoryTheory.PiAbelian.abelian (C := fun ν : Multiset I => ComplexGradedModules C Q lam ν)

instance : EnoughProjectives (AllGradedModules C Q lam) :=
  CategoryTheory.PiAbelian.enoughProjectives (C := fun ν : Multiset I => ComplexGradedModules C Q lam ν)

section

variable {C : QuantumGroup.CartanDatum I} [Fintype I] {h : Type*} [AddCommGroup h] [Module ℂ h]
  {Rz : QuantumGroup.Realization C h} (B : Rz.InvariantForm)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (KLRAlgebra.IsHomogeneous C.pairing Q)]
  (lam : Fin l → I → ℕ) (μ : RedWeights Rz lam) (w : Equiv.Perm (Fin l)) (ν : Multiset I)

namespace BraidingBimodule

/-- The bimodule `B_w` of `w`-Stendhal diagrams modulo the local relations and the violated
diagrams, with `T^λ` at the top and `T^{w·λ}` at the bottom, graded by the complex numbers: the
piece of degree `z` is spanned by the classes of the diagrams of degree `z`, in which a crossing
of two red strands with the weights `λ` and `λ'` counts `-⟨λ, λ'⟩`. By
`KLR.BraidingBimodule.exists_addEquiv_gradedBimodule` it is the span of the diagrams drawn in the
strip, up to isotopy, modulo the local relations, the moves (6.21a–c) and the violated diagrams,
with its two actions by stacking and its degrees.

Convention: one block, for the multiset ν of black labels; w·λ = lam ∘ w⁻¹; the pairing of weights from the Cartan matrix is an invariant form of a realization, unique when the matrix is invertible; μ_a is a linear form on the Cartan subalgebra with values lam a on the simple coroots.

See more: webster-knot-invariants-higher-rep p.63
See more: standard textbooks -/
noncomputable def gradedBimodule :
    RightGradedModuleCat.GradedBimodule
      (TensorProductAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)
      (TensorProductAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q (lam ∘ ⇑w⁻¹) ν) ℂ where
  carrier := BraidingBimodule Q lam w ν
  central := central
  deg z := (Submodule.span k
    ((fun x => mk Q lam w ν (Submodule.Quotient.mk (WStendhalModule.of x))) ''
      {x | WStendhalDiagram.degree B μ x.2.2 = z})).toAddSubgroup
  isInternal := isInternal_deg
  smul_mem := fun ha hp => smul_mem_deg ha hp
  op_smul_mem := fun hb hp => op_smul_mem_deg hb hp
  algebraMap_smul_mem := fun r _ _ hp => algebraMap_smul_mem_deg r hp

/-- The functor `M ↦ M ⊗_{T^λ} B_w` from the modules over `T^λ` to those over `T^{w·λ}`: block
by block the tensor product with the bimodule of that block. -/
noncomputable def tensorAll :
    AllGradedModules C Q lam ⥤ AllGradedModules C Q (lam ∘ ⇑w⁻¹) :=
  Functor.pi fun ν => (gradedBimodule B Q lam μ w ν).tensor

instance : (tensorAll B Q lam μ w).Additive :=
  CategoryTheory.PiAbelian.functor_additive _

end BraidingBimodule

/-- The braiding functor `B_w : D⁻(V^λ_ℂ) ⥤ D⁻(V^{w·λ}_ℂ)`: the left derived functor of
`M ↦ M ⊗_{T^λ} B_w` on the bounded above derived categories of all graded modules over `T^λ`.
As `T^λ` is the direct sum of its blocks `T^λ_ν`, over the multisets `ν` of black labels, a
module over it is a family of modules over the blocks, and `M ⊗_{T^λ} B_w` is the family of the
tensor products with the bimodules of `w`-Stendhal diagrams modulo the local relations and the
violated diagrams, with `T^λ` at the top and `T^{w·λ}` at the bottom, a crossing of red strands
with the weights `λ`, `λ'` having the degree `-⟨λ, λ'⟩`. The derived functor is the tensor
product applied termwise to a bounded above complex of projective modules isomorphic to the
given object. The functor `B_j` of a simple reflection is this functor for
`w = Equiv.swap (KLRAlgebra.lo j) (KLRAlgebra.hi j)`.

Convention: V^λ_ℂ is the product of the blocks, modules being unital for the block idempotents; w·λ = lam ∘ w⁻¹; the pairing is an invariant form of a realization, μ the weights of the red strands; Q homogeneous makes T^λ and B_w graded; derived categories for any choice of localization.

See more: webster-knot-invariants-higher-rep p.64
See more: webster-knot-invariants-higher-rep p.64 -/
noncomputable def braidingFunctor
    [HasDerivedCategory.{w₁} (AllGradedModules C Q lam)]
    [HasDerivedCategory.{w₂} (AllGradedModules C Q (lam ∘ ⇑w⁻¹))] :
    DerivedCategory.Minus (AllGradedModules C Q lam) ⥤
      DerivedCategory.Minus (AllGradedModules C Q (lam ∘ ⇑w⁻¹)) :=
  (BraidingBimodule.tensorAll B Q lam μ w).leftDerivedMinus

end

end KLR
