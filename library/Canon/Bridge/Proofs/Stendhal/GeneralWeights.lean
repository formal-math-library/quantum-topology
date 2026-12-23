import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Grading
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Graded modules of a weight over `T^lam` for an arbitrary set of colours

For roots in an abelian group and a highest weight `Λ`, the block `y` has the weight
`Λ + ∑ b, y b • α b`. A module over the product of all `T^lam(ν)` has weight `x` when it lies in
a block of that weight; the zero module has every weight.

## Main definitions

* `Canon.Stendhal.Components.blockIdem`: the projection to a block.
* `Canon.Stendhal.Components.InWeight`: the modules of a weight.
* `Canon.Stendhal.Components.IsWeightGraded`: the finite dimensional graded ones.
-/

noncomputable section

open scoped ModuleCat.Algebra

namespace Canon.Stendhal.Components

universe u v w

open scoped Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) {X : Type w} [AddCommGroup X] (α : I → X) (Λ : X)

/-- The projection to the block `y`. -/
def blockIdem (y : I →₀ ℤ) : Components P lam := fun ν => if contentBlock ν = y then 1 else 0

/-- The weight of a block. -/
def generalWeight (y : I →₀ ℤ) : X := Λ + y.sum fun b n => n • α b

/-- A module has weight `x` when it is zero or lies in a block of that weight. -/
def InWeight (M : ModuleCat.{max u v} (Components P lam)) (x : X) : Prop :=
  Subsingleton M ∨ ∃ y, generalWeight α Λ y = x ∧ ∀ m : M, blockIdem P lam y • m = m

/-- The pieces `Pc` make `M` a finite dimensional graded module of weight `x`. -/
structure IsWeightGraded (x : X) (M : ModuleCat.{max u v} (Components P lam))
    (Pc : ℤ → Submodule k M) : Prop where
  inWeight : InWeight P lam α Λ M x
  finite : Module.Finite k M
  iSup_eq_top : iSup Pc = ⊤
  indep : iSupIndep Pc
  smul_mem : ∀ {a p : ℤ} {b : Components P lam} {m : M},
    b ∈ degree P lam a → m ∈ Pc p → b • m ∈ Pc (a + p)

variable {P lam α Λ}

/-- The value of `blockIdem` at the block of a content. -/
lemma blockIdem_contentBlock (ν : I →₀ ℕ) (b : Components P lam) :
    blockIdem P lam (contentBlock ν) * b = Pi.single ν (b ν) := funext fun μ => by
  show (if contentBlock μ = contentBlock ν then (1 : TensorProductAlgebra P lam μ) else 0) * b μ = _
  rcases eq_or_ne μ ν with rfl | h
  · rw [if_pos rfl, one_mul, Pi.single_eq_same]
  · rw [if_neg (contentBlock_injective.ne h), zero_mul, Pi.single_eq_of_ne h]

/-- A block that is not that of a content is empty. -/
lemma blockIdem_eq_zero {y : I →₀ ℤ} (h : ∀ ν, contentBlock ν ≠ y) : blockIdem P lam y = 0 :=
  funext fun ν => if_neg (h ν)

/-- The weight of the block of a content. -/
lemma generalWeight_contentBlock (ν : I →₀ ℕ) :
    generalWeight α Λ (contentBlock ν) = Λ - ν.sum fun b n => (n : ℤ) • α b := by
  rw [generalWeight, contentBlock, Finsupp.sum_neg_index (h := fun b (n : ℤ) => n • α b)
    (fun b => zero_smul ℤ _), Finsupp.sum_mapRange_index (h := fun b (n : ℤ) => -n • α b)
    (fun b => by simp), sub_eq_add_neg]
  simp only [neg_smul, Finsupp.sum_neg]

/-- Independent roots separate the blocks. -/
lemma generalWeight_injective (hroot : LinearIndependent ℤ α) :
    Function.Injective (generalWeight α Λ) := fun _ _ h =>
  linearIndependent_iff_injective_finsuppLinearCombination.1 hroot <| by
    simpa only [Finsupp.linearCombination_apply] using add_left_cancel h

/-- A module over the component of a content lies in the weight of its block. -/
lemma inWeight_restrictScalars {ν : I →₀ ℕ} {x : X} (hx : generalWeight α Λ (contentBlock ν) = x)
    (M : ModuleCat.{max u v} (TensorProductAlgebra P lam ν)) :
    InWeight P lam α Λ ((ModuleCat.restrictScalars
      (Pi.evalRingHom (fun μ => TensorProductAlgebra P lam μ) ν)).obj M) x :=
  Or.inr ⟨contentBlock ν, hx, fun m => by
    show (if contentBlock ν = contentBlock ν then (1 : TensorProductAlgebra P lam ν) else 0) •
      (m : M) = _
    rw [if_pos rfl, one_smul]⟩

end Canon.Stendhal.Components

end
