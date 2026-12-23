/-
The projective tensor product of two topological vector spaces and its completion.
-/
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Topology.Algebra.GroupCompletion

/-!
# The completed projective tensor product

Let `E` and `F` be topological vector spaces over a normed field `𝕜`; the sources take Hausdorff
locally convex spaces over the real or the complex numbers.  Two seminorms `p` on `E` and `q` on
`F` give a seminorm `p ⊗ q` on the algebraic tensor product `E ⊗ F`: its value at `u` is the
infimum of the sums `∑ p xᵢ * q yᵢ` over the finite expressions `u = ∑ xᵢ ⊗ yᵢ`.  The seminorms
`p ⊗ q`, for `p` and `q` continuous, define the projective tensor topology on `E ⊗ F`, and the
completion of `E ⊗ F` for this topology is the completed projective tensor product of `E` and
`F`.

## Main definitions

* `CompletedProjectiveTensorProduct.tensorSeminorm p q`: the seminorm `p ⊗ q` on `E ⊗ F`.
* `ProjectiveTensorProduct 𝕜 E F`: the tensor product `E ⊗ F` with the projective tensor
  topology.
* `CompletedProjectiveTensorProduct 𝕜 E F`: the completion of the projective tensor product.
-/

noncomputable section

open scoped TensorProduct

namespace CompletedProjectiveTensorProduct

variable {𝕜 E F : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F]
  [Module 𝕜 F]

/-- The sum `∑ xᵢ ⊗ yᵢ` of the pure tensors of a finite list of pairs `(xᵢ, yᵢ)`: the list is
a finite expression of this element of the tensor product. -/
def tensorSum (l : List (E × F)) : E ⊗[𝕜] F :=
  (l.map fun z => z.1 ⊗ₜ[𝕜] z.2).sum

/-- The sum `∑ p xᵢ * q yᵢ` over a finite list of pairs `(xᵢ, yᵢ)`. -/
def crossSum (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (l : List (E × F)) : ℝ :=
  (l.map fun z => p z.1 * q z.2).sum

/-- Every element of a tensor product has a finite expression. -/
theorem exists_tensorSum_eq (u : E ⊗[𝕜] F) :
    ∃ l : List (E × F), tensorSum (𝕜 := 𝕜) l = u := by
  induction u using TensorProduct.induction_on with
  | zero => exact ⟨[], rfl⟩
  | tmul x y => exact ⟨[(x, y)], by simp [tensorSum]⟩
  | add u v hu hv =>
    obtain ⟨l, rfl⟩ := hu
    obtain ⟨l', rfl⟩ := hv
    exact ⟨l ++ l', by simp [tensorSum]⟩

/-- The sums `∑ p xᵢ * q yᵢ` are not negative. -/
theorem crossSum_nonneg (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F)
    (l : List (E × F)) : 0 ≤ crossSum p q l := by
  refine List.sum_nonneg fun r hr => ?_
  obtain ⟨z, -, rfl⟩ := List.mem_map.mp hr
  exact mul_nonneg (apply_nonneg p _) (apply_nonneg q _)

/-- The sum of the empty expression is `0`. -/
theorem crossSum_nil (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) :
    crossSum p q [] = 0 := by
  simp [crossSum]

/-- The sum of two expressions put end to end is at most the sum of their sums. -/
theorem crossSum_append_le (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F)
    (l l' : List (E × F)) : crossSum p q (l ++ l') ≤ crossSum p q l + crossSum p q l' := by
  simp [crossSum]

/-- The sum of an expression whose first entries are multiplied by a scalar `c` is the sum of
the expression multiplied by `‖c‖`. -/
theorem crossSum_map_smul (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (c : 𝕜)
    (l : List (E × F)) : crossSum p q (l.map fun z => (c • z.1, z.2)) = ‖c‖ * crossSum p q l := by
  induction l with
  | nil => simp [crossSum]
  | cons a l ih =>
    simp only [crossSum, List.map_cons, List.sum_cons, mul_add] at ih ⊢
    rw [ih, map_smul_eq_mul, mul_assoc]

/-- The sums `∑ p xᵢ * q yᵢ` over the finite expressions of `u` are bounded below. -/
theorem bddBelow_range_crossSum (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F)
    (u : E ⊗[𝕜] F) :
    BddBelow (Set.range fun l : {l : List (E × F) // tensorSum (𝕜 := 𝕜) l = u} =>
      crossSum p q l.1) :=
  ⟨0, by rintro _ ⟨l, rfl⟩; exact crossSum_nonneg p q l.1⟩

/-- An expression whose first entries are multiplied by a scalar `c` is an expression of the
multiple by `c` of the element. -/
theorem tensorSum_map_smul (c : 𝕜) (l : List (E × F)) :
    tensorSum (𝕜 := 𝕜) (l.map fun z => (c • z.1, z.2)) = c • tensorSum (𝕜 := 𝕜) l := by
  induction l with
  | nil => simp [tensorSum]
  | cons a l ih =>
    simp only [tensorSum, List.map_cons, List.sum_cons, smul_add] at ih ⊢
    rw [ih, TensorProduct.smul_tmul']

/-- The tensor product `p ⊗ q` of a seminorm `p` on `E` and a seminorm `q` on `F`: the seminorm
on the algebraic tensor product `E ⊗ F` whose value at `u` is the infimum of the sums
`∑ p xᵢ * q yᵢ` over all the finite expressions `u = ∑ xᵢ ⊗ yᵢ` of `u` as a sum of pure
tensors.  A finite expression is a finite list of pairs `(xᵢ, yᵢ)`, the empty list being an
expression of `0`. -/
def tensorSeminorm (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) : Seminorm 𝕜 (E ⊗[𝕜] F) :=
  Seminorm.ofSMulLE
    (fun u => ⨅ l : {l : List (E × F) // tensorSum (𝕜 := 𝕜) l = u}, crossSum p q l.1)
    (le_antisymm
      (ciInf_le_of_le (bddBelow_range_crossSum p q 0) ⟨[], rfl⟩ (crossSum_nil p q).le)
      (Real.iInf_nonneg fun l => crossSum_nonneg p q l.1))
    (fun u v => by
      have : Nonempty {l : List (E × F) // tensorSum (𝕜 := 𝕜) l = u} :=
        let ⟨l, hl⟩ := exists_tensorSum_eq u; ⟨⟨l, hl⟩⟩
      have : Nonempty {l : List (E × F) // tensorSum (𝕜 := 𝕜) l = v} :=
        let ⟨l, hl⟩ := exists_tensorSum_eq v; ⟨⟨l, hl⟩⟩
      refine le_ciInf_add_ciInf fun l l' => ?_
      obtain ⟨l, rfl⟩ := l
      obtain ⟨l', rfl⟩ := l'
      exact ciInf_le_of_le (bddBelow_range_crossSum p q _)
        ⟨l ++ l', by simp [tensorSum]⟩ (crossSum_append_le p q l l'))
    (fun c u => by
      have : Nonempty {l : List (E × F) // tensorSum (𝕜 := 𝕜) l = u} :=
        let ⟨l, hl⟩ := exists_tensorSum_eq u; ⟨⟨l, hl⟩⟩
      rw [Real.mul_iInf_of_nonneg (norm_nonneg c)]
      refine le_ciInf fun l => ?_
      obtain ⟨l, rfl⟩ := l
      exact ciInf_le_of_le (bddBelow_range_crossSum p q _)
        ⟨l.map fun z => (c • z.1, z.2), tensorSum_map_smul c l⟩
        (crossSum_map_smul p q c l).le)

/-- The value of `p ⊗ q` at `u` is at most the sum `∑ p xᵢ * q yᵢ` of each finite expression
`u = ∑ xᵢ ⊗ yᵢ`. -/
theorem tensorSeminorm_le_crossSum (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (l : List (E × F)) :
    tensorSeminorm p q (tensorSum l) ≤ crossSum p q l :=
  ciInf_le (bddBelow_range_crossSum p q _)
    (⟨l, rfl⟩ : {l' : List (E × F) // tensorSum (𝕜 := 𝕜) l' = tensorSum l})

/-- A number below the sums `∑ p xᵢ * q yᵢ` of all the finite expressions of `u` is below the
value of `p ⊗ q` at `u`. -/
theorem le_tensorSeminorm_apply (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) {u : E ⊗[𝕜] F} {r : ℝ}
    (h : ∀ l : List (E × F), tensorSum l = u → r ≤ crossSum p q l) :
    r ≤ tensorSeminorm p q u := by
  have : Nonempty {l : List (E × F) // tensorSum (𝕜 := 𝕜) l = u} :=
    let ⟨l, hl⟩ := exists_tensorSum_eq u; ⟨⟨l, hl⟩⟩
  exact le_ciInf fun l => h l.1 l.2

end CompletedProjectiveTensorProduct

section ProjectiveTensorProduct

/-- The projective tensor product `E ⊗_π F` of two topological vector spaces over a normed
field `𝕜`: the algebraic tensor product `E ⊗ F` over `𝕜`, a copy of it that carries the
projective tensor topology, the topology defined by the family of all the seminorms `p ⊗ q`,
where `p` is a continuous seminorm on `E` and `q` a continuous seminorm on `F`. -/
def ProjectiveTensorProduct (𝕜 E F : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] : Type _ :=
  E ⊗[𝕜] F

variable (𝕜 E F : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

namespace ProjectiveTensorProduct

instance : AddCommGroup (ProjectiveTensorProduct 𝕜 E F) :=
  inferInstanceAs (AddCommGroup (E ⊗[𝕜] F))

instance : Module 𝕜 (ProjectiveTensorProduct 𝕜 E F) :=
  inferInstanceAs (Module 𝕜 (E ⊗[𝕜] F))

/-- The family of the seminorms `p ⊗ q` on `E ⊗ F`, indexed by the pairs of a continuous
seminorm `p` on `E` and a continuous seminorm `q` on `F`. -/
def seminormFamily : SeminormFamily 𝕜 (ProjectiveTensorProduct 𝕜 E F)
    ({p : Seminorm 𝕜 E // Continuous p} × {q : Seminorm 𝕜 F // Continuous q}) :=
  fun i => CompletedProjectiveTensorProduct.tensorSeminorm i.1.1 i.2.1

instance : TopologicalSpace (ProjectiveTensorProduct 𝕜 E F) :=
  (seminormFamily 𝕜 E F).moduleFilterBasis.topology

/-- The projective tensor topology is the topology of the family of the seminorms `p ⊗ q`. -/
theorem withSeminorms : WithSeminorms (seminormFamily 𝕜 E F) :=
  ⟨rfl⟩

instance : IsTopologicalAddGroup (ProjectiveTensorProduct 𝕜 E F) :=
  (withSeminorms 𝕜 E F).topologicalAddGroup

instance : ContinuousSMul 𝕜 (ProjectiveTensorProduct 𝕜 E F) :=
  (withSeminorms 𝕜 E F).continuousSMul

/-- The uniform structure of the projective tensor product, that of its additive group. -/
instance : UniformSpace (ProjectiveTensorProduct 𝕜 E F) :=
  IsTopologicalAddGroup.rightUniformSpace _

instance : IsUniformAddGroup (ProjectiveTensorProduct 𝕜 E F) :=
  isUniformAddGroup_of_addCommGroup

instance : UniformContinuousConstSMul 𝕜 (ProjectiveTensorProduct 𝕜 E F) :=
  uniformContinuousConstSMul_of_continuousConstSMul 𝕜 _

variable {𝕜 E F}

/-- The pure tensor `x ⊗ y` as an element of the projective tensor product. -/
def tmul (x : E) (y : F) : ProjectiveTensorProduct 𝕜 E F :=
  x ⊗ₜ[𝕜] y

end ProjectiveTensorProduct

/-- The completed projective tensor product `E ⊗̂_π F` of two topological vector spaces `E` and
`F` over a normed field `𝕜`: the completion of the projective tensor product `E ⊗_π F`, which is
the algebraic tensor product `E ⊗ F` with the topology defined by the seminorms `p ⊗ q`, for `p`
a continuous seminorm on `E` and `q` a continuous seminorm on `F`.  It is a complete Hausdorff
topological vector space, locally convex, and the canonical map from `E ⊗_π F` has dense image
and induces the projective tensor topology.

See more: standard textbooks
Convention: `E` and `F` are any topological vector spaces over a normed field and the completion is the Hausdorff completion; for Hausdorff locally convex spaces over the real or the complex numbers, as in the sources, `E ⊗_π F` is Hausdorff and is a dense subspace of the completion. -/
abbrev CompletedProjectiveTensorProduct : Type _ :=
  UniformSpace.Completion (ProjectiveTensorProduct 𝕜 E F)

namespace CompletedProjectiveTensorProduct

variable {𝕜 E F}

/-- The pure tensor `x ⊗ y` as an element of the completed projective tensor product: the image
of the pure tensor `x ⊗ y` of the projective tensor product under the canonical map. -/
def tmul (x : E) (y : F) : CompletedProjectiveTensorProduct 𝕜 E F :=
  (ProjectiveTensorProduct.tmul x y : ProjectiveTensorProduct 𝕜 E F)

end CompletedProjectiveTensorProduct

end ProjectiveTensorProduct
