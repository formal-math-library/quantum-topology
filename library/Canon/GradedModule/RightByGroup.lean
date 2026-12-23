/-
Right modules over a graded algebra with degrees in a group that receives the integers.
-/
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Module.Opposite
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Right modules graded by a group that receives the integers

For a `ℤ`-graded algebra `A` and an additive group `Λ` with a distinguished element `1`, for
instance `Λ = ℂ`, a `Λ`-graded right module is a right module with a decomposition into pieces
indexed by `Λ` in which a homogeneous element of degree `n` of `A` raises the degree by `n`.

## Main definitions

* `RightGradedModuleCat 𝒜 Λ`: such a module; these form a preadditive category, with the maps
  that preserve the degree.
* `RightGradedModuleCat.proj M z`: the component of degree `z`.
-/

universe u v w

open CategoryTheory MulOpposite

/-- A `Λ`-graded right module over a `ℤ`-graded algebra `A`: a right module that is the internal
direct sum of additive subgroups `deg z`, `z : Λ`, with `deg z` times the piece of degree `n` of
`A` inside `deg (z + n)`.

Convention: the part defined here is the objects of the category, whose degree-preserving maps are given by its category structure; right modules over a ℤ-graded algebra, graded by any additive group with a distinguished element one, the complex numbers in the source; the pieces are additive subgroups.

See more: webster-knot-invariants-higher-rep p.63 -/
structure RightGradedModuleCat {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A]
    (𝒜 : ℤ → Submodule k A) (Λ : Type v) [AddCommGroupWithOne Λ] [DecidableEq Λ] where
  /-- The underlying type. -/
  carrier : Type u
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module Aᵐᵒᵖ carrier]
  /-- The piece of each degree. -/
  deg : Λ → AddSubgroup carrier
  /-- The module is the internal direct sum of its pieces. -/
  isInternal : DirectSum.IsInternal deg
  /-- An element of degree `n` of the algebra raises the degree by `n`. -/
  smul_mem : ∀ {n : ℤ} {z : Λ} {a : A} {m : carrier}, a ∈ 𝒜 n → m ∈ deg z →
    op a • m ∈ deg (z + (n : Λ))

namespace RightGradedModuleCat

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  {Λ : Type v} [AddCommGroupWithOne Λ] [DecidableEq Λ]

instance : CoeSort (RightGradedModuleCat 𝒜 Λ) (Type u) :=
  ⟨carrier⟩

instance (M : RightGradedModuleCat 𝒜 Λ) : AddCommGroup M :=
  M.isAddCommGroup

instance (M : RightGradedModuleCat 𝒜 Λ) : Module Aᵐᵒᵖ M :=
  M.isModule

/-- The maps that preserve the degree. -/
def homSubgroup (M N : RightGradedModuleCat 𝒜 Λ) : AddSubgroup (M →ₗ[Aᵐᵒᵖ] N) where
  carrier := {f | ∀ (z : Λ) (x : M), x ∈ M.deg z → f x ∈ N.deg z}
  add_mem' hf hg z x hx := add_mem (hf z x hx) (hg z x hx)
  zero_mem' z _ _ := (N.deg z).zero_mem
  neg_mem' hf z x hx := neg_mem (hf z x hx)

/-- The category of `Λ`-graded right modules and the maps that preserve the degree. -/
instance : Category.{u} (RightGradedModuleCat 𝒜 Λ) where
  Hom M N := homSubgroup M N
  id M := ⟨LinearMap.id, fun _ _ hx => hx⟩
  comp f g := ⟨g.1.comp f.1, fun z x hx => g.2 z _ (f.2 z x hx)⟩

instance : Preadditive (RightGradedModuleCat 𝒜 Λ) where
  homGroup M N := AddSubgroup.toAddCommGroup (homSubgroup M N)
  add_comp _ _ _ f f' g := Subtype.ext (LinearMap.comp_add f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (LinearMap.add_comp f.1 g'.1 g.1)

/-- Two morphisms with the same values are equal. -/
@[ext]
theorem hom_ext {M N : RightGradedModuleCat 𝒜 Λ} {f g : M ⟶ N} (h : ∀ x, f.1 x = g.1 x) :
    f = g :=
  Subtype.ext (LinearMap.ext h)

/-- The component of degree `z` of an element. -/
noncomputable def proj (M : RightGradedModuleCat 𝒜 Λ) (z : Λ) : M →+ M :=
  letI := M.isInternal.chooseDecomposition
  { toFun := fun x => (DirectSum.decompose M.deg x z : M)
    map_zero' := by simp
    map_add' := fun x y => by simp }

variable (M : RightGradedModuleCat 𝒜 Λ)

/-- The component of degree `z` has degree `z`. -/
theorem proj_mem (z : Λ) (x : M) : M.proj z x ∈ M.deg z := by
  let : DirectSum.Decomposition M.deg := M.isInternal.chooseDecomposition
  exact SetLike.coe_mem (DirectSum.decompose M.deg x z)

/-- An element of degree `z` is its component of degree `z`. -/
theorem proj_of_mem {z : Λ} {x : M} (hx : x ∈ M.deg z) : M.proj z x = x := by
  let : DirectSum.Decomposition M.deg := M.isInternal.chooseDecomposition
  exact DirectSum.decompose_of_mem_same M.deg hx

/-- An element of degree `z` has no component of another degree. -/
theorem proj_of_mem_ne {z z' : Λ} {x : M} (hx : x ∈ M.deg z) (h : z ≠ z') : M.proj z' x = 0 := by
  let : DirectSum.Decomposition M.deg := M.isInternal.chooseDecomposition
  exact DirectSum.decompose_of_mem_ne M.deg hx h

/-- An element is the sum of its components. -/
theorem exists_sum_proj (x : M) :
    ∃ s : Finset Λ, ∀ t : Finset Λ, s ⊆ t → ∑ z ∈ t, M.proj z x = x := by
  classical
  let : DirectSum.Decomposition M.deg := M.isInternal.chooseDecomposition
  refine ⟨(DirectSum.decompose M.deg x).support, fun t ht => ?_⟩
  rw [← Finset.sum_subset ht]
  · exact DirectSum.sum_support_decompose M.deg x
  · intro z _ hz
    show ((DirectSum.decompose M.deg x z : M.deg z) : M) = 0
    rw [DFinsupp.notMem_support_iff.1 hz]
    rfl

/-- A statement that holds for `0`, for homogeneous elements and for sums holds everywhere. -/
theorem induction_deg {motive : M → Prop} (zero : motive 0)
    (homogeneous : ∀ z, ∀ x ∈ M.deg z, motive x)
    (add : ∀ x y, motive x → motive y → motive (x + y)) (x : M) : motive x := by
  let : DirectSum.Decomposition M.deg := M.isInternal.chooseDecomposition
  exact DirectSum.Decomposition.inductionOn M.deg zero (fun {z} x => homogeneous z x x.2) add x

/-- A morphism commutes with taking components. -/
theorem map_proj {N : RightGradedModuleCat 𝒜 Λ} (f : M ⟶ N) (z : Λ) (x : M) :
    f.1 (M.proj z x) = N.proj z (f.1 x) := by
  induction x using M.induction_deg with
  | zero => simp
  | homogeneous z' x hx =>
    by_cases h : z' = z
    · subst h
      rw [M.proj_of_mem hx, N.proj_of_mem (f.2 _ x hx)]
    · rw [M.proj_of_mem_ne hx h, N.proj_of_mem_ne (f.2 _ x hx) h, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end RightGradedModuleCat
