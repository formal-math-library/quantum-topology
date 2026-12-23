import Canon.AlgebraicTopology.CechCohomology.Exponential
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix


universe u

namespace KTheory
abbrev FGProj (R : Type u) [Ring R] : Type (u + 1) :=
  {M : ModuleCat.{u} R // Module.Finite R M ∧ Module.Projective R M}

abbrev K0 (R : Type u) [Ring R] : Type (u + 1) :=
  FreeAbelianGroup (FGProj R) ⧸ AddSubgroup.closure
    {x | ∃ L M N : FGProj R, Nonempty (L.1 ≃ₗ[R] M.1 × N.1) ∧ x = .of L - .of M - .of N}

def K0.cls {R : Type u} [Ring R] (M : FGProj R) : K0 R :=
  QuotientAddGroup.mk (FreeAbelianGroup.of M)

abbrev TopologicalK0 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :=
  K0 C(X, ℂ)

end KTheory

variable {X ι : Type u} [TopologicalSpace X]

/-- Families of scalars `c i j k : U i ∩ U j ∩ U k → ℂˣ` with
`c i j k * c i k l = c j k l * c i j l`. -/
def CechTwoCocycle (U : ι → Set X) : Type u :=
  {c : ι → ι → ι → X → ℂˣ // (∀ i j k, ContinuousOn (c i j k) (U i ∩ U j ∩ U k)) ∧
    ∀ i j k l, ∀ x ∈ U i ∩ U j ∩ U k ∩ U l, c i j k x * c i k l x = c j k l x * c i j l x}

/-- A projective bundle over `X` with fibre the projective space of `ℂⁿ`, by its transition
functions on an open cover `U` over which they lift to invertible matrices
`g i j : U i ∩ U j → GL(n)`.  The products of the lifts agree up to scalars:
`g i j * g j k = c i j k • g i k`.

See more: teleman-five-lectures-tft p.10; the projective bundle `P`, as a cocycle with values in `PGL(n)` -/
structure ProjectiveBundleCocycle (X ι : Type u) [TopologicalSpace X] (U : ι → Set X) (n : ℕ)
    [NeZero n] where
  isOpen : ∀ i, IsOpen (U i)
  iUnion_eq : ⋃ i, U i = Set.univ
  /-- The lifts of the transition functions. -/
  g : ι → ι → X → GL (Fin n) ℂ
  continuousOn_g : ∀ i j, ContinuousOn (fun x ↦ (g i j x : Matrix (Fin n) (Fin n) ℂ))
    (U i ∩ U j)
  /-- The scalars by which the products of the lifts differ. -/
  cocycle : CechTwoCocycle U
  g_mul_g : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, (g i j x * g j k x : Matrix (Fin n) (Fin n) ℂ) =
    (cocycle.1 i j k x : ℂ) • (g i k x : Matrix (Fin n) (Fin n) ℂ)

namespace ProjectiveBundleCocycle

variable {U : ι → Set X} {n : ℕ} [NeZero n] (P : ProjectiveBundleCocycle X ι U n)

include P in
theorem exists_mem (x : X) : ∃ i, x ∈ U i :=
  Set.mem_iUnion.1 (P.iUnion_eq.ge (Set.mem_univ x))

/-- The scalars of `P` as a Čech cochain. -/
def scalar (s : Fin 3 → ι) (x : X) : Additive ℂˣ :=
  .ofMul (P.cocycle.1 (s 0) (s 1) (s 2) x)

theorem continuousAt_scalar (s : Fin 3 → ι) (x : X) (hx : ∀ i, x ∈ U (s i)) :
    ContinuousAt (P.scalar s) x :=
  continuous_ofMul.continuousAt.comp ((P.cocycle.2.1 (s 0) (s 1) (s 2)).continuousAt
    ((((P.isOpen _).inter (P.isOpen _)).inter (P.isOpen _)).mem_nhds ⟨⟨hx 0, hx 1⟩, hx 2⟩))

theorem coboundary_scalar (s : Fin 4 → ι) (x : X) (hx : ∀ i, x ∈ U (s i)) :
    CechCohomology.coboundary P.scalar s x = 0 := by
  have h : P.scalar ![s 0, s 1, s 2] x + P.scalar ![s 0, s 2, s 3] x =
      P.scalar ![s 1, s 2, s 3] x + P.scalar ![s 0, s 1, s 3] x :=
    P.cocycle.2.2 (s 0) (s 1) (s 2) (s 3) x ⟨⟨⟨hx 0, hx 1⟩, hx 2⟩, hx 3⟩
  rw [CechCohomology.coboundary_apply_apply, CechCohomology.coboundary_apply, Fin.sum_univ_four,
    ← sub_eq_zero.2 h.symm]
  change (-1 : ℤ) ^ 0 • P.scalar ![s 1, s 2, s 3] x + (-1 : ℤ) ^ 1 • P.scalar ![s 0, s 2, s 3] x +
    (-1 : ℤ) ^ 2 • P.scalar ![s 0, s 1, s 3] x + (-1 : ℤ) ^ 3 • P.scalar ![s 0, s 1, s 2] x = _
  norm_num
  abel

/-- **The obstruction to lifting `P` to a vector bundle**: the class of the scalars in the
cohomology with coefficients in the functions to `GL(1)`, the image of `P` under the connecting map
of `1 → GL(1) → GL(n) → PGL(n) → 1`. -/
noncomputable def obstruction : CechCohomology X (Additive ℂˣ) 2 :=
  QuotientAddGroup.mk ⟨fun s => P.scalar fun i => (P.exists_mem (s i)).choose,
    (CechCohomology.exists_mk_comp_eq P.isOpen P.continuousAt_scalar P.coboundary_scalar
      (fun x => (P.exists_mem x).choose_spec) fun x => (P.exists_mem x).choose_spec).choose⟩

/-- **The Dixmier–Douady class** of a projective bundle `P` over a paracompact Hausdorff space: the
integral class of degree three that the exponential sequence connects to the obstruction to lifting
`P` to a vector bundle.

See more: teleman-five-lectures-tft p.10 -/
noncomputable def ddClass [T2Space X] [ParacompactSpace X] : CechCohomology X ℤ 3 :=
  CechCohomology.expConnecting X 2 P.obstruction

end ProjectiveBundleCocycle
