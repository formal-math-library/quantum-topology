import Canon.LinearAlgebraicGroup.LieAlgebra
import Canon.Lie.RootLength
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Classical
import Canon.Other.Proofs.QuantumGroup.RootDatum.Reductive
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-!
# The modules of the Lie algebra of a reductive group as weight representations

The Lie algebra of a reductive group with a maximal torus is read through a root datum: a
homomorphism `Ψ` of Serre's Lie algebra into it and a map `φ` of the lattice to the linear forms
on the Lie algebra of the torus. A finite-dimensional module on which this torus algebra acts
diagonally with weights in the lattice is a weight representation of the root datum at one.

## Main definitions

* `Bridge.FormalRep.IsGroupMatch`: the root datum is that of the group, with the form.
* `Bridge.FormalRep.IsWeightDiagonal`: the weights are in the lattice and their spaces span.
* `Bridge.FormalRep.classicalRep`: such a module as a weight representation.
-/

noncomputable section

open LinearAlgebraicGroup

open scoped Matrix.Norms.L2Operator

namespace Bridge.FormalRep

open Canon.SerreAlgebra (genE genF genH)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type} [Fintype n] [DecidableEq n] {I : Type} [DecidableEq I]
  {D : Canon.CartanDatum I} {Y : Type} [AddCommGroup Y]

/-- The root datum `R` on the lattice `Y`, the map `φ` to the linear forms on the Lie algebra of
`T` in that of `G`, the homomorphism `Ψ` of Serre's Lie algebra and the form `B` on `Y` are those
of the reductive group `G`, its maximal torus `T` and the invariant form `κ`. -/
structure IsGroupMatch (G T : Subgroup (GL n ℂ)) (κ : LinearMap.BilinForm ℂ (lieAlgebra G))
    (R : Canon.RootDatum D Y) (B : Y →ₗ[ℤ] Y →ₗ[ℤ] ℂ)
    (φ : Y →+ Module.Dual ℂ (lieSubalgebra G T))
    (Ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G) : Prop where
  /-- The root datum is reductive. -/
  reductive : R.IsReductive
  /-- Weights are linear forms. -/
  injective : Function.Injective φ
  /-- The weights span the linear forms. -/
  span_range : Submodule.span ℂ (Set.range φ) = ⊤
  /-- The coroots lie in the Lie algebra of the torus. -/
  genH_mem : ∀ i, Ψ (genH ℂ (Matrix.of D.a) i) ∈ lieSubalgebra G T
  /-- A weight has the value of the coroot at it. -/
  apply_genH : ∀ i μ, φ μ ⟨_, genH_mem i⟩ = (R.coroot i μ : ℂ)
  /-- The `e i` are root vectors. -/
  lie_genE : ∀ (i : I) (x : lieSubalgebra G T),
    ⁅(x : lieAlgebra G), Ψ (genE ℂ (Matrix.of D.a) i)⁆ =
      φ (R.root i) x • Ψ (genE ℂ (Matrix.of D.a) i)
  /-- The `f i` are root vectors for the negative roots. -/
  lie_genF : ∀ (i : I) (x : lieSubalgebra G T),
    ⁅(x : lieAlgebra G), Ψ (genF ℂ (Matrix.of D.a) i)⁆ =
      -(φ (R.root i) x • Ψ (genF ℂ (Matrix.of D.a) i))
  /-- The Lie algebra of the torus is commutative. -/
  abelian : ∀ x y : lieSubalgebra G T, ⁅(x : lieAlgebra G), (y : lieAlgebra G)⁆ = 0
  /-- The root vectors and the torus generate. -/
  exists_add : ∀ A : lieAlgebra G, ∃ (a : D.lieAlgebra ℂ) (x : lieSubalgebra G T),
    Ψ a + (x : lieAlgebra G) = A
  /-- The form is non-degenerate. -/
  bijective : Function.Bijective κ
  /-- The form is non-degenerate on the torus. -/
  bijective_torus : Function.Bijective (κ.compl₁₂
    ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)
    ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G))
  /-- The form is symmetric. -/
  symm : κ.IsSymm
  /-- The form is invariant. -/
  invariant : κ.lieInvariant (lieAlgebra G)
  /-- The form on the lattice is the dual form. -/
  form : ∀ μ ν, B μ ν = (lieSubalgebra G T).dualForm κ (φ μ) (φ ν)
  /-- The form on the lattice is invariant under the reflections. -/
  form_reflection : ∀ i μ ν, B (R.reflection i μ) (R.reflection i ν) = B μ ν
  /-- The form on the lattice is non-degenerate. -/
  form_injective : Function.Injective (B.liftBaseChange ℂ)

variable {G T : Subgroup (GL n ℂ)} (φ : Y →+ Module.Dual ℂ (lieSubalgebra G T))

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The vectors of weight `μ` for an action of the Lie algebra of `G`. -/
def weightEigen (σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V) (μ : Y) : Submodule ℂ V :=
  ⨅ x : lieSubalgebra G T, (σ (x : lieAlgebra G)).eigenspace (φ μ x)

/-- The Lie algebra of the torus acts diagonally with weights in the lattice. -/
def IsWeightDiagonal (σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  ⨆ μ, weightEigen φ σ μ = ⊤

variable {φ} {σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- The vectors of weight `μ`. -/
theorem mem_weightEigen {μ : Y} {v : V} :
    v ∈ weightEigen φ σ μ ↔ ∀ x : lieSubalgebra G T, σ (x : lieAlgebra G) v = φ μ x • v := by
  simp [weightEigen, Submodule.mem_iInf]

/-- A vector of the Lie algebra of a given root shifts weights by it. -/
theorem apply_mem_weightEigen {A : lieAlgebra G} {β : Module.Dual ℂ (lieSubalgebra G T)} {μ ν : Y}
    (hA : ∀ x : lieSubalgebra G T, ⁅(x : lieAlgebra G), A⁆ = β x • A) (hν : φ ν = φ μ + β) {v : V}
    (hv : v ∈ weightEigen φ σ μ) : σ A v ∈ weightEigen φ σ ν := by
  refine mem_weightEigen.2 fun x => ?_
  have h := LinearMap.congr_fun (σ.map_lie (x : lieAlgebra G) A) v
  rw [hA, map_smul] at h
  simp only [LinearMap.smul_apply, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
    Module.End.mul_apply, mem_weightEigen.1 hv, map_smul] at h
  rw [hν, LinearMap.add_apply, add_smul, h]
  abel

variable {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {R : Canon.RootDatum D Y}
  {B : Y →ₗ[ℤ] Y →ₗ[ℤ] ℂ} {Ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}
  (h : IsGroupMatch G T κ R B φ Ψ)

namespace IsGroupMatch

include h

/-- The `e i` raise weights by the simple roots. -/
theorem genE_mem (i : I) {μ : Y} {v : V} (hv : v ∈ weightEigen φ σ μ) :
    σ (Ψ (genE ℂ (Matrix.of D.a) i)) v ∈ weightEigen φ σ (μ + R.root i) :=
  apply_mem_weightEigen (h.lie_genE i) (map_add φ μ _) hv

/-- The `f i` lower weights by the simple roots. -/
theorem genF_mem (i : I) {μ : Y} {v : V} (hv : v ∈ weightEigen φ σ μ) :
    σ (Ψ (genF ℂ (Matrix.of D.a) i)) v ∈ weightEigen φ σ (μ - R.root i) :=
  apply_mem_weightEigen (β := -φ (R.root i))
    (fun x => by rw [h.lie_genF, LinearMap.neg_apply, neg_smul])
    (by rw [map_sub, sub_eq_add_neg]) hv

/-- Weight spaces of different weights are independent. -/
theorem iSupIndep_weightEigen : iSupIndep (weightEigen φ σ) := by
  refine ((Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
    (fun x : lieSubalgebra G T => σ (x : lieAlgebra G)) fun x y c =>
      Module.End.mapsTo_maxGenEigenspace_of_comm ?_ c).comp
    (f := fun μ : Y => fun x => φ μ x)
    fun μ ν e => h.injective (LinearMap.ext fun x => congrFun e x)).mono fun μ v hv => ?_
  · have e := σ.map_lie (y : lieAlgebra G) (x : lieAlgebra G)
    rw [h.abelian, map_zero, LieRing.of_associative_ring_bracket, eq_comm, sub_eq_zero] at e
    exact e
  · simp only [Function.comp_apply, Submodule.mem_iInf]
    exact fun x => Module.End.eigenspace_le_maxGenEigenspace
      (Module.End.mem_eigenspace_iff.2 (mem_weightEigen.1 hv x))

/-- The coroots act on the weight spaces by their values. -/
theorem genH_apply (i : I) {μ : Y} {v : V} (hv : v ∈ weightEigen φ σ μ) :
    σ (Ψ (genH ℂ (Matrix.of D.a) i)) v = (R.coroot i μ : ℂ) • v := by
  rw [← h.apply_genH i μ]
  exact mem_weightEigen.1 hv ⟨_, h.genH_mem i⟩

variable [FiniteDimensional ℂ V] (σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- A finite-dimensional module on which the torus acts diagonally with weights in the lattice,
as a weight representation of the root datum at one. -/
@[simps]
def classicalRep (hσ : IsWeightDiagonal φ σ) :
    Canon.WeightRepresentation R (1 : ℂˣ) where
  space := V
  weightSpace := weightEigen φ σ
  weightSpace_indep := h.iSupIndep_weightEigen
  iSup_weightSpace := hσ
  E i := σ (Ψ (genE ℂ (Matrix.of D.a) i))
  F i := σ (Ψ (genF ℂ (Matrix.of D.a) i))
  E_mem i _ _ hv := h.genE_mem i hv
  F_mem i _ _ hv := h.genF_mem i hv
  E_F_self i μ v hv := by
    have e := LinearMap.congr_fun ((σ.comp Ψ).map_lie
      (genE ℂ (Matrix.of D.a) i) (genF ℂ (Matrix.of D.a) i)) v
    rw [(Canon.SerreAlgebra.isSerreFamily_gen (k := ℂ) (A := Matrix.of D.a)).lie_E_F_self] at e
    simp only [LieHom.comp_apply, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
      Module.End.mul_apply] at e
    rw [h.genH_apply i hv] at e
    rw [one_pow, Canon.qInt_unit_one, ← e]
  E_F_ne i j hij := by
    have e := (σ.comp Ψ).map_lie (genE ℂ (Matrix.of D.a) i) (genF ℂ (Matrix.of D.a) j)
    rw [(Canon.SerreAlgebra.isSerreFamily_gen (k := ℂ) (A := Matrix.of D.a)).lie_E_F_ne i j hij,
      map_zero, LieRing.of_associative_ring_bracket, eq_comm, sub_eq_zero] at e
    exact e
  serre_E i j hij := by
    rw [D.quantumSerre_one, ← Nat.sub_one_add_one (a := (1 - D.a i j).toNat)
      (by have := D.a_nonpos hij; omega), pow_succ, Module.End.mul_apply]
    have e := congrArg (σ.comp Ψ)
      ((Canon.SerreAlgebra.isSerreFamily_gen (k := ℂ) (A := Matrix.of D.a)).serre_E i j)
    rw [Canon.SerreAlgebra.map_iterate_lie, LieHom.map_lie, map_zero, Matrix.of_apply,
      show (-D.a i j).toNat = (1 - D.a i j).toNat - 1 by omega] at e
    rw [← e, Module.End.pow_apply]
    rfl
  serre_F i j hij := by
    rw [D.quantumSerre_one, ← Nat.sub_one_add_one (a := (1 - D.a i j).toNat)
      (by have := D.a_nonpos hij; omega), pow_succ, Module.End.mul_apply]
    have e := congrArg (σ.comp Ψ)
      ((Canon.SerreAlgebra.isSerreFamily_gen (k := ℂ) (A := Matrix.of D.a)).serre_F i j)
    rw [Canon.SerreAlgebra.map_iterate_lie, LieHom.map_lie, map_zero, Matrix.of_apply,
      show (-D.a i j).toNat = (1 - D.a i j).toNat - 1 by omega] at e
    rw [← e, Module.End.pow_apply]
    rfl

end IsGroupMatch

end Bridge.FormalRep

end
