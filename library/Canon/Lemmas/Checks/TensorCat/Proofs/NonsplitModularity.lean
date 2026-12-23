/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Hopf.CharRep
import Canon.Lemmas.Hopf.DoubleOfGroup.Braided
import Canon.Lemmas.Hopf.FDRepFinite
import Canon.Lemmas.Hopf.FDRepModular
import Canon.Lemmas.TensorCat.Conformed
import Canon.Models.DrinfeldDouble.Factorizable
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Müger's criterion over a field that is not algebraically closed

The real representations of the Drinfeld double of a group of order three form a pre-modular
category of non-zero dimension with trivial Müger centre.  Their S-matrix is degenerate: the two
lines on which the functions on the group are evaluated at the two elements of order three have the
same entries, as the trace of an element of order three on a real representation is that of its
inverse.  So in Müger's criterion the endomorphisms of a simple object have to be the scalars.

## Main results

* `Checks.NonsplitModularity.not_forall_hasTrivialMugerCenter_iff_isModular`: the criterion fails
  over the real numbers.
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorProduct TensorCat HopfAlgebra

noncomputable section

namespace Hopf.FDRep

universe u

/-- The representations of a semisimple Hopf algebra of finite dimension form a fusion category,
over every field. -/
theorem isFusion (k A : Type u) [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]
    [IsSemisimpleRing A] : IsFusion k (FDRep k A) := by
  have := IsNoetherianRing.of_finite k A
  obtain ⟨e, -, -⟩ := exists_equivalence_fgModuleCat k A
  have h := isFiniteAbelian k A
  exact
    { abelian := h.abelian
      finite_hom := h.finite_hom
      hasFiniteLength := h.hasFiniteLength
      rigid := ⟨rigidCategory⟩
      monoidalPreadditiveB := inferInstance
      monoidalLinear := inferInstance
      enoughProjectives := h.enoughProjectives
      finite_simples := h.finite_simples
      isSemisimpleObject := ((isSemisimple_congr e).2
        (FiniteModules.isSemisimple_iff_isSemisimpleRing.2 inferInstance)).isSemisimpleObject
      unit_end := ⟨fun a b h => by
        have h1 := congrArg (fun g : 𝟙_ (FDRep k A) ⟶ 𝟙_ (FDRep k A) => g.1 (1 : k))
          (show a • 𝟙 (𝟙_ (FDRep k A)) = b • 𝟙 _ by
            simpa [Algebra.algebraMap_eq_smul_one] using h)
        simpa [smul_val, id_val] using h1,
        fun f => ⟨_, (Algebra.algebraMap_eq_smul_one _).trans (unit_end_val f).symm⟩⟩ }

end Hopf.FDRep

namespace Checks.NonsplitModularity

/-- The trace of a real matrix whose cube is the identity is that of its square: the matrix
preserves an inner product. -/
theorem trace_eq_trace_sq {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (h : A ^ 3 = 1) : A.trace = (A ^ 2).trace := by
  open scoped Matrix in
  let M : Matrix n n ℝ := 1 + Aᴴ * A + (A ^ 2)ᴴ * A ^ 2
  have hM : M.PosDef := (Matrix.PosDef.one.add_posSemidef
    (Matrix.posSemidef_conjTranspose_mul_self A)).add_posSemidef
      (Matrix.posSemidef_conjTranspose_mul_self (A ^ 2))
  have hu := hM.isUnit
  have h1 : Aᴴ * M * A = M := by
    have h2 : Aᴴ * ((A ^ 2)ᴴ * A ^ 2) * A = 1 := by
      rw [mul_assoc, mul_assoc, ← pow_succ, ← mul_assoc, ← Matrix.conjTranspose_mul, ← pow_succ, h]
      simp
    have h3 : Aᴴ * (Aᴴ * A) * A = (A ^ 2)ᴴ * A ^ 2 := by
      rw [sq, Matrix.conjTranspose_mul]
      simp only [mul_assoc]
    simp only [M, mul_add, add_mul, mul_one]
    rw [h2, h3]
    abel
  have h2 : M * A ^ 2 = Aᴴ * M := by
    conv_lhs => rw [← h1]
    rw [mul_assoc, ← pow_succ', h, mul_one]
  obtain ⟨u, hu⟩ := hu
  have h3 : A ^ 2 = (↑u⁻¹ : Matrix n n ℝ) * (Aᴴ * u) := by
    rw [Units.eq_inv_mul_iff_mul_eq, hu, h2]
  rw [h3, Matrix.trace_mul_comm, mul_assoc, Units.mul_inv, mul_one, Matrix.trace_conjTranspose]
  rfl

/-- The trace of an operator on a real space whose cube is the identity is that of its square. -/
theorem trace_eq_trace_mul_self {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    {T : Module.End ℝ V} (h : T ^ 3 = 1) : LinearMap.trace ℝ V T = LinearMap.trace ℝ V (T ^ 2) := by
  let b := Module.finBasis ℝ V
  rw [LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.trace_eq_matrix_trace ℝ b]
  have h1 : LinearMap.toMatrixAlgEquiv b T ^ 3 = 1 := by rw [← map_pow, h, map_one]
  have h2 := trace_eq_trace_sq h1
  rwa [← map_pow] at h2

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-- The character of the double that evaluates a function at `a` and is trivial on the group. -/
def flux (a : G) : GroupDouble ℝ G →ₐ[ℝ] ℝ :=
  AlgHom.ofLinearMap
    { toFun := fun x => ∑ b : G, (x : G × G → ℝ) (a, b)
      map_add' := fun x y => Finset.sum_add_distrib
      map_smul' := fun c x => (Finset.mul_sum _ _ _).symm }
    ((Finset.sum_congr rfl fun b _ => GroupDouble.one_apply (a, b)).trans (by simp))
    fun x y => by
      refine (Finset.sum_congr rfl fun b _ => GroupDouble.mul_apply x y (a, b)).trans ?_
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun c _ => ?_).trans (Finset.sum_mul _ _ _).symm
      refine (Finset.mul_sum Finset.univ (fun b => (y : G × G → ℝ) (c⁻¹ * a * c, c⁻¹ * b))
        ((x : G × G → ℝ) (a, c))).symm.trans (congrArg _ ?_)
      exact Fintype.sum_equiv (Equiv.mulLeft c⁻¹) _ _ fun b => by simp [mul_comm c⁻¹ a]

/-- The values of the character on the basis. -/
theorem flux_single (a c d : G) : flux a (GroupDouble.single ℝ c d) = if c = a then 1 else 0 := by
  change ∑ b : G, (GroupDouble.single ℝ c d : G × G → ℝ) (a, b) = _
  simp [GroupDouble.single_apply, Prod.ext_iff, ite_and, eq_comm]

variable (G) in
/-- The Drinfeld element of the double is a ribbon element. -/
theorem isRibbonElement : Hopf.IsRibbonElement ℝ (GroupDouble.rMatrix ℝ G)
    (Hopf.drinfeldElement ℝ (GroupDouble.rMatrix ℝ G)) := by
  refine GroupDouble.isUniversalRMatrix_rMatrix.isRibbonElement_drinfeldElement ?_ ?_
  · rw [GroupDouble.drinfeldElement_rMatrix]
    exact fun x => GroupDouble.commute_ribbonElement x
  · rw [GroupDouble.drinfeldElement_rMatrix, GroupDouble.antipode_ribbonElement]

variable (G) in
/-- The double is factorizable. -/
theorem isFactorizable : Hopf.IsFactorizable ℝ (GroupDouble.rMatrix ℝ G) :=
  ⟨GroupDouble.isUniversalRMatrix_rMatrix,
    GroupDouble.bijective_rid_map_comm_rMatrix_mul_rMatrix⟩

/-- The double is semisimple. -/
instance : IsSemisimpleRing (GroupDouble ℝ G) := by
  refine Hopf.isSemisimpleRing_of_involutive (k := ℝ) GroupDouble.antipode_antipode ?_
  rw [Module.finrank_eq_card_basis (GroupDouble.basis ℝ G)]
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

/-- The trace of the double braiding of the character at `a` with a representation is the trace of
`a`. -/
theorem endScalar_sPairing_flux (a : G) (Y : Hopf.FDRep ℝ (GroupDouble ℝ G)) :
    letI := Hopf.FDRep.ribbonBraiding (isRibbonElement G)
    endScalar ℝ (sPairing (Hopf.FDRep.ribbonTwist (isRibbonElement G)).1
      (Hopf.FDRep.ofChar (flux a)) Y) =
      LinearMap.trace ℝ Y.V (Y.ρ (GroupDouble.ofGroup ℝ a)) := by
  let := Hopf.FDRep.ribbonBraiding (isRibbonElement G)
  have h := Hopf.FDRep.sPairing_eq_of_braiding (GroupDouble.rMatrix ℝ G) (fun _ _ => rfl)
    (Hopf.FDRep.ribbonTwist (isRibbonElement G)).1 _ (fun _ => rfl) (Hopf.FDRep.ofChar (flux a)) Y
  have hb := (isRibbonElement G).toIsUniversalRMatrix.balancingElement_drinfeldElement
  rw [Hopf.balancingElement] at hb
  have h0 : 𝟙 (𝟙_ (Hopf.FDRep ℝ (GroupDouble ℝ G))) ≠ 0 := fun h0 => one_ne_zero (α := ℝ)
    (congrArg (fun f : 𝟙_ (Hopf.FDRep ℝ (GroupDouble ℝ G)) ⟶ 𝟙_ _ => (f.1 (1 : ℝ) : ℝ)) h0)
  rw [h, endScalar_smul_id ℝ h0, hb, Bialgebra.comul_one, one_mul,
    GroupDouble.comm_rMatrix_mul_rMatrix]
  have ht (c : ℝ) : LinearMap.trace ℝ ℝ (LinearMap.mul ℝ ℝ c) = c := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Module.Basis.singleton Unit ℝ)]
    simp [Matrix.trace, LinearMap.toMatrix_apply]
  simp [ht, flux_single, mul_inv_cancel_comm, GroupDouble.ofGroup]

/-- On simple representations the characters at an element of order three and at its square have
the same entries of the S-matrix. -/
theorem endScalar_sPairing_flux_sq {a : G} (ha : a ^ 3 = 1)
    (Y : Hopf.FDRep ℝ (GroupDouble ℝ G)) :
    letI := Hopf.FDRep.ribbonBraiding (isRibbonElement G)
    endScalar ℝ (sPairing (Hopf.FDRep.ribbonTwist (isRibbonElement G)).1
      (Hopf.FDRep.ofChar (flux a)) Y) =
      endScalar ℝ (sPairing (Hopf.FDRep.ribbonTwist (isRibbonElement G)).1
        (Hopf.FDRep.ofChar (flux (a ^ 2))) Y) := by
  have h : GroupDouble.ofGroup ℝ a ^ 3 = 1 := by
    rw [pow_succ, sq, GroupDouble.ofGroup_mul_ofGroup, GroupDouble.ofGroup_mul_ofGroup, ← sq,
      ← pow_succ, ha, GroupDouble.ofGroup_one]
  refine (endScalar_sPairing_flux a Y).trans
    (Eq.trans ?_ (endScalar_sPairing_flux (a ^ 2) Y).symm)
  rw [sq a, ← GroupDouble.ofGroup_mul_ofGroup, ← sq, map_pow]
  exact trace_eq_trace_mul_self (by rw [← map_pow, h, map_one])

/-- The lines given by the characters are simple. -/
instance (a : G) : Simple (Hopf.FDRep.ofChar (flux a)) :=
  (Hopf.FDRep.simple_iff _).2 ⟨inferInstanceAs (Nontrivial ℝ), fun W _ =>
    eq_bot_or_eq_top (α := Submodule ℝ ℝ) W⟩

/-- With an element of order three the S-matrix is degenerate. -/
theorem not_isModular {a : G} (ha : a ^ 3 = 1) (h1 : a ≠ 1) :
    letI := Hopf.FDRep.ribbonBraiding (isRibbonElement G)
    ¬ IsModular ℝ (Hopf.FDRep.ribbonTwist (isRibbonElement G)).1 := by
  let := Hopf.FDRep.ribbonBraiding (isRibbonElement G)
  classical
  rintro ⟨-, hf, h⟩
  have := Fintype.ofFinite (SimpleClass (Hopf.FDRep ℝ (GroupDouble ℝ G)))
  refine Matrix.nondegenerate_iff_det_ne_zero.1 h (Matrix.det_zero_of_row_eq
    (i := SimpleClass.mk (Hopf.FDRep.ofChar (flux a)))
    (j := SimpleClass.mk (Hopf.FDRep.ofChar (flux (a ^ 2)))) (fun h2 => h1 ?_) (funext fun c => ?_))
  · have h3 := Hopf.FDRep.nonempty_iso_ofChar_iff.1 ((SimpleClass.mk_eq_mk_iff _ _).1 h2)
    have h4 := DFunLike.congr_fun h3 (GroupDouble.single ℝ a 1)
    rw [flux_single, flux_single, if_pos rfl] at h4
    by_contra h5
    refine one_ne_zero (h4.trans (if_neg fun h6 => h5 ?_))
    simpa [sq] using h6
  · rw [← SimpleClass.mk_out c, sMatrix_mk_mk, sMatrix_mk_mk]
    exact endScalar_sPairing_flux_sq ha _

variable (G) in
/-- The representations of the double are pre-modular. -/
theorem isPremodular :
    letI := Hopf.FDRep.ribbonBraiding (isRibbonElement G)
    IsPremodular ℝ (Hopf.FDRep.ribbonTwist (isRibbonElement G)).1 :=
  ⟨Hopf.FDRep.isFusion ℝ (GroupDouble ℝ G), (Hopf.FDRep.ribbonTwist (isRibbonElement G)).2⟩

variable (G) in
/-- The dimension of the category is not zero. -/
theorem premodularDim_ne_zero :
    letI := Hopf.FDRep.ribbonBraiding (isRibbonElement G)
    premodularDim ℝ (Hopf.FDRep.ribbonTwist (isRibbonElement G)).1 ≠ 0 := by
  let := Hopf.FDRep.ribbonBraiding (isRibbonElement G)
  have h := isPremodular G
  have := h.1
  have : Finite (SimpleClass (Hopf.FDRep ℝ (GroupDouble ℝ G))) :=
    SimpleClass.finite_of_isFiniteAbelian ℝ _
  have := Fintype.ofFinite (SimpleClass (Hopf.FDRep ℝ (GroupDouble ℝ G)))
  rw [h.premodularDim_eq_sum]
  refine (Finset.sum_pos (fun c _ => ?_) ⟨SimpleClass.mk (Hopf.FDRep.ofChar (flux (1 : G))),
    Finset.mem_univ _⟩).ne'
  rw [Hopf.FDRep.ribbonScalarDim_eq_finrank]
  have := ((Hopf.FDRep.simple_iff c.out).1 inferInstance).1
  exact pow_pos (Nat.cast_pos.2 Module.finrank_pos) 2

/-- Over the real numbers a trivial Müger centre does not make a pre-modular category of non-zero
dimension modular. -/
theorem not_forall_hasTrivialMugerCenter_iff_isModular :
    ¬ ∀ (C : Type 1) [Category.{0} C] [Preadditive C] [Linear ℝ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C), IsPremodular ℝ θ →
      premodularDim ℝ θ ≠ 0 → (HasTrivialMugerCenter C ↔ IsModular ℝ θ) := by
  intro h
  let G := Multiplicative (ZMod 3)
  let := Hopf.FDRep.ribbonBraiding (isRibbonElement G)
  have h1 := h _ _ (isPremodular G) (premodularDim_ne_zero G)
  exact not_isModular (a := Multiplicative.ofAdd (1 : ZMod 3)) (by decide) (by decide)
    (h1.1 (Hopf.FDRep.hasTrivialMugerCenter_of_isFactorizable (isRibbonElement G)
      (isFactorizable G)))

end Checks.NonsplitModularity
