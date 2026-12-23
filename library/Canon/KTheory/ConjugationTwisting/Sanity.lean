/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.KTheory.FreedHopkinsTeleman.Sanity
import Canon.Lemmas.KTheory.PauliTwisting
import Canon.Lemmas.KTheory.PlaneSpinors
import Canon.Lemmas.KTheory.ProjectiveSections
import Canon.Lemmas.KTheory.Spinors.SpinOrientation
import Canon.Lemmas.KTheory.Spinors.TorusForm
import Canon.Lemmas.KTheory.TwistingClasses
import Canon.Lemmas.KTheory.UnitClass
import Canon.Lemmas.FurtherNotions.MultiplicationIso.Associator
import Canon.Lemmas.FurtherNotions.MultiplicationIso.Cyclic
import Canon.Lemmas.FurtherNotions.MultiplicationIso.Splitting
import Canon.Lemmas.FurtherNotions.MultiplicationIso.Unique
import Canon.Lemmas.FurtherNotions.MultiplicationIso.Untwisted
import Canon.Lemmas.FurtherNotions.RotationSpinors
import Canon.Lemmas.FurtherNotions.SpinorUniqueness
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.LinearAlgebra.Trace

/-!
# Tests for `Canon.KTheory.ConjugationTwisting`

The conjugation action: it is that of Mathlib's `ConjAct`, with the conjugacy classes as orbits and
the centralizers as stabilizers; the fixed identity, the abelian case, a moved transposition, the
four-group twisted by the Pauli matrices.  Orientations: the invariant form, existence,
uniqueness up to a sign and a character, parity, the rotation group, which has none.  Isomorphisms
over the multiplication: the points over which the products of frames lie, the untwisted example,
twistings of `SU(2)` and of finite cyclic groups of every level that have one, twistings that have
none; they split the twisting at the identity, are coherently associative and unique on simply
connected groups.
-/

noncomputable section

namespace KTheory.ConjugationTwistingSanity

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

open Matrix

/-! ### The action by conjugation -/

section conjugation

variable {G : Type*} [Group G]

/-- The element `g` carries `h` to the element `k` with `k g = g h`. -/
theorem out_smul_mul (g : G) (h : Conjugation G) : (g • h).out * g = g * h.out := by
  change g * h.out * g⁻¹ * g = g * h.out
  rw [inv_mul_cancel_right]

/-- An element is fixed exactly by the elements that commute with it. -/
theorem smul_eq_self_iff (g : G) (h : Conjugation G) : g • h = h ↔ Commute g h.out := by
  change g * h.out * g⁻¹ = h.out ↔ g * h.out = h.out * g
  rw [mul_inv_eq_iff_eq_mul]

/-- A commutative group fixes every point. -/
theorem smul_eq_self {G : Type*} [CommGroup G] (g : G) (h : Conjugation G) : g • h = h :=
  (smul_eq_self_iff g h).2 (Commute.all g h.out)

/-- A transposition moves another one. -/
theorem exists_smul_ne :
    ∃ (g : Equiv.Perm (Fin 3)) (h : Conjugation (Equiv.Perm (Fin 3))), g • h ≠ h := by
  refine ⟨Equiv.swap 0 1, Conjugation.mk (Equiv.swap 1 2), fun h => ?_⟩
  have h' := congrArg (fun k : Conjugation (Equiv.Perm (Fin 3)) => k.out 0) h
  revert h'
  decide

/-- The action is that of Mathlib's `ConjAct G` on `G`. -/
theorem out_smul_eq_conjAct (g : G) (h : Conjugation G) :
    (g • h).out = ConjAct.toConjAct g • h.out :=
  rfl

/-- The orbits are the conjugacy classes. -/
theorem mem_orbit_iff_isConj {h k : G} :
    Conjugation.mk k ∈ MulAction.orbit G (Conjugation.mk h) ↔ IsConj h k :=
  isConj_iff.symm

/-- The stabilizer of an element is its centralizer. -/
theorem stabilizer_eq_centralizer (h : G) :
    MulAction.stabilizer G (Conjugation.mk h) = Subgroup.centralizer {h} := by
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact smul_eq_self_iff g (Conjugation.mk h)

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The multiplication takes a pair to the product in its order. -/
theorem out_mulMap (g h : G) :
    (Conjugation.mulMap.1 (Conjugation.mk g, Conjugation.mk h)).out = g * h :=
  rfl

/-- The multiplication commutes with the conjugations. -/
theorem mulMap_smul (g : G) (q : Conjugation G × Conjugation G) :
    Conjugation.mulMap.1 (g • q.1, g • q.2) = g • Conjugation.mulMap.1 q :=
  Conjugation.mulMap.2 g q

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The identity element is fixed. -/
theorem smul_one_eq (g : G) : g • Conjugation.mk (1 : G) = Conjugation.mk 1 :=
  Conjugation.smul_one_mk g

end conjugation

/-- **Example.** The four-group acting on itself by conjugation is twisted by the Pauli matrices
`X^a Z^b`: it moves no frame through a representation, and the twisted `K`-group has an element of
infinite order. -/
theorem exists_pauli_twisting :
    ∃ τ : CompactOperatorBundle (ℤˣ × ℤˣ) (Conjugation (ℤˣ × ℤˣ)) (EuclideanSpace ℂ (Fin 2))
        (pauliProjectiveRep.Frames (Conjugation (ℤˣ × ℤˣ))),
      (∀ p, ¬ ∃ φ : ℤˣ × ℤˣ →* unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
        ∀ g, g • p = τ.act p (φ g)) ∧
      ∃ x ∈ τ.twistedK, ∀ k : ℕ, k ≠ 0 → k • x ≠ 0 := by
  have : CompactSpace (Conjugation (ℤˣ × ℤˣ)) := inferInstanceAs (CompactSpace (ℤˣ × ℤˣ))
  have : Nonempty (Conjugation (ℤˣ × ℤˣ)) := ⟨Conjugation.mk 1⟩
  exact ⟨pauliTwisting _, not_exists_smul_eq_pauliTwisting_act _,
    pauliProjectiveRep.unitClass pauliProjectiveRep.continuous_conj_of_discreteTopology,
    pauliProjectiveRep.unitClass_mem_twistedK _,
    fun k hk => pauliProjectiveRep.nsmul_unitClass_ne_zero _ hk⟩
/-! ### Orientations of the circle group -/

section circle

open scoped Matrix.Norms.L2Operator

/-- The circle group, as the unitary matrices of size one. -/
abbrev CircleGroup : Subgroup (Matrix.unitaryGroup (Fin 1) ℂ) :=
  ⊤

/-- The Lie algebra of the circle group consists of the imaginary numbers. -/
theorem mem_adjointSubspace_circle {A : MatrixConj CircleGroup} :
    A ∈ adjointSubspace CircleGroup ↔ (A.out 0 0).re = 0 := by
  have hG : matrixSubmonoid CircleGroup = Matrix.unitaryGroup (Fin 1) ℂ := by
    ext M
    exact ⟨fun ⟨u, _, hu⟩ => hu ▸ u.2, fun hM => ⟨⟨M, hM⟩, trivial, rfl⟩⟩
  have key : ∀ M : Matrix (Fin 1) (Fin 1) ℂ,
      M ∈ Gauge.lieAlgebra (matrixSubmonoid CircleGroup) ↔ (M 0 0).re = 0 := fun M => by
    rw [hG, Gauge.mem_lieAlgebra_unitaryGroup_iff]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' := congrArg Complex.re (congrFun (congrFun h 0) 0)
      simp at h'
      linarith
    · ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      apply Complex.ext <;> simp [h]
  refine ⟨fun h => ?_, fun h => Submodule.subset_span ((key _).2 h)⟩
  refine Submodule.span_induction (p := fun (B : MatrixConj CircleGroup) _ => (B.out 0 0).re = 0)
    (fun B hB => (key _).1 hB) rfl (fun B C _ _ hB hC => ?_) (fun c B _ hB => ?_) h
  · change (B.out 0 0 + C.out 0 0).re = 0
    rw [Complex.add_re, hB, hC, add_zero]
  · change (c • B.out 0 0).re = 0
    rw [Complex.smul_re, hB, smul_zero]

/-- The Lie algebra of the circle times a line, as `ℂ`. -/
def circlePlane : ThomSpace CircleGroup 1 ≃L[ℝ] ℂ where
  toFun v := ⟨(v.1.out.out 0 0).im, WithTrivialAction.out v.2 0⟩
  map_add' v w := Complex.ext (Complex.add_im _ _) rfl
  map_smul' c v := by
    apply Complex.ext
    · change (c • v.1.out.out 0 0).im = _
      simp [Complex.real_smul]
    · change c * WithTrivialAction.out v.2 0 = _
      simp [Complex.real_smul]
  invFun z := (⟨MatrixConj.mk (Matrix.of fun _ _ => z.re * Complex.I),
      mem_adjointSubspace_circle.2 (by simp [MatrixConj.mk, MatrixConj.out])⟩,
    WithTrivialAction.mk (WithLp.toLp 2 fun _ => z.im))
  left_inv v := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · change (Matrix.of fun _ _ => _ : Matrix (Fin 1) (Fin 1) ℂ) = v.1.out.out
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      have h : (v.1.out.out 0 0).re = 0 := mem_adjointSubspace_circle.1 v.1.2
      apply Complex.ext <;> simp [h]
    · refine (WithLp.ofLp_injective 2 (funext fun i => ?_) :
        (WithLp.toLp 2 fun _ => WithTrivialAction.out v.2 0) = WithTrivialAction.out v.2)
      rw [Subsingleton.elim i 0]
  right_inv z := by
    apply Complex.ext <;>
      simp [AdjointSpace.out, MatrixConj.out, MatrixConj.mk, WithTrivialAction.out,
        WithTrivialAction.mk]
  continuous_toFun := by
    have h₁ : Continuous fun v : ThomSpace CircleGroup 1 => v.1.out.out :=
      (show Continuous fun A : AdjointSpace CircleGroup => A.out.out from
        continuous_induced_dom).comp continuous_fst
    have h₂ : Continuous fun v : ThomSpace CircleGroup 1 => WithTrivialAction.out v.2 :=
      continuous_snd
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((Complex.continuous_im.comp (h₁.matrix_elem 0 0)).prodMk
        ((PiLp.continuous_apply 2 _ 0).comp h₂))
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
    · exact continuous_matrix fun _ _ =>
        (Complex.continuous_ofReal.comp Complex.continuous_re).mul continuous_const
    · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => Complex.continuous_im)

/-- The matrices of size one, as `ℂ`. -/
def circleMatrices : MatrixConj CircleGroup ≃L[ℝ] ℂ where
  toFun A := A.out 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := MatrixConj.mk (Matrix.of fun _ _ => z)
  left_inv A := by
    refine Matrix.ext fun i j => ?_
    change A.out 0 0 = A.out i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  right_inv _ := rfl
  continuous_toFun := (continuous_id (X := Matrix (Fin 1) (Fin 1) ℂ)).matrix_elem 0 0
  continuous_invFun := continuous_matrix fun _ _ => continuous_id

/-- The circle group fixes every matrix of size one. -/
theorem circle_smul (g : CircleGroup) (A : MatrixConj CircleGroup) : g • A = A := by
  refine Matrix.ext fun i j => ?_
  have hu : toMatrix CircleGroup g * star (toMatrix CircleGroup g) = 1 :=
    Matrix.mem_unitaryGroup_iff.1 (g : Matrix.unitaryGroup (Fin 1) ℂ).2
  change (toMatrix CircleGroup g * A.out * star (toMatrix CircleGroup g)) i j = A.out i j
  have hc : toMatrix CircleGroup g * A.out = A.out * toMatrix CircleGroup g := by
    ext i j
    simp [Matrix.mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0, mul_comm]
  rw [hc, mul_assoc, hu, mul_one]

/-- The circle group has orientation data in degree `-1`, its dimension: spinors of the plane
`iℝ × ℝ` and of the plane `ℂ` of matrices. -/
def circleOrientation : ConjugationTwisting.SpinOrientation CircleGroup 1 where
  lie := planeSpinors circlePlane (fun g v => Prod.ext (Subtype.ext (circle_smul g _)) rfl)
    fun v => by
      have h : (v.1.out.out 0 0).re = 0 := mem_adjointSubspace_circle.1 v.1.2
      change MatrixConj.form v.1.out + ‖WithTrivialAction.out v.2‖ ^ 2 = _
      rw [EuclideanSpace.norm_sq_eq]
      simp [MatrixConj.form, Complex.normSq_apply, h,
        show ∀ u, (circlePlane u) = (⟨(u.1.out.out 0 0).im, WithTrivialAction.out u.2 0⟩ : ℂ)
          from fun _ => rfl]
      ring
  matrices := planeSpinors circleMatrices circle_smul fun A => by
    simp [MatrixConj.form, show circleMatrices A = A.out 0 0 from rfl]

/-- The circle group has orientation data in degree `-1`. -/
theorem nonempty_spinOrientation_circle :
    Nonempty (ConjugationTwisting.SpinOrientation CircleGroup 1) :=
  ⟨circleOrientation⟩

/-- The circle group has no orientation data in degree `0`: the parity of the degree is that of
the dimension. -/
theorem isEmpty_spinOrientation_zero :
    IsEmpty (ConjugationTwisting.SpinOrientation CircleGroup 0) := by
  refine ⟨fun S => ?_⟩
  have h := S.lie.finrank_eq
  have h1 : Module.finrank ℝ (AdjointSpace CircleGroup) = 1 := by
    let e : AdjointSpace CircleGroup ≃ₗ[ℝ] ℝ :=
      { toFun := fun A => (A.out.out 0 0).im
        map_add' := fun A B => Complex.add_im _ _
        map_smul' := fun c A => by
          change (c • A.out.out 0 0).im = _
          simp [Complex.real_smul]
        invFun := fun x => ⟨MatrixConj.mk (Matrix.of fun _ _ => x * Complex.I),
          mem_adjointSubspace_circle.2 (by simp [MatrixConj.mk, MatrixConj.out])⟩
        left_inv := fun A => by
          refine Subtype.ext ?_
          change (Matrix.of fun _ _ => _ : Matrix (Fin 1) (Fin 1) ℂ) = A.out.out
          ext i j
          rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
          have h : (A.out.out 0 0).re = 0 := mem_adjointSubspace_circle.1 A.2
          apply Complex.ext <;> simp [h]
        right_inv := fun x => by simp [AdjointSpace.out, MatrixConj.out, MatrixConj.mk] }
    rw [e.finrank_eq, Module.finrank_self]
  have h0 : Module.finrank ℝ (WithTrivialAction CircleGroup (EuclideanSpace ℝ (Fin 0))) = 0 :=
    Module.finrank_zero_of_subsingleton (R := ℝ) (M := EuclideanSpace ℝ (Fin 0))
  have : Module.Finite ℝ (AdjointSpace CircleGroup) := Module.finite_of_finrank_eq_succ h1
  have : Module.Finite ℝ (WithTrivialAction CircleGroup (EuclideanSpace ℝ (Fin 0))) :=
    inferInstanceAs (Module.Finite ℝ (EuclideanSpace ℝ (Fin 0)))
  rw [Module.finrank_prod, h1, h0] at h
  omega

end circle

/-! ### Orientations of groups of matrices -/

section orientation

open Module Matrix ConjugationTwisting
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {d : ℕ}

/-- The dimension of the group and the degree have the same parity. -/
theorem even_finrank_add (S : SpinOrientation G d) : Even (finrank ℝ (AdjointSpace G) + d) := by
  have : FiniteDimensional ℝ (MatrixConj G) :=
    inferInstanceAs (FiniteDimensional ℝ (Matrix n n ℂ))
  have : FiniteDimensional ℝ (AdjointSpace G) :=
    inferInstanceAs (FiniteDimensional ℝ (adjointSubspace G))
  have : FiniteDimensional ℝ (WithTrivialAction G (EuclideanSpace ℝ (Fin d))) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin d)))
  have h := S.lie.finrank_eq
  rw [finrank_prod, show finrank ℝ (WithTrivialAction G (EuclideanSpace ℝ (Fin d))) = d from
    finrank_euclideanSpace_fin] at h
  exact h ▸ even_two_mul _

/-- **The form.**  Clifford multiplications by `(A, s)` and `(B, t)` have the anticommutator
`2 (⟨s, t⟩ - tr (A B))`: the Lie algebra has the invariant form `-tr (A B)` and is orthogonal to
`ℝ^d`. -/
theorem clifford_anticommutator (S : SpinOrientation G d) (A B : AdjointSpace G)
    (s t : EuclideanSpace ℝ (Fin d)) :
    S.lie.clifford (A, WithTrivialAction.mk s) * S.lie.clifford (B, WithTrivialAction.mk t) +
        S.lie.clifford (B, WithTrivialAction.mk t) * S.lie.clifford (A, WithTrivialAction.mk s) =
      (2 * ((inner ℝ s t : ℝ) - (A.out.out * B.out.out).trace) : ℂ) • 1 := by
  have hsk : ∀ A : AdjointSpace G, A.out.outᴴ = -A.out.out := fun A => by
    refine Submodule.span_induction (p := fun (B : MatrixConj G) _ => B.outᴴ = -B.out)
      (fun B hB => Spinors.conjTranspose_eq_neg hB) (conjTranspose_zero.trans neg_zero.symm)
      (fun B C _ _ hB hC => ?_) (fun c B _ hB => ?_) A.2
    · change (B.out + C.out)ᴴ = -(B.out + C.out)
      rw [conjTranspose_add, hB, hC, neg_add]
    · change (c • B.out)ᴴ = -(c • B.out)
      rw [conjTranspose_smul, hB, star_trivial, smul_neg]
  have hq : ∀ (A : AdjointSpace G) (s : EuclideanSpace ℝ (Fin d)),
      ((thomForm (A, WithTrivialAction.mk s) : ℝ) : ℂ) =
        ((inner ℝ s s : ℝ) : ℂ) - (A.out.out * A.out.out).trace := fun A s => by
    rw [thomForm, Complex.ofReal_add, Spinors.form_eq_neg_trace (hsk A), real_inner_self_eq_norm_sq]
    ring_nf
    rfl
  have key : ∀ v w : ThomSpace G d, S.lie.clifford v * S.lie.clifford w +
      S.lie.clifford w * S.lie.clifford v =
        ((thomForm (v + w) : ℂ) - thomForm v - thomForm w) • 1 := fun v w => by
    rw [sub_smul, sub_smul, ← S.lie.clifford_mul_self, ← S.lie.clifford_mul_self,
      ← S.lie.clifford_mul_self, map_add]
    noncomm_ring
  rw [key, show ((A, WithTrivialAction.mk s) + (B, WithTrivialAction.mk t) : ThomSpace G d) =
    (A + B, WithTrivialAction.mk (s + t)) from rfl, hq, hq, hq,
    show (A + B).out.out = A.out.out + B.out.out from rfl]
  congr 1
  rw [inner_add_add_self, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add,
    trace_mul_comm B.out.out A.out.out, real_inner_comm s t]
  push_cast
  ring

/-- **Uniqueness.**  Two orientations of the Lie algebra differ by the sign of the grading and a
character of the group, the only equivariant line bundles on a vector space. -/
theorem exists_unitary_lie (S S' : SpinOrientation G d) :
    ∃ (U : Matrix (Fin (2 ^ S'.lie.m)) (Fin (2 ^ S.lie.m)) ℂ) (σ : ℤˣ) (χ : G →* Circle),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Continuous χ ∧
      (∀ v, S'.lie.clifford v * U = U * S.lie.clifford v) ∧
      (S'.lie.evenProj - S'.lie.oddProj) * U =
        ((σ : ℤ) : ℂ) • (U * (S.lie.evenProj - S.lie.oddProj)) ∧
      ∀ g, S'.lie.rep g * U = (χ g : ℂ) • (U * S.lie.rep g) :=
  FurtherNotions.exists_unitary_of_spinorModules S.lie S'.lie

/-- **Uniqueness.**  Two orientations of the space of all matrices differ in the same way. -/
theorem exists_unitary_matrices (S S' : SpinOrientation G d) :
    ∃ (U : Matrix (Fin (2 ^ S'.matrices.m)) (Fin (2 ^ S.matrices.m)) ℂ) (σ : ℤˣ) (χ : G →* Circle),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Continuous χ ∧
      (∀ v, S'.matrices.clifford v * U = U * S.matrices.clifford v) ∧
      (S'.matrices.evenProj - S'.matrices.oddProj) * U =
        ((σ : ℤ) : ℂ) • (U * (S.matrices.evenProj - S.matrices.oddProj)) ∧
      ∀ g, S'.matrices.rep g * U = (χ g : ℂ) • (U * S.matrices.rep g) :=
  FurtherNotions.exists_unitary_of_spinorModules S.matrices S'.matrices

/-- **Non-example.**  The rotation group has no orientation in any degree: its adjoint
representation is not spin. -/
theorem isEmpty_spinOrientation_rotationGroup (d : ℕ) :
    IsEmpty (SpinOrientation FurtherNotions.Rotations.rotationGroup d) :=
  FurtherNotions.Rotations.isEmpty_spinOrientation d

/-- **Existence.**  A compact simply connected group of matrices has an orientation in the degree of
its dimension. -/
theorem nonempty_spinOrientation_of_simplyConnected (G : Subgroup (Matrix.unitaryGroup n ℂ))
    [CompactSpace G] [SimplyConnectedSpace (matrixSubmonoid G)] :
    Nonempty (SpinOrientation G (finrank ℝ (AdjointSpace G))) := by
  have hcl : IsClosed (matrixSubmonoid G : Set (Matrix n n ℂ)) := by
    have h : (matrixSubmonoid G : Set (Matrix n n ℂ)) = Set.range (toMatrix G) := by
      ext M
      exact ⟨fun ⟨u, hu, h⟩ => ⟨⟨u, hu⟩, h⟩, fun ⟨u, h⟩ => ⟨u, u.2, h⟩⟩
    rw [h]
    exact (isCompact_range (continuous_subtype_val.comp continuous_subtype_val)).isClosed
  obtain ⟨S⟩ := Spinors.nonempty_spinorModule_thom (G := G) rfl hcl
  obtain ⟨T⟩ := Spinors.nonempty_spinorModule_matrices (G := G)
  exact ⟨⟨S, T⟩⟩

end orientation

/-! ### Multiplicative structures -/

section multiplication

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Example.**  Without a twisting the product of scalars is an isomorphism over the
multiplication. -/
def trivialMultiplication : MultiplicationIso (trivialTwisting G (Conjugation G) ℂ) :=
  FurtherNotions.MultiplicationIso.untwisted G

/-- It multiplies the scalars and the points of the group. -/
theorem trivialMultiplication_tensor (z w : ℂ) (p q) :
    (trivialMultiplication G).tensor z w = z * w ∧
      ((trivialMultiplication G).frame p q).1.out = p.1.out * q.1.out :=
  ⟨rfl, rfl⟩

/-- A bundle of matrix algebras of size two has no multiplicative structure: four orthonormal
tensors would lie in a plane. -/
theorem isEmpty_multiplication_of_finrank_eq_two {H P : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
    [FiniteDimensional ℂ H] (hH : Module.finrank ℂ H = 2)
    (τ : CompactOperatorBundle G (Conjugation G) H P) : IsEmpty (MultiplicationIso τ) := by
  refine ⟨fun μ => ?_⟩
  let e := stdOrthonormalBasis ℂ H
  have h : Orthonormal ℂ fun ij : Fin (Module.finrank ℂ H) × Fin (Module.finrank ℂ H) =>
      μ.tensor (e ij.1) (e ij.2) := by
    rw [orthonormal_iff_ite]
    intro a b
    rw [μ.inner_tensor, orthonormal_iff_ite.1 e.orthonormal, orthonormal_iff_ite.1 e.orthonormal]
    by_cases h₁ : a.1 = b.1 <;> by_cases h₂ : a.2 = b.2 <;> simp [h₁, h₂, Prod.ext_iff]
  have h4 := h.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, hH] at h4
  omega

/-- **An isomorphism over the multiplication splits the twisting at the identity**: the group moves
the frames there through a unitary representation. -/
theorem exists_splitting {G H P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) H P}
    (μ : MultiplicationIso τ) {p : P} (hp : τ.proj p = Conjugation.mk 1) :
    ∃ π : G →* unitary (H →L[ℂ] H), (∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) ∧
      ∀ g, g • p = τ.act p (π g) :=
  FurtherNotions.MultiplicationIso.exists_splitting μ hp

/-- **Non-example.**  The four-group acting on itself is twisted by two anticommuting operators on
the square summable sequences; this twisting has no isomorphism over the multiplication. -/
theorem isEmpty_multiplication_sequence :
    IsEmpty (MultiplicationIso (FurtherNotions.MultiplicationIso.sequenceRep.twisting
      (X := Conjugation (ℤˣ × ℤˣ))
      FurtherNotions.MultiplicationIso.sequenceRep.continuous_conj_of_discreteTopology)) :=
  FurtherNotions.MultiplicationIso.isEmpty_sequence

/-- **Example.**  For every integer `k` some twisting of `SU(2)` acting on itself by conjugation has
the level `k` and an isomorphism over the multiplication.  The trivial twisting has the level `0`
alone. -/
theorem exists_multiplication_su (k : ℤ) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : Nontrivial K) (P : Type) (_ : TopologicalSpace P) (_ : MulAction SU2Torus.su P)
      (τ : CompactOperatorBundle SU2Torus.su (Conjugation SU2Torus.su) K P),
      ConjugationTwisting.HasLevel SU2Torus.incl (LieAlgebra.Sl2Chevalley.cartan ℂ)
        (fun _ : Fin 1 => QuantumGroup.CartanDatum.typeA 1) SU2Torus.numbering τ (fun _ => k) ∧
        Nonempty (MultiplicationIso τ) := by
  have hG : LieAlgebra.IsKilling.IsSimplyConnectedCompactForm (matrixSubmonoid SU2Torus.su)
      SU2Torus.incl := by
    rw [SU2Torus.matrixSubmonoid_su]
    exact LieAlgebra.IsKilling.CompactFormSanity.isSimplyConnectedCompactForm_specialUnitaryGroup_two
  have : CompactSpace SU2Torus.su := isCompact_iff_compactSpace.1 <|
    Topology.IsInducing.subtypeVal.isCompact_iff.2 hG.isCompact
  exact ConjugationTwisting.LevelSanity.exists_hasLevel
    ConjugationTwisting.LevelSanity.isAdaptedDecomposition_su hG fun _ => k

open Multiplicative in
/-- **Example: the levels of a finite cyclic group.**  The level `k` of the cyclic group of order
`N` is given by trivial lines `K_{x,y}` with the associativity `ω`.  In its twisting the group moves
a frame over `x` by operators `β x y`, which multiply up to the isomorphism of `L_{x,z} ⊗ L_{x,y}`
with `L_{x,y+z}`, for `L_{x,y} = K_{x,y}^* ⊗ K_{y,x}`.  The product of the frames over `x` and `x'`
compares `β x y ⊗ β x' y` with `β (x + x') y` up to the isomorphism of `L_{x,y} ⊗ L_{x',y}` with
`L_{x+x',y}`. -/
theorem exists_multiplication_cyclic (N : ℕ) [NeZero N] (k : ℤ)
    {ω : ZMod N → ZMod N → ZMod N → UnitAddCircle}
    (hω : ∀ x y z, ω x y z =
      ((k * x.val * (y.val + z.val - (y + z).val) / N ^ 2 : ℝ) : UnitAddCircle)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : Nontrivial H) (P : Type) (_ : TopologicalSpace P)
      (_ : MulAction (Multiplicative (ZMod N)) P)
      (τ : CompactOperatorBundle (Multiplicative (ZMod N))
        (Conjugation (Multiplicative (ZMod N))) H P)
      (μ : MultiplicationIso τ) (p : ZMod N → P) (β U : ZMod N → ZMod N → unitary (H →L[ℂ] H)),
      (∀ x y, τ.proj (p x) = Conjugation.mk (ofAdd x) ∧ ofAdd y • p x = τ.act (p x) (β x y)) ∧
      (∀ x y z, (β x y : H →L[ℂ] H) * β x z =
        (AddCircle.toCircle (ω x y z + ω y z x - ω y x z) : ℂ) • (β x (y + z) : H →L[ℂ] H)) ∧
      (∀ x x', μ.frame (p x) (p x') = τ.act (p (x + x')) (U x x')) ∧
      (∀ x x' y, (β (x + x') y : H →L[ℂ] H) * U x x' =
        (AddCircle.toCircle (ω x x' y + ω y x x' - ω x y x') : ℂ) •
          ((U x x' : H →L[ℂ] H) * (μ.left (β x y) * μ.right (β x' y)))) ∧
      ((∃ (q : ZMod N → P) (π : ZMod N → Multiplicative (ZMod N) →* unitary (H →L[ℂ] H))
        (V : ZMod N → ZMod N → unitary (H →L[ℂ] H)),
        (∀ x g, τ.proj (q x) = Conjugation.mk (ofAdd x) ∧ g • q x = τ.act (q x) (π x g)) ∧
        (∀ x x', μ.frame (q x) (q x') = τ.act (q (x + x')) (V x x')) ∧
        ∀ x x' g, (π (x + x') g : H →L[ℂ] H) * V x x' =
          (V x x' : H →L[ℂ] H) * (μ.left (π x g) * μ.right (π x' g))) ↔ (N : ℤ) ∣ 2 * k) := by
  obtain ⟨H, _, _, _, _, P, _, _, τ, μ, ⟨p, π, w, hp, hpg, hpf, hw⟩, hμ⟩ :=
    FurtherNotions.MultiplicationIso.exists_cyclic N (-(2 * k))
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  -- the phase of the level
  let κ : ZMod N → ZMod N → UnitAddCircle := fun x y => ((k * x.val * y.val / N ^ 2 : ℝ) : _)
  have hβ : ∀ x y, ((phase (κ x y) * π (ofAdd x) (ofAdd y) : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
      (AddCircle.toCircle (κ x y) : ℂ) • (π (ofAdd x) (ofAdd y) : H →L[ℂ] H) :=
    fun x y => coe_phase_mul _ _
  -- the carry of a sum
  obtain ⟨c, hc⟩ : ∃ c : ZMod N → ZMod N → ℕ, ∀ x y, (x.val + y.val) / N = c x y :=
    ⟨_, fun _ _ => rfl⟩
  have hv : ∀ x y : ZMod N, (x.val + y.val : ℝ) = N * c x y + (x + y).val := fun x y => by
    rw [ZMod.val_add, ← hc]
    exact_mod_cast (Nat.div_add_mod _ _).symm
  have hl : ∀ x y g : ZMod N,
      FurtherNotions.MultiplicationIso.cyclicLines N (-(2 * k)) (ofAdd x) (ofAdd y) (ofAdd g) =
        ((-(2 * k) * c x y * g.val / N : ℝ) : UnitAddCircle) := fun x y g => by
    have h := ZMod.toAddCircle_intCast (N := N) (-(2 * k) * (c x y : ℤ) * (g.val : ℤ))
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ← hc] at h
    refine h.trans ?_
    rw [hc]
    push_cast
    rfl
  refine ⟨H, _, _, _, _, P, _, _, τ, μ, fun x => p (ofAdd x),
    fun x y => phase (κ x y) * π (ofAdd x) (ofAdd y), fun x x' => w (ofAdd x) (ofAdd x'),
    fun x y => ⟨hp _, ?_⟩, fun x y z => ?_, fun x x' => hpf _ _, fun x x' y => ?_, ?_⟩
  · exact (hpg _ _).trans (τ.act_phase_mul _ _ _).symm
  · have h : κ x y + κ x z = ω x y z + ω y z x - ω y x z + κ x (y + z) := by
      simp only [κ, hω, ← AddCircle.coe_add, ← AddCircle.coe_sub]
      rw [add_comm z x]
      congr 1
      ring
    rw [hβ, hβ, hβ, smul_mul_smul_comm, smul_smul, ← Circle.coe_mul, ← Circle.coe_mul,
      ← AddCircle.toCircle_add, ← AddCircle.toCircle_add, h, ofAdd_add, map_mul]
    rfl
  · have h : κ (x + x') y = ω x x' y + ω y x x' - ω x y x' + (κ x y + κ x' y +
        FurtherNotions.MultiplicationIso.cyclicLines N (-(2 * k)) (ofAdd x) (ofAdd x') (ofAdd y)) := by
      simp only [κ, hω, hl, ← AddCircle.coe_add, ← AddCircle.coe_sub]
      rw [add_comm y x']
      congr 1
      have hv := hv x x'
      field_simp
      linear_combination (-2 * k * y.val : ℝ) * hv
    have e : ∀ (a b : UnitAddCircle) (u v : H →L[ℂ] H), μ.left ((AddCircle.toCircle a : ℂ) • u) *
        μ.right ((AddCircle.toCircle b : ℂ) • v) =
          (AddCircle.toCircle (a + b) : ℂ) • (μ.left u * μ.right v) := fun a b u v => by
      rw [map_smul, map_smul, smul_mul_smul_comm, AddCircle.toCircle_add, Circle.coe_mul]
    rw [hβ, hβ, hβ, e, mul_smul_comm, hw, smul_smul, smul_smul, ← Circle.coe_mul, ← Circle.coe_mul,
      ← AddCircle.toCircle_add, ← AddCircle.toCircle_add, h, smul_mul_assoc, ← add_assoc]
    rfl
  · rw [← dvd_neg, ← hμ]
    constructor
    · rintro ⟨q, π, V, hq, hV, hπ⟩
      refine ⟨fun x => q x.toAdd, fun x => π x.toAdd, fun x y => V x.toAdd y.toAdd,
        fun x => (hq _ 1).1, fun g x => (hq _ g).2, fun x y => hV _ _, fun x y g => ?_⟩
      rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, AddCircle.toCircle_zero, Circle.coe_one,
        one_smul]
      exact (hπ _ _ _).symm
    · rintro ⟨q, π, V, hq, hg, hV, hπ⟩
      refine ⟨fun x => q (ofAdd x), fun x => π (ofAdd x), fun x y => V (ofAdd x) (ofAdd y),
        fun x g => ⟨hq _, hg _ _⟩, fun x y => hV _ _, fun x y g => ?_⟩
      have h := hπ (ofAdd x) (ofAdd y) g
      rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, AddCircle.toCircle_zero, Circle.coe_one,
        one_smul] at h
      exact h.symm

end multiplication

section coherence

variable {G H P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P}

/-- **Triple products.**  Over a compact, simply connected group the two isomorphisms that `μ`
gives between the exterior cube of the twisting and its pull-back along the product of three
elements are joined by operators `W p q r` that are strongly continuous, natural for changes of
frame and invariant under the group, and that satisfy the pentagon law on four factors. -/
theorem exists_associator (μ : MultiplicationIso τ) :
    let f := μ.frame
    let L := μ.left
    let R := μ.right
    ∃ W : P → P → P → unitary (H →L[ℂ] H),
      (∀ v, Continuous fun x : P × P × P => (W x.1 x.2.1 x.2.2 : H →L[ℂ] H) v) ∧
      (∀ p q r, τ.act (f (f p q) r) (W p q r) = f p (f q r)) ∧
      (∀ p q r (u v w : unitary (H →L[ℂ] H)),
        L (L u * R v) * R w * (W (τ.act p u) (τ.act q v) (τ.act r w) : H →L[ℂ] H) =
          W p q r * (L u * R (L v * R w))) ∧
      (∀ (g : G) p q r, W (g • p) (g • q) (g • r) = W p q r) ∧
      ∀ p q r s, L (W p q r) * (W p (f q r) s : H →L[ℂ] H) * R (W q r s) =
        W (f p q) r s * W p q (f r s) :=
  FurtherNotions.MultiplicationIso.exists_associator μ

/-- **Uniqueness.**  Over a compact, simply connected group any two isomorphisms over the
multiplication are isomorphic: the line bundle on `G × G` by which they differ is trivial. -/
theorem exists_iso (μ μ' : MultiplicationIso τ) :
    ∃ B : P → P → unitary (H →L[ℂ] H),
      (∀ v, Continuous fun x : P × P => (B x.1 x.2 : H →L[ℂ] H) v) ∧
      (∀ p q, τ.act (μ.frame p q) (B p q) = μ'.frame p q) ∧
      (∀ p q (u v : unitary (H →L[ℂ] H)),
        μ.left u * μ.right v * (B (τ.act p u) (τ.act q v) : H →L[ℂ] H) =
          B p q * (μ'.left u * μ'.right v)) ∧
      ∀ (g : G) p q, B (g • p) (g • q) = B p q :=
  FurtherNotions.MultiplicationIso.exists_iso μ μ'

end coherence

section frames

variable {G H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) H P}

/-- **The unit.**  The product of a frame over the identity with one over `h` lies over `h`. -/
theorem proj_frame_one_left (μ : MultiplicationIso τ) {p : P} (hp : τ.proj p = Conjugation.mk 1)
    (q : P) : τ.proj (μ.frame p q) = τ.proj q := by
  rw [μ.proj_frame, hp]
  exact one_mul (τ.proj q).out

/-- **The order of the factors.**  Over the permutations of three letters the product of a frame
over the transposition `(0 1)` with one over `(1 2)` lies over the cycle `0 ↦ 1 ↦ 2 ↦ 0`. -/
theorem proj_frame_transpositions [TopologicalSpace (Equiv.Perm (Fin 3))]
    [IsTopologicalGroup (Equiv.Perm (Fin 3))] {P : Type*} [TopologicalSpace P]
    [MulAction (Equiv.Perm (Fin 3)) P]
    {τ : CompactOperatorBundle (Equiv.Perm (Fin 3)) (Conjugation (Equiv.Perm (Fin 3))) H P}
    (μ : MultiplicationIso τ) {p q : P} (hp : τ.proj p = Conjugation.mk (Equiv.swap 0 1))
    (hq : τ.proj q = Conjugation.mk (Equiv.swap 1 2)) :
    τ.proj (μ.frame p q) = Conjugation.mk c[0, 1, 2] := by
  rw [μ.proj_frame, hp, hq]
  change Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = c[0, 1, 2]
  decide

end frames

end KTheory.ConjugationTwistingSanity

end
