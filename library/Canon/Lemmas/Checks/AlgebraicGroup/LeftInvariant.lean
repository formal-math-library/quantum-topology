/-
The Lie algebra of a linear algebraic group as the Lie algebra of the left invariant derivations of
its coordinate ring.
-/
import Canon.Lemmas.LinearAlgebraicGroup.DualNumbers
import Canon.Lemmas.LinearAlgebraicGroup.JordanParts
import Mathlib.RingTheory.Derivation.Lie

/-!
# Left invariant derivations

The Lie algebra of a linear algebraic group `G` is introduced in the literature as the tangent
space of `G` at `1`, that is, the set of homomorphisms from the coordinate ring `ℂ[G]` to the dual
numbers that lie over the evaluation at `1`; its bracket is read off the commutators of the left
invariant derivations of `ℂ[G]`.  For a Zariski closed subgroup of `GL n ℂ` this is the Lie algebra
of matrices `LinearAlgebraicGroup.lieAlgebra G`.

## Main results

* `Checks.AlgebraicGroup.exists_lieEquiv_leftInvariant`: `lieAlgebra G` is isomorphic, as a Lie
  algebra, to the left invariant derivations of `ℂ[G]`.
* `Checks.AlgebraicGroup.existsUnique_of_tangent`: every tangent vector at `1` is the value at `1`
  of the derivation of exactly one matrix of `lieAlgebra G`.
-/

open LinearAlgebraicGroup TrivSqZeroExt
open scoped Matrix.Norms.L2Operator Topology

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

namespace Checks.AlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n] (G : Subgroup (GL n ℂ))

/-- The coordinate ring `ℂ[G]`: the restrictions to `G` of the regular functions. -/
def functions : Subalgebra ℂ (G → ℂ) :=
  (regularFunctions n ℂ).map (AlgHom.pi fun g : G => Pi.evalAlgHom ℂ _ (g : GL n ℂ))

/-- The restriction of regular functions to `G`. -/
def restriction : regularFunctions n ℂ →ₐ[ℂ] functions G :=
  ((AlgHom.pi fun g : G => Pi.evalAlgHom ℂ _ (g : GL n ℂ)).comp
    (regularFunctions n ℂ).val).codRestrict (functions G) fun f => ⟨f, f.2, rfl⟩

variable {G}

/-- The value of a restriction at the identity. -/
theorem restriction_one (f : regularFunctions n ℂ) :
    (restriction G f : G → ℂ) 1 = (f : GL n ℂ → ℂ) 1 :=
  rfl

/-- Every element of the coordinate ring is a restriction. -/
theorem restriction_surjective : Function.Surjective (restriction G) := by
  rintro ⟨_, f, hf, rfl⟩
  exact ⟨⟨f, hf⟩, rfl⟩

/-- The translation of regular functions on `GL n ℂ` by a group element. -/
def shift (g : GL n ℂ) : regularFunctions n ℂ →ₐ[ℂ] regularFunctions n ℂ :=
  ((AlgHom.pi fun h : GL n ℂ => Pi.evalAlgHom ℂ _ (g * h)).comp
    (regularFunctions n ℂ).val).codRestrict (regularFunctions n ℂ)
    fun f => translate_left_mem_regularFunctions g f.2

/-- The translation `f ↦ (h ↦ f (g * h))` of the coordinate ring by an element of `G`. -/
def translate (g : G) : functions G →ₐ[ℂ] functions G :=
  ((AlgHom.pi fun h : G => Pi.evalAlgHom ℂ _ (g * h)).comp
    (functions G).val).codRestrict (functions G) fun f => by
      obtain ⟨f, rfl⟩ := restriction_surjective f
      exact (restriction G (shift g f)).2

/-- The value of a translate. -/
theorem translate_apply (g h : G) (f : functions G) :
    (translate g f : G → ℂ) h = (f : G → ℂ) (g * h) :=
  rfl

variable (G) in
/-- The Lie algebra of the left invariant derivations of the coordinate ring: those which commute
with the translations by the elements of `G`. -/
def leftInvariant : LieSubalgebra ℂ (Derivation ℂ (functions G) (functions G)) where
  carrier := {D | ∀ (g : G) (f : functions G), D (translate g f) = translate g (D f)}
  zero_mem' := fun g f => (map_zero (translate g)).symm
  add_mem' := fun {D D'} h h' g f => by
    simp only [Derivation.add_apply, h g f, h' g f, map_add]
  smul_mem' := fun c D h g f => by
    simp only [Derivation.smul_apply, h g f, map_smul]
  lie_mem' := fun {D D'} h h' g f => by
    simp only [Derivation.commutator_apply, h g _, h' g _, map_sub]

/-- The matrix entry `(i, j)` as a regular function. -/
def entry (i j : n) : regularFunctions n ℂ :=
  ⟨_, entry_mem_regularFunctions ℂ i j⟩

/-- The derivation of a matrix `X` sends the entries of `g` to those of `g X`. -/
theorem rightDeriv_entry (X : Matrix n n ℂ) (i j : n) (g : GL n ℂ) :
    (rightDeriv X (entry i j) : GL n ℂ → ℂ) g = ((g : Matrix n n ℂ) * X) i j := by
  have h : entry i j = vectorFunction i (Pi.single j 1) := by
    refine Subtype.ext (funext fun g => ?_)
    rw [vectorFunction_apply]
    simp [entry]
  rw [h, rightDeriv_vectorFunction, vectorFunction_apply, Matrix.mulVec_mulVec]
  simp

/-- A derivation of the coordinate ring which kills the matrix entries is zero. -/
theorem derivation_eq_zero {D : Derivation ℂ (functions G) (functions G)}
    (h : ∀ i j, D (restriction G (entry i j)) = 0) : D = 0 := by
  let S : Subalgebra ℂ (regularFunctions n ℂ) :=
    { carrier := {f | D (restriction G f) = 0}
      mul_mem' := fun {a b} ha hb => by
        have ha' : D (restriction G a) = 0 := ha
        have hb' : D (restriction G b) = 0 := hb
        show D (restriction G (a * b)) = 0
        rw [map_mul, D.leibniz, ha', hb', smul_zero, smul_zero, add_zero]
      add_mem' := fun {a b} ha hb => by
        have ha' : D (restriction G a) = 0 := ha
        have hb' : D (restriction G b) = 0 := hb
        show D (restriction G (a + b)) = 0
        rw [map_add, map_add, ha', hb', add_zero]
      algebraMap_mem' := fun c => by
        show D (restriction G (algebraMap ℂ _ c)) = 0
        rw [AlgHom.commutes, D.map_algebraMap] }
  have hS : ∀ i j, entry i j ∈ S := h
  let d : regularFunctions n ℂ := ⟨_, det_mem_regularFunctions ℂ⟩
  let e : regularFunctions n ℂ := ⟨_, det_inv_mem_regularFunctions ℂ⟩
  have hde : d * e = 1 := Subtype.ext (funext fun g =>
    mul_inv_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero)
  have hd : d ∈ S := by
    have hs : d = ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) •
        ∏ i, entry (σ i) i := by
      refine Subtype.ext (funext fun g => ?_)
      simp [d, entry, Matrix.det_apply']
    rw [hs]
    exact Subalgebra.sum_mem _ fun σ _ =>
      Subalgebra.smul_mem _ (Subalgebra.prod_mem _ fun i _ => hS _ _) _
  have he : e ∈ S := by
    have h1 : D (restriction G (d * e)) = 0 := by rw [hde, map_one, D.map_one_eq_zero]
    have hd' : D (restriction G d) = 0 := hd
    rw [map_mul, D.leibniz, hd', smul_zero, add_zero, smul_eq_mul] at h1
    calc D (restriction G e) = restriction G (d * e) * D (restriction G e) := by
          rw [hde, map_one, one_mul]
      _ = restriction G e * (restriction G d * D (restriction G e)) := by
          rw [map_mul]
          ring
      _ = 0 := by rw [h1, mul_zero]
  refine Derivation.ext fun u => ?_
  obtain ⟨⟨f, hf⟩, rfl⟩ := restriction_surjective u
  refine Algebra.adjoin_induction
    (p := fun f hf => (⟨f, hf⟩ : regularFunctions n ℂ) ∈ S) ?_ ?_ ?_ ?_ hf
  · rintro f (⟨⟨a, b⟩, rfl⟩ | rfl)
    · exact hS a b
    · exact he
  · exact fun c => S.algebraMap_mem c
  · exact fun a b _ _ ha hb => S.add_mem ha hb
  · exact fun a b _ _ ha hb => S.mul_mem ha hb

/-- Derivations of the coordinate ring which agree on the matrix entries are equal. -/
theorem derivation_ext {D D' : Derivation ℂ (functions G) (functions G)}
    (h : ∀ i j, D (restriction G (entry i j)) = D' (restriction G (entry i j))) : D = D' :=
  sub_eq_zero.1 (derivation_eq_zero fun i j => by
    rw [Derivation.sub_apply, h i j, sub_self])

section Closed

variable (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ)))

include hG in
/-- The complex one-parameter groups of the matrices of the Lie algebra lie in the group. -/
theorem expUnit_smul_mem (X : lieAlgebra G) (z : ℂ) :
    expUnit (z • (X : Matrix n n ℂ)) ∈ G := by
  obtain ⟨g, hg, e⟩ := exists_exp_complex_smul_of_isClosed_zariski hG
    ((mem_lieAlgebra_iff_of_isClosed_zariski hG _).1 X.2) z
  rwa [show expUnit (z • (X : Matrix n n ℂ)) = g from Units.ext e.symm]

/-- The derivative of a function on `G` along the one-parameter group of a matrix of the Lie
algebra, on the right. -/
def flowDeriv (X : lieAlgebra G) (u : G → ℂ) (g : G) : ℂ :=
  deriv (fun z : ℂ => u
    (g * ⟨expUnit (z • (X : Matrix n n ℂ)), expUnit_smul_mem hG X z⟩)) 0

/-- The derivative of the restriction of a regular function. -/
theorem flowDeriv_restriction (X : lieAlgebra G) (f : regularFunctions n ℂ) :
    flowDeriv hG X (restriction G f) =
      (restriction G (rightDeriv (X : Matrix n n ℂ) f) : G → ℂ) :=
  rfl

/-- The derivative along a matrix is additive. -/
theorem flowDeriv_add (X : lieAlgebra G) (u v : functions G) :
    flowDeriv hG X (u + v : functions G) = flowDeriv hG X u + flowDeriv hG X v := by
  obtain ⟨f, rfl⟩ := restriction_surjective u
  obtain ⟨f', rfl⟩ := restriction_surjective v
  rw [← map_add, flowDeriv_restriction, flowDeriv_restriction, flowDeriv_restriction, map_add,
    map_add, AddMemClass.coe_add]

/-- The derivative along a matrix is homogeneous. -/
theorem flowDeriv_smul (X : lieAlgebra G) (c : ℂ) (u : functions G) :
    flowDeriv hG X (c • u : functions G) = c • flowDeriv hG X u := by
  obtain ⟨f, rfl⟩ := restriction_surjective u
  rw [← map_smul, flowDeriv_restriction, flowDeriv_restriction, map_smul, map_smul]
  rfl

/-- The derivative along a matrix satisfies the Leibniz rule. -/
theorem flowDeriv_mul (X : lieAlgebra G) (u v : functions G) :
    flowDeriv hG X (u * v : functions G) =
      (u : G → ℂ) * flowDeriv hG X v + (v : G → ℂ) * flowDeriv hG X u := by
  obtain ⟨f, rfl⟩ := restriction_surjective u
  obtain ⟨f', rfl⟩ := restriction_surjective v
  rw [← map_mul, flowDeriv_restriction, flowDeriv_restriction, flowDeriv_restriction,
    rightDeriv_mul, map_add, map_mul, map_mul, AddMemClass.coe_add, MulMemClass.coe_mul,
    MulMemClass.coe_mul, add_comm, mul_comm (restriction G f' : G → ℂ)]

/-- The derivative along a matrix preserves the coordinate ring. -/
theorem flowDeriv_mem (X : lieAlgebra G) (u : functions G) : flowDeriv hG X u ∈ functions G := by
  obtain ⟨f, rfl⟩ := restriction_surjective u
  rw [flowDeriv_restriction]
  exact Subtype.property _

/-- The derivation of the coordinate ring given by a matrix of the Lie algebra. -/
def derivation (X : lieAlgebra G) : Derivation ℂ (functions G) (functions G) :=
  Derivation.mk'
    { toFun := fun u => ⟨flowDeriv hG X u, flowDeriv_mem hG X u⟩
      map_add' := fun u v => Subtype.ext (flowDeriv_add hG X u v)
      map_smul' := fun c u => Subtype.ext (flowDeriv_smul hG X c u) }
    fun u v => Subtype.ext (flowDeriv_mul hG X u v)

/-- The derivation of a matrix on a restriction. -/
theorem derivation_restriction (X : lieAlgebra G) (f : regularFunctions n ℂ) :
    derivation hG X (restriction G f) = restriction G (rightDeriv (X : Matrix n n ℂ) f) :=
  Subtype.ext (flowDeriv_restriction hG X f)

/-- The derivation of a matrix `X` sends the entries of `g` to those of `g X`. -/
theorem derivation_entry (X : lieAlgebra G) (i j : n) (g : G) :
    (derivation hG X (restriction G (entry i j)) : G → ℂ) g =
      (((g : GL n ℂ) : Matrix n n ℂ) * (X : Matrix n n ℂ)) i j := by
  rw [derivation_restriction]
  exact rightDeriv_entry _ _ _ _

/-- The derivation of a matrix is left invariant. -/
theorem derivation_mem (X : lieAlgebra G) : derivation hG X ∈ leftInvariant G := fun g u => by
  refine Subtype.ext (funext fun h => ?_)
  show flowDeriv hG X (translate g u) h = flowDeriv hG X u (g * h)
  simp only [flowDeriv, translate_apply, mul_assoc]

/-- The derivation of a matrix `X` on a matrix entry, as a combination of entries. -/
theorem derivation_entry_eq_sum (X : lieAlgebra G) (i j : n) :
    derivation hG X (restriction G (entry i j)) =
      ∑ k, (X : Matrix n n ℂ) k j • restriction G (entry i k) := by
  refine Subtype.ext (funext fun g => ?_)
  rw [derivation_entry, Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The derivations of matrices bracket as the matrices do. -/
theorem derivation_lie (X Y : lieAlgebra G) :
    derivation hG ⁅X, Y⁆ = ⁅derivation hG X, derivation hG Y⁆ := by
  refine derivation_ext fun i j => Subtype.ext (funext fun g => ?_)
  have h : ∀ X Y : lieAlgebra G,
      (derivation hG X (derivation hG Y (restriction G (entry i j))) : G → ℂ) g =
        (((g : GL n ℂ) : Matrix n n ℂ) * ((X : Matrix n n ℂ) * (Y : Matrix n n ℂ))) i j := by
    intro X Y
    rw [derivation_entry_eq_sum hG Y, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
      ← mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.map_smul]
    show (Y : Matrix n n ℂ) k j * (derivation hG X (restriction G (entry i k)) : G → ℂ) g = _
    rw [derivation_entry, mul_comm]
  rw [derivation_entry, Derivation.commutator_apply, AddSubgroupClass.coe_sub, Pi.sub_apply, h, h,
    LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, mul_sub, Matrix.sub_apply]

/-- The matrix of a left invariant derivation: the values at `1` on the matrix entries. -/
def matrixOf (D : Derivation ℂ (functions G) (functions G)) : Matrix n n ℂ :=
  Matrix.of fun i j => (D (restriction G (entry i j)) : G → ℂ) 1

include hG in
/-- The values at `1` of a derivation of the coordinate ring form a matrix of the Lie algebra. -/
theorem matrixOf_mem (D : Derivation ℂ (functions G) (functions G)) :
    matrixOf D ∈ lieAlgebra G := by
  refine (mem_lieAlgebra_iff_exists_dualNumber hG _).2
    ⟨{ toFun := fun f => inl ((f : GL n ℂ → ℂ) 1) + inr ((D (restriction G f) : G → ℂ) 1)
       map_one' := ?_
       map_mul' := fun f f' => ?_
       map_zero' := ?_
       map_add' := fun f f' => ?_
       commutes' := fun c => ?_ }, fun f => by simp, fun f hf => ?_, fun i j => by
        simp [matrixOf, entry]⟩
  · ext <;> simp
  · ext
    · simp
    · simp [D.leibniz, restriction_one]
      ring
  · ext <;> simp
  · ext <;> simp
  · ext <;> simp [D.map_algebraMap, algebraMap_eq_inl]
  · have h0 : restriction G f = 0 := Subtype.ext (funext fun g => hf g g.2)
    have h1 : (f : GL n ℂ → ℂ) 1 = 0 := hf 1 (one_mem G)
    show inl ((f : GL n ℂ → ℂ) 1) + inr ((D (restriction G f) : G → ℂ) 1) = 0
    rw [h0, h1, map_zero]
    ext <;> simp

/-- The matrix of the derivation of a matrix. -/
theorem matrixOf_derivation (X : lieAlgebra G) :
    matrixOf (derivation hG X) = (X : Matrix n n ℂ) := by
  ext i j
  show (derivation hG X (restriction G (entry i j)) : G → ℂ) 1 = _
  rw [derivation_entry]
  simp

/-- The translate of a matrix entry is a combination of matrix entries. -/
theorem translate_entry (g : G) (i j : n) :
    translate g (restriction G (entry i j)) =
      ∑ k, ((g : GL n ℂ) : Matrix n n ℂ) i k • restriction G (entry k j) := by
  refine Subtype.ext (funext fun h => ?_)
  rw [translate_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  show (((g * h : G) : GL n ℂ) : Matrix n n ℂ) i j = _
  rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply]
  rfl

/-- A left invariant derivation is the derivation of its matrix. -/
theorem derivation_matrixOf {D : Derivation ℂ (functions G) (functions G)}
    (hD : D ∈ leftInvariant G) : derivation hG ⟨matrixOf D, matrixOf_mem hG D⟩ = D := by
  refine derivation_ext fun i j => Subtype.ext (funext fun g => ?_)
  rw [derivation_entry, Matrix.mul_apply]
  have h : (D (restriction G (entry i j)) : G → ℂ) g =
      (D (translate g (restriction G (entry i j))) : G → ℂ) 1 := by
    rw [hD g, translate_apply, mul_one]
  rw [h, translate_entry, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Derivation.map_smul]
  rfl

include hG in
/-- **The Lie algebra of a linear algebraic group is that of the left invariant derivations.**
For a Zariski closed subgroup `G` of `GL n ℂ` the matrices of `lieAlgebra G`, with the commutator
as bracket, are isomorphic as a Lie algebra to the derivations of the coordinate ring `ℂ[G]` that
commute with left translations.  The derivation of `X` is the derivative along `g ↦ g exp (z X)`. -/
theorem exists_lieEquiv_leftInvariant :
    ∃ e : lieAlgebra G ≃ₗ⁅ℂ⁆ leftInvariant G,
      ∀ (X : lieAlgebra G) (f : regularFunctions n ℂ) (g : G),
        ((e X : Derivation ℂ (functions G) (functions G)) (restriction G f) : G → ℂ) g =
          deriv (fun z : ℂ => (f : GL n ℂ → ℂ) (g * expUnit (z • (X : Matrix n n ℂ)))) 0 := by
  let φ : lieAlgebra G →ₗ⁅ℂ⁆ leftInvariant G :=
    { toFun := fun X => ⟨derivation hG X, derivation_mem hG X⟩
      map_add' := fun X Y => Subtype.ext (derivation_ext fun i j => Subtype.ext (funext fun g => by
        show (derivation hG (X + Y) (restriction G (entry i j)) : G → ℂ) g =
          (derivation hG X (restriction G (entry i j)) : G → ℂ) g +
            (derivation hG Y (restriction G (entry i j)) : G → ℂ) g
        simp only [derivation_entry]
        rw [← Matrix.add_apply, ← mul_add]
        rfl))
      map_smul' := fun c X => Subtype.ext (derivation_ext fun i j => Subtype.ext (funext fun g => by
        show (derivation hG (c • X) (restriction G (entry i j)) : G → ℂ) g =
          c * (derivation hG X (restriction G (entry i j)) : G → ℂ) g
        simp only [derivation_entry]
        exact congrFun₂ (Matrix.mul_smul ((g : GL n ℂ) : Matrix n n ℂ) c
          (X : Matrix n n ℂ)) i j))
      map_lie' := fun {X Y} => Subtype.ext (derivation_lie hG X Y) }
  have hφ : Function.Bijective φ := by
    refine ⟨fun X Y h => Subtype.ext ?_, fun D => ⟨⟨matrixOf D.1, matrixOf_mem hG D.1⟩,
      Subtype.ext (derivation_matrixOf hG D.2)⟩⟩
    rw [← matrixOf_derivation hG X, ← matrixOf_derivation hG Y]
    exact congrArg matrixOf (congrArg Subtype.val h)
  refine ⟨LieEquiv.ofBijective φ hφ, fun X f g => ?_⟩
  show (derivation hG X (restriction G f) : G → ℂ) g = _
  rw [derivation_restriction]
  rfl

include hG in
/-- **Tangent vectors at the identity.**  Every homomorphism from the coordinate ring `ℂ[G]` to the
dual numbers that lies over the evaluation at `1` has as `ε`-part the derivative at `1` along
`exp (z X)` for exactly one matrix `X` of the Lie algebra. -/
theorem existsUnique_of_tangent (φ : functions G →ₐ[ℂ] DualNumber ℂ)
    (hφ : ∀ u : functions G, fst (φ u) = (u : G → ℂ) 1) :
    ∃! X : lieAlgebra G, ∀ f : regularFunctions n ℂ, snd (φ (restriction G f)) =
      deriv (fun z : ℂ => (f : GL n ℂ → ℂ) (expUnit (z • (X : Matrix n n ℂ)))) 0 := by
  have hX : (Matrix.of fun i j => snd (φ (restriction G (entry i j)))) ∈ lieAlgebra G := by
    refine (mem_lieAlgebra_iff_exists_dualNumber hG _).2 ⟨φ.comp (restriction G), fun f => hφ _,
      fun f hf => ?_, fun i j => rfl⟩
    have h0 : restriction G f = 0 := Subtype.ext (funext fun g => hf g g.2)
    rw [AlgHom.comp_apply, h0, map_zero]
  have hval : ∀ (X : lieAlgebra G) (i j : n),
      deriv (fun z : ℂ => (entry i j : GL n ℂ → ℂ) (expUnit (z • (X : Matrix n n ℂ)))) 0 =
        (X : Matrix n n ℂ) i j := fun X i j => by
    have h := rightDeriv_entry (X : Matrix n n ℂ) i j 1
    rw [rightDeriv_apply] at h
    simpa using h
  refine ⟨⟨_, hX⟩, fun f => ?_, fun Y hY => Subtype.ext ?_⟩
  · obtain ⟨ψ, hψ⟩ := exists_dualNumber_point
      (Matrix.of fun i j => snd (φ (restriction G (entry i j))))
    have e : φ.comp (restriction G) = ψ := dualNumber_point_ext fun i j => by
      ext
      · exact (hφ _).trans (hψ (entry i j)).1.symm
      · exact ((hψ (entry i j)).2.trans (hval ⟨_, hX⟩ i j)).symm
    rw [← AlgHom.comp_apply, e]
    exact (hψ f).2
  · ext i j
    rw [← hval Y i j, ← hY (entry i j)]
    rfl

end Closed

end Checks.AlgebraicGroup

end
