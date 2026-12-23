import Canon.Lemmas.Alexander.SplitExtension
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Matrix

/-!
# A torus bundle over the circle and its fundamental group

The matrix `A = !![0, -1; 1, 1]` is the companion matrix of `T ^ 2 - T + 1`; it has determinant
`1` and order six.  It makes the lattice `ℤ²` a module over the Laurent polynomials `ℤ[T;T⁻¹]`,
`T` acting as `A`, and the semidirect product `ℤ² ⋊ ℤ` in which `n : ℤ` acts as `A ^ n` acts
freely and properly discontinuously on `ℝ² × ℝ`: the lattice by translations of the first factor
and `n` by `(x, s) ↦ (A ^ n * x, s + n)`.  The quotient is a torus bundle over the circle whose
monodromy is `A`.  This file computes its fundamental group, the group `ℤ² ⋊ ℤ`, and shows that
its abelianisation is infinite cyclic.  It does not use Alexander modules; the Alexander
polynomial of this space is computed in `Canon.Lemmas.Alexander.TorusBundle`.

## Main definitions and results

* `Alexander.ker_rightHom_monomialAut`: for a module `M` over `ℤ[T;T⁻¹]` on which `T - 1` acts
  surjectively, `M` is the commutator subgroup of `M ⋊ ℤ`.
* `Alexander.TorusBundle.Lattice`: the lattice `ℤ²` with `T` acting as `A`.
* `Alexander.TorusBundle.DeckGroup`: the semidirect product `ℤ² ⋊ ℤ`.
* `Alexander.TorusBundle.Space`: the torus bundle, the quotient of `ℝ² × ℝ` by `ℤ² ⋊ ℤ`.
* `Alexander.TorusBundle.isQuotientCoveringMap_proj`: the projection of `ℝ² × ℝ` onto the torus
  bundle is a covering map.
* `Alexander.TorusBundle.fundamentalGroupEquiv`: the fundamental group of the torus bundle is
  `ℤ² ⋊ ℤ`.
* `Alexander.TorusBundle.exists_surjective_ker_eq_commutator`: the fundamental group of the
  torus bundle has a surjective homomorphism onto `ℤ` whose kernel is its commutator subgroup.
-/

namespace Alexander

open LaurentPolynomial SemidirectProduct
open scoped commutatorElement

section SplitModule

variable (M : Type*) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]

/-- If `T - 1` acts surjectively on the module `M`, the kernel of the projection of `M ⋊ ℤ` onto
`ℤ` is the commutator subgroup of `M ⋊ ℤ`. -/
theorem ker_rightHom_monomialAut
    (h : Function.Surjective fun x : M => (T 1 : ℤ[T;T⁻¹]) • x - x) :
    (rightHom : Multiplicative M ⋊[monomialAut M] Multiplicative ℤ →* Multiplicative ℤ).ker =
      commutator (Multiplicative M ⋊[monomialAut M] Multiplicative ℤ) := by
  apply le_antisymm
  · intro k hk
    obtain ⟨w, hw⟩ := h k.left.toAdd
    have hk1 : k.right = 1 := hk
    have key : k = ⁅(inr (Multiplicative.ofAdd 1) :
        Multiplicative M ⋊[monomialAut M] Multiplicative ℤ), inl (Multiplicative.ofAdd w)⁆ := by
      rw [commutatorElement_def, ← map_inv inr, ← inl_aut, ← map_inv inl, ← map_mul]
      ext
      · rw [left_inl, monomialAut_apply]
        apply Multiplicative.toAdd.injective
        rw [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, ← sub_eq_add_neg]
        exact hw.symm
      · rw [right_inl, hk1]
    rw [key, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  · exact Abelianization.commutator_subset_ker _

end SplitModule

namespace TorusBundle

open Matrix

/-- The monodromy `A = !![0, -1; 1, 1]`, the companion matrix of `T ^ 2 - T + 1`, as an invertible
integral matrix; its inverse is `!![1, 1; -1, 0]`. -/
def monodromy : (Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
  ⟨!![0, -1; 1, 1], !![1, 1; -1, 0], by decide, by decide⟩

/-- The lattice `ℤ²`, as a type of its own: it carries the structure of a module over the Laurent
polynomials in which `T` acts as the monodromy matrix. -/
def Lattice : Type := Fin 2 → ℤ

instance : AddCommGroup Lattice := inferInstanceAs (AddCommGroup (Fin 2 → ℤ))

/-- The components of a vector of the lattice. -/
def Lattice.vec : Lattice ≃+ (Fin 2 → ℤ) := AddEquiv.refl (Fin 2 → ℤ)

/-- Multiplication of the vectors of the lattice by an integral matrix, as an additive map. -/
def mulVecHom (B : Matrix (Fin 2) (Fin 2) ℤ) : Lattice →+ Lattice where
  toFun v := Lattice.vec.symm (B.mulVec (Lattice.vec v))
  map_zero' := by rw [map_zero, Matrix.mulVec_zero, map_zero]
  map_add' v w := by rw [map_add, Matrix.mulVec_add, map_add]

theorem vec_mulVecHom (B : Matrix (Fin 2) (Fin 2) ℤ) (v : Lattice) :
    Lattice.vec (mulVecHom B v) = B.mulVec (Lattice.vec v) := rfl

theorem mulVecHom_one (v : Lattice) : mulVecHom 1 v = v :=
  Lattice.vec.injective (by rw [vec_mulVecHom, Matrix.one_mulVec])

theorem mulVecHom_mul (B C : Matrix (Fin 2) (Fin 2) ℤ) (v : Lattice) :
    mulVecHom (B * C) v = mulVecHom B (mulVecHom C v) :=
  Lattice.vec.injective (by rw [vec_mulVecHom, vec_mulVecHom, vec_mulVecHom, Matrix.mulVec_mulVec])

/-- The action of the infinite cyclic group on the lattice by the powers of the monodromy. -/
def rep : Multiplicative ℤ →* Module.End ℤ Lattice where
  toFun n := (mulVecHom ((monodromy ^ n.toAdd : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
    Matrix (Fin 2) (Fin 2) ℤ)).toIntLinearMap
  map_one' := by
    ext v
    change mulVecHom ((monodromy ^ (0 : ℤ) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
      Matrix (Fin 2) (Fin 2) ℤ) v = v
    rw [zpow_zero, Units.val_one, mulVecHom_one]
  map_mul' m n := by
    ext v
    change mulVecHom ((monodromy ^ (m.toAdd + n.toAdd) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
      Matrix (Fin 2) (Fin 2) ℤ) v =
        mulVecHom ((monodromy ^ m.toAdd : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
          Matrix (Fin 2) (Fin 2) ℤ) (mulVecHom ((monodromy ^ n.toAdd :
            (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) v)
    rw [zpow_add, Units.val_mul, mulVecHom_mul]

noncomputable instance : _root_.Module ℤ[T;T⁻¹] Lattice :=
  Module.compHom Lattice (AddMonoidAlgebra.lift ℤ (Module.End ℤ Lattice) ℤ rep).toRingHom

/-- The monomial `T ^ n` acts on the lattice as the `n`-th power of the monodromy. -/
theorem T_smul (n : ℤ) (v : Lattice) :
    (T n : ℤ[T;T⁻¹]) • v =
      mulVecHom ((monodromy ^ n : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) v := by
  change (AddMonoidAlgebra.lift ℤ (Module.End ℤ Lattice) ℤ rep)
    (AddMonoidAlgebra.single n 1) v = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- On the lattice, `T - 1` acts surjectively: its matrix `!![-1, -1; 1, 0]` has determinant
`1`. -/
theorem surjective_T_smul_sub :
    Function.Surjective fun x : Lattice => (T 1 : ℤ[T;T⁻¹]) • x - x := by
  intro v
  refine ⟨mulVecHom !![0, 1; -1, -1] v, ?_⟩
  change (T 1 : ℤ[T;T⁻¹]) • mulVecHom !![0, 1; -1, -1] v - mulVecHom !![0, 1; -1, -1] v = v
  rw [T_smul, zpow_one, ← mulVecHom_mul]
  apply Lattice.vec.injective
  rw [map_sub, vec_mulVecHom, vec_mulVecHom]
  funext i
  fin_cases i <;>
    simp [monodromy, dotProduct, Fin.sum_univ_two]

/-- The semidirect product `ℤ² ⋊ ℤ` in which `n : ℤ` acts on the lattice as the `n`-th power of
the monodromy: the group of deck transformations of the universal covering of the torus bundle
with this monodromy. -/
abbrev DeckGroup : Type :=
  Multiplicative Lattice ⋊[monomialAut Lattice] Multiplicative ℤ

/-- The lattice `ℤ²` is the commutator subgroup of the group `ℤ² ⋊ ℤ`. -/
theorem ker_rightHom_deckGroup :
    (rightHom : DeckGroup →* Multiplicative ℤ).ker = commutator DeckGroup :=
  ker_rightHom_monomialAut Lattice surjective_T_smul_sub

/-! ### The torus bundle -/

/-- The real matrix of the `n`-th power of the monodromy. -/
def realMonodromy (n : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Int.castRingHom ℝ).mapMatrix
    ((monodromy ^ n : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ)

/-- The real matrix of the `0`-th power of the monodromy is the identity. -/
theorem realMonodromy_zero : realMonodromy 0 = 1 := by
  rw [realMonodromy, zpow_zero, Units.val_one, map_one]

/-- The real matrices of the powers of the monodromy multiply as the powers do. -/
theorem realMonodromy_add (m n : ℤ) :
    realMonodromy (m + n) = realMonodromy m * realMonodromy n := by
  rw [realMonodromy, zpow_add, Units.val_mul, map_mul, realMonodromy, realMonodromy]

/-- The real vector with the components of a vector of the lattice. -/
def castVec : Lattice →+ (Fin 2 → ℝ) where
  toFun v i := (Lattice.vec v i : ℝ)
  map_zero' := by
    funext i
    simp
  map_add' v w := by
    funext i
    simp

theorem castVec_apply (v : Lattice) (i : Fin 2) : castVec v i = (Lattice.vec v i : ℝ) := rfl

/-- On the vectors of the lattice, the real matrix of the `n`-th power of the monodromy acts as
`T ^ n`. -/
theorem realMonodromy_mulVec_castVec (n : ℤ) (v : Lattice) :
    (realMonodromy n).mulVec (castVec v) = castVec ((T n : ℤ[T;T⁻¹]) • v) := by
  rw [T_smul]
  funext i
  rw [castVec_apply, vec_mulVecHom]
  exact (RingHom.map_mulVec (Int.castRingHom ℝ) _ _ i).symm

/-- The action of the group `ℤ² ⋊ ℤ` on `ℝ² × ℝ`: the element with components `a` in the lattice
and `n : ℤ` sends `(x, s)` to `(A ^ n * x + a, s + n)`. -/
noncomputable instance : MulAction DeckGroup ((Fin 2 → ℝ) × ℝ) where
  smul γ p := ((realMonodromy γ.right.toAdd).mulVec p.1 + castVec γ.left.toAdd,
    p.2 + (γ.right.toAdd : ℝ))
  one_smul p := by
    change ((realMonodromy 0).mulVec p.1 + castVec 0, p.2 + ((0 : ℤ) : ℝ)) = p
    rw [realMonodromy_zero, Matrix.one_mulVec, map_zero, add_zero, Int.cast_zero, add_zero]
  mul_smul γ δ p := by
    change ((realMonodromy (γ.right.toAdd + δ.right.toAdd)).mulVec p.1 +
        castVec (γ.left.toAdd + (T γ.right.toAdd : ℤ[T;T⁻¹]) • δ.left.toAdd),
        p.2 + ((γ.right.toAdd + δ.right.toAdd : ℤ) : ℝ)) =
      ((realMonodromy γ.right.toAdd).mulVec
        ((realMonodromy δ.right.toAdd).mulVec p.1 + castVec δ.left.toAdd) +
          castVec γ.left.toAdd, p.2 + (δ.right.toAdd : ℝ) + (γ.right.toAdd : ℝ))
    rw [realMonodromy_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, map_add,
      realMonodromy_mulVec_castVec, Int.cast_add]
    congr 1
    · abel
    · ring

/-- The formula for the action of the group `ℤ² ⋊ ℤ` on `ℝ² × ℝ`. -/
theorem smul_def (γ : DeckGroup) (p : (Fin 2 → ℝ) × ℝ) :
    γ • p = ((realMonodromy γ.right.toAdd).mulVec p.1 + castVec γ.left.toAdd,
      p.2 + (γ.right.toAdd : ℝ)) := rfl

/-- The torus bundle over the circle with monodromy `A`: the quotient of `ℝ² × ℝ` by the action
of the group `ℤ² ⋊ ℤ`. -/
noncomputable def Space : Type := MulAction.orbitRel.Quotient DeckGroup ((Fin 2 → ℝ) × ℝ)

instance : TopologicalSpace Space :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient DeckGroup ((Fin 2 → ℝ) × ℝ)))

/-- The projection of `ℝ² × ℝ` onto the torus bundle. -/
noncomputable def proj : (Fin 2 → ℝ) × ℝ → Space :=
  Quotient.mk (MulAction.orbitRel DeckGroup ((Fin 2 → ℝ) × ℝ))

/-- Two real numbers at distance less than `1 / 2` from a third one do not differ by a nonzero
integer. -/
theorem eq_zero_of_dist_lt {a b c : ℝ} (n : ℤ) (h1 : dist a c < 1 / 2)
    (h2 : dist b c < 1 / 2) (h : b = a + n) : n = 0 := by
  rw [Real.dist_eq, abs_lt] at h1 h2
  have h3 : |(n : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have h4 : |n| < 1 := by exact_mod_cast h3
  exact Int.abs_lt_one_iff.mp h4

/-- The projection of `ℝ² × ℝ` onto the torus bundle is a covering map, the quotient by a free
and properly discontinuous action of the group `ℤ² ⋊ ℤ`. -/
theorem isQuotientCoveringMap_proj : IsQuotientCoveringMap proj DeckGroup where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul γ := by
    simp only [smul_def]
    exact ((Continuous.matrix_mulVec continuous_const continuous_fst).add continuous_const).prodMk
      (continuous_snd.add continuous_const)
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint e := by
    refine ⟨Metric.ball e (1 / 2), Metric.ball_mem_nhds e (by norm_num), ?_⟩
    rintro γ ⟨q, ⟨p, hp, rfl⟩, hq⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp hq
    have hn : γ.right.toAdd = 0 := eq_zero_of_dist_lt _ hp.2 hq.2 rfl
    have ha : γ.left.toAdd = 0 := by
      apply Lattice.vec.injective
      funext i
      have h1 := (dist_pi_lt_iff (by norm_num)).1 hp.1 i
      have h2 := (dist_pi_lt_iff (by norm_num)).1 hq.1 i
      refine eq_zero_of_dist_lt _ h1 h2 ?_
      change ((realMonodromy γ.right.toAdd).mulVec p.1 + castVec γ.left.toAdd) i = _
      rw [hn, realMonodromy_zero, Matrix.one_mulVec]
      rfl
    ext
    · exact ha
    · exact hn

instance : PathConnectedSpace Space :=
  isQuotientCoveringMap_proj.surjective.pathConnectedSpace isQuotientCoveringMap_proj.continuous

/-- The fundamental group of the torus bundle is the group `ℤ² ⋊ ℤ`: the space `ℝ² × ℝ` is
simply connected, so that it is the universal covering of the torus bundle. -/
noncomputable def fundamentalGroupEquiv : FundamentalGroup Space (proj 0) ≃* DeckGroup :=
  (isQuotientCoveringMap_proj.fundamentalGroupEquiv ⟨0, rfl⟩).trans (MulEquiv.inv' DeckGroup).symm

/-- The first homology of the torus bundle is infinite cyclic: its fundamental group has a
surjective homomorphism onto `ℤ` whose kernel is the commutator subgroup. -/
theorem exists_surjective_ker_eq_commutator :
    ∃ φ : FundamentalGroup Space (proj 0) →* Multiplicative ℤ,
      Function.Surjective φ ∧ φ.ker = commutator (FundamentalGroup Space (proj 0)) := by
  refine ⟨(rightHom : DeckGroup →* Multiplicative ℤ).comp fundamentalGroupEquiv.toMonoidHom,
    rightHom_surjective.comp fundamentalGroupEquiv.surjective, ?_⟩
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, ker_rightHom_deckGroup,
    commutator_def, commutator_def, ← Subgroup.map_top_of_surjective
      fundamentalGroupEquiv.toMonoidHom fundamentalGroupEquiv.surjective,
    ← Subgroup.map_commutator]
  constructor
  · rintro ⟨h, hh, he⟩
    rwa [← fundamentalGroupEquiv.injective he]
  · exact fun hg => ⟨g, hg, rfl⟩

end TorusBundle

end Alexander
