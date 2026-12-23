/-
The Alexander module of a group with a surjection onto the integers, and the Alexander
polynomials of a space with infinite cyclic first homology.
-/
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Algebra.Category.ModuleCat.Basic
import Canon.RingTheory.ModuleOrder

/-!
# Alexander modules and Alexander polynomials

Let `G` be a group and `φ : G → ℤ` a surjective homomorphism (written multiplicatively:
`φ : G →* Multiplicative ℤ`).  The kernel of `φ` is normal, so `G` acts on its abelianisation by
conjugation, and the kernel itself acts trivially.  The action therefore descends to
`G ⧸ ker φ ≅ ℤ`, and makes the abelianised kernel a module over the ring `ℤ[T;T⁻¹]` of integral
Laurent polynomials: this is the *Alexander module* of `(G, φ)`.  For `G` the fundamental group of
a space it is the first homology of the infinite cyclic covering determined by `φ`, with `T`
acting as a generating deck transformation.

## Main definitions

* `Alexander.Module φ hφ`: the Alexander module of `(G, φ)`.
* `Alexander.IsAlexanderPolynomial C Δ`: the Laurent polynomial `Δ` is an Alexander polynomial
  of the space `C`; for the complement `C` of a knot in a homology `3`-sphere these are the
  Alexander polynomials of the knot.
-/

open LaurentPolynomial

namespace Alexander

variable {G : Type*} [Group G]

/-- Conjugation by the elements of `G` on the abelianisation of a normal subgroup `N`, written
additively: `g` sends the class of `k ∈ N` to the class of `g * k * g⁻¹`. -/
def conjAb (N : Subgroup G) [N.Normal] : G →* Module.End ℤ (Additive (Abelianization N)) where
  toFun g := (MonoidHom.toAdditive
    (Abelianization.map (MulAut.conjNormal g : MulAut N).toMonoidHom)).toIntLinearMap
  map_one' := by
    ext x
    induction x using Additive.rec with | ofMul x => ?_
    induction x using QuotientGroup.induction_on with | H x => ?_
    change Additive.ofMul (Abelianization.map _ (Abelianization.of x)) =
      Additive.ofMul (Abelianization.of x)
    rw [Abelianization.map_of]
    simp
  map_mul' g h := by
    ext x
    induction x using Additive.rec with | ofMul x => ?_
    induction x using QuotientGroup.induction_on with | H x => ?_
    change Additive.ofMul (Abelianization.map _ (Abelianization.of x)) =
      Additive.ofMul (Abelianization.map _ (Abelianization.map _ (Abelianization.of x)))
    rw [Abelianization.map_of, Abelianization.map_of, Abelianization.map_of]
    simp

/-- The elements of a normal subgroup act trivially, by conjugation, on its abelianisation. -/
theorem conjAb_of_mem (N : Subgroup G) [N.Normal] {k : G} (hk : k ∈ N) : conjAb N k = 1 := by
  ext x
  induction x using Additive.rec with | ofMul x => ?_
  induction x using QuotientGroup.induction_on with | H x => ?_
  change Additive.ofMul (Abelianization.map _ (Abelianization.of x)) =
    Additive.ofMul (Abelianization.of x)
  rw [Abelianization.map_of]
  congr 1
  have h : (MulAut.conjNormal k : MulAut N).toMonoidHom x = (⟨k, hk⟩ : N) * x * (⟨k, hk⟩ : N)⁻¹ := by
    ext
    simp [MulAut.conjNormal_apply]
  rw [h, map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]

/-- The action of the infinite cyclic group on the abelianised kernel of a surjection `φ` of `G`
onto it: `φ g` acts as conjugation by `g`. -/
noncomputable def deckAction (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) :
    Multiplicative ℤ →* Module.End ℤ (Additive (Abelianization φ.ker)) :=
  (QuotientGroup.lift φ.ker (conjAb φ.ker)
      fun _ hk => MonoidHom.mem_ker.mpr (conjAb_of_mem φ.ker hk)).comp
    (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.toMonoidHom

/-- The Alexander module of a group `G` with a surjective homomorphism `φ` onto the infinite
cyclic group: the abelianisation of the kernel of `φ`, written additively, as a module over the
integral Laurent polynomials, `T` acting as conjugation by any `g` with `φ g` the generator `1`.
For the group of a knot this is the commutator subgroup made abelian, the first homology of the
infinite cyclic covering of the knot complement.

See more: friedl-vidussi-survey-twisted-alexander p.14
Convention: `φ` is any surjection onto the integers, and the coefficients are the integers; the first homology of the infinite cyclic covering is taken in its group-theoretic form, the abelianised kernel of `φ`; `T` sends the class of `k` to the class of `g * k * g⁻¹`, for `φ g = 1`. -/
noncomputable def Module (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) :
    ModuleCat ℤ[T;T⁻¹] :=
  letI : _root_.Module ℤ[T;T⁻¹] (Additive (Abelianization φ.ker)) :=
    Module.compHom (Additive (Abelianization φ.ker))
      (AddMonoidAlgebra.lift ℤ (Module.End ℤ (Additive (Abelianization φ.ker))) ℤ
        (deckAction φ hφ)).toRingHom
  ModuleCat.of ℤ[T;T⁻¹] (Additive (Abelianization φ.ker))

/-- The Laurent polynomial `Δ` is an Alexander polynomial of the space `C`: the space `C` is
path connected, its fundamental group `π` (at some base point) has a surjective homomorphism `φ`
onto the infinite cyclic group whose kernel is the commutator subgroup (so the first homology of
`C` is infinite cyclic, and `φ` is one of its two identifications with `ℤ`), and `Δ` is an order
of the Alexander module of `(π, φ)`.  For the complement `C` of a knot in a homology `3`-sphere
these are the Alexander polynomials of the knot; no representative is singled out.

See more: fnop-foundations-four-manifolds p.127
Convention: defined for every path connected space with infinite cyclic first homology, a knot entering through its complement; the Alexander module is taken as the abelianised commutator subgroup, and both generators of the first homology are allowed. -/
def IsAlexanderPolynomial (C : Type*) [TopologicalSpace C] (Δ : ℤ[T;T⁻¹]) : Prop :=
  PathConnectedSpace C ∧
    ∃ (x : C) (φ : FundamentalGroup C x →* Multiplicative ℤ) (hφ : Function.Surjective φ),
      φ.ker = commutator (FundamentalGroup C x) ∧
        _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ

end Alexander
