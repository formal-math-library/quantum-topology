import Canon.RingTheory.HopfAlgebra.OppositeBorel
import Canon.RingTheory.HopfAlgebra.PointDerivation
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# A Borel subgroup with a maximal torus: positive roots and dominance

Let `G = Spec H` be an affine algebraic group over an algebraically closed field `k`. A
`HopfAlgebra.BorelTorus k H X` consists of a Borel subgroup `B`, a maximal torus `T = Spec k[X]`
in `B` and the unipotent radical `N` of `B`. The characters of `T` are the elements of the lattice
`X`, and its cocharacters are the homomorphisms `X →+ ℤ`, the pairing being evaluation.

For a connected reductive `G` this is the datum from which the positive roots, their sum `2ρ`, the
positive coroots, the dominant cocharacters and the dominance order are formed.

## Main definitions

* `HopfAlgebra.BorelTorus k H X`: the triple `(B, T, N)`.
* `HopfAlgebra.BorelTorus.roots`, `HopfAlgebra.BorelTorus.positiveRoots`: the roots of `T` in
  `Lie G` and in `Lie B`.
* `HopfAlgebra.BorelTorus.twoRho`: the sum of the positive roots.
* `HopfAlgebra.BorelTorus.IsCoroot`, `HopfAlgebra.BorelTorus.positiveCoroots`.
* `HopfAlgebra.BorelTorus.IsDominant`, `HopfAlgebra.BorelTorus.DominanceLE`.
-/

noncomputable section

open Coalgebra

universe u

namespace HopfAlgebra

/-- The group of `k`-points of `Spec H` that lie on the closed subscheme cut out by `J`, generated
as a subgroup; for a Hopf ideal `J` these points already form a subgroup. -/
def pointsOn (k : Type u) [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H] (J : Ideal H) :
    Subgroup (WithConv (H →ₐ[k] k))ˣ :=
  Subgroup.closure {g | ∀ a ∈ J, g.val.ofConv a = 0}

/-- A Borel subgroup `B`, a maximal torus `T ⊆ B` and the unipotent radical `N` of `B` in the
affine group scheme `G = Spec H` over the algebraically closed field `k`. `B` and `N` are
given by their ideals, and `T` by the surjection `H → k[X]` of Hopf algebras, so that `X` is the
lattice of characters of `T`. Here `B` is a maximal smooth connected solvable subgroup, `T` is
maximal among the tori of `G`, and `N` is the largest smooth connected normal subgroup of `B`
all of whose points are unipotent. For a connected reductive `G` the torus `T` is a complement of
`N` in `B`, so it maps isomorphically onto the abstract Cartan group `B / N`.

See more: zhu-intro-affine-grassmannians p.7, zhu-intro-affine-grassmannians p.23, clay-harmonic-analysis-trace-formula p.398
Convention: `G` is any affine group scheme, in place of a connected reductive one, and the abstract Cartan group `B / N` is embedded in `B` as a maximal torus; closed subgroups are Hopf ideals, a larger subgroup having a smaller ideal; solvability and unipotence are read on `k`-points, which suffices as `k` is algebraically closed and the subgroups are smooth; the torus carries an identification of its character lattice with `X`. -/
structure BorelTorus (k : Type u) [Field k] [IsAlgClosed k] (H : Type u) [CommRing H]
    [HopfAlgebra k H] (X : Type u) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] where
  /-- The ideal of the Borel subgroup `B`. -/
  borel : Ideal H
  /-- The torus `T = Spec k[X] → G`, on functions. -/
  torus : H →ₐc[k] AddMonoidAlgebra k X
  /-- The ideal of the unipotent radical `N` of `B`. -/
  radical : Ideal H
  /-- `T → G` is a closed immersion. -/
  torus_surjective : Function.Surjective torus
  /-- `T` lies in `B`. -/
  borel_le_ker_torus : borel ≤ RingHom.ker (torus : H →ₐ[k] AddMonoidAlgebra k X)
  /-- `B` is a maximal smooth connected solvable subgroup. -/
  isBorel : Minimal (fun J : Ideal H =>
    IsOppositeBorelPair.IsSmoothConnected k J ∧ Group.IsSolvable (pointsOn k J)) borel
  /-- `T` is a maximal torus of `G`. -/
  isMaximalTorus : Minimal (IsOppositeBorelPair.IsTorus k)
    (RingHom.ker (torus : H →ₐ[k] AddMonoidAlgebra k X))
  /-- `N` is the largest smooth connected normal subgroup of `B` with unipotent points. -/
  isUnipotentRadical : IsLeast {I : Ideal H | borel ≤ I ∧
    IsOppositeBorelPair.IsSmoothConnected k I ∧
    (∀ (R : Type u) [CommRing R] [Algebra k R] (g h : (WithConv (H →ₐ[k] R))ˣ),
      (∀ a ∈ borel, g.val.ofConv a = 0) → (∀ a ∈ I, h.val.ofConv a = 0) →
        ∀ a ∈ I, (g * h * g⁻¹).val.ofConv a = 0) ∧
    ∀ h : H →ₐ[k] k, (∀ a ∈ I, h a = 0) → IsUnipotentPoint k h} radical

namespace BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)

/-- The `k`-point of `T` given by a homomorphism `s : X → k^×`, as a point of `G`. -/
def torusPoint (s : Multiplicative X →* k) : H →ₐ[k] k :=
  (AddMonoidAlgebra.lift k k X s).comp (P.torus : H →ₐ[k] AddMonoidAlgebra k X)

/-- The subspace of `Lie G` on which `T` acts through the character `α`. -/
def weightSpace (α : X) : Submodule k (PointDerivation k H) :=
  ⨅ s : Multiplicative X →* k, LinearMap.ker
    (PointDerivation.adjoint (P.torusPoint s) - s (Multiplicative.ofAdd α) • LinearMap.id)

theorem mem_weightSpace {α : X} {ξ : PointDerivation k H} :
    ξ ∈ P.weightSpace α ↔ ∀ s : Multiplicative X →* k,
      PointDerivation.adjoint (P.torusPoint s) ξ = s (Multiplicative.ofAdd α) • ξ := by
  simp [weightSpace, sub_eq_zero]

/-- The Lie algebra of `B` inside `Lie G`: the point derivations that kill the ideal of `B`. -/
def borelLie : Submodule k (PointDerivation k H) :=
  ⨅ a ∈ P.borel, LinearMap.ker
    ((LinearMap.applyₗ a : (H →ₗ[k] k) →ₗ[k] k) ∘ₗ PointDerivation.toForm k H)

theorem mem_borelLie {ξ : PointDerivation k H} :
    ξ ∈ P.borelLie ↔ ∀ a ∈ P.borel, PointDerivation.toForm k H ξ a = 0 := by
  simp [borelLie]

/-- The roots of `(G, T)`: the non-zero characters of `T` that occur in `Lie G`.

See more: zhu-intro-affine-grassmannians p.7 -/
def roots : Set X :=
  {α | α ≠ 0 ∧ P.weightSpace α ≠ ⊥}

/-- The positive roots: the roots of `T` that occur in `Lie B`.

See more: zhu-intro-affine-grassmannians p.7 -/
def positiveRoots : Set X :=
  {α | α ≠ 0 ∧ P.weightSpace α ⊓ P.borelLie ≠ ⊥}

theorem positiveRoots_subset : P.positiveRoots ⊆ P.roots := fun _ ⟨h0, h⟩ =>
  ⟨h0, fun hb => h (by rw [hb, bot_inf_eq])⟩

/-- The sum `2ρ` of the positive roots.

See more: zhu-intro-affine-grassmannians p.8
Convention: the sum is a finite one when `H` is of finite type and `k` has characteristic zero, by `BorelTorus.finite_roots`; if there were infinitely many positive roots, which does not happen for a reductive group, the value would be `0` by the convention for `finsum`. -/
def twoRho : X :=
  ∑ᶠ α ∈ P.positiveRoots, α

/-- The cocharacter `l` of `T` as a cocharacter of `G`, on functions. -/
def cocharacterHom (l : X →+ ℤ) : H →ₐc[k] LaurentPolynomial k :=
  (AddMonoidAlgebra.mapDomainBialgHom k l).comp P.torus

/-- The linear form `∑ c_x e^x ↦ ∑ c_x l(x)` on `k[X]`. -/
def cocharacterForm (l : X →+ ℤ) : AddMonoidAlgebra k X →ₗ[k] k :=
  Finsupp.linearCombination k (fun x => (l x : k)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

omit [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] in
theorem cocharacterForm_single (l : X →+ ℤ) (x : X) (c : k) :
    cocharacterForm l (AddMonoidAlgebra.single x c) = c * (l x : k) := by
  simp [cocharacterForm]

omit [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] in
theorem cocharacterForm_mul (l : X →+ ℤ) (f g : AddMonoidAlgebra k X) :
    cocharacterForm l (f * g) = Coalgebra.counit f * cocharacterForm l g +
      cocharacterForm l f * Coalgebra.counit g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f f' h h' => simp only [add_mul, map_add, h, h']; ring
  | single x a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g g' h h' => simp only [mul_add, map_add, h, h']; ring
    | single y b =>
      rw [AddMonoidAlgebra.single_mul_single]
      simp only [cocharacterForm_single, AddMonoidAlgebra.counit_single,
        CommSemiring.counit_apply, map_add, Int.cast_add]
      ring

/-- The differential at `1` of the cocharacter `l`, a tangent vector of `G` at the unit. -/
def cocharacterDerivation (l : X →+ ℤ) : PointDerivation k H :=
  PointDerivation.mk (cocharacterForm l ∘ₗ (P.torus : H →ₐ[k] AddMonoidAlgebra k X).toLinearMap)
    fun a b => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, cocharacterForm_mul]
      simp

/-- The cocharacter `l` is the coroot of the root `α`: it pairs to `2` with `α`, and its
differential lies in the span of the brackets of the root spaces of `α` and `-α`.

See more: zhu-intro-affine-grassmannians p.7
Convention: coroots are defined only in characteristic zero, the setting in use, where a cocharacter is determined by its differential and the brackets of opposite root spaces span a line in `Lie T`, so this describes the coroot. -/
def IsCoroot [CharZero k] (α : X) (l : X →+ ℤ) : Prop :=
  α ∈ P.roots ∧ l α = 2 ∧ P.cocharacterDerivation l ∈
    Submodule.span k (Set.image2 (fun x y : PointDerivation k H => ⁅x, y⁆)
      (P.weightSpace α) (P.weightSpace (-α)))

/-- The coroots of the positive roots.

See more: zhu-intro-affine-grassmannians p.7 -/
def positiveCoroots [CharZero k] : Set (X →+ ℤ) :=
  {l | ∃ α ∈ P.positiveRoots, P.IsCoroot α l}

/-- A cocharacter is dominant if it is non-negative on every positive root.

See more: zhu-intro-affine-grassmannians p.7 -/
def IsDominant (l : X →+ ℤ) : Prop :=
  ∀ α ∈ P.positiveRoots, 0 ≤ l α

/-- The dominance order on cocharacters: `l ≤ m` if `m - l` is a sum of positive coroots.

See more: zhu-intro-affine-grassmannians p.8
Convention: non-negative integral combinations of simple coroots are the same as sums of positive coroots. -/
def DominanceLE [CharZero k] (l m : X →+ ℤ) : Prop :=
  m - l ∈ AddSubmonoid.closure P.positiveCoroots

section Finiteness

variable [CharZero k]

omit [IsAlgClosed k] [Module.Finite ℤ X] in
theorem eq_of_forall_character {x y : X} (h : ∀ s : Multiplicative X →* k,
    s (Multiplicative.ofAdd x) = s (Multiplicative.ofAdd y)) : x = y := by
  by_contra hne
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℤ (sub_ne_zero.mpr hne)
  let a : kˣ := Units.mk0 (2 : k) two_ne_zero
  have := h ((Units.coeHom k).comp ((zpowersHom kˣ a).comp φ.toAddMonoidHom.toMultiplicative))
  simp only [MonoidHom.comp_apply, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd,
    LinearMap.toAddMonoidHom_coe, zpowersHom_apply, Units.coeHom_apply,
    Units.val_zpow_eq_zpow_val, a, Units.val_mk0] at this
  have h2 : ((2 : ℚ) ^ (φ (x - y)) : ℚ) = 1 := by
    apply Rat.cast_injective (α := k)
    rw [Rat.cast_zpow, Rat.cast_one, map_sub, Rat.cast_ofNat, zpow_sub₀ two_ne_zero, this,
      div_self (zpow_ne_zero _ two_ne_zero)]
  exact hφ ((zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).mp h2)

theorem linearIndependent_weightVectors {S : Type u} (α : S → X) (hα : Function.Injective α)
    (v : S → PointDerivation k H) (hv : ∀ i, v i ∈ P.weightSpace (α i)) (hv0 : ∀ i, v i ≠ 0) :
    LinearIndependent k v := by
  rw [linearIndependent_iff']
  intro t c hc i hi
  by_contra hci
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k (hv0 i)
  let χ : S → (Multiplicative X →* k) →* k := fun j =>
    { toFun := fun s => s (Multiplicative.ofAdd (α j)), map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hχ : Function.Injective χ := fun j l h =>
    hα (eq_of_forall_character fun s => DFunLike.congr_fun h s)
  have hindep := (linearIndependent_monoidHom (Multiplicative X →* k) k).comp χ hχ
  refine mul_ne_zero hci hφ
    (linearIndependent_iff'.mp hindep t (fun j => c j * φ (v j)) ?_ i hi)
  funext s
  have := congrArg (φ ∘ₗ PointDerivation.adjoint (P.torusPoint s)) hc
  simp only [map_zero, map_sum, map_smul, LinearMap.comp_apply,
    fun j => P.mem_weightSpace.mp (hv j) s, smul_eq_mul] at this
  simpa [χ, mul_comm, mul_left_comm, Finset.sum_apply] using this

/-- An algebraic group of finite type has finitely many roots. -/
theorem finite_roots [Algebra.FiniteType k H] : P.roots.Finite := by
  choose v hv hv0 using fun α : P.roots => (Submodule.ne_bot_iff _).mp α.2.2
  exact Set.finite_coe_iff.mp
    (P.linearIndependent_weightVectors Subtype.val Subtype.val_injective v hv hv0).finite_of_isNoetherian

/-- An algebraic group of finite type has finitely many positive roots. -/
theorem finite_positiveRoots [Algebra.FiniteType k H] : P.positiveRoots.Finite :=
  P.finite_roots.subset P.positiveRoots_subset

end Finiteness

end BorelTorus

end HopfAlgebra
