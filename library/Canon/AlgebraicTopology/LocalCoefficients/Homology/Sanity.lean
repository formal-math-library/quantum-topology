/-
Tests for the homology with local coefficients.
-/
import Canon.AlgebraicTopology.LocalCoefficients.Homology
import Canon.TwistedAlexander.Basic
import Canon.Lemmas.TwistedAlexander.Orbits
import Canon.Lemmas.TwistedAlexander.CoveringInduced
import Canon.Lemmas.TwistedAlexander.FirstHomologyTrivial
import Canon.Lemmas.TwistedAlexander.SimplyConnected
import Canon.Lemmas.TwistedAlexander.Circle
import Canon.Lemmas.TwistedAlexander.CoveringChains
import Canon.Lemmas.TwistedAlexander.LiftedAspherical
import Canon.Lemmas.TwistedAlexander.LiftedFunctoriality
import Canon.Lemmas.TwistedAlexander.HomotopyInvariance
import Canon.Lemmas.TwistedAlexander.Coefficients
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

/-!
# Tests for the homology with local coefficients

Throughout, `X` is a space with base point `x₀`, `π = π₁(X, x₀)` and `A` is a representation of
`π` over a commutative ring `k`.

* The definition in the form of the source: for a universal covering `E → X`, the quotient of a
  simply connected space by a group `G` of deck transformations, `H_n(X; A)` is the homology of
  the coinvariants of `G` on `A ⊗ S_*(E)`, with `S_*(E)` the singular chains of the space `E`.
* The examples of the source.  Trivial coefficients on a path connected space give the singular
  homology with coefficients in the module.  For a covering `Y → X` the module induced from a
  module of `π₁(Y)` gives the homology of `Y`; induced from the trivial module it gives the
  singular homology of the covering space, and that of the universal cover when `Y` is simply
  connected.  On the circle, coefficients `k` on which the positive loop acts as a unit `a` give
  `H_0 = k/(a - 1)`: for the sign action on `ℤ` this is `ℤ/2`, and not the `ℤ` of the trivial
  action; `H_1` vanishes for the sign action and is `V` for the trivial action on `V`.
* Values.  On a simply connected space the coefficients are a plain module and the homology is
  the singular one; for the sphere `S^d`, `d ≥ 2`, it is the module in degree `d` and zero in
  the degrees other than `0` and `d`.  In the degrees `0` and `1` the homology of a space is the
  homology of its fundamental group, and in all degrees when the space is covered by a
  contractible space; in degree `2` this fails for the sphere `S^2`.  The first homology with
  trivial coefficients is the abelianised fundamental group tensored with the module.
* Invariance: the groups do not depend on the base point, are carried along by homeomorphisms
  and homotopy equivalences, and isomorphic coefficients give isomorphic homology.
* The twisted Alexander modules of Friedl and Vidussi are homology groups with local
  coefficients.
-/

namespace AlgebraicTopology

universe u

open CategoryTheory

section General

variable {k : Type u} [CommRing k] {X : Type u} [TopologicalSpace X]

/-- **The definition in the form of the source.**  Let `p : E → X` be a universal covering in the
form of a quotient covering map for the action of a group `G` on a simply connected space `E`,
and `e₀ : E`.  The group `G` is the fundamental group of `X` at `p e₀`: `deckEquiv hq e₀` sends
`g` to the class of the image of a path from `g • e₀` to `e₀`.  For a representation `A` of the
fundamental group, `H_n(X; A)` is the homology of the complex of the coinvariants of `G` on
`A ⊗ S_*(E)`, where `S_*(E)` is the singular chain complex of the space `E`, on which `G` acts
through its action on `E`: the complex `S_*(X̃) ⊗_{kπ} A` of the source. -/
theorem nonempty_equivariantHomology_iso_localCoefficientHomology {E G : Type u}
    [TopologicalSpace E] [Group G] [MulAction G E] [ContinuousConstSMul G E]
    [SimplyConnectedSpace E] {p : E → X} (hq : IsQuotientCoveringMap p G) (e₀ : E)
    (A : Rep.{u} k (FundamentalGroup X (p e₀))) (n : ℕ) :
    Nonempty ((Rep.twistedChains (Rep.res (deckEquiv hq e₀).toMonoidHom A)
        (singularAction G E)).homology n ≅ localCoefficientHomology k X (p e₀) A n) :=
  ⟨coveringTwistedHomologyIso k hq e₀ A n⟩

/-- **Trivial coefficients give ordinary homology.**  For a path connected space `X` and a module
`V` with the trivial action of the fundamental group, `H_n(X; V)` is the singular homology of
`X` with coefficients in `V`. -/
theorem nonempty_localCoefficientHomology_trivial_iso_singularHomology (x₀ : X)
    [PathConnectedSpace X] (V : Type u) [AddCommGroup V] [Module k V] (n : ℕ) :
    Nonempty (localCoefficientHomology k X x₀ (Rep.trivial k (FundamentalGroup X x₀) V) n ≅
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).obj (TopCat.of X)) :=
  ⟨trivialTwistedHomologyIso x₀ k V n⟩

/-- For a path connected space and trivial coefficients in a module `V`, the homology of degree
zero is `V`. -/
theorem nonempty_localCoefficientHomology_trivial_zero_iso (x₀ : X) [PathConnectedSpace X]
    (V : Type u) [AddCommGroup V] [Module k V] :
    Nonempty (localCoefficientHomology k X x₀ (Rep.trivial k (FundamentalGroup X x₀) V) 0 ≅
      ModuleCat.of k V) :=
  haveI : PathConnectedSpace (TopCat.of X) := inferInstanceAs (PathConnectedSpace X)
  ⟨trivialTwistedHomologyIso x₀ k V 0 ≪≫
    asIso ((TopCat.of X).singularHomology₀ε (ModuleCat.of k V))⟩

/-- **Induced coefficients give the homology of a covering space.**  For a covering map
`q : Y → X` and a representation `W` of the fundamental group of `Y`, the homology of `X` with
coefficients in the induced module `k[π₁(X)] ⊗_{k[π₁(Y)]} W` is the homology of `Y` with
coefficients in `W`. -/
theorem nonempty_localCoefficientHomology_ind_iso {Y : Type u} [TopologicalSpace Y] {q : Y → X}
    (cov : IsCoveringMap q) (y : Y) (W : Rep.{u} k (FundamentalGroup Y y)) (n : ℕ) :
    Nonempty (localCoefficientHomology k X (q y)
        (Rep.ind (FundamentalGroup.map (⟨q, cov.continuous⟩ : C(Y, X)) y) W) n ≅
      localCoefficientHomology k Y y W n) :=
  ⟨coveringIndTwistedHomologyIso cov y k W n⟩

/-- **The homology of a covering space.**  For a covering map `q : Y → X` with `Y` path
connected and a module `V`, the homology of `X` with coefficients in the module
`k[π₁(X)] ⊗_{k[π₁(Y)]} V` induced from the trivial module `V` of the fundamental group of `Y`,
for `V = k` the module on the cosets of the subgroup `π₁(Y)`, is the singular homology of the
covering space `Y` with coefficients in `V`. -/
theorem nonempty_localCoefficientHomology_ind_trivial_iso_singularHomology {Y : Type u}
    [TopologicalSpace Y] [PathConnectedSpace Y] {q : Y → X} (cov : IsCoveringMap q) (y : Y)
    (V : Type u) [AddCommGroup V] [Module k V] (n : ℕ) :
    Nonempty (localCoefficientHomology k X (q y)
        (Rep.ind (FundamentalGroup.map (⟨q, cov.continuous⟩ : C(Y, X)) y)
          (Rep.trivial k (FundamentalGroup Y y) V)) n ≅
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).obj (TopCat.of Y)) :=
  ⟨coveringIndTrivialHomologyIso cov y k V n⟩

/-- **A simply connected space.**  The fundamental group is trivial, a representation is a
plain module, and `H_n(X; A)` is the singular homology of `X` with coefficients in that
module. -/
theorem nonempty_localCoefficientHomology_iso_singularHomology_of_simplyConnected (x₀ : X)
    [SimplyConnectedSpace X] (A : Rep.{u} k (FundamentalGroup X x₀)) (n : ℕ) :
    Nonempty (localCoefficientHomology k X x₀ A n ≅
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k A.V)).obj
        (TopCat.of X)) :=
  ⟨twistedHomologyIsoSingularHomology x₀ k A n⟩

/-- **The degrees zero and one.**  For `i ≤ 1` the homology `H_i(X; A)` is the homology
`H_i(π; A)` of the fundamental group. -/
theorem nonempty_groupHomology_iso_localCoefficientHomology (x₀ : X)
    (A : Rep.{u} k (FundamentalGroup X x₀)) (i : ℕ) (hi : i ≤ 1) :
    Nonempty (groupHomology A i ≅ localCoefficientHomology k X x₀ A i) :=
  ⟨groupHomologyIsoUniversalCoverHomology k A i hi⟩

/-- The homology of degree zero is the module of coinvariants `A_π`. -/
theorem nonempty_localCoefficientHomology_zero_iso_coinvariants (x₀ : X)
    (A : Rep.{u} k (FundamentalGroup X x₀)) :
    Nonempty (localCoefficientHomology k X x₀ A 0 ≅
      (Rep.coinvariantsFunctor k (FundamentalGroup X x₀)).obj A) :=
  ⟨(groupHomologyIsoUniversalCoverHomology k A 0 zero_le_one).symm ≪≫ groupHomology.H0Iso A⟩

/-- **The first homology with trivial coefficients.**  When every element of the fundamental
group acts as the identity on `A`, the group `H_1(X; A)` is the abelianised fundamental group
tensored with `A`. -/
theorem nonempty_localCoefficientHomology_one_addEquiv_of_isTrivial (x₀ : X)
    (A : Rep.{u} k (FundamentalGroup X x₀)) [A.IsTrivial] :
    Nonempty (localCoefficientHomology k X x₀ A 1 ≃+
      TensorProduct ℤ (Additive (Abelianization (FundamentalGroup X x₀))) A.V) :=
  ⟨twistedHomologyOneAddEquivOfIsTrivial x₀ k A⟩

/-- **Aspherical spaces.**  When `X` is covered by a contractible space, `H_i(X; A)` is the
homology `H_i(π; A)` of the fundamental group in every degree. -/
theorem nonempty_groupHomology_iso_localCoefficientHomology_of_contractibleSpace {E : Type u}
    [TopologicalSpace E] [ContractibleSpace E] {p : E → X} (cov : IsCoveringMap p) (e₀ : E)
    (A : Rep.{u} k (FundamentalGroup X (p e₀))) (i : ℕ) :
    Nonempty (groupHomology A i ≅ localCoefficientHomology k X (p e₀) A i) :=
  ⟨groupHomologyIsoUniversalCoverHomologyOfContractible cov e₀ rfl k A i⟩

/-- **Independence of the base point.**  For a path `γ` from `x₀` to `x₁`, the homology at `x₀`
with coefficients in `A`, pulled back along the isomorphism of the fundamental groups that `γ`
induces, is the homology at `x₁` with coefficients in `A`. -/
theorem nonempty_localCoefficientHomology_iso_of_path {x₀ x₁ : X} (γ : Path x₀ x₁)
    (A : Rep.{u} k (FundamentalGroup X x₁)) (n : ℕ) :
    Nonempty (localCoefficientHomology k X x₀
        (Rep.res (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom A) n ≅
      localCoefficientHomology k X x₁ A n) :=
  ⟨basePointTwistedHomologyIso k γ A n⟩

/-- **Homeomorphisms.**  For a homeomorphism `h : X ≃ₜ Y` the homology of `X` with coefficients
in the pull-back of `A` is the homology of `Y` with coefficients in `A`. -/
theorem nonempty_localCoefficientHomology_iso_of_homeomorph {Y : Type u} [TopologicalSpace Y]
    (h : X ≃ₜ Y) (x₀ : X) (A : Rep.{u} k (FundamentalGroup Y (h x₀))) (n : ℕ) :
    Nonempty (localCoefficientHomology k X x₀
        (Rep.res (FundamentalGroup.map (h : C(X, Y)) x₀) A) n ≅
      localCoefficientHomology k Y (h x₀) A n) :=
  ⟨homeomorphTwistedHomologyIso k h x₀ A n⟩

/-- **Homotopy invariance.**  For a homotopy equivalence `e` from `X` to `Y` the homology of `X`
with coefficients in the pull-back of `A` is the homology of `Y` with coefficients in `A`. -/
theorem nonempty_localCoefficientHomology_iso_of_homotopyEquiv {Y : Type u}
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (x₀ : X)
    (A : Rep.{u} k (FundamentalGroup Y (e.toFun x₀))) (n : ℕ) :
    Nonempty (localCoefficientHomology k X x₀ (Rep.res (FundamentalGroup.map e.toFun x₀) A) n ≅
      localCoefficientHomology k Y (e.toFun x₀) A n) :=
  ⟨homotopyEquivTwistedHomologyIso k e x₀ A n⟩

/-- **Isomorphic coefficients.**  Isomorphic representations of the fundamental group give
isomorphic homology. -/
theorem nonempty_localCoefficientHomology_iso_of_iso (x₀ : X)
    {A B : Rep.{u} k (FundamentalGroup X x₀)} (f : A ≅ B) (n : ℕ) :
    Nonempty (localCoefficientHomology k X x₀ A n ≅ localCoefficientHomology k X x₀ B n) :=
  ⟨Rep.coinvariantsTensorHomologyMapIso (universalCoverChains k X x₀) f n⟩

end General

section Equivariant

/-- **The equivariant form.**  Let `p : E → X` be a quotient covering map for the action of a
group `G` on a simply connected space `E`.  The homology of the coinvariants of `G` on
`A ⊗ S_*(E)`, for a representation `A` of the fundamental group of `X` on which `G` acts through
its isomorphism with that group, is `H_n(X; A)`: any universal covering of `X` computes it. -/
theorem nonempty_equivariantHomology_iso {k E G X : Type} [CommRing k] [TopologicalSpace E]
    [TopologicalSpace X] [Group G] [MulAction G E] [ContinuousConstSMul G E]
    [SimplyConnectedSpace E] {p : E → X} (hq : IsQuotientCoveringMap p G) (e₀ : E)
    (A : Rep.{0} k (FundamentalGroup X (p e₀))) (n : ℕ) :
    Nonempty ((Rep.twistedChains (Rep.res (deckEquiv hq e₀).toMonoidHom A)
        (singularAction G E)).homology n ≅
      localCoefficientHomology k X (p e₀) A n) :=
  ⟨coveringTwistedHomologyIso k hq e₀ A n⟩

end Equivariant

section Sphere

variable {k : Type} [CommRing k] {d : ℕ}

/-- **The spheres.**  For `d ≥ 2` the homology of degree `d` of the sphere `S^d` is the module of
the coefficients. -/
theorem nonempty_localCoefficientHomology_sphere_linearEquiv (hd : 2 ≤ d)
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (A : Rep.{0} k (FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) x₀)) :
    Nonempty (localCoefficientHomology k (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
      x₀ A d ≃ₗ[k] A.V) :=
  nonempty_twistedHomology_sphere_linearEquiv k hd x₀ A

/-- For `d ≥ 2` the homology of the sphere `S^d` vanishes in the degrees other than `0` and
`d`. -/
theorem subsingleton_localCoefficientHomology_sphere (hd : 2 ≤ d) {n : ℕ} (hn : n ≠ 0)
    (hnd : n ≠ d) (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (A : Rep.{0} k (FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) x₀)) :
    Subsingleton (localCoefficientHomology k
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) x₀ A n) :=
  subsingleton_twistedHomology_sphere k hd hn hnd x₀ A

/-- **The space, not its group.**  The homology of degree two of the sphere `S^2` with
coefficients `ℤ` is `ℤ`, while the fundamental group of the sphere is trivial and has no
homology in degree two: the comparison with the homology of the fundamental group stops at
degree one. -/
theorem not_nonempty_groupHomology_iso_localCoefficientHomology_sphere_two
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ Nonempty (groupHomology
        (Rep.trivial ℤ (FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀) ℤ)
          2 ≅
      localCoefficientHomology ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀
        (Rep.trivial ℤ _ ℤ) 2) := by
  rintro ⟨f⟩
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  obtain ⟨e⟩ := nonempty_localCoefficientHomology_sphere_linearEquiv (k := ℤ) (d := 2) le_rfl x₀
    (Rep.trivial ℤ _ ℤ)
  have h0 : Subsingleton (groupHomology
      (Rep.trivial ℤ (FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀) ℤ)
        2) :=
    ModuleCat.subsingleton_of_isZero (isZero_groupHomology_succ_of_subsingleton _ 1)
  have h1 : Subsingleton ℤ := (f.toLinearEquiv.trans e).symm.toEquiv.subsingleton
  exact absurd (Subsingleton.elim (0 : ℤ) 1) (by norm_num)

end Sphere

section Circle

variable {k : Type} [CommRing k] (z : Circle)

/-- **The circle, degree zero.**  When the coefficients are `k` and the class of the positive
loop acts as multiplication by the unit `a`, the homology of degree zero of the circle is
`k / (a - 1)`. -/
theorem nonempty_quotient_linearEquiv_localCoefficientHomology_circle_zero (a : kˣ) :
    Nonempty ((k ⧸ Ideal.span {(a : k) - 1}) ≃ₗ[k]
      localCoefficientHomology k Circle z (Rep.of (Circle.unitRep z a)) 0) :=
  ⟨quotientSpanEquivCircleTwistedHomologyZero z (Rep.of (Circle.unitRep z a))
    (LinearEquiv.refl k k) a
    (fun x => Circle.unitRep_apply z a (Circle.fundamentalGroupEquiv_positiveGenerator z) x)⟩

/-- **The sign action on the circle.**  For the coefficients `ℤ` on which the positive loop acts
as `-1`, the homology of degree zero of the circle is `ℤ/2`. -/
theorem nonempty_zmod_two_linearEquiv_localCoefficientHomology_circle_sign :
    Nonempty ((ℤ ⧸ Ideal.span {(2 : ℤ)}) ≃ₗ[ℤ]
      localCoefficientHomology ℤ Circle z (Rep.of (Circle.unitRep z (-1 : ℤˣ))) 0) := by
  obtain ⟨e⟩ := nonempty_quotient_linearEquiv_localCoefficientHomology_circle_zero z (-1 : ℤˣ)
  have h : Ideal.span {(((-1 : ℤˣ) : ℤ)) - 1} = Ideal.span {(2 : ℤ)} := by
    rw [← Ideal.span_singleton_neg]
    norm_num
  exact ⟨(Submodule.quotEquivOfEq _ _ h.symm).trans e⟩

/-- **The twist is seen.**  The homology of degree zero of the circle for the sign action on `ℤ`
is not `ℤ`, the value for the trivial action. -/
theorem not_nonempty_localCoefficientHomology_circle_sign_linearEquiv_int :
    ¬ Nonempty (localCoefficientHomology ℤ Circle z (Rep.of (Circle.unitRep z (-1 : ℤˣ))) 0
      ≃ₗ[ℤ] ℤ) := by
  rintro ⟨f⟩
  obtain ⟨e⟩ := nonempty_zmod_two_linearEquiv_localCoefficientHomology_circle_sign z
  have h2 : (2 : ℤ) • (Submodule.Quotient.mk (1 : ℤ) : ℤ ⧸ Ideal.span {(2 : ℤ)}) = 0 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton.mpr ⟨1, by norm_num⟩
  have h3 := congrArg (e.trans f) h2
  rw [map_smul, map_zero, smul_eq_mul, mul_eq_zero] at h3
  have h4 : (Submodule.Quotient.mk (1 : ℤ) : ℤ ⧸ Ideal.span {(2 : ℤ)}) = 0 :=
    (e.trans f).injective ((h3.resolve_left (by norm_num)).trans (map_zero _).symm)
  rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at h4
  omega

/-- For the sign action on `ℤ` the first homology of the circle vanishes. -/
theorem subsingleton_localCoefficientHomology_circle_sign_one :
    Subsingleton (localCoefficientHomology ℤ Circle z (Rep.of (Circle.unitRep z (-1 : ℤˣ))) 1) :=
  subsingleton_circleTwistedHomology_one z (Rep.of (Circle.unitRep z (-1 : ℤˣ))) (fun x hx => by
    have h : ((-1 : ℤˣ) : ℤ) * (x : ℤ) = x :=
      (Circle.unitRep_apply z (-1 : ℤˣ) (Circle.fundamentalGroupEquiv_positiveGenerator z)
        x).symm.trans hx
    rw [Units.val_neg, Units.val_one, neg_one_mul] at h
    exact (self_eq_neg.mp h.symm : (x : ℤ) = 0))

/-- **The circle with trivial coefficients.**  The first homology of the circle with
coefficients in a module `V` with the trivial action is `V`. -/
theorem nonempty_localCoefficientHomology_circle_trivial_one_addEquiv (V : Type)
    [AddCommGroup V] [Module k V] :
    Nonempty (localCoefficientHomology k Circle z
      (Rep.trivial k (FundamentalGroup Circle z) V) 1 ≃+ V) :=
  ⟨circleTwistedHomologyOneAddEquivOfTrivial z k V⟩

/-- The homology of the circle vanishes in the degrees `n ≥ 2`, for all coefficients: its
universal cover is the line. -/
theorem subsingleton_localCoefficientHomology_circle_of_two_le
    (A : Rep.{0} k (FundamentalGroup Circle z)) (n : ℕ) (hn : 2 ≤ n) :
    Subsingleton (localCoefficientHomology k Circle z A n) :=
  subsingleton_circleTwistedHomology_of_two_le z A n hn

end Circle

section TwistedAlexander

open scoped LaurentPolynomial

/-- **Twisted Alexander modules.**  The `i`-th twisted Alexander module of a space `N` for a class
`φ : π₁(N) → ℤ` and a representation `α` on a module `V` over `R` is the homology of `N` with
local coefficients in `V[t^{±1}]`, over the ring `R[t^{±1}]`. -/
theorem twistedAlexander_module_eq_localCoefficientHomology {N : Type} [TopologicalSpace N]
    {x₀ : N} {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ)
    (α : Representation R (FundamentalGroup N x₀) V) (i : ℕ) :
    TwistedAlexanderB.module φ α i =
      localCoefficientHomology R[T;T⁻¹] N x₀ (Rep.of (TwistedAlexanderB.coefficientRep φ α)) i :=
  rfl

end TwistedAlexander

end AlgebraicTopology
