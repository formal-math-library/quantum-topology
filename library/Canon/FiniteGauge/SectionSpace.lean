/-
The hermitian space of the invariant sections of a hermitian line bundle over the principal
bundles on a closed manifold: the quantum Hilbert space of finite gauge theory.
-/
import Canon.Bordism.Basic
import Canon.FiniteGauge.InvariantSection
import Canon.Lemmas.FiniteGauge.BaseChange
import Canon.Lemmas.FiniteGauge.BundleLineFunctor
import Canon.Lemmas.FiniteGauge.Sections

/-!
# The quantum Hilbert space of a closed manifold in finite gauge theory

Let `Γ` be a finite group and `Y` a closed oriented manifold.  The principal `Γ`-bundles over
`Y` form a groupoid with finitely many isomorphism classes, and every bundle has finitely many
automorphisms.  A twisting of the gauge theory, a cocycle of `Γ` of degree `d + 1`, gives a
hermitian line bundle over this groupoid: a functor `F` to the hermitian lines and their
unitary isomorphisms.  The quantum Hilbert space of `Y` is the space of the invariant sections
of `F` with the inner product

`(v, v') = ∑ (v Q, v' Q) / #Aut Q`,

the sum over the isomorphism classes of bundles: the space `L²` of the sections of the line
bundle that `F` induces on the set of the classes, for the measure that gives the class of `Q`
the mass `1 / #Aut Q`.  A section vanishes at the bundles with an automorphism that acts on
the line by a scalar other than `1`.

## Main definitions

* `FiniteGauge.sectionCore Y F`: the hermitian form on the invariant sections.
* `FiniteGauge.invariantSectionSpace Y F`: the hermitian space of the invariant sections of a
  hermitian line bundle `F`.
* `FiniteGauge.quantumHilbertSpace α hα Y`: the quantum Hilbert space of `Y` in the theory
  twisted by the cocycle `α`.
-/

universe v w

open CategoryTheory ComplexConjugate

noncomputable section

namespace FiniteGauge

open BordismB

variable {Γ : Type v} [Group Γ] [Finite Γ] {d : ℕ} (Y : ClosedOrientedManifold d)
  (F : PrincipalBundleB Γ Y.carrier ⥤ HermitianSpace.{w})

/-- The principal bundles with finite group over a closed manifold have finitely many
isomorphism classes. -/
theorem finite_isoClass_closedOrientedManifold :
    Finite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier))) :=
  PrincipalBundleB.finite_isoClass_of_compactSpace Γ d Y.carrier

/-- A principal bundle with finite group over a closed manifold has a positive finite number of
automorphisms. -/
theorem natCard_aut_pos (Q : PrincipalBundleB Γ Y.carrier) : 0 < Nat.card (Aut Q) := by
  have : Finite (ConnectedComponents Y.carrier) :=
    ChartedSpace.finite_connectedComponents (EuclideanSpace ℝ (Fin d)) Y.carrier
  have := PrincipalBundleB.finite_aut Q
  exact Nat.card_pos

variable {Y F}

omit [Finite Γ] in
/-- **A section is determined by its values at one bundle of every class**: an invariant
section that vanishes at the chosen bundle of every isomorphism class is zero. -/
theorem eq_zero_of_forall_out_eq_zero
    {s : ModuleCat.sectionsSubmodule (F ⋙ forget₂ HermitianSpace (ModuleCat ℂ))}
    (h : ∀ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)),
      (s.1 c.out : F.obj c.out) = 0) : s = 0 := by
  refine Subtype.ext (funext fun Q => ?_)
  obtain ⟨e⟩ : IsIsomorphic (Quotient.mk (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) Q).out
      Q := Quotient.mk_out (s := isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) Q
  have h₁ := (ModuleCat.mem_sectionsSubmodule_iff
    (F ⋙ forget₂ HermitianSpace (ModuleCat ℂ)) s.1).mp s.2 e.hom
  rw [← h₁, h _]
  exact map_zero _

/-- The term of a vector in the hermitian form is a real number. -/
private theorem inv_mul_inner_self {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (n : ℕ)
    (x : V) : (n : ℂ)⁻¹ * inner ℂ x x = (((n : ℝ)⁻¹ * ‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

variable (Y F)

/-- The hermitian form on the invariant sections of a hermitian line bundle `F` over the
principal `Γ`-bundles on the closed manifold `Y`, for a finite group `Γ`:
`(v, v') = ∑ (v Q, v' Q) / #Aut Q`, the sum over the isomorphism classes of bundles, `Q` being
the chosen bundle of the class.  It is conjugate linear in `v`, linear in `v'`, and positive
definite. -/
@[instance_reducible]
def sectionCore : InnerProductSpace.Core ℂ
    (ModuleCat.sectionsSubmodule (F ⋙ forget₂ HermitianSpace (ModuleCat ℂ))) where
  inner s s' :=
    ∑ᶠ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)),
      (Nat.card (Aut c.out) : ℂ)⁻¹ * @inner ℂ (F.obj c.out) _ (s.1 c.out) (s'.1 c.out)
  conj_inner_symm s s' := by
    have := finite_isoClass_closedOrientedManifold (Γ := Γ) Y
    have := Fintype.ofFinite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)))
    simp only [finsum_eq_sum_of_fintype, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, map_inv₀, map_natCast, inner_conj_symm]
  re_inner_nonneg s := by
    have := finite_isoClass_closedOrientedManifold (Γ := Γ) Y
    have := Fintype.ofFinite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)))
    simp only [finsum_eq_sum_of_fintype, map_sum, inv_mul_inner_self]
    refine Finset.sum_nonneg fun c _ => ?_
    rw [RCLike.re_to_complex, Complex.ofReal_re]
    positivity
  add_left s t s' := by
    have := finite_isoClass_closedOrientedManifold (Γ := Γ) Y
    have := Fintype.ofFinite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)))
    simp only [finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_add, ← inner_add_left]
    rfl
  smul_left s s' r := by
    have := finite_isoClass_closedOrientedManifold (Γ := Γ) Y
    have := Fintype.ofFinite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)))
    simp only [finsum_eq_sum_of_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_left_comm, ← inner_smul_left]
    rfl
  definite s hs := by
    have := finite_isoClass_closedOrientedManifold (Γ := Γ) Y
    have := Fintype.ofFinite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)))
    refine eq_zero_of_forall_out_eq_zero fun c => ?_
    have hre := congrArg Complex.re hs
    simp only [finsum_eq_sum_of_fintype, Complex.re_sum, inv_mul_inner_self, Complex.ofReal_re,
      Complex.zero_re] at hre
    have hc := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => by positivity).1 hre c
      (Finset.mem_univ c)
    have hN := natCard_aut_pos Y c.out
    have hN' : ((Nat.card (Aut c.out) : ℝ))⁻¹ ≠ 0 := by positivity
    simpa [hN'] using hc

/-- The hermitian vector space of the invariant sections of a hermitian line bundle `F` over
the groupoid of the principal `Γ`-bundles on the closed manifold `Y`
(`FiniteGauge.IsInvariantSection`), with the inner product of `FiniteGauge.sectionCore`. -/
def invariantSectionSpace
    [∀ Q : PrincipalBundleB Γ Y.carrier, Fact (Module.finrank ℂ (F.obj Q) = 1)] :
    HermitianSpace :=
  @HermitianSpace.mk (ModuleCat.sectionsSubmodule (F ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    (sectionCore Y F).toNormedAddCommGroup (InnerProductSpace.ofCore (sectionCore Y F).toCore)

/-- An element of the quantum Hilbert space is a family of vectors of the lines, one for every
principal bundle. -/
instance invariantSectionSpace.instCoeFun
    [∀ Q : PrincipalBundleB Γ Y.carrier, Fact (Module.finrank ℂ (F.obj Q) = 1)] :
    CoeFun (invariantSectionSpace Y F) fun _ => ∀ Q : PrincipalBundleB Γ Y.carrier, F.obj Q :=
  ⟨fun s => Subtype.val
    (p := fun t => t ∈ ModuleCat.sectionsSubmodule (F ⋙ forget₂ HermitianSpace (ModuleCat ℂ))) s⟩

/-- The **quantum Hilbert space** `E(Y) = L²(C̄_Y, L̄_Y)` of a closed oriented manifold `Y` of
dimension `d` in the theory with finite gauge group `Γ` twisted by a `(d + 1)`-cocycle `α` of
`Γ` with values in the circle group.  The twisting gives the hermitian line bundle
`Q ↦ L_Q` (`FiniteGauge.bundleLineFunctor`) over the groupoid of the principal `Γ`-bundles on
`Y`.  A vector `v` chooses `v Q` in `L_Q` for every bundle `Q`, compatibly with all morphisms of
bundles, and the inner product of `v` and `v'` is the sum, over the isomorphism classes of
bundles, of `(v Q, v' Q) / #Aut Q` for a bundle `Q` of the class.  The line bundle may be
degenerate: a vector vanishes at a bundle with an automorphism that moves its line.

See more: freed-quinn-finite-gauge-group p.11
Convention: the twisting class is represented by a group cocycle, so `BΓ` is the nerve of `Γ` and a classifying map of a bundle is a choice of a point in every fibre; the inner product is conjugate linear in the first argument and is written on one chosen bundle of every class, which does not affect the value. -/
abbrev quantumHilbertSpace (α : (Fin (d + 1) → Γ) → Circle)
    (hα : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut Circle) α)
    (Y : ClosedOrientedManifold d) : HermitianSpace :=
  invariantSectionSpace Y (bundleLineFunctor α hα Y)

end FiniteGauge
