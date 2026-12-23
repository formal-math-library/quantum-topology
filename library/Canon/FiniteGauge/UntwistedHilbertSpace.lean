/-
The quantum Hilbert space of a closed manifold in untwisted finite gauge theory.
-/
import Canon.FiniteGauge.IsoClassMeasure
import Canon.FiniteGauge.SectionSpace

/-!
# The quantum Hilbert space of untwisted finite gauge theory

For a finite group `Γ` and a closed manifold `Y`, the groupoid of the principal `Γ`-bundles over
`Y` has finitely many isomorphism classes, and the class of `P` carries the positive mass
`1 / #Aut P` (`FiniteGauge.isoClassMeasure`).  The untwisted theory gives `Y` the space `L²` of
the complex functions on the set of the classes for this measure.

## Main definitions

* `FiniteGauge.isoClassCore Γ Y`: the hermitian form `(f, g) ↦ ∑ conj (f c) * g c * μ c`.
* `FiniteGauge.untwistedHilbertSpace Γ Y`: the hermitian space of the functions on the classes.
-/

universe v

open CategoryTheory ComplexConjugate

noncomputable section

namespace FiniteGauge

open BordismB

variable (Γ : Type v) [Group Γ] [Finite Γ] {d : ℕ} (Y : ClosedOrientedManifold d)

/-- Over a closed manifold every class of bundles with finite group has positive measure. -/
theorem isoClassMeasure_pos (c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier))) :
    0 < isoClassMeasure c := by
  induction c using Quotient.ind with
  | _ P => exact one_div_pos.2 (Nat.cast_pos.2 (natCard_aut_pos Y P))

/-- The inner product of `L²` of the measure `FiniteGauge.isoClassMeasure` on the complex functions
on the isomorphism classes of principal bundles over a closed manifold. -/
@[instance_reducible]
def isoClassCore : InnerProductSpace.Core ℂ
    (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) → ℂ) where
  inner f g := ∑ᶠ c, (isoClassMeasure c : ℂ) * (conj (f c) * g c)
  conj_inner_symm f g := by
    have := finite_isoClass_closedOrientedManifold (Γ := Γ) Y
    have := Fintype.ofFinite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)))
    simp only [finsum_eq_sum_of_fintype, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, map_mul, Complex.conj_conj, map_ratCast, mul_comm (g c) (conj (f c)),
      mul_comm (conj (f c)) (g c)]
  re_inner_nonneg f := by
    have := finite_isoClass_closedOrientedManifold (Γ := Γ) Y
    have := Fintype.ofFinite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)))
    simp only [finsum_eq_sum_of_fintype, map_sum, RCLike.re_to_complex]
    refine Finset.sum_nonneg fun c _ => ?_
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_ratCast, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    exact mul_nonneg (Rat.cast_nonneg.2 (isoClassMeasure_pos Γ Y c).le) (Complex.normSq_nonneg _)
  add_left f f' g := by
    have := finite_isoClass_closedOrientedManifold (Γ := Γ) Y
    have := Fintype.ofFinite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)))
    simp only [finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib, Pi.add_apply, map_add]
    exact Finset.sum_congr rfl fun c _ => by ring
  smul_left f g r := by
    have := finite_isoClass_closedOrientedManifold (Γ := Γ) Y
    have := Fintype.ofFinite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)))
    simp only [finsum_eq_sum_of_fintype, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, map_mul]
    exact Finset.sum_congr rfl fun c _ => by ring
  definite f hf := by
    have := finite_isoClass_closedOrientedManifold (Γ := Γ) Y
    have := Fintype.ofFinite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)))
    funext c
    have hre := congrArg Complex.re hf
    simp only [finsum_eq_sum_of_fintype, Complex.re_sum, ← Complex.normSq_eq_conj_mul_self,
      ← Complex.ofReal_ratCast, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.zero_re] at hre
    have hc := (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
      mul_nonneg (Rat.cast_nonneg.2 (isoClassMeasure_pos Γ Y c).le) (Complex.normSq_nonneg _)).1
      hre c (Finset.mem_univ c)
    exact Complex.normSq_eq_zero.1
      ((mul_eq_zero.1 hc).resolve_left (Rat.cast_ne_zero.2 (isoClassMeasure_pos Γ Y c).ne'))

/-- The **quantum Hilbert space** `E(Y) = L²(C_Y)` of a closed oriented manifold `Y` in the
untwisted gauge theory with finite group `Γ`: the complex vector space of the functions `f` on the
set of the isomorphism classes of principal `Γ`-bundles over `Y`, with the inner product
`⟨f, g⟩ = ∑ conj (f [P]) * g [P] / #Aut P` over the classes `[P]`, that is, the inner product of
`L²` for the measure `FiniteGauge.isoClassMeasure`.

See more: freed-quinn-finite-gauge-group p.11
See more: freed-quinn-finite-gauge-group p.31
See more: freed-quinn-finite-gauge-group p.11
Convention: the inner product is conjugate linear in its first argument; there are finitely many classes, so every function is square summable and the space is finite dimensional, hence complete; the orientation of `Y` is not used. -/
def untwistedHilbertSpace : HermitianSpace :=
  @HermitianSpace.mk (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) → ℂ)
    (isoClassCore Γ Y).toNormedAddCommGroup (InnerProductSpace.ofCore (isoClassCore Γ Y).toCore)

end FiniteGauge
