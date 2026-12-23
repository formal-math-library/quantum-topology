import Canon.Lemmas.ComplementaryLemmas.KoszulDuality.DualQuasiIso
import Canon.Lemmas.ComplementaryLemmas.KoszulDuality.RestrictQuasiIso

/-!
# The fibre functor respects quasi-isomorphisms

The functor from DG modules on a derived zero locus to DG modules over a symmetric algebra, that is
the restriction to a point followed by Koszul duality, takes quasi-isomorphisms between bounded
below modules to quasi-isomorphisms.
-/

universe u v w w'

open TensorProduct AlgebraicGeometry.QuasiSmooth

namespace ComplementaryLemmas.KoszulDuality

variable {k : Type u} [CommRing k] {σ τ : Type v} [Fintype σ] [Fintype τ]
  {f : τ → MvPolynomial σ k} (P : RelativePointRestriction f) {M : Type w} [AddCommGroup M]
  [Module k M] [Module (MvPolynomial σ k) M] [IsScalarTower k (MvPolynomial σ k) M]
  {A : KoszulModule (Fintype.linearCombination (MvPolynomial σ k) f) M}

/-- The restriction to a point of a bounded below module is bounded below. -/
theorem isBoundedBelow_restrict {n₀ : ℤ} (hA : ∀ n < n₀, A.grade n = ⊥) :
    (A.restrict P).IsBoundedBelow := by
  refine ⟨n₀, fun n hn => Submodule.span_eq_bot.2 ?_⟩
  rintro _ ⟨p, s, m, -, hm, rfl⟩
  rw [hA _ (by lia)] at hm
  rw [(Submodule.mem_bot _).1 hm, tmul_zero]

variable {M' : Type w'} [AddCommGroup M'] [Module k M'] [Module (MvPolynomial σ k) M']
  [IsScalarTower k (MvPolynomial σ k) M']
  {A' : KoszulModule (Fintype.linearCombination (MvPolynomial σ k) f) M'}

/-- **The fibre functor takes quasi-isomorphisms between bounded below modules to
quasi-isomorphisms.** -/
theorem isQuasiIso_koszulFiberMap (φ : A.Hom A') {n₀ : ℤ} (hA : ∀ n < n₀, A.grade n = ⊥)
    (hA' : ∀ n < n₀, A'.grade n = ⊥) (h : IsQuasiIso A.d A'.d φ.toLinearMap) :
    IsQuasiIso (P.koszulFiber A).d (P.koszulFiber A').d (P.koszulFiberMap φ).toLinearMap :=
  isQuasiIso_koszulDualMap _ _ (isBoundedBelow_restrict P hA) (isBoundedBelow_restrict P hA')
    (isQuasiIso_restrictMap P φ h)

end ComplementaryLemmas.KoszulDuality
