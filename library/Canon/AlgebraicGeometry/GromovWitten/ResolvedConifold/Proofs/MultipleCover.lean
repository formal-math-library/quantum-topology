/-
Proof of the multiple-cover formula for the resolved conifold.
-/
import Canon.AlgebraicGeometry.GromovWitten.ResolvedConifold.Statements
import Canon.Lemmas.GopakumarVafa.ConifoldFreeEnergy
import Canon.Lemmas.GromovWitten.Proofs.AnyLift
import Canon.Lemmas.GromovWitten.Proofs.HodgeValues
import Canon.Lemmas.StatementNotions.GromovWitten.ConifoldInvariant
import Canon.Lemmas.StatementNotions.GromovWitten.StableFamily
import Canon.Lemmas.StatementNotions.GromovWitten.ZeroSection

/-!
# The multiple-cover formula: proof

The invariants are the multiple-cover numbers by the gluing of two vertices, and the rest follows
from their generating functions.
-/

open scoped Real AlgebraicGeometry
open Filter Asymptotics AlgebraicGeometry CategoryTheory StatementNotions.GromovWitten

noncomputable section

namespace GromovWitten

/-- The multiple-cover formula, proved.

Route: the cited paper localises at a lift for which only graphs with one edge count, and sums over
the genera of the two ends by its values of the integrals of `ψ ^ (2 * g - 2) * λ_g` and by an
identity of Bernoulli numbers, here `signedSeries_conifoldNumber`.  These integrals alone are not
used: all the Hodge integrals are the numbers of the recursions of Witten, Kontsevich and Mumford
(`hasHodgeNumbers`).  The localised invariants are sums over all graphs
(`gwInvariant_eq_graphNumber`), the gluing of two topological vertices at the curve gives the
exponential of their series (`decompositionSum_eq_couplingExpansion`), and its logarithm is unique
(`conifoldInvariant_eq`, from `GopakumarVafa.gwInvariant_conifoldClass`).  The vanishing
of sections and the rank, which the paper takes for granted, are
`cohomology_pullbackTautologicalLine_family`: the constants and the functions vanishing on a general
fibre for one curve, and cohomology and base change for a family.  A map to the threefold is a map
to the line with two sections, so the vanishing puts it on the zero section (`comp_zeroSection`).
The paper takes it from geometry that every lift gives the same value.  Here the value is a
polynomial in the weights of the normal bundle; Mumford's formula for the Chern characters of the
Hodge bundle gives its derivatives at the lifts preserving the volume form, and by the topological
vertex these vanish for a large weight (`AnyLift.virtualIntegral_eq_conifoldInvariant`). -/
theorem multipleCoverFormula_resolvedConifold_proved :
    (∀ (C : Scheme.{0}) (ψ : C ⟶ (tautologicalSpace ℂ (Fin 2)).left) (η : (projectiveLine ℂ).left)
      [IsProper (ψ ≫ (tautologicalSpace ℂ (Fin 2)).hom ≫ (projectiveLine ℂ).hom)] [IsReduced C]
      [ConnectedSpace C], topologicalKrullDim C ≤ 1 → IsGenericPoint η Set.univ →
      0 < (ψ ≫ (tautologicalSpace ℂ (Fin 2)).hom).finrank η →
      ∃ φ : C ⟶ (projectiveLine ℂ).left, φ ≫ zeroSection ℂ (Fin 2) = ψ) ∧
    (∀ (C : Scheme.{0}) (φ : C ⟶ (projectiveLine ℂ).left) (g d : ℕ), IsStableMap φ g d → 0 < d →
      ∀ v : Fin 2 → Γ(pullbackTautologicalLine φ, ⊤), v = 0) ∧
    (∀ (A : Type) [CommRing A] [Algebra ℂ A] (C : Scheme.{0}) (q : C ⟶ Spec (CommRingCat.of A))
      (f : C ⟶ (projectiveLine ℂ).left) (g d : ℕ)
      [HasDerivedCategory.{1} C.Modules] [HasDerivedCategory.{1} (ModuleCat.{0} A)],
      IsStableFamily q f g d → 0 < d →
      (∀ z : Γ(pullbackTautologicalLine f, ⊤), z = 0) ∧
      Module.Finite A (Scheme.Modules.cohomologyModule q (pullbackTautologicalLine f) 1) ∧
      Module.Projective A (Scheme.Modules.cohomologyModule q (pullbackTautologicalLine f) 1) ∧
      ∀ p : PrimeSpectrum A, Module.rankAtStalk
        (Scheme.Modules.cohomologyModule q (pullbackTautologicalLine f) 1) p = g + d - 1) ∧
    (∀ (g d : ℕ) (t a b : ℂ), 0 < d → t ≠ 0 →
      virtualIntegral t g d a b = conifoldInvariant g d) ∧
    (∀ g d : ℕ, 0 < d →
      resolvedConifold.gwInvariant g (conifoldClass d) = conifoldInvariant g d) ∧
    (∀ d : ℕ, 0 < d → conifoldInvariant 0 d = 1 / (d : ℚ) ^ 3) ∧
    (∀ g d : ℕ, 0 < g → 0 < d →
      conifoldInvariant g d = |bernoulli (2 * g)| * (d : ℚ) ^ (2 * (g : ℤ) - 3) /
        (2 * g * (2 * g - 2).factorial : ℕ)) ∧
    ∀ t : ℂ, 0 < t.re →
      (∀ g, Summable fun d : ℕ => (conifoldInvariant g (d + 1) : ℂ) * Complex.exp (-(d + 1) * t)) ∧
      (∑' d : ℕ, (conifoldInvariant 0 (d + 1) : ℂ) * Complex.exp (-(d + 1) * t) =
        ∑' d : ℕ, Complex.exp (-t) ^ (d + 1) / ((d : ℂ) + 1) ^ (3 : ℤ)) ∧
      (∀ g : ℕ, 0 < g →
        ∑' d : ℕ, (conifoldInvariant g (d + 1) : ℂ) * Complex.exp (-(d + 1) * t) =
          ((|bernoulli (2 * g)| : ℚ) : ℂ) / (2 * g * (2 * g - 2).factorial : ℕ) *
            ∑' d : ℕ, Complex.exp (-t) ^ (d + 1) / ((d : ℂ) + 1) ^ (3 - 2 * (g : ℤ))) ∧
      ∑' d : ℕ, (conifoldInvariant 1 (d + 1) : ℂ) * Complex.exp (-(d + 1) * t) =
        -(1 / 12 : ℂ) * Complex.log (1 - Complex.exp (-t)) := by
  have hN (g d : ℕ) (hd : 0 < d) := conifoldInvariant_eq (hasHodgeNumbers g) hd
  refine ⟨fun C ψ η _ _ _ hC hη hd => ⟨_, comp_zeroSection ψ hC hη hd⟩,
    fun C φ g d h hd v => funext fun i => h.eq_zero hd (v i),
    fun A _ _ C q f g d _ _ h hd => h.cohomology hd,
    fun g d t a b hd ht => AnyLift.virtualIntegral_eq_conifoldInvariant g hd ht a b,
    fun g d hd => (ratCast_conifoldInvariant (hasHodgeNumbers g) hd).symm,
    fun d hd => (hN 0 d hd).trans (GopakumarVafa.conifoldNumber_zero d),
    fun g d hg hd => ?_, fun t ht =>
      ⟨fun g => (GopakumarVafa.hasSum_conifoldNumber hN g ht).summable, ?_,
        fun g hg => ?_, (GopakumarVafa.hasSum_conifoldNumber_one hN ht).tsum_eq⟩⟩
  · rw [hN g d hd, GopakumarVafa.conifoldNumber_of_pos hg.ne']
    push_cast
    rfl
  · rw [(GopakumarVafa.hasSum_conifoldNumber_zero hN ht).tsum_eq]
    refine tsum_congr fun d => ?_
    rw [← Complex.exp_nat_mul, zpow_ofNat]
    push_cast
    ring_nf
  · rw [(GopakumarVafa.hasSum_conifoldNumber_of_pos hN hg.ne' ht).tsum_eq]
    push_cast
    refine congrArg _ (tsum_congr fun d => ?_)
    rw [← Complex.exp_nat_mul, div_eq_mul_inv, ← zpow_neg, neg_sub]
    push_cast
    ring_nf

end GromovWitten
