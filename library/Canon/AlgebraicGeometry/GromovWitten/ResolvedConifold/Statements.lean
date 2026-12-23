import Canon.AlgebraicGeometry.GromovWitten.ResolvedConifold
import Canon.AlgebraicGeometry.GromovWitten.ToricInvariant
import Canon.AlgebraicGeometry.GromovWitten.GopakumarVafa
import Canon.AlgebraicGeometry.GromovWitten.MultipleCover
import Canon.AlgebraicGeometry.GromovWitten.StableMap
import Canon.AlgebraicGeometry.GromovWitten.TautologicalPullback
import Canon.AlgebraicGeometry.Moduli.HodgeIntegral
import Canon.ChernSimons.ThreeSphere
import Canon.ChernSimons.UnitaryMatrixModel
import Canon.ClassicalLanglands.CoherentCohomology
import Canon.StatementNotions.TautologicalZeroSection
import Canon.StatementNotions.VirtualClass
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Topology.KrullDimension

/-!
# The resolved conifold and large `N` duality on the three-sphere

Multiple covers of the zero section, the Gopakumar–Vafa invariants that they define, and the
comparison of the free energies with the 't Hooft expansion of `U(N)` Chern–Simons theory.
-/

open scoped Real AlgebraicGeometry
open Filter Asymptotics AlgebraicGeometry CategoryTheory StatementNotions.GromovWitten

noncomputable section

namespace GromovWitten

/-- **The multiple-cover formula.** The Gromov–Witten invariants `N_{g,d}` of the resolved conifold
are `1 / d³` in genus zero and `|B_{2g}| d^(2g-3) / (2g (2g-2)!)` in genus `g ≥ 1`. For `Re t > 0`
their generating series `F_g(t) = ∑ d, N_{g,d} e^{-dt}` are polylogarithms
`Li_s(z) = ∑_{d ≥ 1} z^d / d^s` at `z = e^{-t}`, with `s = 3 - 2g`, and
`F₁(t) = -(1/12) log (1 - e^{-t})`.

The number `N_{g,d}` is the degree of the Euler class of `R¹π_* f^* (O(-1) ⊕ O(-1))` capped with the
virtual fundamental class of Behrend and Fantechi, in the localised equivariant homology of the
space of stable maps `f` of genus `g` and degree `d` to the line
(`GromovWitten.FixedMaps.conifoldInvariant_eq_degree_cap`). Torus localisation gives this number for
every lift of the torus action (`GromovWitten.FixedMaps.virtualIntegral_eq_integral`). The direct
image is a bundle over this space, and for every algebraic family of stable maps the elements of
`R¹π_* f^* O(-1)` are continuous sections of it
(`GromovWitten.FixedMaps.StableMap.ObstructionBundle.continuous_ofClasses`).

A map to the resolved conifold from a connected reduced proper curve, such as a stable map, factors
through the zero section if it has positive degree over the line; a lift of a stable map `φ` to the
line is a pair of sections of `φ^* O(-1)`, and so zero. For a family of stable maps of genus `g` and
degree `d` to the line `π_* f^* O(-1)` is zero and `R¹π_* f^* O(-1)` is locally free of rank
`g + d - 1`. Twice this rank is the dimension `2g - 2 + 2d` of the virtual class, so the integral of
the Euler class is a number: it does not change with the weights of the torus.

Catalogue: qt-thm-w-multiple-cover-formula-for-the-resolved-conifold

First proved or stated (we believe): Aspinwall, Morrison (1991), Topological field theory and rational curves (genus 0; also Manin, Voisin); Graber, Pandharipande (1997), Localization of virtual classes (genus 1); Faber, Pandharipande (1998), Hodge integrals and Gromov-Witten theory (genus at least 2).
See more: faber-pandharipande-hodge-integrals-gromov p.3
Convention: the integral over the virtual class is taken as its evaluation by virtual torus localisation, for every lift of the torus action; a sheaf on the moduli stack is given by modules over the bases A of families of stable maps. -/
theorem multipleCoverFormula_resolvedConifold :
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
        -(1 / 12 : ℂ) * Complex.log (1 - Complex.exp (-t)) :=
  sorry

/-- The Gromov–Witten invariants `N_{g,d}` of the resolved conifold have a family of
Gopakumar–Vafa invariants `n^h_e`, unique for `e ≥ 1`; it is `n^0_1 = 1` and zero at every other
pair `(h, e)`. Here `N_{g,d}` is the degree of the Euler class of `R¹π_* f^* (O(-1) ⊕ O(-1))` capped
with the virtual fundamental class, in the localised equivariant homology of the space of stable
maps `f` of genus `g` and degree `d` to the line
(`GromovWitten.FixedMaps.conifoldInvariant_eq_degree_cap`). This is the class of Behrend and
Fantechi, built from the perfect obstruction theory of the maps
(`GromovWitten.FixedMaps.IsVirtualFundamentalClass`): every stable map lies in an open set that
consists of the zeros of a section of a bundle of obstructions, and there the class is the image of
the cycle of the normal cone. The direct image is an orbibundle over the space of stable maps
(`GromovWitten.FixedMaps.isComplexOrbibundle_conifoldObstruction`), and for every algebraic family
of them the elements of `R¹π_* f^* O(-1)` are continuous sections of it
(`GromovWitten.FixedMaps.StableMap.ObstructionBundle.continuous_ofClasses`).

Equivalently `∑ g, N_{g,d} λ^(2g-2) = (1/d) (2 sin (dλ/2))⁻²` for every `d ≥ 1`. In the
multiple-cover formula only finitely many genera `h` meet each power of `λ`. For a stable map of
degree `d > 0` to the line the pull back of `O(-1) ⊕ O(-1)` has no sections, and for a family of
such maps its first direct image is locally free of rank `2g - 2 + 2d`. It commutes with base
change, as a sheaf on the moduli stack does
(`StatementNotions.GromovWitten.IsStableFamily.isIso_derivedBaseChangeMap`,
`StatementNotions.GromovWitten.IsStableFamily.nonempty_baseChange_equiv`).

Catalogue: qt-thm-w-gopakumarvafa-invariants-of-the-resolved-conifol

First proved or stated (we believe): Gopakumar, Vafa (1998), M-theory and topological strings I, II (physics derivation); Faber, Pandharipande (1998), Hodge integrals and Gromov-Witten theory (proof).
See more: faber-pandharipande-hodge-integrals-gromov p.3
Convention: the integral over the virtual class is taken as its evaluation by virtual torus localisation; a sheaf on the moduli stack is given by modules over the algebras A that are bases of families of stable maps. -/
theorem gopakumarVafa_resolvedConifold :
    (∀ (C : Scheme.{0}) (φ : C ⟶ (projectiveLine ℂ).left) (g d : ℕ), IsStableMap φ g d → 0 < d →
      ∀ v : Fin 2 → Γ(pullbackTautologicalLine φ, ⊤), v = 0) ∧
    (∀ (A : Type) [CommRing A] [Algebra ℂ A] (C : Scheme.{0}) (q : C ⟶ Spec (CommRingCat.of A))
      (f : C ⟶ (projectiveLine ℂ).left) (g d : ℕ)
      [HasDerivedCategory.{1} C.Modules] [HasDerivedCategory.{1} (ModuleCat.{0} A)],
      IsStableFamily q f g d → 0 < d →
      Module.Finite A
        (Fin 2 → Scheme.Modules.cohomologyModule q (pullbackTautologicalLine f) 1) ∧
      Module.Projective A
        (Fin 2 → Scheme.Modules.cohomologyModule q (pullbackTautologicalLine f) 1) ∧
      ∀ p : PrimeSpectrum A, (Module.rankAtStalk
        (Fin 2 → Scheme.Modules.cohomologyModule q (pullbackTautologicalLine f) 1) p : ℤ) =
          2 * g - 2 + 2 * d) ∧
    (∀ g d : ℕ, 0 < d →
      resolvedConifold.gwInvariant g (conifoldClass d) = conifoldInvariant g d) ∧
    (∀ (d : ℕ) (m : ℤ), {h : ℕ | ∃ k ∈ d.divisors,
      (twoSinHalf k ^ (2 * (h : ℤ) - 2)).coeff m ≠ 0}.Finite) ∧
    (∃ n, IsGopakumarVafaFamily conifoldInvariant n ∧
      ∀ n', IsGopakumarVafaFamily conifoldInvariant n' → ∀ h e : ℕ, 0 < e → n' h e = n h e) ∧
    (∀ n, IsGopakumarVafaFamily conifoldInvariant n →
      n 0 1 = 1 ∧ ∀ h e : ℕ, 0 < e → (h, e) ≠ (0, 1) → n h e = 0) ∧
    ∀ d : ℕ, 0 < d → genusSeries (fun g => conifoldInvariant g d) =
      HahnSeries.C (1 / (d : ℚ)) * twoSinHalf d ^ (-2 : ℤ) :=
  sorry

/-- **Large `N` duality for `U(N)` on the three-sphere.** Let `N_{g,d}` be the Gromov–Witten
invariants of the resolved conifold and `F_g(t) = ∑ d, N_{g,d} e^{-dt}`, with the constant term
`(-1)^g ∫ λ_{g-1}³` over `M̄_g` for `g ≥ 2`. At `gₛ = t / N` the logarithm of the Chern–Simons
partition function has the expansion
`gₛ⁻² (-F₀ + cubic) + F₁ + linear + c log gₛ + ∑_{2 ≤ g ≤ G} (-1)^(g-1) gₛ^(2g-2) F_g + O(gₛ^(2G))`.
The partition function is positive, and at the coupling of level `k` its continuation is that of
level `k` times a phase that depends on the rank alone.  The curves counted lie on the zero
section: a map of positive degree from a curve to the line has no non-zero lift to the threefold
(`StatementNotions.GromovWitten.comp_zeroSection`).

The number `N_{g,d}` is the degree of the Euler class of `R¹π_* f^*(O(-1) ⊕ O(-1))` capped with the
virtual fundamental class of Behrend and Fantechi, in the localised equivariant homology of the
space of stable maps `f` of genus `g` and degree `d` to the line
(`GromovWitten.FixedMaps.gwInvariant_eq_degree_cap`).

The constant term in genus `g ≥ 2` is the invariant of degree zero
(`GromovWitten.gwInvariant_resolvedConifold_zero`).  Its Hodge integral is the integral over the
space of stable curves (`GromovWitten.hodgeIntegral_eq_integral`), which the recursions of Witten,
Kontsevich and Mumford compute (`GromovWitten.hasHodgeNumbers`).

Catalogue: qt-thm-w-large-n-duality-for-the-genus-coefficients-of-u

First proved or stated (we believe): Gopakumar, Vafa (1998), On the gauge theory/geometry correspondence [proposal and comparison]; Faber, Pandharipande (1998), Hodge integrals and Gromov-Witten theory [Theorems 3 and 4, geometric side].
See more: gopakumar-vafa-gauge-theory-geometry p.8
Convention: U(N) and log Z at real gₛ = t/N, where the page has SU(N), Z = e^(-F), imaginary coupling; the virtual integral of e(R¹π_* f^*N) is taken as its evaluation by torus localisation, asserted rational; ∫ λ_(g-1)³ over M̄_g itself, which Mumford's formula and Witten–Kontsevich numbers compute. -/
theorem largeNDuality_threeSphere :
    (∀ (C : Scheme.{0}) (φ : C ⟶ (projectiveLine ℂ).left) (η : (projectiveLine ℂ).left)
      [IsProper (φ ≫ (projectiveLine ℂ).hom)] [IsReduced C] [ConnectedSpace C],
      topologicalKrullDim C ≤ 1 → IsGenericPoint η Set.univ → 0 < φ.finrank η →
      ∀ v : Fin 2 → Γ(pullbackTautologicalLine φ, ⊤), v = 0) ∧
    (∀ (N : ℕ) (gs : ℝ), 1 ≤ N → 0 < gs → 0 < ChernSimons.unitaryThreeSpherePartition N gs) ∧
    (∀ N : ℕ, 1 ≤ N → ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ k : ℕ,
      ChernSimons.unitaryThreeSphereContinuation N (2 * π * Complex.I / (k + N)) =
        u * (ChernSimons.unitaryPartitionFunctionS3 N k : ℂ)) ∧
    ∃ (GW : ℕ → ℕ → ℚ) (F : ℕ → ℝ → ℝ),
      (∀ g d : ℕ, 0 < d → resolvedConifold.gwInvariant g (conifoldClass d) =
        algebraMap ℚ (FractionRing (MvPolynomial (Fin 2) ℚ)) (GW g d)) ∧
      (∀ (g : ℕ) (t : ℝ), 0 < t →
        Summable (fun d : ℕ => (GW g (d + 1) : ℝ) * Real.exp (-(d + 1) * t)) ∧
        F g t = (if 2 ≤ g then (-1 : ℝ) ^ g *
            ((hodgeIntegral (R := ℚ) g 0 (MvPolynomial.X (g - 1) ^ 3) : ℚ) : ℝ) else 0) +
          ∑' d : ℕ, (GW g (d + 1) : ℝ) * Real.exp (-(d + 1) * t)) ∧
      ∃ a₀ a₁ a₂ a₃ b₀ b₁ c : ℝ, ∀ t : ℝ, 0 < t → ∀ G : ℕ, 2 ≤ G →
        (fun N : ℕ =>
          Real.log (ChernSimons.unitaryThreeSpherePartition N (t / N)) -
            ((t / N) ^ (-2 : ℤ) * (-F 0 t + a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3) +
              F 1 t + b₀ + b₁ * t + c * Real.log (t / N) +
              ∑ g ∈ Finset.Icc 2 G, (-1 : ℝ) ^ (g - 1) * (t / N) ^ (2 * g - 2) * F g t))
          =O[atTop] fun N : ℕ => (t / N) ^ (2 * G) :=
  sorry

end GromovWitten
