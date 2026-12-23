import Canon.Topology.Homotopy.HCofibration
import Canon.AlgebraicTopology.Spectrum.Thom.LewisMay
import Canon.AlgebraicTopology.Spectrum.Sequential
import Canon.AlgebraicTopology.Spectrum.Symmetric.HomotopyGroups
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.Divisors

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial OnePoint PowerSeries Matrix

/-- `O(n)` acts on `Sⁿ = ℝⁿ ∪ {∞}` by `A • v = Av`, fixing `∞`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.1, prose (p. 300).
Catalogue: ht-def-string-bordism. -/
instance Matrix.orthogonalGroup.sphereAction (n : ℕ) :
    MulAction (Matrix.orthogonalGroup (Fin n) ℝ) (sphere n) where
  smul A := OnePoint.map (A.1 *ᵥ ·)
  one_smul p := by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe x => exact congrArg ((↑) : (Fin n → ℝ) → sphere n) (Matrix.one_mulVec x)
  mul_smul A B p := by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe x =>
      exact congrArg ((↑) : (Fin n → ℝ) → sphere n) (Matrix.mulVec_mulVec x A.1 B.1).symm

/-- A model of the group-level cover `O(n)⟨k⟩ → O(n)`: a topological group `G`, nondegenerately
based at `1` (so that its bar constructions have the homotopy type of the Borel constructions), a
continuous `ρ : G → O(n)`, `πⱼ(G, 1) = 0` for `j < k` (`π₀` included) and `ρ_*` bijective on `πⱼ`
for `j ≥ k`, so `BG → BO(n)` is the `k`-connected cover `BO(n)⟨k+1⟩`. For `n` in the stable range
(`n ≥ 7`, resp. `n ≥ 3`), `k = 7` gives `String(n)` and `k = 3` gives `Spin(n)`; for smaller `n`
the model is the connected cover `O(n)⟨k⟩`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.1, prose (p. 300).
Catalogue: ht-def-string-bordism. -/
structure OrthogonalCoverModel (n k : ℕ) where
  carrier : Type
  [group : Group carrier]
  [topologicalSpace : TopologicalSpace carrier]
  [isTopologicalGroup : IsTopologicalGroup carrier]
  isWellPointed : IsWellPointed (1 : carrier)
  toHom : carrier →* Matrix.orthogonalGroup (Fin n) ℝ
  continuous_toHom : Continuous toHom
  connected : ∀ j < k, ∀ δ : GenLoop (Fin j) carrier 1,
    δ.1.HomotopicRel (ContinuousMap.const _ 1) (Cube.boundary (Fin j))
  surj : ∀ j ≥ k, ∀ γ : GenLoop (Fin j) (Matrix.orthogonalGroup (Fin n) ℝ) 1,
    ∃ δ : GenLoop (Fin j) carrier 1, ((⟨toHom, continuous_toHom⟩ : C(carrier, _)).comp
      δ.1).HomotopicRel γ.1 (Cube.boundary (Fin j))
  inj : ∀ j ≥ k, ∀ δ δ' : GenLoop (Fin j) carrier 1,
    ((⟨toHom, continuous_toHom⟩ : C(carrier, _)).comp δ.1).HomotopicRel
      ((⟨toHom, continuous_toHom⟩ : C(carrier, _)).comp δ'.1) (Cube.boundary (Fin j)) →
    δ.1.HomotopicRel δ'.1 (Cube.boundary (Fin j))

attribute [instance] OrthogonalCoverModel.group OrthogonalCoverModel.topologicalSpace
  OrthogonalCoverModel.isTopologicalGroup

namespace OrthogonalCoverModel

variable {n k : ℕ} (G : OrthogonalCoverModel n k)

/-- `G` acts on `Sⁿ` through `ρ : G → O(n)`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.1, prose (p. 300).
Catalogue: ht-def-string-bordism. -/
instance sphereAction : MulAction G.carrier (sphere n) := MulAction.compHom _ G.toHom

/-- The Thom space of the universal bundle `EG ×_G ℝⁿ → BG`: the Borel construction `B(∗, G, Sⁿ)`
with the section `B(∗, G, ∞)` collapsed, based at the collapsed section.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.1, prose (p. 300).
Catalogue: ht-def-string-bordism. -/
def thomSpace : PointedTopCat.{0} :=
  (SimplicialObject.geometricRealization.obj
      (MulAction.barSimplicial G.carrier (sphere n))).collapse
    (Set.range (SimplicialObject.geometricRealization.map (MulAction.barSimplicialMap
      (MonoidHom.id G.carrier) continuous_id (.const PUnit.{1} (∞ : sphere n)) fun _ _ => rfl)))

/-- The class `[e] ∈ Th` of a point `e` of `B(∗, G, Sⁿ)`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.1, prose (p. 300).
Catalogue: ht-def-string-bordism. -/
def toThomSpace (e : SimplicialObject.geometricRealization.obj
    (MulAction.barSimplicial G.carrier (sphere n))) : G.thomSpace.right :=
  Quot.mk _ (.inl e)

/-- The inclusion `Sⁿ → Th` of the fibre over the base vertex, `s ↦ [(1, s), ∗]`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.1, prose (p. 300).
Catalogue: ht-def-string-bordism. -/
def fibreInclusion (s : sphere n) : G.thomSpace.right :=
  G.toThomSpace (coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
    (MulAction.barSimplicial G.carrier (sphere n))) ⦋0⦌
      ((⟨(fun _ _ => 1, fun _ => s), fun _ _ _ => rfl, fun _ _ _ _ _ => mul_one 1,
        fun _ _ _ => one_smul _ _⟩ : MulAction.barSimplices G.carrier (sphere n) 0),
        (default : SimplexCategory.toTop.{0}.obj ⦋0⦌)))

end OrthogonalCoverModel

/-- The Thom spectrum `MO⟨k+1⟩` of `BO⟨k+1⟩ → BO` (sequential): levels the Thom spaces of models
`Gₙ → O(n)`, maps `Gₙ → Gₙ₊₁` covering `A ↦ diag(A, 1)` on `Sⁿ ∧ S¹ = Sⁿ⁺¹`, and structure maps
`σ : Thₙ × S¹ → Thₙ₊₁`, `([e], t) ↦ [B(∗, stab, ∧)(e, t)]`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.1, prose (p. 300).
Catalogue: ht-def-string-bordism. -/
structure ConnectedCoverThomSpectrum (k : ℕ) where
  model : ∀ n, OrthogonalCoverModel n k
  stab : ∀ n, (model n).carrier →* (model (n + 1)).carrier
  continuous_stab : ∀ n, Continuous (stab n)
  stab_smash : ∀ n (g : (model n).carrier) (x : sphere n) (t : sphere 1),
    sphereSmash n 1 (g • x, t) = stab n g • sphereSmash n 1 (x, t)
  σ : ∀ n, C((model n).thomSpace.right × sphere 1, (model (n + 1)).thomSpace.right)
  σ_toThomSpace : ∀ n e t, σ n ((model n).toThomSpace e, t) = (model (n + 1)).toThomSpace
    (MulAction.barRealizationProd (stab n) (sphereSmash n 1) (stab_smash n) (continuous_stab n)
      (e, t))

/-- String bordism `MString = MO⟨8⟩`, the Thom spectrum of the 7-connected cover `BO⟨8⟩` of
`BSpin`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.1, prose (p. 300).
Catalogue: ht-def-string-bordism. -/
abbrev StringBordism := ConnectedCoverThomSpectrum 7

namespace Bordism

/-- `exp L = Σₘ Lᵐ/m!` for `L` with zero constant term (the coefficient of `xᵈ` is a sum over
`m ≤ d`).
See more: Behrens, Topological modular and automorphic forms, §1.8, prose (Further reading:
Elliptic genera).
Catalogue: ht-con-ochanine-genus. -/
def expOf {A : Type*} [CommRing A] [Algebra ℚ A] (L : A⟦X⟧) : A⟦X⟧ :=
  mk fun d => ∑ m ∈ Finset.range (d + 1), ((m.factorial : ℚ)⁻¹) • coeff d (L ^ m)

/-- `Σ_{k≥1} (2/(2k)!) G^ε_{2k} x^{2k} ∈ ℚ⟦q⟧⟦x⟧`,
`G^ε_{2k} = -B_{2k}/4k + Σ_N (Σ_{m∣N} ε(N/m) m^{2k-1}) qᴺ`: the logarithm of
`(x/2)/sinh(x/2) · Πₙ ((1-qⁿ)²/((1-qⁿeˣ)(1-qⁿe⁻ˣ)))^{ε(n)}` for `ε = ±1`-valued.
See more: Behrens, Topological modular and automorphic forms, §1.8, prose (Further reading:
Elliptic genera).
Catalogue: ht-con-ochanine-genus. -/
def ellipticLogSeries (ε : ℕ → ℚ) : (PowerSeries ℚ)⟦X⟧ :=
  mk fun d => if d ≠ 0 ∧ Even d then ((2 : ℚ) / d.factorial) • (C (-bernoulli d / (2 * d)) +
    mk fun N => ∑ m ∈ N.divisors, ε (N / m) * (m : ℚ) ^ (d - 1)) else 0

/-- The genus of a closed `4k`-manifold `M` with even characteristic series `Q`, `Q(0) = 1`, from
Milnor's numbers `s_λ[M] = ⟨m_λ(x₁², x₂², …)(TM), [M]⟩`:
`⟨Πᵢ Q(xᵢ), [M]⟩ = Σ_{λ⊢k} b_λ s_λ[M]`.
See more: Behrens, Topological modular and automorphic forms, §1.8, prose (Further reading:
Elliptic genera).
Catalogue: ht-con-ochanine-genus. -/
def genusOfSNumbers {R : Type*} [CommRing R] (Q : R⟦X⟧) {k : ℕ} (s : Nat.Partition k → ℤ) : R :=
  ∑ p : Nat.Partition k, (p.parts.map fun i => coeff (2 * i) Q).prod * s p

/-- Ochanine's characteristic series (Witten's `q`-expansion at the `Â` cusp), `ε(n) = (-1)ⁿ`:
`(x/2)/sinh(x/2) · Πₙ ((1-qⁿeˣ)(1-qⁿe⁻ˣ)/(1-qⁿ)²)^{-(-1)ⁿ}`.
See more: Behrens, Topological modular and automorphic forms, §1.8, prose (Further reading:
Elliptic genera).
Catalogue: ht-con-ochanine-genus. -/
def ochanineCharacteristicSeries : (PowerSeries ℚ)⟦X⟧ := expOf (ellipticLogSeries fun j => (-1) ^ j)

/-- Ochanine's elliptic genus of a closed spin `4k`-manifold with Milnor numbers `s`, in `ℚ⟦q⟧`.
See more: Behrens, Topological modular and automorphic forms, §1.8, prose (Further reading:
Elliptic genera).
Catalogue: ht-con-ochanine-genus. -/
def ochanineGenus {k : ℕ} (s : Nat.Partition k → ℤ) : PowerSeries ℚ :=
  genusOfSNumbers ochanineCharacteristicSeries s

/-- Witten's characteristic series `x/σ(eˣ, q) = (x/2)/sinh(x/2) · Πₙ (1-qⁿ)²/((1-qⁿeˣ)(1-qⁿe⁻ˣ))`.
See more: Ando–Hopkins–Rezk, Multiplicative orientations of KO-theory and of tmf, §1, unnumbered.
See more: Lurie, A survey of elliptic cohomology, p. 37, prose.
See more: Behrens, Topological modular and automorphic forms, §1.8, prose (Further reading:
Elliptic genera).
Catalogue: ht-def-witten-genus. -/
def wittenCharacteristicSeries : (PowerSeries ℚ)⟦X⟧ := expOf (ellipticLogSeries fun _ => 1)

/-- The Witten genus `w(M) ∈ ℚ⟦q⟧` of a closed spin `4k`-manifold with Milnor numbers `s`.
See more: Ando–Hopkins–Rezk, Multiplicative orientations of KO-theory and of tmf, §1, unnumbered.
See more: Lurie, A survey of elliptic cohomology, p. 37, prose.
See more: Behrens, Topological modular and automorphic forms, §1.8, prose (Further reading:
Elliptic genera).
Catalogue: ht-def-witten-genus. -/
def wittenGenus {k : ℕ} (s : Nat.Partition k → ℤ) : PowerSeries ℚ :=
  genusOfSNumbers wittenCharacteristicSeries s

end Bordism
