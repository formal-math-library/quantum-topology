import Canon.AlgebraicGeometry.EtaleCohomology.Cycle
import Canon.AlgebraicGeometry.WeilConjectures.Weight
import Canon.AlgebraicGeometry.EtaleCohomology.VanishingCycle
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.PowerSeries.Inverse

universe u v w

open CategoryTheory Limits Polynomial MvPolynomial

noncomputable section

namespace FiniteField

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

/-- The *geometric Frobenius* `F = φ⁻¹ ∈ Gal(L/K)`, `φ(x) = x^q` the arithmetic Frobenius,
`q = #K`; for `L = k(x)‾`, `K = k(x₀)` it is the local geometric Frobenius `F_{k(x₀)}`.
See more: deligne-weil-1, (1.15).
Original citation: Poonen (2017), Rational points on varieties, §7.5.6.
See more: Mustaţă, Zeta functions in algebraic geometry, §2.1; Yoshida, Local class field theory via
Lubin-Tate theory, arXiv:math/0606108.
See more: deligne-1980-weil-ii, (1.1.7), p. 150.
See more: decataldo-migliorini-decomposition, §3.1, unnumbered (p. 34, prose).
See more: frenkel-lectures-langlands-cft, p. 15, prose.
Catalogue: nt-def-geometric-frobenius. -/
def geometricFrobenius : L ≃ₐ[K] L :=
  (FiniteField.frobeniusAlgEquivOfAlgebraic K L)⁻¹

end FiniteField

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The *local factor* `det(1 - F_{x₀} t^{deg x₀}, F_{x₀}) ∈ K[t]` of `Φ = F_{x₀} = F*^{deg x₀}` on
`V = F_x̄`, `d = deg x₀`: `det(1 - Φt)` (reversed `charpoly`) at `t^d`; `1` on `V = 0`.
See more: deligne-weil-1, (1.13).
Catalogue: nt-not-local-factor-notation-det-1-f-x-0-t-deg-x-0-f-x-0-at-a-close. -/
def localFactor (Φ : Module.End K V) (d : ℕ) : K[X] :=
  Polynomial.expand K d (LinearMap.charpoly Φ).reverse

end Module.End

namespace AlgebraicGeometry

/-- The Frobenius data that a constructible `ℚ_ℓ`-sheaf `F₀` on `f₀ : X₀ ⟶ Spec 𝔽_q` gives
(`K = ℚ_ℓ`): the closed points `x₀ ∈ |X₀|`, of degree `deg x₀ = [κ(x₀) : κ(f₀ x₀)] = [κ(x₀) : 𝔽_q] > 0`
(finitely many of each), and at each the stalk `F_x̄`, of bounded dimension, with its automorphism
`F_{x₀} = F*^{deg x₀}`. The sheaf itself is no part of the data. The L-function and purity depend on
these data alone, and are defined below for every such family, whether it comes from a sheaf or not.
See more: deligne-weil-1, (1.14).
See more: laumon-1987-fourier-weil, §3.1.1, unnumbered.
Catalogue: nt-def-grothendieck-l-function-l-function-of-a-sheaf-over-a-finite. -/
structure ClosedPointFrobenius (K : Type v) [Field K] {k : Type u} [Field k] [Fintype k]
    {X₀ : Scheme.{u}} (f₀ : X₀ ⟶ Spec (.of k)) where
  deg_pos : ∀ x : closedPoints X₀, 0 < f₀.residueDegree x
  finite_deg_le : ∀ n, {x : closedPoints X₀ | f₀.residueDegree x ≤ n}.Finite
  Stalk : closedPoints X₀ → Type w
  [addCommGroup : ∀ x, AddCommGroup (Stalk x)]
  [module : ∀ x, Module K (Stalk x)]
  [finiteDimensional : ∀ x, FiniteDimensional K (Stalk x)]
  frob : ∀ x, Module.End K (Stalk x)
  isUnit_frob : ∀ x, IsUnit (frob x)
  exists_finrank_le : ∃ N, ∀ x, Module.finrank K (Stalk x) ≤ N

attribute [instance] ClosedPointFrobenius.addCommGroup ClosedPointFrobenius.module
  ClosedPointFrobenius.finiteDimensional

namespace ClosedPointFrobenius
variable {K : Type v} [Field K] {k : Type u} [Field k] [Fintype k] {X₀ : Scheme.{u}}
  {f₀ : X₀ ⟶ Spec (.of k)}

/-- *Grothendieck's L-function* `Z(X₀, F₀, t) = ∏_{x₀ ∈ |X₀|} det(1 - F_{x₀} t^{deg x₀}, F_{x₀})⁻¹`
in `K⟦t⟧`: its `tⁿ`-coefficient is that of the finite product over `deg x₀ ≤ n`.
See more: deligne-weil-1, (1.14).
See more: laumon-1987-fourier-weil, §3.1.1, unnumbered.
Catalogue: nt-def-grothendieck-l-function-l-function-of-a-sheaf-over-a-finite. -/
def lFunction (D : ClosedPointFrobenius K f₀) : PowerSeries K :=
  PowerSeries.mk fun n => PowerSeries.coeff n (∏ x ∈ (D.finite_deg_le n).toFinset,
    ((D.frob x).localFactor (f₀.residueDegree x) : PowerSeries K)⁻¹)

/-- `F₀` is *pure of weight* `w`: every eigenvalue of every `F_{x₀}` on `F_x̄` is algebraic with all
complex conjugates of absolute value `q_{x₀}^{w/2}`, `q_{x₀} = q^{deg x₀} = #κ(x₀)`, `q = #𝔽_q`.
See more: deligne-weil-1, §3.1, unnumbered (opening of §3, p.284).
Original citation: Milne (2013), Lectures on Étale Cohomology, Definition 30.4.
See more: Fouvry, Kowalski, Michel, Sawin, Lectures on Applied ℓ-adic Cohomology, arXiv:1712.03173,
Definition 3.10; Katz, L-functions and monodromy: four lectures on Weil II; Sun, L-series of Artin
stacks over finite fields, arXiv:1008.3689, 2.4.3.
Catalogue: nt-def-pure-sheaf-of-weight-adic-purity. -/
def IsPure [CharZero K] (D : ClosedPointFrobenius K f₀) (wt : ℤ) : Prop :=
  ∀ x, ∀ α ∈ (D.frob x).charpoly.aroots (AlgebraicClosure K),
    IsWeilNumber (Fintype.card k ^ f₀.residueDegree x) wt α

end ClosedPointFrobenius

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The setup of §3: `ℓ` a prime `≠ p = char 𝔽_q` (`(ℓ : 𝔽_q) ≠ 0`); `U₀ ⊆ ℙ¹_{𝔽_q} =
Proj 𝔽_q[T₀, T₁]` the complement of finitely many closed points, over `f₀`; a lisse `ℚ_ℓ`-sheaf
`F₀` on `U₀`; a closed point `u` of `U = U₀ ⊗ 𝔽̄_q`.
See more: deligne-weil-1, (3.1).
Catalogue: nt-con-setup-for-the-fundamental-estimate-u0-u-0. -/
structure FundamentalEstimateSetup (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
    where
  natCast_ne_zero : (ℓ : k) ≠ 0
  removed : Set (Proj (homogeneousSubmodule (Fin 2) k))
  finite_removed : removed.Finite
  isClosed_removed : ∀ x ∈ removed, IsClosed ({x} : Set (Proj (homogeneousSubmodule (Fin 2) k)))
  U₀ : Scheme.{u}
  j : U₀ ⟶ Proj (homogeneousSubmodule (Fin 2) k)
  [isOpenImmersion : IsOpenImmersion j]
  range_j : Set.range j.base = removedᶜ
  f₀ : U₀ ⟶ Spec (.of k)
  f₀_eq : f₀ = j ≫ Proj.toSpecZero _ ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (homogeneousSubmodule (Fin 2) k 0)))
  F₀ : U₀.RatEllAdicSheaf ℓ
  lisse : ∀ n, ∃ R ∈ U₀.smallEtaleTopology (Scheme.Etale.mk (𝟙 _)), ∀ ⦃W : U₀.Etale⦄
    (g : W ⟶ Scheme.Etale.mk (𝟙 _)), R g → ∃ M : AddCommGrpCat.{u},
      Nonempty (W.hom.etaleCompose.op ⋙ (F₀.toEllAdicSheaf.obj n).obj ≅
        ((constantSheaf W.left.smallEtaleTopology AddCommGrpCat.{u}).obj M).obj)
  u : Scheme.geometricBaseChange f₀
  isClosed_u : IsClosed ({u} : Set (Scheme.geometricBaseChange f₀))

end AlgebraicGeometry
