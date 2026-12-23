import Canon.AlgebraicGeometry.Projective.Lefschetz
import Canon.LinearAlgebra.MonodromyFiltration
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.CategoryTheory.Shift.CommShiftTwo
import Mathlib.CategoryTheory.Shift.ShiftedHom
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz

universe u

open CategoryTheory Limits MonoidalCategory
open scoped LinearAlgebra.Projectivization

namespace CategoryTheory.Triangulated

variable {C : Type*} [Category* C] [MonoidalCategory C] [HasShift C ℤ]

/-- The Lefschetz operator `ℓ : K ⟶ K[2](1) = (K ⊗ T)⟦2⟧`, cup product with a class
`ζ ∈ H^2(X, T) = Hom(𝟙, T⟦2⟧)`, `T = ℚ_ℓ(1)`: `K ≅ K ⊗ 𝟙 ⟶ K ⊗ T⟦2⟧ ≅ (K ⊗ T)⟦2⟧`. The last
isomorphism comes from the comm-shift data `(curriedTensor C).CommShift₂ h` of the tensor
bifunctor (sign setup `h`, e.g. `CommShift₂Setup.int`), natural in `K`, so `ℓ` is too.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §5.4.10, construction preceding
Théorème 5.4.10.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §3.1.4, unnumbered (p. 38, prose).
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §2, unnumbered.
Catalogue: rt-con-lefschetz-operator. -/
noncomputable def lefschetzOperator (h : CommShift₂Setup C ℤ) [(curriedTensor C).CommShift₂ h]
    {T : C} (ζ : ShiftedHom (𝟙_ C) T (2 : ℤ)) (K : C) : ShiftedHom K (K ⊗ T) (2 : ℤ) :=
  (ρ_ K).inv ≫ ζ.map ((curriedTensor C).obj K)

end CategoryTheory.Triangulated

namespace Module.End

variable {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

variable {M : ℤ → Submodule R V} (N : Module.End R V) (hN : ∀ i, M i ≤ (M (i - 2)).comap N)

/-- The primitive part `P_i = Ker(N^{i+1} : Gr_i^M V → Gr_{-i-2}^M V)`, `i ≥ 0`, of the graded
pieces of an increasing filtration `M` with `N M_j ⊆ M_{j-2}` (the monodromy filtration).
See more: Deligne, *La conjecture de Weil. II*, Définition (1.6.3).
Catalogue: rt-def-primitive-part. -/
noncomputable def highestPrimitivePart (i : ℕ) : Submodule R (GradedPiece M i) :=
  have hpow : ∀ (k : ℕ) (j : ℤ) (x : V), x ∈ M j → (N ^ k) x ∈ M (j - 2 * k) := by
    intro k
    induction k with
    | zero => intro j x hx; simpa using hx
    | succ k ih =>
      intro j x hx
      have h : N ((N ^ k) x) ∈ M (j - 2 * k - 2) := hN _ (ih j x hx)
      rw [show j - 2 * (k : ℤ) - 2 = j - 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring] at h
      rwa [pow_succ', Module.End.mul_apply]
  LinearMap.ker (Submodule.mapQ ((M ((i : ℤ) - 1)).comap (M i).subtype)
    ((M (-(i : ℤ) - 2 - 1)).comap (M (-(i : ℤ) - 2)).subtype)
    ((N ^ (i + 1)).restrict fun x hx => by
      have h := hpow (i + 1) i x hx
      rwa [show (i : ℤ) - 2 * ((i + 1 : ℕ) : ℤ) = -(i : ℤ) - 2 by push_cast; ring] at h)
    fun x hx => by
      have h := hpow (i + 1) ((i : ℤ) - 1) x hx
      rwa [show (i : ℤ) - 1 - 2 * ((i + 1 : ℕ) : ℤ) = -(i : ℤ) - 2 - 1 by push_cast; ring] at h)

end Module.End

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A family of projective manifolds: `f : X ⟶ Y` smooth (a submersion) and proper, with
geometrically connected fibres, `Y` smooth over the field `k`, and `f` factoring through a closed
immersion `X ⟶ Y × ℙ^N = Y × Proj ℤ[x₀, …, x_N]` (`ℤ` lifted to the universe of `X`, `Y`).
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §1.2, unnumbered, p. 6.
Catalogue: rt-def-family-projective-manifolds. -/
structure IsFamilyOfProjectiveManifolds {k : Type u} [Field k] {X Y : Scheme.{u}} (f : X ⟶ Y)
    (sY : Y ⟶ Spec (.of k)) : Prop where
  /-- `Y` is nonsingular over `k`. -/
  smooth_base : Smooth sY
  /-- `f` is smooth (a submersion; then `X` is nonsingular too). -/
  smooth : Smooth f
  /-- `f` is proper. -/
  isProper : IsProper f
  /-- The fibres are geometrically connected. -/
  geometricallyConnected : GeometricallyConnected f
  /-- `f` factors through a closed immersion into `Y × ℙ^N`. -/
  exists_closedImmersion : ∃ (N : ℕ)
    (ι : X ⟶ Y ⨯ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (ULift.{u} ℤ))),
    IsClosedImmersion ι ∧ ι ≫ prod.fst = f

end AlgebraicGeometry

namespace Projectivization

variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The universal hyperplane section `Z = {(x', H) | x' ∈ H} ⊆ X' × P^∨` of `ι : X' → P`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §2.6, unnumbered (end of section).
Catalogue: rt-con-universal-hyperplane-section. -/
def universalHyperplaneSection {X : Type*} (ι : X → ℙ K V) : Set (X × ℙ K (Module.Dual K V)) :=
  {p | ι p.1 ∈ hyperplane p.2}

/-- The universal family of hyperplane sections `v' : H → Y' = P^∨ × Y` of `X → Y` embedded by
`ι` in `P × Y`: `H = {(a, x) | x ∈ H_a} ⊆ P^∨ × X`, `v'(a, x) = (a, f x)`, so that the fibre
over `(a, y)` is `X_y ∩ H_a`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §5.4, unnumbered (construction
preceding Lemme 5.4.11).
Catalogue: rt-con-universal-family-hyperplane-sections-parametrized-dual-proje. -/
def universalHyperplaneFamily {X Y : Type*} (f : X → Y) (ι : X → ℙ K V) :
    {p : ℙ K (Module.Dual K V) × X // ι p.2 ∈ hyperplane p.1} → ℙ K (Module.Dual K V) × Y :=
  fun p => (p.1.1, f p.1.2)

end Projectivization

namespace MvPolynomial

variable {k : Type*} [Field k] [IsAlgClosed k] {N : ℕ}

/-- The homogeneous ideal `I(X^∨) ⊆ k[T₀, …, T_N]` of the dual variety `X^∨ ⊆ ℙ(V^∨)` of
`X = V₊(𝔞) ⊆ ℙ(V)`, `V = k^{N+1}`: the polynomials vanishing on the affine cone over `X^∨`, a
hyperplane `H` read in the coordinates `(H(e₀), …, H(e_N))` of the dual basis. Its cone tangent
spaces `coneTangentSpace (dualVarietyIdeal 𝔞) _` are the affine Zariski tangent spaces of `X^∨`.
See more: Deligne, *La conjecture de Weil. II*, §4.2.3, unnumbered.
Catalogue: rt-def-transverse-lefschetz-pencil. -/
def dualVarietyIdeal (𝔞 : Ideal (MvPolynomial (Fin (N + 1)) k)) :
    Ideal (MvPolynomial (Fin (N + 1)) k) :=
  vanishingIdeal k {v | ∃ H ∈ dualVariety 𝔞, ∃ c : k,
    c • (Pi.basisFun k (Fin (N + 1))).dualBasis.equivFun H.rep = v}

end MvPolynomial

namespace Projectivization.Pencil

open MvPolynomial

variable {k : Type*} [Field k] [IsAlgClosed k] {N : ℕ}

/-- The pencil with axis the line `D ⊆ ℙ(V^∨)` is transverse to the dual variety `X^∨` of
`X = V₊(𝔞)`: at every `H ∈ D ∩ X^∨`, `X^∨` is smooth at `H` (its affine tangent space `T̂_H X^∨`
has the dimension `dim X^∨ + 1` of the cone) and `D + T̂_H X^∨ = V^∨`, in dual coordinates.
See more: Deligne, *La conjecture de Weil. II*, §4.2.3, unnumbered.
Catalogue: rt-def-transverse-lefschetz-pencil. -/
def IsTransverse (𝔞 : Ideal (MvPolynomial (Fin (N + 1)) k)) (D : Pencil k (Fin (N + 1) → k)) :
    Prop :=
  ∀ H ∈ dualVariety 𝔞, H.rep ∈ D.forms →
    ((Module.finrank k (coneTangentSpace (dualVarietyIdeal 𝔞)
        ((Pi.basisFun k (Fin (N + 1))).dualBasis.equivFun H.rep)) : WithBot ℕ∞) =
      ringKrullDim (MvPolynomial (Fin (N + 1)) k ⧸ dualVarietyIdeal 𝔞)) ∧
    D.forms.map ((Pi.basisFun k (Fin (N + 1))).dualBasis.equivFun : _ →ₗ[k] _) ⊔
      coneTangentSpace (dualVarietyIdeal 𝔞)
        ((Pi.basisFun k (Fin (N + 1))).dualBasis.equivFun H.rep) = ⊤

/-- A transverse Lefschetz pencil of `X = V₊(𝔞)`: a Lefschetz pencil whose axis `D` is transverse
to the dual variety `X^∨`.
See more: Deligne, *La conjecture de Weil. II*, §4.2.3, unnumbered.
Catalogue: rt-def-transverse-lefschetz-pencil. -/
def IsTransverseLefschetz (𝔞 : Ideal (MvPolynomial (Fin (N + 1)) k))
    (D : Pencil k (Fin (N + 1) → k)) : Prop :=
  D.IsLefschetz 𝔞 ∧ D.IsTransverse 𝔞

end Projectivization.Pencil

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C]

/-- For correspondences `p₁', p₂' : Z' ⟶ X` and `p₁, p₂ : Z ⟶ X`, the map
`r = (p₁' ∘ q', p₂ ∘ q) : Z' ×_X Z ⟶ X × X` from the fibre product along `p₂'` and `p₁`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §3,
unnumbered (p. 50, prose before Lemma 3.6).
Catalogue: rt-con-fibre-product-zw-x-zw-composite-map-r-x-x. -/
noncomputable def correspondenceComp {X Z Z' : C} (p₁' p₂' : Z' ⟶ X) (p₁ p₂ : Z ⟶ X)
    [HasPullback p₂' p₁] [HasBinaryProduct X X] : pullback p₂' p₁ ⟶ X ⨯ X :=
  prod.lift (pullback.fst p₂' p₁ ≫ p₁') (pullback.snd p₂' p₁ ≫ p₂)

end CategoryTheory.Limits
