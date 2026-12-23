import Canon.AlgebraicGeometry.AbelianVariety.ComplexTorus.Polarizable
import Canon.AlgebraicGeometry.Shimura.Siegel.HodgeStructure
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

noncomputable section

open CategoryTheory Limits TensorProduct

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ

namespace AlgebraicGeometry

/-- A triple `(A, s, η)` for the Siegel moduli set `M_K` of the symplectic space `(V, ψ)`: a complex
abelian variety `A`, an alternating form `s` on `H₁(A, ℚ)` such that `s` or `-s` is a polarization,
and an isomorphism `η : V(𝔸_f) ≅ V_f(A)` under which `ψ` corresponds to a multiple of `s` by an
element of `𝔸_f^×`.  The elements of `M_K` are the triples `(A, s, ηK)`.  The abelian variety is
given by its complex points, the torus `A(ℂ) = Lie(A)/H₁(A, ℤ)`, and `V_f(A) = H₁(A, ℚ) ⊗ 𝔸_f`.
See more: clay-harmonic-analysis-trace-formula, §14, unnumbered, 'A criterion to be canonical'.
See more: milne-intro-shimura-varieties, p. 74, prose, and p. 124, 'A criterion to be canonical'.
Catalogue: nt-con-action-of-aut-c-on-the-siegel-moduli-set-m-k. -/
structure SiegelTriple {V : Type} [AddCommGroup V] [Module ℚ V] (ψ : LinearMap.BilinForm ℚ V) where
  /-- The abelian variety `A`, with `H₁(A, ℤ) = A.L` and `Lie(A) = A.V`. -/
  A : ComplexTorus.{0}
  /-- The form `s` on `H₁(A, ℚ)`. -/
  s : LinearMap.BilinForm ℚ (ℚ ⊗[ℤ] A.L)
  /-- `s` is alternating. -/
  isAlt : s.IsAlt
  /-- `s` or `-s` is a polarization: multiplication by `i` preserves the extension of `s` to
  `H₁(A, ℝ) = Lie(A)`, and `s(u, iu)` is positive for all `u ≠ 0`, or negative for all of them. -/
  isPolarization : ∃ E : LinearMap.BilinForm ℝ A.V,
    (∀ l m : A.L, E l m = s (1 ⊗ₜ l) (1 ⊗ₜ m)) ∧
      (Complex.I • LinearMap.id : A.V →ₗ[ℂ] A.V).restrictScalars ℝ ∈ E.definiteComplexStructures
  /-- The level structure `η : V(𝔸_f) ≅ V_f(A)`. -/
  level : 𝔸f ⊗[ℚ] V ≃ₗ[𝔸f] 𝔸f ⊗[ℚ] (ℚ ⊗[ℤ] A.L)
  /-- `s(ηx, ηy) = c ψ(x, y)` for some `c ∈ 𝔸_f^×`. -/
  exists_multiplier : ∃ c : 𝔸fˣ, ∀ x y,
    s.baseChange 𝔸f (level x) (level y) = c * ψ.baseChange 𝔸f x y

end AlgebraicGeometry

namespace ComplementaryLemmas.Siegel

open AlgebraicGeometry MonoidalCategory MonObj

/-- `T_f(A) = H₁(A, ℤ) ⊗ Ẑ` inside `V_f(A)`: the sums of products of classes in `H₁(A, ℤ)` with
finite adèles that are integral at every prime. -/
def adelicLattice (A : ComplexTorus.{0}) : AddSubgroup (𝔸f ⊗[ℚ] (ℚ ⊗[ℤ] A.L)) :=
  AddSubgroup.closure
    {t | ∃ (a : 𝔸f) (l : A.L), (∀ v, a v ∈ v.adicCompletionIntegers ℚ) ∧ t = a ⊗ₜ (1 ⊗ₜ l)}

/-- An abelian variety over `ℂ` whose complex points, through its exponential map, are the complex
torus `X`. -/
structure Model (X : ComplexTorus.{0}) where
  /-- The abelian variety. -/
  toOver : Over (Spec (.of ℂ))
  [grpObj : GrpObj toOver]
  [isCommMonObj : IsCommMonObj toOver]
  [isAbelianVariety : IsAbelianVariety toOver]
  /-- Its exponential map. -/
  unif : ExponentialUniformization toOver
  /-- Its complex points. -/
  iso : X ≅ unif.torus

instance {X : ComplexTorus.{0}} (M : Model X) : GrpObj M.toOver :=
  M.grpObj

instance {X : ComplexTorus.{0}} (M : Model X) : IsCommMonObj M.toOver :=
  M.isCommMonObj

instance {X : ComplexTorus.{0}} (M : Model X) : IsAbelianVariety M.toOver :=
  M.isAbelianVariety

/-- The complex point of the abelian variety given by a vector. -/
def Model.point {X : ComplexTorus.{0}} (M : Model X) (v : X.V) :
    𝟙_ (Over (Spec (.of ℂ))) ⟶ M.toOver :=
  (M.unif.torusHom (M.iso.hom.toFun (QuotientAddGroup.mk v))).toMul

/-- The isomorphism `e : B ≅ σA` takes the point of `B` given by `w` to the conjugate under `σ` of
the point of `A` given by `v`. -/
def Model.IsConjugatePoint {X Y : ComplexTorus.{0}} (σ : ℂ ≃ₐ[ℚ] ℂ) (A : Model X) (B : Model Y)
    (e : B.toOver ≅ baseChange (σ : ℂ →+* ℂ) A.toOver) (v : X.V) (w : Y.V) : Prop :=
  (B.point w).left ≫ e.hom.left ≫ pullback.fst A.toOver.hom (Spec.map (CommRingCat.ofHom
    (σ : ℂ →+* ℂ))) = Spec.map (CommRingCat.ofHom (σ : ℂ →+* ℂ)) ≫ (A.point v).left

end ComplementaryLemmas.Siegel

namespace AlgebraicGeometry

/-- The value `e_n(l/n, l'/n) = exp(2πi N s(l, l')/n)` of the Weil pairing of the form `N s` at two
`n`-torsion points of `A(ℂ) = Lie(A)/H₁(A, ℤ)`, when `N s` is integral on `H₁(A, ℤ)`.
See more: milne-intro-shimura-varieties, p. 75, Aside.
Catalogue: nt-con-action-of-aut-c-on-the-siegel-moduli-set-m-k. -/
def SiegelTriple.weilPairing {V : Type} [AddCommGroup V] [Module ℚ V] {ψ : LinearMap.BilinForm ℚ V}
    (X : SiegelTriple ψ) (N n : ℕ+) (l l' : X.A.L) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (N * X.s (1 ⊗ₜ l) (1 ⊗ₜ l') / n : ℚ))

open ComplementaryLemmas.Siegel in
/-- `Y = σX` for `σ ∈ Aut(ℂ)`, where `σ(A, s, η) = (σA, σs, σ ∘ η)`: with abelian varieties over `ℂ`
for the two complex tori there is an isomorphism from that of `Y` to the conjugate of that of `X`
such that `σ` takes each torsion point `η_X(x) mod T_f` to `η_Y(x) mod T_f`.  If `s = r[D]` for a
divisor `D`, then `σs = r[σD]`.  This is said by the Weil pairings, of which those of `σD` are the
conjugates of those of `D`.
See more: clay-harmonic-analysis-trace-formula, §14, unnumbered, 'A criterion to be canonical'.
See more: milne-intro-shimura-varieties, p. 124, unnumbered (§ A criterion to be canonical).
Catalogue: nt-con-action-of-aut-c-on-the-siegel-moduli-set-m-k. -/
def SiegelTriple.IsConjugate {V : Type} [AddCommGroup V] [Module ℚ V] {ψ : LinearMap.BilinForm ℚ V}
    (σ : ℂ ≃ₐ[ℚ] ℂ) (X Y : SiegelTriple ψ) : Prop :=
  ∃ (A : Model X.A) (B : Model Y.A) (e : B.toOver ≅ baseChange (σ : ℂ →+* ℂ) A.toOver)
    (_ : IsMonHom e.hom),
    (∀ (x : 𝔸f ⊗[ℚ] V) (n : ℕ+) (l : X.A.L) (m : Y.A.L),
      X.level x - 1 ⊗ₜ ((n : ℚ)⁻¹ ⊗ₜ l) ∈ adelicLattice X.A →
      Y.level x - 1 ⊗ₜ ((n : ℚ)⁻¹ ⊗ₜ m) ∈ adelicLattice Y.A →
        A.IsConjugatePoint σ B e ((n : ℂ)⁻¹ • l) ((n : ℂ)⁻¹ • m)) ∧
    ∀ (N n : ℕ+) (l l' : X.A.L) (m m' : Y.A.L),
      (∀ a b : X.A.L, ∃ k : ℤ, N * X.s (1 ⊗ₜ a) (1 ⊗ₜ b) = k) →
      (∀ a b : Y.A.L, ∃ k : ℤ, N * Y.s (1 ⊗ₜ a) (1 ⊗ₜ b) = k) →
      A.IsConjugatePoint σ B e ((n : ℂ)⁻¹ • l) ((n : ℂ)⁻¹ • m) →
      A.IsConjugatePoint σ B e ((n : ℂ)⁻¹ • l') ((n : ℂ)⁻¹ • m') →
        Y.weilPairing N n m m' = σ (X.weilPairing N n l l')

/-- The category of chains `(A•, λ, i, ξ)`: chains `A• : J ⥤ C` of polarized `O_B`-abelian
varieties up to `ℤ_(p)`-isogeny with a `ℚ`-isogeny `ξ : A_{j₀} → A°`, i.e. an isomorphism
`Q(A_{j₀}) ≅ A°` after the passage `Q : C ⥤ D` to `ℚ`-isogeny; morphisms are morphisms of chains
`f` with `ξ' ∘ Q(f_{j₀}) = ξ`.
See more: clay-harmonic-analysis-trace-formula, §11.1, unnumbered, p.623.
Catalogue: nt-def-category-of-polarized-o-b-abelian-variety-chains-with-a-fixe. -/
abbrev IsogenyChainCategory {J C D : Type*} [Category J] [Category C] [Category D] (j₀ : J)
    (Q : C ⥤ D) (A₀ : D) : Type _ :=
  ObjectProperty.FullSubcategory fun X : CostructuredArrow ((evaluation J C).obj j₀ ⋙ Q) A₀ =>
    IsIso X.hom

end AlgebraicGeometry
