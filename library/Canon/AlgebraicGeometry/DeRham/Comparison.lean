import Canon.AlgebraicGeometry.Analytic.Comparison
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Kaehler.Basic

universe w u

open CategoryTheory Opposite Limits ZeroObject

namespace AlgebraicGeometry.Scheme

section DeRham

variable {E : Type u} [Field E] {X : Scheme.{u}}

/-- The `E`-algebra structure on the sections `Γ(X, U)` of a scheme `s : X ⟶ Spec E`, through
`E ≅ Γ(Spec E, ⊤) → Γ(X, ⊤) → Γ(X, U)`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.6, p. 101, prose
(unnumbered).
Catalogue: nt-con-algebraic-de-rham-cohomology. -/
@[instance_reducible]
noncomputable def sectionsAlgebraOverSpec (s : X ⟶ Spec (.of E)) (U : X.Opens) :
    Algebra E Γ(X, U) :=
  ((ΓSpecIso (.of E)).inv ≫ s.appTop ≫ X.presheaf.map (homOfLE le_top).op).hom.toAlgebra

/-- The algebraic de Rham complex `Ω^•_{X/E} : O_X → Ω¹_{X/E} → Ω²_{X/E} → ⋯` of a scheme
`s : X ⟶ Spec E`, as a complex of sheaves of `E`-vector spaces: zero in negative degrees, with
sections `⋀^p_{Γ(U)} Ω_{Γ(U)/E}` over each affine open `U`, compatibly with restriction, and with
differential `d(a db₁ ∧ ⋯ ∧ db_p) = da ∧ db₁ ∧ ⋯ ∧ db_p`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.6, p. 101, prose
(unnumbered).
Catalogue: nt-con-algebraic-de-rham-cohomology. -/
structure DeRhamComplex (s : X ⟶ Spec (.of E)) where
  /-- The complex of sheaves of `E`-vector spaces, indexed by `ℤ`. -/
  complex : CochainComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} E)) ℤ
  /-- The complex vanishes in negative degrees. -/
  isZero_X_of_neg (p : ℤ) (hp : p < 0) : IsZero (complex.X p)
  /-- The sections of `Ω^p` over an affine open `U` are `⋀^p_{Γ(U)} Ω_{Γ(U)/E}`. -/
  sectionsEquiv (U : X.affineOpens) (p : ℕ) :
    letI := sectionsAlgebraOverSpec s U.1
    (complex.X (p : ℤ)).obj.obj (op U.1) ≃+ ⋀[Γ(X, U.1)]^p Ω[Γ(X, U.1)⁄E]
  /-- The identification is `E`-linear. -/
  sectionsEquiv_smul (U : X.affineOpens) (p : ℕ) (c : E)
      (x : (complex.X (p : ℤ)).obj.obj (op U.1)) :
    letI := sectionsAlgebraOverSpec s U.1
    sectionsEquiv U p (c • x) = algebraMap E Γ(X, U.1) c • sectionsEquiv U p x
  /-- The identification commutes with restriction to a smaller affine open. -/
  sectionsEquiv_restrict (U V : X.affineOpens) (h : V.1 ≤ U.1) (p : ℕ) (a : Γ(X, U.1))
      (b : Fin p → Γ(X, U.1)) :
    letI := sectionsAlgebraOverSpec s U.1
    letI := sectionsAlgebraOverSpec s V.1
    sectionsEquiv V p (((complex.X (p : ℤ)).obj.map (homOfLE h).op).hom
      ((sectionsEquiv U p).symm
        (a • exteriorPower.ιMulti _ p fun i ↦ KaehlerDifferential.D E _ (b i)))) =
      (X.presheaf.map (homOfLE h).op).hom a • exteriorPower.ιMulti _ p
        fun i ↦ KaehlerDifferential.D E _ ((X.presheaf.map (homOfLE h).op).hom (b i))
  /-- The differential: `d(a db₁ ∧ ⋯ ∧ db_p) = da ∧ db₁ ∧ ⋯ ∧ db_p`. -/
  sectionsEquiv_d (U : X.affineOpens) (p : ℕ) (a : Γ(X, U.1)) (b : Fin p → Γ(X, U.1)) :
    letI := sectionsAlgebraOverSpec s U.1
    sectionsEquiv U (p + 1) (((complex.d (p : ℤ) ((p + 1 : ℕ) : ℤ)).hom.app (op U.1)).hom
      ((sectionsEquiv U p).symm
        (a • exteriorPower.ιMulti _ p fun i ↦ KaehlerDifferential.D E _ (b i)))) =
      exteriorPower.ιMulti _ (p + 1)
        (Fin.cons (KaehlerDifferential.D E _ a) (fun i ↦ KaehlerDifferential.D E _ (b i)) :
          Fin (p + 1) → Ω[Γ(X, U.1)⁄E])

namespace DeRhamComplex

variable {s : X ⟶ Spec (.of E)} (K : DeRhamComplex s)
  [HasDerivedCategory.{w} (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} E))]

/-- The algebraic de Rham cohomology `H^m_dR(X/E) = H^m(X, Ω^•_{X/E})`: the hypercohomology of
the de Rham complex, defined as `Hom_{D(X)}(E_X, Ω^•_{X/E}[m])` in the derived category of
sheaves of `E`-modules on `X`, with `E_X` the constant sheaf placed in degree `0`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.6, p. 101
(unnumbered).
Catalogue: nt-con-algebraic-de-rham-cohomology. -/
def cohomology (m : ℕ) : Type w :=
  (DerivedCategory.singleFunctor _ 0).obj
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} E)).obj (ModuleCat.of E E)) ⟶
    (DerivedCategory.Q.obj K.complex)⟦(m : ℤ)⟧

/-- `H^m_dR(X/E)` is an abelian group.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.6, p. 101, prose
(unnumbered).
Catalogue: nt-con-algebraic-de-rham-cohomology. -/
noncomputable instance (m : ℕ) : AddCommGroup (K.cohomology m) :=
  inferInstanceAs (AddCommGroup (_ ⟶ _))

/-- `H^m_dR(X/E)` is an `E`-vector space.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.6, p. 101, prose
(unnumbered).
Catalogue: nt-con-algebraic-de-rham-cohomology. -/
noncomputable instance (m : ℕ) : Module E (K.cohomology m) :=
  inferInstanceAs (Module E (_ ⟶ _))

end DeRhamComplex

namespace DeRhamComplex

variable {s : X ⟶ Spec (.of E)} (K : DeRhamComplex s)

/-- The brutal (stupid) truncation `σ_{≥p} Ω^•_{X/E}`: the de Rham complex in degrees `≥ p`, zero
in degrees `< p`, with the differentials of `Ω^•_{X/E}` between degrees `≥ p`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.6, p. 101, prose
(unnumbered).
Catalogue: nt-con-algebraic-de-rham-cohomology. -/
noncomputable def truncGE (p : ℕ) :
    CochainComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} E)) ℤ where
  X i := if (p : ℤ) ≤ i then K.complex.X i else 0
  d i j := if h : (p : ℤ) ≤ i ∧ (p : ℤ) ≤ j then
      eqToHom (if_pos h.1) ≫ K.complex.d i j ≫ eqToHom (if_pos h.2).symm
    else 0
  shape i j hij := by
    by_cases h : (p : ℤ) ≤ i ∧ (p : ℤ) ≤ j
    · rw [dif_pos h, K.complex.shape i j hij, zero_comp, comp_zero]
    · rw [dif_neg h]
  d_comp_d' i j k _ _ := by
    by_cases hi : (p : ℤ) ≤ i ∧ (p : ℤ) ≤ j
    · by_cases hk : (p : ℤ) ≤ j ∧ (p : ℤ) ≤ k
      · rw [dif_pos hi, dif_pos hk]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          HomologicalComplex.d_comp_d_assoc, zero_comp, comp_zero]
      · rw [dif_neg hk, comp_zero]
    · rw [dif_neg hi, zero_comp]

/-- The inclusion `σ_{≥p} Ω^•_{X/E} → Ω^•_{X/E}`: the identity in degrees `≥ p`, zero below.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.6, p. 101, prose
(unnumbered).
Catalogue: nt-con-algebraic-de-rham-cohomology. -/
noncomputable def truncGEι (p : ℕ) : K.truncGE p ⟶ K.complex where
  f i := if h : (p : ℤ) ≤ i then eqToHom (X := (K.truncGE p).X i) (if_pos h) else 0
  comm' i j hij := by
    have hij : i + 1 = j := hij
    by_cases hi : (p : ℤ) ≤ i
    · have hj : (p : ℤ) ≤ j := by omega
      simp only [truncGE, hi, ↓reduceDIte, hj, and_self, Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id]
    · have hd : (K.truncGE p).d i j = 0 := dif_neg fun h => hi h.1
      rw [hd, zero_comp]
      simp only [hi, ↓reduceDIte, zero_comp]

variable [HasDerivedCategory.{w} (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} E))]

/-- The Hodge filtration `F^p H^m_dR(X/E)`: the image of `H^m(X, σ_{≥p} Ω^•_{X/E}) → H^m_dR(X/E)`,
the map induced on hypercohomology by the inclusion `σ_{≥p} Ω^• → Ω^•`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.6, p. 101, prose
(unnumbered).
Catalogue: nt-con-algebraic-de-rham-cohomology. -/
noncomputable def hodgeFiltration (p m : ℕ) : Submodule E (K.cohomology m) :=
  LinearMap.range (Linear.rightComp E _
    ((shiftFunctor _ (m : ℤ)).map (DerivedCategory.Q.map (K.truncGEι p))))

end DeRhamComplex

end DeRham

section Singular

variable {E : Type} [Field E] {X : Scheme.{0}}

/-- The complex points `X_σ(ℂ)` of `s : X ⟶ Spec E` for an embedding `σ : E ↪ ℂ`, with the
complex (analytic) topology: the underlying space of the analytic manifold `X(ℂ)`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.6, p. 101, prose
(unnumbered).
Catalogue: nt-con-singular-cohomology-of-the-complex-points-of-a-variety. -/
def complexPointsSpace (s : X ⟶ Spec (.of E)) (σ : E →+* ℂ) : TopCat.{0} :=
  letI := σ.toAlgebra
  TopCat.of (ComplexPoints X s)

/-- The singular cohomology `H^m(X(ℂ), ℚ) = Hom_ℚ(H_m(X_σ(ℂ), ℚ), ℚ)` of the complex points of
`s : X ⟶ Spec E` for an embedding `σ : E ↪ ℂ`: the `ℚ`-dual of singular homology with rational
coefficients.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.6, p. 101, prose
(unnumbered).
Catalogue: nt-con-singular-cohomology-of-the-complex-points-of-a-variety. -/
abbrev singularCohomologyComplexPoints (s : X ⟶ Spec (.of E)) (σ : E →+* ℂ) (m : ℕ) : Type :=
  Module.Dual ℚ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) m).obj
    (ModuleCat.of ℚ ℚ)).obj (complexPointsSpace s σ))

end Singular

end AlgebraicGeometry.Scheme
