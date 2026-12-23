import Canon.AlgebraicGeometry.Perverse.Semismall
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Sheaves.Limits

universe w v u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A factorization `f = g ∘ h`, `h` an open immersion, `g` proper (so `Rf_! = Rg_* h_!`).
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §6.1.2, unnumbered
(prose, following (A)/(A')).
Catalogue: rt-con-reduction-usual-cohomological-operations-proper-maps-open-cl. -/
structure CompactificationFactorization where
  /-- The middle scheme `Z`. -/ Z : Scheme.{u}
  /-- The open immersion `h : X ⟶ Z`. -/ h : X ⟶ Z
  /-- The proper map `g : Z ⟶ Y`. -/ g : Z ⟶ Y
  [isOpenImmersion : IsOpenImmersion h] [isProper : IsProper g]
  /-- `f = g ∘ h`. -/ fac : h ≫ g = f

/-- A factorization `f = g ∘ h`, `h` a closed immersion, `g` smooth (so `Rf^! = h^! Rg^!`).
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §6.1.2, unnumbered
(prose, following (A)/(A')).
Catalogue: rt-con-reduction-usual-cohomological-operations-proper-maps-open-cl. -/
structure SmoothFactorization where
  /-- The middle scheme `Z`. -/ Z : Scheme.{u}
  /-- The closed immersion `h : X ⟶ Z`. -/ h : X ⟶ Z
  /-- The smooth map `g : Z ⟶ Y`. -/ g : Z ⟶ Y
  [isClosedImmersion : IsClosedImmersion h] [smooth : Smooth g]
  /-- `f = g ∘ h`. -/ fac : h ≫ g = f

attribute [instance] CompactificationFactorization.isOpenImmersion
  CompactificationFactorization.isProper SmoothFactorization.isClosedImmersion
  SmoothFactorization.smooth

/-- A small map: a semismall map such that for every `r ≥ 1` with some fibre of dimension `≥ r`,
`dim {y | dim f⁻¹ y ≥ r} + 2r < dim X` (the strict inequalities on the non-dense strata).
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, Remark 4.2.4.
See more: Mirković–Vilonen, Geometric Langlands duality and representations of algebraic groups
over commutative rings, §4, unnumbered (eq. 4.5).
Catalogue: rt-def-small-map. -/
def IsSmall : Prop :=
  f.IsSemismall ∧ ∀ r : ℕ, 1 ≤ r → ∀ y₀ : Y, (r : WithBot ℕ∞) ≤ topologicalKrullDim (f ⁻¹' {y₀}) →
    topologicalKrullDim ({y : Y | (r : WithBot ℕ∞) ≤ topologicalKrullDim (f ⁻¹' {y})} : Set Y) +
      ((2 * r : ℕ) : WithBot ℕ∞) < topologicalKrullDim X

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory
variable {C : Type*} [Category C] [Abelian C]

/-- The graded piece `ℓⁱF / ℓⁱ⁺¹F` of the `ℓ`-adic filtration of `F`, `ℓⁱF` the image of `ℓⁱ`.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §2.2.13.
Catalogue: rt-con-constructibility-perversity-t-structure-z-ell-n-modules. -/
noncomputable def ellAdicGraded (ℓ i : ℕ) (F : C) : C :=
  cokernel (Subobject.ofLE (imageSubobject (((ℓ : ℤ) ^ (i + 1)) • 𝟙 F))
    (imageSubobject (((ℓ : ℤ) ^ i) • 𝟙 F)) (by
      have e : ((ℓ : ℤ) ^ (i + 1)) • 𝟙 F = ((ℓ : ℤ) • 𝟙 F) ≫ (((ℓ : ℤ) ^ i) • 𝟙 F) := by
        rw [Preadditive.zsmul_comp, Category.id_comp, smul_smul, pow_succ']
      rw [e]
      exact imageSubobject_comp_le _ _))

end CategoryTheory

namespace TopCat
variable {X : TopCat.{0}} {R : Type} [Ring R] [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{0} R))]

/-- Auxiliary: `(S, L)`-constructibility with `L` a datum of `R`-sheaves killed by `ℓ`, tested
`R`-linearly: bounded, each `ℓⁱHʲK/ℓⁱ⁺¹HʲK` constructible as a sheaf of `R`-modules. The printed
notion, which tests over `ℤ/ℓ`, is `IsEllAdicConstructibleModEll`. Not claimed: that the two agree
for `R = ℤ/ℓⁿ`.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §2.2.13 (auxiliary; the printed notion is
`ConstructibilityDatum.IsEllAdicConstructibleModEll`).
Catalogue: rt-con-constructibility-perversity-t-structure-z-ell-n-modules. -/
def ConstructibilityDatum.IsEllAdicConstructible (D : ConstructibilityDatum R X) (ℓ : ℕ)
    (K : DerivedCategory (X.Sheaf (ModuleCat.{0} R))) : Prop :=
  (∀ s l, (ℓ : ℤ) • 𝟙 (D.sheaf s l) = 0) ∧ DerivedCategory.TStructure.t.bounded K ∧
    ∀ (j : ℤ) (i : ℕ),
      D.IsConstructible (ellAdicGraded ℓ i ((DerivedCategory.homologyFunctor _ j).obj K))

/-- `K ∈ D(X, R)` is `(S, L)`-constructible, `L` a datum of locally constant irreducible sheaves of
`ℤ/ℓ`-modules: `K` is bounded and each `ℓⁱHʲK/ℓⁱ⁺¹HʲK` is `(S, L)`-constructible as a sheaf of
`ℤ/ℓ`-modules: its underlying sheaf of abelian groups is that of an `(S, L)`-constructible sheaf
of `ℤ/ℓ`-modules (restriction of scalars along `ℤ → R` and `ℤ → ℤ/ℓ`). `X` is a topological
space: the étale site of BBD §2.2.10–2.2.13 is not covered. Not claimed: `R` finite over `ℤ/ℓⁿ`
and `ℓ` prime are not required here.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §2.2.13.
Catalogue: rt-con-constructibility-perversity-t-structure-z-ell-n-modules. -/
def ConstructibilityDatum.IsEllAdicConstructibleModEll {ℓ : ℕ}
    (D : ConstructibilityDatum (ZMod ℓ) X) (K : DerivedCategory (X.Sheaf (ModuleCat.{0} R))) :
    Prop :=
  DerivedCategory.TStructure.t.bounded K ∧ ∀ (j : ℤ) (i : ℕ),
    ∃ G : X.Sheaf (ModuleCat.{0} (ZMod ℓ)), D.IsConstructible G ∧
      Nonempty ((sheafCompose _
          (ModuleCat.restrictScalars.{0} (Int.castRingHom (ZMod ℓ)))).obj G ≅
        (sheafCompose _ (ModuleCat.restrictScalars.{0} (Int.castRingHom R))).obj
          (ellAdicGraded ℓ i
            ((DerivedCategory.homologyFunctor (X.Sheaf (ModuleCat.{0} R)) j).obj K)))

/-- An object of `D^b_ctf(X, ℤ_ℓ)`: bounded complexes `K ⊗ ℤ/ℓⁿ` of flat `ℤ/ℓⁿ`-sheaves with
constructible cohomology (local systems on the strata of one finite stratification) and
surjections `K ⊗ ℤ/ℓⁿ⁺¹ → K ⊗ ℤ/ℓⁿ` of kernel `ℓⁿ(K ⊗ ℤ/ℓⁿ⁺¹)`. Ours is the classical-topology
analogue only: sheaves on a topological space, not on the étale site of a scheme; a strict
representative system, not an object of the 2-limit `2-lim proj D^b_ctf(X, ℤ/ℓⁿ)` of (2.2.14.1);
objects only, without morphisms. Not claimed: that every object of that 2-limit has such a
representative, nor that `ℓ` is prime.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §2.2.14, (2.2.14.1) (the defining passage).
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §2.2.16.
Catalogue: rt-con-functor-h-reduction-mod-ell-n-d-b-ctf. -/
structure LAdicComplex (ℓ : ℕ) (X : TopCat.{0}) where
  /-- The component `K ⊗ ℤ/ℓⁿ`. -/ reduction : ℕ → CochainComplex (X.Sheaf (ModuleCat.{0} ℤ)) ℤ
  /-- `K ⊗ ℤ/ℓⁿ⁺¹ → K ⊗ ℤ/ℓⁿ`. -/ transition : ∀ n, reduction (n + 1) ⟶ reduction n
  torsion : ∀ n, ((ℓ : ℤ) ^ n) • 𝟙 (reduction n) = 0
  epi_transition : ∀ n p, Epi ((transition n).f p)
  kernelSubobject_transition : ∀ n p, kernelSubobject ((transition n).f p) =
    imageSubobject (((ℓ : ℤ) ^ n) • 𝟙 ((reduction (n + 1)).X p))
  flat : ∀ n p k, k ≤ n → kernelSubobject (((ℓ : ℤ) ^ k) • 𝟙 ((reduction n).X p)) =
    imageSubobject (((ℓ : ℤ) ^ (n - k)) • 𝟙 ((reduction n).X p))
  bounded : ∃ a b : ℤ, ∀ n p, p < a ∨ b < p → IsZero ((reduction n).X p)
  constructible : ∃ S : X.Stratification, Finite S.ι ∧ ∀ n (i : ℤ) (s : S.ι),
    ((reduction n).homology i).IsLocalSystemOn (S.stratum s)

namespace LAdicComplex
variable {ℓ : ℕ} {X : TopCat.{0}} (K : LAdicComplex ℓ X)

/-- The projective system `n ↦ Hⁱ(K ⊗ ℤ/ℓⁿ)` with the transition maps induced on cohomology.
Ours is the classical topology and strict systems, on objects only: no morphisms of systems, so
`K ↦ Hⁱ` is not a functor here.
By (2.2.16.1) the system need not be `Hⁱ(K) ⊗ ℤ/ℓⁿ`: a `Tor₁` term intervenes.
Not claimed: that the system is AR-`ℓ`-adic constructible.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §2.2.16.
Catalogue: rt-con-functor-h-reduction-mod-ell-n-d-b-ctf. -/
noncomputable def cohomologySystem (i : ℤ) : ℕᵒᵖ ⥤ X.Sheaf (ModuleCat.{0} ℤ) :=
  Functor.ofOpSequence (X := fun n => (K.reduction n).homology i)
    fun n => HomologicalComplex.homologyMap (K.transition n) i

/-- `Hⁱ(K) = lim_n Hⁱ(K ⊗ ℤ/ℓⁿ)`, our stand-in for the functor `H` of BBD, on objects.
Ours is the literal limit in sheaves of abelian groups on a topological space (classical topology,
strict systems), on objects only; not an object of the category of constructible `ℤ_ℓ`-sheaves.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §2.2.16.
Catalogue: rt-con-functor-h-reduction-mod-ell-n-d-b-ctf. -/
noncomputable def cohomology (i : ℤ) : X.Sheaf (ModuleCat.{0} ℤ) :=
  limit (K.cohomologySystem i)

end LAdicComplex

end TopCat

namespace CategoryTheory
variable (K E : Type*) [CommRing K] [Ring E] [Algebra K E] (C : Type*) [Category C]
  [Preadditive C] [Linear K C]

/-- An object `X` of a `K`-linear category with a `K`-algebra map `E → End X`.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §2.2.18.
Catalogue: rt-con-e-lambda-sheaves-forgetful-equivalence-q-ell-sheaves-carryin. -/
structure WithAlgebraAction where
  /-- The underlying object. -/ obj : C
  /-- The `E`-action. -/ action : E →ₐ[K] End obj

namespace WithAlgebraAction
variable {K E C}

/-- An `E`-equivariant morphism.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §2.2.18.
Catalogue: rt-con-e-lambda-sheaves-forgetful-equivalence-q-ell-sheaves-carryin. -/
@[ext] structure Hom (X Y : WithAlgebraAction K E C) where
  /-- The underlying morphism. -/ hom : X.obj ⟶ Y.obj
  comm : ∀ e, X.action e ≫ hom = hom ≫ Y.action e

/-- The category of objects with an `E`-action.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §2.2.18.
Catalogue: rt-con-e-lambda-sheaves-forgetful-equivalence-q-ell-sheaves-carryin. -/
instance : Category (WithAlgebraAction K E C) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, fun e => by rw [Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.hom ≫ g.hom, fun e => by
    rw [← Category.assoc, f.comm, Category.assoc, g.comm, Category.assoc]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

variable (K E C) in
/-- The forgetful functor `u` to the underlying category.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §2.2.18.
Catalogue: rt-con-e-lambda-sheaves-forgetful-equivalence-q-ell-sheaves-carryin. -/
def forget : WithAlgebraAction K E C ⥤ C where
  obj X := X.obj
  map f := f.hom

end WithAlgebraAction

end CategoryTheory

namespace Padic
variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The finite extensions `E` of `ℚ_ℓ` inside `ℚ̄_ℓ`, ordered by inclusion.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §2.2.18, unnumbered.
Catalogue: rt-con-d-b-c-inductive-limit-finite-extensions. -/
abbrev FiniteExtension :=
  {E : IntermediateField (Padic ℓ) (AlgebraicClosure (Padic ℓ)) // FiniteDimensional (Padic ℓ) E}

variable {ℓ}

/-- `D^b_c(X, ℚ̄_ℓ)`: the colimit over the finite extensions `E` of a system `E ↦ D^b_c(X, E_λ)`.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §2.2.18, unnumbered.
Catalogue: rt-con-d-b-c-inductive-limit-finite-extensions. -/
noncomputable def FiniteExtension.colimitCategory (F : FiniteExtension ℓ ⥤ Cat.{v, u})
    [HasColimit F] : Cat.{v, u} :=
  colimit F

end Padic
