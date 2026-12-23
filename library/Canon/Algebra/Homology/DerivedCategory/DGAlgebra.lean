import Canon.Algebra.Homology.DerivedCategory.Basic
import Canon.CategoryTheory.Presentable.DGCategory.Conventions
import Canon.Algebra.Lie.Extension.Cocycle
import Canon.RepresentationTheory.HarishChandraModule.Profinite
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.RepresentationTheory.Homological.Resolution

open CategoryTheory Limits MonoidalCategory Opposite Simplicial
universe v u

namespace CategoryTheory.Mod
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : MorphismProperty C) (A : C)
  [MonObj A]

/-- The weak equivalences of `A`-modules: maps whose underlying map lies in `W` (quasi-isos).
See more: Bezrukavnikov–Finkelberg, *Equivariant Satake category and Kostant–Whittaker reduction*,
p. 7, prose.
Catalogue: rt-def-derived-category-dg-algebra-perfect-complexes. -/
abbrev weakEquivalences : MorphismProperty (Mod C A) :=
  W.inverseImage (Mod.forget A)

/-- The localisation `Mod_A[W⁻¹]` of `A`-modules at the weak equivalences (`D(A)`).
See more: Bezrukavnikov–Finkelberg, *Equivariant Satake category and Kostant–Whittaker reduction*,
p. 7, prose.
Catalogue: rt-def-derived-category-dg-algebra-perfect-complexes. -/
abbrev Localized : Type (max u v) :=
  (weakEquivalences W A).Localization

/-- The thick closure of `S`: the smallest class containing `S`, two-out-of-three for short exact
sequences of modules, closed under retracts in `Mod_A[W⁻¹]` (so under `W` and summands).
See more: Bezrukavnikov–Finkelberg, *Equivariant Satake category and Kostant–Whittaker reduction*,
p. 7, prose.
Catalogue: rt-def-derived-category-dg-algebra-perfect-complexes. -/
def thickClosure [HasZeroMorphisms C] (S : ObjectProperty (Mod C A)) : ObjectProperty (Mod C A) :=
  fun M => ∀ P : ObjectProperty (Mod C A), S ≤ P →
    (∀ {M₁ M₂ M₃ : Mod C A} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) (w : f.hom ≫ g.hom = 0),
      (ShortComplex.mk f.hom g.hom w).ShortExact →
        (P M₁ → P M₃ → P M₂) ∧ (P M₁ → P M₂ → P M₃) ∧ (P M₂ → P M₃ → P M₁)) →
    (∀ {M N : Mod C A}, Retract ((weakEquivalences W A).Q.obj M) ((weakEquivalences W A).Q.obj N) →
      P N → P M) → P M

end CategoryTheory.Mod

namespace DGAlgebra
variable (k : Type u) [CommRing k]

/-- The derived category `D(A)` of a dg-algebra `A`: dg-modules localised at quasi-isomorphisms.
See more: Bezrukavnikov–Finkelberg, *Equivariant Satake category and Kostant–Whittaker reduction*,
p. 7, prose.
Catalogue: rt-def-derived-category-dg-algebra-perfect-complexes. -/
abbrev DerivedCategory (A : CochainComplex (ModuleCat.{u} k) ℤ) [MonObj A] : Type (u + 1) :=
  Mod.Localized (HomologicalComplex.quasiIso _ _) A

/-- The perfect complexes `D_perf(A) ⊂ D(A)`: objects isomorphic to a module in the thick closure
of the free module `A`.
See more: Bezrukavnikov–Finkelberg, *Equivariant Satake category and Kostant–Whittaker reduction*,
p. 7, prose.
Catalogue: rt-def-derived-category-dg-algebra-perfect-complexes. -/
def perfect (A : CochainComplex (ModuleCat.{u} k) ℤ) [MonObj A] :
    ObjectProperty (DerivedCategory k A) := fun X =>
  ∃ M, Mod.thickClosure (HomologicalComplex.quasiIso _ _) A (· = Mod.regular A) M ∧
    Nonempty ((Mod.weakEquivalences _ A).Q.obj M ≅ X)

variable (H : Type u) [Group H]

/-- The coefficients of the discrete equivariant derived category: all `k`-linear representations
of `H` taken as an abstract group (not the rational representations of an algebraic group).
See more: UNPRINTED (no printed source is quoted for this discrete notion).
Catalogue: rt-def-derived-category-dg-algebra-perfect-complexes. -/
abbrev Coefficients : Type (u + 1) := Rep.{u} k H

/-- The discrete equivariant derived category of a monoid `A` in complexes over `Coefficients k H`:
equivariant dg-modules localised at the quasi-isomorphisms, with `H` an abstract group and
coefficients all of `Rep k H`. NOT Bezrukavnikov–Finkelberg's `D^H(A)`
(§2.7) for an algebraic
group `H`: already for `H = ℂˣ` the unit has a non-split self-extension, and Hom computes
discrete-group cohomology (not proved here: `H³(SL₂(ℂ)^δ; ℂ) ≠ 0`, while rational cohomology vanishes).
See more: UNPRINTED (no printed source is quoted for this discrete notion).
Catalogue: rt-def-derived-category-dg-algebra-perfect-complexes. -/
abbrev DiscreteEquivariantDerivedCategory (A : CochainComplex (Coefficients k H) ℤ) [MonObj A] :
    Type (u + 1) :=
  Mod.Localized (HomologicalComplex.quasiIso _ _) A

/-- The discrete equivariant perfect complexes in `DiscreteEquivariantDerivedCategory k H A`: the
thick closure of the free modules `A ⊗ ρ` on representations `ρ` of the abstract group `H`
finitely generated and projective over `k`, placed in degree `0` (so they are `D_perf(A)` for
trivial `H`, also when `k` is not a field). NOT Bezrukavnikov–Finkelberg's `D^H_perf(A)`
(§2.7) for
an algebraic group `H` (see `DiscreteEquivariantDerivedCategory`).
See more: UNPRINTED (no printed source is quoted for this discrete notion).
Catalogue: rt-def-derived-category-dg-algebra-perfect-complexes. -/
def equivariantPerfect (A : CochainComplex (Rep.{u} k H) ℤ) [MonObj A] :
    ObjectProperty (DiscreteEquivariantDerivedCategory k H A) := fun X =>
  ∃ M, Mod.thickClosure (HomologicalComplex.quasiIso _ _) A (fun F => ∃ ρ : Rep.{u} k H,
      Module.Finite k ρ ∧ Module.Projective k ρ ∧
        F = (Mod.free A).obj ((HomologicalComplex.single _ _ 0).obj ρ)) M ∧
    Nonempty ((Mod.weakEquivalences _ A).Q.obj M ≅ X)

end DGAlgebra

namespace SimplicialObject
variable {C : Type v} [Category.{u} C] [HasCoproducts.{u} C] (Γ : Type u) [Group Γ]

/-- `EΓ`, the contractible simplicial set with free `Γ`-action, `[n] ↦ Γⁿ⁺¹`, as a functor on `BΓ`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §11.3(i), footnote 93.
Catalogue: rt-con-explicit-model-derived-1-coinvariants. -/
noncomputable def universalCover : SingleObj Γ ⥤ SimplicialObject (Type u) :=
  (classifyingSpaceUniversalCover Γ ⋙ (Action.functorCategoryEquivalence _ Γ).functor).flip

/-- `P ⊗ EΓ` for a simplicial object `P` with `Γ`-action: `[n] ↦ ∐_{Γⁿ⁺¹} Pₙ`, diagonal action.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §11.3(i), footnote 93.
Catalogue: rt-con-explicit-model-derived-1-coinvariants. -/
noncomputable def tensorUniversalCover (P : SingleObj Γ ⥤ SimplicialObject C) :
    SingleObj Γ ⥤ SimplicialObject C :=
  P.prod' (universalCover Γ) ⋙
    Functor.uncurry.obj ((Functor.whiskeringRight₂ _ _ _ _).obj sigmaConst)

/-- The model `(P ⊗ EΓ)_Γ` of the derived `Γ`-coinvariants: the (levelwise) colimit over `BΓ`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §11.3(i), footnote 93.
Catalogue: rt-con-explicit-model-derived-1-coinvariants. -/
noncomputable def coinvariantsModel [HasColimitsOfShape (SingleObj Γ) C]
    (P : SingleObj Γ ⥤ SimplicialObject C) : SimplicialObject C :=
  colimit (tensorUniversalCover Γ P)

variable (k : Type u) [CommRing k] {Γ}

/-- A free resolution of a simplicial commutative `k`-algebra `O` with `Γ`-action: a `Γ`-map
`π : P ⟶ O`, a quasi-isomorphism on Moore complexes, `Pₙ` polynomial on generators `gen n`
preserved by the degeneracies.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §11.3(i), footnote 93.
Catalogue: rt-con-explicit-model-derived-1-coinvariants. -/
structure FreeResolution (O : SingleObj Γ ⥤ SimplicialObject (CommAlgCat.{u} k)) where
  P : SingleObj Γ ⥤ SimplicialObject (CommAlgCat.{u} k)
  π : P ⟶ O
  quasiIso : QuasiIso ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} k)).map
    (Functor.whiskerRight (π.app (SingleObj.star Γ))
      (forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k) ⋙ forget₂ (AlgCat.{u} k) (ModuleCat.{u} k))))
  gen (n : ℕ) : Type u
  equiv (n : ℕ) : MvPolynomial (gen n) k ≃ₐ[k] (P.obj (SingleObj.star Γ)) _⦋n⦌
  σGen {n : ℕ} (i : Fin (n + 1)) : gen n → gen (n + 1)
  σ_equiv {n : ℕ} (i : Fin (n + 1)) (x : gen n) : ((P.obj (SingleObj.star Γ)).σ i).hom
    (equiv n (MvPolynomial.X x)) = equiv (n + 1) (MvPolynomial.X (σGen i x))

/-- The derived `Γ`-coinvariants of `O`, modelled as `(P ⊗ EΓ)_Γ` for a free resolution `P ⟶ O`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §11.3(i), footnote 93.
Catalogue: rt-con-explicit-model-derived-1-coinvariants. -/
noncomputable def FreeResolution.derivedCoinvariants
    {O : SingleObj Γ ⥤ SimplicialObject (CommAlgCat.{u} k)} (R : FreeResolution k O) :
    SimplicialObject (CommAlgCat.{u} k) :=
  have := hasColimitsOfSizeShrink.{u, 0, u, u} (CommAlgCat.{u} k)
  coinvariantsModel Γ R.P

end SimplicialObject
