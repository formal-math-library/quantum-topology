import Canon.AlgebraicGeometry.Perverse.Constructible
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.Topology.KrullDimension

universe w u

open CategoryTheory Limits Set

noncomputable section

namespace TopCat.Sheaf

variable {Y : TopCat.{u}} (R : Type u) [Ring R]

/-- The sheaf `Γ_S(F)` of sections of `F` with support in a subset `S ⊆ Y`: the kernel of the
unit `F ⟶ j_* j^* F` of the adjunction between inverse and direct image along the inclusion
`j : Sᶜ ↪ Y`, i.e. the sections whose germs vanish at every point outside `S`. For `S` closed
this is the classical `Γ_S`; for `S` locally closed, closed in an open `U`, its restriction to
`U` is `Γ_S` of `F|_U` (not proved here).

See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0, unnumbered prose, pdf p. 10.
Catalogue: rt-def-perverse-sheaf-3. -/
def sectionsSupportedIn (S : Set Y) : Y.Sheaf (ModuleCat.{u} R) ⥤ Y.Sheaf (ModuleCat.{u} R) :=
  kernel (pullbackPushforwardAdjunction (ModuleCat.{u} R)
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (Sᶜ : Set Y) ⟶ Y)).unit

/-- `Γ_S` is additive: it is a subfunctor (the kernel of a natural transformation) of the
identity, so it sends sums of morphisms to sums.

See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0, unnumbered prose, pdf p. 10.
Catalogue: rt-def-perverse-sheaf-3. -/
instance sectionsSupportedIn_additive (S : Set Y) : (sectionsSupportedIn R S).Additive where
  map_add {F G f g} := by
    let η := (pullbackPushforwardAdjunction (ModuleCat.{u} R)
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (Sᶜ : Set Y) ⟶ Y)).unit
    change (kernel η).map (f + g) = (kernel η).map f + (kernel η).map g
    rw [← cancel_mono ((kernel.ι η).app G)]
    simp only [Preadditive.add_comp, NatTrans.naturality, Functor.id_map, Preadditive.comp_add]

variable [HasDerivedCategory.{w} (Y.Sheaf (ModuleCat.{u} R))]

/-- Local cohomology `RΓ_S : D⁺(Y) ⥤ D⁺(Y)` with supports in a subset `S ⊆ Y`: the right derived
functor of `Γ_S` (`sectionsSupportedIn`), computed by injective resolutions.

See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0, unnumbered prose, pdf p. 10.
Catalogue: rt-def-perverse-sheaf-3. -/
def localCohomology (S : Set Y) :
    DerivedCategory.Plus (Y.Sheaf (ModuleCat.{u} R)) ⥤
      DerivedCategory.Plus (Y.Sheaf (ModuleCat.{u} R)) :=
  (sectionsSupportedIn R S).rightDerivedFunctorPlus

/-- The `i`-th cohomology sheaf with supports in `S`, `Hⁱ_S(K)`, of a bounded-below complex `K`:
the `i`-th cohomology sheaf of `RΓ_S K`, restricted (inverse image) to `S`; a sheaf on `S`. For
`S` locally closed it agrees with `Hⁱ(i^! K)` (not proved here), `i : S ↪ Y`.

See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0, unnumbered prose, pdf p. 10.
Catalogue: rt-def-perverse-sheaf-3. -/
def localCohomologySheaf (S : Set Y) (K : DerivedCategory.Plus (Y.Sheaf (ModuleCat.{u} R)))
    (i : ℤ) : (TopCat.of S).Sheaf (ModuleCat.{u} R) :=
  ((DerivedCategory.homologyFunctor _ i).obj
    (DerivedCategory.Plus.ι.obj ((localCohomology R S).obj K))).restrictSubset S

end TopCat.Sheaf

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{0}} (s : X ⟶ Spec (.of ℂ)) (k : Type) [Field k]
  [HasDerivedCategory.{w} ((TopCat.of (ComplexPoints X s)).Sheaf (ModuleCat.{0} k))]

/-- A perverse sheaf (middle perversity) on `X`: an object `K` of `D^b_c(X(ℂ), k)` such that every
irreducible subvariety `Z` of `X` (an irreducible locally closed subset), of dimension `d`,
admits a Zariski open `V ⊆ Z` dense in `Z` with
(b'') `Hⁱ(K)|_{V(ℂ)} = 0` for `i > -d`, and
(c'') `Hⁱ_{V(ℂ)}(K) = 0` for `i < -d` (cohomology sheaves with supports in `V(ℂ)`).
`Z = X` is not excluded. Here `X` is any scheme over `ℂ` and `k` any field; the source takes `X` a
complex algebraic variety and `k = ℚ`.
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0, unnumbered prose, pdf p. 10 (p. 9).
Catalogue: rt-def-perverse-sheaf-3. -/
def IsPerverseSheaf : ObjectProperty (BoundedAnalyticConstructibleDerivedCategory.{w} s k) :=
  fun K => ∀ Z : Set X, IsLocallyClosed Z → IsIrreducible Z → ∀ d : ℕ,
    topologicalKrullDim Z = d → ∃ V : Set X, V ⊆ Z ∧ IsOpen (Subtype.val ⁻¹' V : Set Z) ∧
      Z ⊆ closure V ∧
      (∀ i : ℤ, -(d : ℤ) < i → IsZero
        (((DerivedCategory.homologyFunctor _ i).obj K.obj).restrictSubset (analyticPreimage s V)))
      ∧ ∀ i : ℤ, i < -(d : ℤ) → IsZero (TopCat.Sheaf.localCohomologySheaf k
        (analyticPreimage s V) ⟨K.obj, K.property.1.1⟩ i)

/-- The category of perverse sheaves on `X`: the full subcategory of `D^b_c(X(ℂ), k)` on the
objects satisfying the support and co-support conditions (b'') and (c'').
See more: Beilinson–Bernstein–Deligne, Faisceaux pervers, §0, unnumbered prose, pdf p. 10 (p. 9).
Catalogue: rt-def-perverse-sheaf-3. -/
abbrev PerverseSheaf := (IsPerverseSheaf.{w} s k).FullSubcategory

end AlgebraicGeometry.Scheme
