import Canon.AlgebraicGeometry.EtaleCohomology.Cohomology
import Canon.AlgebraicGeometry.EtaleCohomology.Divisor
import Canon.AlgebraicGeometry.EtaleCohomology.Morphism
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Sites.Point.Category
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

universe w u u' v'

open CategoryTheory Limits Opposite Abelian TopologicalSpace

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] {U X S : Scheme.{u}}

/-- *Étale cohomology with compact support* `H^r_c(U, F) = H^r(X, j_! F)` of a sheaf `F` on
`U_et`, `U` a `k`-scheme `f : U → Spec k`, for a completion `j : U ↪ X` over `k` (`X` a complete
variety containing `U` as a dense open subvariety, `g ∘ j = f`).
Original citation: Milne, Lectures on Étale Cohomology, Definition 18.1.
See more: Stacks Project, Tags 0GJZ and 0F7H; Anschütz, Lecture notes on étale cohomology.
Catalogue: nt-def-tale-cohomology-with-compact-support. -/
noncomputable def Hom.etaleCohomologyCompactSupport {f : U ⟶ Spec (.of k)} (j : U ⟶ X)
    (g : X ⟶ Spec (.of k)) [IsOpenImmersion j] [IsCompletion j g] (_hj : j ≫ g = f)
    [∀ P : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, j.etaleCompose.op.HasLeftKanExtension P] (r : ℕ) :
    Sheaf U.smallEtaleTopology AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  j.etaleExtensionByZero AddCommGrpCat.{u} ⋙ X.etaleCohomology r

/-- The *higher direct image with proper support* `R^r π_! F = R^r p_*(j_! F)` of a sheaf `F` on
`U_et`, for a compactification `π = p ∘ j` of `π : U → S`: `j : U ↪ X` an open immersion with
dense image and `p : X → S` proper (Nagata's theorem provides one for `π` separated of finite type).
Original citation: Milne, Lectures on Étale Cohomology, §18.
See more: Stacks Project, Tag 0F7H; Anschütz, Lecture notes on étale cohomology, Definition 11.2.
Catalogue: nt-con-higher-direct-image-with-proper-support. -/
noncomputable def Hom.etaleHigherDirectImageProperSupport {π : U ⟶ S} (j : U ⟶ X) (p : X ⟶ S)
    [IsOpenImmersion j] [IsProper p] (_hj : j ≫ p = π) (_hd : DenseRange j)
    [∀ P : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, j.etaleCompose.op.HasLeftKanExtension P] (r : ℕ) :
    Sheaf U.smallEtaleTopology AddCommGrpCat.{u} ⥤ Sheaf S.smallEtaleTopology AddCommGrpCat.{u} :=
  j.etaleExtensionByZero AddCommGrpCat.{u} ⋙ p.etaleHigherDirectImage r

/-- The pairing `H^r(X, j_! F) × Ext^s(F, G) → H^{r+s}(X, j_! G)`: an extension
`0 → G → E₁ → ⋯ → E_s → F → 0` on `U` goes under the exact functor `j_!` to
`0 → j_! G → j_! E₁ → ⋯ → j_! F → 0`, whose iterated boundary map is the Yoneda product with its
class. `H^r(X, -)` is `Ext^r(ℤ, -)` (`Sheaf.H`); Milne has `G = μ_n` and
`H^r(X, j_! F) = H^r_c(U, F)`.
Original citation: Milne, Lectures on Étale Cohomology, §14.
See more: Beaudry and Campbell, A guide for computing stable homotopy groups, arXiv:1801.07530, 4.2;
Rognes, Spectral Sequences, Definition 11.8.1; Stacks Project, Tag 06XT.
Catalogue: nt-con-the-pairing-h-r-x-j-f-ext-s-f-n-h-r-s-x-j-n-via-splicing. -/
noncomputable def Hom.extensionByZeroPairing (j : U ⟶ X) [IsOpenImmersion j]
    [∀ P : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, j.etaleCompose.op.HasLeftKanExtension P]
    [(j.etaleExtensionByZero AddCommGrpCat.{u}).Additive]
    [PreservesFiniteLimits (j.etaleExtensionByZero AddCommGrpCat.{u})]
    [PreservesFiniteColimits (j.etaleExtensionByZero AddCommGrpCat.{u})]
    [HasExt.{w} (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})]
    [HasExt.{w} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    {F G : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}} {r s : ℕ}
    (a : Ext.{w} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift ℤ)))
      ((j.etaleExtensionByZero AddCommGrpCat.{u}).obj F) r) (e : Ext.{w} F G s) :
    Ext.{w} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift ℤ)))
      ((j.etaleExtensionByZero AddCommGrpCat.{u}).obj G) (r + s) :=
  a.comp (e.mapExactFunctor (j.etaleExtensionByZero AddCommGrpCat.{u})) rfl

/-- The *cospecialization map* `F_{x̄₀} → F_{x̄₁}` of a presheaf `F` on `X_et` for a
cospecialization datum `σ : x̄₁ ⟶ x̄₀` (for each étale neighbourhood `(V, v)` of `x̄₀` a lift
`σ(v) : x̄₁ → V`, compatible with maps of neighbourhoods): the germ of `s ∈ F(V)` at `(V, v)` goes
to its germ at `(V, σ(v))`. For `F = 𝔾_a` it is a map `O_{X,x̄₀} → O_{X,x̄₁}`.
Original citation: Milne, Lectures on Étale Cohomology, §20.
See more: Stacks Project, Tag 0GJ2.
Catalogue: nt-con-cospecialization-map. -/
noncomputable def cospecializationMap {A : Type u'} [Category.{v'} A] [HasColimitsOfSize.{u, u} A]
    {x₀ x₁ : X.GeometricPoint} (σ : pointSmallEtale x₁.hom ⟶ pointSmallEtale x₀.hom)
    (P : X.Etaleᵒᵖ ⥤ A) :
    (pointSmallEtale x₀.hom).presheafFiber.obj P ⟶ (pointSmallEtale x₁.hom).presheafFiber.obj P :=
  σ.presheafFiber.app P

/-- A `k`-scheme `f : X → Spec k` *can be lifted to characteristic zero*: there are a discrete
valuation ring `R` whose field of fractions has characteristic `0` and whose residue field is `k`
(a surjection `φ : R → k`), and a proper smooth `π : 𝔛 → Spec R` whose special fibre
`𝔛 ×_R Spec k` is `X` over `k`.
Original citation: Milne, Lectures on Étale Cohomology, §20.
See more: Liedtke, Algebraic surfaces in positive characteristic, arXiv:0912.4291, 11.3.
Catalogue: nt-def-lifting-to-characteristic-zero. -/
def IsLiftableToCharZero (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
    (_ : CharZero (FractionRing R)) (φ : R →+* k) (_ : Function.Surjective φ) (𝔛 : Scheme.{u})
    (π : 𝔛 ⟶ Spec (.of R)) (_ : IsProper π) (_ : Smooth π)
    (e : X ≅ pullback π (Spec.map (CommRingCat.ofHom φ))), e.hom ≫ pullback.snd _ _ = f

end AlgebraicGeometry.Scheme
