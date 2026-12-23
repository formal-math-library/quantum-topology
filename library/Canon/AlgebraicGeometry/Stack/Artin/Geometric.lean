import Canon.AlgebraicGeometry.AlgebraicSpace.Basic
import Canon.AlgebraicGeometry.Stack.Artin
import Canon.AlgebraicGeometry.Stack.Artin.Truncated
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Noetherian

universe w u

open CategoryTheory Limits Opposite MonoidalCategory

namespace AlgebraicGeometry

namespace ArtinStack

variable {S : Scheme.{u}}

/-- The diagonal of `[U/R]` base-changed to the atlas: `(tgt, src) : R → U ×_S U`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, §4.1.9.
Catalogue: rt-def-quasi-compactness-quasi-separatedness-k-artin-stacks-k-repre. -/
noncomputable abbrev diagonal (𝒳 : ArtinStack S) : 𝒳.arr ⟶ pullback 𝒳.toBase 𝒳.toBase :=
  pullback.lift 𝒳.tgt 𝒳.src 𝒳.src_toBase.symm

/-- An Artin stack `[U/R]` is quasi-compact if some quasi-compact open `V ⊆ U` meets every
`R`-orbit: every point of `U` is the target of an arrow whose source lies in `V`. Then `V` (a
finite union of affines, so the source of a smooth surjection from an affine scheme) is a smooth
atlas, which is GR's definition; conversely an affine smooth atlas gives such a `V`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, §4.1.9.
Catalogue: rt-def-quasi-compactness-quasi-separatedness-k-artin-stacks-k-repre. -/
def IsQuasiCompact (𝒳 : ArtinStack S) : Prop :=
  ∃ V : 𝒳.obj.Opens, IsCompact (V : Set 𝒳.obj) ∧
    ∀ x : 𝒳.obj, ∃ r : 𝒳.arr, 𝒳.src r ∈ V ∧ 𝒳.tgt r = x

/-- An Artin stack `[U/R]` is quasi-separated if its diagonal, represented on the atlas by
`(tgt, src) : R → U ×_S U`, is quasi-compact (GR's `0`-quasi-separatedness) and quasi-separated
(GR's `1`-quasi-separatedness). Both conditions are smooth-local on `U ×_S U`. GR's levels `≥ 2` ask
for iterated diagonals of a morphism of schemes to be quasi-compact, and these are isomorphisms.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 2, §4.1.9.
Catalogue: rt-def-quasi-compactness-quasi-separatedness-k-artin-stacks-k-repre. -/
structure IsQuasiSeparated (𝒳 : ArtinStack S) : Prop where
  quasiCompact_diagonal : QuasiCompact 𝒳.diagonal
  quasiSeparated_diagonal : QuasiSeparated 𝒳.diagonal

end ArtinStack

namespace Scheme

/-- A complex `K` of `O_Y`-modules is *perfect* if, locally on `Y`, it is represented by a finite
complex of free modules of finite rank. Every point `y` has an open `U ∋ y` and a bounded complex
`E` of finite free `O_U`-modules with a roof of quasi-isomorphisms `E ← L → K|_U`, i.e.
`K|_U ≅ E` in `D(O_U)` (Stacks, Tag 08C4). On the empty scheme every complex is perfect.
See more: Gaitsgory, Recent progress in geometric Langlands theory (Séminaire Bourbaki), §3.2.4.
Catalogue: rt-def-perfect-complex-6. -/
def IsPerfectComplex (Y : Scheme.{u}) : ObjectProperty (CochainComplex Y.Modules ℤ) := fun K =>
  ∀ y : Y, ∃ (U : Y.Opens) (_ : y ∈ U) (E L : CochainComplex U.toScheme.Modules ℤ) (p : L ⟶ E)
    (q : L ⟶ ((Modules.restrictFunctor U.ι).mapHomologicalComplex _).obj K),
    QuasiIso p ∧ QuasiIso q ∧ (∃ a b : ℤ, ∀ n, (n < a ∨ b < n) → IsZero (E.X n)) ∧
      ∀ n, ∃ (I : Type u) (_ : Finite I),
        Nonempty (E.X n ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) I)

/-- `Perf(Y)`: the full subcategory of the derived category `D(O_Y)` on the objects isomorphic to
`Q K` for a perfect complex `K`. Its morphisms are derived morphisms, so a quasi-isomorphism of
perfect complexes becomes an isomorphism in `Perf(Y)`.
See more: Gaitsgory, Recent progress in geometric Langlands theory (Séminaire Bourbaki), §3.2.4.
Catalogue: rt-def-perfect-complex-6. -/
abbrev Perf (Y : Scheme.{u}) [HasDerivedCategory.{w} Y.Modules] : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun K : DerivedCategory Y.Modules =>
    ∃ L : CochainComplex Y.Modules ℤ, Y.IsPerfectComplex L ∧ Nonempty (DerivedCategory.Q.obj L ≅ K)

end Scheme

/-- A *finite-type quotient model* `X̄ = X_n^l / G_N` over `S`: a smooth affine group scheme
`G_N` over `S` (BZSV's finite-dimensional quotient of `G_O`, through which `G_O` acts) and an
`S`-scheme `X_n^l` of finite type with a `G_N`-action. The Artin stack `X̄` is the quotient
`[X_n^l / G_N]`, presented by the action groupoid `G_N ×_S X_n^l ⇉ X_n^l` (`ArtinStack.quotient`).
`G_N` is smooth and affine, so positive-dimensional groups such as `𝔾ₘ` are allowed.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §7.3.3, prose.
Catalogue: rt-con-finite-type-artin-stack-models-x-n-l-shv-n-l. -/
structure FiniteTypeQuotientModel (S : Scheme.{u}) where
  /-- The group `G_N`. -/
  group : Over S
  [grpObj : GrpObj group]
  /-- The finite-type scheme `X_n^l`. -/
  space : Over S
  /-- The action of `G_N` on `X_n^l`. -/
  [modObj : ModObj group space]
  smooth_group : Smooth group.hom
  isAffineHom_group : IsAffineHom group.hom
  locallyOfFiniteType_space : LocallyOfFiniteType space.hom
  quasiCompact_space : QuasiCompact space.hom

attribute [instance] FiniteTypeQuotientModel.grpObj FiniteTypeQuotientModel.modObj

variable {S : Scheme.{u}}

/-- The Artin stack `X̄ = [X_n^l / G_N]` of a finite-type quotient model: the quotient stack of
the action of `G_N` on `X_n^l`, presented by the action groupoid `G_N ×_S X_n^l ⇉ X_n^l`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §7.3.3, prose.
Catalogue: rt-con-finite-type-artin-stack-models-x-n-l-shv-n-l. -/
noncomputable abbrev FiniteTypeQuotientModel.toArtinStack (M : FiniteTypeQuotientModel S) :
    ArtinStack S :=
  ArtinStack.quotient M.group M.space M.smooth_group

/-- Deligne's standing convention in Weil II: a *schéma* is a noetherian separated algebraic space
on which `ℓ` is invertible. Here a sheaf `F` on the big étale site of `S` qualifies if it has an
algebraic-space presentation `R ⇉ U → F` with `U` noetherian (so `F` is quasi-compact and locally
noetherian), `(s, t) : R → U ×_S U` a closed immersion (the base change of the diagonal of `F`, so
`F` is separated over `S`, hence quasi-separated), and `ℓ` a unit in `Γ(U, O_U)` (so `ℓ` is
invertible on `F`). Deligne fixes a prime `ℓ`; the definition makes sense for any `ℓ : ℕ`.
See more: Deligne, La conjecture de Weil II, (0.1).
Catalogue: rt-not-standing-convention-sch-ma-means-noetherian-separated-algebr. -/
def IsWeilIISchema (ℓ : ℕ) : ObjectProperty (Sheaf (Scheme.etaleTopology.over S) (Type u)) :=
  fun F => ∃ P : AlgebraicSpace.Presentation F, IsNoetherian P.U.left ∧
    IsClosedImmersion (pullback.lift P.s.left P.t.left ((Over.w P.s).trans (Over.w P.t).symm)) ∧
    IsUnit (ℓ : Γ(P.U.left, ⊤))

end AlgebraicGeometry
