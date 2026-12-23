import Canon.AlgebraicGeometry.Adic.ProEtale.StructureSheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.Ring.ULift
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.Data.ZMod.Basic

universe u v w u' v'

open CategoryTheory Limits Opposite

noncomputable section

namespace CategoryTheory

/-- The functor `colim_n Hom(L_n, -)` of an inverse system `(L_n)`: the pro-object `⸣lim⸣_n L_n`,
viewed in `(D ⥤ Type)ᵒᵖ`, of which `Pro(D)` is a full subcategory; two systems are isomorphic in
`Pro(D)` iff these functors are isomorphic.
See more: scholze-padic-hodge-rigid, Definition 8.1, first paragraph.
Catalogue: nt-def-lisse-z-p-sheaf. -/
def Functor.proCorep {D : Type u'} [Category.{v'} D] (L : ℕᵒᵖ ⥤ D) : D ⥤ Type v' :=
  colimit (L.rightOp ⋙ coyoneda)

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (p : ℕ)

namespace Sheaf

/-- A lisse `ℤ_p`-sheaf on `(C, J)` (`C = X_ét`): an inverse system `(L_n)` of sheaves of abelian
groups with `p^n L_n = 0` (sheaves of `ℤ/p^n`-modules; so `L_0 = 0`), each `L_n` locally on `C`
isomorphic to the constant sheaf of a finite abelian group (a finitely generated `ℤ/p^n`-module),
and `(L_n)` isomorphic in the pro-category to a system `(M_n)` whose transition maps
`M_{n+1} → M_n` are cokernels of `p^n`, i.e. `M_{n+1}/p^n ≅ M_n`; `p` is a prime.
See more: scholze-padic-hodge-rigid, Definition 8.1, first paragraph.
Catalogue: nt-def-lisse-z-p-sheaf. -/
structure IsLisseZpSheaf [Fact p.Prime] [HasWeakSheafify J AddCommGrpCat.{w}]
    (L : ℕᵒᵖ ⥤ Sheaf J AddCommGrpCat.{w}) : Prop where
  /-- `L_n` is a sheaf of `ℤ/p^n`-modules. -/
  torsion (n : ℕ) : ((p : ℤ) ^ n) • 𝟙 (L.obj (op n)) = 0
  /-- `L_n` is locally the constant sheaf of a finite abelian group. -/
  locallyConstant (n : ℕ) : ∃ (ι : Type u) (X : ι → C), J.CoversTop X ∧ ∀ i,
    ∃ M : AddCommGrpCat.{w}, Finite M ∧
      Nonempty ((L.obj (op n)).over (X i) ≅ ((constantSheaf J _).obj M).over (X i))
  /-- `(L_n)` is pro-isomorphic to a system with `M_{n+1}/p^n ≅ M_n`. -/
  proStandard : ∃ (M : ℕᵒᵖ ⥤ Sheaf J AddCommGrpCat.{w})
    (hM : ∀ n : ℕ, ((p : ℤ) ^ n • 𝟙 (M.obj (op (n + 1)))) ≫ M.map (homOfLE n.le_succ).op = 0),
    (∀ n, Nonempty (IsColimit (CokernelCofork.ofπ _ (hM n)))) ∧
      Nonempty (M.proCorep ≅ L.proCorep)

/-- The inverse system `n ↦ ℤ/p^n` of rings (lifted to universe `w`), with the reductions
`ℤ/p^{n+1} → ℤ/p^n` as transition maps.
See more: scholze-padic-hodge-rigid, Definition 8.1, second paragraph.
Catalogue: nt-def-lisse-p-sheaf. -/
def zmodPowSystem : ℕᵒᵖ ⥤ RingCat.{w} :=
  Functor.ofOpSequence (X := fun n => RingCat.of (ULift.{w} (ZMod (p ^ n)))) fun n =>
    RingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp
      ((ZMod.castHom (pow_dvd_pow p n.le_succ) _).comp ULift.ringEquiv.toRingHom))

/-- The sheaf of rings `Ẑ_p = lim_n ℤ/p^n` on `(C, J)` (`C = X_proét`), `p` a prime: the limit of
the constant sheaves `ℤ/p^n` (not the constant sheaf `ℤ_p`).
See more: scholze-padic-hodge-rigid, Definition 8.1, second paragraph.
See more: scholze-padic-hodge-rigid, p. 3, prose.
Catalogue: nt-def-lisse-p-sheaf. -/
def zpHat [Fact p.Prime] [HasWeakSheafify J RingCat.{w}] : Sheaf J RingCat.{w} :=
  limit (zmodPowSystem p ⋙ constantSheaf J RingCat.{w})

end Sheaf

end CategoryTheory

namespace SheafOfModules

open CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (p : ℕ)
  [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A local system of `R`-modules: a sheaf of `R`-modules that is locally free of finite rank
(Mathlib's locally free data with finitely many generators on each member of the covering). A
`B_dR⁺`-local system is this for `R = B_dR⁺` on `X_proét`; rank `0` (the zero sheaf) is allowed.
See more: scholze-padic-hodge-rigid, Definition 7.1(i).
Catalogue: nt-def-b-dr-local-system. -/
def IsLocalSystem {R : Sheaf J RingCat.{w}} (M : SheafOfModules.{w} R) : Prop :=
  ∃ q : LocalGeneratorsData.{u} M, q.IsLocallyFreeData ∧ q.IsFiniteType

/-- A lisse `ℤ_p`-sheaf on `X_proét` (a `ℤ_p`-local system), `p` a prime: a locally free
`Ẑ_p`-module of finite rank. Its torsion-free rank-`r` stalks distinguish it from `IsLisseZpHat`.
See more: scholze-padic-hodge-rigid, p. 3, prose.
Catalogue: nt-def-lisse-z-p-sheaf-2. -/
abbrev IsZpLocalSystem [Fact p.Prime] [HasWeakSheafify J RingCat.{w}]
    (L : SheafOfModules.{w} (zpHat J p)) : Prop :=
  L.IsLocalSystem

variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The sheaf `R ⊗_ℤ coker(A)` for an integer matrix `A : ℤ^K → ℤ^I`: the cokernel of the map
`R^K → R^I`, `e_k ↦ Σ_i A k i • e_i`, of free `R`-modules. For `R = Ẑ_p` it is `Ẑ_p ⊗_{ℤ_p} M`,
`M = ℤ_p ⊗_ℤ coker(A)`; every finitely generated `ℤ_p`-module is of this form.
See more: scholze-padic-hodge-rigid, Definition 8.1, second paragraph.
Catalogue: nt-def-lisse-p-sheaf. -/
def cokerMatrix {R : Sheaf J RingCat.{w}} {I K : Type w} [Fintype I] (A : K → I → ℤ) :
    SheafOfModules.{w} R :=
  cokernel (Sigma.desc (fun k : K => ∑ i, A k i • ιFree (R := R) i) :
    ∐ (fun _ : K => unit R) ⟶ free I)

/-- A lisse `Ẑ_p`-sheaf on `X_proét`, `p` a prime: a sheaf of `Ẑ_p`-modules locally isomorphic to
`Ẑ_p ⊗_{ℤ_p} M` with `M` a finitely generated `ℤ_p`-module (torsion allowed), i.e. locally to
the restriction of `cokerMatrix A` for a finite integer matrix `A`.
See more: scholze-padic-hodge-rigid, Definition 8.1, second paragraph.
Catalogue: nt-def-lisse-p-sheaf. -/
def IsLisseZpHat [Fact p.Prime] [HasWeakSheafify J RingCat.{w}]
    (L : SheafOfModules.{w} (zpHat J p)) : Prop :=
  ∃ (ι : Type u) (X : ι → C), J.CoversTop X ∧ ∀ i, ∃ (I K : Type w) (_ : Fintype I)
    (_ : Finite K) (A : K → I → ℤ),
      Nonempty (L.over (X i) ≅ (cokerMatrix (R := zpHat J p) A).over (X i))

/-- The `B_dR⁺`-local system `M = L ⊗_{Ẑ_p} B_dR⁺` attached to a lisse `ℤ_p`-sheaf `L` on
`X_proét` (`p` a prime): extension of scalars along `φ : Ẑ_p → B_dR⁺` (the pullback along the
identity of the site, left adjoint to restriction of scalars, assumed to exist).
See more: scholze-padic-hodge-rigid, p. 3, prose.
Catalogue: nt-con-b-dr-local-system-associated-to-a-lisse-z-p-sheaf. -/
def bdRPlusLocalSystem [Fact p.Prime] [HasWeakSheafify J RingCat.{w}] {B : Sheaf J RingCat.{w}}
    (φ : zpHat J p ⟶ ((𝟭 C).sheafPushforwardContinuous RingCat.{w} J J).obj B)
    [(pushforward.{w} φ).IsRightAdjoint] (L : SheafOfModules.{w} (zpHat J p)) :
    SheafOfModules.{w} B :=
  (pullback.{w} φ).obj L

end SheafOfModules
