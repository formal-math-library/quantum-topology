import Canon.AlgebraicGeometry.AbelianVariety.GroupVariety
import Canon.AlgebraicGeometry.IndCoh.Basic
import Canon.AlgebraicGeometry.Stack.HomotopyOrbit
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

universe w u v

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj

namespace AlgebraicGeometry.Scheme

/-- A coherent `G`-sheaf on `X` for an action `σ : G →* Aut X`: a coherent `𝒪_X`-module `M` with
maps `M ⟶ (σ g)_* M` (sections over `U` to sections over `(σ g)⁻¹ U`) such that `1` acts as the
identity and `g h` acts as `g` followed by `h`; each is then an isomorphism.
See more: Edixhoven–van der Geer–Moonen, Abelian Varieties, Definition (7.1); Stacks Project, Tag
03LE.
Catalogue: nt-def-equivariant-coherent-sheaf. -/
structure EquivariantCoherentSheaf {G : Type*} [Group G] {X : Scheme.{u}} (σ : G →* Aut X) where
  /-- The underlying `𝒪_X`-module `M`. -/
  sheaf : X.Modules
  isQuasicoherent : sheaf.IsQuasicoherent
  isFiniteType : sheaf.IsFiniteType
  /-- The action of `g` on sections, `Γ(M, U) → Γ(M, (σ g)⁻¹ U)`, `σ(g)^#`-semilinear. -/
  act (g : G) : sheaf ⟶ (Modules.pushforward (σ g).hom).obj sheaf
  act_one (U : X.Opens) : (act 1).app U =
    sheaf.presheaf.map (eqToHom (show (σ 1).hom ⁻¹ᵁ U = U by rw [map_one]; rfl)).op
  act_mul (g h : G) (U : X.Opens) : (act (g * h)).app U = (act g).app U ≫
    (act h).app ((σ g).hom ⁻¹ᵁ U) ≫ sheaf.presheaf.map
      (eqToHom (show (σ (g * h)).hom ⁻¹ᵁ U = (σ h).hom ⁻¹ᵁ ((σ g).hom ⁻¹ᵁ U) by
        rw [map_mul]; rfl)).op

end AlgebraicGeometry.Scheme

namespace CategoryTheory

/-- `Perf`: the full subcategory of dualizable objects of a (symmetric) monoidal category; for
`C = D(X/G)` this is `Perf(X/G)` (not the compact objects, which differ in positive
characteristic).
See more: Fargues–Scholze, Geometrization of the local Langlands correspondence, §VIII.5.2,
unnumbered (p. 295).
Catalogue: nt-def-perf-x-g-and-the-subcategory-perf-ind-x-g-generated-by-induc. -/
def MonoidalCategory.perf (C : Type u) [Category.{v} C] [MonoidalCategory C] : ObjectProperty C :=
  fun X => Nonempty (HasRightDual X)

/-- `Perf_ind`: the smallest triangulated, retract-closed full subcategory of `C` containing
`F X` for every dualizable `X`; for `F` the pullback `D(*/G) → D(X/G)` this is `Perf_ind(X/G)`.
See more: Fargues–Scholze, Geometrization of the local Langlands correspondence, §VIII.5.2,
unnumbered (p. 295).
Catalogue: nt-def-perf-x-g-and-the-subcategory-perf-ind-x-g-generated-by-induc. -/
def Functor.perfInd {C₀ : Type*} [Category C₀] [MonoidalCategory C₀] {C : Type*} [Category C]
    [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] (F : C₀ ⥤ C) : ObjectProperty C :=
  fun Y => ∀ P : ObjectProperty C, P.IsTriangulated → P.IsStableUnderRetracts →
    (∀ X, MonoidalCategory.perf C₀ X → P (F.obj X)) → P Y

/-- The trivial right action `x g = x` of a monoid object `M` on any `X`.
See more: Ngô, Le lemme fondamental pour les algèbres de Lie, Définition 4.7.6.
Catalogue: nt-def-abelian-stack-champ-ab-lien. -/
@[instance_reducible]
def RightActObj.trivialAct {C : Type*} [Category C] [CartesianMonoidalCategory C] (M X : C)
    [MonObj M] : RightActObj M X where
  act := fst X M
  act_one _ := lift_fst _ _
  act_mul _ _ _ := by simp only [lift_fst]

end CategoryTheory

namespace AlgebraicGeometry

open SSet.modelCategoryQuillen HomotopicalAlgebra in
/-- The relative mapping stack `Map_{*/W}(S, G)` for an anima `S` with `s : S → */W = BW` and a
prestack `p : G → */W` that is objectwise a Kan fibration: on `T`, the fibre of
`Map(S, G(T)) → Map(S, BW)` over `s`. Since `p` is a Kan fibration, so is `Map(S, p)`, and this
strict fibre is the homotopy fibre of the source.
See more: Fargues–Scholze, Geometrization of the local Langlands correspondence, §VIII.5.4,
unnumbered.
Catalogue: nt-con-mapping-stack. -/
@[nolint unusedArguments]
noncomputable def relativeMappingStack {C : Type u} [Category.{v} C] (W : Type w) [Group W]
    (S : SSet.{w}) (s : S ⟶ SSet.homotopyOrbit W PUnit) (G : Cᵒᵖ ⥤ SSet.{w})
    (p : G ⟶ (Functor.const Cᵒᵖ).obj (SSet.homotopyOrbit W PUnit))
    [∀ T, Fibration (p.app T)] : Cᵒᵖ ⥤ SSet.{w} :=
  pullback (Functor.whiskerRight p (ihom S))
    ((Functor.const Cᵒᵖ).map (MonoidalClosed.curry' s) ≫ (Functor.constComp Cᵒᵖ _ (ihom S)).inv)

namespace Scheme

/-- The diagonalizable group `D(M) = Spec k[M]` with character group `M` (`D(ℤ) = 𝔾_m`).
See more: Ngô, Le lemme fondamental pour les algèbres de Lie, Définition 4.7.6.
Catalogue: nt-def-abelian-stack-champ-ab-lien. -/
noncomputable def diagonalizableGroup (k : Type u) [Field k] (M : Type u) [AddCommGroup M] :
    Grp (Over (Spec (.of k))) :=
  (hopfSpec (CommRingCat.of k)).obj (op (CommHopfAlgCat.of k (AddMonoidAlgebra k M)))

/-- A `k̄`-abelian stack (champ abélien): the quotient `[A/D(M)]` of an abelian variety `A` by
the trivial action of the diagonalizable group `D(M)`, `M` finitely generated.
See more: Ngô, Le lemme fondamental pour les algèbres de Lie, Définition 4.7.6.
Catalogue: nt-def-abelian-stack-champ-ab-lien. -/
abbrev AbelianStack {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
    [IsAbelianVariety A] (M : Type u) [AddCommGroup M] [AddGroup.FG M] : Type (u + 1) :=
  @HomotopyOrbit _ (diagonalizableGroup k M).X _ A (RightActObj.trivialAct _ A)

/-- The structure map `[A/D(M)] → Spec k̄`, `(U, P, α) ↦ U`, of an abelian stack (for the
trivial action, so that no action need be supplied).
See more: Ngô, Le lemme fondamental pour les algèbres de Lie, Définition 4.7.6.
Catalogue: nt-def-abelian-stack-champ-ab-lien. -/
noncomputable abbrev AbelianStack.toBase {k : Type u} [Field k] [IsAlgClosed k]
    (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A] (M : Type u) [AddCommGroup M]
    [AddGroup.FG M] : AbelianStack A M ⥤ Over (Spec (.of k)) :=
  @HomotopyOrbit.toBase _ (diagonalizableGroup k M).X _ A (RightActObj.trivialAct _ A)

variable {S : Scheme.{u}}

/-- A gerbe `𝒢 → */W` banded by `G`, with a point: an extension `1 → G → E → W → 1` of group
schemes over `S` (`E → W` an fpqc covering) and the map `B E → B W` of classifying stacks it
induces.
See more: Fargues–Scholze, Geometrization of the local Langlands correspondence, §VIII.5.4,
unnumbered (setup before Proposition VIII.5.20).
Catalogue: nt-con-gerbe-banded-by-a-group. -/
structure BandedGerbe (W : Over S) [GrpObj W] where
  /-- The band `G`. -/
  band : Over S
  [grpObj_band : GrpObj band]
  /-- The extension `E`. -/
  extension : Over S
  [grpObj_extension : GrpObj extension]
  /-- `G → E`. -/
  incl : band ⟶ extension
  [isMonHom_incl : IsMonHom incl]
  /-- `π : E → W`. -/
  proj : extension ⟶ W
  [isMonHom_proj : IsMonHom proj]
  incl_proj : incl ≫ proj = 1
  existsUnique_incl {T : Over S} (g : T ⟶ extension) (hg : g ≫ proj = 1) :
    ∃! b : T ⟶ band, b ≫ incl = g
  /-- `π : E → W` is an fpqc covering. -/
  generate_mem_fpqcTopology : Sieve.generate (Presieve.singleton proj.left) ∈ fpqcTopology W.left
  /-- The gerbe `𝒢 = B E → B W = */W`, `P ↦ P ×^E W`. -/
  gerbe : HomotopyOrbit.InducedMap proj (𝟙 (𝟙_ (Over S)))

attribute [instance] BandedGerbe.grpObj_band BandedGerbe.grpObj_extension
  BandedGerbe.isMonHom_incl BandedGerbe.isMonHom_proj

/-- The morphism `[χ] : [X/Λ] → c` induced by a `Λ`-invariant `χ : X → c` (for `X = 𝔤` with the
adjoint action, the Chevalley morphism): `(U, P, α) ↦ U → c`, the descent of `P → X → c` along
the torsor `P → U`, natural in `U`.
See more: Ngô, Le lemme fondamental pour les algèbres de Lie, §2.2, unnumbered.
Catalogue: nt-con-the-induced-morphism-g-g-c. -/
structure HomotopyOrbit.DescendedMap (Λ : Over S) [GrpObj Λ] {X c : Over S} [RightActObj Λ X]
    (χ : X ⟶ c)
    (_hχ : ∀ {T : Over S} (x : T ⟶ X) (g : T ⟶ Λ), lift x g ≫ RightActObj.act ≫ χ = x ≫ χ) where
  /-- `[χ]` on the object `(U, P, α)`: a map `U → c`. -/
  desc (a : HomotopyOrbit Λ X) : a.base ⟶ c
  proj_desc (a : HomotopyOrbit Λ X) : a.proj ≫ desc a = a.orbit ≫ χ
  base_desc {a b : HomotopyOrbit Λ X} (f : a ⟶ b) : f.base ≫ desc b = desc a

end Scheme

end AlgebraicGeometry
