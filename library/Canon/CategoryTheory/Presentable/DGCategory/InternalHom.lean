import Mathlib.CategoryTheory.Bicategory.End
import Canon.CategoryTheory.Presentable.DGCategory.ModuleCategory
import Canon.CategoryTheory.Presentable.DGCategory.ModuleCategory.Regular

universe w w' u v u' u₁ v₁ u₂ v₂ u₃ v₃

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
open scoped CategoryTheory.Prod

namespace CategoryTheory.MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  {D' : Type u₃} [Category.{v₃} D']

/-- A *module functor* (morphism of `A`-Modules) `Φ : D ⥤ D'` between categories with an Action of
`C`: a functor with a natural isomorphism `s : Φ(a · d) ≅ a · Φ(d)` such that the two isomorphisms
`Φ((a₁ ⊗ a₂) · d) ≅ a₁ · (a₂ · Φ(d))` agree.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§3.4.6, unnumbered.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.2.1.
Catalogue: rt-def-module-functor. -/
structure CategoricalAction.ModuleFunctor (A : CategoricalAction C D) (A' : CategoricalAction C D')
    where
  /-- The underlying functor `Φ`. -/
  functor : D ⥤ D'
  /-- The isomorphism `Φ(a · d) ≅ a · Φ(d)`. -/
  iso : A.act ⋙ functor ≅ (𝟭 C).prod functor ⋙ A'.act
  compat (a₁ a₂ : C) (d : D) :
    functor.map (A.assoc.hom.app ((a₁, a₂), d)) ≫ iso.hom.app (a₁, A.act.obj (a₂, d)) ≫
        A'.act.map (𝟙 a₁ ×ₘ iso.hom.app (a₂, d)) =
      iso.hom.app (a₁ ⊗ a₂, d) ≫ A'.assoc.hom.app ((a₁, a₂), functor.obj d)

end CategoryTheory.MonoidalCategory

namespace SSet.MonoidalData

variable {C : SSet.{u}} {μ : MonoidalData C}

/-- `f : c ⊗ M → N` is a map of right `A`-modules: `act_N ∘ (f ⊗ A) ≃ f ∘ (c ⊗ act_M) ∘ α`
as maps `(c ⊗ M) ⊗ A → N`, the associativity square `IsAssociative` with `l = q = f`,
`r = act_M`, `p = act_N`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, Chapter 1, §3.6.4.
Catalogue: rt-con-internal-hom-modules-algebra. -/
def IsRightModuleMap {A : μ.AlgebraObject} (c : C _⦋0⦌) (M N : μ.RightModule A) (f : C _⦋1⦌) :
    Prop :=
  μ.IsAssociative c M.X A.X f M.act.edge N.act.edge f

end SSet.MonoidalData

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- `C° = End(1_C) = ΩC`, the monoidal category `EndMonoidal b` (`f ⊗ g = f ≫ g`) of a pointing `b`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Terminology D.0.1.
Catalogue: rt-def-endomorphisms-unit-pointed-higher-category. -/
abbrev unitEnd (b : B) : Type v := EndMonoidal b

/-- `C°° = End_{C°}(1) = Ω²C`: the 2-endomorphisms of the unit `𝟙 b` of `C°`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Terminology D.0.1.
Catalogue: rt-def-endomorphisms-unit-pointed-higher-category. -/
abbrev unitEndEnd (b : B) : Type w := End (𝟙_ (unitEnd b))

end CategoryTheory.Bicategory

namespace CategoryTheory

/-- An object of `A–mod ⊗ C`, for a `k`-algebra `A` and a `k`-linear `C`: `X ∈ C` with a
`k`-algebra map `A → End X` (left action; `k` acts on `X` through its `k`-linear structure).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §19.4, prose.
Catalogue: rt-con-internal-hom-adjoint-functors-algebra-map. -/
structure AlgModObj (k : Type w') [CommRing k] (A : Type u) [Ring A] [Algebra k A] (C : Type u₁)
    [Category.{v₁} C] [Preadditive C] [Linear k C] where
  /-- The underlying object. -/
  X : C
  /-- The action `A → End X`, a `k`-algebra map. -/
  act : A →ₐ[k] End X

namespace AlgModObj

variable {k : Type w'} [CommRing k] {A : Type u} [Ring A] [Algebra k A] {C : Type u₁}
  [Category.{v₁} C] [Preadditive C] [Linear k C]

/-- A morphism of `A–mod ⊗ C`: an `A`-equivariant morphism of underlying objects.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §19.4, prose.
Catalogue: rt-con-internal-hom-adjoint-functors-algebra-map. -/
@[ext]
structure Hom (M N : AlgModObj k A C) where
  /-- The underlying morphism. -/
  hom : M.X ⟶ N.X
  comm (a : A) : M.act a ≫ hom = hom ≫ N.act a

/-- The category `A–mod ⊗ C`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §19.4, prose.
Catalogue: rt-con-internal-hom-adjoint-functors-algebra-map. -/
instance : Category (AlgModObj k A C) where
  Hom := Hom
  id M := ⟨𝟙 _, fun _ => by simp only [Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.hom ≫ g.hom, fun a => by rw [← Category.assoc, f.comm, Category.assoc, g.comm,
    Category.assoc]⟩

/-- `Hom_A(M, X) ∈ C` for a left `A`-module `M` and `X ∈ A–mod ⊗ C`: an object `H` with
`Hom_C(Y, H) ≃ Hom_A(M, Hom_C(Y, X))` (`k`-linear `A`-equivariant maps), natural in `Y`
(equivalently `Hom_{A–mod⊗C}(Y ⊗ M, X)`).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §19.4, prose.
Catalogue: rt-con-internal-hom-adjoint-functors-algebra-map. -/
structure InternalHom (M : Type u₂) [AddCommGroup M] [Module A M] [Module k M]
    [IsScalarTower k A M] (X : AlgModObj k A C) where
  /-- The object `Hom_A(M, X)`. -/
  obj : C
  /-- `Hom_C(Y, H) ≃ {k-linear, A-equivariant M → Hom_C(Y, X)}`. -/
  homEquiv (Y : C) :
    (Y ⟶ obj) ≃ {u : M →ₗ[k] (Y ⟶ X.X) // ∀ (a : A) m, u (a • m) = u m ≫ X.act a}
  homEquiv_naturality {Y Y' : C} (f : Y' ⟶ Y) (g : Y ⟶ obj) (m : M) :
    ((homEquiv Y') (f ≫ g)).1 m = f ≫ ((homEquiv Y) g).1 m

variable {B : Type u'} [Ring B] [Algebra k B]

/-- `φ_* : B–mod ⊗ C ⥤ A–mod ⊗ C`, restriction along a `k`-algebra map `φ : A → B`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §19.4, prose.
Catalogue: rt-con-internal-hom-adjoint-functors-algebra-map. -/
def restrictScalars (φ : A →ₐ[k] B) : AlgModObj k B C ⥤ AlgModObj k A C where
  obj M := ⟨M.X, M.act.comp φ⟩
  map f := ⟨f.hom, fun a => f.comm (φ a)⟩

/-- `φ^* = B ⊗_A -`, the left adjoint of `φ_*` (when it exists).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §19.4, prose.
Catalogue: rt-con-internal-hom-adjoint-functors-algebra-map. -/
noncomputable def extendScalars (φ : A →ₐ[k] B) [(restrictScalars (C := C) φ).IsRightAdjoint] :
    AlgModObj k A C ⥤ AlgModObj k B C :=
  (restrictScalars φ).leftAdjoint

/-- `φ^! = Hom_A(B, -)`, the right adjoint of `φ_*` (when it exists).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §19.4, prose.
Catalogue: rt-con-internal-hom-adjoint-functors-algebra-map. -/
noncomputable def coextendScalars (φ : A →ₐ[k] B) [(restrictScalars (C := C) φ).IsLeftAdjoint] :
    AlgModObj k A C ⥤ AlgModObj k B C :=
  (restrictScalars φ).rightAdjoint

end AlgModObj

end CategoryTheory
