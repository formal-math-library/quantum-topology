import Canon.AlgebraicTopology.Chromatic.HoSpectra
import Canon.AlgebraicTopology.Chromatic.LubinTate
import Mathlib.CategoryTheory.Adjunction.Reflective
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Triangulated.Functor

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory Pretriangulated IsLocalRing

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]
variable {D : Type*} [Category* D] [MonoidalCategory D]

/-- `A-BMod-A(Mod_E)` for an `E₁`-algebra `A` over `E`, read through its homotopy category `B`: a
triangulated category, monoidal under the relative smash product `⊗_A`, every object an
`A`-`A`-bimodule in `Ho(Mod_E)` (Mathlib's `Bimod` over the monoid `A`), the unit bimodule being the
regular bimodule `A`. The underlying `E`-module functor `B ⥤ Ho(Mod_E)` is conservative and exact,
preserves countable sums and has a left adjoint, which sends `M` to the free bimodule
`A ⊗_E M ⊗_E A`. So `B` has all bimodules, as they are made of free ones by cofibres and countable
sums, and the adjunction determines the maps between them. `⊗_B` is `⊗_A`: the underlying functor is
lax monoidal, with `μ : M ⊗_E N ⟶ M ⊗_A N` the canonical map, `A`-balanced (it equalizes the two
actions of `A` on `M ⊗_E A ⊗_E N`), and `ε : E ⟶ A` the unit of `A`; on free bimodules it is
`(A ⊗_E M ⊗_E A) ⊗_A N = A ⊗_E M ⊗_E N`, and it is exact and preserves countable sums in each
variable. Of the `E₁`-structure of `A` only the monoid `A` in `Ho(Mod_E)` is given here: `B` may
belong to any `E₁`-structure that refines it.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 2.1.18.
Catalogue: ht-con-bimodule-valued-group-ring-construction-a-x-for-an-e1-algebr. -/
structure AlgebraBimodules [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (U : D ⥤ C) (A : D) [MonObj A]
    (B : Type*) [Category* B] [MonoidalCategory B] where
  /-- The underlying spectrum of an `A`-`A`-bimodule. -/
  forget : B ⥤ C
  /-- The `A`-`A`-action: each object of `B` as a bimodule over `A` in `Ho(Mod_E)`. -/
  toBimod : B ⥤ Bimod (Mon.mk A) (Mon.mk A)
  /-- The underlying spectrum is that of the underlying `E`-module. -/
  forgetIso : forget ≅ toBimod ⋙ Bimod.forget (Mon.mk A) ⋙ U
  /-- The unit bimodule is `A` with its regular actions. -/
  unitBimodIso : toBimod.obj (𝟙_ B) ≅ Bimod.regular (Mon.mk A)
  /-- The underlying spectrum is conservative, as `A-BMod-A(Mod_E) → Mod_E → Sp` is: a map of
  bimodules whose underlying map of spectra is an equivalence is one. -/
  [reflectsIsomorphisms : forget.ReflectsIsomorphisms]
  /-- The underlying `E`-module functor is lax monoidal from `⊗_A` to `⊗_E`: `ε : E ⟶ A` and
  `μ : M ⊗_E N ⟶ M ⊗_A N`. -/
  [laxMonoidal : (toBimod ⋙ Bimod.forget (Mon.mk A)).LaxMonoidal]
  /-- `ε : E ⟶ A` is the unit of `A`, through `unitBimodIso`. -/
  ε_eq : Functor.LaxMonoidal.ε (toBimod ⋙ Bimod.forget (Mon.mk A)) =
    (MonObj.one : 𝟙_ D ⟶ A) ≫ unitBimodIso.inv.hom
  /-- `μ` is `A`-balanced: the right action of `A` on `M` and its left action on `N` agree after
  `μ`, `(m a) ⊗ n ↦ m ⊗_A (a n)`. -/
  μ_balanced (M N : B) : (toBimod.obj M).actRight ▷ (toBimod.obj N).X ≫
      Functor.LaxMonoidal.μ (toBimod ⋙ Bimod.forget (Mon.mk A)) M N =
    (α_ _ _ _).hom ≫ (toBimod.obj M).X ◁ (toBimod.obj N).actLeft ≫
      Functor.LaxMonoidal.μ (toBimod ⋙ Bimod.forget (Mon.mk A)) M N
  [preadditive : Preadditive B]
  [hasZeroObject : HasZeroObject B]
  [hasShift : HasShift B ℤ]
  [additive (n : ℤ) : (shiftFunctor B n).Additive]
  /-- The cofibre sequences of bimodules. -/
  [pretriangulated : Pretriangulated B]
  [hasCoproducts : HasCoproductsOfShape ℕ B]
  /-- `⊗_A` is exact and preserves sums in each variable. -/
  isExactTensor : ComplementaryLemmas.IsExactTensor B
  [commShift : (toBimod ⋙ Bimod.forget (Mon.mk A)).CommShift ℤ]
  /-- The underlying `E`-module functor is exact. -/
  [isTriangulated : (toBimod ⋙ Bimod.forget (Mon.mk A)).IsTriangulated]
  /-- The underlying `E`-module functor preserves sums. -/
  [preservesCoproducts :
    PreservesColimitsOfShape (Discrete ℕ) (toBimod ⋙ Bimod.forget (Mon.mk A))]
  /-- The free bimodule on an `E`-module. -/
  free : D ⥤ B
  /-- Maps of bimodules out of the free one on `M` are maps of `E`-modules out of `M`. -/
  adj : free ⊣ toBimod ⋙ Bimod.forget (Mon.mk A)
  /-- `(A ⊗_E M) ⊗_E N ≅ free M ⊗_A N`, by the action of `A` on the free bimodule and `μ`. -/
  isIso_free (M : D) (N : B) :
    IsIso ((A ◁ adj.unit.app M ≫ (toBimod.obj (free.obj M)).actLeft) ▷ (toBimod.obj N).X ≫
      Functor.LaxMonoidal.μ (toBimod ⋙ Bimod.forget (Mon.mk A)) (free.obj M) N)

attribute [instance] AlgebraBimodules.reflectsIsomorphisms AlgebraBimodules.laxMonoidal

namespace AlgebraBimodules

variable [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] {U : D ⥤ C} {A : D} [MonObj A] {B : Type*} [Category* B] [MonoidalCategory B]
  (𝓑 : AlgebraBimodules U A B)

/-- The underlying spectrum of the unit bimodule is `A`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 2.1.18.
Catalogue: ht-con-bimodule-valued-group-ring-construction-a-x-for-an-e1-algebr. -/
def unitIso : 𝓑.forget.obj (𝟙_ B) ≅ U.obj A :=
  𝓑.forgetIso.app (𝟙_ B) ≪≫ U.mapIso ((Bimod.forget (Mon.mk A)).mapIso 𝓑.unitBimodIso)

/-- The group ring `X ↦ A[X]`, `S ⥤ A-BMod-A(Mod_E)`, monoidal from `×` to `⊗_A`, with underlying
spectrum `A[X] = A ⊗ Σ∞₊ X` (so `π_* A[X] = A_*(X)`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 2.1.18.
Catalogue: ht-con-bimodule-valued-group-ring-construction-a-x-for-an-e1-algebr. -/
structure GroupRing (suspPlus : TopCat.{w} ⥤ C) where
  /-- `X ↦ A[X]`. -/
  functor : TopCat.{w} ⥤ B
  /-- `A[X × Y] ≅ A[X] ⊗_A A[Y]` and `A[∗] ≅ A`, natural and coherent. -/
  monoidal : functor.Monoidal
  /-- The underlying spectrum of `A[X]` is `A ⊗ Σ∞₊ X`, naturally in `X`. -/
  underlying : functor ⋙ 𝓑.forget ≅ suspPlus ⋙ tensorLeft (U.obj A)

/-- A bimodule `M` is *even* if `π_d M = 0` for every odd `d`; for `A = K(n)` these are the even
objects of `K(n)-BMod-K(n)(Mod_E)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 2.1.20.
Catalogue: ht-def-even-bimodule-object-over-morava-k-theory. -/
def isEven : ObjectProperty B :=
  fun M => ∀ d : ℤ, Odd d → ∀ f : (𝟙_ C)⟦d⟧ ⟶ 𝓑.forget.obj M, f = 0

/-- `A-BMod-A^{ev}(Mod_E)`, the full subcategory of even bimodules (named `EvenBimod`, not
`Even`, so as not to shadow Mathlib's `Even` inside the namespace).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 2.1.20.
Catalogue: ht-def-even-bimodule-object-over-morava-k-theory. -/
abbrev EvenBimod : Type _ := 𝓑.isEven.FullSubcategory

variable {𝓑} {suspPlus : TopCat.{w} ⥤ C} (G : 𝓑.GroupRing suspPlus)

/-- `X` is *`K(n)`-even* when the bimodule `K(n)[X]` is even (`A = K(n)`, `G` its group ring).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 2.1.20.
Catalogue: ht-def-k-n-even-space. -/
def GroupRing.isEvenSpace : ObjectProperty TopCat.{w} :=
  fun X => 𝓑.isEven (G.functor.obj X)

/-- `S_e`, the full subcategory of `K(n)`-even spaces.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 2.1.20.
Catalogue: ht-def-k-n-even-space. -/
abbrev GroupRing.EvenSpaces : Type _ := G.isEvenSpace.FullSubcategory

end AlgebraBimodules
