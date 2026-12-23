import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.Shift.Basic

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]

/-- A sheaf-theoretic formalism on a cartesian monoidal category `C` of spaces: for every `X`
a monoidal category `D(X)` with a `ℤ`-shift (`D^b_c(X, ℚ_ℓ)` with `⊗` and `[n]`), and for every
`f : X ⟶ Y` a monoidal inverse image `f^* : D(Y) ⥤ D(X)` and a functor `f_! : D(X) ⥤ D(Y)`, with
`𝟙^* ≅ 𝟭`, `(f ≫ g)^* ≅ f^* ∘ g^*` and `𝟙_! ≅ 𝟭`.

For the maps `f` of a class, the compactifiable ones, `f_!` is the direct image with compact
supports: it respects composition, commutes with the shift and with base change, and satisfies the
projection formula. In the source `C` is the category of schemes separated and of finite type over
a base, and all its maps are compactifiable. The isomorphisms are asked to exist and to be natural;
no coherence between them is asked. The projection formula is asked on both sides, as `⊗` need not
be symmetric here.
See more: Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Definition (1.2.2.6).
See more: Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Definition (1.2.1.1).
Catalogue: rt-def-convolution-product-3, rt-def-fourier-deligne-transform. -/
structure ShriekSheafFormalism where
  /-- The category `D(X)` (`D^b_c(X, ℚ_ℓ)`) attached to a space `X`. -/
  D : C → Type w
  /-- `D(X)` is a category. -/
  [category : ∀ X, Category.{w} (D X)]
  /-- The tensor product `⊗` and unit `ℚ_ℓ` on `D(X)`. -/
  [monoidal : ∀ X, MonoidalCategory (D X)]
  /-- The shift `[n]` on `D(X)`. -/
  [hasShift : ∀ X, HasShift (D X) ℤ]
  /-- The inverse image `f^*`. -/
  pull {X Y : C} (f : X ⟶ Y) : D Y ⥤ D X
  /-- The direct image with compact supports `f_!`. -/
  pushShriek {X Y : C} (f : X ⟶ Y) : D X ⥤ D Y
  /-- `f^*` is monoidal: `f^*(K ⊗ L) ≅ f^*K ⊗ f^*L` and `f^*ℚ_ℓ ≅ ℚ_ℓ`, coherently. -/
  [pullMonoidal {X Y : C} (f : X ⟶ Y) : (pull f).Monoidal]
  /-- `𝟙^* ≅ 𝟭`. -/
  pullId (X : C) : pull (𝟙 X) ≅ 𝟭 (D X)
  /-- `(f ≫ g)^* ≅ f^* ∘ g^*`. -/
  pullComp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : pull (f ≫ g) ≅ pull g ⋙ pull f
  /-- `𝟙_! ≅ 𝟭`. -/
  pushShriekId (X : C) : pushShriek (𝟙 X) ≅ 𝟭 (D X)
  /-- The compactifiable maps: those with a direct image with compact supports. At all other maps
  `f_!` is a functor without a meaning. By default no map is compactifiable; such a formalism has
  neither convolution products nor Fourier–Deligne transforms. -/
  compactifiable : MorphismProperty C := ⊥
  /-- Composites of compactifiable maps are compactifiable. -/
  compactifiable_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : compactifiable f)
    (hg : compactifiable g) : compactifiable (f ≫ g) := by intros; exact False.elim ‹_›
  /-- Base changes of compactifiable maps are compactifiable. -/
  compactifiable_baseChange {X' X Y' Y : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (hf : compactifiable f) : compactifiable f' := by
    intros; exact False.elim ‹_›
  /-- Sections of compactifiable maps are compactifiable (they are closed immersions). -/
  compactifiable_section {X Y : C} {s : Y ⟶ X} {f : X ⟶ Y} (hs : s ≫ f = 𝟙 Y)
    (hf : compactifiable f) : compactifiable s := by intros; exact False.elim ‹_›
  /-- `(f ≫ g)_! ≅ g_! ∘ f_!`. -/
  pushShriekComp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : compactifiable f)
    (hg : compactifiable g) : Nonempty (pushShriek (f ≫ g) ≅ pushShriek f ⋙ pushShriek g) := by
    intros; exact False.elim ‹_›
  /-- `f_!` commutes with the shift. -/
  pushShriekShift {X Y : C} {f : X ⟶ Y} (hf : compactifiable f) (n : ℤ) :
    Nonempty (shiftFunctor (D X) n ⋙ pushShriek f ≅ pushShriek f ⋙ shiftFunctor (D Y) n) := by
    intros; exact False.elim ‹_›
  /-- Base change: `g^* f_! ≅ f'_! g'^*` for a cartesian square. -/
  baseChange {X' X Y' Y : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (hf : compactifiable f) :
    Nonempty (pushShriek f ⋙ pull g ≅ pull g' ⋙ pushShriek f') := by intros; exact False.elim ‹_›
  /-- The projection formula `f_!(K ⊗ f^*L) ≅ f_!K ⊗ L`. -/
  projectionRight {X Y : C} {f : X ⟶ Y} (hf : compactifiable f) :
    Nonempty ((𝟭 (D X)).prod (pull f) ⋙ tensor (D X) ⋙ pushShriek f ≅
      (pushShriek f).prod (𝟭 (D Y)) ⋙ tensor (D Y)) := by intros; exact False.elim ‹_›
  /-- The projection formula `f_!(f^*L ⊗ K) ≅ L ⊗ f_!K`. -/
  projectionLeft {X Y : C} {f : X ⟶ Y} (hf : compactifiable f) :
    Nonempty ((pull f).prod (𝟭 (D X)) ⋙ tensor (D X) ⋙ pushShriek f ≅
      (𝟭 (D Y)).prod (pushShriek f) ⋙ tensor (D Y)) := by intros; exact False.elim ‹_›

attribute [instance] ShriekSheafFormalism.category ShriekSheafFormalism.monoidal
  ShriekSheafFormalism.hasShift ShriekSheafFormalism.pullMonoidal

namespace ShriekSheafFormalism

variable {C} (F : ShriekSheafFormalism.{w} C)

/-- A nontrivial rank-one character sheaf on an additive monoid object `G` of `C` (the role of
the Artin–Schreier sheaf `L_ψ` on `𝔾_{a,S}`, `ψ` nontrivial): an object `L` of `D(G)` with
`s^*L ≅ L ⊠ L` for the addition `s`, `0^*L ≅ ℚ_ℓ`, and `L` not isomorphic to `ℚ_ℓ`.
See more: Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Definition (1.2.1.1).
Catalogue: rt-def-fourier-deligne-transform. -/
structure NontrivialCharacterSheaf (G : C) [AddMonObj G] where
  /-- The sheaf `L`. -/
  obj : F.D G
  /-- `s^*L ≅ pr₁^*L ⊗ pr₂^*L`. -/
  addIso : (F.pull (AddMonObj.add : G ⊗ G ⟶ G)).obj obj ≅
    (F.pull (fst G G)).obj obj ⊗ (F.pull (snd G G)).obj obj
  /-- `0^*L ≅ ℚ_ℓ` on the base. -/
  zeroIso : (F.pull (AddMonObj.zero : 𝟙_ C ⟶ G)).obj obj ≅ 𝟙_ (F.D (𝟙_ C))
  /-- The character is nontrivial: `L ≇ ℚ_ℓ`. -/
  nontrivial : IsEmpty (obj ≅ 𝟙_ (F.D G))

/-- The convolution product `K₁ * K₂ = s_!(K₁ ⊠_S K₂)` on `D(E)`, `s : E ×_S E → E` the
addition of `E`, a compactifiable map, and `K₁ ⊠_S K₂ = pr₁^*K₁ ⊗ pr₂^*K₂`.
See more: Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Definition (1.2.2.6).
Catalogue: rt-def-convolution-product-3. -/
def convolution (E : C) [AddMonObj E]
    (_hE : F.compactifiable (AddMonObj.add : E ⊗ E ⟶ E)) : F.D E × F.D E ⥤ F.D E :=
  (F.pull (fst E E)).prod (F.pull (snd E E)) ⋙ tensor (F.D (E ⊗ E)) ⋙
    F.pushShriek (AddMonObj.add : E ⊗ E ⟶ E)

/-- The Fourier–Deligne transform `F_ψ(K) = pr'_!(pr^*K ⊗ ⟨ , ⟩^*L_ψ)[r]` from `D(E)` to
`D(E')`, for a pairing `⟨ , ⟩ : E ×_S E' → G`, the projections `pr`, `pr'` of `E ×_S E'`, the
second one compactifiable, a nontrivial character sheaf `L_ψ` on `G` and `r` the rank of `E`.
See more: Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Definition (1.2.1.1).
Catalogue: rt-def-fourier-deligne-transform. -/
def fourierDeligne {E E' G : C} [AddMonObj G] (pairing : E ⊗ E' ⟶ G)
    (L : F.NontrivialCharacterSheaf G) (r : ℕ) (_hE : F.compactifiable (snd E E')) :
    F.D E ⥤ F.D E' :=
  F.pull (fst E E') ⋙ tensorRight ((F.pull pairing).obj L.obj) ⋙ F.pushShriek (snd E E') ⋙
    shiftFunctor (F.D E') (r : ℤ)

/-- The convolution unfolded on objects: `K₁ * K₂ = s_!(pr₁^*K₁ ⊗ pr₂^*K₂)`.
See more: Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Definition (1.2.2.6).
Catalogue: rt-def-convolution-product-3. -/
@[simp]
lemma convolution_obj (E : C) [AddMonObj E]
    (hE : F.compactifiable (AddMonObj.add : E ⊗ E ⟶ E)) (K₁ K₂ : F.D E) :
    (F.convolution E hE).obj (K₁, K₂) = (F.pushShriek (AddMonObj.add : E ⊗ E ⟶ E)).obj
      ((F.pull (fst E E)).obj K₁ ⊗ (F.pull (snd E E)).obj K₂) := rfl

/-- The Fourier–Deligne transform unfolded on objects:
`F_ψ(K) = pr'_!(pr^*K ⊗ ⟨ , ⟩^*L_ψ)[r]`.
See more: Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Definition (1.2.1.1).
Catalogue: rt-def-fourier-deligne-transform. -/
@[simp]
lemma fourierDeligne_obj {E E' G : C} [AddMonObj G] (pairing : E ⊗ E' ⟶ G)
    (L : F.NontrivialCharacterSheaf G) (r : ℕ) (hE : F.compactifiable (snd E E')) (K : F.D E) :
    (F.fourierDeligne pairing L r hE).obj K = ((F.pushShriek (snd E E')).obj
      ((F.pull (fst E E')).obj K ⊗ (F.pull pairing).obj L.obj))⟦(r : ℤ)⟧ := rfl

end ShriekSheafFormalism

end CategoryTheory
