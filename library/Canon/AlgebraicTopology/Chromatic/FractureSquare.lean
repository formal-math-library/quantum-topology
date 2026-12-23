import Mathlib.CategoryTheory.Adjunction.Reflective
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
import Mathlib.CategoryTheory.Square
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

universe v u

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

/-- The *`K(n)`-local* objects: `Y` receives no nonzero map from a `K(n)`-acyclic `W`, i.e. one
with `K(n)_* W = π_*(K(n) ⊗ W) = 0`. `L_{K(n)}` is the reflector onto them.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, (2.19), left square.
See more: Behrens, Topological modular and automorphic forms, p. 29, unnumbered.
Catalogue: ht-def-chromatic-fracture-square. -/
def moravaLocal (K : ℕ → C) (n : ℕ) : ObjectProperty C :=
  ObjectProperty.rightOrthogonal fun W => ∀ (k : ℤ) (f : (𝟙_ C)⟦k⟧ ⟶ K n ⊗ W), f = 0

/-- The *`L_n`-local* objects, `n : ℤ`: `Y` receives no nonzero map from a `W` acyclic for
`K(0) ∨ ⋯ ∨ K(n)`, i.e. with `K(i)_* W = 0` for every `i ≤ n`. For `n < 0` every object is
acyclic and only the zero objects are local (`L_{-1} = 0`).
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §2.3, prose following (2.12).
Catalogue: ht-def-monochromatic-layer. -/
def chromaticLocal (K : ℕ → C) (n : ℤ) : ObjectProperty C :=
  ObjectProperty.rightOrthogonal fun W =>
    ∀ i : ℕ, (i : ℤ) ≤ n → ∀ (k : ℤ) (f : (𝟙_ C)⟦k⟧ ⟶ K i ⊗ W), f = 0

set_option quotPrecheck false in
/-- `L_n = ι ∘ reflector`, the `n`-th chromatic localization as an endofunctor of `C`. -/
local notation "L[" K ", " n "]" =>
  reflector (ObjectProperty.ι (chromaticLocal K n)) ⋙ ObjectProperty.ι (chromaticLocal K n)

set_option quotPrecheck false in
/-- `L_{K(n)} = ι ∘ reflector`. -/
local notation "LK[" K ", " n "]" =>
  reflector (ObjectProperty.ι (moravaLocal K n)) ⋙ ObjectProperty.ι (moravaLocal K n)

set_option quotPrecheck false in
/-- The unit `X → ι (reflector X)` of the localization onto `P`. -/
local notation "η[" P "]" => (reflectorAdjunction (ObjectProperty.ι P)).unit

/-- The map `L_n X → L_{n-1} X` of the chromatic tower: the unique map whose composite with the
unit `X → L_n X` is the unit `X → L_{n-1} X` (`L_{n-1} X` is `L_n`-local).
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §2.3, prose following (2.12).
Catalogue: ht-def-monochromatic-layer. -/
def chromaticTowerMap (K : ℕ → C) (n : ℤ) [Reflective (chromaticLocal K n).ι]
    [Reflective (chromaticLocal K (n - 1)).ι] (X : C) :
    (L[K, n]).obj X ⟶ (L[K, n - 1]).obj X :=
  (chromaticLocal K n).ι.map (((reflectorAdjunction (chromaticLocal K n).ι).homEquiv X
    ⟨(L[K, n - 1]).obj X, fun _ f hW => ((reflector (chromaticLocal K (n - 1)).ι).obj X).property
      f fun i hi => hW i (by omega)⟩).symm (η[chromaticLocal K (n - 1)].app X))

/-- The *`n`-th monochromatic layer* `M_n X` of `X`, `n ≥ 0`: a fibre of the tower map, i.e. an
object with a distinguished triangle `M_n X → L_n X → L_{n-1} X → (M_n X)⟦1⟧` (`L_{-1} = 0`).
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §2.3, prose following (2.12).
Catalogue: ht-def-monochromatic-layer. -/
structure MonochromaticLayer (K : ℕ → C) (n : ℕ) [Reflective (chromaticLocal K n).ι]
    [Reflective (chromaticLocal K ((n : ℤ) - 1)).ι] (X : C) where
  /-- The object `M_n X`. -/
  obj : C
  /-- The map `M_n X → L_n X`. -/
  toLocalization : obj ⟶ (L[K, n]).obj X
  /-- The connecting map `L_{n-1} X → (M_n X)⟦1⟧`. -/
  δ : (L[K, (n : ℤ) - 1]).obj X ⟶ obj⟦(1 : ℤ)⟧
  /-- `M_n X → L_n X → L_{n-1} X → (M_n X)⟦1⟧` is distinguished. -/
  distinguished : Triangle.mk toLocalization (chromaticTowerMap K n X) δ ∈ distTriang C

/-- `M_n ⊂ Sp`, the essential image of the monochromatic layer: the objects isomorphic to
`M_n X` for some `X` (for some, hence every, choice of the fibre).
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §2.4, unnumbered, prose.
Catalogue: ht-not-essential-image-mn-of-the-monochromatic-functor. -/
def monochromaticSpectra (K : ℕ → C) (n : ℕ) [Reflective (chromaticLocal K n).ι]
    [Reflective (chromaticLocal K ((n : ℤ) - 1)).ι] : ObjectProperty C :=
  fun Y => ∃ (X : C) (M : MonochromaticLayer K n X), Nonempty (M.obj ≅ Y)

/-- *Local duality* at height `n`: an equivalence `M_n ≃ Sp_{K(n)}` whose functor is `L_{K(n)}`
(restricted to `M_n`) and whose inverse is the monochromatic layer: the inverse of a
`K(n)`-local `Y` is `M_n Y`. The telescope conjecture's comparison of the filtrations
`ker(L_n)` and `Loc(C_{n+1})` is not part of the notion.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, Remark 2.18.
Catalogue: ht-def-local-duality. -/
structure LocalDuality (K : ℕ → C) (n : ℕ) [Reflective (chromaticLocal K n).ι]
    [Reflective (chromaticLocal K ((n : ℤ) - 1)).ι] [Reflective (moravaLocal K n).ι] where
  /-- The equivalence `M_n ≃ Sp_{K(n)}`. -/
  equivalence : (monochromaticSpectra K n).FullSubcategory ≌ (moravaLocal K n).FullSubcategory
  /-- Its functor is `L_{K(n)}`. -/
  functorIso : equivalence.functor ⋙ (moravaLocal K n).ι ≅
    (monochromaticSpectra K n).ι ⋙ LK[K, n]
  /-- A monochromatic layer `M_n Y` of each `K(n)`-local `Y`. -/
  layer (Y : (moravaLocal K n).FullSubcategory) : MonochromaticLayer K n Y.obj
  /-- Its inverse is `M_n`. -/
  inverseIso (Y : (moravaLocal K n).FullSubcategory) :
    (equivalence.inverse.obj Y).obj ≅ (layer Y).obj

/-- The *chromatic fracture square* of `X` at height `n`: `L_n X → L_{K(n)} X` (top),
`L_n X → L_{n-1} X` (left, the tower map), `L_{K(n)} X → L_{n-1} L_{K(n)} X` (right, the
`L_{n-1}`-unit) and `ι_n(X) = L_{n-1}(X → L_{K(n)} X)` (bottom); it commutes by naturality.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, (2.19), left square.
See more: Behrens, Topological modular and automorphic forms, p. 29, unnumbered.
Catalogue: ht-def-chromatic-fracture-square. -/
def chromaticFractureSquare (K : ℕ → C) (n : ℕ) [Reflective (chromaticLocal K n).ι]
    [Reflective (chromaticLocal K ((n : ℤ) - 1)).ι] [Reflective (moravaLocal K n).ι] (X : C) :
    Square C where
  f₁₂ := (chromaticLocal K n).ι.map (((reflectorAdjunction (chromaticLocal K n).ι).homEquiv X
    ⟨(LK[K, n]).obj X, fun _ f hW => ((reflector (moravaLocal K n).ι).obj X).property f
      (hW _ (by omega))⟩).symm (η[moravaLocal K n].app X))
  f₁₃ := chromaticTowerMap K n X
  f₂₄ := η[chromaticLocal K ((n : ℤ) - 1)].app ((LK[K, n]).obj X)
  f₃₄ := (L[K, (n : ℤ) - 1]).map (η[moravaLocal K n].app X)
  fac := by
    have key : ∀ {A B : C} (hB : chromaticLocal K n B) (g : A ⟶ B),
        η[chromaticLocal K n].app A ≫ (chromaticLocal K n).ι.map
          (((reflectorAdjunction (chromaticLocal K n).ι).homEquiv A ⟨B, hB⟩).symm g) = g :=
      fun _ g => (Adjunction.homEquiv_unit ..).symm.trans (Equiv.apply_symm_apply _ g)
    apply (unitCompPartialBijective (i := (chromaticLocal K n).ι) X
      ((chromaticLocal K n).ι.obj_mem_essImage ⟨_, fun _ f hW =>
        ((reflector (chromaticLocal K ((n : ℤ) - 1)).ι).obj ((LK[K, n]).obj X)).property f
          fun i hi => hW i (by omega)⟩)).symm.injective
    simp only [unitCompPartialBijective_symm_apply, chromaticTowerMap]
    rw [← Category.assoc, ← Category.assoc]
    exact (congrArg (· ≫ _) (key _ _)).trans ((η[chromaticLocal K ((n : ℤ) - 1)].naturality _).trans
      (congrArg (· ≫ _) (key _ _).symm))

/-- The fibre `F_n` of `L_{n-1} S⁰ → L_{n-1} L_{K(n)} S⁰` (`L_{n-1}` of the unit of `L_{K(n)}` at
the sphere `𝟙_ C`): an object with a distinguished triangle
`F_n → L_{n-1} S⁰ → L_{n-1} L_{K(n)} S⁰ → F_n⟦1⟧`. For `n = 0` it is zero.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §6.1, unnumbered
(introduced after Remark 6.8).
Catalogue: ht-con-the-fiber-f-n-of-the-chromatic-splitting-map. -/
structure ChromaticSplittingFiber (K : ℕ → C) (n : ℕ)
    [Reflective (chromaticLocal K ((n : ℤ) - 1)).ι] [Reflective (moravaLocal K n).ι] where
  /-- The object `F_n`. -/
  obj : C
  /-- The map `F_n → L_{n-1} S⁰`. -/
  toLocalization : obj ⟶ (L[K, (n : ℤ) - 1]).obj (𝟙_ C)
  /-- The connecting map `L_{n-1} L_{K(n)} S⁰ → F_n⟦1⟧`. -/
  δ : (L[K, (n : ℤ) - 1]).obj ((LK[K, n]).obj (𝟙_ C)) ⟶ obj⟦(1 : ℤ)⟧
  /-- `F_n → L_{n-1} S⁰ → L_{n-1} L_{K(n)} S⁰ → F_n⟦1⟧` is distinguished. -/
  distinguished : Triangle.mk toLocalization
    ((L[K, (n : ℤ) - 1]).map (η[moravaLocal K n].app (𝟙_ C))) δ ∈ distTriang C

end CategoryTheory.Pretriangulated
