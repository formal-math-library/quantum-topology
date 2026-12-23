import Canon.AlgebraicTopology.Chromatic.ThickSubcategory
import Canon.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Adjunction.Reflective
import Mathlib.CategoryTheory.ObjectProperty.Orthogonal

universe w

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory

section Filtrations

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]

/-- The kernel of `π_k 𝟙 → π_k L𝟙` for the localization `L` whose local objects are `P`, given
without choosing `L`: the `f : 𝟙⟦k⟧ ⟶ 𝟙` with `f ≫ g = 0` for every `g : 𝟙 ⟶ Y` with `P Y`.
When a `P`-localization `η : 𝟙 ⟶ L𝟙` exists, this is the kernel of `f ↦ f ≫ η`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, Definition 2.13.
Catalogue: ht-def-chromatic-filtration. -/
def ObjectProperty.unitLocalizationKernel (P : ObjectProperty C) (k : ℤ) :
    AddSubgroup ((𝟙_ C)⟦k⟧ ⟶ 𝟙_ C) where
  carrier := {f | ∀ ⦃Y : C⦄, P Y → ∀ g : 𝟙_ C ⟶ Y, f ≫ g = 0}
  zero_mem' := by
    intro Y _ g
    exact zero_comp
  add_mem' := by
    intro a b ha hb Y hY g
    simp only [Set.mem_ofPred_eq] at ha hb
    rw [Preadditive.add_comp, ha hY g, hb hY g, add_zero]
  neg_mem' := by
    intro a ha Y hY g
    simp only [Set.mem_ofPred_eq] at ha
    rw [Preadditive.neg_comp, ha hY g, neg_zero]

/-- The *chromatic filtration* `π_k S⁰ ⊇ C_0 π_k S⁰ ⊇ C_1 π_k S⁰ ⊇ ⋯`:
`C_n π_k S⁰ = ker(π_k S⁰ → π_k L_n S⁰)`, where `L_n` is Bousfield localization at
`E(n) ~ K(0) ∨ ⋯ ∨ K(n)`. Its local objects are the `Y` with no nonzero map from a `W` with
`K(i)_* W = 0` for all `0 ≤ i ≤ n`; `K` is the Morava K-theory family (`K ∞` is not used).
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, Definition 2.13.
Catalogue: ht-def-chromatic-filtration. -/
def chromaticFiltration (K : ℕ∞ → C) (n : ℕ) (k : ℤ) : AddSubgroup ((𝟙_ C)⟦k⟧ ⟶ 𝟙_ C) :=
  ObjectProperty.unitLocalizationKernel
    (ObjectProperty.rightOrthogonal fun W => ∀ i : ℕ, i ≤ n → (i : ℕ∞) ∉ chromaticSupport K W) k

/-- The `K`-local objects: `X` is *K-local* if it is `KU`-local, i.e. every map `W ⟶ X` from a
`KU`-acyclic `W` (`KU_* W = π_*(KU ⊗ W) = 0`) is zero. Here `KU` stands for complex topological
K-theory; by the equality of Bousfield classes `⟨KU⟩ = ⟨KT⟩ = ⟨KO⟩` the notion does not change
when `KU` is replaced by `KT` or `KO`.
See more: Schwede, Symmetric spectra, §9.5, unnumbered.
Catalogue: ht-def-k-local-spectrum. -/
def isKLocal (KU : C) : ObjectProperty C :=
  ObjectProperty.rightOrthogonal fun W => ∀ (k : ℤ) (f : (𝟙_ C)⟦k⟧ ⟶ KU ⊗ W), f = 0

variable [HasZeroObject C] [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

/-- The *geometric (telescopic) filtration* `π_k S⁰ ⊇ C^f_0 π_k S⁰ ⊇ C^f_1 π_k S⁰ ⊇ ⋯`:
`C^f_n π_k S⁰ = ker(π_k S⁰ → π_k L^f_n S⁰)`, where `L^f_n` is the finite (telescopic)
localization, the quotient by `Loc(C_{n+1})` for `C_{n+1}` the finite objects of `F` with support
in `[n+1, ∞]`. Its local objects are the right orthogonal of `Loc(C_{n+1})`, with sums indexed by
`Type w`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §2.3, unnumbered, prose
after Definition 2.13.
Catalogue: ht-def-geometric-telescopic-filtration. -/
def geometricFiltration (F : ObjectProperty C) (K : ℕ∞ → C) (n : ℕ) (k : ℤ) :
    AddSubgroup ((𝟙_ C)⟦k⟧ ⟶ 𝟙_ C) :=
  ObjectProperty.unitLocalizationKernel
    (ObjectProperty.localizingClosure.{w} (chromaticThickSubcategory F K (n + 1))).rightOrthogonal k

end Filtrations

section LocalizedTensor

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory D]

/-- The *localized smash product* on a reflective subcategory `ι : C ⥤ D` of a monoidal category
(a Bousfield-localized category of spectra), as a bifunctor: `X ⊗̂ Y = L(ι X ⊗ ι Y)`, with
`L = reflector ι` the localization.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 2.1.4.
Catalogue: ht-not-localized-smash-product-notation-on-a-bousfield-localized-ca. -/
def localizedTensor (ι : C ⥤ D) [Reflective ι] : C ⥤ C ⥤ C :=
  ι ⋙ curriedTensor D ⋙ (Functor.whiskeringLeft C D D).obj ι ⋙
    (Functor.whiskeringRight C D C).obj (reflector ι)

/-- `X ⊗̂[ι] Y` is the localized smash product `L(ι X ⊗ ι Y)` on the reflective subcategory `ι`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 2.1.4.
Catalogue: ht-not-localized-smash-product-notation-on-a-bousfield-localized-ca. -/
scoped notation:70 X:70 " ⊗̂[" ι "] " Y:71 =>
  Prefunctor.obj
    (Functor.toPrefunctor (Prefunctor.obj (Functor.toPrefunctor (localizedTensor ι)) X)) Y

end LocalizedTensor

end CategoryTheory
