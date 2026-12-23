import Canon.CategoryTheory.InfinityOne.Spaces
import Canon.AlgebraicTopology.Quasicategory.Slice
import Canon.AlgebraicTopology.Quasicategory.TwoCategory

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace SSet

/-- Evaluation `Funct([1] × I, C) ⟶ Funct(I, C)` at the vertex `i` of `[1]`: restriction along
`I ⟶ Δ[1] ⊗ I`, `x ↦ (i, x)`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.3.5, unnumbered.
Catalogue: ht-con-slice-category-over-category-and-coslice-category-under-cate. -/
noncomputable def arrowEval (I C : SSet.{u}) (i : Fin 2) :
    (ihom (Δ[1] ⊗ I)).obj C ⟶ (ihom I).obj C :=
  (MonoidalClosed.pre (lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 I))).app C

/-- The constant-diagram map `C ≃ Funct(∗, C) ⟶ Funct(I, C)`, transpose of the projection
`I × C ⟶ C`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.3.5, unnumbered.
Catalogue: ht-con-slice-category-over-category-and-coslice-category-under-cate. -/
noncomputable def constDiagram (I C : SSet.{u}) : C ⟶ (ihom I).obj C :=
  MonoidalClosed.curry (snd I C)

/-- The *over-category* `C/F := C ×_{Funct(I,C)} Funct([1] × I, C) ×_{Funct(I,C)} {F}` of a functor
`F : I ⟶ C`: pairs of an object `c` and a natural transformation `const c → F`. It agrees, over
`C`, with the cones `SSet.coneSpace F` of `Canon.AlgebraicTopology.Quasicategory.Colimit`
(`SSet.exists_overCategory_iso_coneSpace`, via `C^{Δ¹ × I} ≅ (C^{Δ¹})^I`).
The `C`-leg is the restriction to the end `0` and the `{F}`-leg the restriction to the end `1`,
giving `const c → F`, as the identification `(C/c)_{c′} ≃ Maps_C(c′, c)` of §1.3.6 requires: the
objects of `Δ[n]/j` are the vertices `i ≤ j`. The print of §1.3.5 names the two ends in the
order `1`, `0`. The pullback is strict in `SSet`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.3.5, unnumbered.
Catalogue: ht-con-slice-category-over-category-and-coslice-category-under-cate. -/
noncomputable def overCategory {I C : SSet.{u}} (F : I ⟶ C) : SSet.{u} :=
  pullback (lift (arrowEval I C 0) (arrowEval I C 1))
    (lift (constDiagram I C) (MonoidalClosed.curry (fst I C ≫ F)))

/-- The projection `C/F ⟶ C`, `(c, const c → F) ↦ c`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.3.5, unnumbered.
Catalogue: ht-con-slice-category-over-category-and-coslice-category-under-cate. -/
noncomputable def overCategory.π {I C : SSet.{u}} (F : I ⟶ C) : overCategory F ⟶ C :=
  pullback.snd _ _

/-- The map `C/F ⟶ Funct([1] × I, C)`, `(c, φ : const c → F) ↦ φ`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.3.5, unnumbered.
Catalogue: ht-con-slice-category-over-category-and-coslice-category-under-cate. -/
noncomputable def overCategory.toArrow {I C : SSet.{u}} (F : I ⟶ C) :
    overCategory F ⟶ (ihom (Δ[1] ⊗ I)).obj C :=
  pullback.fst _ _

/-- The *under-category* `C_{F/} := {F} ×_{Funct(I,C)} Funct([1] × I, C) ×_{Funct(I,C)} C` of a
functor `F : I ⟶ C`: pairs of an object `c` and a natural transformation `F → const c`. It
agrees, over `C`, with the cocones `SSet.coconeSpace F` of
`Canon.AlgebraicTopology.Quasicategory.Colimit` (`SSet.exists_underCategory_iso_coconeSpace`).
The `{F}`-leg is the restriction to the end `0` and the `C`-leg the restriction to the end `1`,
giving `F → const c`: the objects of `Δ[n]_{j/}` are the vertices `i ≥ j`. The print of §1.3.5
names the two ends in the order `1`, `0`. The pullback is strict in `SSet`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.3.5, unnumbered.
Catalogue: ht-con-slice-category-over-category-and-coslice-category-under-cate. -/
noncomputable def underCategory {I C : SSet.{u}} (F : I ⟶ C) : SSet.{u} :=
  pullback (lift (arrowEval I C 0) (arrowEval I C 1))
    (lift (MonoidalClosed.curry (fst I C ≫ F)) (constDiagram I C))

/-- The projection `C_{F/} ⟶ C`, `(c, F → const c) ↦ c`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.3.5, unnumbered.
Catalogue: ht-con-slice-category-over-category-and-coslice-category-under-cate. -/
noncomputable def underCategory.π {I C : SSet.{u}} (F : I ⟶ C) : underCategory F ⟶ C :=
  pullback.snd _ _

/-- The map `C_{F/} ⟶ Funct([1] × I, C)`, `(c, φ : F → const c) ↦ φ`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.3.5, unnumbered.
Catalogue: ht-con-slice-category-over-category-and-coslice-category-under-cate. -/
noncomputable def underCategory.toArrow {I C : SSet.{u}} (F : I ⟶ C) :
    underCategory F ⟶ (ihom (Δ[1] ⊗ I)).obj C :=
  pullback.fst _ _

/-- The *category of factorisations* `C_{c₀//c₁} := Funct([2], C) ×_{Funct([1], C)} {f}` of an
edge `f : c₀ → c₁`, restriction along `[1] → [2]`, `0 ↦ 0`, `1 ↦ 2`: diagrams `c₀ → c → c₁`
whose composite is `f`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.3.7, unnumbered.
Catalogue: ht-con-category-of-factorizations-through-a-fixed-composite-cc0-c1. -/
noncomputable def factorizationCategory {C : SSet.{u}} (f : Δ[1] ⟶ C) : SSet.{u} :=
  pullback ((MonoidalClosed.pre (stdSimplex.{u}.δ (1 : Fin 3))).app C)
    (MonoidalClosed.curry (fst Δ[1] Δ[0] ≫ f))

/-- The map `C_{c₀//c₁} ⟶ Funct([2], C)`, a factorisation `c₀ → c → c₁` as a 2-simplex.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.3.7, unnumbered.
Catalogue: ht-con-category-of-factorizations-through-a-fixed-composite-cc0-c1. -/
noncomputable def factorizationCategory.toFun {C : SSet.{u}} (f : Δ[1] ⟶ C) :
    factorizationCategory f ⟶ (ihom Δ[2]).obj C :=
  pullback.fst _ _

/-- The *slice* `1-Cat/C` of the ∞-category of ∞-categories over an ∞-category `C`: the
over-category of the vertex `C` of `Cat_∞`, with objects the pairs `(D, F : D → C)`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.4.1, unnumbered.
Catalogue: ht-con-slice-category-of-the-category-of-categories. -/
noncomputable def quasicategoryOfQuasicategoriesOver
    (C : quasicategoryOfQuasicategories.{u} _⦋0⦌) : SSet.{u + 1} :=
  overCategory (const C : (Δ[0] : SSet.{u + 1}) ⟶ quasicategoryOfQuasicategories.{u})

/-- The forgetful map `1-Cat/C ⟶ 1-Cat`, `(D, F) ↦ D`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.4.1, unnumbered.
Catalogue: ht-con-slice-category-of-the-category-of-categories. -/
noncomputable def quasicategoryOfQuasicategoriesOver.π
    (C : quasicategoryOfQuasicategories.{u} _⦋0⦌) :
    quasicategoryOfQuasicategoriesOver C ⟶ quasicategoryOfQuasicategories.{u} :=
  pullback.snd _ _

/-- The map `1-Cat/C ⟶ Funct([1] × ∗, 1-Cat)`, `(D, F) ↦ F`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.4.1, unnumbered.
Catalogue: ht-con-slice-category-of-the-category-of-categories. -/
noncomputable def quasicategoryOfQuasicategoriesOver.toArrow
    (C : quasicategoryOfQuasicategories.{u} _⦋0⦌) :
    quasicategoryOfQuasicategoriesOver C ⟶
      (ihom (Δ[1] ⊗ Δ[0])).obj quasicategoryOfQuasicategories.{u} :=
  pullback.fst _ _

end SSet
