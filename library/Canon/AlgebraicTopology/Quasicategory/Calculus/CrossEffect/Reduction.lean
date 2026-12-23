import Canon.AlgebraicTopology.Quasicategory.Calculus.CrossEffect

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet

variable {ι : Type u} {C : ι → SSet.{u}} {D : SSet.{u}}

/-- `Red(F) = fib(F ⟶ lim_{∅ ≠ T ⊆ S} F^T)`, the *reduction* of `F : ∏_{i ∈ S} C_i ⟶ D`: a cartesian
cube on `P(Option S)` with face `{none} ∪ T ↦ F^T` and final vertices at the other nonempty
subsets; `Red(F)` is its corner `∅` (`Reduction.obj`).
See more: Lurie, Higher Algebra, Construction 6.1.3.15.
Catalogue: ht-con-reduction-red-f-of-a-multivariate-functor. -/
structure Reduction [Fintype ι] (α : ∀ i, TransToFinal (C i)) (F : ∏ᶜ C ⟶ D) where
  /-- The cube whose total fiber is `Red(F)`. -/
  diagram : nerve (Finset (Option ι)) ⟶ (ihom (∏ᶜ C)).obj D
  isCartesian : IsLimitOver diagram {U | U.Nonempty} ∅ fun U _ ↦ Finset.empty_subset U
  face : nerveMap Finset.insertNone.monotone.functor ≫ diagram =
    reductionCube (fun i ↦ (α i).hom) F
  isFinal (U : Finset (Option ι)) : none ∉ U → U.Nonempty →
    IsHomTerminal _ (diagram.app (op ⦋0⦌) (nerveEquiv.symm U))

/-- The functor `Red(F)`, a vertex of `Fun(∏ C_i, D)`.
See more: Lurie, Higher Algebra, Construction 6.1.3.15.
Catalogue: ht-con-reduction-red-f-of-a-multivariate-functor. -/
noncomputable def Reduction.obj [Fintype ι] {α : ∀ i, TransToFinal (C i)} {F : ∏ᶜ C ⟶ D}
    (R : Reduction α F) : ((ihom (∏ᶜ C)).obj D) _⦋0⦌ :=
  R.diagram.app (op ⦋0⦌) (nerveEquiv.symm ∅)

/-- `cr_n(F) = Red(F ∘ q)`, the `n`-th *cross-effect* of `F : C ⟶ D`, `q : Cⁿ ⟶ C` the coproduct.
See more: Lurie, Higher Algebra, Construction 6.1.3.20.
Catalogue: ht-con-cross-effect. -/
abbrev CrossEffect (n : ℕ) {X : SSet.{u}} (α : TransToFinal X)
    (q : CoproductFunctor (ULift.{u} (Fin n)) X) (F : X ⟶ D) :=
  Reduction (C := fun _ : ULift.{u} (Fin n) ↦ X) (fun _ ↦ α) (q.obj ≫ F)

/-- `cr_{n⃗}(F) = Red(F ∘ ∏_s q_s)`, the *multi-index cross-effect* of `F : ∏_{s ∈ S} C_s ⟶ D`,
`q_s : C_s^{n_s} ⟶ C_s` the coproduct functors.
See more: Lurie, Higher Algebra, Variant 6.1.3.21.
Catalogue: ht-con-multi-index-cross-effect-cr-n-f. -/
abbrev MultiCrossEffect {S : Type u} [Fintype S] {Cs : S → SSet.{u}} (n : S → ℕ)
    (α : ∀ s, TransToFinal (Cs s)) (q : ∀ s, CoproductFunctor (ULift.{u} (Fin (n s))) (Cs s))
    (F : ∏ᶜ Cs ⟶ D) :=
  Reduction (C := fun j : Σ s, ULift.{u} (Fin (n s)) ↦ Cs j.1) (fun j ↦ α j.1)
    (Pi.lift (fun s ↦ Pi.lift (f := fun _ : ULift.{u} (Fin (n s)) ↦ Cs s)
      (fun k ↦ Pi.π (fun j : Σ s, ULift.{u} (Fin (n s)) ↦ Cs j.1) ⟨s, k⟩) ≫ (q s).obj) ≫ F)

/-- `cored(F)`, the *coreduction* of `F : ∏_{s ∈ S} C_s ⟶ D`, the pushout of
`colim_{T ⊊ S} ∗ ⟵ colim_{T ⊊ S} F_T ⟶ F`: a cocartesian cube on `P(Option S)` with face
`T ↦ F_T` and final vertices at the other proper `U ∋ none`; `cored(F)` is its corner `Option S`.
See more: Lurie, Higher Algebra, Construction 6.2.3.6.
Catalogue: ht-con-coreduction-of-a-multivariable-functor. -/
structure Coreduction [Fintype ι] (α : ∀ i, TransFromZero (C i)) (F : ∏ᶜ C ⟶ D) where
  /-- The cube whose total cofiber is `cored(F)`. -/
  diagram : nerve (Finset (Option ι)) ⟶ (ihom (∏ᶜ C)).obj D
  isCocartesian : IsColimitOver diagram {U | U ≠ Finset.univ} Finset.univ
    fun U _ ↦ Finset.subset_univ U
  face : nerveMap (Finset.mapEmbedding Function.Embedding.some).monotone.functor ≫ diagram =
    reductionCube (fun i ↦ (α i).hom) F
  isFinal (U : Finset (Option ι)) : none ∈ U → U ≠ Finset.univ →
    IsHomTerminal _ (diagram.app (op ⦋0⦌) (nerveEquiv.symm U))

/-- The functor `cored(F)`, a vertex of `Fun(∏ C_s, D)`.
See more: Lurie, Higher Algebra, Construction 6.2.3.6.
Catalogue: ht-con-coreduction-of-a-multivariable-functor. -/
noncomputable def Coreduction.obj [Fintype ι] {α : ∀ i, TransFromZero (C i)} {F : ∏ᶜ C ⟶ D}
    (R : Coreduction α F) : ((ihom (∏ᶜ C)).obj D) _⦋0⦌ :=
  R.diagram.app (op ⦋0⦌) (nerveEquiv.symm Finset.univ)

/-- `cored(F)(X) = cofib(F(∗) ⟶ F(X))`, the *coreduction* of `F : C ⟶ D`, `C` pointed: the case of
one variable, on `∏_{⋆} C`. This is the case `|S| = 1` of Construction 6.2.3.6, read through
Remark 6.2.3.7: for `S = {⋆}` the only `T ⊊ S` is `∅`, so the cube is a square whose corner
`cored(F)` is the pushout of `∗ ⟵ F(∗) ⟶ F`, the cofiber of `F(∗) ⟶ F`.
Not claimed: the square lives in `Fun(∏_{⋆} C, D)`; its transport to `Fun(C, D)` along
`∏_{⋆} C ≅ C` is not formalised.
See more: Lurie, Higher Algebra, p. 1071, prose (§6.2 introduction).
See more: Lurie, Higher Algebra, Construction 6.2.3.6.
Catalogue: ht-def-coreduction-of-a-functor. -/
abbrev CoreductionOne {X : SSet.{u}} (α : TransFromZero X) (F : X ⟶ D) :=
  Coreduction (C := fun _ : PUnit.{u + 1} ↦ X) (fun _ ↦ α) (Pi.π _ PUnit.unit ≫ F)

end SSet
