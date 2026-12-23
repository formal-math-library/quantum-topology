import Canon.Lemmas.FoundationalLemmas.SiftedComplete.CofinalRestriction
import Canon.Lemmas.InfinityCat.CatTransfer.Localization
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.FurtherNotions.GluedExcision.LocalizationColimits
import Canon.Lemmas.SSet.FilteredContractible
import Canon.Lemmas.SSet.UliftUniverse

/-!
# Colimits over a category with an initial or a terminal object

A diagram that is constant at `x` on a category with an initial object has the colimit `x`, since
the nerve of this category is contractible.  A diagram on a category with a terminal object has its
value there as colimit.

## Main results

* `ComplementaryLemmas.isContractible_nerve_of_isInitial`
* `ComplementaryLemmas.isColimitCocone_const_of_isInitial`
* `ComplementaryLemmas.isColimitCocone_of_isTerminal`
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat

namespace ComplementaryLemmas

variable {J : Type (u + 1)} [Category.{u} J] {E : SSet.{u + 2}} [Quasicategory E]

/-- The nerve of a category with an initial object is contractible, also in a larger universe. -/
theorem isContractible_nerve_of_isInitial {i : J} (hi : IsInitial i) :
    IsContractible (SSet.uliftFunctor.{u + 2, u + 1}.obj (nerve J)) := by
  let α : (Functor.const J).obj i ⟶ 𝟭 J :=
    { app j := hi.to j
      naturality _ _ _ := hi.hom_ext _ _ }
  let H := CatTransfer.uliftTransformation.{u + 2} (nerveHomotopy α)
  refine isContractible_of_finite_eqvGen_homotopy fun L _ s => ⟨⟨nerveEquiv.symm i⟩,
    .symm _ _ (.rel _ _ ⟨RelativeMorphism.Homotopy.mk (s ▷ Δ[1] ≫ H) ?_ ?_
      (by ext k ⟨⟨x, hx⟩, _⟩; exact False.elim hx)⟩)⟩
  · rw [ι₀_comp_assoc, CatTransfer.ι₀_uliftTransformation, ι₀_nerveHomotopy, nerveMap_const]
    exact comp_const s _
  · rw [ι₁_comp_assoc, CatTransfer.ι₁_uliftTransformation, ι₁_nerveHomotopy]
    rfl

/-- A constant diagram on a category with an initial object has its value as colimit. -/
theorem isColimitCocone_const_of_isInitial {i : J} (hi : IsInitial i) (x : E _⦋0⦌) :
    IsColimitCocone (SSet.const x :
      SSet.uliftFunctor.{u + 2, u + 1}.obj (nerve J) ⊗ Δ[1] ⟶ E) x :=
  FurtherNotions.GluedExcision.isColimitCocone_const_of_isContractible
    (isContractible_nerve_of_isInitial hi) ⟨nerveEquiv.symm i⟩ x

/-- The inclusion of a terminal object is cofinal. -/
theorem isCofinal_const_of_isTerminal {t : J} (ht : IsTerminal t) :
    IsCofinal (SSet.const ⟨nerveEquiv.symm t⟩ :
      Δ[0] ⟶ SSet.uliftFunctor.{u + 2, u + 1}.obj (nerve J)) := by
  let α : 𝟭 J ⟶ (Functor.const J).obj t :=
    { app j := ht.from j
      naturality _ _ _ := ht.hom_ext _ _ }
  refine isCofinal_of_retraction _ (stdSimplex.isTerminalObj₀.from _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (CatTransfer.uliftTransformation.{u + 2} (nerveHomotopy α)) ?_ ?_ ?_
  · rw [CatTransfer.ι₀_uliftTransformation, ι₀_nerveHomotopy]
    rfl
  · rw [CatTransfer.ι₁_uliftTransformation, ι₁_nerveHomotopy, nerveMap_const]
    exact (comp_const _ _).symm
  · have h (j : Fin 2) : (transformationFunctor α).obj (j, t) = t := by
      fin_cases j <;> rfl
    ext n ⟨a, b⟩
    exact ULift.ext _ _ (CategoryTheory.Functor.ext (fun i => h _) fun _ _ _ =>
      (ht.ofIso (eqToIso (h _).symm)).hom_ext _ _)

/-- A diagram on a category with a terminal object `t` has its value at `t` as colimit, with the
cocone that is the identity at `t`. -/
theorem isColimitCocone_of_isTerminal {D : Type (u + 1)} [Category.{u} D] {G : J ⥤ D}
    {c : Cocone G} {t : J} (ht : IsTerminal t) (h : G.obj t = c.pt) (hc : c.ι.app t = eqToHom h)
    (Φ : SSet.uliftFunctor.{u + 2, u + 1}.obj (nerve D) ⟶ E) :
    IsColimitCocone (CatTransfer.uliftTransformation.{u + 2} (nerveCocone c) ≫ Φ)
      (Φ.app _ ⟨nerveEquiv.symm c.pt⟩) := by
  refine (FoundationalLemmas.isColimitCocone_whiskerRight_iff_of_isCofinal
    (isCofinal_const_of_isTerminal ht) ?_).1 ?_
  · rw [← Category.assoc, CatTransfer.ι₁_uliftTransformation, ι₁_nerveCocone]
    exact const_comp _ _
  · have hobj (j : Fin 2) : (transformationFunctor c.ι).obj (j, t) = c.pt := by
      fin_cases j
      exacts [h, rfl]
    have hmap {i j : Fin 2} (f : i ⟶ j) : (transformationFunctor c.ι).map
        ((f, 𝟙 t) : ((i, t) : Fin 2 × J) ⟶ (j, t)) = eqToHom ((hobj i).trans (hobj j).symm) := by
      obtain rfl | hij := eq_or_ne i j
      · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
        exact (transformationFunctor c.ι).map_id (i, t)
      · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by
          have hf := leOfHom f
          omega
        exact (Category.comp_id (c.ι.app t)).trans hc
    have e : (SSet.const ⟨nerveEquiv.symm t⟩ :
        Δ[0] ⟶ SSet.uliftFunctor.{u + 2, u + 1}.obj (nerve J)) ▷ Δ[1] ≫
        CatTransfer.uliftTransformation.{u + 2} (nerveCocone c) =
          (SSet.const ⟨nerveEquiv.symm c.pt⟩ :
            _ ⟶ SSet.uliftFunctor.{u + 2, u + 1}.obj (nerve D)) := by
      ext n ⟨a, b⟩
      refine ULift.ext _ _ (CategoryTheory.Functor.ext (fun i => hobj _) fun i j f => ?_)
      refine (hmap _).trans ?_
      exact (eqToHom_trans (hobj _) (hobj _).symm).symm.trans
        (congrArg (eqToHom (hobj _) ≫ ·) (Category.id_comp (eqToHom (hobj _).symm)).symm)
    rw [← Category.assoc, e]
    exact (congrArg (IsColimitCocone · _) (const_comp _ _)).mpr
      (isColimitCocone_const_stdSimplex_zero _)

end ComplementaryLemmas
