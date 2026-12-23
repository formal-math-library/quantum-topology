import Canon.Bridge.Proofs.InfinityCat.DoubleDual.SelfUniversal
import Canon.Bridge.Proofs.InfinityCat.DoubleDual.SpacesLike
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Colimits
import Canon.Lemmas.InfinityCat.FibrewiseInd.DoubleDual
import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces
import Canon.Lemmas.InfinityCat.PresheafValues
import Canon.Lemmas.InfinityCat.Proofs.FullFunctorColimits
import Canon.Lemmas.Quasicategory.CurryEvaluation
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Evaluation into the double dual

For a small quasicategory `C` and a quasicategory `S` that behaves like the spaces the evaluation
`C ⟶ Fun(Fun(C, S), S)` is fully faithful, and the evaluation at `c` corepresents evaluation at
the functor that `c` corepresents.  This is the Yoneda lemma, applied twice, without opposites.

See more: Lurie, *Higher topos theory*, Proposition 5.1.3.1 and Lemma 5.1.5.2.

## Main results

* `InfinityCat.exists_corepresenting`: the two universal arrows of an object.
* `InfinityCat.isFullyFaithful_toDoubleDual`: the evaluation is fully faithful.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)
open SSet (mapCollage homOfVertex diagramVertex)
open InfinityCat.KanExtensions (HasColimitsAlong)

universe w u

noncomputable section

namespace InfinityCat

variable {C E : SSet.{u}}

/-- Followed by evaluation at a functor, the evaluation is that functor. -/
theorem toDoubleDual_evalAt (h : ((ihom C).obj E) _⦋0⦌) :
    toDoubleDual C E ≫ SSet.evalAt E h = homOfVertex h := by
  rw [toDoubleDual, SSet.curry_comp_evalAt, homOfVertex, SSet.yonedaEquiv_symm_zero, uncurry_eq,
    CartesianMonoidalCategory.lift_whiskerLeft_assoc, SSet.comp_const, ← Category.assoc]
  congr 1

/-- The value at an object is evaluation at it. -/
theorem toDoubleDual_app (c : C _⦋0⦌) :
    (toDoubleDual C E).app _ c = diagramVertex (SSet.evalAt E c) := by
  refine (SSet.diagramVertex_homOfVertex_eq _).symm.trans (congrArg diagramVertex ?_)
  rw [homOfVertex_app_eq_lift_comp_uncurry, toDoubleDual, uncurry_curry, SSet.evalAt,
    ← Category.assoc]
  congr 1

/-- In a small simplicial set the mapping spaces are small. -/
theorem small_mapSpace_obj [∀ n, Small.{w} (C.obj n)] (a b : C _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    Small.{w} ((SSet.mapSpace C a b).obj n) := by
  let A : SSet.{u} := Δ[1] ⊗ SSet.stdSimplex.obj n.unop
  have : ∀ m, Small.{w} (A.obj m) := fun m ↦ by
    have h₁ : Small.{w} ((Δ[1] : SSet.{u}).obj m) := small_map SSet.stdSimplex.objEquiv
    have h₂ : Small.{w} ((SSet.stdSimplex.{u}.obj n.unop).obj m) :=
      small_map SSet.stdSimplex.objEquiv
    exact small_prod (α := (Δ[1] : SSet.{u}).obj m) (β := (SSet.stdSimplex.{u}.obj n.unop).obj m)
  have : Small.{w} (A ⟶ C) := small_of_injective (β := ∀ m, A.obj m → C.obj m)
    (f := fun g m x ↦ g.app m x) fun g g' h ↦
      SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ congrFun (congrFun h m) x
  refine small_of_injective (β := A ⟶ C)
    (f := fun z ↦ uncurry (SSet.yonedaEquiv.symm
      ((Limits.pullback.fst _ _ : SSet.mapSpace C a b ⟶ (ihom Δ[1]).obj C).app n z))) ?_
  intro z z' h
  have h' := SSet.yonedaEquiv.symm.injective (uncurry_injective h)
  have : Mono (Limits.pullback.fst _ _ : SSet.mapSpace C a b ⟶ (ihom Δ[1]).obj C) :=
    @Limits.pullback.fst_of_mono _ _ _ _ _ _ _ _
      (Limits.IsTerminal.mono_from SSet.stdSimplex.isTerminalObj₀ _)
  exact (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 this n) h'

section Spaces

variable {C E : SSet.{u}} {pt : E _⦋0⦌} [SSet.Quasicategory C] [∀ n, Small.{w} (C.obj n)]

/-- An object `c` corepresents a functor `h` by a universal point of `h c`, and evaluation at `c`
corepresents evaluation at `h`. -/
theorem exists_corepresenting (hE : IsSpacesLike.{w} E pt) (c : C _⦋0⦌) :
    ∃ (h : ((ihom C).obj E) _⦋0⦌)
      (η : SSet.Edge pt ((toDoubleDual C E ≫ SSet.evalAt E h).app _ c))
      (ψ : SSet.Edge pt ((SSet.evalAt E h).app _ ((toDoubleDual C E).app _ c))),
      η.edge = ψ.edge ∧
        IsUniversalArrow (toDoubleDual C E ≫ SSet.evalAt E h) η ∧
        IsUniversalArrow (SSet.evalAt E h) ψ := by
  have := hE.quasicategory
  have : ∀ n, Small.{w} ((Δ[0] : SSet.{u}).obj n) := fun n ↦
    small_map SSet.stdSimplex.objEquiv
  obtain ⟨G, hG, hext, θ, hθ, hu⟩ := exists_universalArrow_evalAt c
    (fun F ↦ hasColimitsAlong_of_hasColimitsOfShape _ hasSmallSimplices_of_small
      (fun _ hK ↦ hE.hasColimits _ hK) F) pt
  let g := SSet.mapCollage.inclBase _ ≫ G
  let θ' : SSet.Edge pt (g.app _ c) :=
    SSet.Edge.mk θ.edge θ.src_eq (θ.tgt_eq.trans (SSet.evalAt_app_diagramVertex g c))
  -- the corepresented functor is corepresented by `c`
  have hself : IsUniversalArrow g θ' := isUniversalArrow_inclBase_comp c hG hext hθ
    fun d y χ hχ ↦ hE.isWeakEquivalence (small_mapSpace_obj.{w} c d)
      (SSet.kanComplex_homSpace_of_quasicategory _ _) χ hχ
  -- evaluation at `c` corepresents evaluation at it
  obtain ⟨ψ, hψ, hψu⟩ := exists_universalArrow_evalAt_of_isUniversalArrow (diagramVertex g)
    (SSet.evalAt E c) θ hu
    (fun F ↦ hasColimitsAlong_of_hasColimitsOfShape _ (hE.small.ihom C)
      (fun _ hK ↦ hE.hasColimits _ hK) F)
    (fun d χ hχ ↦ hE.isColimitCylinder χ hχ)
  refine ⟨diagramVertex g, ?_⟩
  rw [toDoubleDual_evalAt, SSet.homOfVertex_diagramVertex_eq, toDoubleDual_app]
  exact ⟨θ', ψ, hψ.symm, hself, hψu⟩

/-- The evaluation into the double dual of a small quasicategory is fully faithful. -/
theorem isFullyFaithful_toDoubleDual (hE : IsSpacesLike.{w} E pt) :
    IsFullyFaithful (toDoubleDual C E) := by
  have := hE.quasicategory
  refine isFullyFaithful_iff.2 fun a y ↦ ?_
  obtain ⟨h, η, ψ, he, hη, hψ⟩ := exists_corepresenting hE a
  exact hψ.isHomotopyEquivalence_mapSpaceMap he hη y

end Spaces

end InfinityCat
