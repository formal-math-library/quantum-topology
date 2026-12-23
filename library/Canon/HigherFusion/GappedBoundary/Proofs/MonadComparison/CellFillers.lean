import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.FillerClasses
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.RowsSegal
import Canon.Lemmas.HigherCat.DiscreteSegalMonoid
import Canon.Lemmas.HigherCat.Suspension
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair

/-!
# Fillers relative to the vertices in both directions

With two indices the fillers are taken in two stages: first over the vertices in the first
direction, the spaces of arrows between given objects, then over the vertices of those in the
second direction, the spaces of 2-morphisms between given arrows.

## Main definitions

* `HigherFusion.arrowFillers μ`: the fillers over the objects.
* `HigherFusion.cellPaths μ μ' h`: the paths between two values in the fillers over the rows.
* `HigherFusion.cellClasses μ μ' h`, `HigherFusion.cellClassesπ μ μ' h`: their components.

## Main results

* `HigherFusion.π₀_mk_ofNatTrans_eq_of_cellSection`
* `HigherFusion.bijective_cellClassesπ`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

variable {X : NUpleSimplicialSpace.{u} 2} {S : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u}
  (μ μ' : S ⋙ discrete ⟶ X)

/-- The fillers over the objects. -/
abbrev arrowFillers : NUpleSimplicialSpace.{u} 2 :=
  fillers (rowsMap 0 X) μ

variable (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ'.app k)

/-- A map agreeing where an index is `0`, in the fillers over the objects. -/
abbrev arrowLift : S ⋙ discrete ⟶ arrowFillers μ :=
  fillerLift (rowsMap 0 X) μ μ' (comp_rowsMap_eq 0 μ μ' fun k hk => h k (.inl hk))

/-- The first map, in the fillers over the objects. -/
abbrev arrowSelf : S ⋙ discrete ⟶ arrowFillers μ :=
  fillerLift (rowsMap 0 X) μ μ rfl

/-- Two such maps have the same rows in the fillers over the objects. -/
theorem arrowSelf_comp_rowsMap :
    arrowSelf μ ≫ rowsMap 1 (arrowFillers μ) = arrowLift μ μ' h ≫ rowsMap 1 (arrowFillers μ) :=
  comp_rowsMap_eq 1 _ _ fun k hk => by
    refine hoPullback.lift_congr ?_ (h k (.inr hk)) rfl
    rw [NatTrans.id_app, Category.id_comp, ← NatTrans.comp_app]

/-- The paths between the two values in the fillers over the rows. -/
abbrev cellPaths : NUpleSimplicialSpace.{u} 2 :=
  hoPullbackFunctor (fillerLift (rowsMap 1 (arrowFillers μ)) (arrowSelf μ) (arrowSelf μ) rfl)
    (fillerLift (rowsMap 1 (arrowFillers μ)) (arrowSelf μ) (arrowLift μ μ' h)
      (arrowSelf_comp_rowsMap μ μ' h))

/-- The classes of paths between the two values in the fillers over the rows. -/
abbrev cellClasses : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u :=
  fillerClasses (rowsMap 1 (arrowFillers μ)) (arrowSelf μ) (arrowLift μ μ' h)
    (arrowSelf_comp_rowsMap μ μ' h)

/-- The element of a class. -/
abbrev cellClassesπ : cellClasses μ μ' h ⟶ S :=
  fillerClassesπ (rowsMap 1 (arrowFillers μ)) (arrowSelf μ) (arrowLift μ μ' h)
    (arrowSelf_comp_rowsMap μ μ' h)

/-- The fillers over the objects form Kan complexes. -/
theorem kanComplex_arrowFillers (hX : ∀ k, SSet.KanComplex (X.obj k)) :
    ∀ k, SSet.KanComplex ((arrowFillers μ).obj k) :=
  kanComplex_fillers (rowsMap 0 X) μ hX (kanComplex_rowDiagram 0 hX)

/-- **A section of the classes makes the maps homotopic**, on the sets it is given over. -/
theorem π₀_mk_ofNatTrans_eq_of_cellSection (hX : ∀ k, SSet.KanComplex (X.obj k))
    (hm : ∀ k, IsWeakEquivalence (toComponentsSSet.app ((cellPaths μ μ' h).obj k)))
    {S' : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u} (α : S' ⟶ S) (σ : S' ⟶ cellClasses μ μ' h)
    (hσ : σ ≫ cellClassesπ μ μ' h = α) :
    SSet.π₀.mk (coherentNat.ofNatTrans (Functor.whiskerRight α discrete ≫ μ)) =
      SSet.π₀.mk (coherentNat.ofNatTrans (Functor.whiskerRight α discrete ≫ μ')) := by
  have key := π₀_mk_ofNatTrans_eq_of_section _ _ _ _ (kanComplex_arrowFillers μ hX)
    (kanComplex_rowDiagram 1 (kanComplex_arrowFillers μ hX)) hm α σ hσ
  let p : arrowFillers μ ⟶ X :=
    { app := fun k => hoPullback.fst ((rowsMap 0 X).app k) ((μ ≫ rowsMap 0 X).app k)
      naturality := fun k k' u => hoPullback.map_fst _ _ _ ((rowsMap 0 X).naturality u).symm
        ((μ ≫ rowsMap 0 X).naturality u).symm }
  have hp : ∀ ν (hν : μ ≫ rowsMap 0 X = ν ≫ rowsMap 0 X),
      fillerLift (rowsMap 0 X) μ ν hν ≫ p = ν := fun ν hν =>
    NatTrans.ext (funext (fillerLift_fst (rowsMap 0 X) μ ν hν))
  have := congrArg (SSet.mapπ₀ (coherentNat.postcomp (S' ⋙ discrete) p)) key
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.postcomp_ofNatTrans,
    coherentNat.postcomp_ofNatTrans, Category.assoc, Category.assoc, hp, hp] at this

/-- The vertices of the cells in the second direction separate them where the first index is
`0`. -/
def HasConstantColumns (S : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u) : Prop :=
  ∀ k : (Fin 2 → SimplexCategory)ᵒᵖ, k.unop 0 = ⦋0⦌ →
    Function.Injective fun (w : S.obj k) v => S.map (rowVertex 1 k.unop v).op w

/-- Where an index is `0` the fillers over the rows are the elements. -/
theorem isWeakEquivalence_cellFillers_snd (hX : ∀ k, SSet.KanComplex (X.obj k))
    (hS : HasConstantColumns S) {k : (Fin 2 → SimplexCategory)ᵒᵖ}
    (hk : k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌) :
    IsWeakEquivalence (hoPullback.snd ((rowsMap 1 (arrowFillers μ)).app k)
      ((arrowSelf μ ≫ rowsMap 1 (arrowFillers μ)).app k)) := by
  have hG := kanComplex_arrowFillers μ hX
  have := hG k
  have := kanComplex_rowDiagram 1 hG k
  have : SSet.KanComplex ((S ⋙ discrete).obj k) := discrete_kanComplex _
  rcases hk.symm with hk | hk
  · have := isIso_rowsMap_app 1 (X := arrowFillers μ) hk
    exact isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence (isWeakEquivalence_of_isIso _) _
  let Sd : NUpleSimplicialSpace.{u} 2 := S ⋙ discrete
  let p : arrowFillers μ ⟶ Sd :=
    { app := fun l => hoPullback.snd ((rowsMap 0 X).app l) ((μ ≫ rowsMap 0 X).app l)
      naturality := fun l l' u => hoPullback.map_snd _ _ _ ((rowsMap 0 X).naturality u).symm
        ((μ ≫ rowsMap 0 X).naturality u).symm }
  have hKS : ∀ l, SSet.KanComplex (Sd.obj l) := fun l => discrete_kanComplex _
  have := hKS k
  have := kanComplex_rowDiagram 1 hKS k
  have hp : ∀ l : (Fin 2 → SimplexCategory)ᵒᵖ, l.unop 0 = ⦋0⦌ →
      IsWeakEquivalence (p.app l) := fun l hl => by
    have := hX l
    have := kanComplex_rowDiagram 0 hX l
    have := hKS l
    have := isIso_rowsMap_app 0 (X := X) hl
    exact isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence (isWeakEquivalence_of_isIso _) _
  have hk' : (rowIndex 1).obj k.unop 0 = ⦋0⦌ := (rowIndex_obj_of_ne 1 (by decide) _).trans hk
  have hpR : IsWeakEquivalence ((rowDiagramMap 1 p).app k) :=
    @IsWeakEquivalence.vertexPower_map _ _ _ (hG _) (hKS _) _ (hp _ hk')
  have hself : arrowSelf μ ≫ p = 𝟙 Sd :=
    NatTrans.ext (funext (fillerLift_snd (rowsMap 0 X) μ μ rfl))
  have e₁ : (rowsMap 1 (arrowFillers μ)).app k ≫ (rowDiagramMap 1 p).app k =
      p.app k ≫ (rowsMap 1 Sd).app k :=
    NatTrans.congr_app (rowsMap_naturality 1 p) k
  have e₂ : (arrowSelf μ ≫ rowsMap 1 (arrowFillers μ)).app k ≫ (rowDiagramMap 1 p).app k =
      𝟙 (Sd.obj k) ≫ (rowsMap 1 Sd).app k :=
    NatTrans.congr_app ((Category.assoc (arrowSelf μ) (rowsMap 1 _) (rowDiagramMap 1 p)).trans
      ((congrArg (arrowSelf μ ≫ ·) (rowsMap_naturality 1 p)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ rowsMap 1 Sd) hself)))) k
  have hM := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hp k hk)
    (isWeakEquivalence_id (Sd.obj k)) hpR e₁ e₂
  have : Mono ((rowsMap 1 Sd).app k) :=
    @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun _ => (mono_iff_injective _).2 (hS k hk)
  let m : (monadRowDiagram 1 Sd).obj k ⟶
      discrete.obj (Fin ((k.unop 1).len + 1) → S.obj ((rowIndex 1).op.obj k)) :=
    { app := fun _ => ↾id
      naturality := fun _ _ _ => rfl }
  have : Mono m :=
    @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun _ => (mono_iff_injective _).2 fun _ _ hab => hab
  have sq : IsPullback (𝟙 (Sd.obj k)) (𝟙 _) ((rowsMap 1 Sd).app k) ((rowsMap 1 Sd).app k) :=
    IsKernelPair.id_of_mono _
  have := isIso_hoPullback_lift_of_isPullback (HasConstantPaths.of_mono m
    (hasConstantPaths_discrete _)) sq
  have hsnd : IsWeakEquivalence
      (hoPullback.snd ((rowsMap 1 Sd).app k) ((rowsMap 1 Sd).app k)) :=
    IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso (hoPullback.lift sq.w))
      ((congrArg IsWeakEquivalence (hoPullback.lift_snd sq.w)).mpr (isWeakEquivalence_id _))
  have := hM.comp hsnd
  rwa [hoPullback.map_snd, Category.comp_id] at this

/-- Where an index is `0` there is one class. -/
theorem bijective_cellClassesπ (hX : ∀ k, SSet.KanComplex (X.obj k)) (hS : HasConstantColumns S)
    {k : (Fin 2 → SimplexCategory)ᵒᵖ} (hk : k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌) :
    Function.Bijective ((cellClassesπ μ μ' h).app k) :=
  bijective_fillerClassesπ _ _ _ _ (kanComplex_arrowFillers μ hX)
    (kanComplex_rowDiagram 1 (kanComplex_arrowFillers μ hX))
    (isWeakEquivalence_cellFillers_snd μ hX hS hk)

end HigherFusion
