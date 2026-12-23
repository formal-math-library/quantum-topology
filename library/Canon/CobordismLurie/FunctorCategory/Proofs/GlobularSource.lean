import Canon.CobordismLow.Powers.Proofs.Principle
import Canon.CobordismLurie.FunctorCategory.Proofs.CellCore

/-!
# Maps out of an n-fold Segal space land in the core

In an n-fold Segal space, as in a walking cell, every component above a vanishing index comes from
the degeneracy above it. So its maps into a multi-simplicial space land in the core of the latter.
Into injectively fibrant diagrams the coherent transformations are the maps, so there the same holds
for coherent transformations.

## Main results

* `CobordismLurie.FunctorCategory.isWeakEquivalence_mapsToCoherent`
* `CobordismLurie.FunctorCategory.isWeakEquivalence_coherentNat_postcomp_of_mapSpace`
* `CobordismLurie.FunctorCategory.isIso_postcomp_coreι_of_surjective`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace CobordismLurie.FunctorCategory

open Canon CobordismLow.Powers CobordismProgram.Powers HigherCat.Bridge
open Canon.MultiSimplicialSpace (zeroAbove toZeroAbove)

universe u

section Index

variable {D : Type} [SmallCategory D] {G G' : D ⥤ SSet.{u}}

/-- Maps of diagrams, as coherent transformations, into a diagram on any index category. -/
noncomputable def mapsToCoherent (F G : D ⥤ SSet.{u}) :
    mapSpace F G ⟶ HigherCat.coherentNat F G :=
  mapSpace.postcomp F (InjectiveReplacement.unit G) ≫ (coherentNatIso F G).inv

/-- Into an injectively fibrant diagram the coherent transformations are the maps. -/
theorem isWeakEquivalence_mapsToCoherent (F : D ⥤ SSet.{u}) (hG : IsInjectivelyFibrant G) :
    Canon.IsWeakEquivalence (mapsToCoherent F G) :=
  (mapSpace.isWeakEquivalence_postcomp_of_levelwise
    (InjectiveReplacement.isLevelwiseWeakEquivalence_unit G) hG
    (InjectiveReplacement.isInjectivelyFibrant hG.kanComplex_obj) F).comp
      (IsWeakEquivalence.of_isIso _)

/-- Maps as coherent transformations commute with composition in the target. -/
theorem mapsToCoherent_comp_postcomp (F : D ⥤ SSet.{u}) (g : G ⟶ G') :
    mapsToCoherent F G ≫ HigherCat.coherentNat.postcomp F g =
      mapSpace.postcomp F g ≫ mapsToCoherent F G' := by
  rw [mapsToCoherent, mapsToCoherent, postcomp_eq, Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc, ← Category.assoc, ← mapSpace.postcomp_comp, ← mapSpace.postcomp_comp,
    InjectiveReplacement.unit_map]

/-- A map of injectively fibrant diagrams that is a weak equivalence on maps out of a diagram is
one on coherent transformations out of it. -/
theorem isWeakEquivalence_coherentNat_postcomp_of_mapSpace (F : D ⥤ SSet.{u}) (g : G ⟶ G')
    (hG : IsInjectivelyFibrant G) (hG' : IsInjectivelyFibrant G')
    (h : Canon.IsWeakEquivalence (mapSpace.postcomp F g)) :
    Canon.IsWeakEquivalence (HigherCat.coherentNat.postcomp F g) := by
  refine (IsWeakEquivalence.comp_iff_right (isWeakEquivalence_mapsToCoherent F hG)).1 ?_
  rw [mapsToCoherent_comp_postcomp]
  exact h.comp (isWeakEquivalence_mapsToCoherent F hG')

end Index

variable {n : ℕ}

/-- In an n-fold Segal space every component above a vanishing index comes from the degeneracy
above it. -/
theorem surjective_mapπ₀_toZeroAbove {E : MultiSimplicialSpace.{u} n}
    (hE : HigherCat.IsNFoldSegal E) (i : Fin n) (k : MultiSimplex n) (hk : k i = ⦋0⦌) :
    Function.Surjective (SSet.mapπ₀ (E.map (toZeroAbove i k).op)) := by
  obtain ⟨e, e', h⟩ := exists_toZeroAbove_eq i k hk
  rw [h, op_comp, op_comp, E.map_comp, E.map_comp]
  refine Function.Bijective.surjective ?_
  refine HigherCat.IsWeakEquivalence.bijective_mapπ₀
    (((HigherCat.isWeakEquivalence_of_isIso _).comp (hE.2 i k k)).comp
      (HigherCat.isWeakEquivalence_of_isIso _))

/-- In a walking cell every component above a vanishing index comes from the degeneracy above
it. -/
theorem surjective_mapπ₀_cell_toZeroAbove (l : MultiSimplex n) (i : Fin n) (k : MultiSimplex n)
    (hk : k i = ⦋0⦌) : Function.Surjective
      (SSet.mapπ₀ (((HigherCat.NUpleSimplicialSpace.cell.{u} n).obj l).map (toZeroAbove i k).op)) :=
  fun c => by
    obtain ⟨x, rfl⟩ := c.mk_surjective
    obtain ⟨y, hy⟩ := surjective_cellShape_map_toZeroAbove l i k hk (op ⦋0⦌) (ULift.up x.down)
    exact ⟨SSet.π₀.mk (ULift.up y.down), (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk
      (congrArg ULift.up (congrArg ULift.down hy) : ULift.up.{u} _ = ULift.up.{u} _))⟩

/-- Maps out of a multi-simplicial space in which every component above a vanishing index comes
from the degeneracy above it land in the core. -/
theorem isIso_postcomp_coreι_of_surjective {E : MultiSimplicialSpace.{u} n}
    (hE : ∀ (i : Fin n) (k : MultiSimplex n), k i = ⦋0⦌ →
      Function.Surjective (SSet.mapπ₀ (E.map (toZeroAbove i k).op)))
    (U : MultiSimplicialSpace.{u} n) : IsIso (mapSpace.postcomp E U.coreι) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro q
  rw [isIso_iff_bijective]
  refine ⟨fun φ φ' h => (cancel_mono U.coreι).1 h, fun φ => ?_⟩
  refine U.exists_comp_coreι φ fun k z => ?_
  obtain ⟨x, t⟩ := z
  intro i k' θ hk'
  obtain ⟨c, hc⟩ := hE i k' hk' (SSet.mapπ₀ (E.map θ.op) (SSet.π₀.mk x))
  obtain ⟨y, rfl⟩ := c.mk_surjective
  let g : ∀ a, E.obj a ⟶ U.obj a := fun a =>
    CartesianMonoidalCategory.lift (𝟙 _) (SSet.const t) ≫ φ.app a
  have hφ : ∀ {a b : (MultiSimplex n)ᵒᵖ} (f : a ⟶ b) (w : SSet.π₀ (E.obj a)),
      SSet.mapπ₀ (U.map f) (SSet.mapπ₀ (g a) w) = SSet.mapπ₀ (g b) (SSet.mapπ₀ (E.map f) w) := by
    intro a b f w
    rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply]
    refine congrArg (SSet.mapπ₀ · w) ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (φ.naturality f).symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ φ.app b) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have hgx : SSet.mapπ₀ (g k) (SSet.π₀.mk x) =
      SSet.π₀.mk ((φ.app k).app (op ⦋0⦌) (x, t)) := by
    refine (SSet.mapπ₀_mk _ x).trans (congrArg SSet.π₀.mk ?_)
    refine congrArg ((φ.app k).app (op ⦋0⦌)) (Prod.ext rfl ?_)
    change (SSet.stdSimplex.obj q.unop).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op t = t
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id]
    simp
  refine ⟨SSet.mapπ₀ (g (op (zeroAbove i k'))) (SSet.π₀.mk y), ?_⟩
  rw [hφ, hc, ← hφ, hgx]

end CobordismLurie.FunctorCategory
