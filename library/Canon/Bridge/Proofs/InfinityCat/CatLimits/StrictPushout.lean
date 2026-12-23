import Canon.Bridge.Proofs.InfinityCat.CatLimits.StrictPullback
import Canon.Lemmas.InfinityCat.CoherentNerveOp
import Canon.Lemmas.InfinityCat.Stable.SquareDuality

/-!
# Strict fibre products of mapping objects give pushout squares in a coherent nerve

Let `S` be a commutative square in the category underlying a simplicial category with Kan mapping
objects.  If the mapping objects into every object turn `S` into a pullback square in which one of
the maps to the last corner is a Kan fibration, then `S` is a pushout square of the coherent
nerve: reversed, it is a strict square of the opposite category.

## Main results

* `InfinityCat.isPullbackSquare_comp_iso_iff`: pullback squares under isomorphisms.
* `CoherentNerve.isPushoutSquare_strictSquare`.

See more: Lurie, *Higher topos theory*, Theorem 4.2.4.1.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet Limits HomotopicalAlgebra InfinityCat
open SSet.modelCategoryQuillen

namespace InfinityCat

/-- A final cone stays final under an isomorphism. -/
theorem isFinalCone_comp_iso {L X Y : SSet.{u}} {h : L ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌} (φ : X ≅ Y)
    (H : IsFinalCone h x) : IsFinalCone (h ≫ φ.hom) (φ.hom.app _ x) := by
  intro n G e h₀ h₁ hc hx
  obtain ⟨F, w, hF, hw, h₀', h₁'⟩ := H n (G ≫ φ.inv) (e ≫ φ.inv)
    (by rw [reassoc_of% h₀])
    (by rw [reassoc_of% h₁, Iso.hom_inv_id, Category.comp_id])
    (by rw [reassoc_of% hc, Iso.hom_inv_id, Category.comp_id])
    ((congrArg (φ.inv.app _) hx).trans (φ.hom_inv_id_app_apply _ x))
  refine ⟨F ≫ φ.hom, w ≫ φ.hom, ?_, ?_, ?_, ?_⟩
  · rw [reassoc_of% hF, Iso.inv_hom_id, Category.comp_id]
  · rw [reassoc_of% hw, Iso.inv_hom_id, Category.comp_id]
  · rw [reassoc_of% h₀']
  · rw [reassoc_of% h₁']

/-- A square is a pullback square exactly when its image under an isomorphism is one. -/
theorem isPullbackSquare_comp_iso_iff {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    (φ : X ≅ Y) (z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ X) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map (z ≫ φ.hom))
        ((unitSquareTriangle 1 0).map (z ≫ φ.hom)) ↔
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  rw [isPullbackSquare_iff_isFinalCone, isPullbackSquare_iff_isFinalCone]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := isFinalCone_comp_iso φ.symm h
    simp only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id] at h'
    have e := φ.hom_inv_id_app_apply (op ⦋0⦌) (z.app _ (unitSquareVertex 0 0))
    exact Eq.mp (congrArg (IsFinalCone _) e) h'
  · exact Category.assoc cospanCollapse z φ.hom ▸ isFinalCone_comp_iso φ h

end InfinityCat

namespace CoherentNerve

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The mapping objects of the opposite category. -/
theorem kanComplex_sHom_op [∀ X Y : C, KanComplex (sHom X Y)] (X Y : Cᵒᵖ) :
    KanComplex (sHom X Y) :=
  inferInstanceAs (KanComplex (sHom Y.unop X.unop))

variable (S : Fin 2 × Fin 2 ⥤ C)

/-- The square reversed, in the opposite category, with its coordinates exchanged. -/
def dualSquare : Fin 2 × Fin 2 ⥤ Cᵒᵖ where
  obj c := op (S.obj (c.2.rev, c.1.rev))
  map h := (S.map (homOfLE
    ⟨Fin.rev_le_rev.2 (leOfHom h).2, Fin.rev_le_rev.2 (leOfHom h).1⟩)).op
  map_id _ := congrArg Quiver.Hom.op ((congrArg S.map (Subsingleton.elim _ _)).trans (S.map_id _))
  map_comp _ _ := congrArg Quiver.Hom.op
    ((congrArg S.map (Subsingleton.elim _ _)).trans (S.map_comp _ _))

/-- The strict square of the reversed square is the reversed strict square. -/
theorem strictSquare_dualSquare :
    strictSquare (dualSquare S) ≫ (opNerveIso C).hom = opSquare (strictSquare S) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨s, t⟩ => ?_
  refine congrArg opObjEquiv.symm ?_
  exact enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ k w => rfl

/-- **A strict pullback of mapping objects out of a square, with a fibration, gives a pushout
square of the coherent nerve.** -/
theorem isPushoutSquare_strictSquare [∀ X Y : C, KanComplex (sHom X Y)]
    (h : ∀ T : C, IsPullback
      (eHomWhiskerRight SSet
        (S.map (homOfLE (by decide : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1)))) T)
      (eHomWhiskerRight SSet
        (S.map (homOfLE (by decide : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1)))) T)
      (eHomWhiskerRight SSet
        (S.map (homOfLE (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)))) T)
      (eHomWhiskerRight SSet
        (S.map (homOfLE (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1)))) T))
    (hfib : ∀ T : C, Fibration (eHomWhiskerRight SSet
      (S.map (homOfLE (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)))) T)) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (strictSquare S))
      ((unitSquareTriangle 1 0).map (strictSquare S)) := by
  have := kanComplex_sHom_op (C := C)
  have : Quasicategory (SimplicialNerve C).op := SSet.JoyalHorn.quasicategory_op
  rw [isPushoutSquare_iff_opSquare, ← strictSquare_dualSquare]
  exact (isPullbackSquare_comp_iso_iff (opNerveIso C) _).2
    (isPullbackSquare_strictSquare (dualSquare S) (fun T => h T.unop) (fun T => hfib T.unop))

end CoherentNerve
