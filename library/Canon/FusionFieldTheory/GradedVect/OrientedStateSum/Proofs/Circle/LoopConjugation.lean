/-
The cells of freely homotopic loops.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.PinnedMoves
import Canon.FusionFieldTheory.Proofs.Boundary.FoldLoop
import Canon.FusionFieldTheory.Proofs.Powers.CircleLoop
import Canon.Lemmas.HigherCat.HomotopyClass

/-!
# Freely homotopic loops

A map out of the circle gives an endomorphism of its point at the base.  A homotopy of two such
maps is a square with one side twice, so the endomorphisms are conjugate by the arrow of that
side.  In the edges over some labels the cells of freely homotopic loops are thus conjugate.

## Main results

* `HigherCat.HoPoint.exists_iso_of_homotopyClass_circle`: **conjugate arrows.**
* `FusionFieldTheory.Boundary.exists_conjugate_of_homotopyClass_eq`: **conjugate cells.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open CobordismLow.DimensionTwo.DualPart HigherCat.Bridge
open FusionFieldTheory

noncomputable section

namespace HigherCat.HoPoint

variable {Z : SimplicialObject SSet.{0}} (hZ : IsSegalSpace Z)

/-- The ends of a loop are its point at the base. -/
theorem pathEnd_circleProj_comp {K : SSet.{0}} (l : circle ⟶ K) (i : Fin 2) :
    pathEnd (circleProj ≫ l) i = l.app (op ⦋0⦌) circleBase := by
  refine pathEnd_eq_of_comp_eq ?_
  rw [← Category.assoc, show intervalVertex i ≫ circleProj = SSet.const circleBase from
    (SSet.const_comp _ _).trans (congrArg SSet.const (circleProj_app_vertex i)), SSet.const_comp]

/-- The endomorphism of a loop at its base. -/
abbrev loopCell (l : circle ⟶ Z _⦋0⦌) :
    (⟨l.app (op ⦋0⦌) circleBase⟩ : HoPoint hZ) ⟶ ⟨l.app (op ⦋0⦌) circleBase⟩ :=
  pathCell (circleProj ≫ l) (pathEnd_circleProj_comp l 0) (pathEnd_circleProj_comp l 1)

/-- **Conjugate arrows**: freely homotopic loops have conjugate endomorphisms. -/
theorem exists_iso_of_homotopyClass_circle {l l' : circle ⟶ Z _⦋0⦌}
    (h : HomotopyClass.mk l = HomotopyClass.mk l') :
    ∃ θ : (⟨l.app (op ⦋0⦌) circleBase⟩ : HoPoint hZ) ≅ ⟨l'.app (op ⦋0⦌) circleBase⟩,
      loopCell hZ l ≫ θ.hom = θ.hom ≫ loopCell hZ l' := by
  replace h := HomotopyClass.mk_eq_mk_iff.1 h
  induction h with
  | refl a => exact ⟨Iso.refl _, by simp⟩
  | symm a b _ ih =>
    obtain ⟨θ, hθ⟩ := ih
    exact ⟨θ.symm, by rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, hθ,
      Iso.inv_hom_id_assoc]⟩
  | trans a b c _ _ ih ih' =>
    obtain ⟨θ, hθ⟩ := ih
    obtain ⟨θ', hθ'⟩ := ih'
    exact ⟨θ ≪≫ θ', by rw [Iso.trans_hom, ← Category.assoc, hθ, Category.assoc, hθ',
      Category.assoc]⟩
  | rel a b hab =>
    obtain ⟨H⟩ := hab
    let r : (Δ[1] : SSet.{0}) ⟶ Z _⦋0⦌ := lift (SSet.const circleBase) (𝟙 _) ≫ H.h
    let S := circleProj ▷ (Δ[1] : SSet.{0}) ≫ H.h
    have hside : ∀ i : Fin 2,
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ S = r := fun i ↦ by
      rw [← Category.assoc, lift_whiskerRight, SSet.const_comp, circleProj_app_vertex]
    have r₀ : pathEnd r 0 = a.app (op ⦋0⦌) circleBase := pathEnd_eq_of_comp_eq <| by
      rw [← H.h₀, ← SSet.const_comp, ← Category.assoc, ← Category.assoc, comp_lift,
        SSet.comp_const, Category.comp_id]
      rfl
    have r₁ : pathEnd r 1 = b.app (op ⦋0⦌) circleBase := pathEnd_eq_of_comp_eq <| by
      rw [← H.h₁, ← SSet.const_comp, ← Category.assoc, ← Category.assoc, comp_lift,
        SSet.comp_const, Category.comp_id]
      rfl
    let θ := pathCell (hZ := hZ) (p := ⟨a.app (op ⦋0⦌) circleBase⟩)
      (q := ⟨b.app (op ⦋0⦌) circleBase⟩) r r₀ r₁
    have : IsIso θ := (isPath_pathCell _ _ _).isIso
    refine ⟨asIso θ, pathCell_comp_pathCell_of_square S (p := ⟨a.app (op ⦋0⦌) circleBase⟩)
      (q := ⟨a.app (op ⦋0⦌) circleBase⟩) (p' := ⟨b.app (op ⦋0⦌) circleBase⟩)
      (q' := ⟨b.app (op ⦋0⦌) circleBase⟩) ?_ (hside 1) (hside 0) ?_
      (pathEnd_circleProj_comp a 0) (pathEnd_circleProj_comp a 1) r₀ r₁ r₀ r₁
      (pathEnd_circleProj_comp b 0) (pathEnd_circleProj_comp b 1)⟩
    · rw [← H.h₀]; rfl
    · rw [← H.h₁]; rfl

end HigherCat.HoPoint

namespace FusionFieldTheory.Boundary

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {k : SegalGamma} {x y : LabelBicat hC k} {f f' : x ⟶ y}

/-- **Conjugate cells**: the cells of freely homotopic loops of edges are conjugate. -/
theorem exists_conjugate_of_homotopyClass_eq
    {l l' : circle ⟶ (pinned ((C.obj k).cells 1) _⦋1⦌) _⦋0⦌}
    (h : HomotopyClass.mk l = HomotopyClass.mk l') (hf : l.app (op ⦋0⦌) circleBase = f.edge)
    (hf' : l'.app (op ⦋0⦌) circleBase = f'.edge) {η : f ⟶ f} {η' : f' ⟶ f'}
    (hη : IsPathCell η (circleProj ≫ l)) (hη' : IsPathCell η' (circleProj ≫ l')) :
    ∃ θ : f ≅ f', η ≫ θ.hom = θ.hom ≫ η' := by
  obtain ⟨θ, hθ⟩ := HoPoint.exists_iso_of_homotopyClass_circle
    ((isMarked_label hC k).isPinned.segal 1) h
  have e : (⟨l.app (op ⦋0⦌) circleBase⟩ : HoPoint ((isMarked_label hC k).isPinned.segal 1)) =
      MarkedArr.point f := congrArg HoPoint.mk hf
  have e' : (⟨l'.app (op ⦋0⦌) circleBase⟩ : HoPoint ((isMarked_label hC k).isPinned.segal 1)) =
      MarkedArr.point f' := congrArg HoPoint.mk hf'
  obtain rfl : η = eqToHom e.symm ≫ HoPoint.loopCell _ l ≫ eqToHom e :=
    HoPoint.arrow_injective (hη.trans (by
      rw [HoPoint.arrow_eqToHom_comp, HoPoint.arrow_comp_eqToHom, HoPoint.arrow_pathCell]))
  obtain rfl : η' = eqToHom e'.symm ≫ HoPoint.loopCell _ l' ≫ eqToHom e' :=
    HoPoint.arrow_injective (hη'.trans (by
      rw [HoPoint.arrow_eqToHom_comp, HoPoint.arrow_comp_eqToHom, HoPoint.arrow_pathCell]))
  let Θ : MarkedArr.point f ≅ MarkedArr.point f' := eqToIso e.symm ≪≫ θ ≪≫ eqToIso e'
  refine ⟨⟨Θ.hom, Θ.inv, Θ.hom_inv_id, Θ.inv_hom_id⟩, ?_⟩
  exact (by simp [Θ, reassoc_of% hθ] :
    (eqToHom e.symm ≫ HoPoint.loopCell _ l ≫ eqToHom e : MarkedArr.point f ⟶ MarkedArr.point f) ≫
      Θ.hom = Θ.hom ≫ (eqToHom e'.symm ≫ HoPoint.loopCell _ l' ≫ eqToHom e'))

end FusionFieldTheory.Boundary
