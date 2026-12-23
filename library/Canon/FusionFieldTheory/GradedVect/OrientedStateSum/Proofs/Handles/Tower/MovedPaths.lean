/-
Cells to other rows given by paths of simplices.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.MovedVectors
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.MovedRows

/-!
# Rows moved along paths of simplices

A path from the image of a simplex to another simplex gives invertible cells from the image of
its faces to the faces of the other.  Between edges which only rename the faces, the cell which
moves an edge has the class of the path of that face, so the long side moves along the long face
of the path.

## Main results

* `FusionFieldTheory.CosliceTwo.SimplexFamily.exists_movedPath`: **cells of a path from an image,
  and the classes of the moved edges.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SimplexFamily

/-- Renaming the ends of a cell keeps its class. -/
theorem arrow_eqToHom_comp_comp_eqToHom {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z}
    {p p' q q' : HoPoint hZ} (ep : p' = p) (eq : q = q') (f : p ⟶ q) :
    HoPoint.arrow (eqToHom ep ≫ f ≫ eqToHom eq) = HoPoint.arrow f := by
  subst ep eq
  simp

variable {W W' : SimplicialObject (SimplicialObject SSet.{0})} {S S' : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h : IsMarked σ}
  {h' : IsMarked σ'} (F : MarkMap h h') {N : ℕ}

/-- **A path from the image of a simplex gives invertible cells from the image of its faces**,
and the cell which moves an edge between renamed faces has the class of the path of that face. -/
theorem exists_movedPath (x : levelPoint W N) {y : levelPoint W' N}
    (γ : Δ[1] ⟶ (W' _⦋N⦌) _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ γ = SSet.const (mapPoint F.space x))
    (h₁ : intervalVertex 1 ≫ γ = SSet.const y) :
    ∃ m : CellFamily h' ((ofPoint x).image F.space) (ofPoint y),
      (∀ {p q : Fin (N + 1)} (hpq : p ≤ q), IsIso (m.at_ hpq)) ∧
      ∀ {a d : MarkedBicat h} {a' d' : MarkedBicat h'} (ha : F.pseudofunctor.obj a = a')
        (hd : F.pseudofunctor.obj d = d') {f : a ⟶ d} {f' : a' ⟶ d'} {p q : Fin (N + 1)}
        (hpq : p ≤ q) (e : (⟨(ofPoint x).edge hpq⟩ : HoPoint (h.isPinned.segal 1)) = f.point)
        (e' : (⟨(ofPoint y).edge hpq⟩ : HoPoint (h'.isPinned.segal 1)) = f'.point),
        HoPoint.arrow (hZ := h'.isPinned.segal 1)
            (movedLong F ha hd (ofPoint x) m hpq (eqToIso e) (eqToIso e')) =
          (pathArrow (γ ≫ (W'.map (SimplexCategory.mkHom (twoChain hpq)).op).app
            (op ⦋0⦌))).map (constMap _) := by
  have key : ∀ G : SimplexFamily W' (Fin (N + 1)), G = ofPoint (mapPoint F.space x) →
      ∃ m : CellFamily h' G (ofPoint y), (∀ {p q : Fin (N + 1)} (hpq : p ≤ q),
        IsIso (m.at_ hpq)) ∧ ∀ {p q : Fin (N + 1)} (hpq : p ≤ q),
        HoPoint.arrow (hZ := h'.isPinned.segal 1) (m.at_ hpq) =
          (pathArrow (γ ≫ (W'.map (SimplexCategory.mkHom (twoChain hpq)).op).app
            (op ⦋0⦌))).map (constMap _) := by
    rintro G rfl
    exact ⟨CellFamily.ofPath γ h₀ h₁, fun hpq => CellFamily.isIso_at_ofPath γ h₀ h₁ hpq,
      fun hpq => HoPoint.arrow_pathCell _ (pathEnd_comp_of_eq _ h₀) (pathEnd_comp_of_eq _ h₁)⟩
  obtain ⟨m, hiso, hm⟩ := key _ (image_ofPoint F.space x)
  refine ⟨m, fun hpq => hiso hpq, fun {a d a' d'} ha hd {f f' p q} hpq e e' => ?_⟩
  subst ha hd
  have hi : ((ofPoint x).imageIso F hpq (eqToIso e)).inv =
      eqToHom (congrArg HoPoint.mk (congrArg (fun z => mapPoint F.space z)
        (congrArg HoPoint.point e))).symm := by
    refine (cancel_epi ((ofPoint x).imageIso F hpq (eqToIso e)).hom).1 ?_
    rw [Iso.hom_inv_id]
    refine ((congrArg (· ≫ _) (mapCell_eqToHom h.isPinned h'.isPinned F.space
      (congrArg HoPoint.point e) (congrArg (fun z => mapPoint F.space z)
        (congrArg HoPoint.point e)) rfl rfl)).trans
        ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).symm
  change HoPoint.arrow (hZ := h'.isPinned.segal 1)
    ((ofPoint x).movedSide F m hpq (eqToIso e) (eqToIso e')) = _
  unfold movedSide
  rw [hi, eqToIso.hom]
  exact (arrow_eqToHom_comp_comp_eqToHom _ _ _).trans (hm hpq)

end FusionFieldTheory.CosliceTwo.SimplexFamily
