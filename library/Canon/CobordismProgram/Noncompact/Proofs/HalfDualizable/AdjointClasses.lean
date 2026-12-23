import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerAdjoint
import Canon.CobordismProgram.Noncompact.Proofs.Caps.LeftAdjointEdge
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.ArrowClasses
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Adjoint morphisms of the homotopy category of the truncation

Two morphisms of the homotopy category of the truncation are adjoint when 1-morphisms having
them are adjoint in the homotopy bicategory of the cells.  A right adjoint is unique.

## Main definitions and results

* `CobordismProgram.Noncompact.AdjHom`
* `CobordismProgram.Noncompact.AdjHom.right_unique`, `AdjHom.comp`, `AdjHom.map`,
  `adjHom_inv`
* `CobordismProgram.Noncompact.exists_adjHom_iff`: having a right adjoint is being a left adjoint
  edge.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace CobordismProgram.Noncompact

variable {X Y : NUpleSimplicialSpace.{0} 2} (H : HasCompleteCells X)
  {A B D : hoCat ((truncation 1 1).obj X)}

/-- The morphism `g` is right adjoint to `f`: there are 1-morphisms having them which are
adjoint. -/
def AdjHom (f : A ⟶ B) (g : B ⟶ A) : Prop :=
  ∃ (a b : H.Bicat) (F : a ⟶ b) (G : b ⟶ a),
    Reads H F f ∧ Reads H G g ∧ Nonempty (Bicategory.Adjunction F G)

variable {H} {f : A ⟶ B} {g : B ⟶ A}

/-- All 1-morphisms having adjoint morphisms are adjoint. -/
theorem AdjHom.nonempty_adjunction (h : AdjHom H f g) {a b : H.Bicat} {F : a ⟶ b} {G : b ⟶ a}
    (hF : Reads H F f) (hG : Reads H G g) : Nonempty (Bicategory.Adjunction F G) := by
  obtain ⟨a', b', F', G', hF', hG', ⟨adj⟩⟩ := h
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨a'⟩ := a'
  obtain ⟨b'⟩ := b'
  obtain rfl : a' = a := hF'.src_eq.trans hF.src_eq.symm
  obtain rfl : b' = b := hF'.tgt_eq.trans hF.tgt_eq.symm
  obtain ⟨i⟩ := (hF'.eq_iff hF).1 rfl
  obtain ⟨j⟩ := (hG'.eq_iff hG).1 rfl
  exact ⟨(adj.ofIsoLeft i).ofIsoRight j⟩

/-- **A right adjoint is unique.** -/
theorem AdjHom.right_unique {g' : B ⟶ A} (h : AdjHom H f g) (h' : AdjHom H f g') : g = g' := by
  obtain ⟨a, b, F, G, hF, hG, ⟨adj⟩⟩ := h
  obtain ⟨G', hG'⟩ := exists_reads H g' hF.tgt_eq hF.src_eq
  obtain ⟨adj'⟩ := h'.nonempty_adjunction hF hG'
  exact (hG.eq_iff hG').2 ⟨Bicategory.conjugateIsoEquiv adj adj' (Iso.refl F)⟩

/-- Composites of adjoint morphisms are adjoint. -/
theorem AdjHom.comp {f' : B ⟶ D} {g' : D ⟶ B} (h : AdjHom H f g) (h' : AdjHom H f' g') :
    AdjHom H (f ≫ f') (g' ≫ g) := by
  obtain ⟨a, b, F, G, hF, hG, ⟨adj⟩⟩ := h
  let c : H.Bicat := ⟨cellPoint D.as⟩
  obtain ⟨F', hF'⟩ := exists_reads H f' (a := b) (b := c) hF.tgt_eq rfl
  obtain ⟨G', hG'⟩ := exists_reads H g' (a := c) (b := b) rfl hF.tgt_eq
  obtain ⟨adj'⟩ := h'.nonempty_adjunction hF' hG'
  exact ⟨a, c, _, _, hF.comp hF', hG'.comp hG, ⟨adj.comp adj'⟩⟩

variable (H) in
/-- An isomorphism is left adjoint to its inverse. -/
theorem adjHom_inv (f : A ⟶ B) [IsIso f] : AdjHom H f (inv f) := by
  let a : H.Bicat := ⟨cellPoint A.as⟩
  let b : H.Bicat := ⟨cellPoint B.as⟩
  obtain ⟨F, hF⟩ := exists_reads H f (a := a) (b := b) rfl rfl
  obtain ⟨G, hG⟩ := exists_reads H (inv f) (a := b) (b := a) rfl rfl
  obtain ⟨i⟩ := ((reads_id H (a := a) rfl).eq_iff (hF.comp hG)).1 (IsIso.hom_inv_id f).symm
  obtain ⟨j⟩ := ((hG.comp hF).eq_iff (reads_id H (a := b) rfl)).1 (IsIso.inv_hom_id f)
  exact ⟨a, b, F, G, hF, hG, Bicategory.nonempty_adjunction_of_iso_id i j⟩

/-- Maps preserve adjoint morphisms. -/
theorem AdjHom.map (h : AdjHom H f g) (φ : X ⟶ Y) (HY : HasCompleteCells Y) :
    AdjHom HY ((hoCat.map ((truncation 1 1).map φ)).map f)
      ((hoCat.map ((truncation 1 1).map φ)).map g) := by
  obtain ⟨a, b, F, G, hF, hG, ⟨adj⟩⟩ := h
  exact ⟨_, _, _, _, hF.map φ HY, hG.map φ HY,
    ⟨(cellsMarkMap φ H HY).pseudofunctor.mapAdjunction adj⟩⟩

/-- An adjunction is, in the cells, an adjunction cell on the two edges. -/
theorem AdjHom.exists_isAdjunctionCell (h : AdjHom H f g) {a b : H.Bicat} {F : a ⟶ b}
    {G : b ⟶ a} (hF : Reads H F f) (hG : Reads H G g) :
    ∃ ω : levelPoint (X.cells 1) 4, AdmitsAdjoints.IsAdjunctionCell (X.cells 1) ω ∧
      SSet.π₀.mk (edgeOf (X.cells 1) ω 1 2) =
        SSet.π₀.mk (mapPoint (pinnedι (X.cells 1)) F.edge) ∧
      SSet.π₀.mk (edgeOf (X.cells 1) ω 2 3) =
        SSet.π₀.mk (mapPoint (pinnedι (X.cells 1)) G.edge) := by
  obtain ⟨adj⟩ := h.nonempty_adjunction hF hG
  obtain ⟨ω, hω, h₁, h₂⟩ := CobordismLow.DimensionTwo.DualPart.exists_isAdjunctionCell adj
  exact ⟨_, UnitCounitCell.map (pinnedι (X.cells 1)) hω,
    (π₀_mk_edgeOf_map (pinnedι (X.cells 1)) ω 1 2).trans
      ((congrArg _ h₁).trans (SSet.mapπ₀_mk _ _)),
    (π₀_mk_edgeOf_map (pinnedι (X.cells 1)) ω 2 3).trans
      ((congrArg _ h₂).trans (SSet.mapπ₀_mk _ _))⟩

/-- **Having a right adjoint is being a left adjoint edge.** -/
theorem exists_adjHom_iff {a b : H.Bicat} {F : a ⟶ b} (hF : Reads H F f) :
    (∃ g, AdjHom H f g) ↔
      IsLeftAdjointEdge (X.cells 1) (mapPoint (pinnedι (X.cells 1)) F.edge) := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨G, hG⟩ := exists_reads H g hF.tgt_eq hF.src_eq
    obtain ⟨ω, hω, h₁, -⟩ := hg.exists_isAdjunctionCell hF hG
    exact ⟨ω, hω, h₁⟩
  · obtain ⟨G, hG⟩ := exists_rightAdjoint H.segalRow H.column (H.row _) F h
    obtain ⟨g, hg⟩ := exists_morphism G hF.tgt_eq hF.src_eq
    exact ⟨g, a, b, F, G, hF, hg, hG⟩

end CobordismProgram.Noncompact
