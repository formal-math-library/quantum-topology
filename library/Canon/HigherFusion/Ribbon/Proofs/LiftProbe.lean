import Canon.HigherFusion.Ribbon.Proofs.LoopLift
import Canon.HigherFusion.Ribbon.Proofs.SectionRibbon
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridGaps

/-!
# Twisted sections that probe a framed section at a picture

On a cell of one gap and one height a grid is the object at its square.  So where twisted sections
show every object there and the calculus holds, a section on framed pictures agrees along any
picture out of the cell with the restriction of a twisted section.

## Main definitions

* `HigherFusion.HasTwistedValues θ J`: every grid on `J` is the value of a twisted section.

## Main results

* `HigherFusion.hasTwistedValues_of_squares`: from sections that show every object at the squares.
* `HigherFusion.exists_liftProbe`: the probe at a picture.
-/

open CategoryTheory MonoidalCategory Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] (θ : 𝟭 E ≅ 𝟭 E)

/-- Every grid on the cell is, up to isomorphism, the value at the identity of a twisted
section. -/
def HasTwistedValues (J : BoxCell) : Prop :=
  ∀ z : (cellGroupoids E).obj (op J), ∃ φ : TwistedSection θ (BoxCell.toPicture.obj J),
    Nonempty ((TwistedSection.value θ (J := J) (𝟙 _)).obj φ ≅ z)

variable {θ}

/-- With one gap and one height it is enough to show every object at the squares. -/
theorem hasTwistedValues_of_squares {J : BoxCell} (hJ : J.cell.len = ![1, 1, 0])
    (h : ∀ z : E, ∃ φ : TwistedSection θ (BoxCell.toPicture.obj J),
      ∀ (r : Fin (BoxCell.toIndex.obj J 0).len) (s : Fin (BoxCell.toIndex.obj J 1).len)
        (t : Fin ((BoxCell.toIndex.obj J 2).len + 1)),
        Nonempty ((gridDiagram.gap (k := op (BoxCell.toIndex.obj J)) r s t).obj
          ((TwistedSection.value θ (J := J) (𝟙 _)).obj φ) ≅ z)) :
    HasTwistedValues θ J := by
  intro z
  have h0 : (BoxCell.toIndex.obj J 0).len = 1 := congrFun hJ 0
  have h1 : (BoxCell.toIndex.obj J 1).len = 1 := congrFun hJ 1
  have h2 : (BoxCell.toIndex.obj J 2).len = 0 := congrFun hJ 2
  let r₀ : Fin (BoxCell.toIndex.obj J 0).len := ⟨0, by omega⟩
  let s₀ : Fin (BoxCell.toIndex.obj J 1).len := ⟨0, by omega⟩
  obtain ⟨φ, hφ⟩ := h ((gridDiagram.gap (k := op (BoxCell.toIndex.obj J)) r₀ s₀ 0).obj z)
  refine ⟨φ, ?_⟩
  have hu : ∀ (r : Fin (BoxCell.toIndex.obj J 0).len) (s : Fin (BoxCell.toIndex.obj J 1).len)
      (t : Fin ((BoxCell.toIndex.obj J 2).len + 1)), r = r₀ ∧ s = s₀ ∧ t = 0 := fun r s t =>
    ⟨Fin.ext (by have := r.isLt; omega), Fin.ext (by have := s.isLt; omega),
      Fin.ext (by have := t.isLt; simp; omega)⟩
  have he : ∀ r s t, Nonempty ((gridDiagram.gap (k := op (BoxCell.toIndex.obj J)) r s t).obj
      ((TwistedSection.value θ (J := J) (𝟙 _)).obj φ) ≅
        (gridDiagram.gap (k := op (BoxCell.toIndex.obj J)) r s t).obj z) := fun r s t => by
    obtain ⟨rfl, rfl, rfl⟩ := hu r s t
    exact hφ _ _ _
  obtain ⟨f, -⟩ := gridDiagram.existsUnique_hom_gap (fun r s t => (he r s t).some)
    fun r s t => (Fin.cast h2 t).elim0
  have : IsGroupoid ((cellGroupoids E).obj (op J)) := cellGroupoids.isGroupoid E (op J)
  exact ⟨@asIso _ _ _ _ f (IsGroupoid.all_isIso f)⟩

/-- The identity framed picture of a cell. -/
abbrev identityElement (J : BoxCell) : (framedSet (BoxCell.toFramed.obj J)).obj (op J) :=
  ULift.up (𝟙 _)

/-- **The probe**: along any picture out of a cell where the calculus holds and twisted sections
show every grid, a framed section receives the restriction of a twisted one. -/
theorem exists_liftProbe {J : BoxCell} (hc : HasCalculusAt (gridDelooping E) J)
    (hv : HasTwistedValues θ J) {X : FramedPictureCell}
    (σ : PseudoSection (framedSet X) (cellGroupoids E)) (y : (framedSet X).obj (op J)) :
    ∃ ψ : TwistedSection θ (FramedPictureCell.incl.obj (BoxCell.toFramed.obj J)),
      Nonempty ((framedShift (BoxCell.toFramed.obj J)).obj ψ.obj ⟶
        (PseudoSection.precomp (framedMap y.down.unop)).obj σ) := by
  obtain ⟨ψ, ⟨i⟩⟩ := hv (σ.obj y)
  refine ⟨ψ, ?_⟩
  have := isEquivalence_eval_of_hasCalculusAt hc
  have hy : (framedMap y.down.unop).app (op J) (identityElement J) = y :=
    ULift.ext _ _ (congrArg Quiver.Hom.op (Category.id_comp y.down.unop))
  exact ⟨(PseudoSection.eval (P := framedSet (BoxCell.toFramed.obj J)) (K := cellGroupoids E)
    (d := op J) (identityElement J)).preimage
      (i.hom ≫ eqToHom (congrArg σ.obj hy.symm))⟩

end HigherFusion

end
