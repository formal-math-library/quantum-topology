import Canon.Bridge.Proofs.FactorizationHomology.Finality.LandingIso
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SliceQuasicategory

/-!
# The projections of parts of slices

In every universe, the projection of a part of a slice over a vertex to the full part below it is
a right fibration when the part is all simplices with vertices there, and so when it is those
among them landing in an arrow that cancels.

## Main definitions

* `SSet.coneSlice.toPart`

## Main results

* `SSet.coneSlice.isRightFibration_toPart_arrowPart`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe w v u

noncomputable section

namespace SSet.coneSlice

open overVertex (fullSlice forget)

section

variable {X : SSet.{u}} {x : X _⦋0⦌} {P : X _⦋0⦌ → Prop}

theorem forget_mem_fullSubcomplex {m : SimplexCategoryᵒᵖ} {σ : (overVertex x).obj m}
    (h : σ ∈ (fullSlice x P).obj m) : (forget x).app m σ ∈ (X.fullSubcomplex_o P).obj m :=
  fun i ↦ (congrArg P
    (NatTrans.naturality_apply (forget x) (SimplexCategory.const ⦋0⦌ m.unop i).op σ)).mp (h i)

theorem mem_fullSlice_of_forget_mem {m : SimplexCategoryᵒᵖ} {σ : (overVertex x).obj m}
    (h : (forget x).app m σ ∈ (X.fullSubcomplex_o P).obj m) : σ ∈ (fullSlice x P).obj m :=
  fun i ↦ (congrArg P
    (NatTrans.naturality_apply (forget x) (SimplexCategory.const ⦋0⦌ m.unop i).op σ)).mpr (h i)

variable (A : (overVertex x).Subcomplex) (hA : A ≤ fullSlice x P)

/-- The projection of a part of a slice to the full part below it. -/
def toPart : (A : SSet.{u}) ⟶ (X.fullSubcomplex_o P : SSet.{u}) :=
  Subcomplex.lift (A.ι ≫ forget x) (by
    rintro m - ⟨σ, rfl⟩
    exact forget_mem_fullSubcomplex (hA m σ.2))

/-- The projection of the whole part of a slice is a right fibration. -/
theorem isRightFibration_toPart_fullSlice [Quasicategory X] :
    IsRightFibration_o (toPart (fullSlice x P) le_rfl) := by
  have hle : fullSlice x P ≤ (X.fullSubcomplex_o P).preimage (forget x) :=
    fun m σ hσ ↦ forget_mem_fullSubcomplex hσ
  have : IsIso (Subcomplex.homOfLE hle) :=
    ⟨Subcomplex.homOfLE fun m σ hσ ↦ mem_fullSlice_of_forget_mem hσ, rfl, rfl⟩
  have e : toPart (fullSlice x P) le_rfl =
      Subcomplex.homOfLE hle ≫ (X.fullSubcomplex_o P).fromPreimage (forget x) := rfl
  rw [e]
  exact IsRightFibration_o.comp (fun _ _ _ ↦ inferInstance)
    ((isRightFibration_overVertex_forget x).fromPreimage _)

end

variable {C : Type w} [Category.{v} C] [SimplicialCategory C]
  {y x : (SimplicialNerve C) _⦋0⦌} {G : Arrow (point y)} {Q : (SimplicialNerve C) _⦋0⦌ → Prop}

theorem arrowPart_le : arrowPart G Q ≤ fullSlice y Q := fun _ _ h ↦ h.2

variable (hx : point x = G.obj)

theorem toSource_mem {m : SimplexCategoryᵒᵖ} (σ : (arrowPart G Q : SSet.{max w v}).obj m) :
    (toSource G hx).app m ⟨σ.1, σ.2.1⟩ ∈ (fullSlice x Q).obj m := by
  refine mem_fullSlice_of_forget_mem ?_
  rw [show (forget x).app m ((toSource G hx).app m ⟨σ.1, σ.2.1⟩) = (forget y).app m σ.1 from
    ConcreteCategory.congr_hom (NatTrans.congr_app (toSource_forget G hx) m) _]
  exact forget_mem_fullSubcomplex σ.2.2

/-- The part landing in an arrow with vertices in a class as that part of the slice over its
source. -/
def arrowPartToSource :
    (arrowPart G Q : SSet.{max w v}) ⟶ (fullSlice x Q : SSet.{max w v}) :=
  Subcomplex.lift (Subcomplex.homOfLE inf_le_left ≫ toSource G hx) (by
    rintro m - ⟨σ, rfl⟩
    exact toSource_mem hx σ)

theorem arrowPartToSource_toPart :
    arrowPartToSource (Q := Q) hx ≫ toPart (fullSlice x Q) le_rfl =
      toPart (arrowPart G Q) arrowPart_le := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (toSource_forget G hx) m) ⟨σ.1, σ.2.1⟩

theorem isIso_arrowPartToSource : IsIso (arrowPartToSource (Q := Q) hx) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  refine (isIso_iff_bijective _).2 ⟨fun σ τ h ↦ ?_, fun τ ↦ ?_⟩
  · exact Subtype.ext (congrArg Subtype.val
      (toSource_injective hx (a₁ := ⟨σ.1, σ.2.1⟩) (a₂ := ⟨τ.1, τ.2.1⟩)
        (congrArg Subtype.val h)) :)
  · have := isIso_toSource (G := G) hx
    obtain ⟨σ, hσ⟩ := ((isIso_iff_bijective _).1
      (inferInstance : IsIso ((toSource G hx).app m))).2 τ.1
    refine ⟨⟨σ.1, σ.2, mem_fullSlice_of_forget_mem ?_⟩, Subtype.ext hσ⟩
    rw [show (forget y).app m σ.1 = (forget x).app m ((toSource G hx).app m σ) from
      (ConcreteCategory.congr_hom (NatTrans.congr_app (toSource_forget G hx) m) σ).symm, hσ]
    exact forget_mem_fullSubcomplex τ.2

include hx in
/-- The part landing in an arrow projects by a right fibration. -/
theorem isRightFibration_toPart_arrowPart [Quasicategory (SimplicialNerve C)] :
    IsRightFibration_o (toPart (arrowPart G Q) arrowPart_le) := by
  have := isIso_arrowPartToSource (Q := Q) hx
  rw [← arrowPartToSource_toPart hx]
  exact IsRightFibration_o.comp (fun _ _ _ ↦ inferInstance) isRightFibration_toPart_fullSlice

include hx in
/-- The part landing in an arrow has the diagonal property exactly if the slice over its source
has it. -/
theorem isDiagonalEquivalence_toPart_arrowPart_of
    (h : IsDiagonalEquivalence (toPart (fullSlice x Q) le_rfl)) :
    IsDiagonalEquivalence (toPart (arrowPart G Q) arrowPart_le) := by
  have := isIso_arrowPartToSource (Q := Q) hx
  exact IsDiagonalEquivalence.of_iso (asIso (arrowPartToSource (Q := Q) hx)).symm
    ((Iso.inv_comp_eq _).2 (arrowPartToSource_toPart hx).symm) h

end SSet.coneSlice
