import Canon.CobordismGeneral.Slices.Proofs.Evaluation
import Canon.CobordismLow.Structured.Proofs.Local.Faces

/-!
# Indices whose last entry is zero

An index whose last entry is zero corepresents the diagram corepresented by its other entries,
read in one direction more.  A face of it misses an end or a label exactly when the face in the
other directions does.

## Main definitions

* `CobordismGeneral.Values.initRead`: the other entries, as those with the last forgotten.
* `CobordismGeneral.Values.initCorep`: the comparison of the corepresented diagrams.

## Main results

* `CobordismGeneral.Values.isIso_initCorep`
* `CobordismGeneral.Values.face_mem_hullBoundary_initRead_iff`
-/

open CategoryTheory Simplicial Opposite CobordismLow
open CobordismLow.Local (corep face hullBoundary)
open CobordismGeneral.Slices (forgetLast)

noncomputable section

namespace CobordismGeneral.Values

variable {m r : ℕ} {k : Fin (m + 1) → SimplexCategory} {k₀ : Fin m → SimplexCategory}
  (h : (fun i : Fin m ↦ k i.castSucc) = k₀)

/-- The other entries of an index, as those with the last forgotten. -/
def initRead : Local.Index.mk r k₀ ⟶ (forgetLast m).obj (Local.Index.mk r k) :=
  eqToHom (congrArg (Local.Index.mk r) h.symm)

/-- The diagram corepresented by an index, in that of the other entries read in one direction
more. -/
def initCorep : corep (Local.Index.mk r k) ⟶ forgetLast m ⋙ corep (Local.Index.mk r k₀) :=
  CobordismLow.Slices.elementMap (F := forgetLast m ⋙ corep (Local.Index.mk r k₀))
    (d := Local.Index.mk r k) (initRead h)

/-- A map out of the index is read in the other entries. -/
theorem initCorep_app {d : Local.Index (m + 1)} {l : SimplexCategoryᵒᵖ}
    (z : Local.Index.mk r k ⟶ d) :
    ((initCorep h).app d).app l z = (initRead h ≫ (forgetLast m).map z :) :=
  rfl

/-- With last entry zero the two diagrams agree. -/
theorem isIso_initCorep (hk : (k (Fin.last m)).len = 0) :
    IsIso (initCorep (r := r) h) := by
  subst h
  have hsub : ∀ x, Subsingleton (x ⟶ k (Fin.last m)) := fun x ↦ ⟨fun f g ↦
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ Fin.ext
      (by have := (f.toOrderHom i).isLt; have := (g.toOrderHom i).isLt; omega)))⟩
  have : ∀ d, IsIso ((initCorep (r := r) (k := k) rfl).app d) := fun d ↦ by
    have : ∀ l, IsIso (((initCorep (r := r) (k := k) rfl).app d).app l) := fun l ↦ by
      refine (isIso_iff_bijective _).2 ⟨fun f g e ↦ Prod.ext ?_ ?_, fun p ↦
        ⟨Prod.mkHom p.1 (Quiver.Hom.op fun i ↦
          Fin.lastCases (motive := fun i ↦ d.2.unop i ⟶ k i)
          (SimplexCategory.const _ _ 0) (fun i ↦ p.2.unop i) i),
          Prod.ext (Category.id_comp p.1) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))⟩⟩
      · exact (Category.id_comp f.1).symm.trans
          ((congrArg Prod.fst e).trans (Category.id_comp g.1))
      · refine Quiver.Hom.unop_inj (funext fun i ↦ ?_)
        induction i using Fin.lastCases with
        | last => exact (hsub _).elim _ _
        | cast i =>
          exact (Category.comp_id (f.2.unop i.castSucc)).symm.trans
            ((congrFun (congrArg (fun t ↦ t.2.unop) e) i).trans
              (Category.comp_id (g.2.unop i.castSucc)))
      · exact (Category.comp_id (Fin.lastCases (motive := fun i ↦ d.2.unop i ⟶ k i)
          (SimplexCategory.const _ _ 0) (fun i ↦ p.2.unop i) i.castSucc)).trans
            (Fin.lastCases_castSucc _)
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- A face of the index misses an end or a label exactly when the face in the other entries
does. -/
theorem face_mem_hullBoundary_initRead_iff (hk : (k (Fin.last m)).len = 0)
    {d : Local.Index (m + 1)} (z : Local.Index.mk r k ⟶ d) :
    face (d := d) z ∈ hullBoundary r k ↔
      face (d := (forgetLast m).obj d) (initRead h ≫ (forgetLast m).map z) ∈
        hullBoundary r k₀ := by
  subst h
  refine Iff.trans ?_ (iff_of_eq (congrArg (fun g ↦ face (d := (forgetLast m).obj d) g ∈
    hullBoundary r _) (Category.id_comp ((forgetLast m).map z)).symm))
  refine not_congr (and_congr ⟨fun e i ↦ e i.castSucc, fun e i ↦ ?_⟩ Iff.rfl)
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨x, hx⟩ := Local.face_nonempty (d := d) z (Fin.last m)
    have hx0 : ∀ y : Fin ((k (Fin.last m)).len + 1), y = x := fun y ↦
      Fin.ext (by omega)
    exact ⟨(hx0 0).symm ▸ hx, (hx0 (Fin.last _)).symm ▸ hx⟩
  | cast i => exact e i

end CobordismGeneral.Values
