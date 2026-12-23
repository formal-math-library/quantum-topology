import Canon.Lemmas.DerivedGeometry.Cells.PushExtension
import Canon.Lemmas.DerivedGeometry.ClosedSupport.CellFibration

/-!
# Mapping spaces out of cell extensions

Restriction along any cell extension of a connective commutative dg algebra is a Kan fibration
of mapping spaces, and a pushout square of commutative dg algebras gives a pullback square of
mapping spaces.

* `DerivedGeometry.CellExtension.fibration_mapsPrecomp_incl`: the restriction is a Kan fibration.
* `DerivedGeometry.isPullback_mapsPrecomp_of_isPushout`: pushouts give pullbacks.
-/

universe u

open CategoryTheory Opposite Simplicial HomotopicalAlgebra SimplicialCategory Limits
open SSet.modelCategoryQuillen

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- **A pushout of commutative dg algebras gives a pullback of mapping spaces.** -/
theorem isPullback_mapsPrecomp_of_isPushout {A B C P : CommDGAlgCat.{u} k} {f : A ⟶ B}
    {g : A ⟶ C} {i : B ⟶ P} {j : C ⟶ P} (h : IsPushout f g i j) (S : CommDGAlgCat.{u} k) :
    IsPullback (mapsPrecomp S i) (mapsPrecomp S j) (mapsPrecomp S f) (mapsPrecomp S g) := by
  refine IsPullback.of_forall_isPullback_app fun m => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, fun x y hxy => ?_, fun x y hxy => ?_⟩
  · rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← mapsPrecomp_comp, ← mapsPrecomp_comp, h.w]
  · apply (mapsUnderFormsEquiv P S m).injective
    have h₁ := congrArg (mapsUnderFormsEquiv B S m) hxy.1
    have h₂ := congrArg (mapsUnderFormsEquiv C S m) hxy.2
    rw [mapsUnderFormsEquiv_mapsPrecomp, mapsUnderFormsEquiv_mapsPrecomp] at h₁ h₂
    exact h.hom_ext h₁ h₂
  · have h₁ := congrArg (mapsUnderFormsEquiv A S m) hxy
    rw [mapsUnderFormsEquiv_mapsPrecomp, mapsUnderFormsEquiv_mapsPrecomp] at h₁
    refine ⟨(mapsUnderFormsEquiv P S m).symm (h.desc _ _ h₁), ?_, ?_⟩
    · apply (mapsUnderFormsEquiv B S m).injective
      rw [mapsUnderFormsEquiv_mapsPrecomp, Equiv.apply_symm_apply, h.inl_desc]
    · apply (mapsUnderFormsEquiv C S m).injective
      rw [mapsUnderFormsEquiv_mapsPrecomp, Equiv.apply_symm_apply, h.inr_desc]

variable [Algebra ℚ k]

/-- **Restriction along a cell extension of a connective algebra is a Kan fibration of mapping
spaces.** -/
theorem CellExtension.fibration_mapsPrecomp_incl {B : CommDGAlgCat.{u} k} (E : CellExtension B)
    (hneg : ∀ m : ℤ, m < 0 → ∀ a ∈ B.obj.deg m, a = 0) (S : CommDGAlgCat.{u} k) :
    Fibration (mapsPrecomp S E.incl) := by
  refine SSet.fibration_of_horn_lifting _ fun n v f hf b hb => ?_
  let φ : B ⟶ (tensorForms S).obj (op ⦋n + 1⦌) :=
    mapsUnderFormsEquiv B S _ (SSet.yonedaEquiv b)
  let g (j : Fin (n + 2)) (hj : j ≠ v) : E.total ⟶ (tensorForms S).obj (op ⦋n⦌) :=
    mapsUnderFormsEquiv E.total S _ (SSet.yonedaEquiv (f j hj))
  have hg (j : Fin (n + 2)) (hj : j ≠ v) :
      E.incl ≫ g j hj = φ ≫ (tensorForms S).map (SimplexCategory.δ j).op := by
    have h := congrArg (fun y => mapsUnderFormsEquiv B S _ (SSet.yonedaEquiv y)) (hb j hj)
    rw [SSet.yonedaEquiv_comp, SSet.stdSimplex.yonedaEquiv_δ_comp, SimplicialObject.δ] at h
    exact (mapsUnderFormsEquiv_mapsPrecomp S _ _ _).symm.trans
      (h.trans (mapsUnderFormsEquiv_map ..))
  obtain ⟨G, hG₁, hG₂⟩ := CellExtension.exists_lift E φ hneg
    (J := {j : Fin (n + 2) // j ≠ v})
    (fun j => (tensorForms S).map (SimplexCategory.δ j.1).op) (fun j => g j.1 j.2)
    (fun j => hg j.1 j.2)
    (fun i => by
      let x : Fin (n + 2) → formsPart S (E.degree i : ℤ) _⦋n⦌ := fun j =>
        if hj : j ≠ v then
          ⟨(g j hj).hom.toAlgHom (E.gen i), (g j hj).hom.map_mem (E.gen_mem i)⟩
        else 0
      have hxj (j : Fin (n + 2)) (hj : j ≠ v) : x j =
          ⟨(g j hj).hom.toAlgHom (E.gen i), (g j hj).hom.map_mem (E.gen_mem i)⟩ := dif_pos hj
      have hx : IsHorn v x := by
        cases n with
        | zero => trivial
        | succ m =>
          intro a c hac hc ha
          have h := congrArg SSet.yonedaEquiv
            (hf a.castSucc c.succ ha hc (Fin.castSucc_lt_succ_iff.2 hac))
          rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at h
          simp only [Fin.pred_succ, Fin.castPred_castSucc] at h
          have h' := congrArg (mapsUnderFormsEquiv E.total S (op ⦋m⦌)) h
          simp only [SimplicialObject.δ] at h'
          rw [hxj _ ha, hxj _ hc]
          exact Subtype.ext (congrArg
            (fun t : E.total ⟶ (tensorForms S).obj (op ⦋m⦌) => t.hom.toAlgHom (E.gen i))
            ((mapsUnderFormsEquiv_map ..).symm.trans
              (h'.trans (mapsUnderFormsEquiv_map ..)))).symm
      obtain ⟨y, hy⟩ := exists_horn_eq hx
      exact ⟨y.1, y.2, fun j => congrArg Subtype.val ((hy j.1 j.2).trans (hxj j.1 j.2))⟩)
    (fun m c hc hc₀ hdc => by
      obtain ⟨e, he, he₀, hde⟩ := exists_horn_primitive S v (m := (m : ℤ)) (b := c) hc
        (fun j hj => hc₀ ⟨j, hj⟩) hdc
      exact ⟨e, he, fun j => he₀ j.1 j.2, hde⟩)
  refine ⟨SSet.yonedaEquiv.symm ((mapsUnderFormsEquiv E.total S _).symm G), fun j hj =>
    SSet.yonedaEquiv.injective ?_, SSet.yonedaEquiv.injective ?_⟩
  · rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    apply (mapsUnderFormsEquiv E.total S (op ⦋n⦌)).injective
    rw [SimplicialObject.δ, mapsUnderFormsEquiv_map, Equiv.apply_symm_apply]
    exact hG₂ ⟨j, hj⟩
  · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    apply (mapsUnderFormsEquiv B S _).injective
    rw [mapsUnderFormsEquiv_mapsPrecomp, Equiv.apply_symm_apply]
    exact hG₁

end DerivedGeometry
