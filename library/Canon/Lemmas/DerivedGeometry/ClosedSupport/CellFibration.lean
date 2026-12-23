/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/SimplicialSet/KanComplex.lean
  Copyright (c) 2023 Johan Commelin. Authors: Johan Commelin, Joël Riou
-/
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.Cells.Basic
import Canon.Lemmas.DerivedGeometry.ReducedPoints.TowerMappingSpace

/-!
# Restriction along cells is a Kan fibration

Let `B[e]` be the extension of a commutative dg algebra `B` over a `ℚ`-algebra by cells attached
along cycles. Restriction `Map(B[e], S) → Map(B, S)` of mapping spaces is a Kan fibration: the
values of a horn on the cells extend to the simplex, and the error in their differentials is a
cycle that vanishes on the horn, hence bounds an element that does.

* `SSet.fibration_of_horn_lifting`: Kan fibrations by compatible families of faces.
* `DerivedGeometry.fibration_mapsPrecomp_ofCycles`: the restriction is a Kan fibration.
-/

universe u

open CategoryTheory Opposite Simplicial HomotopicalAlgebra SimplicialCategory
open SSet.modelCategoryQuillen

namespace SSet

/-- A map is a Kan fibration if compatible families of faces with a filler in the base have a
filler over it. -/
theorem fibration_of_horn_lifting {X Y : SSet.{u}} (p : X ⟶ Y)
    (h : ∀ ⦃n : ℕ⦄ ⦃i : Fin (n + 2)⦄ (f : ∀ (j : Fin (n + 2)) (_ : j ≠ i), Δ[n] ⟶ X)
      (_ : horn.IsCompatible f) (b : Δ[n + 1] ⟶ Y),
      (∀ j hj, f j hj ≫ p = stdSimplex.δ j ≫ b) →
        ∃ φ : Δ[n + 1] ⟶ X, (∀ j hj, stdSimplex.δ j ≫ φ = f j hj) ∧ φ ≫ p = b) :
    Fibration p := by
  rw [fibration_iff]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {t b} sq => ?_⟩
  obtain ⟨φ, hφ, hφb⟩ := h _ (horn.IsCompatible.of_hom t) b fun j hj => by
    rw [Category.assoc, sq.w, horn.ι_ι_assoc]
  exact ⟨⟨{ l := φ, fac_left := horn.hom_ext' (by simpa using hφ), fac_right := hφb }⟩⟩

end SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B : CommDGAlgCat.{u} k} {ι : Type u}
  (d : ι → ℕ) (z : ι → B.obj.carrier) (hz : ∀ i, z i ∈ B.obj.deg ((d i : ℤ) - 1))
  (hdz : ∀ i, B.obj.d (z i) = 0) (S : CommDGAlgCat.{u} k)

/-- **Restriction along cells is a Kan fibration of mapping spaces.** -/
theorem fibration_mapsPrecomp_ofCycles :
    Fibration (mapsPrecomp S (CellExtension.ofCycles B d z hz hdz).incl) := by
  refine SSet.fibration_of_horn_lifting _ fun n v f hf b hb => ?_
  let E := CellExtension.ofCycles B d z hz hdz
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
  have key (i : ι) : ∃ y ∈ ((tensorForms S).obj (op ⦋n + 1⦌)).obj.deg (d i : ℤ),
      (∀ j hj, ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom y =
        (g j hj).hom.toAlgHom (E.gen i)) ∧
      ((tensorForms S).obj (op ⦋n + 1⦌)).obj.d y = φ.hom.toAlgHom (z i) := by
    let x : Fin (n + 2) → formsPart S (d i : ℤ) _⦋n⦌ := fun j =>
      if hj : j ≠ v then ⟨(g j hj).hom.toAlgHom (E.gen i), (g j hj).hom.map_mem (E.gen_mem i)⟩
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
          ((mapsUnderFormsEquiv_map ..).symm.trans (h'.trans (mapsUnderFormsEquiv_map ..)))).symm
    obtain ⟨y, hy⟩ := exists_horn_eq hx
    have hy' (j : Fin (n + 2)) (hj : j ≠ v) :
        ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom y.1 =
          (g j hj).hom.toAlgHom (E.gen i) :=
      congrArg Subtype.val ((hy j hj).trans (hxj j hj))
    obtain ⟨c, hc, hc₀, hdc⟩ := exists_horn_primitive S v (m := (d i : ℤ))
      (b := φ.hom.toAlgHom (z i) - ((tensorForms S).obj (op ⦋n + 1⦌)).obj.d y.1)
      (sub_mem (φ.hom.map_mem (hz i)) (((tensorForms S).obj (op ⦋n + 1⦌)).obj.d_mem y.2))
      (fun j hj => by
        rw [map_sub, ((tensorForms S).map (SimplexCategory.δ j).op).hom.map_d, hy' j hj,
          ← (g j hj).hom.map_d, CellExtension.ofCycles_d_gen]
        exact sub_eq_zero.2 (congrArg
          (fun F : B ⟶ (tensorForms S).obj (op ⦋n⦌) => F.hom.toAlgHom (z i)) (hg j hj).symm))
      (by rw [map_sub, ← φ.hom.map_d, hdz, map_zero,
        ((tensorForms S).obj (op ⦋n + 1⦌)).obj.d_d, sub_zero])
    exact ⟨y.1 + c, add_mem y.2 hc, fun j hj => by rw [map_add, hy' j hj, hc₀ j hj, add_zero],
      by rw [map_add, hdc, add_sub_cancel]⟩
  choose y hy hyg hdy using key
  let G : E.total ⟶ (tensorForms S).obj (op ⦋n + 1⦌) :=
    CellExtension.liftCycles d z hz hdz φ hy hdy
  have hG₁ : E.incl ≫ G = φ := CellExtension.incl_lift (E := E) φ hy _
  have hG₂ (i : ι) : G.hom.toAlgHom (E.gen i) = y i := CellExtension.lift_gen (E := E) φ hy _ i
  refine ⟨SSet.yonedaEquiv.symm ((mapsUnderFormsEquiv E.total S _).symm G), fun j hj =>
    SSet.yonedaEquiv.injective ?_, SSet.yonedaEquiv.injective ?_⟩
  · rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    apply (mapsUnderFormsEquiv E.total S (op ⦋n⦌)).injective
    rw [SimplicialObject.δ, mapsUnderFormsEquiv_map, Equiv.apply_symm_apply]
    refine CellExtension.hom_ext (E := E) ?_ fun i => ?_
    · rw [← Category.assoc, hG₁]
      exact (hg j hj).symm
    · show ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom
        (G.hom.toAlgHom (E.gen i)) = _
      rw [hG₂]
      exact hyg i j hj
  · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    apply (mapsUnderFormsEquiv B S _).injective
    rw [mapsUnderFormsEquiv_mapsPrecomp, Equiv.apply_symm_apply]
    exact hG₁

end DerivedGeometry
