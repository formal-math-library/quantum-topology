/-
The start of a chain of 2-cells.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.ChainRows.Cells
import Canon.Lemmas.ComparisonTheorems.TCPresentation.ChainRows.Segal
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.InnerHorns
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.RelativeProduct

/-!
# The start of a chain of 2-cells

* `ComparisonTheorems.TCPresentation.exists_iso_of_start`: an isomorphism from the start of a chain
  extends to the chain.
* `ComparisonTheorems.TCPresentation.innerFibration_start`: the map from a row of a bicategory to the row
  at `[0]` that sends a chain of 2-cells to its start is an inner fibration.
-/

open CategoryTheory Limits Simplicial SSet Opposite Bicategory Published2.DuskinNerve stdSimplex
open Published.HigherCategory.ChainCategory (hcomp)

universe w v u

namespace ComparisonTheorems.TCPresentation

section

variable {C : Type u} [Category.{v} C] {q : ℕ}

/-- The start of a chain, as a chain of length zero. -/
abbrev start (q : ℕ) : ⦋0⦌ ⟶ ⦋q⦌ :=
  SimplexCategory.const ⦋0⦌ ⦋q⦌ 0

/-- An isomorphism from the start of a chain extends to an isomorphism of chains. -/
theorem exists_iso_of_start (F : Fin (q + 1) ⥤ C) {h : Fin 1 ⥤ C}
    (θ : ((Functor.whiskeringLeft _ _ _).obj (start q).toOrderHom.monotone.functor).obj F ≅ h) :
    ∃ (H : Fin (q + 1) ⥤ C) (e : ((Functor.whiskeringLeft _ _ _).obj
      (start q).toOrderHom.monotone.functor).obj H = h) (θ' : F ≅ H),
        ((Functor.whiskeringLeft _ _ _).obj
          (start q).toOrderHom.monotone.functor).mapIso θ' ≪≫ eqToIso e = θ := by
  let o : Fin (q + 1) → C := Fin.cases (h.obj 0) fun i => F.obj i.succ
  let e : ∀ i, F.obj i ≅ o i := Fin.cases (θ.app 0) fun i => Iso.refl _
  refine ⟨F.copyObj o e, ComposableArrows.ext₀ rfl, F.isoCopyObj o e,
    Iso.ext (NatTrans.ext (funext fun i => ?_))⟩
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
  simp only [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app]
  exact Category.comp_id _

end

/-- The start of chains of 2-cells is an inner fibration. -/
theorem innerFibration_start (B : Type u) [Bicategory.{w, v} B] (q : ℕ) :
    InnerFibration ((chainNerve B).map (start q).op) := by
  have : Quasicategory ((chainNerve B).obj (op ⦋q⦌)) :=
    inferInstanceAs (Quasicategory (duskinNerve (Chains B ⦋q⦌)))
  refine innerFibration_of_triangles (B := Chains B ⦋0⦌) _ fun a b t hab h₂ h₀ => ?_
  obtain ⟨x, hx⟩ := exists_cellVertex_eq ((duskinNerve (Chains B ⦋q⦌)).δ 1 a)
  obtain ⟨y, hy⟩ := exists_cellVertex_eq ((duskinNerve (Chains B ⦋q⦌)).δ 0 a)
  obtain ⟨z, hz⟩ := exists_cellVertex_eq ((duskinNerve (Chains B ⦋q⦌)).δ 0 b)
  obtain ⟨F, rfl⟩ := exists_cellEdge_eq hx.symm hy.symm
  obtain ⟨G, rfl⟩ := exists_cellEdge_eq (hab.symm.trans hy.symm) hz.symm
  have k₂ := h₂.trans (chainNerve_map_cellEdge (start q) F)
  have k₀ := h₀.trans (chainNerve_map_cellEdge (start q) G)
  obtain ⟨h, h₁⟩ := exists_cellEdge_eq_δ_one k₂ k₀
  obtain ⟨θ, rfl⟩ := exists_cellTriangle_eq k₂ k₀ h₁.symm
  obtain ⟨H, rfl, θ', rfl⟩ := exists_iso_of_start (hcomp F G) θ
  refine ⟨cellTriangle (B := Chains B ⦋q⦌) (f := F) (g := G) (h := H) θ', (δ_cellTriangle _).1,
    (δ_cellTriangle _).2.1, ?_⟩
  exact (chainNerve_map_cellTriangle (start q) _).trans
    (congrArg cellTriangle (Iso.ext (Category.comp_id _).symm))

end ComparisonTheorems.TCPresentation
