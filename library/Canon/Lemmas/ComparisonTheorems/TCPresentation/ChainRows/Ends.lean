/-
The two ends of a 2-cell.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.ChainRows.Cells
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.InnerHorns
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.RelativeProduct

/-!
# The two ends of a 2-cell

* `ComparisonTheorems.TCPresentation.exists_iso_of_arrowEnd`: isomorphisms from the two ends of an arrow
  extend to the arrow.
* `ComparisonTheorems.TCPresentation.innerFibration_ends`: the map from the row of the 2-cells of a
  bicategory that sends a 2-cell to its source and its target is an inner fibration.
-/

open CategoryTheory Limits Simplicial SSet Opposite Bicategory Published2.DuskinNerve stdSimplex
open CartesianMonoidalCategory MonoidalCategory
open Published.HigherCategory.ChainCategory (hcomp)

universe w v u

namespace ComparisonTheorems.TCPresentation

section

variable {C : Type u} [Category.{v} C]

/-- The source (`i = 1`) and the target (`i = 0`) of arrows, as chains of length zero. -/
abbrev arrowEnd (C : Type u) [Category.{v} C] (i : Fin 2) : (Fin 2 ⥤ C) ⥤ Fin 1 ⥤ C :=
  (Functor.whiskeringLeft _ _ _).obj (SimplexCategory.δ (n := 0) i).toOrderHom.monotone.functor

/-- Isomorphisms from the two ends of an arrow extend to an isomorphism of arrows. -/
theorem exists_iso_of_arrowEnd (F : Fin 2 ⥤ C) {h₁ h₀ : Fin 1 ⥤ C} (θ₁ : (arrowEnd C 1).obj F ≅ h₁)
    (θ₀ : (arrowEnd C 0).obj F ≅ h₀) :
    ∃ (H : Fin 2 ⥤ C) (e₁ : (arrowEnd C 1).obj H = h₁) (e₀ : (arrowEnd C 0).obj H = h₀)
      (θ : F ≅ H), (arrowEnd C 1).mapIso θ ≪≫ eqToIso e₁ = θ₁ ∧
        (arrowEnd C 0).mapIso θ ≪≫ eqToIso e₀ = θ₀ := by
  let o : Fin 2 → C := Fin.cases (h₁.obj 0) fun _ => h₀.obj 0
  let e : ∀ i, F.obj i ≅ o i := Fin.cases (θ₁.app 0) fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    exact θ₀.app 0
  refine ⟨F.copyObj o e, ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl, F.isoCopyObj o e,
    Iso.ext (NatTrans.ext (funext fun i => ?_)), Iso.ext (NatTrans.ext (funext fun i => ?_))⟩
  all_goals
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    simp only [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app]
    exact Category.comp_id _

end

/-- The source and the target of 2-cells are an inner fibration. -/
theorem innerFibration_ends (B : Type u) [Bicategory.{w, v} B] :
    InnerFibration (lift ((chainNerve B).map (SimplexCategory.δ (n := 0) 1).op)
        ((chainNerve B).map (SimplexCategory.δ (n := 0) 0).op) :
      (chainNerve B).obj (op ⦋1⦌) ⟶
        (chainNerve B).obj (op ⦋0⦌) ⊗ (chainNerve B).obj (op ⦋0⦌)) := by
  have : Quasicategory ((chainNerve B).obj (op ⦋1⦌)) :=
    inferInstanceAs (Quasicategory (duskinNerve (Chains B ⦋1⦌)))
  refine innerFibration_of_unique (fun h₀ hn h => Prod.ext
    (eq_of_innerHorn (B := Chains B ⦋0⦌) h₀ hn fun j hj => congrArg Prod.fst (h j hj))
    (eq_of_innerHorn (B := Chains B ⦋0⦌) h₀ hn fun j hj => congrArg Prod.snd (h j hj))) _
    fun a b t hab h₂ h₀ => ?_
  obtain ⟨x, hx⟩ := exists_cellVertex_eq ((duskinNerve (Chains B ⦋1⦌)).δ 1 a)
  obtain ⟨y, hy⟩ := exists_cellVertex_eq ((duskinNerve (Chains B ⦋1⦌)).δ 0 a)
  obtain ⟨z, hz⟩ := exists_cellVertex_eq ((duskinNerve (Chains B ⦋1⦌)).δ 0 b)
  obtain ⟨F, rfl⟩ := exists_cellEdge_eq hx.symm hy.symm
  obtain ⟨G, rfl⟩ := exists_cellEdge_eq (hab.symm.trans hy.symm) hz.symm
  obtain ⟨t₁, t₀⟩ := t
  have k₂ := (congrArg Prod.fst h₂).trans (chainNerve_map_cellEdge (SimplexCategory.δ 1) F)
  have k₀ := (congrArg Prod.fst h₀).trans (chainNerve_map_cellEdge (SimplexCategory.δ 1) G)
  have l₂ := (congrArg Prod.snd h₂).trans (chainNerve_map_cellEdge (SimplexCategory.δ 0) F)
  have l₀ := (congrArg Prod.snd h₀).trans (chainNerve_map_cellEdge (SimplexCategory.δ 0) G)
  obtain ⟨h, h₁⟩ := exists_cellEdge_eq_δ_one k₂ k₀
  obtain ⟨l, l₁⟩ := exists_cellEdge_eq_δ_one l₂ l₀
  obtain ⟨θ, rfl⟩ := exists_cellTriangle_eq k₂ k₀ h₁.symm
  obtain ⟨θ', rfl⟩ := exists_cellTriangle_eq l₂ l₀ l₁.symm
  obtain ⟨H, rfl, rfl, κ, rfl, rfl⟩ := exists_iso_of_arrowEnd (hcomp F G) θ θ'
  refine ⟨cellTriangle (B := Chains B ⦋1⦌) (f := F) (g := G) (h := H) κ, (δ_cellTriangle _).1,
    (δ_cellTriangle _).2.1, Prod.ext ?_ ?_⟩
  · exact (chainNerve_map_cellTriangle (SimplexCategory.δ 1) _).trans
      (congrArg cellTriangle (Iso.ext (Category.comp_id _).symm))
  · exact (chainNerve_map_cellTriangle (SimplexCategory.δ 0) _).trans
      (congrArg cellTriangle (Iso.ext (Category.comp_id _).symm))

end ComparisonTheorems.TCPresentation
