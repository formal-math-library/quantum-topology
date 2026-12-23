/-
The cells of loops of triangles in a marked space.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathSquare
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Bicategory
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.EdgePaths

/-!
# Cells of loops of triangles

A loop of triangles in a marked space has a cell on each of its three sides. The cell on the long
side is the horizontal composite of the cells on the short ones, along one comparison for all
loops at one triangle.

## Main results

* `FusionFieldTheory.Boundary.exists_conj_of_triangleLoop`: **the cell on the long side.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

universe u

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {M : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace M} {h : IsMarked σ} {a b c : MarkedBicat h}

/-- **The cell on the long side of a loop of triangles.** -/
theorem exists_conj_of_triangleLoop (t : levelPoint W 2) {f : a ⟶ b} {g : b ⟶ c} {k : a ⟶ c}
    (hf : f.edge = edgeOf W t 0 1) (hg : g.edge = edgeOf W t 1 2) (hk : k.edge = edgeOf W t 0 2) :
    ∃ ι : k ≅ f ≫ g, ∀ (P : Δ[1] ⟶ (W _⦋2⦌) _⦋0⦌), (∀ i, pathEnd P i = t) →
      ∀ (φ : f ⟶ f) (ψ : g ⟶ g) (χ : k ⟶ k),
        HoPoint.arrow (p := f.point) (q := f.point) φ = (pathArrow (P ≫ (W.map
          (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋0⦌))).map (constMap (W _⦋1⦌)) →
        HoPoint.arrow (p := g.point) (q := g.point) ψ = (pathArrow (P ≫ (W.map
          (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋0⦌))).map (constMap (W _⦋1⦌)) →
        HoPoint.arrow (p := k.point) (q := k.point) χ = (pathArrow (P ≫ (W.map
          (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌))).map (constMap (W _⦋1⦌)) →
        χ ≫ ι.hom = ι.hom ≫ φ ▷ g ≫ f ◁ ψ := by
  obtain ⟨f, hfs, hft⟩ := f
  obtain ⟨g, hgs, hgt⟩ := g
  obtain ⟨k, hks, hkt⟩ := k
  subst hf hg hk
  let B := bracket (f := ⟨_, hfs, hft⟩) (g := ⟨_, hgs, hgt⟩) (ω := t) (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (𝟙 _) (𝟙 _)
  have : IsIso B := isIso_bracket _ _
  refine ⟨isoOfCell (asIso B), fun P hP φ ψ χ hφ hψ hχ ↦ ?_⟩
  have := (h.isPinned.segal 2).1 0
  let T : levelPoint W 2 := triangleOf W t 0 1 2
  have hT : T = t := triangleOf_self t
  obtain ⟨w, hw⟩ := HoPoint.exists_arrow_eq (hZ := h.isPinned.segal 2)
    ((pathArrow P).map (constMap (W _⦋2⦌))) (p := ⟨T⟩) (q := ⟨T⟩)
    ((constMap_app_zero_apply _ _).trans ((hP 0).trans hT.symm))
    ((constMap_app_zero_apply _ _).trans ((hP 1).trans hT.symm))
  have side : ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) {x : levelPoint W 1} (e : levelMap θ T = x)
      (α : h.isPinned.Cell x x),
      HoPoint.arrow α = (pathArrow (P ≫ (W.map θ.op).app (op ⦋0⦌))).map (constMap (W _⦋1⦌)) →
      h.isPinned.face θ e e w = α := fun θ x e α hα ↦ HoPoint.arrow_injective (by
    rw [IsPinned.arrow_face, hw, hα, ← pathArrow_map, HoArrow.map_map, HoArrow.map_map,
      constMap_naturality])
  let α : h.isPinned.Cell (edgeOf W t 0 1) (edgeOf W t 0 1) := φ
  let β : h.isPinned.Cell (edgeOf W t 1 2) (edgeOf W t 1 2) := ψ
  have hpaste := paste_eq_face h.isPinned (α := α) (β := β)
    (hij := (by decide : (0 : Fin 3) ≤ 1)) (hjk := (by decide : (1 : Fin 3) ≤ 2))
    (hij' := (by decide : (0 : Fin 3) ≤ 1)) (hjk' := (by decide : (1 : Fin 3) ≤ 2)) w
    (side _ _ _ hφ) (side _ _ _ hψ)
  have hlong : h.isPinned.face (SimplexCategory.δ (1 : Fin 3))
      (IsPinned.levelMap_δ_one t (by decide) (by decide))
      (IsPinned.levelMap_δ_one t (by decide) (by decide)) w = χ := side _ _ _ hχ
  let φ' : (⟨edgeOf W t 0 1, hfs, hft⟩ : MarkedArr h a b).point ⟶ _ := φ
  let ψ' : (⟨edgeOf W t 1 2, hgs, hgt⟩ : MarkedArr h b c).point ⟶ _ := ψ
  have hx : horCell φ' (𝟙 (⟨edgeOf W t 1 2, hgs, hgt⟩ : MarkedArr h b c).point) ≫
      horCell (𝟙 (⟨edgeOf W t 0 1, hfs, hft⟩ : MarkedArr h a b).point) ψ' = horCell φ' ψ' :=
    (horCell_comp _ _ _ _).trans (congrArg₂ horCell (Category.comp_id φ') (Category.id_comp ψ'))
  refine Eq.trans ?_ (((bracket_horCell _ _ φ' ψ').trans (congrArg₂ (bracket _ _)
    (Category.id_comp φ') (Category.id_comp ψ'))).symm.trans (congrArg (B ≫ ·) hx.symm))
  refine Eq.trans (congrArg (· ≫ B) (hpaste.trans hlong).symm) ?_
  have e₁ : α ≫ (𝟙 _ : (⟨edgeOf W t 0 1⟩ : HoPoint (h.isPinned.segal 1)) ⟶ _) = φ' :=
    Category.comp_id (obj := HoPoint (h.isPinned.segal 1)) α
  have e₂ : β ≫ (𝟙 _ : (⟨edgeOf W t 1 2⟩ : HoPoint (h.isPinned.segal 1)) ⟶ _) = ψ' :=
    Category.comp_id (obj := HoPoint (h.isPinned.segal 1)) β
  show paste h.isPinned _ _ _ _ α β ≫ bracket _ _ _ _ = _
  rw [paste_bracket]
  exact congrArg₂ (bracket _ _) e₁ e₂

end FusionFieldTheory.Boundary
