/-
The arrow of a lax triangle along a path of triangles.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowPaths
import Canon.FusionFieldTheory.Proofs.LaxCoslice.TensorHom

/-!
# Arrows of triangles under an object along paths

A triangle with a square on its long side, with cells to edges of the bicategory, is an arrow
under the first vertex. Along a path of such triangles this arrow changes only by the cells of
the paths of its first side and of the top of its square: the cell of the path of the second side
is absorbed by the arrow.

## Main results

* `FusionFieldTheory.BicatCoslice.triangleValue_comp`: a cell after the value.
* `FusionFieldTheory.BicatCoslice.whiskerRight_triangleValue`: a cell before the first side.
* `FusionFieldTheory.BicatCoslice.homMk_triangleValue_of_path`: invariance along paths.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Extension
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.BicatCoslice

section Value

universe u

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h}
  {F : a ⟶ b} {g : b ⟶ c} {F' : a ⟶ c} {N : ℕ} {ω : levelPoint W N} {i j k : Fin (N + 1)}
  (hij : i ≤ j) (hjk : j ≤ k) (c₀ : h.isPinned.Cell (edgeOf W ω i j) F.edge) [IsIso c₀]
  (c₁ : h.isPinned.Cell (edgeOf W ω j k) g.edge) [IsIso c₁]

/-- A cell after the long side comes out of the value. -/
theorem triangleValue_comp (v : h.isPinned.Cell (edgeOf W ω i k) F'.edge) {F₂ : a ⟶ c}
    (ψ : F' ⟶ F₂) :
    triangleValue (F' := F₂) hij hjk c₀ c₁
        (CategoryStruct.comp (obj := HoPoint (h.isPinned.segal 1)) v ψ) =
      triangleValue hij hjk c₀ c₁ v ≫ ψ := by
  have := isIso_bracket (hij := hij) (hjk := hjk) c₀ c₁
  refine (cancel_epi (C := HoPoint (h.isPinned.segal 1)) (bracket hij hjk c₀ c₁)).1 ?_
  refine (bracket_comp_triangleValue hij hjk c₀ c₁ _).trans ?_
  refine Eq.trans ?_ (Category.assoc (obj := HoPoint (h.isPinned.segal 1)) _ _ _)
  exact congrArg (CategoryStruct.comp (obj := HoPoint (h.isPinned.segal 1)) · ψ)
    (bracket_comp_triangleValue hij hjk c₀ c₁ v).symm

/-- An invertible cell after the cell of the first side comes out of the value. -/
theorem whiskerRight_triangleValue {F₀ : a ⟶ b} (φ : F ⟶ F₀)
    (c₀' : h.isPinned.Cell (edgeOf W ω i j) F₀.edge) [IsIso c₀'] (hc : c₀ ≫ φ = c₀')
    (v : h.isPinned.Cell (edgeOf W ω i k) F'.edge) :
    φ ▷ g ≫ triangleValue hij hjk c₀' c₁ v = triangleValue hij hjk c₀ c₁ v := by
  have := isIso_bracket (hij := hij) (hjk := hjk) c₀ c₁
  refine (cancel_epi (C := HoPoint (h.isPinned.segal 1)) (bracket hij hjk c₀ c₁)).1 ?_
  refine Eq.trans ?_ (bracket_comp_triangleValue hij hjk c₀ c₁ v).symm
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) ((bracket_horCell c₀ c₁ φ (𝟙 g.point)).trans
    (congrArg₂ (bracket hij hjk) hc (Category.comp_id c₁)))).trans ?_
  exact bracket_comp_triangleValue hij hjk c₀' c₁ v

end Value

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {ω ω' : levelPoint W 2}
  {r r' : levelPoint W 1} {q q' : ((W _⦋1⦌) _⦋1⦌) _⦋0⦌}
  {Γ : (Δ[1] : SSet.{0}) ⟶ (W _⦋2⦌) _⦋0⦌} {Q : (Δ[1] : SSet.{0}) ⟶ (W _⦋1⦌) _⦋1⦌}
  (hΓ₀ : intervalVertex 0 ≫ Γ = SSet.const ω) (hΓ₁ : intervalVertex 1 ≫ Γ = SSet.const ω')
  (hQ₀ : intervalVertex 0 ≫ Q = SSet.const q) (hQ₁ : intervalVertex 1 ≫ Q = SSet.const q')
  (hQ : Q ≫ (W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
    Γ ≫ (W.map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌))
  {v : h.isPinned.Cell (edgeOf W ω 0 2) r} (hv : HoPoint.arrow v = HoArrow.ofEdge q)
  {v' : h.isPinned.Cell (edgeOf W ω' 0 2) r'} (hv' : HoPoint.arrow v' = HoArrow.ofEdge q')

include hΓ₀ hΓ₁ hQ₀ hQ₁ hQ hv hv'

/-- **Invariance along paths.** With `φ`, `η` and `ψ` the cells of the paths of the two short
sides and of the top, the arrow at the start followed by `ψ` is `φ` followed by that at the
end. -/
theorem homMk_triangleValue_of_path {a b c : MarkedBicat h} {F F₀ : a ⟶ b} {g g' : b ⟶ c}
    {F' F₂ : a ⟶ c} {w₀ : h.isPinned.Cell (edgeOf W ω 0 1) (edgeOf W ω' 0 1)} [IsIso w₀]
    (hw₀ : HoPoint.arrow w₀ = (pathArrow (Γ ≫ (W.map (SimplexCategory.δ (2 : Fin 3)).op).app
      (op ⦋0⦌))).map (constMap (W _⦋1⦌)))
    {w₁ : h.isPinned.Cell (edgeOf W ω 1 2) (edgeOf W ω' 1 2)}
    (hw₁ : HoPoint.arrow w₁ = (pathArrow (Γ ≫ (W.map (SimplexCategory.δ (0 : Fin 3)).op).app
      (op ⦋0⦌))).map (constMap (W _⦋1⦌)))
    {e : h.isPinned.Cell r r'} (he : HoPoint.arrow e = (pathArrow (Q ≫ (W _⦋1⦌).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).map (constMap (W _⦋1⦌)))
    (c₀ : h.isPinned.Cell (edgeOf W ω 0 1) F.edge) [IsIso c₀]
    (c₀' : h.isPinned.Cell (edgeOf W ω' 0 1) F₀.edge) [IsIso c₀']
    (φ : F ⟶ F₀) (hφ : c₀ ≫ φ = w₀ ≫ c₀')
    (c₁ : h.isPinned.Cell (edgeOf W ω 1 2) g.edge) [IsIso c₁]
    (c₁' : h.isPinned.Cell (edgeOf W ω' 1 2) g'.edge) [IsIso c₁']
    (η : g ≅ g') (hη : w₁ ≫ c₁' = c₁ ≫ η.hom)
    (d : h.isPinned.Cell r F'.edge) (d' : h.isPinned.Cell r' F₂.edge) (ψ : F' ⟶ F₂)
    (hψ : d ≫ ψ = e ≫ d') :
    homMk (X := ⟨b, F⟩) (Y := ⟨c, F'⟩) g
          (triangleValue (i := 0) (j := 1) (k := 2) (by decide) (by decide) c₀ c₁ (v ≫ d)) ≫
        adjustHom ψ =
      adjustHom φ ≫ homMk (X := ⟨b, F₀⟩) (Y := ⟨c, F₂⟩) g'
          (triangleValue (i := 0) (j := 1) (k := 2) (by decide) (by decide) c₀' c₁'
            (v' ≫ d')) := by
  refine (homMk_comp_adjustHom _ _ _).trans (Eq.trans ?_ (adjustHom_comp_homMk _ _ _).symm)
  refine homMk_eq η ?_
  have key := triangleValue_eq_whiskerLeft_of_path hΓ₀ hΓ₁ hQ₀ hQ₁ hQ hv hv' hw₀ hw₁ he c₀' c₁
    c₁' η.hom hη d'
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (Bicategory.whisker_exchange φ η.hom))).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (φ ▷ g ≫ ·) key.symm).trans ?_
  refine (whiskerRight_triangleValue (by decide) (by decide) c₀ c₁ φ (w₀ ≫ c₀') hφ _).trans ?_
  refine Eq.trans ?_ (triangleValue_comp (by decide) (by decide) c₀ c₁ (v ≫ d) ψ)
  exact congrArg (triangleValue (i := 0) (j := 1) (k := 2) _ _ c₀ c₁)
    ((congrArg (v ≫ ·) hψ.symm).trans (Category.assoc _ _ _).symm)

end FusionFieldTheory.BicatCoslice
