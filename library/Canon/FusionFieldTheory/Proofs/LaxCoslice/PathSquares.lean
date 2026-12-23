/-
Squares under an object from pinned paths of lax triangles.
-/
import Canon.FusionFieldTheory.Proofs.LaxCoslice.TrianglePaths

/-!
# Squares of paths of lax triangles

A pinned path of triangles with squares on their long sides between triangles whose sides are
named 1-morphisms gives a commutative square under the base: the arrow at the start, followed by
the cell of the path of the top, is the cell of the path of the first side followed by the arrow at
the end. Here the cells are told by their classes, so consecutive squares share the middle one.

## Main results

* `FusionFieldTheory.BicatCoslice.exists_pathCell`: the invertible cell of a path of edges.
* `FusionFieldTheory.BicatCoslice.homMk_triangleValue_square`: **the square of a path.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Extension
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.BicatCoslice

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h}

/-- **The cell of a path of edges** between two 1-morphisms is invertible. -/
theorem exists_pathCell {F F₀ : a ⟶ b} (P : (Δ[1] : SSet.{0}) ⟶ (W _⦋1⦌) _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ P = SSet.const F.edge)
    (h₁ : intervalVertex 1 ≫ P = SSet.const F₀.edge) :
    ∃ φ : F ≅ F₀, HoPoint.arrow (p := F.point) (q := F₀.point) φ.hom =
      (pathArrow P).map (constMap (W _⦋1⦌)) := by
  have hend : ∀ {i : Fin 2} {c}, intervalVertex i ≫ P = SSet.const c → pathEnd P i = c :=
    fun {i c} hc => (congrArg SSet.yonedaEquiv hc).trans (SSet.yonedaEquiv_const _)
  obtain ⟨w, hw⟩ := HoPoint.exists_arrow_eq (hZ := h.isPinned.segal 1)
    ((pathArrow P).map (constMap (W _⦋1⦌))) (p := F.point) (q := F₀.point)
    ((constMap_app_zero_apply _ _).trans (hend h₀))
    ((constMap_app_zero_apply _ _).trans (hend h₁))
  have := isIso_of_arrow_pathArrow w P hw
  exact ⟨isoOfCell (asIso w), hw⟩

variable {ω ω' : levelPoint W 2} {q q' : ((W _⦋1⦌) _⦋1⦌) _⦋0⦌}
  {Γ : (Δ[1] : SSet.{0}) ⟶ (W _⦋2⦌) _⦋0⦌} {Q : (Δ[1] : SSet.{0}) ⟶ (W _⦋1⦌) _⦋1⦌}
  (hΓ₀ : intervalVertex 0 ≫ Γ = SSet.const ω) (hΓ₁ : intervalVertex 1 ≫ Γ = SSet.const ω')
  (hQ₀ : intervalVertex 0 ≫ Q = SSet.const q) (hQ₁ : intervalVertex 1 ≫ Q = SSet.const q')
  (hQ : Q ≫ (W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
    Γ ≫ (W.map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌))

include hΓ₀ hΓ₁ hQ₀ hQ₁ hQ

/-- **The square of a path of lax triangles** between named sides. -/
theorem homMk_triangleValue_square {F F₀ : a ⟶ b} {g g' : b ⟶ c} {F' F₂ : a ⟶ c}
    (e₀₁ : edgeOf W ω 0 1 = F.edge) (e₁₂ : edgeOf W ω 1 2 = g.edge)
    (hs : edgeSource (W _⦋1⦌) q = edgeOf W ω 0 2) (ht : edgeTarget (W _⦋1⦌) q = F'.edge)
    (e₀₁' : edgeOf W ω' 0 1 = F₀.edge) (e₁₂' : edgeOf W ω' 1 2 = g'.edge)
    (hs' : edgeSource (W _⦋1⦌) q' = edgeOf W ω' 0 2) (ht' : edgeTarget (W _⦋1⦌) q' = F₂.edge)
    (φ : F ⟶ F₀) (hφ : HoPoint.arrow (p := F.point) (q := F₀.point) φ = (pathArrow (Γ ≫
      (W.map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋0⦌))).map (constMap (W _⦋1⦌)))
    (ψ : F' ⟶ F₂) (hψ : HoPoint.arrow (p := F'.point) (q := F₂.point) ψ = (pathArrow (Q ≫
      (W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).map (constMap (W _⦋1⦌))) :
    homMk (X := ⟨b, F⟩) (Y := ⟨c, F'⟩) g
          (triangleValue (h := h) (ω := ω) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
            (eqToHom (congrArg HoPoint.mk e₀₁)) (eqToHom (congrArg HoPoint.mk e₁₂))
            (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) q hs ht)) ≫
        adjustHom ψ =
      adjustHom φ ≫ homMk (X := ⟨b, F₀⟩) (Y := ⟨c, F₂⟩) g'
          (triangleValue (h := h) (ω := ω') (i := 0) (j := 1) (k := 2) (by decide) (by decide)
            (eqToHom (congrArg HoPoint.mk e₀₁')) (eqToHom (congrArg HoPoint.mk e₁₂'))
            (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) q' hs' ht')) := by
  obtain ⟨E₀, _, _⟩ := F
  obtain ⟨E₀', _, _⟩ := F₀
  obtain ⟨E₁, s₁, t₁⟩ := g
  obtain ⟨E₁', s₁', t₁'⟩ := g'
  obtain ⟨E₂, _, _⟩ := F'
  obtain ⟨E₂', _, _⟩ := F₂
  dsimp only at e₀₁ e₁₂ ht e₀₁' e₁₂' ht'
  subst e₀₁ e₁₂ ht e₀₁' e₁₂' ht'
  obtain ⟨w₁, hw₁⟩ := exists_pathCell (h := h)
    (F := (⟨edgeOf W ω 1 2, s₁, t₁⟩ : b ⟶ c)) (F₀ := (⟨edgeOf W ω' 1 2, s₁', t₁'⟩ : b ⟶ c))
    (Γ ≫ (W.map (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋0⦌))
    (by
      rw [← Category.assoc, hΓ₀, SSet.const_comp]
      exact congrArg SSet.const (congrArg (levelMap · ω) (by decide)))
    (by
      rw [← Category.assoc, hΓ₁, SSet.const_comp]
      exact congrArg SSet.const (congrArg (levelMap · ω') (by decide)))
  have : IsIso (show h.isPinned.Cell (edgeOf W ω 0 1) (edgeOf W ω' 0 1) from φ) :=
    isIso_of_arrow_pathArrow _ _ hφ
  have key := homMk_triangleValue_of_path (h := h) hΓ₀ hΓ₁ hQ₀ hQ₁ hQ
    (v := HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) q hs rfl) (HoPoint.arrow_edgeHom _ _ _)
    (v' := HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) q' hs' rfl) (HoPoint.arrow_edgeHom _ _ _)
    (w₀ := show h.isPinned.Cell (edgeOf W ω 0 1) (edgeOf W ω' 0 1) from φ) hφ (w₁ := w₁.hom) hw₁
        (e := ψ) hψ (𝟙 _) (𝟙 _) φ (by simp) (𝟙 _) (𝟙 _) w₁
    (by simp) (𝟙 _) (𝟙 _) ψ (by simp)
  simpa only [Category.comp_id, eqToHom_refl] using key

end FusionFieldTheory.BicatCoslice
