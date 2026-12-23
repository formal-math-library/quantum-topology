/-
The characteristic maps of the simplices in a geometric realisation.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# The characteristic maps of simplices in the realisation

* `SSet.simplexMap σ`: the map of the topological simplex to the realisation given by `σ`.
* `SSet.simplexMap_map`, `SSet.toTop_map_simplexMap`: naturality.
* `SSet.exists_simplexMap_eq`: the images of the characteristic maps cover the realisation.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Limits

namespace SSet

variable {X Y : SSet.{u}}

/-- The characteristic map of a simplex in the realisation. -/
def simplexMap {n : ℕ} (σ : X _⦋n⦌) :
    C(_root_.stdSimplex ℝ (Fin (n + 1)), SSet.toTop.obj X) :=
  (SSet.toTop.map (yonedaEquiv.symm σ)).hom.comp
    ⟨(SimplexCategory.toTopHomeo ⦋n⦌).symm, (SimplexCategory.toTopHomeo ⦋n⦌).symm.continuous⟩

theorem simplexMap_apply {n : ℕ} (σ : X _⦋n⦌) (t : _root_.stdSimplex ℝ (Fin (n + 1))) :
    simplexMap σ t = SSet.toTop.map (yonedaEquiv.symm σ) ((SimplexCategory.toTopHomeo ⦋n⦌).symm t) :=
  rfl

/-- The characteristic map of a face or degeneracy is the characteristic map after the affine
map. -/
theorem simplexMap_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : X _⦋n⦌)
    (t : _root_.stdSimplex ℝ (Fin (m + 1))) :
    simplexMap (X.map f.op σ) t = simplexMap σ (_root_.stdSimplex.map f t) := by
  rw [simplexMap_apply, simplexMap_apply, SimplexCategory.toTopHomeo_symm_naturality_apply,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, yonedaEquiv_symm_naturality_left]

/-- The characteristic maps are natural in the simplicial set. -/
theorem toTop_map_simplexMap (φ : X ⟶ Y) {n : ℕ} (σ : X _⦋n⦌)
    (t : _root_.stdSimplex ℝ (Fin (n + 1))) :
    SSet.toTop.map φ (simplexMap σ t) = simplexMap (φ.app (op ⦋n⦌) σ) t := by
  rw [simplexMap_apply, simplexMap_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← yonedaEquiv_symm_comp]

/-- Every point of the realisation lies in the image of a characteristic map. -/
theorem exists_simplexMap_eq (x : SSet.toTop.obj X) :
    ∃ (n : ℕ) (σ : X _⦋n⦌) (t : _root_.stdSimplex ℝ (Fin (n + 1))), simplexMap σ t = x := by
  let _ : TopologicalSpace (Set PUnit.{u + 1}) := ⊤
  let B : TopCat.{u} := TopCat.of (Set PUnit.{u + 1})
  let f : SSet.toTop.obj X ⟶ B := TopCat.ofHom
    ⟨fun y => {_z | ∃ (n : ℕ) (σ : X _⦋n⦌) (t : _root_.stdSimplex ℝ (Fin (n + 1))),
      simplexMap σ t = y}, continuous_top⟩
  let g : SSet.toTop.obj X ⟶ B := TopCat.ofHom ⟨fun _ => Set.univ, continuous_top⟩
  have key : f = g := by
    refine (sSetTopAdj.homEquiv X B).injective ?_
    refine NatTrans.ext (funext fun m => ?_)
    obtain ⟨⟨n⟩⟩ := m
    refine ConcreteCategory.hom_ext _ _ fun σ => yonedaEquiv.symm.injective ?_
    refine ((yonedaEquiv_symm_comp σ _).symm.trans ?_).trans (yonedaEquiv_symm_comp σ _)
    rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left]
    congr 1
    ext z : 1
    exact Set.eq_univ_of_forall fun _ =>
      ⟨n, σ, SimplexCategory.toTopHomeo ⦋n⦌ z, by
        rw [simplexMap_apply, Homeomorph.symm_apply_apply]; rfl⟩
  have hx : PUnit.unit.{u + 1} ∈ f x := by
    rw [key]
    trivial
  exact hx

end SSet
