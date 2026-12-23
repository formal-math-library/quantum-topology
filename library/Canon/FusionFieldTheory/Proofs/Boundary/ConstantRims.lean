/-
Vertices of the cells of an injectively fibrant diagram.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.SquareBoundary
import Canon.CobordismGeneral.Values.Proofs.CapGood.FibreEdges

/-!
# Vertices of cells

The vertices of the cells of an injectively fibrant diagram at a fixed first index form Kan
fibrations.

## Main results

* `FusionFieldTheory.Boundary.fibration_vertexLeg_rows`: the vertices at a fixed first index form
  a fibration.
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismLow CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Boundary

variable {Z : Local.Diagram 2}

/-- The values at indices whose maps out are jointly injective form a fibration. -/
theorem fibration_lift_map (hF : Canon.IsInjectivelyFibrant Z) {d d₀ : Local.Index 2} {n : ℕ}
    (f : Fin (n + 1) → (d ⟶ d₀))
    (hf : ∀ {e : Local.Index 2} (g g' : d₀ ⟶ e) v v', f v ≫ g = f v' ≫ g' → v = v' ∧ g = g') :
    Fibration (vertexPower.lift (op ⦋n⦌) fun v => Z.map (f v)) := by
  let s := Local.sigmaDesc fun v : Fin (n + 1) => Local.corepMap (f v)
  have : Mono s := (NatTrans.mono_iff_mono_app _).2 fun d =>
    (NatTrans.mono_iff_mono_app _).2 fun l => (mono_iff_injective _).2 (by
      rintro ⟨v, g⟩ ⟨v', g'⟩ e
      have e' : f v ≫ g = f v' ≫ g' := e
      obtain ⟨rfl, rfl⟩ := hf g g' v v' e'
      rfl)
  have := Canon.mapSpace.fibration_precomp s hF
  let e := valueAt Z d₀
  let P : mapSpace (Local.sigmaDiagram fun _ : Fin (n + 1) => Local.corep d₀) Z ⟶
      (vertexPower.obj (op ⦋n⦌)).obj (Z.obj d₀) :=
    (Pi.lift fun v : Fin (n + 1) =>
      mapSpace.precomp (Local.sigmaι (X := fun _ : Fin (n + 1) => Local.corep d₀) v) Z) ≫
        vertexPower.lift (op ⦋n⦌) fun v =>
          Pi.π (fun _ : Fin (n + 1) => mapSpace (Local.corep d₀) Z) v ≫
          e.hom
  have : IsIso P := by
    have := Local.isIso_mapSpace_sigma (fun _ : Fin (n + 1) => Local.corep d₀) Z
    refine @IsIso.comp_isIso _ _ _ _ _ _ _ _ ⟨Pi.lift (fun v => vertexPower.π (op ⦋n⦌) _ v ≫ e.inv),
      Pi.hom_ext _ _ fun v => ?_, vertexPower.hom_ext fun v => ?_⟩
    · rw [Category.assoc, Pi.lift_π, ← Category.assoc, vertexPower.lift_π, Category.assoc,
        e.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, vertexPower.lift_π, ← Category.assoc, Pi.lift_π, Category.assoc,
        e.inv_hom_id, Category.comp_id, Category.id_comp]
  have h : Fibration ((valueAt Z d).inv ≫
      mapSpace.precomp s Z ≫ P) := inferInstance
  have key : ∀ v, (valueAt Z d).inv ≫ mapSpace.precomp s Z ≫
      mapSpace.precomp (Local.sigmaι v) Z ≫ e.hom = Z.map (f v) := fun v => by
    rw [Iso.inv_comp_eq, ← precomp_valueAt Z (f v), ← Category.assoc,
      ← Canon.mapSpace.precomp_comp]
    rfl
  have heq : vertexPower.lift (op ⦋n⦌) (fun v => Z.map (f v)) =
      (valueAt Z d).inv ≫ mapSpace.precomp s Z ≫ P :=
    vertexPower.hom_ext fun v => by
      refine Eq.trans (Eq.trans ?_ (key v).symm) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (vertexPower.lift_π (a := op ⦋n⦌) _ v)).trans
            (Pi.lift_π_assoc _ _ _))))))).symm
      exact vertexPower.lift_π (a := op ⦋n⦌) _ v
  exact heq ▸ h

/-- The rows at the vertices of the cells of an injectively fibrant diagram at a fixed first
index form a fibration, as the constant direction of a bisimplicial space. -/
theorem fibration_vertexLeg_rows (hF : Canon.IsInjectivelyFibrant Z) (r a n : ℕ) :
    Fibration (((vertexLeg ((labelCells Z r _⦋a⦌) ⋙ Functor.const SimplexCategoryᵒᵖ)).app
      (op ⦋n⦌)).app (op ⦋0⦌)) := by
  let f (v : Fin (n + 1)) :
      Local.Index.mk r (cellIndex a n) ⟶ Local.Index.mk r (cellIndex a 0) :=
    Local.vertexIndex r ((cellIndexFunctor 1 2).map
      ((𝟙 ⦋a⦌, SimplexCategory.const ⦋0⦌ ⦋n⦌ v) :
        ((⦋a⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋a⦌, ⦋n⦌)))
  have h := fibration_lift_map hF f fun {e} g g' v v' e' => by
    obtain rfl : v = v' := congrArg (fun z => Local.vertexMap z 1 0) e'
    refine ⟨rfl, Prod.ext ((Category.id_comp _).symm.trans
      ((congrArg Prod.fst e').trans (Category.id_comp _))) (Quiver.Hom.unop_inj (funext fun i =>
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))))⟩
    fin_cases i
    · have hx := congrArg (fun z => Local.vertexMap z 0 x) e'
      exact hx
    · exact Subsingleton.elim (α := Fin 1) _ _
  exact h

end FusionFieldTheory.Boundary
