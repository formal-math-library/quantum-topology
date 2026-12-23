/-
Factorization homology of marked surfaces keeps when edges are replaced.
-/
import Canon.Lemmas.PrOperad.CellMap.EdgeGauge
import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.UniversalEdges
import Canon.Bridge.Proofs.InfinityCat.LeftKanExtensionInvariant
import Canon.FactorizationHomology.MarkedPointSurface

/-!
# Gauges of maps on marked surfaces

* `CellMap.isSymMonFunctor_comp_replace`: a replacement keeps the maps symmetric monoidal.
* `CellMap.isMarkedSurfaceFactorizationHomology_gauged`: and factorization homology of marked
  surfaces.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge.CellMap

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [Field k] {K : SSet.{w + 2}} (D : CellMap k K)
  (g : ∀ {a b : K _⦋0⦌}, SSet.Edge a b → (D.obj a ⟶ D.obj b))
  (η : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b), g e ⟶ D.map e)
  (g_id : ∀ a : K _⦋0⦌, g (SSet.Edge.id a) = 𝟙 (D.obj a))
  (η_id : ∀ a : K _⦋0⦌, η (SSet.Edge.id a) = eqToHom ((g_id a).trans (D.map_id a).symm))

/-- Universal edges stay universal under a replacement, so symmetric monoidal maps stay so. -/
theorem isSymMonFunctor_comp_replace {L : SSet.{w + 2}} (f : L ⟶ K) {p : L ⟶ NFin.{w + 2}}
    (h : IsSymMonFunctor p (PrOp.proj.{w} k) (f ≫ D.toHom)) :
    IsSymMonFunctor p (PrOp.proj.{w} k) (f ≫ (D.replace g η g_id η_id).toHom) := by
  refine ⟨((Category.assoc _ _ _).trans ((congrArg (f ≫ ·)
    (D.toHom_replace_proj g η g_id η_id)).trans (Category.assoc _ _ _).symm)).trans h.1,
    fun e he => ?_⟩
  let ed := SSet.Edge.mk' (f.app (op ⦋1⦌) e)
  have hD : IsCoCartesianEdge (PrOp.proj.{w} k) (PrOp.edge (D.map ed)) :=
    (D.toHom_app_edge ed) ▸ h.2 e he
  exact (congrArg (IsCoCartesianEdge (PrOp.proj.{w} k))
    ((D.replace g η g_id η_id).toHom_app_edge ed)).mpr
      (isUniversalHom_of_iso (isUniversalHom_of_isCoCartesianEdge _ hD) (η ed)).isCoCartesianEdge

/-- Factorization homology of marked surfaces with prescribed morphisms at some edges is
factorization homology of marked surfaces. -/
theorem isMarkedSurfaceFactorizationHomology_gauged (D : CellMap k (Mkd2Op.{w + 1}).1)
    {Std : Set D.Prescription} (hStd : D.IsConsistent Std)
    (hD : IsMarkedSurfaceFactorizationHomology.{w + 1, w} (PrOp.proj k) D.toHom) :
    IsMarkedSurfaceFactorizationHomology.{w + 1, w} (PrOp.proj k) (D.gauged hStd).toHom := by
  obtain ⟨hq, hdisk, hall, hkan⟩ := hD
  have := hq
  refine ⟨hq, D.isSymMonFunctor_comp_replace _ _ _ _ _ hdisk, ?_, fun S hS => ?_⟩
  · simpa only [Category.id_comp, gauged] using
      D.isSymMonFunctor_comp_replace _ _ _ _ (𝟙 _) ((Category.id_comp D.toHom).symm ▸ hall)
  · exact IsLeftKanExtendedAt.of_areNaturallyEquivalentOver hall.1
      (areNaturallyEquivalentOver_gauged hStd) (hkan S hS)

end FactorizationHomology.Bridge.CellMap

end
