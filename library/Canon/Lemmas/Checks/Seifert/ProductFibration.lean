/-
The product of a closed surface with the circle as a Seifert fibration with a section.
-/
import Canon.Lemmas.Manifold3.SeifertBlocks.Fibration
import Canon.Lemmas.Manifold3.SeifertFibred.Base
import Canon.Lemmas.Manifold3.SeifertProduct
import Canon.Lemmas.Surface.ArcGraph

/-!
# Product Seifert fibrations over closed surfaces

A 3-manifold that is the product of a surface with the circle is Seifert fibred by the circles, the
surface is the space of fibres, and it is embedded as a section.

## Main results

* `Checks.exists_seifertFibration_of_prod_circle`
-/

open Set Topology
open scoped Manifold ContDiff

namespace Checks

open Manifold3

/-- Every point of a surface with charts to the plane has a closed disc as a neighbourhood. -/
theorem hasDiscNhds_of_chartedSpace (F : Type) [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] : HasDiscNhds F := fun x => by
  obtain ⟨e, he, rfl, -⟩ := Surface.exists_planeChart isOpen_univ (mem_univ x)
  refine ⟨e ∘ Subtype.val, he.isEmbedding.comp .subtypeVal, Filter.mem_of_superset
    ((he.isOpenMap _ Metric.isOpen_ball).mem_nhds
      ⟨0, Metric.mem_ball_self one_pos, rfl⟩) ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨⟨z, Metric.ball_subset_closedBall hz⟩, rfl⟩

/-- A closed oriented 3-manifold that is a product with the circle is fibred by the circles, over
the other factor and with a section. -/
theorem exists_seifertFibration_of_prod_circle {M : Type*} {F : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [CompactSpace M] [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    (e : M ≃ₜ F × Circle) (o : Manifold.Orientation (𝓡 3) M) :
    ∃ S : SeifertFibration M, (∀ x y, S.fibres x y ↔ (e x).1 = (e y).1) ∧
      Nonempty (F ≃ₜ Quotient S.fibres) ∧
      ∃ s : Quotient S.fibres → M, Continuous s ∧ ∀ q, Quotient.mk S.fibres (s q) = q := by
  let S := (SeifertFibration.prodCircle (hasDiscNhds_of_chartedSpace F)
    ((SeifertBlocks.isOrientableManifold_of_orientation o).of_homeomorph e)).map e.symm
  have hS : ∀ x y, S.fibres x y ↔ (e x).1 = (e y).1 := fun _ _ => Iff.rfl
  have hs : Continuous fun b : F => e.symm (b, 1) :=
    e.symm.continuous.comp (Continuous.prodMk_left 1)
  let g : F ≃ₜ Quotient S.fibres :=
    { toFun := fun b => S.fibreMk (e.symm (b, 1))
      invFun := Quotient.lift (fun x => (e x).1) fun x y hxy => (hS x y).1 hxy
      left_inv := fun b => by simp [SeifertFibration.fibreMk]
      right_inv := Quotient.ind fun x => S.fibreMk_eq_iff.2 ((hS _ _).2 (by simp))
      continuous_toFun := S.continuous_fibreMk.comp hs
      continuous_invFun := (continuous_fst.comp e.continuous).quotient_lift _ }
  exact ⟨S, hS, ⟨g⟩, fun q => e.symm (g.symm q, 1), hs.comp g.symm.continuous, g.apply_symm_apply⟩

end Checks
