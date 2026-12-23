import Canon.InfinityCat.TensorColimits
import Canon.Lemmas.InfinityCat.GoodOfCompatible

/-!
# Tensoring with objects preserves colimits

Let `r` be the monoidal infinity-category given by a symmetric monoidal infinity-category whose
tensor product is compatible with colimits of a shape.  Then tensoring for `r` with an object on
either side preserves these colimits.

## Main results

* `ComparisonTheorems.CompositeAlgebra.preservesColimitsOfShape_of_isBinaryTensor`
-/

universe u

open CategoryTheory SSet Simplicial Limits InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

variable {D V K : SSet.{u}} {q : V ⟶ NFin.{u}} {t : D ⟶ V} {r : D ⟶ NDelta.{u} 1}

/-- Tensoring with an object preserves the colimits that the symmetric monoidal infinity-category is
compatible with, if the pullback along the cut functor carries coCartesian edges to coCartesian
edges. -/
theorem preservesColimitsOfShape_of_isBinaryTensor (sq : IsPullback t r q (NDelta.cut.{u} 1))
    (hdesc : ∀ e : D _⦋1⦌, IsCoCartesianEdge r e → IsCoCartesianEdge q (t.app _ e))
    (h : IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u}) q)
    {Y : (deltaUnderlying 1 r : SSet.{u}) _⦋0⦌}
    {T : (deltaUnderlying 1 r : SSet.{u}) ⟶ deltaUnderlying 1 r}
    (hT : IsBinaryTensor r (𝟙 _) (const Y) T ∨ IsBinaryTensor r (const Y) (𝟙 _) T) :
    PreservesColimitsOfShape K T := by
  let e := fibreIsoOfIsPullback sq (NDelta.corolla.{u} 1)
  let ψ := fibreIsoOfIsPullback sq (NDelta.pt.{u} DeltaN.two)
  suffices hP : PreservesColimitsOfShape K (e.inv ≫ T ≫ e.hom) by
    have := hP.iso_comp_iso e e.symm
    simpa only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc] using this
  have key : ∀ (i : Fin 2) (A : Fin 2 → ((deltaUnderlying 1 r : SSet.{u}) ⟶ deltaUnderlying 1 r)),
      A i = 𝟙 _ → (∀ j, j ≠ i → A j = const Y) → IsBinaryTensor r (A 0) (A 1) T →
        PreservesColimitsOfShape K (e.inv ≫ T ≫ e.hom) := by
    rintro i A hi hj ⟨F, S, L, hF, hS, rfl, h₀, h₁⟩
    have hL : ∀ j, AreNaturallyEquivalent ((e.inv ≫ L ≫ ψ.hom) ≫ ψ.inv ≫ F j ≫ e.hom)
        (e.inv ≫ A j ≫ e.hom) := fun j => by
      have hA : AreNaturallyEquivalent (L ≫ F j) (A j) := by fin_cases j <;> assumption
      simpa only [Category.assoc, Iso.hom_inv_id_assoc] using (hA.comp_right e.hom).comp_left e.inv
    refine h.2 2 _ _ (fun _ => (NDelta.cut.{u} 1).app _ (NDelta.corolla 1))
      (fun j => (NDelta.cellEdge DeltaN.two fun _ => j).map (NDelta.cut.{u} 1))
      (NDelta.mulEdge.map (NDelta.cut.{u} 1)) (fun j => ⟨?_, isCoCartesianEdge_id _⟩)
      NDelta.cut_edgeMk_δ_one i (fun _ => e.hom.app _ Y) _
      ⟨fun j => ψ.inv ≫ F j ≫ e.hom, ψ.inv ≫ S ≫ e.hom, e.inv ≫ L ≫ ψ.hom,
        fun j => (hF j).of_isPullback_of_forall sq hdesc _,
        hS.of_isPullback_of_forall sq hdesc _, ?_, ?_, fun j => ?_⟩
    · exact (NDelta.cut_cellEdge_edge DeltaN.two fun _ => j).trans
        (congrArg (fun c => (NFin.rho.{u} 2 c).edge) (DeltaN.cellEquiv_two_apply j))
    · simp only [Category.assoc, Iso.hom_inv_id_assoc]
    · simpa only [hi, Category.id_comp, Iso.inv_hom_id] using hL i
    · simpa only [hj j j.2, const_comp, comp_const] using hL j
  rcases hT with hT | hT
  · exact key 0 ![𝟙 _, const Y] rfl (fun j hj => by fin_cases j <;> simp_all) hT
  · exact key 1 ![const Y, 𝟙 _] rfl (fun j hj => by fin_cases j <;> simp_all) hT

end ComparisonTheorems.CompositeAlgebra
