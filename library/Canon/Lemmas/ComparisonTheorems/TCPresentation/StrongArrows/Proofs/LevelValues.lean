/-
The values at the vertices of the composite algebras of strong arrows.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Proofs.Levels

/-!
# Values of composite algebras of strong arrows

## Main results

* `ComparisonTheorems.TCPresentation.StrongArrows.exists_comp_powerMaps_eq_eval`: the values at the
  vertices of the composite algebras of strong arrows are composite algebras of the row at
  `(0, …, 0)`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits
open CartesianMonoidalCategory (fst snd lift)
open SSet
open InfinityCat HigherCat

namespace ComparisonTheorems.TCPresentation.StrongArrows

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {l : Fin m → SimplexCategory}
  {k : SegalGamma} {I : Fin n → SimplexCategory} {K : SSet.{u}} {v₀ : K _⦋0⦌}
  (hπ : ∀ l, IsSymmetricMonoidal (π.app l))
  (hdeg : ∀ e, IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
    IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))
  (hr : IsCompatibleRows (NDelta.{u} 1) π) (hn : 1 ≤ n)
  (hI : ∀ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I,
    IsCompatibleRows (nerve (DeltaN.ActCell ξ)ᵒᵖ) π)
include hπ hdeg hr hn hI

/-- The values at a vertex of the composite algebras of strong arrows are composite algebras. -/
theorem exists_comp_powerMaps_eq_eval (v : K _⦋0⦌) :
    ∃ ε, ε ≫ powerMaps (compositeAlg (deltaPower.proj (π.app (op (zeroIndex m))) n k) I) =
      powerMaps (compositeAlg (deltaPower.proj
        (strongMaps.proj (𝒱.map (toZero l).op) (π.app (op l)) v₀) n k) I) ≫
          (ihom (NDelta.over.{u} I)).map ((ihom (gammaUnder.{u}.obj (op k))).map
            (strongMaps.eval (𝒱.map (toZero l).op) (π.app (op l)) v) ▷ NDelta.{u} n) := by
  let X := compositeAlg (deltaPower.proj
    (strongMaps.proj (𝒱.map (toZero l).op) (π.app (op l)) v₀) n k) I
  have hX : X ≤ DeltaAlg (NDelta.overProj.{u} I) (deltaPower.proj _ n k) := inf_le_left
  refine exists_comp_powerMaps_eq ?_ ?_ fun x => ?_
  · have h := uncurry_comp_powerMaps hX (𝟙 _)
    rw [Category.id_comp] at h
    rw [MonoidalClosed.uncurry_natural_right, Category.assoc,
      CartesianMonoidalCategory.whiskerRight_snd, h]
  · have h := uncurry_comp_powerMaps_fst_map hX (𝟙 _)
    rw [Category.id_comp] at h
    have e : strongMaps.eval (𝒱.map (toZero l).op) (π.app (op l)) v ≫ π.app (op (zeroIndex m)) =
        strongMaps.proj (𝒱.map (toZero l).op) (π.app (op l)) v₀ := by
      rw [← map_toZero_comp π l, strongMaps.eval_comp_comp _ _ v v₀]
    rw [MonoidalClosed.uncurry_natural_right, Category.assoc,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, ← (ihom _).map_comp, e, h]
  · let M := (homVertexEquiv _ _).symm x.1
    have hM : DeltaAlg.IsComposite _ I M := (vertex_mem_fullSubcomplex_iff _).1 x.2.2
    obtain ⟨c, hc, hcM⟩ := (isComposite_strongArrows_iff hπ hdeg hr hn hI hM.2.2.1.1).1 hM v
    refine ⟨⟨_, (homVertexEquiv_mem_compositeAlg_iff _ _ _).2 hc⟩,
      (homVertexEquiv _ _).symm.injective ?_⟩
    refine (homVertexEquiv_symm_map_app _ _).trans ?_
    refine (congrArg (· ≫ _) (Equiv.symm_apply_apply _ _)).trans (hcM.trans ?_)
    have hx' : (homVertexEquiv _ _).symm ((powerMaps X).app _ x) = M ≫ (deltaPower _ n k).ι :=
      homVertexEquiv_symm_map_app _ _
    refine Eq.trans ?_ ((homVertexEquiv_symm_map_app _ _).trans (congrArg (· ≫ _) hx')).symm
    rw [Category.assoc]

end ComparisonTheorems.TCPresentation.StrongArrows
