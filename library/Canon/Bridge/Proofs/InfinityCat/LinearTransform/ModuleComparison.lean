import Canon.Bridge.Proofs.InfinityCat.LinearTransform.LeftTensored
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration

/-!
# Tensoring along equivalent monoidal functors

An invertible transformation over `N(Δᵒᵖ)` between monoidal functors `g, g' : A ⟶ B` gives a
linear functor from `B`, as tensored over `A` along `g`, to `B`, as tensored along `g'`, which is
the identity on underlying infinity-categories.

## Main results

* `InfinityCat.IsMonoidalFunctor.exists_linearComparison`: the linear functor.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {g g' : A ⟶ B}

open leftModuleOfFunctor in
/-- **Equivalent monoidal functors give equivalent tensored infinity-categories.** -/
theorem IsMonoidalFunctor.exists_linearComparison (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) (hg : IsMonoidalFunctor p q g)
    (hg' : g' ≫ q = p) {H : A ⊗ Δ[1] ⟶ B} (H₀ : ι₀ ≫ H = g) (H₁ : ι₁ ≫ H = g')
    (hH : H ≫ q = fst _ _ ≫ p) (hHi : IsInvertibleTransformation H) :
    ∃ (ψ : leftModuleOfFunctor q g ⟶ leftModuleOfFunctor q g')
      (hψ : IsLinearFunctor p (toAlgebra q g) (toAlgebra q g') ψ),
      AreNaturallyEquivalent (fibreSource hg.1 0) (hψ.underlying ≫ fibreSource hg' 0) := by
  have := quasicategory_nDelta_one.{u}
  have := hq.1
  have : Quasicategory B := quasicategory_of_innerFibration q
  let v := toAlgebra q g ▷ Δ[1] ≫ H
  have hv₀ : (pullback.snd _ _ : leftModuleOfFunctor q g ⟶ _) ≫ selfTensored.toOperad q =
      ι₀ ≫ v := by
    rw [ι₀_comp_assoc, H₀]
    exact pullback.condition.symm
  obtain ⟨Hs, Hs₀, Hsv, Hsi⟩ := (selfTensored.isIsofibration_toOperad hq).exists_lift_transformation
    _ v hv₀ (hHi.restrict _)
  let ψ : leftModuleOfFunctor q g ⟶ leftModuleOfFunctor q g' :=
    pullback.lift (toAlgebra q g) (ι₁ ≫ Hs) (by rw [Category.assoc, Hsv, ι₁_comp_assoc, H₁])
  let W := Hs ≫ selfTensored.source q
  have W₀ : ι₀ ≫ W = source q g := by rw [← Category.assoc, Hs₀]; rfl
  have W₁ : ι₁ ≫ W = ψ ≫ source q g' := by
    rw [leftModuleOfFunctor.source, pullback.lift_snd_assoc, Category.assoc]
  have hW : W ≫ q = fst _ _ ≫ (toAlgebra q g ≫ p) ≫ NDelta.addMarked := by
    rw [Category.assoc, selfTensored.source_comp, selfTensored.toBase, ← Category.assoc,
      ← Category.assoc, Hsv, Category.assoc, Category.assoc, Category.assoc]
    rw [reassoc_of% hH, whiskerRight_fst_assoc]
  have := (selfTensored.isIsofibration_toOperad hq).1
  have hWi : IsInvertibleTransformation W := Hsi.image _
  have hψe : ∀ e, IsCoCartesianEdge (toAlgebra q g ≫ p) e →
      IsCoCartesianEdge (toAlgebra q g' ≫ p) (ψ.app _ e) := by
    intro e he
    obtain ⟨hA, hs⟩ := (hg.isCoCartesianEdge_module_iff hp hq e).1 he
    refine leftModuleOfFunctor.isCoCartesianEdge_of_components hq ?_ ?_
    · rwa [← NatTrans.comp_app_apply, leftModuleOfFunctor.toAlgebra, pullback.lift_fst]
    · rw [← NatTrans.comp_app_apply, ← W₁]
      refine isCoCartesianEdge_app_end hq.1 W e (by rwa [W₀]) fun k => ?_
      exact isCoCartesianEdge_of_isInvertibleEdge hq.1 _
        ((isInvertibleEdge_iff_edge _).1 (hWi k))
  have hψ : IsLinearFunctor p (toAlgebra q g) (toAlgebra q g') ψ :=
    ⟨pullback.lift_fst _ _ _, hψe⟩
  refine ⟨ψ, hψ, ?_⟩
  let G := (tensoredUnderlying p (toAlgebra q g)).ι ▷ Δ[1] ≫ W
  have hG : G ≫ q = SSet.const (NDelta.corolla 1) := by
    simp only [G, Category.assoc]
    rw [hW, whiskerRight_fst_assoc, ← Category.assoc (Subcomplex.ι _), fibre_ι_comp, const_comp]
    exact (comp_const _ _).trans (congrArg SSet.const (NDelta.addMarked_pt.{u} 0))
  let G₀ : _ ⊗ Δ[1] ⟶ (fibre q (NDelta.corolla.{u} 1) : SSet.{u}) :=
    Subcomplex.lift G (range_le_fibre _ _ _ hG)
  have hG₀ : G₀ ≫ (fibre q (NDelta.corolla.{u} 1)).ι = G := Subcomplex.lift_ι _ _
  refine ⟨G₀, ?_, ?_, fun k => ?_⟩
  · refine (cancel_mono (fibre q (NDelta.corolla.{u} 1)).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) hG₀).trans ?_)
    rw [ι₀_comp_assoc, W₀]
    exact (fibreMapTo_ι _ _ _).symm
  · refine (cancel_mono (fibre q (NDelta.corolla.{u} 1)).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hG₀).trans ?_)
    rw [ι₁_comp_assoc, W₁]
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (hψ.underlying ≫ ·) (fibreMapTo_ι _ _ _))).symm
    have hu : hψ.underlying ≫ (tensoredUnderlying p (toAlgebra q g')).ι =
        (tensoredUnderlying p (toAlgebra q g)).ι ≫ ψ := by
      rw [IsLinearFunctor.underlying, fibreMap, Subcomplex.lift_ι]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ source q g') hu.symm)).trans
      (Category.assoc _ _ _)
  · have hk : lift (SSet.const k) (𝟙 Δ[1]) ≫ G =
        lift (SSet.const k.1) (𝟙 Δ[1]) ≫ W := by
      rw [lift_whiskerRight_assoc, const_comp]
      rfl
    obtain ⟨e, he, hei⟩ := exists_invertible_fibre_edge (q := q) (s := NDelta.corolla 1)
      (hWi k.1) (by
        rw [Edge.mk'_edge, ← SSet.yonedaEquiv_comp, ← hk, Category.assoc, hG, comp_const]
        exact yonedaEquiv_const_edge _)
    refine isInvertibleEdge_of_edge_eq ?_ hei
    refine Subtype.ext (he.trans ?_)
    rw [Edge.mk'_edge, ← hk, ← hG₀, ← Category.assoc]
    rfl

end InfinityCat
