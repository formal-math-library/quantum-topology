/-
The restriction of an algebra on an interval to the open interval.
-/
import Canon.FactorizationHomology.IntervalAlgebra
import Canon.Lemmas.FactorizationHomology.Interval
import Canon.Lemmas.FactorizationHomology.IntervalCoCartesian
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# Restricting an algebra on `[-1, 1]` to the open interval

An increasing bijection of the line with `(-1, 1)` turns an algebra on `[-1, 1]` into an algebra
on the line, over which the algebra on `[-1, 1]` is a pair of modules.

## Main results

* `FactorizationHomology.IntervalOp.IsAlgebra.reparam_comp`
* `FactorizationHomology.IntervalOp.IsAlgebra.isModulePair_reparam_comp`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite Set
  InfinityCat

namespace FactorizationHomology

namespace IntervalOp

/-- The image of an isotopy equivalence of the line under an increasing bijection with `(-1, 1)`
is an isotopy equivalence of `[-1, 1]`. -/
theorem IsIsotopyEquivalence.map_orderIso (φ : ℝ ≃o Ioo (-1 : ℝ) 1) {U U' : Set ℝ}
    (h : IsIsotopyEquivalence univ U U') :
    IsIsotopyEquivalence (Icc (-1 : ℝ) 1) ((fun x : ℝ => (φ x : ℝ)) '' U)
      ((fun x : ℝ => (φ x : ℝ)) '' U') := by
  obtain ⟨k, I, I', hI, hd, rfl, rfl⟩ := h
  refine ⟨k, fun i => (fun x : ℝ => (φ x : ℝ)) '' I i, fun i => (fun x : ℝ => (φ x : ℝ)) '' I' i,
    fun i => ⟨(hI i).1.image_orderIso φ, (hI i).2.1.image_orderIso φ, image_mono (hI i).2.2.1,
      ?_⟩, fun i j hij => (disjoint_image_iff (isOpenEmbedding_coe_orderIso φ).injective).2 (hd hij),
    image_iUnion, image_iUnion⟩
  rintro _ ⟨x, -, rfl⟩ (hx | hx)
  · exact absurd (hx.2 (left_mem_Icc.2 (by norm_num))) (not_le.2 (φ x).2.1)
  · exact absurd (hx.2 (right_mem_Icc.2 (by norm_num))) (not_le.2 (φ x).2.2)

variable {V : SSet.{1}} {q : V ⟶ NFin.{1}}
  {T : (IntervalOp.{0} (Icc (-1 : ℝ) 1)).1 ⟶ V}

/-- Read on the line, an algebra on `[-1, 1]` is an algebra on the line. -/
theorem IsAlgebra.reparam_comp (φ : ℝ ≃o Ioo (-1 : ℝ) 1)
    (hT : IsAlgebra (Icc (-1 : ℝ) 1) q T) : IsE1Algebra q (reparam φ ≫ T) := by
  refine ⟨hT.1, ⟨(Category.assoc _ _ _).trans ((congrArg (reparam φ ≫ ·) hT.2.1.1).trans rfl),
    fun e he => ?_⟩, fun U U' h => ?_⟩
  · obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have he' : IsCoCartesianEdge (IntervalOp.proj.{0} (Icc (-1 : ℝ) 1))
        ((reparam φ).app _ (ComposableArrows.mk₁ f)) :=
      (congrArg (IsCoCartesianEdge (IntervalOp.proj.{0} (Icc (-1 : ℝ) 1)))
        (nerveMap_app_mk₁ (reparamFunctor φ) f)).mpr ((Fam.isCoCartesianEdge_mk₁_iff _).2 fun j =>
          (congrArg (fun W : Set ℝ => (fun x : ℝ => (φ x : ℝ)) '' W)
            ((Fam.isCoCartesianEdge_mk₁_iff f).1 he j)).trans (image_iUnion₂ _ _))
    exact hT.2.1.2 _ he'
  · refine isInvertibleEdge_of_edge_eq ?_ (hT.2.2 _ _ (h.map_orderIso φ))
    exact (congrArg (T.app _) (nerveMap_app_mk₁ (reparamFunctor φ)
      (Fam.homMk (X := Fam.single h.isDiscLike_left) (Y := Fam.single h.isDiscLike_right) some
        ⟨fun i i' _ _ _ hne => absurd (Subsingleton.elim i i') hne,
          fun _ _ _ => h.subset⟩))).symm

/-- An algebra on `[-1, 1]` is a pair of modules over its restriction to the line. -/
theorem IsAlgebra.isModulePair_reparam_comp (φ : ℝ ≃o Ioo (-1 : ℝ) 1)
    (hT : IsAlgebra (Icc (-1 : ℝ) 1) q T) : IsModulePair q (reparam φ ≫ T) T := by
  have := hT.1.isCoCartesianFibration.1
  refine ⟨hT.reparam_comp φ, hT, φ, areNaturallyEquivalentOver_of_transformation
    (fst _ Δ[1] ≫ reparam φ ≫ T) (by rw [ι₀_fst_assoc]) (by rw [ι₁_fst_assoc])
    (Category.assoc _ _ _) fun k => ?_⟩
  exact isInvertibleEdge_of_edge_eq (f := Edge.id ((reparam φ ≫ T).app _ k))
    (component_fst_comp _ k).symm (isInvertibleEdge_id _)

end IntervalOp

end FactorizationHomology
