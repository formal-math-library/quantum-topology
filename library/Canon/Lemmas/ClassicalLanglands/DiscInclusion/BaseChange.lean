import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.Product

/-!
# Chart data after a change of affine base

Chart data on a scheme over `Spec A` give chart data on its fibre product with an affine scheme
`S` over `Spec A`, seen over the spectrum of the functions on `S`.

## Main definition

* `AlgebraicGeometry.ProjectiveChartData.baseChange`
-/

open CategoryTheory Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {A : Type u} [CommRing A] {W S : Scheme.{u}} {q : W ⟶ Spec (.of A)}

/-- The map from the functions on the base in chart data over an affine scheme is pullback of
functions. -/
theorem baseHom_comp_isoSpec {T : Scheme.{u}} [IsAffine S] (p : T ⟶ S) (U : T.Opens)
    (a : Γ(S, ⊤)) :
    baseHom (A := Γ(S, ⊤)) (p ≫ S.isoSpec.hom) U a = p.appLE ⊤ U (le_top.trans_eq rfl) a := by
  refine DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (?_ : (Scheme.ΓSpecIso Γ(S, ⊤)).inv ≫ (p ≫ S.isoSpec.hom).appLE ⊤ U _ = p.appLE ⊤ U _)) a
  rw [← Scheme.Hom.appLE_comp_appLE p S.isoSpec.hom ⊤ ⊤ U le_top (le_top.trans_eq rfl)]
  have h : S.isoSpec.hom.appLE ⊤ ⊤ le_top = (Scheme.ΓSpecIso Γ(S, ⊤)).hom := by
    rw [← Scheme.toSpecΓ_appTop S]
    exact (S.isoSpec.hom.app_eq_appLE (U := ⊤)).symm
  rw [h, Iso.inv_hom_id_assoc]

/-- Chart data pass to the fibre product with an affine scheme over the base. -/
noncomputable def ProjectiveChartData.baseChange (D : ProjectiveChartData q) (r : S ⟶ Spec (.of A))
    [IsAffine S] : ProjectiveChartData (A := Γ(S, ⊤)) (pullback.snd q r ≫ S.isoSpec.hom) where
  index := D.index
  chart j := pullback.fst q r ⁻¹ᵁ D.chart j
  isAffineOpen_chart j :=
    (closure_range_appLE_union_range_appLE (D.isAffineOpen_chart j) (isAffineOpen_top S)
      (.of_hasPullback q r) (T := pullback.fst q r ⁻¹ᵁ D.chart j)
      (by rw [Scheme.Hom.preimage_top, inf_top_eq])).1
  iSup_chart := by rw [← Scheme.Hom.preimage_iSup, D.iSup_chart, Scheme.Hom.preimage_top]
  ratio j k := (pullback.fst q r).app (D.chart j) (D.ratio j k)
  ratio_self j := by rw [D.ratio_self, map_one]
  basicOpen_ratio j k := by
    rw [← Scheme.preimage_basicOpen, D.basicOpen_ratio, Scheme.Hom.preimage_inf]
  ratio_mul j k l := by
    have h := congrArg ((pullback.fst q r).app (D.chart j ⊓ D.chart k)) (D.ratio_mul j k l)
    simp only [map_mul, ← ConcreteCategory.comp_apply, Scheme.Hom.naturality] at h
    exact h
  closure_eq_top j := by
    refine eq_top_iff.mpr ?_
    rw [← (closure_range_appLE_union_range_appLE (D.isAffineOpen_chart j) (isAffineOpen_top S)
      (.of_hasPullback q r) (T := pullback.fst q r ⁻¹ᵁ D.chart j)
      (by rw [Scheme.Hom.preimage_top, inf_top_eq])).2, Subring.closure_le]
    refine Set.union_subset ?_ ?_
    · refine range_subset_of_closure_eq_top _ (D.closure_eq_top j) ?_
      rintro _ (⟨a, rfl⟩ | ⟨k, rfl⟩)
      · refine Subring.subset_closure (.inl ⟨baseHom r ⊤ a, ?_⟩)
        rw [baseHom_comp_isoSpec, baseHom_comp, baseHom_comp]
        simp only [pullback.condition]
      · refine Subring.subset_closure (.inr ⟨k, ?_⟩)
        show (pullback.fst q r).app (D.chart j) (D.ratio j k) = _
        rw [Scheme.Hom.app_eq_appLE]
    · rintro _ ⟨a, rfl⟩
      exact Subring.subset_closure (.inl ⟨a, baseHom_comp_isoSpec _ _ a⟩)

end AlgebraicGeometry
