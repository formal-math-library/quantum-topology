/-
Projective chart data on a scheme over a ring.
-/
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Projective chart data

Chart data on `t : X ⟶ Spec A` are what the standard charts of projective space give: finitely
many affine opens `U j` covering `X` and functions `a j k` on `U j` with `a j j = 1`, cutting
`U j ⊓ U k` out of `U j`, satisfying the cocycle identity, and generating the functions on `U j`
over `A`. They pass to closed subschemes.
-/

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {A : Type u} [CommRing A] {X Y : Scheme.{u}}

/-- The map from the base ring to the functions on an open of a scheme over it. -/
noncomputable def baseHom (t : X ⟶ Spec (.of A)) (U : X.Opens) : A →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of A)).inv ≫ t.appLE ⊤ U (le_top.trans_eq t.preimage_top.symm)).hom

/-- The map from the base ring commutes with pulling back functions. -/
theorem baseHom_comp (f : Y ⟶ X) (t : X ⟶ Spec (.of A)) {U : X.Opens} {V : Y.Opens}
    (h : V ≤ f ⁻¹ᵁ U) (a : A) : f.appLE U V h (baseHom t U a) = baseHom (f ≫ t) V a := by
  simp only [baseHom, ← ConcreteCategory.comp_apply, Category.assoc]
  rw [Scheme.Hom.appLE_comp_appLE]

/-- Projective chart data on a scheme over a ring: affine opens covering it and functions on them
with the properties of the ratios of homogeneous coordinates. -/
structure ProjectiveChartData (t : X ⟶ Spec (.of A)) where
  /-- The index type of the charts. -/
  index : Type
  /-- There are finitely many charts. -/
  [finite_index : Finite index]
  /-- The charts. -/
  chart : index → X.Opens
  /-- Each chart is affine. -/
  isAffineOpen_chart (j : index) : IsAffineOpen (chart j)
  /-- The charts cover. -/
  iSup_chart : ⨆ j, chart j = ⊤
  /-- The ratio of the coordinate `k` to the coordinate `j`, on the chart `j`. -/
  ratio (j k : index) : Γ(X, chart j)
  /-- A coordinate over itself is one. -/
  ratio_self (j : index) : ratio j j = 1
  /-- A chart meets another where the ratio is invertible. -/
  basicOpen_ratio (j k : index) : X.basicOpen (ratio j k) = chart j ⊓ chart k
  /-- Ratios multiply on overlaps. -/
  ratio_mul (j k l : index) :
    X.presheaf.map (homOfLE (inf_le_left : chart j ⊓ chart k ≤ chart j)).op (ratio j k) *
        X.presheaf.map (homOfLE (inf_le_right : chart j ⊓ chart k ≤ chart k)).op (ratio k l) =
      X.presheaf.map (homOfLE (inf_le_left : chart j ⊓ chart k ≤ chart j)).op (ratio j l)
  /-- The functions on a chart are generated over the base ring by its ratios. -/
  closure_eq_top (j : index) :
    Subring.closure (Set.range (baseHom t (chart j)) ∪ Set.range (ratio j)) = ⊤

/-- There are finitely many charts. -/
instance ProjectiveChartData.instFiniteIndex {t : X ⟶ Spec (.of A)} (D : ProjectiveChartData t) :
    Finite D.index :=
  D.finite_index

/-- A class of functions pulled back along a surjective map of functions still generates. -/
theorem Subring.closure_eq_top_of_surjective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) {s : Set R} (hs : Subring.closure s = ⊤) {s' : Set S}
    (h : f '' s ⊆ s') : Subring.closure s' = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← RingHom.range_eq_top.mpr hf, RingHom.range_eq_map, ← hs, RingHom.map_closure]
  exact Subring.closure_mono h

/-- Chart data restrict to a closed subscheme. -/
noncomputable def ProjectiveChartData.ofIsClosedImmersion {t : X ⟶ Spec (.of A)}
    (D : ProjectiveChartData t) (i : Y ⟶ X) [IsClosedImmersion i] :
    ProjectiveChartData (i ≫ t) where
  index := D.index
  chart j := i ⁻¹ᵁ D.chart j
  isAffineOpen_chart j := (D.isAffineOpen_chart j).preimage i
  iSup_chart := by rw [← Scheme.Hom.preimage_iSup, D.iSup_chart, Scheme.Hom.preimage_top]
  ratio j k := i.app (D.chart j) (D.ratio j k)
  ratio_self j := by rw [D.ratio_self, map_one]
  basicOpen_ratio j k := by
    rw [← Scheme.preimage_basicOpen, D.basicOpen_ratio, Scheme.Hom.preimage_inf]
  ratio_mul j k l := by
    have h := congrArg (i.app (D.chart j ⊓ D.chart k)) (D.ratio_mul j k l)
    simp only [map_mul, ← ConcreteCategory.comp_apply, Scheme.Hom.naturality] at h
    exact h
  closure_eq_top j := by
    refine Subring.closure_eq_top_of_surjective (i.app (D.chart j)).hom
      (i.app_surjective _ (D.isAffineOpen_chart j)) (D.closure_eq_top j) ?_
    rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]
    refine Set.union_subset_union ?_ subset_rfl
    rintro _ ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    show baseHom (i ≫ t) _ a = i.app (D.chart j) (baseHom t (D.chart j) a)
    rw [Scheme.Hom.app_eq_appLE, baseHom_comp]

end AlgebraicGeometry
