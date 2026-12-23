/-
Maps of level complexes over the integers that are multiples of the identity.
-/
import Canon.FloerAnalysis.Naturality.LevelMap
import Canon.HeegaardFloer.IntegralHomology
import Canon.Lemmas.FloerAnalysis.Naturality.GenusZeroTriangles
import Mathlib.Tactic

/-!
# Multiples of the identity between level complexes

For one generator coefficients that live at level difference zero give a multiple of the
identity, which induces that multiple on homology.  Where the differential is zero, as it is on
the zero-fold symmetric product, different multiples induce different maps.

## Main results

* `FarFloer.ContactIndependence.ScalarMaps.levelMap_eq_smul`,
  `FarFloer.ContactIndependence.ScalarMaps.inducesOnHomology_smul_id`: the multiples.
* `FarFloer.ContactIndependence.ScalarMaps.smul_id_injective`: they differ.
-/

noncomputable section

namespace FarFloer.ContactIndependence.ScalarMaps

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis

/-- For one generator the coefficients `k` at difference zero and zero elsewhere give `k` times the
identity. -/
theorem levelMap_eq_smul {G : Type*} [Subsingleton G] (L : Set ℤ) {c : G → G → ℤ → ℤ} (k : ℤ)
    (hc : ∀ x y n, c x y n = if n = 0 then k else 0) : levelMap c L = k • LinearMap.id := by
  rw [← GenusZeroTriangles.levelMap_eq_id (R := ℤ) (G := G) L
    (c := fun _ _ n => if n = 0 then 1 else 0)
    fun _ _ _ => rfl]
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [levelMap, Finsupp.linearCombination_single, LinearMap.smul_apply, smul_comm k r]
  congr 1
  rw [finsum_eq_single _ p, finsum_eq_single _ p]
  · simp [hc]
  all_goals
    rintro ⟨y, j⟩ hne
    rw [Finsupp.single_eq_zero]
    first | rw [hc] | skip
    rw [if_neg]
    exact fun hj => hne (Prod.ext (Subsingleton.elim _ _)
      (Subtype.ext (show (j : ℤ) = (p.2 : ℤ) by simp at hj; omega)))

/-- A multiple of the identity induces that multiple of the identity. -/
theorem inducesOnHomology_smul_id {G : Type*} {L : Set ℤ} {c : G → G → ℤ → ℤ} (k : ℤ) :
    InducesOnHomology (cG := c) (cG' := c) (L := L) (k • LinearMap.id) (k • LinearMap.id) :=
  ⟨by rw [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id],
    by rw [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id],
    fun v hv => ⟨by simpa using zsmul_mem hv k, by
      refine (LinearMap.smul_apply k LinearMap.id _).trans ?_
      refine (Submodule.Quotient.mk_smul _ k _).symm.trans (congrArg _ (Subtype.ext ?_))
      simp⟩⟩

/-- Where the differential is zero, multiples of the identity of the homology differ as soon as
one chain exists. -/
theorem smul_id_injective {G : Type*} {L : Set ℤ} {c : G → G → ℤ → ℤ}
    (hd : levelDifferential c L = 0) (p : G × L) {k l : ℤ}
    (h : (k • LinearMap.id : levelHomology c L →ₗ[ℤ[X]] levelHomology c L) = l • LinearMap.id) :
    k = l := by
  let v : G × L →₀ ℤ := Finsupp.single p 1
  have hk : ∀ k : ℤ, InducesOnHomology (k • LinearMap.id)
      (k • LinearMap.id : levelHomology c L →ₗ[ℤ[X]] levelHomology c L) := fun k =>
    inducesOnHomology_smul_id k
  obtain ⟨hv₁, e₁⟩ := (hk k).2.2 v fun P => LinearMap.congr_fun hd _
  obtain ⟨hv₂, e₂⟩ := (hk l).2.2 v fun P => LinearMap.congr_fun hd _
  have e := (Submodule.Quotient.eq _).1 ((e₁.symm.trans (LinearMap.congr_fun h _)).trans e₂)
  simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype,
    AddSubgroupClass.coe_sub] at e
  erw [hd] at e
  simp only [LinearMap.range_zero, Submodule.bot_coe, image_singleton, map_zero,
    Submodule.span_singleton_eq_bot.2, Submodule.mem_bot, sub_eq_zero,
    EmbeddingLike.apply_eq_iff_eq] at e
  simpa [v] using DFunLike.congr_fun e p

/-- With no circles no class is counted in the differential. -/
theorem count_eq_zero {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] (a b : Fin 0 → Set S) (z : S)
    (J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0))
    (x y : SymmetricProductSpace S 0)
    (w : WhitneyClass (torus.model SymmetricProductSpace.mk a)
      (torus.model SymmetricProductSpace.mk b)
      x y → Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S 0) → ℤ) (n : ℤ) :
    AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk a b z J x y w n = 0 := by
  unfold AnalyticDiagram.integralHomology.count
  split_ifs
  · rfl
  · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
      one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).1 ((h.1 1).2 rfl))

end FarFloer.ContactIndependence.ScalarMaps

end
