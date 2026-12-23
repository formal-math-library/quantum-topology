/-
Classes of the four-marked sphere with a power that is a twist are reducible.
-/
import Canon.Bridge.Proofs.Export.Invariant.SphereFour.Trichotomy
import Canon.Lemmas.Checks.Surface.Proofs.SphereFour.Birman
import Canon.Lemmas.Checks.Surface.Proofs.SphereFour.ClassPowers
import Canon.Lemmas.Checks.Surface.Proofs.SphereFour.ConcentricCircles

/-!
# Reducible classes in Birman's presentation

An even power of a half turn is a twist about the circle round two marked points.  A class of which
some power is such a twist keeps this circle up to isotopy.

## Main results

* `Checks.SphereFour.RealChart.isReducible_equivMod_of_pow`: such a class is reducible;
* `Checks.SphereFour.RealChart.isPseudoAnosov_of_equivMod`: pseudo-Anosov classes of the surface
  have hyperbolic matrices.
-/

noncomputable section

open Set Function Canon Canon.FourPuncturedSphere
open scoped Manifold ContDiff
open Export.SphereFour

namespace Checks.SphereFour

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

namespace RealChart

/-- An even power of the first half turn fixes the marked points. -/
theorem perm_half_zpow {o : ManifoldOrientation (𝓡 2) M} {P : Finset M} (R : RealChart o P)
    (k : ℤ) : MappingClassGroup.perm o (P : Set M)
      (R.hom (Surface.SphereFour.halfTwist 0) ^ (2 * k)) = 1 := by
  rw [map_zpow, zpow_mul, R.hom_halfTwist, zpow_two, ← map_mul, ← map_mul]
  refine (congrArg (· ^ k) (Equiv.ext fun p => Subtype.ext ?_)).trans (one_zpow k)
  obtain ⟨e, he⟩ := R.exists_equiv_point
  obtain ⟨j, rfl⟩ := e.surjective p
  rw [MappingClassGroup.coe_perm_mk_apply, he]
  show (R.half 0 : M ≃ₜ M) ((R.half 0 : M ≃ₜ M) (R.point j)) = e j
  rw [R.half_point, R.half_point, Equiv.swap_apply_self, he]

variable {o : Manifold.Orientation (𝓡 2) M} {P : Finset M} (R : RealChart o.toOther P)

/-- A class with a power that is a twist about two marked points is reducible. -/
theorem isReducible_equivMod_of_pow {y : Surface.SphereFour.Mod} {N : ℕ} {k : ℤ} (hk : k ≠ 0)
    (h : y ^ N = Surface.SphereFour.halfTwist 0 ^ (2 * k)) :
    Surface.Mod.IsReducible (R.equivMod y) := by
  obtain ⟨D, hD1, hD⟩ := exists_image_circleSet_eq o.toOther R.isPlaneChart
  have hDP : ∀ x ∈ (P : Set M), (D : M ≃ₜ M) x = x := fun x hx => by
    have := MappingClassGroup.coe_perm_mk_apply o.toOther (P : Set M) D ⟨x, hx⟩
    rw [hD1, map_one] at this
    exact this.symm
  have hpt : ∀ j, R.point j ∈ (P : Set M) := fun j => by
    obtain ⟨e, he⟩ := R.exists_equiv_point
    exact he j ▸ (e j).2
  have hDp : ∀ j, (D : M ≃ₜ M) (R.point j) = R.point j := fun j => hDP _ (hpt j)
  have hq : ∀ j, (R.quarter : M ≃ₜ M) ((R.quarter : M ≃ₜ M) (R.point j)) = R.point (j + 1 + 1) :=
    fun j => by rw [R.quarter_point, R.quarter_point]
  let ψ : ℂ → M := fun z => (D : M ≃ₜ M) (R.chart z)
  have hψ : IsPlaneChart ψ P := isPlaneChart_comp R.isPlaneChart D
  have hψc : ψ '' circleSet = R.chart '' invariantCircle := (image_image _ _ _).symm.trans hD
  set W := R.word (.of false) with hW
  set E := D * W * D⁻¹ with hE
  have hEψ : ∀ m, (E : M ≃ₜ M) ((D : M ≃ₜ M) m) = (D : M ≃ₜ M) ((W : M ≃ₜ M) m) := fun m =>
    congrArg (fun x => (D : M ≃ₜ M) ((W : M ≃ₜ M) x)) ((D : M ≃ₜ M).symm_apply_apply m)
  have hEc : MappingClassGroup.mk o.toOther (P : Set M) E =
      R.hom (Surface.SphereFour.halfTwist 0) := by
    rw [R.hom_halfTwist, hE, map_mul, map_mul, map_inv, hD1, one_mul, inv_one, mul_one]
    rfl
  obtain ⟨f, hf⟩ := MappingClassGroup.mk_surjective o.toOther (P : Set M) (R.hom y)
  obtain ⟨f', hf', hc⟩ := exists_keeps_of_pow (f := f) (N := N) (s := R.quarter * R.quarter)
    (E := E) (p := R.pole) hψ
    (isOrientationPreserving_comp R.isPlaneChart R.isOrientationPreserving D)
    (by
      show range ((D : M ≃ₜ M) ∘ R.chart) = _
      rw [range_comp, R.range_chart]
      exact (image_compl_eq (D : M ≃ₜ M).bijective).trans
        (congrArg compl (image_singleton.trans (congrArg _ (hDp 3)))))
    ((hq 3).trans (hDp 1).symm)
    ((congrArg (fun x => (R.quarter : M ≃ₜ M) ((R.quarter : M ≃ₜ M) x)) (hDp 0)).trans
      ((hq 0).trans (hDp 2).symm))
    (by
      rw [hψc]
      exact image_invariantCircle_eq fun z hz => R.quarter_quarter_chart hz)
    ((congrArg (E : M ≃ₜ M) (hDp 3).symm).trans ((hEψ _).trans
      ((congrArg (D : M ≃ₜ M) (R.word_spec _).1).trans (hDp 3))))
    (fun z => (congrArg (D : M ≃ₜ M) ((R.word_spec (.of false)).2 z)).trans (hEψ _).symm) hk
    (by rw [map_zpow, hEc, hf, ← map_pow, h, map_zpow])
    fun x hx => by
      have h1 := MappingClassGroup.coe_perm_mk_apply o.toOther (P : Set M) (E ^ (2 * k)) ⟨x, hx⟩
      rw [map_zpow, hEc, R.perm_half_zpow] at h1
      exact h1.symm
  let e := Surface.diffeoGroupEquivOther o (P : Set M)
  rw [R.equivMod_eq_mk_iff.2 (show R.hom y = MappingClassGroup.mk o.toOther _ (e (e.symm f')) by
    rw [e.apply_symm_apply, hf', hf])]
  exact isReducible_of_image_circle hψ hc

/-- A word of which the class on the surface is pseudo-Anosov has a hyperbolic matrix. -/
theorem isPseudoAnosov_of_equivMod {x : Surface.SphereFour.Mod}
    (hx : Surface.Mod.IsPseudoAnosov (R.equivMod x)) : Surface.SphereFour.IsPseudoAnosov x := by
  by_contra h
  rcases isOfFinOrder_or_exists_conj_pow h with h | ⟨y, N, k, hk, hyk⟩
  · exact hx.not_isOfFinOrder (R.equivMod.toMonoidHom.isOfFinOrder h)
  · have h1 := R.isReducible_equivMod_of_pow hk hyk
    rw [map_mul, map_mul, map_inv, Surface.Mod.isReducible_conj_iff] at h1
    exact hx.not_isReducible h1

end RealChart

end Checks.SphereFour
