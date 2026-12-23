/-
Counts of the intersections of discs with holomorphic curves are unique.
-/
import Canon.Lemmas.EmbeddedContact.Index.Diffeomorphism
import Canon.Lemmas.EmbeddedContact.Index.Reparametrisation
import Canon.Lemmas.EmbeddedContact.Local.Image
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurveCount
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Subsequences

/-!
# Counts of intersections

The number of intersections of a disc with a holomorphic curve depends only on the image of the
curve, if the boundary of the disc does not meet it.  So sequences of curves have the same limits
for all counts of these numbers.

## Main results

* `EmbeddedContact.IsIntersectionCount.of_image_eq`: other parametrisations of a curve.
* `EmbeddedContact.IsCurrentCount.isIntersectionCount`: the current of a single curve.
* `EmbeddedContact.IsIntersectionCount.eq_of_forall_notMem`: two counts agree.
* `EmbeddedContact.IsBrokenLimit.congr_count`: broken limits for another count.
-/

open Metric Set Manifold3 FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space}

section Curves

variable {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {u u' : Parametrisation M} {c c' : (ℂ → ℝ × M) → ℤ} {P N : Set M →₀ ℕ}

/-- **A single curve**, with multiplicity one, is a current. -/
theorem Parametrisation.IsTamedCurve.isTamedCurrent_single (hu : u.IsTamedCurve α X)
    (h : u.HasEnds α P N) : IsTamedCurrent α X P N (.single u.image 1) := by
  have h₁ (q : Set M →₀ ℕ) : q = ∑ k : ↥(Finsupp.single u.image 1 : Set (ℝ × M) →₀ ℕ).support,
      (Finsupp.single u.image 1 : Set (ℝ × M) →₀ ℕ) (k : Set (ℝ × M)) • q :=
    ((Finset.sum_coe_sort _ fun S => (Finsupp.single u.image 1 : Set (ℝ × M) →₀ ℕ) S • q).trans <|
      (Finsupp.sum_single_index (h := fun _ k => k • q) (zero_smul ℕ q)).trans (one_smul ℕ q)).symm
  exact ⟨fun _ => u, fun _ => P, fun _ => N, fun k => ⟨hu, (Finset.mem_singleton.1
    (Finsupp.support_single_subset k.2)).symm, h⟩, h₁ P, h₁ N⟩

variable [T2Space M]

/-- **Intersections of discs** with a curve do not depend on its parametrisation. -/
theorem IsIntersectionCount.of_image_eq (h : IsIntersectionCount α u c)
    (hX : IsInvariantStructure X) (hu : u.IsTamedCurve α X) (hu' : u'.IsTamedCurve α X)
    (hi : u.image = u'.image) : IsIntersectionCount α u' c := fun D hD hb => by
  obtain ⟨φ, hφ⟩ := hu.exists_isReparametrisation hX hu' hi
  obtain ⟨-, h₁, -, h₂, -⟩ := hu
  obtain ⟨-, -, -, h₃, -⟩ := hu'
  refine ((h D hD fun z hz => hi ▸ hb z hz).congr (fun _ _ => rfl) fun r hr =>
    (hφ.map_eq r.2 hr.2).symm).of_comp (g' := u'.map) (φ := φ) u.isOpen_interior
      (φ.toEquiv.bijOn fun z => hφ.apply_mem_interior_iff z) fun z hz =>
        ⟨contMDiff_of_holomorphic hφ.contMDiff z, ?_⟩
  obtain ⟨a, ha, -, h₄⟩ := exists_hasMFDerivAt_symm hφ.contMDiff hφ.contMDiff_symm (φ z)
  rw [φ.symm_apply_apply] at h₄
  have h₅ : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z) =
    a⁻¹ • ContinuousLinearMap.id ℝ ℂ := (hasMFDerivAt_real h₄).mfderiv
  rw [h₅]
  exact (Complex.normSq_pos.2 (inv_ne_zero ha)).trans_eq
    ((Algebra.norm_complex_apply a⁻¹).symm.trans (Algebra.norm_apply ℝ a⁻¹))

/-- **Intersections of discs** with the current of a single curve. -/
theorem IsCurrentCount.isIntersectionCount (hX : IsInvariantStructure X)
    (hu : u.IsTamedCurve α X) (h : IsCurrentCount α X (.single u.image 1) c) :
    IsIntersectionCount α u c := by
  obtain ⟨w, c', hw, hc⟩ := h
  let k₀ : ↥(Finsupp.single u.image 1 : Set (ℝ × M) →₀ ℕ).support := ⟨u.image, by simp⟩
  have h₁ : c = c' k₀ := funext fun D => by
    rw [hc, Fintype.sum_eq_single k₀ fun k hk => (hk (Subtype.ext (Finset.mem_singleton.1
      (Finsupp.support_single_subset k.2)))).elim]
    simp [k₀]
  exact h₁ ▸ (hw k₀).2.2.of_image_eq hX (hw k₀).1 hu (hw k₀).2.1

/-- **Two counts** of intersections agree for discs whose boundaries do not meet the curve. -/
theorem IsIntersectionCount.eq_of_forall_notMem [CompactSpace M] (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hu : u.IsTamedCurve α X)
    (h : IsIntersectionCount α u c) (h' : IsIntersectionCount α u c') {D : ℂ → ℝ × M}
    (hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D) (hb : ∀ z, ‖z‖ = 1 → D z ∉ u.image) :
    c D = c' D := by
  obtain ⟨-, h₁, -, h₂, h₃, -⟩ := hu
  exact (h D hD hb).unique hα he (isOpen_ball.prod u.isOpen_interior)
    ((hD.continuous.comp continuous_fst).continuousOn.prodMk
      (h₃.continuousOn.comp continuousOn_snd fun r hr => hr.2)) (h' D hD hb)

end Curves

omit [IsManifold (𝓡 3) ∞ M] in
/-- `contMDiff_raise` in every universe. -/
private theorem contMDiff_raise_aux (s : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (raise s : ℝ × M → ℝ × M) :=
  ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd

section Limits

variable {Z : ℕ → Set (ℝ × M)} {c c' : ℕ → (ℂ → ℝ × M) → ℤ}
  (hc : ∀ n (D : ℂ → ℝ × M), ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D →
    (∀ z, ‖z‖ = 1 → D z ∉ Z n) → c' n D = c n D)
include hc

/-- **Other counts** of intersections, which agree for discs whose boundaries do not meet the sets,
have the same limits. -/
theorem TendstoCurve.congr_count {Ω : Set (ℝ × M)} {a : ℕ → ℝ} {m : ℝ × M → ℕ}
    (h : TendstoCurve α X Ω Z c a m) : TendstoCurve α X Ω Z c' a m where
  eventually_notMem := h.eventually_notMem
  eventually_eq φ D hφ hD hDΩ h₀ hr hm hs := by
    filter_upwards [h.eventually_eq φ D hφ hD hDΩ h₀ hr hm hs, h.eventually_notMem
      (D '' sphere 0 1) ((isCompact_sphere 0 1).image hD.continuous)
      ((image_mono sphere_subset_closedBall).trans hDΩ.image_subset) (forall_mem_image.2 fun z hz =>
        by_contra fun h₁ => ne_of_mem_sphere hz one_ne_zero
          ((hm z (sphere_subset_closedBall hz)).1 h₁))] with n h₁ h₂
    exact (hc n _ ((contMDiff_raise_aux _).comp hD) fun z hz => h₂ _
      (mem_image_of_mem D (mem_sphere_zero_iff_norm.2 hz))).trans h₁

/-- **Other counts** of intersections have the same broken limits. -/
theorem IsBrokenLimit.congr_count {k : ℕ} {a : ℕ → Fin k → ℝ} {𝒞 : Fin k → Set (ℝ × M) →₀ ℕ}
    {r : Fin (k + 1) → Set M →₀ ℕ} (h : IsBrokenLimit α X Z c a 𝒞 r) :
    IsBrokenLimit α X Z c' a 𝒞 r :=
  { h with
    tendstoCurve := fun i => (h.tendstoCurve i).congr_count hc
    tendstoCurve_between := fun φ b j hφ h₁ h₂ =>
      (h.tendstoCurve_between φ b j hφ h₁ h₂).congr_count fun n => hc (φ n) }

end Limits

end EmbeddedContact
