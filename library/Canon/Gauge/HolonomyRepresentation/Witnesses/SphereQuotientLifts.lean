/-
The holonomy of the Maurer–Cartan connection along loops of a quotient of the three-sphere.
-/
import Canon.Gauge.GaugeEquivalence.Witnesses.MaurerCartan
import Canon.Gauge.HolonomyRepresentation
import Canon.Lemmas.Gauge.Holonomy.GaugeConjugation
import Canon.Lemmas.Manifold.SmoothLoopRepresentative

/-!
# Holonomy along loops of a quotient of the three-sphere

The connection `Gauge.MaurerCartan.quotientForm G` pulls back to the pure gauge `u⁻¹ du`, with `u`
the matrix of a unit quaternion.  So along the image of a smooth path of the sphere from `1` to an
element `g` of `G` its holonomy is the matrix of `g`.

## Main results

* `FurtherTheory.hasHolonomyAlong_quotientForm`: the holonomy along the image of a path.
* `FurtherTheory.exists_loop_hasHolonomyAlong_sphereGauge`: every element of `G` is the holonomy
  along a smooth loop at the class of `1`.
-/

open Metric Set Matrix
open scoped Quaternion Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory

open Gauge Gauge.MaurerCartan Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.connectedSpace_sphere

variable (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) [Finite G]

/-- The value of the connection on the orbit space on the velocity of the image of a path is that
of the Maurer–Cartan form on the velocity of the path. -/
theorem quotientForm_velocity {Γ : ℝ → sphere (0 : ℍ[ℝ]) 1} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hΓ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ Γ (Icc 0 1)) :
    quotientForm G (SphereQuotient.mk G (Γ t))
        ![mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) (fun s => SphereQuotient.mk G (Γ s)) (Icc 0 1) t (1 : ℝ)] =
      form (Γ t) ![mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) Γ (Icc 0 1) t (1 : ℝ)] := by
  have hmk : MDifferentiableAt (𝓡 3) (𝓡 3) (SphereQuotient.mk G) (Γ t) :=
    ((SphereQuotient.isLocalDiffeomorph_mk G) (Γ t)).mdifferentiableAt (by simp)
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
    (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
  have h : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) (fun s => SphereQuotient.mk G (Γ s)) (Icc 0 1) t =
      (mfderiv (𝓡 3) (𝓡 3) (SphereQuotient.mk G) (Γ t)).comp
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) Γ (Icc 0 1) t) :=
    mfderiv_comp_mfderivWithin t hmk ((hΓ t ht).mdifferentiableWithinAt (by simp)) huniq
  rw [h]
  exact (form_apply_eq G (Γ t) _).symm

/-- The holonomy of the connection on the orbit space along the image of a smooth path of the
sphere is `u(start)⁻¹ u(end)`, for `u` the matrix of a unit quaternion. -/
theorem hasHolonomyAlong_quotientForm {Γ : ℝ → sphere (0 : ℍ[ℝ]) 1}
    (hΓ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ Γ (Icc 0 1)) :
    (quotientForm G).HasHolonomyAlong (fun s => SphereQuotient.mk G (Γ s))
      (Ring.inverse (sphereGauge (Γ 0)) * sphereGauge (Γ 1)) := by
  have h1 : (Connection.trivial (𝓡 3) (sphere (0 : ℍ[ℝ]) 1)
      (specialUnitaryGroup (Fin 2) ℂ)).HasHolonomyAlong Γ 1 := by
    refine ⟨hΓ, fun _ => 1, rfl, fun t _ => ?_, fun k hk0 hk => ?_, rfl⟩
    · exact (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (1 : Matrix (Fin 2) (Fin 2) ℂ)).congr_deriv
        (mul_zero _).symm
    · refine Manifold.eqOn_Icc_of_hasDerivWithinAt_mul_right (K := 0) (c := fun _ => 0)
        (fun _ _ => by simp) (fun t ht => (hk t ht).congr_deriv ?_) (fun t _ => ?_) hk0
      · rfl
      · exact (hasDerivWithinAt_const t (Icc (0 : ℝ) 1)
          (1 : Matrix (Fin 2) (Fin 2) ℂ)).congr_deriv (mul_zero _).symm
  obtain ⟨-, k, hk0, hkd, hku, hk1⟩ := h1.of_carries carries_trivial_form
  rw [mul_one] at hk1
  refine ⟨?_, k, hk0, fun t ht => ?_, fun k' h0 hd => ?_, hk1⟩
  · exact ((SphereQuotient.isLocalDiffeomorph_mk G).contMDiff.of_le le_top).comp_contMDiffOn hΓ
  · rw [quotientForm_velocity G ht hΓ]
    exact hkd t ht
  · refine hku k' h0 fun t ht => ?_
    rw [← quotientForm_velocity G ht hΓ]
    exact hd t ht

/-- Every element `g` of `G` is, as a matrix, the holonomy along a smooth loop at the class of
`1`, the image of a path from `1` to `g`. -/
theorem exists_loop_hasHolonomyAlong_sphereGauge {g : sphere (0 : ℍ[ℝ]) 1} (hg : g ∈ G) :
    ∃ γ : Path (SphereQuotient.mk G 1) (SphereQuotient.mk G 1),
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ.extend (Icc 0 1) ∧
        (quotientForm G).HasHolonomyAlong γ.extend (sphereGauge g) := by
  have := Quaternion.simplyConnectedSpace_sphere
  obtain ⟨f, δ, hf, -, hδ, -⟩ :=
    Manifold.exists_contMDiff_path_homotopic (I := 𝓡 3)
      (PathConnectedSpace.somePath (1 : sphere (0 : ℍ[ℝ]) 1) g)
  have hend : SphereQuotient.mk G g = SphereQuotient.mk G 1 :=
    ((SphereQuotient.mk_eq_mk_iff G).2 ⟨g, hg, (mul_one g).symm⟩).symm
  let γ : Path (SphereQuotient.mk G 1) (SphereQuotient.mk G 1) :=
    (δ.map (SphereQuotient.continuous_mk G)).cast rfl hend.symm
  have heq : EqOn γ.extend (fun s => SphereQuotient.mk G (f s)) (Icc 0 1) := fun t ht => by
    rw [γ.extend_apply ht]
    exact congrArg (SphereQuotient.mk G) (hδ ⟨t, ht⟩)
  have hf0 : f 0 = 1 := by simpa using (hδ 0).symm
  have hf1 : f 1 = g := by simpa using (hδ 1).symm
  obtain ⟨hs, k, hk0, hkd, hku, hk1⟩ := hasHolonomyAlong_quotientForm G hf.contMDiffOn
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ.extend (Icc 0 1) := hs.congr heq
  refine ⟨γ, hγ, hγ, k, hk0, fun t ht => ?_, fun k' h0 hd => ?_, ?_⟩
  · rw [mfderivWithin_congr heq (heq ht), heq ht]
    exact hkd t ht
  · refine hku k' h0 fun t ht => ?_
    have := hd t ht
    rwa [mfderivWithin_congr heq (heq ht), heq ht] at this
  · have h1 : sphereGauge (1 : sphere (0 : ℍ[ℝ]) 1) = 1 := by
      rw [sphereGauge_apply]
      simp
    rw [← hk1, hf0, hf1, h1, Ring.inverse_one, one_mul]

end FurtherTheory
