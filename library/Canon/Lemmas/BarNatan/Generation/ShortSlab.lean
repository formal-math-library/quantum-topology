/-
Slabs of a cobordism without critical levels.
-/
import Canon.Lemmas.BarNatan.DiskCob3.PlaneMap
import Canon.Lemmas.BarNatan.Generation.Slab

/-!
# Slabs without critical levels

If one vector field of the plane crosses the curves at all levels between `a` and `b`, then the part
of the surface between these levels is the trace of an isotopy of the plane.

## Main results

* `BarNatan.DiskCob3.IsDefining.exists_slab_eq_traceIso`
-/

open Set Metric Topology Filter CategoryTheory
open scoped ContDiff

noncomputable section

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)
open EmbeddedCob3 (mem_solidCylinder curtain mem_curtain)

variable {B : Set ℂ} {r ε : ℝ} {F : ℂ × ℝ → ℝ} {a b : ℝ}

theorem ramp_mem_Icc (t : ℝ) : ramp 0 1 t ∈ Icc (0 : ℝ) 1 := by
  rw [ramp, zero_add, sub_zero, mul_one]
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem add_ramp_mul (a b t : ℝ) : a + ramp 0 1 t * (b - a) = ramp a b t := by
  simp [ramp]

/-- **Slabs without critical levels.**  Let one vector field cross the curves at all levels from `a`
to `b`.  Then the part of the surface between these levels is the trace of an isotopy of the
plane. -/
theorem IsDefining.exists_slab_eq_traceIso (hF : IsDefining B r ε F) (ha : IsRegularLevel F a)
    (hb : IsRegularLevel F b) (hab : a < b) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hcross : ∀ t ∈ Icc a b, ∀ z, ‖z‖ ≤ r → F (z, t) = 0 →
      fderiv ℝ (fun w => F (w, t)) z (v z) ≠ 0) :
    ∃ (g : ℂ ≃ₜ ℂ) (hg : Carries g (hF.level hb) (hF.level ha)),
      hF.slab ha hb hab = (traceIso hg).hom := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, a + s * (b - a) ∈ Icc a b := fun s hs =>
    ⟨le_add_of_nonneg_right (mul_nonneg hs.1 (sub_nonneg.2 hab.le)), by
      nlinarith [hs.2]⟩
  obtain ⟨Θ, hΘ, h⟩ := Manifold.exists_isSupportedFamily_zeroSet
    (G := fun s z => F (z, a + s * (b - a))) (O := ball 0 1) (C := closedBall 0 r)
    (hF.contDiff.comp (contDiff_snd.prodMk (contDiff_const.add (contDiff_fst.mul contDiff_const))))
    isOpen_ball (isCompact_closedBall _ _) (closedBall_subset_ball hF.lt_one)
    (fun s _ z hz => or_iff_not_imp_left.2 fun hzr u => by
      rw [mem_closedBall_zero_iff, not_le] at hzr
      exact (hF.wall z _ hzr).2 ((hF.wall z _ hzr).1 hz)) hv
    fun s hs z hz h0 => hcross _ (hmem s hs) z (mem_closedBall_zero_iff.1 hz) h0
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  -- the isotopy fixes the points near the circle
  obtain ⟨ρ, hρ, hfix, hfix'⟩ : ∃ ρ < 1, (∀ s z, ρ < ‖z‖ → Θ s z = z) ∧
      ∀ s z, ρ < ‖z‖ → Θ' s z = z := by
    obtain ⟨-, -, -, K, hK, hK1, hKΘ⟩ := hΘ
    obtain ⟨ρ, hρ, hKρ⟩ := exists_lt_subset_ball hK.isClosed hK1
    have h1 : ∀ s z, ρ < ‖z‖ → Θ s z = z := fun s z hz => hKΘ s z fun h =>
      hz.not_gt (mem_ball_zero_iff.1 (hKρ h))
    refine ⟨ρ, hρ, h1, fun s z hz => ?_⟩
    conv_lhs => rw [← h1 s z hz, (hinv s z).1]
  have hnorm : ∀ s z, ‖Θ s z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := fun s z => by
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · exact iff_of_true (mem_ball_zero_iff.1 (hΘ.mapsTo s hz)).le (mem_ball_zero_iff.1 hz).le
    · rw [hΘ.eq_of_notMem s hz]
  have hsm := hΘ.1.continuous
  have hsm' := hΘ'.1.continuous
  have hramp : Continuous (ramp 0 1) := (contDiff_ramp 0 1).continuous
  let g : ℂ ≃ₜ ℂ :=
    { toFun := Θ' 1
      invFun := Θ 1
      left_inv := fun p => (hinv 1 p).2
      right_inv := fun p => (hinv 1 p).1
      continuous_toFun := (hΘ'.contDiff 1).continuous
      continuous_invFun := (hΘ.contDiff 1).continuous }
  let H : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
    { toFun := fun p => (Θ (ramp 0 1 p.2) (Θ' 1 p.1), p.2)
      invFun := fun p => (Θ 1 (Θ' (ramp 0 1 p.2) p.1), p.2)
      left_inv := fun p => Prod.ext (by simp only [(hinv _ _).1, (hinv _ _).2]) rfl
      right_inv := fun p => Prod.ext (by simp only [(hinv _ _).1, (hinv _ _).2]) rfl
      continuous_toFun := (hsm.comp ((hramp.comp continuous_snd).prodMk
        (hsm'.comp (continuous_const.prodMk continuous_fst)))).prodMk continuous_snd
      continuous_invFun := (hsm.comp (continuous_const.prodMk
        (hsm'.comp ((hramp.comp continuous_snd).prodMk continuous_fst)))).prodMk continuous_snd }
  have hg : Carries g (hF.level hb) (hF.level ha) := by
    refine ⟨⟨ρ, hρ, fun z hz => hfix' 1 z hz⟩, ?_⟩
    ext z
    rw [g.image_eq_preimage_symm]
    refine and_congr (hnorm 1 z) ?_
    have := h 1 ⟨zero_le_one, le_rfl⟩ z
    rwa [one_mul, add_sub_cancel, zero_mul, add_zero] at this
  have hH : IsTrack (Homeomorph.refl ℂ) g H := by
    refine ⟨⟨1 / 3, by norm_num, fun z t ht => ?_⟩, ⟨1 / 3, by norm_num, fun z t ht => ?_⟩,
      ρ, hρ, fun z t hz => ?_⟩
    · refine Prod.ext ?_ rfl
      change Θ (ramp 0 1 t) (Θ' 1 z) = z
      rw [ramp_of_ge (by linarith), (hinv 1 z).2]
    · refine Prod.ext ?_ rfl
      change Θ (ramp 0 1 t) (Θ' 1 z) = Θ' 1 z
      rw [ramp_of_le ht.le, hΘ.2.1]
    · refine Prod.ext ?_ rfl
      change Θ (ramp 0 1 t) (Θ' 1 z) = z
      rw [hfix' 1 z hz, hfix _ z hz]
  refine ⟨g, hg, ?_⟩
  rw [traceIso_hom, id_eq_homMk, hH.move_homMk, slab, homMk_eq_homMk]
  convert Isotopic.refl _ using 1
  ext ⟨z, t⟩
  rw [H.image_eq_preimage_symm, mem_preimage]
  change (Θ 1 (Θ' (ramp 0 1 t) z), t) ∈ curtain _ ↔ _
  rw [mem_curtain, hF.mem_level hb, hnorm, ← hnorm (ramp 0 1 t), (hinv _ _).2]
  have h1 := h 1 ⟨zero_le_one, le_rfl⟩ (Θ' (ramp 0 1 t) z)
  have h2 := h (ramp 0 1 t) (ramp_mem_Icc t) (Θ' (ramp 0 1 t) z)
  rw [(hinv _ _).2, add_ramp_mul] at h2
  rw [one_mul, add_sub_cancel, ← h2] at h1
  rw [h1]
  simp only [zeroSurface, mem_ofPred_eq, mem_solidCylinder]
  tauto

end BarNatan.DiskCob3
