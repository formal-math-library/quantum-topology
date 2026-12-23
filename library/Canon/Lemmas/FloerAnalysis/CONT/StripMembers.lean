/-
Disks that are holomorphic for a varying almost complex structure, as maps of the strip.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Setting

/-!
# Continuation moduli spaces on the strip

The disks of a continuation moduli space as maps `f` of the strip `[0, 1] × ℝ`: those in the class
that are smooth inside and satisfy `∂f/∂s + J(s, t) ∂f/∂t = 0`. In a Hausdorff space the Whitney
disks are the disks that send the edges of the strip into the two subsets and tend to the two points
at its ends.

## Main results

* `FloerAnalysis.mem_continuationModuli_iff_stripForm`: **the members** of the moduli space.
* `FloerAnalysis.isWhitneyDisk_iff_stripForm`: **Whitney disks**.
-/

open Complex Filter Set
open scoped ContDiff Manifold Topology

open HeegaardFloer

namespace FloerAnalysis

section Whitney

variable {X : Type*} [TopologicalSpace X] {u : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- The strip form of a disk tends to the value at `-i` along the lines of the strip. -/
theorem tendsto_stripForm_atBot {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t : ℝ => stripForm u (s, t)) atBot (𝓝 (diskExtension u (-I))) :=
  ((StripDisc.continuousOn_diskExtension (u := u)).continuousWithinAt (by simp)).tendsto.comp <|
    tendsto_nhdsWithin_iff.2 ⟨tendsto_stripMap_atBot s, .of_forall fun t =>
      StripDisc.stripMap_mem_closedBall (by simpa using hs)⟩

/-- The strip form of a disk tends to the value at `i` along the lines of the strip. -/
theorem tendsto_stripForm_atTop {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t : ℝ => stripForm u (s, t)) atTop (𝓝 (diskExtension u I)) :=
  ((StripDisc.continuousOn_diskExtension (u := u)).continuousWithinAt (by simp)).tendsto.comp <|
    tendsto_nhdsWithin_iff.2 ⟨tendsto_stripMap_atTop s, .of_forall fun t =>
      StripDisc.stripMap_mem_closedBall (by simpa using hs)⟩

/-- A point of the unit circle other than `±i` corresponds to a point of an edge of the strip. -/
theorem re_stripInv_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (h0 : z.re ≠ 0) :
    (stripInv z).re = if 0 < z.re then 1 else 0 := by
  have h1 : stripMap (stripInv z) = z :=
    StripDisc.stripMap_stripInv (fun h => h0 (by simp [h])) fun h => h0 (by simp [h])
  have h2 := StripDisc.re_stripInv_mem (mem_closedBall_zero_iff.2 hz.le)
  rcases eq_or_lt_of_le h2.1 with h | h
  · have h3 := re_stripMap_neg_of_re_eq_zero h.symm
    rw [h1] at h3
    rw [if_neg h3.not_gt, h]
  rcases eq_or_lt_of_le h2.2 with h' | h'
  · have h3 := re_stripMap_pos_of_re_eq_one h'
    rw [h1] at h3
    rw [if_pos h3, h']
  · have h3 := norm_stripMap_lt h h'
    rw [h1, hz] at h3
    exact absurd h3 (lt_irrefl 1)

variable [T2Space X] {Tα Tβ : Set X} {x y : X}

/-- **Whitney disks on the strip.** For points `x`, `y` of both subsets a disk is a Whitney disk
from `x` to `y` exactly when it sends the edge `s = 1` into the first subset and the edge `s = 0`
into the second, and tends to `x` for `t → -∞` and to `y` for `t → +∞`. -/
theorem isWhitneyDisk_iff_stripForm (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) :
    IsWhitneyDisk Tα Tβ x y u ↔
      (∀ t : ℝ, stripForm u (1, t) ∈ Tα) ∧ (∀ t : ℝ, stripForm u (0, t) ∈ Tβ) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun t => stripForm u (s, t)) atBot (𝓝 x) ∧
          Tendsto (fun t => stripForm u (s, t)) atTop (𝓝 y) := by
  have hI : I ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hI' : -I ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  constructor
  · intro h
    refine ⟨StripDisc.stripForm_mem_of_one h, StripDisc.stripForm_mem_of_zero h, fun s hs => ?_⟩
    have h1 := tendsto_stripForm_atBot (u := u) hs
    have h2 := tendsto_stripForm_atTop (u := u) hs
    rw [StripDisc.diskExtension_apply hI', h.1 _ rfl] at h1
    rw [StripDisc.diskExtension_apply hI, h.2.1 _ rfl] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨hα, hβ, h⟩
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have ux : u ⟨-I, hI'⟩ = x := (StripDisc.diskExtension_apply hI').symm.trans
      (tendsto_nhds_unique (tendsto_stripForm_atBot h0) (h 0 h0).1)
    have uy : u ⟨I, hI⟩ = y := (StripDisc.diskExtension_apply hI).symm.trans
      (tendsto_nhds_unique (tendsto_stripForm_atTop h0) (h 0 h0).2)
    have hu : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≠ 0 →
        u z = stripForm u (if 0 < (z : ℂ).re then 1 else 0, (stripInv (z : ℂ)).im) := by
      intro z hz hz0
      rw [← re_stripInv_of_norm_eq_one hz hz0, stripForm, re_add_im, StripDisc.stripMap_stripInv
        (fun h => hz0 (by simp [h])) fun h => hz0 (by simp [h]), StripDisc.diskExtension_apply z.2]
    have hpm : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re = 0 →
        u z ∈ Tα ∩ Tβ := by
      rintro ⟨z, hz⟩ h1 h2
      have h3 : z.im = 1 ∨ z.im = -1 := by
        have h4 : normSq z = 1 := by rw [normSq_eq_norm_sq, h1, one_pow]
        rw [normSq_apply, show z.re = 0 from h2, mul_zero, zero_add] at h4
        exact mul_self_eq_one_iff.1 h4
      rcases h3 with h3 | h3
      · obtain rfl : z = I := Complex.ext (by simpa using h2) (by simpa using h3)
        exact uy ▸ hy
      · obtain rfl : z = -I := Complex.ext (by simpa using h2) (by simpa using h3)
        exact ux ▸ hx
    refine ⟨fun z hz => (congrArg u (Subtype.ext hz)).trans ux,
      fun z hz => (congrArg u (Subtype.ext hz)).trans uy, fun z h1 h2 => ?_, fun z h1 h2 => ?_⟩
    · rcases h2.eq_or_lt with h3 | h3
      · exact (hpm z h1 h3.symm).1
      · rw [hu z h1 h3.ne', if_pos h3]
        exact hα _
    · rcases h2.eq_or_lt with h3 | h3
      · exact (hpm z h1 h3).2
      · rw [hu z h1 h3.ne, if_neg h3.not_gt]
        exact hβ _

end Whitney

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {u : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- A disk is smooth inside exactly when its strip form is. -/
theorem contMDiffOn_stripForm_iff :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) M ∞ (stripForm u) (Ioo (0 : ℝ) 1 ×ˢ univ) ↔
      ContMDiffOn 𝓘(ℝ, ℂ) M ∞ (diskExtension u) (Metric.ball 0 1) := by
  refine ⟨fun h => ?_, StripDisc.contMDiffOn_stripForm⟩
  have hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ (equivRealProdCLM ∘ stripInv) (Metric.ball 0 1) :=
    (equivRealProdCLM.contDiff.comp_contDiffOn
      ((differentiableOn_stripInv.contDiffOn Metric.isOpen_ball).restrict_scalars ℝ)).contMDiffOn
  refine (h.comp hg fun z hz => ?_).congr fun z hz => ?_
  · have hn := mem_ball_zero_iff.1 hz
    exact ⟨⟨re_stripInv_pos hn, re_stripInv_lt_one hn⟩, mem_univ _⟩
  · rw [Function.comp_apply, Function.comp_apply, StripDisc.stripForm_eq,
      ContinuousLinearEquiv.symm_apply_apply, stripMap_stripInv (mem_ball_zero_iff.1 hz)]

/-- For an endomorphism `j` of square `-1` the equation `a + j b = 0` says that `b` is `j a`. -/
private theorem add_apply_eq_zero_iff {F : Type*} [AddCommGroup F] [Module ℝ F] (j : F →ₗ[ℝ] F)
    (hj : ∀ v, j (j v) = -v) {a b : F} : a + j b = 0 ↔ b = j a := by
  rw [add_eq_zero_iff_eq_neg]
  exact ⟨fun h => by rw [h, map_neg, hj, neg_neg], fun h => by rw [h, hj, neg_neg]⟩

/-- The derivative of the strip form is that of the disk in the complex coordinate of the strip. -/
theorem mfderiv_stripForm_apply {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) M ∞ (diskExtension u) (Metric.ball 0 1)) (v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) M (stripForm u) p v =
      mfderiv 𝓘(ℝ, ℂ) M (diskExtension u ∘ stripMap) (equivRealProdCLM.symm p)
        (equivRealProdCLM.symm v) := by
  have hw : (equivRealProdCLM.symm p).re ∈ Ioo (0 : ℝ) 1 := by simpa using hp
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) M (diskExtension u ∘ stripMap) (equivRealProdCLM.symm p) :=
    ((hu.contMDiffAt (Metric.isOpen_ball.mem_nhds
      (StripDisc.stripMap_mem_ball hw))).mdifferentiableAt (by simp)).comp _
        ((StripDisc.contDiffAt_stripMap (n := 1) (exp_pi_I_mul_add_I_ne_zero hw.1.le
          hw.2.le)).differentiableAt one_ne_zero).mdifferentiableAt
  have h2 := mfderiv_comp p h1
    (equivRealProdCLM.symm.hasFDerivAt (x := p)).differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv,
    show (diskExtension u ∘ stripMap) ∘ equivRealProdCLM.symm = stripForm u from
      funext fun q => (StripDisc.stripForm_eq u q).symm] at h2
  exact DFunLike.congr_fun h2 v

variable [IsManifold M ∞ X] {J : ℝ → ℝ → ∀ p : X, TangentSpace M p →L[ℝ] TangentSpace M p}
  {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}

/-- **The members of a continuation moduli space.** For a smooth family `J` of almost complex
structures over the strip the moduli space of a class consists of the disks that represent the
class, are smooth inside the strip and satisfy `∂f/∂s + J(s, t) ∂f/∂t = 0` there. -/
theorem mem_continuationModuli_iff_stripForm :
    u ∈ continuationModuli M J Tα Tβ x y φ ↔
      IsAlmostComplexFamily M J ∧ (∃ h : IsWhitneyDisk Tα Tβ x y u, Quot.mk _ ⟨u, h⟩ = φ) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) M ∞ (stripForm u) (Ioo (0 : ℝ) 1 ×ˢ univ) ∧
          ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ,
            mfderiv 𝓘(ℝ, ℝ × ℝ) M (stripForm u) (s, t) (1, 0) +
              J s t (stripForm u (s, t))
                (mfderiv 𝓘(ℝ, ℝ × ℝ) M (stripForm u) (s, t) (0, 1)) = 0 := by
  have key (hJ : IsAlmostComplexFamily M J)
      (hu : ContMDiffOn 𝓘(ℝ, ℂ) M ∞ (diskExtension u) (Metric.ball 0 1)) {s : ℝ}
      (hs : s ∈ Ioo (0 : ℝ) 1) (t : ℝ) {w : ℂ} (hw : w = s + t * I) :
      mfderiv 𝓘(ℝ, ℝ × ℝ) M (stripForm u) (s, t) (1, 0) + J s t (stripForm u (s, t))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) M (stripForm u) (s, t) (0, 1)) = 0 ↔
        mfderiv 𝓘(ℝ, ℂ) M (diskExtension u) (stripMap w) I =
          J (stripCoordinate (stripMap w)) (stripTime (stripMap w)) (diskExtension u (stripMap w))
            (mfderiv 𝓘(ℝ, ℂ) M (diskExtension u) (stripMap w) (1 : ℂ)) := by
    have hre : w.re = s := by simp [hw]
    have him : w.im = t := by simp [hw]
    have hwI : w.re ∈ Ioo (0 : ℝ) 1 := hre ▸ hs
    have hE := exp_pi_I_mul_add_I_ne_zero hwI.1.le hwI.2.le
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) M (diskExtension u) (stripMap w) :=
      (hu.contMDiffAt (Metric.isOpen_ball.mem_nhds
        (StripDisc.stripMap_mem_ball hwI))).mdifferentiableAt (by simp)
    have hj := hJ.1 s (Ioo_subset_Icc_self hs) t (diskExtension u (stripMap w))
    rw [StripDisc.stripCoordinate_stripMap hwI, Continuation.stripTime_stripMap hwI, hre, him]
    have hw' : equivRealProdCLM.symm (s, t) = w := by simp [equivRealProdCLM_symm_apply, hw]
    have hp := mfderiv_stripForm_apply (p := (s, t)) hs hu
    rw [hw'] at hp
    have h1 : equivRealProdCLM.symm ((1 : ℝ), (0 : ℝ)) = (1 : ℂ) := by
      simp [equivRealProdCLM_symm_apply]
    have h2 : equivRealProdCLM.symm ((0 : ℝ), (1 : ℝ)) = I := by
      simp [equivRealProdCLM_symm_apply]
    have ha := hp (1, 0)
    have hb := hp (0, 1)
    rw [h1] at ha
    rw [h2] at hb
    rw [ha, hb]
    have hg := hasDerivAt_stripMap hE
    have hiff : mfderiv 𝓘(ℝ, ℂ) M (diskExtension u ∘ stripMap) w I =
          J s t (diskExtension u (stripMap w))
            (mfderiv 𝓘(ℝ, ℂ) M (diskExtension u ∘ stripMap) w (1 : ℂ)) ↔
        mfderiv 𝓘(ℝ, ℂ) M (diskExtension u) (stripMap w) I =
          J s t (diskExtension u (stripMap w))
            (mfderiv 𝓘(ℝ, ℂ) M (diskExtension u) (stripMap w) (1 : ℂ)) :=
      ⟨mfderiv_I_eq_of_comp hj hd hg (deriv_stripMap_ne_zero hE), mfderiv_comp_I_eq hj hd hg⟩
    subst hw
    exact (add_apply_eq_zero_iff (F := TangentSpace M (diskExtension u (stripMap (s + t * I))))
      (J s t (diskExtension u (stripMap (s + t * I)))).toLinearMap hj).trans hiff
  constructor
  · rintro ⟨hJ, hw, hφ, hu, h⟩
    refine ⟨hJ, ⟨hw, hφ⟩, contMDiffOn_stripForm_iff.2 hu, fun s hs t => ?_⟩
    exact (key hJ hu hs t rfl).2 (h _ (StripDisc.stripMap_mem_ball (by simpa using hs)))
  · rintro ⟨hJ, ⟨hw, hφ⟩, hu, h⟩
    have hu' := contMDiffOn_stripForm_iff.1 hu
    refine ⟨hJ, hw, hφ, hu', fun z hz => ?_⟩
    have hn := mem_ball_zero_iff.1 hz
    have h1 := (key hJ hu' ⟨re_stripInv_pos hn, re_stripInv_lt_one hn⟩ (stripInv z).im
      (re_add_im _).symm).1 (h _ ⟨re_stripInv_pos hn, re_stripInv_lt_one hn⟩ _)
    rwa [stripMap_stripInv hn] at h1

end FloerAnalysis
