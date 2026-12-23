/-
Turning the meridian discs of a tube near one point of the knot.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Canon.Lemmas.Checks.Tunnels.Untwist
import Canon.Lemmas.Knot.CoreGeneralPosition.Core
import Canon.Lemmas.Manifold.ImplantOn

/-!
# Turning meridian discs near a point of a knot

The map which turns and stretches the discs about a line is the identity outside a cone.  Read in a
tube around a knot in a closed three-manifold it is a homeomorphism of the manifold.

## Main result

* `Checks.Tunnels.exists_homeomorph_twist`: the homeomorphism.
-/

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace Checks.Tunnels

section Implant

variable {E' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] {q : E' → M} {W C : Set E'} {h : E' → E'}

/-- The implant of a continuous map is continuous. -/
theorem continuous_implantOn (hW : IsOpen W)
    (hq : ∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, E') (𝓡 3) ∞ q z) (hinj : InjOn q W)
    (hC : IsCompact C) (hCW : C ⊆ W) (hh : Continuous h) (hid : ∀ z ∉ C, h z = z)
    (hmaps : MapsTo h W W) : Continuous (Manifold.implantOn q W h) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ q '' W
  · refine ContinuousAt.congr ?_ (Manifold.implantOn_eventuallyEq hW hq h hx).symm
    obtain ⟨z, hz, rfl⟩ := hx
    have hz' : invFunOn q W (q z) = z := hinj.leftInvOn_invFunOn hz
    have h1 : ContinuousAt (invFunOn q W) (q z) :=
      (Manifold.isLocalDiffeomorphAt_invFunOn hW hinj hz (hq z hz)).contMDiffAt.continuousAt
    have h2 : ContinuousAt q (h (invFunOn q W (q z))) := by
      rw [hz']
      exact (hq _ (hmaps hz)).contMDiffAt.continuousAt
    exact ContinuousAt.comp (f := fun y => h (invFunOn q W y)) h2 (hh.continuousAt.comp h1)
  · refine continuousAt_id.congr ?_
    have hcl := Manifold.isClosed_image_of_isLocalDiffeomorphAt hq hC hCW
    filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨z, hz, hzx⟩ => hx ⟨z, hCW hz, hzx⟩] with y hy
    exact (Manifold.implantOn_of_notMem_image hinj hid hy).symm

end Implant

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Knot.Link (𝓡 3) M 1}

/-- The cone outside which the discs are not moved is compact. -/
theorem isCompact_cone (η : ℝ) : IsCompact {p : ℝ × ℂ | 0 ≤ p.1 ∧ p.1 ≤ η ∧ ‖p.2‖ ≤ p.1} :=
  ((isCompact_Icc (a := 0) (b := η)).prod (isCompact_closedBall (0 : ℂ) η)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_fst
      continuous_const).inter (isClosed_le continuous_snd.norm continuous_fst))) fun _ hp =>
    ⟨⟨hp.1, hp.2.1⟩, mem_closedBall_zero_iff.2 (hp.2.2.trans hp.2.1)⟩

/-- Coordinates of the tube with the origin at a point of the knot are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_around (T : Knot.Tube K) (a : ℝ) {ς : ℝ} (hς : ς ^ 2 = 1) (p : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun p : ℝ × ℂ => T 0 (a + ς * p.1, p.2)) p := by
  let A : Diffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (ℝ × ℂ) ∞ :=
    { toFun := fun p => (a + ς * p.1, p.2)
      invFun := fun p => (ς * (p.1 - a), p.2)
      left_inv := fun p => Prod.ext (by
        show ς * (a + ς * p.1 - a) = p.1
        linear_combination p.1 * hς) rfl
      right_inv := fun p => Prod.ext (by
        show a + ς * (ς * (p.1 - a)) = p.1
        linear_combination (p.1 - a) * hς) rfl
      contMDiff_toFun := ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
        contDiff_snd).contMDiff
      contMDiff_invFun := ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).prodMk
        contDiff_snd).contMDiff }
  exact (A.isLocalDiffeomorph p).comp _ _ (T.isLocalDiffeomorphAt_self 0 _)

/-- **Turning the meridian discs near a point of a knot.**  The twist of the discs, read in a tube
of the knot, is a homeomorphism of the manifold that fixes the knot and is a local diffeomorphism
off it. -/
theorem exists_homeomorph_twist [T2Space M] [CompactSpace M] (T : Knot.Tube K) (a : ℝ) {ς : ℝ}
    (hς : ς ^ 2 = 1) {μ ϑ : ℝ → ℝ} (h : IsTwisting μ ϑ) {η : ℝ} (hη : η ≤ 1)
    (h0 : ∀ s, η ≤ s → μ s = 0 ∧ ϑ s = 0) :
    ∃ g : M ≃ₜ M, (∀ s, g (K 0 s) = K 0 s) ∧
      (∀ x ∉ range (K 0), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x) ∧
      (∀ p : ℝ × ℂ, |p.1| < 2 →
        g (T 0 (a + ς * p.1, p.2)) = T 0 (a + ς * p.1, (twist μ ϑ p).2)) ∧
      ∀ x ∉ (fun p : ℝ × ℂ => T 0 (a + ς * p.1, p.2)) ''
        {p | 0 ≤ p.1 ∧ p.1 ≤ η ∧ ‖p.2‖ ≤ p.1}, g x = x := by
  set q : ℝ × ℂ → M := fun p => T 0 (a + ς * p.1, p.2)
  set W : Set (ℝ × ℂ) := {p | |p.1| < 2}
  set C : Set (ℝ × ℂ) := {p | 0 ≤ p.1 ∧ p.1 ≤ η ∧ ‖p.2‖ ≤ p.1}
  have hW : IsOpen W := isOpen_lt continuous_fst.abs continuous_const
  have hq : ∀ p ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ q p := fun p _ =>
    isLocalDiffeomorphAt_around T a hς p
  have hinj : InjOn q W := by
    rintro ⟨x, w⟩ hx ⟨y, z⟩ hy he
    obtain ⟨-, rfl, k, hk⟩ := T.injective he
    have h1 : x - y = ς * (k * (2 * Real.pi)) := by linear_combination ς * hk - (x - y) * hς
    have h2 : |x - y| = |(k : ℝ)| * (2 * Real.pi) := by
      have h3 : |ς| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hς, one_pow]
      rw [h1, abs_mul, h3, one_mul, abs_mul, abs_of_pos Real.two_pi_pos]
    have h3 : k = 0 := by
      by_contra hk0
      have h4 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have h5 : |x - y| < 4 := (abs_sub _ _).trans_lt (by
        have h6 : |x| < 2 := hx
        have h7 : |y| < 2 := hy
        linarith)
      nlinarith [Real.pi_gt_three]
    rw [h3] at h1
    rw [show x = y by linarith [h1, show ς * (((0 : ℤ) : ℝ) * (2 * Real.pi)) = 0 by simp]]
  have hC : IsCompact C := isCompact_cone η
  have hCW : C ⊆ W := fun p hp => by
    show |p.1| < 2
    rw [abs_of_nonneg hp.1]
    linarith [hp.2.1]
  have hid : ∀ p ∉ C, twist μ ϑ p = p := fun p hp => by
    by_cases h1 : 0 ≤ p.1
    · by_cases h2 : p.1 ≤ η
      · exact h.twist_of_le (le_of_lt (not_le.1 fun h3 => hp ⟨h1, h2, h3⟩))
      · exact twist_of_eq_zero (h0 _ (le_of_lt (not_le.1 h2))).1 (h0 _ (le_of_lt (not_le.1 h2))).2
    · exact h.twist_of_le ((not_le.1 h1).le.trans (norm_nonneg _))
  have hmaps : MapsTo (twist μ ϑ) W W := fun p hp => hp
  have happ : ∀ p ∈ W, Manifold.implantOn q W (twist μ ϑ) (q p) = q (twist μ ϑ p) := fun p hp =>
    Manifold.implantOn_apply hinj _ hp
  have hbij : Bijective (Manifold.implantOn q W (twist μ ϑ)) := by
    refine ⟨Manifold.injective_implantOn hinj h.injective_twist hmaps, fun x => ?_⟩
    by_cases hx : x ∈ q '' W
    · obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨p', rfl⟩ := h.surjective_twist p
      exact ⟨q p', happ p' hp⟩
    · exact ⟨x, Manifold.implantOn_of_notMem _ hx⟩
  have hcont := continuous_implantOn hW hq hinj hC hCW h.continuous_twist hid hmaps
  have hK : ∀ s, Manifold.implantOn q W (twist μ ϑ) (K 0 s) = K 0 s := fun s => by
    by_cases hs : K 0 s ∈ q '' W
    · obtain ⟨⟨x, w⟩, hp, he⟩ := hs
      have h1 : w = 0 := T.disc_eq_of_apply_eq (he.trans (T.core 0 s).symm)
      rw [← he, happ _ hp, h1]
      simp [twist]
    · exact Manifold.implantOn_of_notMem _ hs
  refine ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij), hK, fun x hx => ?_,
    fun p hp => happ p hp, fun x hx => Manifold.implantOn_of_notMem_image hinj hid hx⟩
  show IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (Manifold.implantOn q W (twist μ ϑ)) x
  by_cases hxW : x ∈ q '' W
  · obtain ⟨p, hp, rfl⟩ := hxW
    have hp2 : p.2 ≠ 0 := fun h2 => hx ⟨a + ς * p.1, by
      rw [← T.core]
      show T 0 _ = T 0 (a + ς * p.1, p.2)
      rw [h2]⟩
    have h1 := Manifold.isLocalDiffeomorphAt_invFunOn hW hinj hp (hq p hp)
    have hz : invFunOn q W (q p) = p := hinj.leftInvOn_invFunOn hp
    have h2 : IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ (twist μ ϑ ∘ invFunOn q W) (q p) :=
      h1.comp _ _ (by rw [hz]; exact h.isLocalDiffeomorphAt_twist hp2)
    have h3 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (q ∘ (twist μ ϑ ∘ invFunOn q W)) (q p) :=
      h2.comp _ _ (by
        rw [comp_apply, hz]
        exact hq _ (hmaps hp))
    exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h3
      (Manifold.implantOn_eventuallyEq hW hq _ (mem_image_of_mem q hp)).symm
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((Diffeomorph.refl (𝓡 3) M ∞).isLocalDiffeomorph x) ?_
    have hcl := Manifold.isClosed_image_of_isLocalDiffeomorphAt hq hC hCW
    filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨z, hz, hzx⟩ => hxW ⟨z, hCW hz, hzx⟩] with y hy
    exact (Manifold.implantOn_of_notMem_image hinj hid hy).symm

end Checks.Tunnels
