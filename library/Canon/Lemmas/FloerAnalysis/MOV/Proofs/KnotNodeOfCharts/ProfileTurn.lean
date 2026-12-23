/-
Profiles of arcs under a plane and the diffeomorphisms of space which turn one into another.
-/
import Canon.Lemmas.IsotopyExtension.Ambient
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Profiles of arcs

A profile is a curve in the vertical plane `y = 0` of space which comes down along the line over
`-1`, runs to the right and goes up along the line over `1`.  Profiles form a convex set, so any
two of them differ by a diffeomorphism of space which is the identity off a compact subset of the
open lower half space.

## Main definitions

* `FloerAnalysis.MOV.IsArcProfile c`: the curve is a profile.

## Main results

* `FloerAnalysis.MOV.IsArcProfile.exists_diffeomorph`: two profiles differ by a diffeomorphism.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff Manifold

namespace FloerAnalysis.MOV

/-- The curve is a profile: it comes down over `-1`, runs to the right below the plane and goes
up over `1`, with speed one above the height `-1 / 2`. -/
structure IsArcProfile (c : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ c
  /-- It lies in the vertical plane. -/
  planar : ∀ s, c s 1 = 0
  /-- Early it is over `-1`. -/
  left : ∀ s ≤ -1, c s 0 = -1
  /-- Late it is over `1`. -/
  right : ∀ s, 1 ≤ s → c s 0 = 1
  /-- In between it runs to the right. -/
  deriv_pos : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < deriv (fun s => c s 0) s
  /-- Early it comes down. -/
  down : ∀ s ≤ -1, deriv (fun s => c s 2) s < 0
  /-- Late it goes up. -/
  up : ∀ s, 1 ≤ s → 0 < deriv (fun s => c s 2) s
  /-- Near the plane the height is the parameter. -/
  ends : ∀ s, 3 / 2 ≤ |s| → c s 2 = |s| - 2
  /-- Away from the ends it stays below the plane. -/
  below : ∀ s, |s| ≤ 3 / 2 → c s 2 < 0

namespace IsArcProfile

variable {c c₀ c₁ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A coordinate of a profile is differentiable. -/
theorem hasDerivAt_coord (h : IsArcProfile c) (l : Fin 3) (s : ℝ) :
    HasDerivAt (fun s => c s l) (deriv c s l) s :=
  (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt s
    (h.contDiff.differentiable (by simp) s).hasDerivAt

/-- The velocity never vanishes. -/
theorem deriv_ne_zero (h : IsArcProfile c) (s : ℝ) : deriv c s ≠ 0 := fun e => by
  have hc : ∀ l, deriv (fun s => c s l) s = 0 := fun l => by
    rw [(h.hasDerivAt_coord l s).deriv, e]
    rfl
  rcases le_or_gt s (-1) with h1 | h1
  · linarith [h.down s h1, hc 2]
  rcases lt_or_ge s 1 with h2 | h2
  · linarith [h.deriv_pos s ⟨h1, h2⟩, hc 0]
  · linarith [h.up s h2, hc 2]

/-- Convex combinations of profiles are profiles. -/
theorem combo (h₀ : IsArcProfile c₀) (h₁ : IsArcProfile c₁) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    IsArcProfile fun s => (1 - t) • c₀ s + t • c₁ s := by
  have hd : ∀ l s, deriv (fun s => ((1 - t) • c₀ s + t • c₁ s) l) s =
      (1 - t) * deriv (fun s => c₀ s l) s + t * deriv (fun s => c₁ s l) s := fun l s => by
    refine HasDerivAt.deriv ?_
    exact (((h₀.hasDerivAt_coord l s).differentiableAt.hasDerivAt.const_mul (1 - t)).add
      ((h₁.hasDerivAt_coord l s).differentiableAt.hasDerivAt.const_mul t) :)
  have hlt : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < (1 - t) * a + t * b := fun {a b} ha hb => by
    rcases ht₁.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) ha) (mul_nonneg ht₀ hb.le)
    · subst h
      simpa using hb
  refine ⟨(h₀.contDiff.const_smul _).add (h₁.contDiff.const_smul _), fun s => ?_, fun s hs => ?_,
    fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_,
    fun s hs => ?_⟩
  · simp [h₀.planar, h₁.planar]
  · simp [h₀.left s hs, h₁.left s hs]
    ring
  · simp [h₀.right s hs, h₁.right s hs]
  · rw [hd]
    exact hlt (h₀.deriv_pos s hs) (h₁.deriv_pos s hs)
  · rw [hd]
    linarith [hlt (neg_pos.2 (h₀.down s hs)) (neg_pos.2 (h₁.down s hs))]
  · rw [hd]
    exact hlt (h₀.up s hs) (h₁.up s hs)
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h₀.ends s hs, h₁.ends s hs]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [hlt (neg_pos.2 (h₀.below s hs)) (neg_pos.2 (h₁.below s hs))]

/-- The height increases late and decreases early. -/
theorem strictMonoOn_height (h : IsArcProfile c) :
    StrictAntiOn (fun s => c s 2) (Iic (-1)) ∧ StrictMonoOn (fun s => c s 2) (Ici 1) := by
  have hcont : Continuous fun s => c s 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp h.contDiff.continuous
  refine ⟨strictAntiOn_of_deriv_neg (convex_Iic _) hcont.continuousOn fun s hs => ?_,
    strictMonoOn_of_deriv_pos (convex_Ici _) hcont.continuousOn fun s hs => ?_⟩
  · rw [interior_Iic] at hs
    exact h.down s hs.le
  · rw [interior_Ici] at hs
    exact h.up s hs.le

/-- The horizontal coordinate is strictly between `-1` and `1` on the open interval. -/
theorem mem_Ioo (h : IsArcProfile c) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    c s 0 ∈ Ioo (-1 : ℝ) 1 := by
  have hcont : Continuous fun s => c s 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp h.contDiff.continuous
  have hmono : StrictMonoOn (fun s => c s 0) (Icc (-1) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn fun s hs => by
      rw [interior_Icc] at hs
      exact h.deriv_pos s hs
  constructor
  · simpa [h.left (-1) le_rfl] using hmono ⟨le_rfl, by norm_num⟩ (Ioo_subset_Icc_self hs) hs.1
  · simpa [h.right 1 le_rfl] using hmono (Ioo_subset_Icc_self hs) ⟨by norm_num, le_rfl⟩ hs.2

/-- A profile is injective. -/
theorem injective (h : IsArcProfile c) : Injective c := by
  have hmono : StrictMonoOn (fun s => c s 0) (Icc (-1) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
        h.contDiff.continuous).continuousOn fun s hs => by
      rw [interior_Icc] at hs
      exact h.deriv_pos s hs
  intro a b e
  have e0 : c a 0 = c b 0 := by rw [e]
  have e2 : c a 2 = c b 2 := by rw [e]
  rcases le_or_gt a (-1) with ha | ha <;> rcases le_or_gt b (-1) with hb | hb
  · exact h.strictMonoOn_height.1.injOn ha hb e2
  · rw [h.left a ha] at e0
    rcases lt_or_ge b 1 with hb' | hb'
    · linarith [(h.mem_Ioo ⟨hb, hb'⟩).1]
    · linarith [h.right b hb']
  · rw [h.left b hb] at e0
    rcases lt_or_ge a 1 with ha' | ha'
    · linarith [(h.mem_Ioo ⟨ha, ha'⟩).1]
    · linarith [h.right a ha']
  · rcases lt_or_ge a 1 with ha' | ha' <;> rcases lt_or_ge b 1 with hb' | hb'
    · exact hmono.injOn ⟨ha.le, ha'.le⟩ ⟨hb.le, hb'.le⟩ e0
    · rw [h.right b hb'] at e0
      linarith [(h.mem_Ioo ⟨ha, ha'⟩).2]
    · rw [h.right a ha'] at e0
      linarith [(h.mem_Ioo ⟨hb, hb'⟩).2]
    · exact h.strictMonoOn_height.2.injOn ha' hb' e2

/-- Two profiles are carried one into the other, parameter by parameter, by a diffeomorphism of
space which is the identity off a compact subset of the open lower half space. -/
theorem exists_diffeomorph (h₀ : IsArcProfile c₀) (h₁ : IsArcProfile c₁) :
    ∃ Q : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      ∃ C : Set (EuclideanSpace ℝ (Fin 3)), IsCompact C ∧ (∀ q ∈ C, q 2 < 0) ∧
        (∀ q ∉ C, Q q = q) ∧ ∀ s ∈ Icc (-2 : ℝ) 2, Q (c₀ s) = c₁ s := by
  let γ : Unit → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun _ t s =>
    (1 - Real.smoothTransition t) • c₀ s + Real.smoothTransition t • c₁ s
  have hprof : ∀ t, IsArcProfile (γ () t) := fun t =>
    h₀.combo h₁ (Real.smoothTransition.nonneg t) (Real.smoothTransition.le_one t)
  have hc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => γ i p.1 p.2 := fun _ =>
    (((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
      (h₀.contDiff.comp contDiff_snd))).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).smul (h₁.contDiff.comp contDiff_snd))
  -- outside the compact middle nothing moves
  set A : Set (EuclideanSpace ℝ (Fin 3)) := (fun p : ℝ × ℝ => (1 - p.1) • c₀ p.2 + p.1 • c₁ p.2) ''
    (Icc (0 : ℝ) 1 ×ˢ Icc (-(3 / 2) : ℝ) (3 / 2))
  have hA : IsCompact A := (isCompact_Icc.prod isCompact_Icc).image
    (((continuous_const.sub continuous_fst).smul (h₀.contDiff.continuous.comp continuous_snd)).add
      (continuous_fst.smul (h₁.contDiff.continuous.comp continuous_snd)))
  have hAlow : A ⊆ {q | q 2 < 0} := by
    rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    exact (h₀.combo h₁ ht.1 ht.2).below s (abs_le.2 hs)
  have hfix : ∀ t t' s, 3 / 2 ≤ |s| → γ () t s = γ () t' s := fun t t' s hs => by
    have hco : ∀ l, c₀ s l = c₁ s l := fun l => by
      fin_cases l
      · rcases le_abs.1 hs with h | h
        · exact (h₀.right s (by linarith)).trans (h₁.right s (by linarith)).symm
        · exact (h₀.left s (by linarith)).trans (h₁.left s (by linarith)).symm
      · exact (h₀.planar s).trans (h₁.planar s).symm
      · exact (h₀.ends s hs).trans (h₁.ends s hs).symm
    simp only [γ, show c₀ s = c₁ s from PiLp.ext hco, ← add_smul, sub_add_cancel]
  obtain ⟨C, hC, hAC, hClow⟩ := exists_compact_between hA
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const) hAlow
  obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3)
    (isOpen_interior (s := C)).isClosed_compl hA.isClosed
    (disjoint_left.2 fun y hy hyA => hy (hAC hyA)) (n := (⊤ : ℕ∞))
  -- ends of the motion reachable by diffeomorphisms supported in `C`
  let Rel : ℝ → ℝ → Prop := fun t t' => ∃ Q : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
    (∀ q ∉ C, Q q = q) ∧ ∀ s ∈ Icc (-2 : ℝ) 2, Q (γ () t s) = γ () t' s
  have hsymm : ∀ {t t'}, Rel t t' → Rel t' t := by
    rintro t t' ⟨Q, hQ, hQc⟩
    refine ⟨Q.symm, fun q hq => ?_, fun s hs => ?_⟩
    · conv_lhs => rw [← hQ q hq]
      exact Q.symm_apply_apply q
    · rw [← hQc s hs]
      exact Q.symm_apply_apply _
  have htrans : ∀ {t t' t''}, Rel t t' → Rel t' t'' → Rel t t'' := by
    rintro t t' t'' ⟨Q, hQ, hQc⟩ ⟨Q', hQ', hQc'⟩
    refine ⟨Q.trans Q', fun q hq => ?_, fun s hs => ?_⟩
    · show Q' (Q q) = q
      rw [hQ q hq, hQ' q hq]
    · show Q' (Q (γ () t s)) = _
      rw [hQc s hs, hQc' s hs]
  have hlocal : ∀ t₀, ∃ δ > 0, ∀ t, |t - t₀| < δ → Rel t₀ t := by
    intro t₀
    obtain ⟨g, hg, hg0, -, hgc, R, hR⟩ := IsotopyExtension.exists_displacement_field
      (univ : Set (EuclideanSpace ℝ (Fin 3))) (fun _ : Unit => Icc (-2 : ℝ) 2) γ t₀ hc
      ((isCompact_iUnion fun _ => isCompact_Icc.image (hprof t₀).contDiff.continuous))
      (fun _ t₁ ht₁ ε hε => by
        have hK : IsCompact (γ () t₀ '' (Icc (-2 : ℝ) 2 \ Metric.ball t₁ ε)) :=
          (isCompact_Icc.diff Metric.isOpen_ball).image (hprof t₀).contDiff.continuous
        refine ⟨_, hK.isClosed.isOpen_compl.mem_nhds ?_, fun _ t' ht' hU => ⟨t', ?_, fun _ => rfl⟩⟩
        · rintro ⟨t', ht', e⟩
          exact ht'.2 ((hprof t₀).injective e ▸ Metric.mem_ball_self hε)
        · by_contra hne
          exact hU ⟨t', ⟨ht', fun hb => hne (by rwa [Metric.mem_ball, Real.dist_eq] at hb)⟩, rfl⟩)
      fun _ t₁ _ => .inl ⟨(hprof t₀).deriv_ne_zero t₁, by simp⟩
    set g' : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p => ρ p.2 • g p
    have hg' : ContDiff ℝ ∞ g' := (ρ.contMDiff.contDiff.comp contDiff_snd).smul hg
    obtain ⟨δ, hδ, hsmall⟩ := IsotopyExtension.exists_forall_nnnorm_fderiv_le hg'
      (s₀ := t₀) (fun x => by simp [g', hg0]) (R := R) (fun t x hx => by simp [g', hR t x hx])
      (η := 1 / 2) (by norm_num)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have hgt : ContDiff ℝ ∞ fun y => g' (t, y) := hg'.comp (contDiff_const.prodMk contDiff_id)
    obtain ⟨G, hG, hl, hr⟩ := IsotopyExtension.exists_contDiff_inverse_id_add (n := ∞) (by simp)
      hgt (c := 1 / 2) (by norm_num) (hsmall t ht)
    refine ⟨
      { toFun := fun x => x + g' (t, x)
        invFun := G
        left_inv := hl
        right_inv := hr
        contMDiff_toFun := (contDiff_id.add hgt).contMDiff
        contMDiff_invFun := hG.contMDiff }, fun q hq => ?_, fun s hs => ?_⟩
    · show q + g' (t, q) = q
      have : ρ q = 0 := hρ0 fun h => hq (interior_subset h)
      simp [g', this]
    · show γ () t₀ s + g' (t, γ () t₀ s) = γ () t s
      simp only [g', hgc t () s hs]
      rcases le_or_gt |s| (3 / 2) with hs' | hs'
      · have : ρ (γ () t₀ s) = 1 := hρ1 ⟨(Real.smoothTransition t₀, s),
          ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, abs_le.1 hs'⟩, rfl⟩
        simp [this]
      · simp [hfix t t₀ s hs'.le]
  have huniv : {t | Rel 0 t} = univ := by
    refine IsClopen.eq_univ ⟨isOpen_compl_iff.1 (Metric.isOpen_iff.2 fun t ht => ?_),
      Metric.isOpen_iff.2 fun t ht => ?_⟩ ⟨0, Diffeomorph.refl _ _ _, fun _ _ => rfl, fun _ _ => rfl⟩
    · obtain ⟨δ, hδ, hloc⟩ := hlocal t
      exact ⟨δ, hδ, fun t' ht' h => ht (htrans h (hsymm (hloc t'
        (by rwa [Metric.mem_ball, Real.dist_eq] at ht'))))⟩
    · obtain ⟨δ, hδ, hloc⟩ := hlocal t
      exact ⟨δ, hδ, fun t' ht' => htrans ht (hloc t'
        (by rwa [Metric.mem_ball, Real.dist_eq] at ht'))⟩
  obtain ⟨Q, hQ, hQc⟩ : Rel 0 1 := huniv.symm.le (mem_univ _)
  refine ⟨Q, C, hC, hClow, hQ, fun s hs => ?_⟩
  simpa [γ] using hQc s hs

end IsArcProfile

end FloerAnalysis.MOV

end
