/-
Paths next to a simple piece of a plane curve do not meet it.
-/
import Canon.FoamCategories.Ball.Proofs.Insertions.Turn
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Compactness.Compact

/-!
# Offsets of curves

A family of paths that leaves a simple piece of a plane curve with a velocity across it does not
meet the piece at small parameters other than zero.  So a point just beside a crossing on a piece
that runs out to a rim is joined in the disc, beside the piece and without meeting it, to a point
of the rim just beside its end.

## Main results

* `Canon.eventually_notMem_image_offset`.
* `Canon.eventually_joinedIn_offset`: **the path beside a piece.**
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon

/-- **Offsets miss their curve.**  If the paths `x ↦ F (ε, x)` lie at `ε = 0` over a piece of `γ`
without double points and leave it across, they miss the piece for small `ε ≠ 0`. -/
theorem eventually_notMem_image_offset {F : ℝ × ℝ → ℝ × ℝ} {g : ℝ → ℝ} {γ : ℝ → ℝ × ℝ}
    (hF : ContDiff ℝ ∞ F) (hγ : ContDiff ℝ ∞ γ) (hg : Continuous g) {I J : Set ℝ}
    (hI : IsCompact I) (hJ : IsCompact J) (hgJ : MapsTo g I J) (hinj : InjOn γ J)
    (h0 : ∀ x ∈ I, F (0, x) = γ (g x))
    (hcross : ∀ x ∈ I, Link.planeCross (deriv γ (g x)) (deriv (fun e => F (e, x)) 0) ≠ 0) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ε ≠ 0 → ∀ x ∈ I, F (ε, x) ∉ γ '' J := by
  have key : ∀ q ∈ I ×ˢ J, ∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 (0, q),
      z.2 ∈ I ×ˢ J → F (z.1, z.2.1) = γ z.2.2 → z.1 = 0 := by
    rintro ⟨x₀, u₀⟩ ⟨hx₀, hu₀⟩
    by_cases he : F (0, x₀) = γ u₀
    · obtain rfl : u₀ = g x₀ := hinj hu₀ (hgJ hx₀) (he.symm.trans (h0 x₀ hx₀))
      set Ψ : ℝ × (ℝ × ℝ) → (ℝ × ℝ) × ℝ := fun z => (F (z.1, z.2.1) - γ z.2.2, z.2.1) with hΨ
      have hΨs : ContDiff ℝ ∞ Ψ :=
        ((hF.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).sub
          (hγ.comp (contDiff_snd.comp contDiff_snd))).prodMk (contDiff_fst.comp contDiff_snd)
      have hd := (hΨs.differentiable (by simp) (0, (x₀, g x₀))).hasFDerivAt
      set D := fderiv ℝ Ψ (0, (x₀, g x₀))
      have hx : ∀ v, (D v).2 = v.2.1 := fun v => by
        have h₂ : HasFDerivAt (fun z : ℝ × (ℝ × ℝ) => (Ψ z).2)
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
            (0, (x₀, g x₀)) :=
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
        exact congrArg (· v) (hd.snd.unique h₂)
      have he₁ : (D (1, (0, 0))).1 = deriv (fun e => F (e, x₀)) 0 := by
        have h₁ := hd.fst.comp_hasDerivAt (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (x₀, g x₀)))
        have h₂ : HasDerivAt (fun e => F (e, x₀) - γ (g x₀))
            (deriv (fun e => F (e, x₀)) 0) 0 :=
          (((hF.comp (contDiff_id.prodMk contDiff_const)).differentiable
            (by simp) 0).hasDerivAt).sub_const _
        exact h₁.unique h₂
      have he₂ : (D (0, (0, 1))).1 = - deriv γ (g x₀) := by
        have h₁ := hd.fst.comp_hasDerivAt (g x₀)
          ((hasDerivAt_const (g x₀) (0 : ℝ)).prodMk
            ((hasDerivAt_const (g x₀) x₀).prodMk (hasDerivAt_id (g x₀))))
        have h₂ : HasDerivAt (fun u => F (0, x₀) - γ u) (- deriv γ (g x₀)) (g x₀) :=
          ((hγ.differentiable (by simp) _).hasDerivAt).const_sub _
        exact h₁.unique h₂
      have hker : Injective D := by
        refine (injective_iff_map_eq_zero D.toLinearMap).2 fun v hv => ?_
        change D v = 0 at hv
        obtain ⟨e, x, u⟩ := v
        obtain rfl : x = 0 := ((hx (e, x, u)).symm.trans (congrArg Prod.snd hv))
        have hv' : e • deriv (fun e => F (e, x₀)) 0 - u • deriv γ (g x₀) = 0 := by
          have e' : ((e, 0, u) : ℝ × (ℝ × ℝ)) = e • (1, (0, 0)) + u • (0, (0, 1)) := by simp
          have := congrArg Prod.fst hv
          rw [e', map_add, map_smul, map_smul, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, he₁,
            he₂, smul_neg, ← sub_eq_add_neg] at this
          exact this
        have hc := hcross x₀ hx₀
        set A := deriv γ (g x₀)
        set B := deriv (fun e => F (e, x₀)) 0
        have h1 := congrArg Prod.fst hv'
        have h2 := congrArg Prod.snd hv'
        simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, Prod.fst_zero, Prod.snd_sub,
          Prod.smul_snd, Prod.snd_zero] at h1 h2
        have e0 : e = 0 := (mul_eq_zero.1 (show e * Link.planeCross A B = 0 by
          unfold Link.planeCross; linear_combination A.1 * h2 - A.2 * h1)).resolve_right hc
        subst e0
        have u0 : u = 0 := (mul_eq_zero.1 (show u * Link.planeCross A B = 0 by
          unfold Link.planeCross; linear_combination B.1 * h2 - B.2 * h1)).resolve_right hc
        subst u0
        rfl
      let E : (ℝ × (ℝ × ℝ)) ≃L[ℝ] (ℝ × ℝ) × ℝ :=
        (LinearMap.linearEquivOfInjective D.toLinearMap hker (by simp)).toContinuousLinearEquiv
      have hE : HasStrictFDerivAt Ψ (E : ℝ × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ) (0, (x₀, g x₀)) := by
        rw [show (E : ℝ × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ) = D from
          ContinuousLinearMap.ext fun v => rfl]
        exact hΨs.contDiffAt.hasStrictFDerivAt' hd (by simp)
      set Φ := hE.toOpenPartialHomeomorph Ψ
      have hsrc : Φ.source ∈ 𝓝 ((0 : ℝ), (x₀, g x₀)) :=
        Φ.open_source.mem_nhds hE.mem_toOpenPartialHomeomorph_source
      have hc : Continuous fun z : ℝ × (ℝ × ℝ) => ((0 : ℝ), (z.2.1, g z.2.1)) :=
        continuous_const.prodMk ((continuous_fst.comp continuous_snd).prodMk
          (hg.comp (continuous_fst.comp continuous_snd)))
      filter_upwards [hsrc, hc.continuousAt.preimage_mem_nhds hsrc] with z hz hz' hzI hzF
      refine congrArg Prod.fst (Φ.injOn hz hz' ?_)
      show Ψ z = Ψ (0, (z.2.1, g z.2.1))
      simp [hΨ, hzF, h0 z.2.1 hzI.1]
    · have hc : Continuous fun z : ℝ × (ℝ × ℝ) => (F (z.1, z.2.1), γ z.2.2) :=
        (hF.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (hγ.continuous.comp (continuous_snd.comp continuous_snd))
      filter_upwards [hc.continuousAt.preimage_mem_nhds
        (isClosed_diagonal.isOpen_compl.mem_nhds (x := (F (0, x₀), γ u₀)) he)] with z hz _ hzF
      exact absurd hzF hz
  filter_upwards [(hI.prod hJ).eventually_forall_of_forall_eventually
    (P := fun e q => q ∈ I ×ˢ J → F (e, q.1) = γ q.2 → e = 0) key] with ε hε hne x hx hmem
  obtain ⟨u, hu, heq⟩ := hmem
  exact hne (hε (x, u) ⟨hx, hu⟩ ⟨hx, hu⟩ heq.symm)

/-- The velocity of a turn and a shift together. -/
private theorem hasDerivAt_turnAbout_shift (c p v : ℝ × ℝ) (k : ℝ) :
    HasDerivAt (fun e : ℝ => turnAbout c (k * e) (p + e • v))
      (k • (-(p.2 - c.2), p.1 - c.1) + v) 0 := by
  have h₁ : HasDerivAt (fun e : ℝ => p + e • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h₂ : HasDerivAt (fun e : ℝ => k * e) k 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul k
  refine (hasDerivAt_turnAbout h₂ h₁).congr_deriv ?_
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, zero_smul, add_zero]
  ext <;> simp <;> ring

/-- **The path beside a piece.**  The curve `α` crosses `γ` at `γ q`, and from there on `γ` runs
within the disc, in the end outwards, to the rim at `s₁`, without double points and away from
`K`.  For small positive `ε` a point of `α` just on one side is then joined in the disc, meeting
neither, to a point of the rim just on that side of the end. -/
theorem eventually_joinedIn_offset {c : ℝ × ℝ} {r₁ : ℝ} {γ α : ℝ → ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hα : ContDiff ℝ ∞ α) {J : Set ℝ} (hJ : IsCompact J)
    (hinj : InjOn γ J) {K : Set (ℝ × ℝ)} (hK : IsClosed K) {q d x₀ t₀ k φ : ℝ}
    (hx₀ : x₀ ∈ Ico (0 : ℝ) 1) (hsub : ∀ x ∈ Icc (0 : ℝ) 1, q + x * d ∈ J)
    (hKγ : ∀ x ∈ Icc (0 : ℝ) 1, γ (q + x * d) ∉ K)
    (hin : ∀ x ∈ Ico (0 : ℝ) 1, γ (q + x * d) ∈ openRoundDisc c r₁)
    (hend : γ (q + d) = circlePlanePoint c r₁ φ)
    (hout : ∀ x ∈ Icc x₀ 1, 0 < d * (((γ (q + x * d)).1 - c.1) * (deriv γ (q + x * d)).1 +
      ((γ (q + x * d)).2 - c.2) * (deriv γ (q + x * d)).2))
    (himm : ∀ x ∈ Icc (0 : ℝ) x₀, deriv γ (q + x * d) ≠ 0)
    (hmeet : α t₀ = γ q) (hcross : k * Link.planeCross (deriv γ q) (deriv α t₀) ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), JoinedIn (roundDisc c r₁ \ (γ '' J ∪ K))
      (circlePlanePoint c r₁ (φ + k * Link.planeCross (deriv γ q) (deriv α t₀) * d * ε))
      (α (t₀ + k * ε)) := by
  set κ := k * Link.planeCross (deriv γ q) (deriv α t₀) with hκ
  set xm := (1 + x₀) / 2 with hxm
  have hxm₀ : x₀ < xm := by linarith [hx₀.2]
  have hxm₁ : xm < 1 := by linarith [hx₀.2]
  set w := fun x : ℝ => Real.smoothTransition ((xm - x) / (xm - x₀)) with hw
  have hw₁ : ∀ x, x ≤ x₀ → w x = 1 := fun x hx => Real.smoothTransition.one_of_one_le
    (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hw₀ : ∀ x, xm ≤ x → w x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hws : ContDiff ℝ ∞ w := Real.smoothTransition.contDiff.comp (by fun_prop)
  set g := fun x : ℝ => q + x * d with hg
  have hgs : ContDiff ℝ ∞ g := by fun_prop
  set rot := fun v : ℝ × ℝ => (-v.2, v.1) with hrot
  have hdγ : ContDiff ℝ ∞ fun x => deriv γ (g x) :=
    (contDiff_infty_iff_deriv.1 hγ).2.comp hgs
  set F : ℝ × ℝ → ℝ × ℝ := fun z => turnAbout c (κ * d * (1 - w z.2) * z.1)
    (γ (g z.2) + z.1 • ((κ * w z.2) • rot (deriv γ (g z.2)))) with hF
  have hFs : ContDiff ℝ ∞ F := by
    refine (contDiff_turnAbout c).comp (((contDiff_const.mul (contDiff_const.sub
      (hws.comp contDiff_snd))).mul contDiff_fst).prodMk ((hγ.comp (hgs.comp contDiff_snd)).add
        (contDiff_fst.smul ((contDiff_const.mul (hws.comp contDiff_snd)).smul
          (((hdγ.comp contDiff_snd).snd.neg).prodMk (hdγ.comp contDiff_snd).fst)))))
  have hF0 : ∀ x, F (0, x) = γ (g x) := fun x => by simp [hF]
  set H : ℝ × ℝ → ℝ × ℝ := fun z => (1 - z.2) • F (z.1, 0) + z.2 • α (t₀ + k * z.1) with hH
  have hHs : ContDiff ℝ ∞ H :=
    ((contDiff_const.sub contDiff_snd).smul
      (hFs.comp (contDiff_fst.prodMk contDiff_const))).add
      (contDiff_snd.smul (hα.comp (contDiff_const.add (contDiff_const.mul contDiff_fst))))
  have hH0 : ∀ x, H (0, x) = γ q := fun x => by
    simp [hH, hF0, hg, hmeet, ← add_smul]
  have hv : ∀ x, HasDerivAt (fun e => F (e, x)) ((κ * d * (1 - w x)) •
      rot (γ (g x) - c) + (κ * w x) • rot (deriv γ (g x))) 0 := fun x => by
    have := hasDerivAt_turnAbout_shift c (γ (g x)) ((κ * w x) • rot (deriv γ (g x)))
      (κ * d * (1 - w x))
    simp only [hrot, Prod.fst_sub, Prod.snd_sub] at this ⊢
    exact this
  have hpos : ∀ v : ℝ × ℝ, v ≠ 0 → 0 < v.1 ^ 2 + v.2 ^ 2 := fun v hv0 => by
    rcases eq_or_ne v.1 0 with e | e
    · have : v.2 ≠ 0 := fun h => hv0 (Prod.ext e h)
      positivity
    · positivity
  have hκ0 : κ ≠ 0 := hcross
  have hFcross : ∀ x ∈ Icc (0 : ℝ) 1,
      Link.planeCross (deriv γ (g x)) (deriv (fun e => F (e, x)) 0) ≠ 0 := by
    intro x hx
    have hv0 : deriv γ (g x) ≠ 0 := by
      rcases le_or_gt x₀ x with hle | hlt
      · intro h0
        have := hout x ⟨hle, hx.2⟩
        simp only [hg] at h0
        simp [h0] at this
      · exact himm x ⟨hx.1, hlt.le⟩
    rw [(hv x).deriv]
    have e : Link.planeCross (deriv γ (g x)) ((κ * d * (1 - w x)) • rot (γ (g x) - c) +
        (κ * w x) • rot (deriv γ (g x))) = κ * ((1 - w x) * (d *
          (((γ (g x)).1 - c.1) * (deriv γ (g x)).1 + ((γ (g x)).2 - c.2) * (deriv γ (g x)).2)) +
          w x * ((deriv γ (g x)).1 ^ 2 + (deriv γ (g x)).2 ^ 2)) := by
      simp [Link.planeCross, hrot]
      ring
    rw [e]
    refine mul_ne_zero hκ0 (ne_of_gt ?_)
    rcases le_or_gt x₀ x with hle | hlt
    · rcases (Real.smoothTransition.nonneg ((xm - x) / (xm - x₀))).eq_or_lt with h0 | h0
      · simp only [hw, ← h0, zero_mul, sub_zero, one_mul, add_zero]
        exact hout x ⟨hle, hx.2⟩
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))
          (hout x ⟨hle, hx.2⟩).le) (mul_pos h0 (hpos _ hv0))
    · rw [hw₁ x hlt.le]
      simpa using hpos _ hv0
  have hHcross : ∀ x ∈ Icc (0 : ℝ) 1,
      Link.planeCross (deriv γ q) (deriv (fun e => H (e, x)) 0) ≠ 0 := by
    intro x hx
    have ha : HasDerivAt (fun e => α (t₀ + k * e)) (k • deriv α t₀) 0 := by
      have h₁ : HasDerivAt (fun e : ℝ => t₀ + k * e) k 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul k).const_add t₀
      exact HasDerivAt.scomp (x := (0 : ℝ))
        (by simpa using ((hα.differentiable (by simp)) t₀).hasDerivAt) h₁
    have h := ((hv 0).const_smul (1 - x)).add (ha.const_smul x)
    rw [show deriv (fun e => H (e, x)) 0 = _ from h.deriv, hw₁ 0 hx₀.1]
    have e : Link.planeCross (deriv γ q) ((1 - x) • ((κ * d * (1 - 1)) • rot (γ (g 0) - c) +
        (κ * 1) • rot (deriv γ (g 0))) + x • k • deriv α t₀) =
        κ * ((1 - x) * ((deriv γ q).1 ^ 2 + (deriv γ q).2 ^ 2) + x) := by
      simp [Link.planeCross, hrot, hg, hκ]
      ring
    rw [e]
    refine mul_ne_zero hκ0 (ne_of_gt ?_)
    have hv0 : deriv γ q ≠ 0 := fun h0 => hcross (by simp [hκ, Link.planeCross, h0])
    rcases hx.2.eq_or_lt with rfl | h1
    · simp
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hpos _ hv0)) hx.1
  have hJF := eventually_notMem_image_offset hFs hγ hgs.continuous isCompact_Icc hJ hsub
    hinj (fun x _ => hF0 x) hFcross
  have hJH := eventually_notMem_image_offset hHs hγ continuous_const isCompact_Icc hJ
    (g := fun _ => q) (fun x _ => by simpa using hsub 0 ⟨le_rfl, zero_le_one⟩) hinj
    (fun x _ => hH0 x) hHcross
  have hclose : ∀ (P : ℝ × ℝ → ℝ × ℝ), Continuous P → ∀ (U : Set (ℝ × ℝ)), IsOpen U →
      ∀ I : Set ℝ, IsCompact I → (∀ x ∈ I, P (0, x) ∈ U) →
        ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ I, P (ε, x) ∈ U := fun P hP U hU I hI h =>
    hI.eventually_forall_of_forall_eventually (P := fun e x => P (e, x) ∈ U) fun x hx =>
      hP.continuousAt.preimage_mem_nhds (hU.mem_nhds (h x hx))
  have hq0 : γ q ∈ openRoundDisc c r₁ := by simpa using hin 0 ⟨le_rfl, zero_lt_one⟩
  have hqK : γ q ∉ K := by simpa using hKγ 0 ⟨le_rfl, zero_le_one⟩
  filter_upwards [nhdsWithin_le_nhds hJF, nhdsWithin_le_nhds hJH,
    nhdsWithin_le_nhds (hclose F hFs.continuous Kᶜ hK.isOpen_compl _ isCompact_Icc
      fun x hx => by rw [hF0]; exact hKγ x hx),
    nhdsWithin_le_nhds (hclose H hHs.continuous Kᶜ hK.isOpen_compl _ isCompact_Icc
      fun x _ => by rw [hH0]; exact hqK),
    nhdsWithin_le_nhds (hclose F hFs.continuous _ (isOpen_openRoundDisc c r₁) (Icc 0 xm)
      isCompact_Icc fun x hx => by rw [hF0]; exact hin x ⟨hx.1, hx.2.trans_lt hxm₁⟩),
    nhdsWithin_le_nhds (hclose H hHs.continuous _ (isOpen_openRoundDisc c r₁) _ isCompact_Icc
      fun x _ => by rw [hH0]; exact hq0),
    self_mem_nhdsWithin] with ε hFJ hHJ hFK hHK hFd hHd hε
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have hFdisc : ∀ x ∈ Icc (0 : ℝ) 1, F (ε, x) ∈ roundDisc c r₁ := fun x hx => by
    rcases le_or_gt xm x with hle | hlt
    · show _ ≤ r₁ ^ 2
      simp only [hF, hw₀ x hle, mul_zero, zero_smul, smul_zero, add_zero]
      rw [sqDist_turnAbout]
      rcases hx.2.eq_or_lt with rfl | h1
      · exact le_of_eq (by simp only [hg, one_mul, hend]; exact sqDist_circlePlanePoint _ _ _)
      · exact le_of_lt (hin x ⟨hx.1, h1⟩)
    · exact le_of_lt (α := ℝ) (hFd x ⟨hx.1, hlt.le⟩)
  have h₁ : JoinedIn (roundDisc c r₁ \ (γ '' J ∪ K)) (F (ε, 0)) (F (ε, 1)) :=
    JoinedIn.ofLine (hFs.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      rfl rfl (image_subset_iff.2 fun x hx => ⟨hFdisc x hx, fun h => h.elim (hFJ hε0 x hx)
        (hFK x hx)⟩)
  have h₂ : JoinedIn (roundDisc c r₁ \ (γ '' J ∪ K)) (H (ε, 0)) (H (ε, 1)) :=
    JoinedIn.ofLine (hHs.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      rfl rfl (image_subset_iff.2 fun x hx => ⟨le_of_lt (α := ℝ) (hHd x hx),
        fun h => h.elim (hHJ hε0 x hx) (hHK x hx)⟩)
  have eF : F (ε, 1) = circlePlanePoint c r₁ (φ + κ * d * ε) := by
    simp only [hF, hw₀ 1 hxm₁.le, mul_zero, zero_smul, smul_zero, add_zero, sub_zero, mul_one]
    rw [show g 1 = q + d by simp [hg], hend, turnAbout_circlePlanePoint]
  rw [show H (ε, 0) = F (ε, 0) by simp [hH], show H (ε, 1) = α (t₀ + k * ε) by simp [hH]] at h₂
  rw [eF] at h₁
  exact h₁.symm.trans h₂

end Canon

end
