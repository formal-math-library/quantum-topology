/-
Motions of tracked points with vectors that are carried by diffeomorphisms of space.
-/
import Canon.Lemmas.IsotopyExtension.Ambient
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Motions carried by diffeomorphisms

A motion of tracked points, each with a vector, in a finite-dimensional space is carried by a
compactly supported diffeomorphism that preserves orientation as soon as it is carried locally:
near every point and time some smooth displacement of space moves the tracked points there and
their vectors.  Framed curves, and squares moving with a chart around them, are of this kind, each
near one of their points given by a moving chart.

Route: displacements glued by bump functions, which keep affine conditions on values and on
derivatives along given vectors; short steps are perturbations of the identity; the unit interval
is connected.  No flows are used.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_motion`: the diffeomorphism of a motion.
* `FieldTheoryResults.Orbifold.Rigidity.exists_displacement_of_chart`: a moving chart moves what it shows.
-/

open Set Filter Metric Function
open scoped Topology ContDiff Manifold NNReal

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A bump times a map that is smooth on a neighbourhood of its support is smooth. -/
theorem contDiff_smul_of_tsupport {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {b : F → ℝ} {g : F → G} {V : Set F}
    (hV : IsOpen V) (hb : ContDiff ℝ ∞ b) (hsupp : tsupport b ⊆ V) (hg : ContDiffOn ℝ ∞ g V) :
    ContDiff ℝ ∞ fun x => b x • g x := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ V
  · exact hb.contDiffAt.smul (hg.contDiffAt (hV.mem_nhds hx))
  · refine (contDiffAt_const (c := (0 : G))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hsupp h)] with y hy
    simp [hy]

omit [FiniteDimensional ℝ E] in
/-- The derivative along a vector of a combination of two maps with one value at the point and
one derivative along the vector. -/
theorem fderiv_combo_apply {f f' : E → E} {b : E → ℝ} {x v d w : E} (hb : DifferentiableAt ℝ b x)
    (hf : DifferentiableAt ℝ f x) (hf' : DifferentiableAt ℝ f' x) (h : f x = d) (h' : f' x = d)
    (hv : fderiv ℝ f x v = w) (hv' : fderiv ℝ f' x v = w) :
    fderiv ℝ (fun y => b y • f y + (1 - b y) • f' y) x v = w := by
  have e := ((hb.hasFDerivAt.smul hf.hasFDerivAt).add
    ((hb.hasFDerivAt.const_sub 1).smul hf'.hasFDerivAt)).fderiv
  change fderiv ℝ (fun y => b y • f y + (1 - b y) • f' y) x = _ at e
  rw [e]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, neg_apply, h, h', hv, hv']
  rw [sub_smul, one_smul, neg_smul]
  abel

variable {P : Type*}

/-- Two displacements with prescribed values and derivatives, one near a closed ball in
coordinates and one at a set, are glued to one at both. -/
theorem exists_displacement_glue (pos vec : ℝ → P → E) (I : Set ℝ) (s₀ : ℝ) {x : E}
    (b : ContDiffBump (toEuclidean x)) {V A : Set E} (hV : IsOpen V)
    (hbV : toEuclidean ⁻¹' closedBall (toEuclidean x) b.rOut ⊆ V) {G g : ℝ × E → E}
    (hG : ContDiffOn ℝ ∞ G (univ ×ˢ V)) (hG0 : ∀ y ∈ V, G (s₀, y) = 0)
    (hGj : ∀ s ∈ I, ∀ p, pos s₀ p ∈ V → G (s, pos s₀ p) = pos s p - pos s₀ p ∧
      fderiv ℝ (fun y => G (s, y)) (pos s₀ p) (vec s₀ p) = vec s p - vec s₀ p)
    (hg : ContDiff ℝ ∞ g) (hg0 : ∀ y, g (s₀, y) = 0)
    (hgj : ∀ s ∈ I, ∀ p, pos s₀ p ∈ A → g (s, pos s₀ p) = pos s p - pos s₀ p ∧
      fderiv ℝ (fun y => g (s, y)) (pos s₀ p) (vec s₀ p) = vec s p - vec s₀ p) :
    ∃ h : ℝ × E → E, ContDiff ℝ ∞ h ∧ (∀ y, h (s₀, y) = 0) ∧
      ∀ s ∈ I, ∀ p, pos s₀ p ∈ toEuclidean ⁻¹' ball (toEuclidean x) b.rIn ∪ A →
        h (s, pos s₀ p) = pos s p - pos s₀ p ∧
        fderiv ℝ (fun y => h (s, y)) (pos s₀ p) (vec s₀ p) = vec s p - vec s₀ p := by
  set β : E → ℝ := fun y => b (toEuclidean y)
  have hβ : ContDiff ℝ ∞ β := b.contDiff.comp (toEuclidean (E := E)).contDiff
  have hts : tsupport β ⊆ toEuclidean ⁻¹' closedBall (toEuclidean x) b.rOut :=
    (tsupport_comp_subset_preimage b (toEuclidean (E := E)).continuous).trans_eq
      (by rw [b.tsupport_eq])
  have hts2 : tsupport (fun z : ℝ × E => β z.2) ⊆ univ ×ˢ V := fun z hz =>
    ⟨mem_univ _, hbV (hts (tsupport_comp_subset_preimage β continuous_snd hz))⟩
  refine ⟨fun z => β z.2 • G z + (1 - β z.2) • g z,
    (contDiff_smul_of_tsupport (isOpen_univ.prod hV) (hβ.comp contDiff_snd) hts2 hG).add
      ((contDiff_const.sub (hβ.comp contDiff_snd)).smul hg), fun y => ?_, fun s hs p hp => ?_⟩
  · by_cases hy : y ∈ V
    · simp [hg0 y, hG0 y hy]
    · have h0 : β y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hbV (hts h))
      simp [h0, hg0 y]
  · set q := pos s₀ p
    by_cases hin : toEuclidean q ∈ ball (toEuclidean x) b.rIn
    · have he : (fun y => β y • G (s, y) + (1 - β y) • g (s, y)) =ᶠ[𝓝 q] fun y => G (s, y) := by
        filter_upwards [(isOpen_ball.preimage (toEuclidean (E := E)).continuous).mem_nhds hin]
          with y hy
        simp [β, b.one_of_mem_closedBall (ball_subset_closedBall hy)]
      obtain ⟨h1, h2⟩ := hGj s hs p
        (hbV (closedBall_subset_closedBall b.rIn_lt_rOut.le (ball_subset_closedBall hin)))
      exact ⟨he.eq_of_nhds.trans h1, by rw [he.fderiv_eq]; exact h2⟩
    · obtain ⟨hv, hd⟩ := hgj s hs p (hp.resolve_left hin)
      by_cases hsup : q ∈ tsupport β
      · have hqV : q ∈ V := hbV (hts hsup)
        obtain ⟨h1, h2⟩ := hGj s hs p hqV
        refine ⟨?_, fderiv_combo_apply (hβ.differentiable (by simp) q)
          (((hG.contDiffAt ((isOpen_univ.prod hV).mem_nhds ⟨mem_univ s, hqV⟩)).comp q
            (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
          ((hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) q)
          h1 hv h2 hd⟩
        show β q • G (s, q) + (1 - β q) • g (s, q) = _
        rw [h1, hv, sub_smul, one_smul]
        abel
      · have he : (fun y => β y • G (s, y) + (1 - β y) • g (s, y)) =ᶠ[𝓝 q]
            fun y => g (s, y) := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hsup] with y hy
          simp [hy]
        exact ⟨he.eq_of_nhds.trans hv, by rw [he.fderiv_eq]; exact hd⟩

/-- Displacements with prescribed values and derivatives, given near every point of a compact set,
are glued to one at the whole set. -/
theorem exists_displacement (pos vec : ℝ → P → E) (I : Set ℝ) (s₀ : ℝ) {K : Set E}
    (hK : IsCompact K)
    (hloc : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∃ G : ℝ × E → E, ContDiffOn ℝ ∞ G (univ ×ˢ U) ∧
      (∀ y ∈ U, G (s₀, y) = 0) ∧ ∀ s ∈ I, ∀ p, pos s₀ p ∈ U →
        G (s, pos s₀ p) = pos s p - pos s₀ p ∧
        fderiv ℝ (fun y => G (s, y)) (pos s₀ p) (vec s₀ p) = vec s p - vec s₀ p) :
    ∃ g : ℝ × E → E, ContDiff ℝ ∞ g ∧ (∀ y, g (s₀, y) = 0) ∧
      ∀ s ∈ I, ∀ p, pos s₀ p ∈ K → g (s, pos s₀ p) = pos s p - pos s₀ p ∧
        fderiv ℝ (fun y => g (s, y)) (pos s₀ p) (vec s₀ p) = vec s p - vec s₀ p := by
  classical
  choose U hU G hG hG0 hGj using hloc
  have hb : ∀ x : K, ∃ b : ContDiffBump (toEuclidean (x : E)),
      toEuclidean ⁻¹' closedBall (toEuclidean (x : E)) b.rOut ⊆ interior (U x x.2) := by
    intro x
    have hn : toEuclidean.symm ⁻¹' interior (U x x.2) ∈ 𝓝 (toEuclidean (x : E)) := by
      refine (toEuclidean (E := E)).symm.continuous.continuousAt.preimage_mem_nhds ?_
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 (hU x x.2))
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hn
    exact ⟨⟨ε / 2, ε, by linarith, by linarith⟩, fun y hy => by simpa using hball hy⟩
  choose b hb using hb
  obtain ⟨σ, hσ⟩ := hK.elim_finite_subcover
    (fun x : K => toEuclidean ⁻¹' ball (toEuclidean (x : E)) (b x).rIn)
    (fun x => isOpen_ball.preimage (toEuclidean (E := E)).continuous)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (b _).rIn_pos⟩
  suffices key : ∀ τ : Finset K, ∃ g : ℝ × E → E, ContDiff ℝ ∞ g ∧ (∀ y, g (s₀, y) = 0) ∧
      ∀ s ∈ I, ∀ p, pos s₀ p ∈
          (⋃ x ∈ τ, toEuclidean ⁻¹' ball (toEuclidean (x : E)) (b x).rIn) →
        g (s, pos s₀ p) = pos s p - pos s₀ p ∧
        fderiv ℝ (fun y => g (s, y)) (pos s₀ p) (vec s₀ p) = vec s p - vec s₀ p by
    obtain ⟨g, hg, hg0, hgj⟩ := key σ
    exact ⟨g, hg, hg0, fun s hs p hp => hgj s hs p (hσ hp)⟩
  intro τ
  induction τ using Finset.induction with
  | empty => exact ⟨fun _ => 0, contDiff_const, fun _ => rfl, by simp⟩
  | insert x τ hxτ ih =>
    obtain ⟨g, hg, hg0, hgj⟩ := ih
    rw [Finset.set_biUnion_insert]
    exact exists_displacement_glue pos vec I s₀ (b x) isOpen_interior (hb x)
      ((hG x x.2).mono (prod_mono_right interior_subset))
      (fun y hy => hG0 x x.2 y (interior_subset hy))
      (fun s hs p hp => hGj x x.2 s hs p (interior_subset hp)) hg hg0 hgj

omit [FiniteDimensional ℝ E] in
/-- A small perturbation of the identity has positive Jacobian. -/
theorem det_one_add_pos {A : E →L[ℝ] E} (hA : ‖A‖ < 1) :
    0 < (ContinuousLinearMap.id ℝ E + A).det := by
  let f : ℝ → ℝ := fun s => (ContinuousLinearMap.id ℝ E + s • A).det
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, f s ≠ 0 := by
    intro s hs hz
    have hker := LinearMap.bot_lt_ker_of_det_eq_zero
      (f := ((ContinuousLinearMap.id ℝ E + s • A : E →L[ℝ] E) : E →ₗ[ℝ] E)) hz
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker.ne'
    have hval : v + s • A v = 0 := by simpa using hv
    have h1 : ‖v‖ = ‖s • A v‖ := by
      conv_lhs => rw [eq_neg_of_add_eq_zero_left hval, norm_neg]
    have h2 : ‖s • A v‖ ≤ ‖A‖ * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (A.le_opNorm v)
    have h3 : 0 < ‖v‖ := norm_pos_iff.2 hv0
    nlinarith
  have hc : Continuous f := ContinuousLinearMap.continuous_det.comp (by fun_prop)
  have h0 : f 0 = 1 := by simp [f, ContinuousLinearMap.det]
  have h1 : f 1 = (ContinuousLinearMap.id ℝ E + A).det := by simp [f]
  rw [← h1]
  by_contra hle
  obtain ⟨s, hs, hz⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show (0 : ℝ) ∈ Icc (f 1) (f 0) from ⟨not_lt.1 hle, h0 ▸ zero_le_one⟩)
  exact hne s hs hz

/-- **A motion is carried by a diffeomorphism.**  Tracked points with vectors move during the
unit interval, those outside a compact set `K₀` resting; near every point of the compact
neighbourhood `K` and every time a displacement of space moves them.  Then a diffeomorphism,
which is the identity outside `K` and has positive Jacobian, carries the first position to the
last. -/
theorem exists_motion (pos vec : ℝ → P → E) {K K₀ : Set E} (hK : IsCompact K)
    (hK₀ : IsCompact K₀) (hsub : K₀ ⊆ interior K)
    (hrest : ∀ p, (∀ s ∈ Icc (0 : ℝ) 1, pos s p ∈ K₀) ∨
      ∀ s ∈ Icc (0 : ℝ) 1, pos s p = pos 0 p ∧ vec s p = vec 0 p)
    (hloc : ∀ s₀ ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∃ G : ℝ × E → E,
      ContDiffOn ℝ ∞ G (univ ×ˢ U) ∧ (∀ y ∈ U, G (s₀, y) = 0) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, pos s₀ p ∈ U →
        G (s, pos s₀ p) = pos s p - pos s₀ p ∧
        fderiv ℝ (fun y => G (s, y)) (pos s₀ p) (vec s₀ p) = vec s p - vec s₀ p) :
    ∃ φ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, (∀ x ∉ K, φ x = x) ∧
      (∀ x, 0 < (fderiv ℝ φ x).det) ∧
      ∀ p, φ (pos 0 p) = pos 1 p ∧ fderiv ℝ φ (pos 0 p) (vec 0 p) = vec 1 p := by
  classical
  obtain ⟨ρ, hρsupp, -, hρsmooth, -, hρone⟩ :
      ∃ ρ : E → ℝ, tsupport ρ ⊆ K ∧ HasCompactSupport ρ ∧ ContDiff ℝ ∞ ρ ∧
        range ρ ⊆ Icc 0 1 ∧ ∀ᶠ x in 𝓝ˢ K₀, ρ x = 1 := by
    obtain ⟨ρ, h1, h01, hr⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E)
      (n := (⊤ : ℕ∞)) hK₀.isClosed hsub
    have hsupp : tsupport ρ ⊆ K :=
      closure_minimal (fun x hx => by_contra fun h => hx (h01 x h)) hK.isClosed
    exact ⟨ρ, hsupp, hK.of_isClosed_subset (isClosed_tsupport _) hsupp,
      ρ.contMDiff.contDiff, range_subset_iff.2 hr, h1⟩
  let Rel : ℝ → ℝ → Prop := fun s s' => ∃ φ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
    (∀ x ∉ K, φ x = x) ∧ (∀ x, 0 < (fderiv ℝ φ x).det) ∧
      ∀ p, φ (pos s p) = pos s' p ∧ fderiv ℝ φ (pos s p) (vec s p) = vec s' p
  have hdiff : ∀ (φ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) x, DifferentiableAt ℝ φ x :=
    fun φ x => φ.contMDiff.contDiff.differentiable (by simp) x
  have hsymm : ∀ {x y}, Rel x y → Rel y x := by
    rintro x y ⟨φ, h1, h2, h3⟩
    have hfix : ∀ z ∉ K, φ.symm z = z := fun z hz => by
      conv_lhs => rw [← h1 z hz, φ.symm_apply_apply]
    have hcomp : ∀ z, (fderiv ℝ φ.symm (φ z)).comp (fderiv ℝ φ z) =
        ContinuousLinearMap.id ℝ E := fun z => by
      rw [← fderiv_comp z (hdiff φ.symm _) (hdiff φ z),
        show φ.symm ∘ φ = id from funext φ.symm_apply_apply, fderiv_id]
    refine ⟨φ.symm, hfix, fun z => ?_, fun p => ⟨?_, ?_⟩⟩
    · have h := congrArg ContinuousLinearMap.det (hcomp (φ.symm z))
      rw [φ.apply_symm_apply] at h
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        ContinuousLinearMap.coe_id, LinearMap.det_comp, LinearMap.det_id] at h
      have := h2 (φ.symm z)
      simp only [ContinuousLinearMap.det] at this ⊢
      nlinarith
    · rw [← (h3 p).1, φ.symm_apply_apply]
    · rw [← (h3 p).1, ← (h3 p).2]
      exact DFunLike.congr_fun (hcomp _) (vec x p)
  have htrans : ∀ {x y z}, Rel x y → Rel y z → Rel x z := by
    rintro x y z ⟨φ, h1, h2, h3⟩ ⟨ψ, g1, g2, g3⟩
    have hcd : ∀ a, fderiv ℝ (φ.trans ψ) a = (fderiv ℝ ψ (φ a)).comp (fderiv ℝ φ a) :=
      fun a => fderiv_comp a (hdiff ψ _) (hdiff φ a)
    refine ⟨φ.trans ψ, fun a ha => ?_, fun a => ?_, fun p => ⟨?_, ?_⟩⟩
    · show ψ (φ a) = a
      rw [h1 a ha, g1 a ha]
    · rw [hcd]
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp]
      exact mul_pos (g2 (φ a)) (h2 a)
    · show ψ (φ _) = _
      rw [(h3 p).1, (g3 p).1]
    · rw [hcd, ContinuousLinearMap.comp_apply, (h3 p).2, (h3 p).1, (g3 p).2]
  have hstep : ∀ s₀ ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝[Icc 0 1] s₀, Rel s₀ s := by
    intro s₀ hs₀
    obtain ⟨g₁, hg₁, hg₁0, hg₁j⟩ := exists_displacement pos vec (Icc 0 1) s₀ hK (hloc s₀ hs₀)
    set g : ℝ × E → E := fun z => ρ z.2 • g₁ z with hgdef
    have hg : ContDiff ℝ ∞ g := (hρsmooth.comp contDiff_snd).smul hg₁
    have hg0 : ∀ y, g (s₀, y) = 0 := fun y => by simp [g, hg₁0]
    have hgout : ∀ s y, y ∉ K → g (s, y) = 0 := fun s y hy => by
      simp [g, image_eq_zero_of_notMem_tsupport fun h => hy (hρsupp h)]
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : E)
    obtain ⟨δ, hδ, hsmall⟩ := IsotopyExtension.exists_forall_nnnorm_fderiv_le hg hg0 (R := R)
      (fun s y hy => hgout s y fun h => by
        have := hR h
        rw [mem_ball_zero_iff] at this
        linarith) (η := 1 / 2) (by norm_num)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds s₀ hδ)] with s hsI hsb
    have hsmall' : ∀ x, ‖fderiv ℝ (fun y => g (s, y)) x‖₊ ≤ 1 / 2 := hsmall s hsb
    have hgs : ContDiff ℝ ∞ fun y => g (s, y) := hg.comp (contDiff_const.prodMk contDiff_id)
    obtain ⟨Ki, hKi, hl, hr⟩ :=
      IsotopyExtension.exists_contDiff_inverse_id_add (by simp) hgs (c := 1 / 2)
        (by rw [← NNReal.coe_lt_coe]; norm_num) hsmall'
    let φ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
      { toFun := fun x => x + g (s, x)
        invFun := Ki
        left_inv := hl
        right_inv := hr
        contMDiff_toFun := (contDiff_id.add hgs).contMDiff
        contMDiff_invFun := hKi.contMDiff }
    have hfd : ∀ x, fderiv ℝ φ x =
        ContinuousLinearMap.id ℝ E + fderiv ℝ (fun y => g (s, y)) x := fun x =>
      ((hasFDerivAt_id x).add (hgs.differentiable (by simp) x).hasFDerivAt).fderiv
    refine ⟨φ, fun x hx => ?_, fun x => ?_, fun p => ?_⟩
    · show x + g (s, x) = x
      rw [hgout s x hx, add_zero]
    · rw [hfd]
      refine det_one_add_pos (lt_of_le_of_lt ?_ one_half_lt_one)
      simpa [← NNReal.coe_le_coe] using hsmall' x
    · set q := pos s₀ p with hq
      suffices h : g (s, q) = pos s p - q ∧
          fderiv ℝ (fun y => g (s, y)) q (vec s₀ p) = vec s p - vec s₀ p by
        refine ⟨?_, ?_⟩
        · show q + g (s, q) = _
          rw [h.1]; abel
        · rw [hfd, add_apply, ContinuousLinearMap.id_apply, h.2]; abel
      rcases hrest p with hin | hfix
      · have hqK₀ : q ∈ K₀ := hin s₀ hs₀
        have he : (fun y => g (s, y)) =ᶠ[𝓝 q] fun y => g₁ (s, y) := by
          filter_upwards [hρone.filter_mono (nhds_le_nhdsSet hqK₀)] with y hy
          simp [g, hy]
        obtain ⟨h1, h2⟩ := hg₁j s hsI p (interior_subset (hsub hqK₀))
        exact ⟨he.eq_of_nhds.trans h1, by rw [he.fderiv_eq]; exact h2⟩
      · have hps : pos s p = q ∧ vec s p = vec s₀ p := by
          obtain ⟨a, b⟩ := hfix s hsI
          obtain ⟨a', b'⟩ := hfix s₀ hs₀
          exact ⟨a.trans a'.symm, b.trans b'.symm⟩
        rw [hps.1, hps.2, sub_self, sub_self]
        by_cases hqs : q ∈ tsupport ρ
        · obtain ⟨h1, h2⟩ := hg₁j s hsI p (hρsupp hqs)
          rw [hps.1, sub_self] at h1
          rw [hps.2, sub_self] at h2
          refine ⟨by simp only [g]; rw [h1, smul_zero], ?_⟩
          have e := ((hρsmooth.differentiable (by simp) q).hasFDerivAt.smul
            ((hg₁.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ ∞ fun y => g₁ (s, y))
              |>.differentiable (by simp) q).hasFDerivAt).fderiv
          change fderiv ℝ (fun y => g (s, y)) q = _ at e
          rw [e]
          simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
            ContinuousLinearMap.smulRight_apply, comp_apply]
          rw [h1, smul_zero, add_zero]
          exact (congrArg (ρ q • ·) h2).trans (smul_zero _)
        · have he : (fun y => g (s, y)) =ᶠ[𝓝 q] fun _ => (0 : E) := by
            filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hqs] with y hy
            simp [g, hy]
          exact ⟨he.eq_of_nhds, by rw [he.fderiv_eq]; simp⟩
  exact isPreconnected_Icc.induction₂ Rel hstep (fun x y z _ _ _ => htrans)
    (fun x y _ _ => hsymm) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)

omit [FiniteDimensional ℝ E] in
/-- **A moving chart moves what it shows.**  If a family of maps `H s` is a chart near `w₀` at
the time `s₀`, a displacement of space carries what `H s₀` shows of a neighbourhood to what
`H s` shows, points with all vectors. -/
theorem exists_displacement_of_chart {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {H : ℝ × W → E} {O : Set W} (hO : IsOpen O)
    (hH : ContDiffOn ℝ ∞ H (univ ×ˢ O)) {s₀ : ℝ} {w₀ : W} (hw₀ : w₀ ∈ O)
    (hbij : Function.Bijective (fderiv ℝ (fun w => H (s₀, w)) w₀)) :
    ∃ U ∈ 𝓝 (H (s₀, w₀)), ∃ V : Set W, IsOpen V ∧ w₀ ∈ V ∧ V ⊆ O ∧ ∃ G : ℝ × E → E,
      ContDiffOn ℝ ∞ G (univ ×ˢ U) ∧ (∀ y ∈ U, G (s₀, y) = 0) ∧
      (∀ y ∈ U, ∃ w ∈ V, H (s₀, w) = y) ∧ InjOn (fun w => H (s₀, w)) V ∧
      ∀ s, ∀ w ∈ V, G (s, H (s₀, w)) = H (s, w) - H (s₀, w) ∧
        ∀ a, fderiv ℝ (fun y => G (s, y)) (H (s₀, w)) (fderiv ℝ (fun w => H (s₀, w)) w a) =
          fderiv ℝ (fun w => H (s, w)) w a - fderiv ℝ (fun w => H (s₀, w)) w a := by
  have hslice : ∀ s, ContDiffOn ℝ ∞ (fun w => H (s, w)) O := fun s =>
    hH.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun w hw => ⟨mem_univ s, hw⟩
  have hcd : ContDiffAt ℝ ∞ (fun w => H (s₀, w)) w₀ := (hslice s₀).contDiffAt (hO.mem_nhds hw₀)
  set L : W ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ (fun w => H (s₀, w)) w₀ : W →ₗ[ℝ] E)
      hbij).toContinuousLinearEquiv with hLdef
  have hL : HasFDerivAt (fun w => H (s₀, w)) (L : W →L[ℝ] E) w₀ := by
    rw [show (L : W →L[ℝ] E) = fderiv ℝ (fun w => H (s₀, w)) w₀ from
      ContinuousLinearMap.ext fun _ => rfl]
    exact (hcd.differentiableAt (by simp)).hasFDerivAt
  set Φ := hcd.toOpenPartialHomeomorph (fun w => H (s₀, w)) hL (by simp)
  have hw₀Φ : w₀ ∈ Φ.source := hcd.mem_toOpenPartialHomeomorph_source hL (by simp)
  set O' : Set W := O ∩ {w | fderiv ℝ (fun w => H (s₀, w)) w ∈
    range ((↑) : (W ≃L[ℝ] E) → W →L[ℝ] E)} with hO'def
  have hO' : IsOpen O' :=
    ((hslice s₀).continuousOn_fderiv_of_isOpen hO (by simp)).isOpen_inter_preimage hO
      (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := W) (F := E))
  have hw₀' : w₀ ∈ O' := ⟨hw₀, L, ContinuousLinearMap.ext fun _ => rfl⟩
  set U : Set E := Φ.target ∩ Φ.symm ⁻¹' O' with hUdef
  have hUopen : IsOpen U := Φ.isOpen_inter_preimage_symm hO'
  have hUmem : H (s₀, w₀) ∈ U :=
    ⟨Φ.map_source hw₀Φ, show Φ.symm (Φ w₀) ∈ O' by rwa [Φ.left_inv hw₀Φ]⟩
  set V : Set W := Φ.source ∩ Φ ⁻¹' U with hVdef
  have hVopen : IsOpen V := Φ.isOpen_inter_preimage hUopen
  have hVO : V ⊆ O := fun w hw => by
    have := hw.2.2.1
    rwa [Φ.left_inv hw.1] at this
  have hsU : ContDiffOn ℝ ∞ Φ.symm U := fun y hy => by
    obtain ⟨hyO, L', hL'⟩ := hy.2
    have hd : HasFDerivAt Φ (L' : W →L[ℝ] E) (Φ.symm y) := by
      rw [hL']
      exact (((hslice s₀).contDiffAt (hO.mem_nhds hyO)).differentiableAt (by simp)).hasFDerivAt
    exact (Φ.contDiffAt_symm hy.1 hd
      ((hslice s₀).contDiffAt (hO.mem_nhds hyO))).contDiffWithinAt
  refine ⟨U, hUopen.mem_nhds hUmem, V, hVopen, ⟨hw₀Φ, hUmem⟩, hVO,
    fun z => H (z.1, Φ.symm z.2) - z.2, ?_, fun y hy => ?_, fun y hy => ?_, ?_,
    fun s w hw => ⟨?_, fun a => ?_⟩⟩
  · exact (hH.comp (contDiffOn_fst.prodMk (hsU.comp contDiffOn_snd fun z hz => hz.2))
      fun z hz => ⟨mem_univ _, hz.2.2.1⟩).sub contDiffOn_snd
  · exact sub_eq_zero.2 (Φ.right_inv hy.1)
  · refine ⟨Φ.symm y, ⟨Φ.map_target hy.1, ?_⟩, Φ.right_inv hy.1⟩
    rwa [mem_preimage, Φ.right_inv hy.1]
  · exact Φ.injOn.mono fun w hw => hw.1
  · show H (s, Φ.symm (Φ w)) - _ = _
    rw [Φ.left_inv hw.1]
  · have hy : H (s₀, w) ∈ U := hw.2
    have hsd : DifferentiableAt ℝ Φ.symm (H (s₀, w)) :=
      (hsU.contDiffAt (hUopen.mem_nhds hy)).differentiableAt (by simp)
    have hd : ∀ s, DifferentiableAt ℝ (fun w => H (s, w)) w := fun s =>
      ((hslice s).contDiffAt (hO.mem_nhds (hVO hw))).differentiableAt (by simp)
    have hleft : (fderiv ℝ Φ.symm (H (s₀, w))).comp (fderiv ℝ (fun w => H (s₀, w)) w) =
        ContinuousLinearMap.id ℝ W := by
      have hev : (Φ.symm ∘ fun w => H (s₀, w)) =ᶠ[𝓝 w] id :=
        eventually_of_mem (Φ.open_source.mem_nhds hw.1) fun v hv => Φ.left_inv hv
      rw [← fderiv_comp w hsd (hd s₀), hev.fderiv_eq, fderiv_id]
    have e : fderiv ℝ (fun y => H (s, Φ.symm y) - y) (H (s₀, w)) =
        (fderiv ℝ (fun w => H (s, w)) w).comp (fderiv ℝ Φ.symm (H (s₀, w))) -
          ContinuousLinearMap.id ℝ E := by
      have h2 : DifferentiableAt ℝ (fun w => H (s, w)) (Φ.symm (H (s₀, w))) := by
        rw [show Φ.symm (H (s₀, w)) = w from Φ.left_inv hw.1]
        exact hd s
      have h3 := (h2.hasFDerivAt.comp _ hsd.hasFDerivAt).sub (hasFDerivAt_id (H (s₀, w)))
      rw [show Φ.symm (H (s₀, w)) = w from Φ.left_inv hw.1] at h3
      exact h3.fderiv
    show fderiv ℝ (fun y => H (s, Φ.symm y) - y) _ _ = _
    rw [e]
    simp only [sub_apply, ContinuousLinearMap.id_apply]
    exact congrArg₂ (· - ·) (congrArg (fderiv ℝ (fun w => H (s, w)) w)
      (DFunLike.congr_fun hleft a)) rfl

end FieldTheoryResults.Orbifold.Rigidity

end
