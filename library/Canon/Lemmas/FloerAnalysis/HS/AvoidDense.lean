/-
A holomorphic family of tuples that avoids a dense part of an open set avoids the open set.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Confinement of a holomorphic polygon to closed pieces of the surface

A polygon for `Sym^d(j)` whose multiplicities vanish outside some closed regions avoids the
divisor of every point off the regions and off the curves, a dense part of their complement.  Near
a parameter the points of the tuple are the roots of a monic polynomial with holomorphic
coefficients; a root cannot be lost under a small move (minimum modulus), so it cannot sit on a
curve outside the regions unless it stays there on the whole disc, also at a vertex.

## Main result

* `FloerAnalysis.forall_mem_of_avoids_dense`: the confinement.
-/

open Set Filter Topology Metric SymmetricProductSpace
open scoped Manifold ContDiff

namespace FloerAnalysis

/-- If a holomorphic function of one variable vanishes at the centre of a closed disc and not on
its circle, a function close to it on the closed disc vanishes somewhere in the disc. -/
theorem exists_zero_of_near {g h : ℂ → ℂ} {c : ℂ} {r m : ℝ} (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (closedBall c r)) (hg : g c = 0)
    (hm : ∀ z ∈ sphere c r, m ≤ ‖g z‖) (hnear : ∀ z ∈ closedBall c r, ‖h z - g z‖ < m / 2) :
    ∃ z ∈ closedBall c r, h z = 0 := by
  by_contra hne
  push Not at hne
  have hm0 : 0 < m := by
    have := hnear c (mem_closedBall_self hr.le)
    linarith [norm_nonneg (h c - g c)]
  have hinv : DiffContOnCl ℂ (fun z => (h z)⁻¹) (ball c r) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball c hr.ne']
    exact hh.inv hne
  have hbd : ∀ z ∈ frontier (ball c r), ‖(h z)⁻¹‖ ≤ (m / 2)⁻¹ := by
    rw [frontier_ball c hr.ne']
    intro z hz
    rw [norm_inv]
    refine inv_anti₀ (half_pos hm0) ?_
    have h1 := hnear z (sphere_subset_closedBall hz)
    have h2 := hm z hz
    linarith [norm_sub_norm_le (g z) (h z), norm_sub_rev (g z) (h z)]
  have hc := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv hbd
    (subset_closure (mem_ball_self hr))
  have h1 := hnear c (mem_closedBall_self hr.le)
  rw [hg, sub_zero] at h1
  rw [norm_inv, inv_le_inv₀ (norm_pos_iff.2 (hne c (mem_closedBall_self hr.le))) (half_pos hm0)]
    at hc
  linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- **Confinement.**  Let a continuous family of unordered tuples on the closed disc be
holomorphic inside and avoid, inside, the points of a set `A` that is dense in the open set `Ω`.
If its tuple at some boundary point has no point in `Ω`, then no tuple of the family has one. -/
theorem forall_mem_of_avoids_dense {u : ℂ → SymmetricProductSpace S d}
    (huc : ContinuousOn u (closedBall 0 1))
    (hu : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u z)
    {Ω A : Set S} (hΩ : IsOpen Ω) (hA : Ω ⊆ closure A)
    (havoid : ∀ z ∈ ball (0 : ℂ) 1, ∀ p ∈ A, p ∉ points (u z))
    {z₁ : ℂ} (hz₁ : z₁ ∈ closedBall (0 : ℂ) 1) (hend : ∀ p ∈ Ω, p ∉ points (u z₁)) :
    ∀ z ∈ closedBall (0 : ℂ) 1, ∀ p ∈ Ω, p ∉ points (u z) := by
  suffices key : ∀ z ∈ ball (0 : ℂ) 1, ∀ p ∈ Ω, p ∉ points (u z) by
    intro z hz
    have hcl : IsClosed {s : SymmetricProductSpace S d | ∀ x ∈ points s, x ∈ Ωᶜ} := by
      rw [← isQuotientMap_mk.isClosed_preimage, preimage_mk_setOf_forall_mem, Set.ofPred_forall]
      exact isClosed_iInter fun k => hΩ.isClosed_compl.preimage (continuous_apply k)
    have himg : u '' closure (ball 0 1) ⊆ closure (u '' ball 0 1) :=
      ContinuousOn.image_closure (by rwa [closure_ball (0 : ℂ) one_ne_zero])
    rw [closure_ball (0 : ℂ) one_ne_zero] at himg
    have := closure_minimal (t := {s | ∀ x ∈ points s, x ∈ Ωᶜ})
      (by rintro _ ⟨w, hw, rfl⟩ x hx hxΩ; exact key w hw x hxΩ hx) hcl
      (himg (mem_image_of_mem u hz))
    exact fun p hp hps => this p hps hp
  intro z₀ hz₀ p hp hp₀
  set Z : Set ℂ := {z | p ∈ points (u z)} with hZ
  have hclosed : IsClosed {s : SymmetricProductSpace S d | p ∈ points s} := by
    rw [← isQuotientMap_mk.isClosed_preimage]
    have : mk ⁻¹' {s : SymmetricProductSpace S d | p ∈ points s} =
        ⋃ k, {q : Fin d → S | q k = p} := by
      ext q
      simp [mem_points_mk]
    rw [this]
    exact isClosed_iUnion_of_finite fun k => isClosed_eq (continuous_apply k) continuous_const
  have hopen : ∀ z ∈ ball (0 : ℂ) 1, z ∈ Z → ∀ᶠ w in 𝓝 z, w ∈ Z := by
    intro z hz hzZ
    obtain ⟨hφ, hsrc⟩ :=
      Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source (u z))
    set φ := Classical.choose (exists_mem_maximalAtlas_forall_mem_source (u z)) with hφdef
    have hpsrc : p ∈ φ.source := hsrc p hzZ
    have hev : ∀ᶠ w in 𝓝 z, w ∈ ball (0 : ℂ) 1 ∧ ∀ x ∈ points (u w), x ∈ φ.source :=
      (isOpen_ball.eventually_mem hz).and ((hu z hz).continuousAt.eventually_mem
        ((isOpen_setOf_forall_mem φ.open_source).mem_nhds hsrc))
    obtain ⟨N, hN, hNo, hzN⟩ := _root_.eventually_nhds_iff.1 hev
    have hd : DifferentiableOn ℂ (fun w => coefficients φ (u w)) N := fun w hw =>
      (mdifferentiableAt_iff_differentiableAt.1
        ((mdifferentiableAt_atlas (chart_mem_atlas (Fin d → ℂ) (u z)) (hN w hw).2).comp w
          (hu w (hN w hw).1))).differentiableWithinAt
    set G : S → ℂ → ℂ := fun x w => (monicPolynomial (coefficients φ (u w))).eval (φ x) with hG
    have hGd : ∀ x, DifferentiableOn ℂ (G x) N := fun x => by
      simp only [hG, eval_monicPolynomial]
      exact (differentiableOn_const _).add (DifferentiableOn.fun_sum fun i _ =>
        ((differentiableOn_pi.1 hd) i).mul (differentiableOn_const _))
    have hG0 : ∀ x ∈ φ.source, ∀ w ∈ N, (G x w = 0 ↔ x ∈ points (u w)) := by
      intro x hx w hw
      simp only [hG]
      rw [← mem_roots_monicPolynomial, roots_monicPolynomial_coefficients, Multiset.mem_map]
      exact ⟨fun ⟨y, hy, he⟩ => φ.injOn ((hN w hw).2 y hy) hx he ▸ hy, fun h => ⟨x, h, rfl⟩⟩
    rcases ((hGd p).analyticAt (hNo.mem_nhds hzN)).eventually_eq_zero_or_eventually_ne_zero
      with h0 | h0
    · filter_upwards [h0, hNo.mem_nhds hzN] with w hw hwN
      exact (hG0 p hpsrc w hwN).1 hw
    exfalso
    obtain ⟨r, hr, hrsub⟩ := nhds_basis_closedBall.mem_iff.1
      (inter_mem (hNo.mem_nhds hzN) (eventually_nhdsWithin_iff.1 h0))
    have hcont : ContinuousOn (fun a : ℂ × ℂ =>
        (monicPolynomial (coefficients φ (u a.1))).eval a.2) (N ×ˢ univ) :=
      continuous_eval_monicPolynomial.comp_continuousOn
        ((hd.continuousOn.comp continuousOn_fst fun a ha => ha.1).prodMk continuousOn_snd)
    obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_sphere z r).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 hr.le)
      (((hGd p).continuousOn.mono fun w hw => (hrsub (sphere_subset_closedBall hw)).1).norm)
    set m := ‖G p w₀‖ with hm
    have hm0 : 0 < m := norm_pos_iff.2
      ((hrsub (sphere_subset_closedBall hw₀)).2 (ne_of_mem_sphere hw₀ hr.ne'))
    have hnear : ∀ᶠ a in 𝓝 (φ p), ∀ w ∈ closedBall z r,
        ‖(monicPolynomial (coefficients φ (u w))).eval a - G p w‖ < m / 2 := by
      refine (isCompact_closedBall z r).eventually_forall_of_forall_eventually fun w hw => ?_
      have hmem : N ×ˢ (univ : Set ℂ) ∈ 𝓝 (w, φ p) :=
        (hNo.prod isOpen_univ).mem_nhds ⟨(hrsub hw).1, trivial⟩
      have h1 : ContinuousAt (fun a : ℂ × ℂ =>
          ‖(monicPolynomial (coefficients φ (u a.1))).eval a.2 - G p a.1‖) (w, φ p) :=
        ((hcont.continuousAt hmem).sub
          (((hGd p).continuousOn.comp continuousOn_fst fun a ha => ha.1).continuousAt hmem)).norm
      exact ((h1.comp_of_eq continuous_swap.continuousAt rfl).eventually
        (eventually_lt_nhds (b := m / 2) (by simp [hG, hm0])))
    have hS : ∀ᶠ x in 𝓝 p, x ∈ φ.source ∧ ∀ w ∈ closedBall z r, ‖G x w - G p w‖ < m / 2 :=
      (φ.open_source.eventually_mem hpsrc).and
        ((φ.continuousAt hpsrc).eventually hnear)
    obtain ⟨x, ⟨hxsrc, hxnear⟩, hxA⟩ := mem_closure_iff_nhds.1 (hA hp) _ hS
    obtain ⟨w, hw, hw0⟩ := exists_zero_of_near hr ((hGd x).mono fun v hv => (hrsub hv).1)
      ((hG0 p hpsrc z hzN).2 hzZ) hmin hxnear
    exact havoid w (hN w (hrsub hw).1).1 x hxA ((hG0 x hxsrc w (hrsub hw).1).1 hw0)
  have hball : ∀ z ∈ ball (0 : ℂ) 1, z ∈ Z := by
    have hsub := (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset
      (isOpen_interior (s := Z)) ⟨z₀, hz₀, mem_interior_iff_mem_nhds.2 (hopen z₀ hz₀ hp₀)⟩ ?_
    · exact fun z hz => interior_subset (hsub hz)
    rintro w ⟨hw, hwb⟩
    refine mem_interior_iff_mem_nhds.2 (hopen w hwb ?_)
    have := ((hu w hwb).continuousAt.continuousWithinAt (s := Z)).mem_closure_image
      (closure_mono interior_subset hw)
    exact (closure_minimal (t := {s | p ∈ points s})
      (by rintro _ ⟨v, hv, rfl⟩; exact hv) hclosed) this
  have h1 := ContinuousOn.image_closure (f := u) (s := ball (0 : ℂ) 1)
    (by rwa [closure_ball (0 : ℂ) one_ne_zero])
  rw [closure_ball (0 : ℂ) one_ne_zero] at h1
  exact hend p hp ((closure_minimal (t := {s | p ∈ points s})
    (by rintro _ ⟨v, hv, rfl⟩; exact hball v hv) hclosed) (h1 (mem_image_of_mem u hz₁)))

end FloerAnalysis
