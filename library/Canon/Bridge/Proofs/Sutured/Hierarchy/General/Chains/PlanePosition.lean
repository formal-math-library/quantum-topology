/-
A chain of stages moved into general position with a plane of a chart.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.GeneralPosition
import Canon.Other.Proofs.Lemmas.Manifold.PL.SignComplex
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCut
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageChain
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.DiscClasses
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.TietzeExtension

/-!
# General position with a plane

A meridian disc at a small height extends to a plane in a chart, and a chain of stages is moved by
a small diffeomorphism to one transverse to such a plane.  A map to the circle with a lift on a
closed set has one near it, so with a lift on the first stage it keeps one.

## Main results

* `Canon.Chartwise.IsMeridianChart.exists_planeChart`
* `Canon.Chartwise.exists_isOpen_hasLiftOn`
* `Canon.Chartwise.IsStageChain.exists_transverse_plane`
-/

noncomputable section

open Set Metric Filter Function Topology Geometry
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The plane over the level `t₀` of a slab, squeezed onto a disc a little wider than the meridian
disc. -/
theorem IsMeridianChart.exists_planeChart {k : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    (he : IsMeridianChart k e) {τ : ℝ} (hτ : 0 < τ) (hsl : slab τ ⊆ e.source) {t₀ : ℝ}
    (ht : |t₀| ≤ τ) :
    ∃ (c : OpenPartialHomeomorph (ℂ × ℝ) N) (r : ℝ), 0 < r ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ c c.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ c.symm c.target ∧
      (∀ w : ℂ, (w, (0 : ℝ)) ∈ c.source) ∧ (∀ w : ℂ, 0 < k (c (w, 0)) ↔ ‖w‖ < r) ∧
      (∀ u : ℂ, ‖u‖ ≤ 1 → ∃ w : ℂ, c (w, 0) = e (u, t₀)) ∧
      ∀ w : ℂ, ∃ u : ℂ, (u, t₀) ∈ e.source ∧ c (w, 0) = e (u, t₀) := by
  have hR : (1 : ℝ) < 1 + τ := by linarith
  have hR0 : (0 : ℝ) < 1 + τ := by linarith
  set b := OpenPartialHomeomorph.univBall (0 : ℂ) (1 + τ)
  have hbs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hbt : b.target = ball 0 (1 + τ) := OpenPartialHomeomorph.univBall_target _ hR0
  have hnorm : ∀ w, ‖b w‖ = (1 + τ) * (‖w‖ / Real.sqrt (1 + ‖w‖ ^ 2)) := fun w => by
    have hb : b w = (1 + τ) • ((Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • w) := by
      simp [b, OpenPartialHomeomorph.univBall, hR0, OpenPartialHomeomorph.univUnitBall]
    rw [hb, norm_smul, norm_smul, Real.norm_of_nonneg hR0.le,
      Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), div_eq_inv_mul]
  let T := b.prod (Homeomorph.addRight t₀).toOpenPartialHomeomorph
  let c := T.trans e
  have hT : ∀ w : ℂ, T (w, 0) = (b w, t₀) := fun w => by simp [T]
  have hmem : ∀ w : ℂ, (b w, t₀) ∈ e.source := fun w => hsl
    ⟨mem_closedBall_zero_iff.2 ((mem_ball_zero_iff.1
      (hbt ▸ b.map_source (hbs ▸ mem_univ w))).le), abs_le.1 ht⟩
  set r := (Real.sqrt ((1 + τ) ^ 2 - 1))⁻¹
  have hq : 0 < (1 + τ) ^ 2 - 1 := by nlinarith
  have hr : 0 < r := inv_pos.2 (Real.sqrt_pos.2 hq)
  refine ⟨c, r, hr, ?_, ?_, fun w =>
    ⟨⟨by simp [hbs], mem_univ _⟩, show T (w, 0) ∈ e.source from (hT w).symm ▸ hmem w⟩, fun w => ?_,
    fun u hu => ?_, fun w => ⟨b w, hmem w, congrArg e (hT w)⟩⟩
  · exact he.contMDiffOn.comp ((OpenPartialHomeomorph.contDiff_univBall.comp contDiff_fst).prodMk
      (contDiff_snd.add contDiff_const)).contMDiff.contMDiffOn fun p hp => hp.2
  · have hQ : ContDiffOn ℝ ∞ (fun p : ℂ × ℝ => (b.symm p.1, p.2 + -t₀))
        (ball (0 : ℂ) (1 + τ) ×ˢ univ) :=
      ((OpenPartialHomeomorph.contDiffOn_univBall_symm (c := (0 : ℂ)) (r := 1 + τ)).comp
        contDiffOn_fst fun p hp => hp.1).prodMk (contDiffOn_snd.add contDiffOn_const)
    exact hQ.contMDiffOn.comp (he.contMDiffOn_symm.mono fun x hx => hx.1)
      fun x hx => ⟨hbt ▸ hx.2.1, mem_univ _⟩
  · rw [show c (w, 0) = e (b w, t₀) from congrArg e (hT w), he.pos_iff _ (hmem w)]
    show ‖b w‖ < 1 ↔ _
    rw [hnorm, ← mul_div_assoc, div_lt_one (Real.sqrt_pos.2 (by positivity)),
      Real.lt_sqrt (by positivity)]
    have hrs : r ^ 2 = ((1 + τ) ^ 2 - 1)⁻¹ := by rw [inv_pow, Real.sq_sqrt hq.le]
    have h1 : r ^ 2 * ((1 + τ) ^ 2 - 1) = 1 := by rw [hrs, inv_mul_cancel₀ hq.ne']
    constructor
    · intro hw
      nlinarith [norm_nonneg w, mul_lt_mul_of_pos_left hw (pow_pos hr 2)]
    · intro hw
      nlinarith [norm_nonneg w, mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hw (norm_nonneg w) two_ne_zero) hq]
  · refine ⟨b.symm u, ?_⟩
    rw [show c (b.symm u, 0) = e (b (b.symm u), t₀) from congrArg e (hT _), b.right_inv
      (hbt ▸ mem_ball_zero_iff.2 (hu.trans_lt hR))]

/-- A map to the circle on a set with a lift on a closed subset has one on an open set about it. -/
theorem exists_isOpen_hasLiftOn {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {g : X → Circle} {S A : Set X} (hS : IsClosed S) (hSA : S ⊆ A) (hg : ContinuousOn g A)
    (hl : Sutured.HasLiftOn g S) :
    ∃ W, IsOpen W ∧ S ⊆ W ∧ Sutured.HasLiftOn g (W ∩ A) := by
  obtain ⟨θ, hθ, hθg⟩ := hl
  obtain ⟨L, hL⟩ := ContinuousMap.exists_restrict_eq hS
    ⟨fun x : S => θ x, continuousOn_iff_continuous_domRestrict.1 hθ⟩
  have hLθ : ∀ x ∈ S, L x = θ x := fun x hx => congrArg (fun f : C(S, ℝ) => f ⟨x, hx⟩) hL
  have hψ : ContinuousOn (fun x => ((g x / Circle.exp (L x) : Circle) : ℂ)) A :=
    continuous_subtype_val.comp_continuousOn
      (hg.div' (Circle.exp.continuous.comp L.continuous).continuousOn)
  obtain ⟨W, hW, hWA⟩ := continuousOn_iff'.1 hψ {z | 0 < z.re}
    (isOpen_lt continuous_const Complex.continuous_re)
  refine ⟨W, hW, fun x hx => ?_, fun x => L x + Complex.arg (g x / Circle.exp (L x) : Circle),
    ?_, fun x _ => ?_⟩
  · refine (hWA.subset ⟨?_, hSA hx⟩).1
    show 0 < ((g x / Circle.exp (L x) : Circle) : ℂ).re
    rw [hLθ x hx, hθg x hx, div_self']
    simp
  · refine L.continuous.continuousOn.add fun x hx => ?_
    exact (Complex.continuousAt_arg (Or.inl (hWA.symm.subset hx).1)).comp_continuousWithinAt
      (f := fun y => ((g y / Circle.exp (L y) : Circle) : ℂ))
      ((hψ x hx.2).mono inter_subset_right)
  · rw [Circle.exp_add, Circle.exp_arg, mul_div_cancel]

variable [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]

omit [SigmaCompactSpace N] in
/-- A chain is moved by a small diffeomorphism to one transverse to a plane over a round disc,
inside a given neighbourhood of its first stage. -/
theorem IsStageChain.exists_transverse_plane {h : ℕ → N → ℝ} {g : ℕ → N → Circle} {n : ℕ}
    (hc : IsStageChain univ h g n) {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    (he : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source)
    (hes : ∀ w : ℂ, (w, (0 : ℝ)) ∈ e.source) (r : ℝ) {W : Set N} (hW : IsOpen W)
    (hhW : {x | 0 ≤ h 0 x} ⊆ W) :
    ∃ h' g', IsStageChain univ h' g' n ∧ {x | 0 ≤ h' 0 x} ⊆ W ∧
      ∀ i ≤ n, ∀ w ∈ closedBall (0 : ℂ) r, h' i (e (w, 0)) = 0 →
        fderiv ℝ (fun z => h' i (e (z, 0))) w ≠ 0 := by
  classical
  have hp : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ fun w : ℂ => e (w, (0 : ℝ)) := fun w =>
    (he.contMDiffAt (e.open_source.mem_nhds (hes w))).comp w
      ((contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt)
  -- a complex over the disc
  let L : Finset (ℂ →ᴬ[ℝ] ℝ) := (({Complex.reCLM, -Complex.reCLM, Complex.imCLM,
      -Complex.imCLM} : Finset (ℂ →L[ℝ] ℝ))).image fun ℓ =>
    ContinuousAffineMap.const ℝ ℂ r - ℓ.toContinuousAffineMap
  have hsquare : ∀ w, w ∈ halfSpaceInter L ↔ |w.re| ≤ r ∧ |w.im| ≤ r := fun w => by
    simp [halfSpaceInter, L, abs_le]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hb : Bornology.IsBounded (halfSpaceInter L) :=
    (isBounded_closedBall (x := (0 : ℂ)) (r := r + r)).subset fun w hw => by
      obtain ⟨h1, h2⟩ := (hsquare w).1 hw
      exact mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im w).trans (by linarith))
  set K := signComplex L (halfSpaceInter L)
  have hK : K.space = halfSpaceInter L :=
    (isSignClosed_halfSpaceInter subset_rfl).space_signComplex hb
  obtain ⟨Φ, -, hΦW, hΦt⟩ := exists_diffeomorph_transverse (finite_faces_signComplex _ _)
    isOpen_univ (subset_univ K.space) hp.contMDiffOn isOpen_univ (subset_univ _)
    (h := fun i : Fin (n + 1) => h i)
    (fun i => (hc.isCompactSide i (Fin.is_le i)).contMDiff)
    (fun i => (hc.isCompactSide i (Fin.is_le i)).regular)
    (hc.isCompactSide 0 (Nat.zero_le n)).isCompact hW hhW
  refine ⟨_, _, hc.comp (Φ := Φ.toEquiv) Φ.contMDiff_toFun Φ.contMDiff_invFun fun x => by simp,
    fun x hx => hΦW x hx, fun i hi w hw h0 hd => ?_⟩
  have hwK : w ∈ K.space := hK ▸ (hsquare w).2
    ⟨(Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.1 hw),
      (Complex.abs_im_le_norm w).trans (mem_closedBall_zero_iff.1 hw)⟩
  obtain ⟨s, hs, hws⟩ := SimplicialComplex.mem_space_iff.1 hwK
  obtain ⟨v, -, hv⟩ := (hΦt ⟨i, Nat.lt_succ_of_le hi⟩).1 s hs w hws h0
  exact hv (congrArg (fun A : ℂ →L[ℝ] ℝ => A v) hd)

end Canon.Chartwise
