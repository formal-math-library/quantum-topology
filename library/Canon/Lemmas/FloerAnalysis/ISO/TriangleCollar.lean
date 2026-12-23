/-
A Whitney triangle with two edges on graphs in common bands gives a disc on a third graph.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Basic
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity

/-!
# Triangles of graphs as discs

Let `b` and `c` be graphs of the functions `0` and `g` in bands, and let a Whitney
triangle for `a`, `b`, `c` have its vertices of `a` and `b` over zeros of `f` and those of `a`
and `c` over zeros of `f - g`, and let a family of maps starting at the identity fix these
vertices and end with the graph of `f` in `e`.  The edges on `b` and `c` slide in the bands and
along the family to an arc on `e` with the same ends, so a collar makes the triangle a Whitney
disc for `a` and `e`, winding as the triangle does about every point that this leaves out.

## Main results

* `FloerAnalysis.exists_collar_disk`: a homotopy of the boundary of a disc extends to the disc.
* `FloerAnalysis.Isotopy.exists_curveFamily_graph`: graphs in disjoint bands form a family.
* `FloerAnalysis.Isotopy.exists_whitneyDisk_of_triangle`: the disc of a triangle.
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer Function
open scoped Manifold Real ContDiff

namespace FloerAnalysis

variable {X : Type*} [TopologicalSpace X]

/-- A homotopy of the boundary of a disc extends to a homotopy of the disc. -/
theorem exists_collar_disk (u : C(closedBall (0 : ℂ) 1, X)) {K : ℝ × ℂ → X}
    (hK : ContinuousOn K (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1))
    (h0 : ∀ z ∈ sphere (0 : ℂ) 1, K (0, z) = diskExtension u z) :
    ∃ (u' : C(closedBall (0 : ℂ) 1, X)) (F : ℝ × ℂ → X),
      ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, F (0, z) = diskExtension u z) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, F (1, z) = diskExtension u' z) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) 1, F (τ, z) = K (τ, z) := by
  classical
  set F : ℝ × ℂ → X := fun p => if (1 + p.1) * ‖p.2‖ ≤ 1
    then diskExtension u (((1 + p.1 : ℝ) : ℂ) * p.2)
    else K ((1 + p.1) * ‖p.2‖ - 1, (‖p.2‖⁻¹ : ℝ) * p.2) with hF
  have hn : Continuous fun p : ℝ × ℂ => (1 + p.1) * ‖p.2‖ := by fun_prop
  have hdir : ∀ z : ℂ, z ≠ 0 → ((‖z‖⁻¹ : ℝ) : ℂ) * z ∈ sphere (0 : ℂ) 1 := fun z hz => by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  have hne : ∀ p : ℝ × ℂ, p.1 ∈ Icc (0 : ℝ) 1 → 1 ≤ (1 + p.1) * ‖p.2‖ → p.2 ≠ 0 :=
    fun p hp h hz => by rw [hz, norm_zero, mul_zero] at h; linarith
  have hFc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ closedBall 0 1) := by
    set A := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1
    have hA : IsClosed A := isClosed_Icc.prod isClosed_closedBall
    have h1 : ContinuousOn F (A ∩ {p | (1 + p.1) * ‖p.2‖ ≤ 1}) := by
      refine ((MultiplicityUnique.continuousOn_diskExtension u).comp
        (f := fun p : ℝ × ℂ => ((1 + p.1 : ℝ) : ℂ) * p.2) (by fun_prop) fun p hp => ?_).congr
          fun p hp => by rw [hF]; exact if_pos hp.2
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (by linarith [hp.1.1.1])]
      exact hp.2
    have h2 : ContinuousOn F (A ∩ {p | 1 ≤ (1 + p.1) * ‖p.2‖}) := by
      have hm : MapsTo (fun p : ℝ × ℂ => ((1 + p.1) * ‖p.2‖ - 1, (‖p.2‖⁻¹ : ℝ) * p.2))
          (A ∩ {p | 1 ≤ (1 + p.1) * ‖p.2‖}) (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) := fun p hp =>
        ⟨⟨sub_nonneg.2 hp.2, by
          have := mem_closedBall_zero_iff.1 hp.1.2
          nlinarith [hp.1.1.1, hp.1.1.2, norm_nonneg p.2]⟩, hdir _ (hne p hp.1.1 hp.2)⟩
      have hc : ContinuousOn (fun p : ℝ × ℂ => ((1 + p.1) * ‖p.2‖ - 1,
          ((‖p.2‖⁻¹ : ℝ) : ℂ) * p.2)) (A ∩ {p | 1 ≤ (1 + p.1) * ‖p.2‖}) :=
        (hn.continuousOn.sub continuousOn_const).prodMk
          ((Complex.continuous_ofReal.comp_continuousOn (continuous_snd.norm.continuousOn.inv₀
            fun p hp => norm_ne_zero_iff.2 (hne p hp.1.1 hp.2))).mul continuousOn_snd)
      refine (hK.comp hc hm).congr fun p hp => ?_
      by_cases he : (1 + p.1) * ‖p.2‖ ≤ 1
      · have h : (1 + p.1) * ‖p.2‖ = 1 := le_antisymm he hp.2
        have hinv : ‖p.2‖⁻¹ = 1 + p.1 := by
          rw [inv_eq_of_mul_eq_one_left h]
        simp only [hF, if_pos he, comp_apply, h, sub_self]
        rw [h0 _ (hdir _ (hne p hp.1.1 hp.2)), hinv]
      · simp only [hF, if_neg he, comp_apply]
    refine ((h1.union_of_isClosed h2 (hA.inter (isClosed_le hn continuous_const))
      (hA.inter (isClosed_le continuous_const hn)))).mono fun p hp => ?_
    rcases le_total ((1 + p.1) * ‖p.2‖) 1 with h | h
    exacts [Or.inl ⟨hp, h⟩, Or.inr ⟨hp, h⟩]
  refine ⟨⟨fun z => F (1, z), hFc.comp_continuous (continuous_const.prodMk continuous_subtype_val)
    fun z => ⟨right_mem_Icc.2 zero_le_one, z.2⟩⟩, F, hFc, fun z hz => ?_,
    fun z hz => ?_, fun τ hτ z hz => ?_⟩
  · simp only [hF, add_zero, one_mul, if_pos (mem_closedBall_zero_iff.1 hz), Complex.ofReal_one]
  · rw [diskExtension, dif_pos hz]
    rfl
  · rw [mem_sphere_zero_iff_norm] at hz
    rcases hτ.1.eq_or_lt with h | h
    · subst h
      simp only [hF, hz, add_zero, one_mul, le_refl, if_true, Complex.ofReal_one]
      exact (h0 z (mem_sphere_zero_iff_norm.2 hz)).symm
    · simp only [hF, hz, mul_one, inv_one, Complex.ofReal_one, one_mul, add_sub_cancel_left,
        if_neg (show ¬(1 + τ ≤ 1) by linarith)]

namespace Isotopy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {a : Fin d → Circle → S} {e : Fin d → Set S} {G : Fin d → ℝ × ℝ → S} {f g : Fin d → ℝ → ℝ}
  {px p py : Fin d → S} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- **Graphs in disjoint bands form a family of curves.** -/
theorem exists_curveFamily_graph [RiemannSurface S] (hG : ∀ k, IsBand (G k))
    (hdis : ∀ k l (q q' : ℝ × ℝ), |q.2| < 1 → |q'.2| < 1 → G k q = G l q' → k = l)
    {h : Fin d → ℝ → ℝ} (hh : ∀ k, ContDiff ℝ ∞ (h k)) (hp : ∀ k, Periodic (h k) (2 * π))
    (hb : ∀ k t, |h k t| < 1) :
    ∃ c : Fin d → Circle → S, CurveFamily.IsCurveFamily c ∧
      (∀ k t, c k (Circle.exp t) = G k (t, h k t)) ∧
      ∀ k, range (c k) = range fun t => G k (t, h k t) := by
  set γ : Fin d → ℝ → S := fun k t => G k (t, h k t)
  have hper : ∀ k, Periodic (γ k) (2 * π) := fun k t => by simp only [γ, hp k t, (hG k).periodic]
  have hexp := fun k t => Manifold.circleDescent_exp (hper k) t
  have hsm : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (γ k) := fun k =>
    (hG k).contMDiff.comp (contDiff_id.prodMk (hh k)).contMDiff
  have hsm' : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1
      fun t : ℝ => Manifold.circleDescent (γ k) (Circle.exp t) := fun k => by
    rw [funext (hexp k)]; exact (hsm k).of_le (by simp)
  refine ⟨fun k => Manifold.circleDescent (γ k), ⟨fun k z w hzw => ?_, fun k l hkl => ?_, hsm',
    fun k z => ?_⟩, hexp, fun k => ?_⟩
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t', rfl⟩ := Circle.exp_surjective w
    simp only [hexp] at hzw
    obtain ⟨-, n, hn⟩ := (hG k).injective _ _ (hb k _) (hb k _) hzw
    exact Circle.exp_eq_exp.2 ⟨n, by linarith⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t', rfl⟩ := Circle.exp_surjective w
    simp only [hexp] at hw
    exact hkl (hdis l k (t', h l t') (t, h k t) (hb l _) (hb k _) hw).symm
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [← RegionIndex.curveVelocity_comp_exp (hsm' k) t, funext (hexp k),
      (hG k).curveVelocity_eq (γ := γ k) (q := fun t => (t, h k t))
        ((hasDerivAt_id t).prodMk ((hh k).differentiable (by simp) t).hasDerivAt)
        Filter.EventuallyEq.rfl]
    exact fun h0 => one_ne_zero (α := ℝ) (congrArg Prod.fst
      (((hG k).bandDeriv_injective (p := (t, h k t)) (hb k t)).eq_iff' (map_zero _) |>.1 h0))
  · rw [← Circle.exp_surjective.range_comp]
    exact congrArg range (funext (hexp k))

/-- The angle in `[π / 2, 3π / 2]` of a point of the left half of the unit circle. -/
private theorem leftAngle_mem {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) (hr : z.re ≤ 0) :
    π + Complex.arg (-z) ∈ Icc (π / 2) (3 * π / 2) ∧
      Complex.exp ((π + Complex.arg (-z) : ℝ) * Complex.I) = z := by
  have h1 : |Complex.arg (-z)| ≤ π / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.2 (by simpa using hr)
  refine ⟨⟨by linarith [neg_abs_le (Complex.arg (-z))],
    by linarith [le_abs_self (Complex.arg (-z))]⟩, ?_⟩
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  have := Complex.norm_mul_exp_arg_mul_I (-z)
  rw [norm_neg, mem_sphere_zero_iff_norm.1 hz] at this
  rw [show Complex.exp (Complex.arg (-z) * Complex.I) = -z by simpa using this]
  ring

/-- **The disc of a triangle.**  The edges of a triangle on the graphs of `0` and `g` slide to
the image in `e` of the graph of `f` when the ends on them are fixed and lie over zeros of `f`
and of `f - g`, and the triangle becomes a Whitney disc for `a` and `e` with the same windings
off the points passed. -/
theorem exists_whitneyDisk_of_triangle [RiemannSurface S] (hG : ∀ k, IsBand (G k))
    (hdis : ∀ k l (q q' : ℝ × ℝ), |q.2| < 1 → |q'.2| < 1 → G k q = G l q' → k = l)
    (hg : ∀ k, ContDiff ℝ ∞ (g k)) (hgp : ∀ k, Periodic (g k) (2 * π))
    (hgb : ∀ k t, |g k t| < 1) (hf : ∀ k, Continuous (f k))
    (hfp : ∀ k, Periodic (f k) (2 * π)) (hfb : ∀ k t, |f k t| < 1) {ψ : ℝ → S → S}
    (hψ : Continuous fun q : ℝ × S => ψ q.1 q.2) (hψ0 : ∀ q, ψ 0 q = q)
    (hψx : ∀ τ k, ψ τ (px k) = px k) (hψy : ∀ τ k, ψ τ (py k) = py k)
    (he : ∀ k t, ψ 1 (G k (t, f k t)) ∈ e k)
    (hpx : ∀ k, px k ∈ range fun t => G k (t, 0))
    (hp : ∀ k, p k ∈ (range fun t => G k (t, 0)) ∩ range fun t => G k (t, g k t))
    (hpy : ∀ k, py k ∈ range fun t => G k (t, g k t))
    (hfx : ∀ k t, G k (t, 0) = px k → f k t = 0)
    (hfy : ∀ k t, G k (t, g k t) = py k → f k t = g k t)
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus fun k => range fun t => G k (t, 0))
      (torus fun k => range fun t => G k (t, g k t))
      (SymmetricProductSpace.mk px) (SymmetricProductSpace.mk p)
      (SymmetricProductSpace.mk py) u) :
    ∃ u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      IsWhitneyDisk (torus (range ∘ a)) (torus e)
        (SymmetricProductSpace.mk px) (SymmetricProductSpace.mk py) u' ∧
      ∀ w, (∀ k, w ∉ range (a k)) →
        (∀ τ ∈ Icc (0 : ℝ) 1, ∀ k (q : ℝ × ℝ), |q.2| < 1 → ψ τ (G k q) ≠ w) →
        ∀ n, HasWindingAt w u n → HasWindingAt w u' n := by
  classical
  obtain ⟨b, hb, hb0, hbr⟩ := exists_curveFamily_graph hG hdis (h := fun _ _ => 0)
    (fun _ => contDiff_const) (fun _ _ => rfl) (fun _ _ => by simp)
  obtain ⟨c, hc, hcg, hcr⟩ := exists_curveFamily_graph hG hdis hg hgp hgb
  simp only [← hbr, ← hcr] at hpx hp hpy
  rw [show (fun k => range fun t => G k (t, (0 : ℝ))) = range ∘ b from funext fun k => (hbr k).symm,
    show (fun k => range fun t => G k (t, g k t)) = range ∘ c from funext fun k => (hcr k).symm]
    at hu
  have hfib : ∀ r r' : Fin d → S, SymmetricProductSpace.mk r = SymmetricProductSpace.mk r' →
      ∃ σ : Equiv.Perm (Fin d), r' = r ∘ σ := fun r r' => (mk_fibres r r').1
  obtain ⟨hux, huθ, huy, hua, hub, huc⟩ := hu
  have hval : ∀ t : ℝ, ∀ hz : Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1,
      diskExtension u (Complex.exp (t * Complex.I)) = u ⟨_, hz⟩ := fun t hz =>
    Pinch.diskExtension_coe u ⟨_, hz⟩
  have hball : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le
  have hre : ∀ t ∈ Icc (π / 2) (3 * π / 2), (Complex.exp (t * Complex.I)).re ≤ 0 := fun t ht => by
    rw [Complex.exp_ofReal_mul_I_re]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])
  obtain ⟨vb, hvb, hvbq⟩ := exists_isBoundaryLift hb (u := u) (t₀ := π) (t₁ := 3 * π / 2)
    fun t ht => by
      rw [hval t (hball t)]
      refine hub _ (Complex.norm_exp_ofReal_mul_I t)
        (hre t ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩) ?_
      rw [Complex.exp_ofReal_mul_I_im]
      simpa using Real.sin_nonneg_of_mem_Icc (x := t - π)
        ⟨by linarith [ht.1], by linarith [ht.2, Real.pi_pos]⟩
  obtain ⟨vc, hvc, hvcq⟩ := exists_isBoundaryLift hc (u := u) (t₀ := π / 2) (t₁ := π)
    fun t ht => by
      rw [hval t (hball t)]
      refine huc _ (Complex.norm_exp_ofReal_mul_I t)
        (hre t ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩) ?_
      rw [Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  have hπ : (π / 2 : ℝ) ≤ π ∧ π ≤ 3 * π / 2 := by constructor <;> linarith [Real.pi_pos]
  -- the ends of the two lifts
  have hbθ : ∀ k, b k (Circle.exp (vb k π)) = p k := congrFun
    (MaslovUnique.eq_of_forall_mem hfib (c := fun k => range (b k)) hb.disjoint
      (fun k => (hp k).1) (fun k => mem_range_self _)
      ((hvbq π (left_mem_Icc.2 hπ.2)).trans ((hval π (hball π)).trans
        (huθ _ Complex.exp_pi_mul_I))).symm)
  have hcθ : ∀ k, c k (Circle.exp (vc k π)) = p k := congrFun
    (MaslovUnique.eq_of_forall_mem hfib (c := fun k => range (c k)) hc.disjoint
      (fun k => (hp k).2) (fun k => mem_range_self _)
      ((hvcq π (right_mem_Icc.2 hπ.1)).trans ((hval π (hball π)).trans
        (huθ _ Complex.exp_pi_mul_I))).symm)
  have hbx : ∀ k, b k (Circle.exp (vb k (3 * π / 2))) = px k := congrFun
    (MaslovUnique.eq_of_forall_mem hfib (c := fun k => range (b k)) hb.disjoint
      hpx (fun k => mem_range_self _)
      ((hvbq _ (right_mem_Icc.2 hπ.2)).trans ((hval _ (hball _)).trans (hux _
        ModelDisk.exp_three_pi_div_two_mul_I))).symm)
  have hcy : ∀ k, c k (Circle.exp (vc k (π / 2))) = py k := congrFun
    (MaslovUnique.eq_of_forall_mem hfib (c := fun k => range (c k)) hc.disjoint
      hpy (fun k => mem_range_self _)
      ((hvcq _ (left_mem_Icc.2 hπ.1)).trans ((hval _ (hball _)).trans (huy _ (by
        push_cast
        exact Complex.exp_pi_div_two_mul_I)))).symm)
  -- at the middle vertex both halves are one vertical segment
  have hmid : ∀ k, g k (vc k π) = 0 ∧ ∃ n : ℤ, vb k π = vc k π + n * (2 * π) := fun k => by
    obtain ⟨h2, n, hn⟩ := (hG k).injective (vb k π, 0) (vc k π, g k (vc k π)) (by simp)
      (hgb k _) (by rw [← hb0, ← hcg, hbθ, hcθ])
    exact ⟨h2.symm, n, by linarith⟩
  have hshift : ∀ k (n : ℤ) (s r : ℝ), G k (s + n * (2 * π), r) = G k (s, r) := fun k n s r =>
    Function.Periodic.int_mul (f := fun s => G k (s, r)) (fun s => (hG k).periodic s r) n s
  -- the sliding arc
  set hr : ℝ → ℝ → Fin d → ℝ × ℝ := fun τ t k => if t ≤ π
    then (vc k t, (1 - τ) * g k (vc k t) + τ * f k (vc k t))
    else (vb k t, τ * f k (vb k t)) with hhr
  set H : ℝ × ℝ → SymmetricProductSpace S d :=
    fun q => SymmetricProductSpace.mk fun k => ψ q.1 (G k (hr q.1 q.2 k)) with hH
  have hbound : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t k, |(hr τ t k).2| < 1 := by
    intro τ hτ t k
    simp only [hhr]
    split_ifs
    · exact abs_lt.2 (by
        obtain ⟨g1, g2⟩ := abs_lt.1 (hgb k (vc k t))
        obtain ⟨f1, f2⟩ := abs_lt.1 (hfb k (vc k t))
        rcases hτ.1.eq_or_lt with h | h
        · subst h; constructor <;> linarith
        · constructor <;> nlinarith [hτ.2])
    · calc |τ * f k (vb k t)| = τ * |f k (vb k t)| := by rw [abs_mul, abs_of_nonneg hτ.1]
        _ < 1 := (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans_lt (hfb k _)
  have hHc : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (π / 2) (3 * π / 2)) := by
    have hp1 : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (π / 2) π) := by
      refine (SymmetricProductSpace.mk.continuous.comp_continuousOn
        (continuousOn_pi.2 fun k => hψ.comp_continuousOn <| continuousOn_fst.prodMk <|
          (hG k).contMDiff.continuous.comp_continuousOn
          (f := fun q : ℝ × ℝ => ((vc k q.2, (1 - q.1) * g k (vc k q.2) + q.1 * f k (vc k q.2)) :
            ℝ × ℝ)) ?_)).congr fun q hq => by simp only [hH, hhr, if_pos hq.2.2, comp_def]
      have h : ContinuousOn (fun q : ℝ × ℝ => vc k q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (π / 2) π) :=
        (hvc k).comp continuousOn_snd fun q hq => hq.2
      exact h.prodMk (((continuousOn_const.sub continuousOn_fst).mul
        ((hg k).continuous.comp_continuousOn h)).add
          (continuousOn_fst.mul ((hf k).comp_continuousOn h)))
    have hp2 : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc π (3 * π / 2)) := by
      refine (SymmetricProductSpace.mk.continuous.comp_continuousOn
        (continuousOn_pi.2 fun k => hψ.comp_continuousOn <| continuousOn_fst.prodMk <|
          (hG k).contMDiff.continuous.comp_continuousOn
          (f := fun q : ℝ × ℝ => ((vb k q.2, q.1 * f k (vb k q.2)) : ℝ × ℝ)) ?_)).congr
            fun q hq => ?_
      · have h : ContinuousOn (fun q : ℝ × ℝ => vb k q.2) (Icc (0 : ℝ) 1 ×ˢ Icc π (3 * π / 2)) :=
          (hvb k).comp continuousOn_snd fun q hq => hq.2
        exact h.prodMk (continuousOn_fst.mul ((hf k).comp_continuousOn h))
      · simp only [hH, hhr, comp_def]
        refine congrArg _ (funext fun k => ?_)
        split_ifs with h
        · obtain ⟨h0, n, hn⟩ := hmid k
          rw [le_antisymm h hq.2.1, h0, hn, show f k (vc k π + n * (2 * π)) = f k (vc k π) from
            (hfp k).int_mul n _, hshift]
          simp
        · rfl
    refine (hp1.union_of_isClosed hp2 (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)).mono fun q hq => ?_
    rcases le_total q.2 π with h | h
    exacts [Or.inl ⟨hq.1, hq.2.1, h⟩, Or.inr ⟨hq.1, h, hq.2.2⟩]
  have hH0 : ∀ t ∈ Icc (π / 2) (3 * π / 2),
      H (0, t) = diskExtension u (Complex.exp (t * Complex.I)) := fun t ht => by
    simp only [hH, hhr]
    rcases le_or_gt t π with h | h
    · rw [← hvcq t ⟨ht.1, h⟩]
      simp [if_pos h, hcg, hψ0]
    · rw [← hvbq t ⟨h.le, ht.2⟩]
      simp [if_neg (not_le.2 h), hb0, hψ0]
  have hHy : ∀ τ, H (τ, π / 2) = SymmetricProductSpace.mk py := fun τ => by
    simp only [hH, hhr, if_pos hπ.1]
    refine congrArg _ (funext fun k => ?_)
    rw [hfy k _ ((hcg k _).symm.trans (hcy k)), ← add_mul, sub_add_cancel, one_mul, ← hcg, hcy,
      hψy]
  have hHx : ∀ τ, H (τ, 3 * π / 2) = SymmetricProductSpace.mk px := fun τ => by
    simp only [hH, hhr, if_neg (show ¬(3 * π / 2 ≤ π) by linarith [Real.pi_pos])]
    refine congrArg _ (funext fun k => ?_)
    rw [hfx k _ ((hb0 k _).symm.trans (hbx k)), mul_zero, ← hb0, hbx, hψx]
  -- the homotopy of the boundary
  set K : ℝ × ℂ → SymmetricProductSpace S d := fun q => if 0 ≤ q.2.re then diskExtension u q.2
    else H (q.1, π + Complex.arg (-q.2)) with hK
  have hKleft : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) 1, z.re ≤ 0 →
      K (τ, z) = H (τ, π + Complex.arg (-z)) := fun τ hτ z hz hr0 => by
    by_cases h : 0 ≤ z.re
    · simp only [hK, if_pos h]
      have hr1 : z.re = 0 := le_antisymm hr0 h
      have hz1 : z.im = 1 ∨ z.im = -1 := by
        have h1 : Complex.normSq z = 1 := by
          rw [Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hz, one_pow]
        rw [Complex.normSq_apply, hr1] at h1
        exact mul_self_eq_one_iff.1 (by simpa using h1)
      have hzb : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
      rw [Pinch.diskExtension_coe u ⟨z, hzb⟩]
      rcases hz1 with h2 | h2
      · obtain rfl : z = Complex.I := Complex.ext (by simp [hr1]) (by simp [h2])
        rw [Complex.arg_neg_I, huy _ rfl, show π + -(π / 2) = π / 2 by ring, hHy]
      · obtain rfl : z = -Complex.I := Complex.ext (by simp [hr1]) (by simp [h2])
        rw [neg_neg, Complex.arg_I, hux _ rfl, show π + π / 2 = 3 * π / 2 by ring, hHx]
    · simp only [hK, if_neg h]
  have hKc : ContinuousOn K (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) := by
    set A := Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1
    have hA : IsClosed A := isClosed_Icc.prod isClosed_sphere
    have hre' : Continuous fun q : ℝ × ℂ => q.2.re := Complex.continuous_re.comp continuous_snd
    have h1 : ContinuousOn K (A ∩ {q | 0 ≤ q.2.re}) :=
      ((MultiplicityUnique.continuousOn_diskExtension u).comp continuousOn_snd
        fun q hq => sphere_subset_closedBall hq.1.2).congr fun q hq => if_pos hq.2
    have h2 : ContinuousOn K (A ∩ {q | q.2.re ≤ 0}) := by
      refine (hHc.comp (f := fun q : ℝ × ℂ => (q.1, π + Complex.arg (-q.2))) ?_ fun q hq =>
        ⟨hq.1.1, (leftAngle_mem hq.1.2 hq.2).1⟩).congr fun q hq => hKleft _ hq.1.1 _ hq.1.2 hq.2
      intro q hq
      refine (continuousWithinAt_fst.prodMk (continuousWithinAt_const.add ?_))
      refine ((Complex.continuousAt_arg ?_).comp
        (continuous_snd.neg).continuousAt).continuousWithinAt
      rw [Complex.mem_slitPlane_iff]
      rcases (neg_nonneg.2 (show q.2.re ≤ 0 from hq.2)).lt_or_eq with h | h
      · exact Or.inl (by simpa using h)
      · refine Or.inr fun him => ?_
        have : q.2 = 0 := Complex.ext (by simpa using h.symm) (by simpa using him)
        simpa [this] using hq.1.2
    refine (h1.union_of_isClosed h2 (hA.inter (isClosed_le continuous_const hre'))
      (hA.inter (isClosed_le hre' continuous_const))).mono fun q hq => ?_
    rcases le_total 0 q.2.re with h | h
    exacts [Or.inl ⟨hq, h⟩, Or.inr ⟨hq, h⟩]
  obtain ⟨u', F, hFc, hF0, hF1, hFK⟩ := exists_collar_disk u hKc fun z hz => by
    by_cases h : 0 ≤ z.re
    · simp only [hK, if_pos h]
    · obtain ⟨ht, he⟩ := leftAngle_mem hz (le_of_not_ge h)
      rw [hKleft 0 (left_mem_Icc.2 zero_le_one) z hz (le_of_not_ge h), hH0 _ ht, he]
  have hu'K : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u' z = K (1, (z : ℂ)) := fun z hz => by
    rw [← hFK 1 (right_mem_Icc.2 zero_le_one) _ (mem_sphere_zero_iff_norm.2 hz), hF1 _ z.2,
      Pinch.diskExtension_coe]
  refine ⟨u', ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hr0 => ?_, fun z hz hr0 => ?_⟩, ?_⟩
  · rw [hu'K z (by simp [hz])]
    simp only [hK, hz, Complex.neg_re, Complex.I_re, neg_zero, le_refl, if_true]
    rw [← hz, Pinch.diskExtension_coe]
    exact hux z hz
  · rw [hu'K z (by simp [hz])]
    simp only [hK, hz, Complex.I_re, le_refl, if_true]
    rw [← hz, Pinch.diskExtension_coe]
    exact huy z hz
  · rw [hu'K z hz]
    simp only [hK, if_pos hr0, Pinch.diskExtension_coe]
    exact hua z hz hr0
  · rw [hu'K z hz, hKleft 1 (right_mem_Icc.2 zero_le_one) _ (mem_sphere_zero_iff_norm.2 hz) hr0]
    refine ⟨_, fun k => ?_, rfl⟩
    simp only [hhr]
    split_ifs
    · simpa using he k (vc k (π + Complex.arg (-(z : ℂ))))
    · simpa using he k (vb k (π + Complex.arg (-(z : ℂ))))
  · intro w hwa hwG n hn
    refine (HasDiscWinding.of_homotopy SymmetricProductSpace.isQuotientMap_mk mk_fibres hFc
      (fun τ hτ z hz P hP k hk => ?_) (hn.congr fun z hz => (hF0 z hz).symm)).congr
        fun z hz => hF1 z hz
    rw [hFK τ hτ z hz] at hP
    by_cases h : 0 ≤ z.re
    · simp only [hK, if_pos h] at hP
      rw [Pinch.diskExtension_coe u ⟨z, sphere_subset_closedBall hz⟩] at hP
      refine notMem_points_of_mem_torus (a := range ∘ a) hwa
        (hua ⟨z, sphere_subset_closedBall hz⟩ (mem_sphere_zero_iff_norm.1 hz) h) ?_
      rw [← hP]
      exact SymmetricProductSpace.mem_points_mk.2 ⟨k, hk⟩
    · rw [hKleft τ hτ z hz (le_of_not_ge h)] at hP
      obtain ⟨σ, hσ⟩ := hfib _ _ hP.symm
      exact hwG τ hτ (σ k) _ (hbound τ hτ (π + Complex.arg (-z)) (σ k))
        (by rw [← hk, congrFun hσ k]; rfl)

end Isotopy

end FloerAnalysis
