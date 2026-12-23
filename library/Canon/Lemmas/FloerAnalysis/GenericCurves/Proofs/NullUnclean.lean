/-
Null sets of parameters for which the curves of discs of index one are not smooth.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.CleanFamily
import Canon.Lemmas.FloerAnalysis.GenericCurves.Proofs.NullRank

/-!
# Null sets of parameters with unclean curves

Near a disc without constant strands finitely many directions make the parameters null for which the
curve of some disc of index one is not smooth, or meets a given point badly.

## Main definitions

* `FloerAnalysis.GenericCurves.unclean`: the discs of index one with a point that is not clean.

## Main results

* `FloerAnalysis.GenericCurves.IsMovingFamily.isNullNear_unclean`: they are null.
-/

open Set Metric MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients Filter
open Complex.HadamardThreeLines FloerAnalysis.TR FarFloer SymmetricProductSpace
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {D : Based.BasedDiagram} {A : Based.AnalyticData D} {n : ℕ}
  {a b : Fin n → Circle → D.Surface} {φ : OpenPartialHomeomorph D.Surface ℂ}
  {w : crossings a b × ℤˣ × ℕ → ℝ} {Λ : ℂ → Parameters a b →L[ℝ] ℂ}
  {U : Set (Parameters a b)}
  {Θ : Parameters a b → SymmetricProductSpace D.Surface D.d
    ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d}
  {G : Parameters a b → A.PathsOf}

/-- The discs of index one for the path `G c`, with a point `ζ` of the strip and a point of the
moved tuple at `ζ` that is not clean. -/
def unclean (Θ : Parameters a b → SymmetricProductSpace D.Surface D.d
      ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d)
    (G : Parameters a b → A.PathsOf) (x y : D.Generator) (z : D.Surface) (c : Parameters a b) :
    Set (C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) × ℂ × D.Surface) :=
  {o | Based.TR.IsDisc A (G c) x y o.1 ∧
    HasMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) x.1 y.1 o.1 1 ∧
    o.2.2 ∈ points (Θ c (stripForm o.1 (o.2.1.re, o.2.1.im))) ∧
    ¬ IsCleanPoint z (fun ζ => Θ c (stripForm o.1 (ζ.re, ζ.im))) o.2.1 o.2.2}

open Classical in
/-- Coordinates of the tuples that are holomorphic functions. -/
theorem IsMovingFamily.isNullNear_lowRank_function (H : IsMovingFamily A φ Λ U Θ G)
    (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ) (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hDa : ∀ i, D.lower i ∈ range a)
    (hDb : ∀ i, D.upper i ∈ range b) {c : Parameters a b} (hc : c ∈ U) (hfin : {i | c i ≠ 0}.Finite)
    {x y : D.Generator} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : Based.TR.IsDisc A (G c) x y u)
    (hstrand : ∀ e ∈ points x.1, ∃ q ∈ strip, e ∉ points (stripForm u q)) {ζ₀ : ℂ}
    (hζ₀ : ζ₀ ∈ verticalStrip 0 1)
    {s₀ : SymmetricProductSpace D.Surface D.d} (hs₀ : s₀ = Θ c (stripForm u (ζ₀.re, ζ₀.im)))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [FiniteDimensional ℝ F] {g : SymmetricProductSpace D.Surface D.d → F}
    (hg : ∀ᶠ s in 𝓝 s₀, ContMDiffAt 𝓘(ℂ, Fin D.d → ℂ) 𝓘(ℂ, F) ω g s)
    (hsurj : Function.Surjective (mfderiv 𝓘(ℂ, Fin D.d → ℂ) 𝓘(ℂ, F) g s₀)) :
    IsNullNear (fun i => (lp.single 2 i 1 : Parameters a b)) c {z | Based.TR.IsDisc A (G c) x y z.1}
      (lowRank Θ G x y (chartAt (Fin D.d → ℂ) s₀)
        fun a : (Fin D.d → ℂ) × (Fin 0 → ℝ) => g ((chartAt (Fin D.d → ℂ) s₀).symm a.1))
      (u, ζ₀, 0) := by
  obtain ⟨N, hN, hNo, hx₀⟩ :=
    _root_.eventually_nhds_iff.1 (eventually_contDiffAt_chart hg (0 : Fin 0 → ℝ))
  exact H.isNullNear_lowRank hΛ hφ ha hb hDa hDb hc hfin hu hstrand hζ₀ hs₀ hNo
    (fun e he => (hN e he).contDiffWithinAt) hx₀
    (surjective_fderiv_chart (hg.self_of_nhds.mdifferentiableAt (by simp)) hsurj)

open Classical in
/-- The local polynomial is a coordinate of the tuples. -/
theorem IsMovingFamily.isNullNear_lowRank_localPoly (H : IsMovingFamily A φ Λ U Θ G)
    (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ) (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hDa : ∀ i, D.lower i ∈ range a)
    (hDb : ∀ i, D.upper i ∈ range b) {c : Parameters a b} (hc : c ∈ U) (hfin : {i | c i ≠ 0}.Finite)
    {x y : D.Generator} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : Based.TR.IsDisc A (G c) x y u)
    (hstrand : ∀ e ∈ points x.1, ∃ q ∈ strip, e ∉ points (stripForm u q)) {ζ₀ : ℂ}
    (hζ₀ : ζ₀ ∈ verticalStrip 0 1)
    {s₀ : SymmetricProductSpace D.Surface D.d} (hs₀ : s₀ = Θ c (stripForm u (ζ₀.re, ζ₀.im)))
    {ψ : OpenPartialHomeomorph D.Surface ℂ} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface)
    {c₀ : ℂ} {r : ℝ} (hc₀ : closedBall c₀ r ⊆ ψ.target)
    (hne : ∀ p ∈ points s₀, p ∈ ψ.source → ‖ψ p - c₀‖ ≠ r) {x₀ : ℂ} (hx₀ : x₀ ∈ ball c₀ r)
    (hx₀s : ψ.symm x₀ ∈ points s₀) :
    IsNullNear (fun i => (lp.single 2 i 1 : Parameters a b)) c {z | Based.TR.IsDisc A (G c) x y z.1}
      (lowRank Θ G x y (chartAt (Fin D.d → ℂ) s₀)
        fun a : (Fin D.d → ℂ) × ℂ => localPoly ψ c₀ r ((chartAt (Fin D.d → ℂ) s₀).symm a.1) a.2)
      (u, ζ₀, x₀) := by
  obtain ⟨N, hN, hNo, hx₀'⟩ :=
    _root_.eventually_nhds_iff.1 (eventually_contDiffAt_localPoly hψ hc₀ hne x₀)
  exact H.isNullNear_lowRank hΛ hφ ha hb hDa hDb hc hfin hu hstrand hζ₀ hs₀ hNo
    (fun e he => (hN e he).contDiffWithinAt) hx₀' (surjective_fderiv_chart
      ((contMDiffAt_localPoly_left hψ hc₀ hne x₀).mdifferentiableAt (by simp))
      (surjective_mfderiv_localPoly hψ hc₀ hne hx₀ hx₀s))

section Points

variable {c : Parameters a b} {x y : D.Generator} {z : D.Surface}
  {ψ : OpenPartialHomeomorph D.Surface ℂ} {c₀ : ℂ} {r : ℝ}
  {s₀ : SymmetricProductSpace D.Surface D.d}
  {o : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) × ℂ × D.Surface}

/-- The points of a disc of index one are clean unless the local polynomial has small rank. -/
theorem IsMovingFamily.isCleanPoint_of_notMem (H : IsMovingFamily A φ Λ U Θ G) (hc : c ∈ U)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface) (hc₀ : closedBall c₀ r ⊆ ψ.target)
    (hζ : o.2.1 ∈ verticalStrip 0 1) (hd : Based.TR.IsDisc A (G c) x y o.1)
    (hμ : HasMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) x.1 y.1 o.1 1)
    (hp : o.2.2 ∈ points (Θ c (stripForm o.1 (o.2.1.re, o.2.1.im))))
    (hs : Θ c (stripForm o.1 (o.2.1.re, o.2.1.im)) ∈ (chartAt (Fin D.d → ℂ) s₀).source)
    (hne : ∀ p ∈ points (Θ c (stripForm o.1 (o.2.1.re, o.2.1.im))), p ∈ ψ.source → ‖ψ p - c₀‖ ≠ r)
    (hpψ : o.2.2 ∈ ψ.source) (hpr : ‖ψ o.2.2 - c₀‖ < r)
    (h1 : (o.1, o.2.1, ψ o.2.2) ∉ lowRank Θ G x y (chartAt (Fin D.d → ℂ) s₀) (fun a :
      (Fin D.d → ℂ) × ℂ => localPoly ψ c₀ r ((chartAt (Fin D.d → ℂ) s₀).symm a.1) a.2) c)
    (h2 : o.2.2 = z → (o.1, o.2.1, 0) ∉ lowRank Θ G x y (chartAt (Fin D.d → ℂ) s₀) (fun a :
      (Fin D.d → ℂ) × (Fin 0 → ℝ) =>
        localPoly ψ c₀ r ((chartAt (Fin D.d → ℂ) s₀).symm a.1) (ψ z)) c)
    (h3 : o.2.2 = z →
      deriv (localPoly ψ c₀ r (Θ c (stripForm o.1 (o.2.1.re, o.2.1.im)))) (ψ z) ≠ 0) :
    IsCleanPoint z (fun ζ => Θ c (stripForm o.1 (ζ.re, ζ.im))) o.2.1 o.2.2 := by
  have h0 : localPoly ψ c₀ r ((chartAt (Fin D.d → ℂ) s₀).symm (chartAt (Fin D.d → ℂ) s₀
      (Θ c (stripForm o.1 (o.2.1.re, o.2.1.im))))) (ψ o.2.2) = 0 := by
    rw [(chartAt (Fin D.d → ℂ) s₀).left_inv hs, localPoly_eq_zero_iff hc₀ (mem_ball_iff_norm.2 hpr),
      ψ.left_inv hpψ]
    exact hp
  exact isCleanPoint_of_rank hψ hc₀ (chart_mem_atlas (Fin D.d → ℂ) s₀)
    ((H.contMDiffAt_curve hc hd.2 hζ).mdifferentiableAt (by simp)) hs hne hpψ hpr
    (fun hlt => h1 ⟨hd, hμ, h0, hlt⟩) (fun h hlt => h2 h ⟨hd, hμ, h ▸ h0, hlt⟩) h3

end Points

open Classical in
/-- **Null sets of parameters with unclean curves.** -/
theorem IsMovingFamily.isNullNear_unclean (H : IsMovingFamily A φ Λ U Θ G)
    (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ) (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hDa : ∀ i, D.lower i ∈ range a)
    (hDb : ∀ i, D.upper i ∈ range b) {c : Parameters a b} (hc : c ∈ U) (hfin : {i | c i ≠ 0}.Finite)
    {x y : D.Generator} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : Based.TR.IsDisc A (G c) x y u)
    (hstrand : ∀ e ∈ points x.1, ∃ q ∈ strip, e ∉ points (stripForm u q)) {ζ₀ : ℂ}
    (hζ₀ : ζ₀ ∈ verticalStrip 0 1) {q : D.Surface}
    (hq : q ∈ points (Θ c (stripForm u (ζ₀.re, ζ₀.im)))) (z : D.Surface) :
    IsNullNear (fun i => (lp.single 2 i 1 : Parameters a b)) c {o | Based.TR.IsDisc A (G c) x y o.1}
      (unclean Θ G x y z) (u, ζ₀, q) := by
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ = Θ c (stripForm u (ζ₀.re, ζ₀.im)) := ⟨_, rfl⟩
  rw [← hs₀] at hq
  have hqψ := mem_chart_source ℂ q
  have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q
  generalize chartAt ℂ q = ψ at hqψ hψ
  obtain ⟨r, hr, hc₀, hne⟩ := exists_radius hqψ s₀
  have hψq := ψ.left_inv hqψ
  have h1 := (H.isNullNear_lowRank_localPoly hΛ hφ ha hb hDa hDb hc hfin hu hstrand hζ₀ hs₀ hψ hc₀
    hne (mem_ball_self hr) (by rwa [hψq])).preimage (o := (u, ζ₀, q))
      (f := fun o : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) × ℂ × D.Surface =>
        (o.1, o.2.1, ψ o.2.2)) (by
          filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.eventually_mem
            (ψ.open_source.mem_nhds hqψ)] with o ho
          exact continuousAt_fst.prodMk ((continuous_fst.comp continuous_snd).continuousAt.prodMk
            (ContinuousAt.comp (f := fun o : C(closedBall (0 : ℂ) 1,
              SymmetricProductSpace D.Surface D.d) × ℂ × D.Surface => o.2.2) (ψ.continuousAt ho)
              (continuous_snd.comp continuous_snd).continuousAt)))
  have hlim := ((H.continuousAt_curve hc u hζ₀).comp_of_eq (x := (c, u, ζ₀, q)) (f := fun a :
    Parameters a b × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) × ℂ × D.Surface =>
      (a.1, a.2.1, a.2.2.1)) (by fun_prop) rfl).tendsto
  simp only [Function.comp_def, ← hs₀] at hlim
  have hπ : ContinuousAt (fun a : Parameters a b × C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace D.Surface D.d) × ℂ × D.Surface => a.2.2.2) (c, u, ζ₀, q) := by fun_prop
  have hζ : ContinuousAt (fun a : Parameters a b × C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace D.Surface D.d) × ℂ × D.Surface => a.2.2.1) (c, u, ζ₀, q) := by fun_prop
  have e1 := continuousAt_fst.eventually_mem (x := (c, u, ζ₀, q)) (H.isOpen.mem_nhds hc)
  have e2 := hζ.eventually_mem ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hζ₀)
  have e3 := hlim.eventually
    ((chartAt (Fin D.d → ℂ) s₀).open_source.mem_nhds (mem_chart_source _ _))
  have e4 := hlim.eventually (eventually_countP_eq hc₀ hne)
  have e5 := hπ.eventually_mem (ψ.open_source.mem_nhds hqψ)
  have e6 := hπ.eventually_mem ((ψ.continuousAt hqψ).preimage_mem_nhds (ball_mem_nhds (ψ q) hr))
  by_cases hz : q = z
  · subst hz
    have hmem : ∀ s : SymmetricProductSpace D.Surface D.d, ψ.symm (ψ q) ∈ points s ↔ q ∈ points s :=
      fun s => by rw [hψq]
    have h2 := (H.isNullNear_lowRank_function hΛ hφ ha hb hDa hDb hc hfin hu hstrand hζ₀ hs₀
      ((eventually_countP_eq hc₀ hne).mono fun s hs => contMDiffAt_localPoly_left hψ hc₀ hs.1 (ψ q))
      (surjective_mfderiv_localPoly hψ hc₀ hne (mem_ball_self hr) ((hmem _).2 hq))).preimage
        (o := (u, ζ₀, q)) (f := fun o : C(closedBall (0 : ℂ) 1,
          SymmetricProductSpace D.Surface D.d) × ℂ × D.Surface => (o.1, o.2.1, 0))
          (.of_forall fun o => by fun_prop)
    by_cases hd : deriv (localPoly ψ (ψ q) r s₀) (ψ q) = 0
    · have h3 := (H.isNullNear_lowRank_function hΛ hφ ha hb hDa hDb hc hfin hu hstrand hζ₀ hs₀
        ((eventually_countP_eq hc₀ hne).mono fun s hs =>
          (contMDiffAt_localPoly_left hψ hc₀ hs.1 (ψ q)).prodMk_space
            (contMDiffAt_deriv_localPoly hψ hc₀ hs.1 (ψ q)))
        (surjective_mfderiv_localPoly_deriv hψ hc₀ hne (mem_ball_self hr) ((hmem _).2 hq)
          hd)).preimage (o := (u, ζ₀, q)) (f := fun o : C(closedBall (0 : ℂ) 1,
            SymmetricProductSpace D.Surface D.d) × ℂ × D.Surface => (o.1, o.2.1, 0))
            (.of_forall fun o => by fun_prop)
      refine ((h1.union h2).union h3).mono ?_
      filter_upwards [e1, e2, e3, e4, e5, e6] with a a1 a2 a3 a4 a5 a6 ho
      by_contra hnot
      refine ho.2.2.2 (H.isCleanPoint_of_notMem a1 hψ hc₀ a2 ho.1 ho.2.1 ho.2.2.1 a3 a4.1 a5
        (mem_ball_iff_norm.1 a6) (fun h => hnot (.inl (.inl h))) (fun _ h => hnot (.inl (.inr h)))
          fun h h' => hnot (.inr ⟨ho.1, ho.2.1, ?_, ?_⟩))
      · have h4 := (chartAt (Fin D.d → ℂ) s₀).left_inv a3
        refine Prod.ext ?_ ?_
        · refine (congrArg (localPoly ψ (ψ q) r · (ψ q)) h4).trans
            ((localPoly_eq_zero_iff hc₀ (mem_ball_self hr)).2 ((hmem _).2 (h ▸ ho.2.2.1)))
        · exact (congrArg (fun s => deriv (localPoly ψ (ψ q) r s) (ψ q)) h4).trans h'
      · refine (Nat.add_le_add_left (LinearMap.finrank_range_le _) 1).trans_lt ?_
        simp [Complex.finrank_real_complex]
    · refine (h1.union h2).mono ?_
      have e7 := hlim.eventually ((contMDiffAt_deriv_localPoly hψ hc₀ hne
        (ψ q)).continuousAt.eventually_ne hd)
      filter_upwards [e1, e2, e3, e4, e5, e6, e7] with a a1 a2 a3 a4 a5 a6 a7 ho
      by_contra hnot
      exact ho.2.2.2 (H.isCleanPoint_of_notMem a1 hψ hc₀ a2 ho.1 ho.2.1 ho.2.2.1 a3 a4.1 a5
        (mem_ball_iff_norm.1 a6) (fun h => hnot (.inl h)) (fun _ h => hnot (.inr h)) fun _ => a7)
  · refine h1.mono ?_
    filter_upwards [e1, e2, e3, e4, e5, e6, hπ.eventually_ne hz] with a a1 a2 a3 a4 a5 a6 a7 ho
    by_contra hnot
    exact ho.2.2.2 (H.isCleanPoint_of_notMem a1 hψ hc₀ a2 ho.1 ho.2.1 ho.2.2.1 a3 a4.1 a5
      (mem_ball_iff_norm.1 a6) hnot (fun h => (a7 h).elim) fun h => (a7 h).elim)

end FloerAnalysis.GenericCurves
