/-
The index of a triangle from the changes of argument in a frame along the punctured strip.
-/
import Canon.Lemmas.FloerAnalysis.TR.IndexBridge.Maslov
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedFrame
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStripIndex
import Canon.Lemmas.FloerAnalysis.TRI.TriangleZeroSection

/-!
# The index of a triangle read in a frame

Let a triangle be a map of the punctured strip with a continuous complex frame along it, both
constant far out in the three ends.  The inverse of the frame is a trivialisation of the triangle,
in which the tangent spaces of the tori are the three edge paths of totally real subspaces.  The
halves of the left edge read by `exp s` and `-exp (-s)` have continuous arguments that extend past
the puncture, so `π μ` is the signed sum of the three changes of argument and the corner angles.

## Main results

* `FloerAnalysis.Polygon.exists_trivialization_of_frame`: the trivialisation.
* `FloerAnalysis.Polygon.pi_mul_triangleIndex_eq_of_frame`: the index.
-/

open Set Filter Metric
open HeegaardFloer hiding stripPoint
open HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily HeegaardFloer.TrivializationFamily
open scoped Manifold Topology Real

noncomputable section

namespace FloerAnalysis.Polygon

open Gauge
open IndexBridge (stripPoint toComplex toComplex_apply torusVector continuous_toComplex
  mul_ringInverse_of_intertwines turn_frameDet_eq)

/-- A continuous function with a limit at `-∞`, read at `log t`, extends continuously to `t ≤ 0`. -/
theorem exists_extension_log {φ : ℝ → ℝ} (hφ : Continuous φ) {e : ℝ}
    (he : Tendsto φ atBot (𝓝 e)) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ ψ 0 = e ∧ ∀ t, 0 < t → ψ t = φ (Real.log t) := by
  classical
  refine ⟨fun t => if 0 < t then φ (Real.log t) else e, continuous_iff_continuousAt.2 fun t => ?_,
    if_neg (lt_irrefl _), fun t ht => if_pos ht⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine (continuousAt_const (y := e)).congr ?_
    filter_upwards [gt_mem_nhds ht] with s hs using (if_neg hs.not_gt).symm
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · refine (continuousWithinAt_const (b := e)).congr (fun s hs => if_neg ?_) (if_neg ?_)
      · exact not_lt.2 hs
      · exact lt_irrefl _
    · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
      refine Tendsto.congr' ?_ (by
        rw [if_neg (lt_irrefl (0 : ℝ))]
        exact he.comp Real.tendsto_log_nhdsGT_zero)
      filter_upwards [self_mem_nhdsWithin] with s hs using (if_pos hs).symm
  · refine (hφ.continuousAt.comp (Real.continuousAt_log ht.ne')).congr ?_
    filter_upwards [lt_mem_nhds ht] with s hs using (if_pos hs).symm

/-- The left edge above the puncture in the coordinate there. -/
theorem cornerInv_imaginary (t : ℝ) (ht : Real.exp (π * t) ≤ 1) :
    cornerInv 0 (t * Complex.I) = ((-Real.log (1 - Real.exp (π * t)) / π : ℝ) : ℂ) * Complex.I := by
  rw [cornerInv, Complex.ofReal_zero, zero_mul, zero_add,
    show -((π : ℂ) * Complex.I * (t * Complex.I)) = ((π * t : ℝ) : ℂ) by
      push_cast; linear_combination -((π : ℂ) * t) * Complex.I_mul_I,
    ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_log (sub_nonneg.2 ht)]
  push_cast
  field_simp
  linear_combination (Real.log (1 - Real.exp (π * t)) : ℂ) * Complex.I_mul_I

/-- The left edge below the puncture in the coordinate there. -/
theorem cornerInv_one_add (t : ℝ) :
    cornerInv 0 (1 + t * Complex.I) =
      ((-Real.log (1 + Real.exp (π * t)) / π : ℝ) : ℂ) * Complex.I := by
  rw [cornerInv, Complex.ofReal_zero, zero_mul, zero_add,
    show -((π : ℂ) * Complex.I * (1 + t * Complex.I)) =
        ((π * t : ℝ) : ℂ) + -(π * Complex.I) by
      push_cast; linear_combination -((π : ℂ) * t) * Complex.I_mul_I,
    Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
    show (1 : ℂ) - ((Real.exp (π * t) : ℝ) : ℂ) * (-1)⁻¹ =
      ((1 + Real.exp (π * t) : ℝ) : ℂ) by push_cast; norm_num,
    ← Complex.ofReal_log (by positivity)]
  push_cast
  field_simp
  linear_combination (Real.log (1 + Real.exp (π * t)) : ℂ) * Complex.I_mul_I

variable {d : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] {q : (Fin d → S) → X}
  (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
  (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
  (hbij : ∀ p : Fin d → S, Function.Injective p →
    Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p))

include hq hfib hbij in
omit [RiemannSurface S] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
/-- Along an edge twice the argument of the path of subspaces is the turn of the velocities of the
curves in the inverse frame. -/
theorem exists_edge_argument {c : Fin d → Circle → S} (hc : IsCurveFamily c) {P : ℝ → X}
    {A : ℝ → RealLinearMaps d} (hA : ∀ s, IsUnit (A s) ∧ Commute (A s) (mulI d))
    {G : ℝ → Submodule ℝ (Fin d → ℂ)}
    (hedge : ∀ s, ∃ σ : Fin d → Circle, q (fun i => c i (σ i)) = P s ∧
      ∀ v, v ∈ G s ↔ ∃ δ : Fin d → ℝ, torusVector q c σ (fun k => (δ k : ℂ)) = A s v)
    {a : ℝ} (ha : IsArgumentChange G a) :
    ∃ (φ : ℝ → ℝ) (b e : ℝ), Continuous φ ∧ Tendsto φ atTop (𝓝 b) ∧ Tendsto φ atBot (𝓝 e) ∧
      a = b - e ∧ ∀ s (σ : Fin d → Circle), q (fun i => c i (σ i)) = P s →
        Complex.exp ((2 * φ s : ℝ) * Complex.I) =
          turn (frameDet q c σ (toComplex (Ring.inverse (A s)))) := by
  obtain ⟨fr, φ, -, hφ, hfr, b, e, hb, he, rfl⟩ := ha
  refine ⟨φ, b, e, hφ, hb, he, rfl, fun s σ hσ => ?_⟩
  obtain ⟨σ', hσ', hG⟩ := hedge s
  obtain rfl : σ = σ' := (isClosedEmbedding_torus hq hfib hc).injective (hσ.trans hσ'.symm)
  obtain ⟨hs, r, hr, hdet⟩ := hfr s
  exact (turn_frameDet_eq hbij hc (hA s).1 (hA s).2 hG hs hr hdet).2.symm

variable {x y v : X} {w : ℝ × ℝ → X} {F : ℝ × ℝ → RealLinearMaps d} {Kv Kx Ky : RealLinearMaps d}
  {T : ℝ} {u : C(closedBall (0 : ℂ) 1, X)}

omit [T2Space X] in
/-- A frame along a triangle that is constant far out in the three ends gives a trivialisation. -/
theorem exists_trivialization_of_frame {Tα Tβ Tγ : Set X}
    (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u) (huw : ∀ p ∈ triangleStrip, stripForm u p = w p)
    (hF : ∀ p ∈ triangleStrip, IsUnit (F p) ∧ Commute (F p) (mulI d))
    (hFc : ∀ x₀, ∀ p ∈ triangleStrip, w p ∈ dom d x₀ →
      ContinuousWithinAt (fun p' => (change d (w p') x₀ (w p')).restrictScalars ℝ * F p')
        triangleStrip p)
    (hend : ∀ p ∈ triangleStrip, (T ≤ p.2 → F p = Kv ∧ w p = v) ∧
      (p.2 ≤ -T → F p = Kx ∧ w p = x) ∧ ((cornerCoord p).2 ≤ -T → F p = Ky ∧ w p = y)) :
    ∃ Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ), IsTrivialization u Ψ ∧
      ∀ z ∈ puncturedTriangle, Ψ z = toComplex (Ring.inverse (F (stripPoint z))) := by
  classical
  obtain ⟨Ψ, hΨd⟩ : ∃ Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ), ∀ z, Ψ z =
      if z ∈ puncturedTriangle then toComplex (Ring.inverse (F (stripPoint z)))
      else if z = Complex.I then toComplex (Ring.inverse Kv)
      else if z = -Complex.I then toComplex (Ring.inverse Kx)
      else toComplex (Ring.inverse Ky) := ⟨_, fun _ => rfl⟩
  refine ⟨Ψ, fun z₀ hz₀ => ?_, fun z hz => (hΨd z).trans (if_pos hz)⟩
  have huz : ∀ z ∈ puncturedTriangle,
      stripPoint z ∈ triangleStrip ∧ diskExtension u z = w (stripPoint z) := fun z hz => by
    obtain ⟨hp, hf⟩ := stripPoint_mem_triangleStrip (X := X) hz
    exact ⟨hp, (hf u).symm.trans (huw _ hp)⟩
  have hcongr : ∀ {x₀ a b : X} {K L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}, K = L → a = b →
      K.comp (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (chartAt (Fin d → ℂ) x₀).symm
          (chartAt (Fin d → ℂ) x₀ a) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) =
        L.comp (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (chartAt (Fin d → ℂ) x₀).symm
          (chartAt (Fin d → ℂ) x₀ b) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) := by
    rintro _ _ _ _ _ rfl rfl
    rfl
  have hcomp : ∀ {A : RealLinearMaps d}, IsUnit A → Commute A (mulI d) →
      (toComplex A).comp (toComplex (Ring.inverse A)) = ContinuousLinearMap.id ℂ (Fin d → ℂ) := by
    intro A hA hAI
    have hI' : ∀ u, Ring.inverse A (Complex.I • u) = Complex.I • Ring.inverse A u := fun u =>
      (DFunLike.congr_fun (mul_ringInverse_of_intertwines hA hAI.eq) u).symm
    refine ContinuousLinearMap.ext fun u => ?_
    rw [ContinuousLinearMap.comp_apply, toComplex_apply (fun u => DFunLike.congr_fun hAI.eq u),
      toComplex_apply hI']
    exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ hA) u
  -- at a vertex
  have hvertex : ∀ {K : RealLinearMaps d} {z₁ : X}, z₀ ∉ puncturedTriangle →
      Ψ z₀ = toComplex (Ring.inverse K) → diskExtension u z₀ = z₁ →
      (∀ᶠ z in 𝓝[puncturedTriangle] z₀,
        stripPoint z ∈ triangleStrip ∧ F (stripPoint z) = K ∧ w (stripPoint z) = z₁) →
      ∀ {z' z'' : ℂ}, z₀ ≠ z' → z₀ ≠ z'' →
      (∀ z ∈ closedBall (0 : ℂ) 1, z ∉ puncturedTriangle → z = z₀ ∨ z = z' ∨ z = z'') →
      (∃ Φ : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ), Φ.comp (Ψ z₀) = ContinuousLinearMap.id ℂ _) ∧
        ContinuousWithinAt (fun z => (Ψ z).comp
          (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
            (chartAt (Fin d → ℂ) (diskExtension u z₀)).symm
            (chartAt (Fin d → ℂ) (diskExtension u z₀) (diskExtension u z))))
          (closedBall 0 1) z₀ := by
    intro K z₁ hz₀p hK hu₀ hev z' z'' hne hne' hthree
    have hne0 : (𝓝[puncturedTriangle] z₀).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      have h1 : closedBall (0 : ℂ) 1 ⊆ closure (ball (0 : ℂ) 1) := by
        rw [closure_ball 0 one_ne_zero]
      refine closure_mono (show ball (0 : ℂ) 1 ⊆ puncturedTriangle from
        fun z hz => ⟨ball_subset_closedBall hz, fun h => ?_⟩) (h1 hz₀)
      have hn := mem_ball_zero_iff.1 hz
      rcases h with rfl | rfl | rfl <;> simp at hn
    refine ⟨?_, ?_⟩
    · obtain ⟨z, hz, hzK, -⟩ := hev.exists
      obtain ⟨hA, hAI⟩ := hF _ hz
      rw [hzK] at hA hAI
      exact ⟨toComplex K, hK ▸ hcomp hA hAI⟩
    · refine (show ContinuousWithinAt (fun _ : ℂ => (Ψ z₀).comp
          (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
            (chartAt (Fin d → ℂ) (diskExtension u z₀)).symm
            (chartAt (Fin d → ℂ) (diskExtension u z₀) (diskExtension u z₀)) :
              (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))) _ _ from
          continuousWithinAt_const).congr_of_eventuallyEq ?_ rfl
      filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_iff.1 hev),
        nhdsWithin_le_nhds (eventually_ne_nhds hne), nhdsWithin_le_nhds (eventually_ne_nhds hne'),
        self_mem_nhdsWithin] with z hz h1 h2 hzb
      by_cases hp : z ∈ puncturedTriangle
      · refine hcongr ?_ ?_
        · rw [hK, hΨd z, if_pos hp, (hz hp).2.1]
        · rw [(huz z hp).2, (hz hp).2.2, hu₀]
      · rcases hthree z hzb hp with rfl | rfl | rfl
        exacts [rfl, absurd rfl h1, absurd rfl h2]
  have hout : ∀ z ∈ closedBall (0 : ℂ) 1, z ∉ puncturedTriangle →
      z = -Complex.I ∨ z = -1 ∨ z = Complex.I := fun z hz hp => by
    by_contra h
    exact hp ⟨hz, h⟩
  by_cases hp : z₀ ∈ puncturedTriangle
  · obtain ⟨hp₀, hx0w⟩ := huz z₀ hp
    refine ⟨⟨toComplex (F (stripPoint z₀)), by
      rw [hΨd z₀, if_pos hp]; exact hcomp (hF _ hp₀).1 (hF _ hp₀).2⟩, ?_⟩
    set x₀ := diskExtension u z₀ with hx₀
    have hK : puncturedTriangle ∈ 𝓝[closedBall 0 1] z₀ :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
        ((Set.toFinite ({-Complex.I, -1, Complex.I} : Set ℂ)).isClosed.isOpen_compl.mem_nhds hp.2))
    have hσc : ContinuousWithinAt stripPoint puncturedTriangle z₀ :=
      (Complex.continuous_re.prodMk Complex.continuous_im).continuousAt.comp_continuousWithinAt
        ((continuousOn_stripInv.mono fun z hz =>
          ⟨hz.1, fun h' => hz.2 (by rcases h' with h' | h' <;> simp [h'])⟩) z₀ hp)
    set A : ℝ × ℝ → RealLinearMaps d := fun p =>
      (change d (w p) x₀ (w p)).restrictScalars ℝ * F p with hA
    have hmem0 : w (stripPoint z₀) ∈ dom d x₀ := by rw [← hx0w]; exact mem_chart_source _ _
    have hA0 : IsUnit (A (stripPoint z₀)) := by
      refine IsUnit.mul ?_ (hF _ hp₀).1
      rw [← hx0w, change_self (mem_chart_source _ x₀)]
      exact isUnit_one
    have hAc : ContinuousWithinAt (fun z => toComplex (Ring.inverse (A (stripPoint z))))
        puncturedTriangle z₀ := by
      obtain ⟨U, hU⟩ := hA0
      have hi : ContinuousAt Ring.inverse (A (stripPoint z₀)) :=
        hU ▸ NormedRing.inverse_continuousAt U
      exact (continuous_toComplex.continuousAt.comp hi).comp_continuousWithinAt
        (f := fun z => A (stripPoint z))
        ((hFc x₀ _ hp₀ hmem0).comp hσc fun z hz => (huz z hz).1)
    refine (hAc.mono_of_mem_nhdsWithin hK).congr_of_eventuallyEq_of_mem ?_ hz₀
    have hnear : ∀ᶠ z in 𝓝[closedBall (0 : ℂ) 1] z₀, diskExtension u z ∈ dom d x₀ :=
      (MultiplicityUnique.continuousOn_diskExtension u z₀ hz₀).preimage_mem_nhdsWithin
        ((chartAt (Fin d → ℂ) _).open_source.mem_nhds (mem_chart_source _ _))
    filter_upwards [hK, hnear] with z hz hzx
    obtain ⟨hzp, hzw⟩ := huz z hz
    rw [hzw] at hzx ⊢
    obtain ⟨hFu, hFI⟩ := hF _ hzp
    set p := stripPoint z
    have hC : (change d (w p) x₀ (w p)).comp (change d x₀ (w p) (w p)) =
        ContinuousLinearMap.id ℂ (Fin d → ℂ) := by
      rw [change_comp hzx (mem_chart_source _ _) hzx, change_self hzx]
    have hC' : (change d x₀ (w p) (w p)).comp (change d (w p) x₀ (w p)) =
        ContinuousLinearMap.id ℂ (Fin d → ℂ) := by
      rw [change_comp (mem_chart_source _ _) hzx (mem_chart_source _ _),
        change_self (mem_chart_source _ _)]
    have hAu : IsUnit (A p) := by
      refine IsUnit.mul (ContinuousLinearMap.isUnit_iff_bijective.2 ⟨fun v v' h => ?_,
        fun v => ⟨_, DFunLike.congr_fun hC v⟩⟩) hFu
      have := congrArg (change d x₀ (w p) (w p)) h
      exact (DFunLike.congr_fun hC' v).symm.trans (this.trans (DFunLike.congr_fun hC' v'))
    have hAI : Commute (A p) (mulI d) := by
      refine Commute.mul_left ?_ hFI
      exact ContinuousLinearMap.ext fun v => map_smul (change d (w p) x₀ (w p)) _ v
    have hI1 : ∀ v, Ring.inverse (A p) (Complex.I • v) = Complex.I • Ring.inverse (A p) v :=
      fun v => (DFunLike.congr_fun (mul_ringInverse_of_intertwines hAu hAI.eq) v).symm
    have hI2 : ∀ v, Ring.inverse (F p) (Complex.I • v) = Complex.I • Ring.inverse (F p) v :=
      fun v => (DFunLike.congr_fun (mul_ringInverse_of_intertwines hFu hFI.eq) v).symm
    rw [mfderiv_chartAt_symm hzx]
    simp only [hΨd z, if_pos hz]
    refine ContinuousLinearMap.ext fun v => ?_
    rw [toComplex_apply hI1, ContinuousLinearMap.comp_apply, toComplex_apply hI2]
    apply (ContinuousLinearMap.isUnit_iff_bijective.1 hAu).1
    have e : ∀ y, F p (Ring.inverse (F p) y) = y := fun y =>
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ hFu) y
    have e' : A p (Ring.inverse (A p) v) = v :=
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ hAu) v
    rw [e']
    change change d (w p) x₀ (w p)
      (F p (Ring.inverse (F p) (change d x₀ (w p) (w p) v))) = v
    rw [e]
    exact DFunLike.congr_fun hC v
  · obtain ⟨ev, ex, ey⟩ := eventually_deep T
    have hnI : (-Complex.I : ℂ) ≠ Complex.I ∧ (-1 : ℂ) ≠ Complex.I ∧ (-1 : ℂ) ≠ -Complex.I :=
      ⟨fun e => by have h := congrArg Complex.im e; norm_num at h, by simp [Complex.ext_iff],
        by simp [Complex.ext_iff]⟩
    have hue : diskExtension u z₀ = u ⟨z₀, hz₀⟩ := dif_pos hz₀
    rcases hout z₀ hz₀ hp with rfl | rfl | rfl
    · exact hvertex hp (by rw [hΨd, if_neg hp, if_neg hnI.1, if_pos rfl])
        (hue.trans (hu.1 _ rfl)) (ex.mono fun z hz => ⟨hz.1, (hend _ hz.1).2.1 hz.2⟩)
        hnI.2.2.symm hnI.1 fun z hz hzp => hout z hz hzp
    · exact hvertex hp (by rw [hΨd, if_neg hp, if_neg hnI.2.1, if_neg hnI.2.2])
        (hue.trans (hu.2.1 _ rfl)) (ey.mono fun z hz => ⟨hz.1, (hend _ hz.1).2.2 hz.2⟩)
        hnI.2.2 hnI.2.1 fun z hz hzp => by
          rcases hout z hz hzp with h | h | h
          exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]
    · exact hvertex hp (by rw [hΨd, if_neg hp, if_pos rfl])
        (hue.trans (hu.2.2.1 _ rfl)) (ev.mono fun z hz => ⟨hz.1, (hend _ hz.1).1 hz.2⟩)
        hnI.1.symm hnI.2.1.symm fun z hz hzp => by
          rcases hout z hz hzp with h | h | h
          exacts [Or.inr (Or.inl h), Or.inr (Or.inr h), Or.inl h]

variable {a b c : Fin d → Circle → S}

include hq hfib hbij in
/-- **The index of a triangle from the changes of argument.** -/
theorem pi_mul_triangleIndex_eq_of_frame (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (hF : ∀ p ∈ triangleStrip, IsUnit (F p) ∧ Commute (F p) (mulI d))
    (hFc : ∀ x₀, ∀ p ∈ triangleStrip, w p ∈ dom d x₀ →
      ContinuousWithinAt (fun p' => (change d (w p') x₀ (w p')).restrictScalars ℝ * F p')
        triangleStrip p)
    (hend : ∀ p ∈ triangleStrip, (T ≤ p.2 → F p = Kv ∧ w p = v) ∧
      (p.2 ≤ -T → F p = Kx ∧ w p = x) ∧ ((cornerCoord p).2 ≤ -T → F p = Ky ∧ w p = y))
    {Fa F' : ℝ → Submodule ℝ (Fin d → ℂ)}
    (h₁ : ∀ t, ∃ σ : Fin d → Circle, q (fun i => a i (σ i)) = w (1, t) ∧
      ∀ u, u ∈ Fa t ↔ ∃ δ : Fin d → ℝ, torusVector q a σ (fun k => (δ k : ℂ)) = F (1, t) u)
    (hlow : ∀ t < (0 : ℝ), ∃ σ : Fin d → Circle, q (fun i => b i (σ i)) = w (0, t) ∧
      ∀ u, u ∈ F' t ↔ ∃ δ : Fin d → ℝ, torusVector q b σ (fun k => (δ k : ℂ)) = F (0, t) u)
    (hup : ∀ t : ℝ, 0 < t → ∃ σ : Fin d → Circle, q (fun i => c i (σ i)) = w (0, t) ∧
      ∀ u, u ∈ F' t ↔ ∃ δ : Fin d → ℝ, torusVector q c σ (fun k => (δ k : ℂ)) = F (0, t) u)
    {aa ab ac : ℝ} (haa : IsArgumentChange Fa aa)
    (hab' : IsArgumentChange (fun s => F' (-Real.exp (-s))) ab)
    (hac' : IsArgumentChange (fun s => F' (Real.exp s)) ac)
    (hu : IsWhitneyTriangle (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k)) x y v u)
    (huw : ∀ p ∈ triangleStrip, stripForm u p = w p) {Θx Θy Θv : ℝ}
    (hΘx : IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) x Θx)
    (hΘy : IsCornerAngle q (fun k => range (b k)) (fun k => range (c k)) y Θy)
    (hΘv : IsCornerAngle q (fun k => range (a k)) (fun k => range (c k)) v Θv) {μ : ℤ}
    (hμ : HasTriangleIndex q (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      x y v u μ) :
    π * μ = aa - ab - ac + Θv - Θx - Θy := by
  obtain ⟨Ψ, hΨ, hΨp⟩ := exists_trivialization_of_frame hu huw hF hFc hend
  have hm : ∀ {s t : ℝ}, s = 0 ∨ s = 1 → (s = 0 → t ≠ 0) →
      ((s, t) : ℝ × ℝ) ∈ triangleStrip := fun {s t} hs ht => by
    refine ⟨⟨by rcases hs with rfl | rfl <;> simp, trivial⟩, fun h => ?_⟩
    simp only [mem_singleton_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
    exact ht h.1 h.2
  have hneg : ∀ s : ℝ, -Real.exp (-s) < 0 := fun s => neg_lt_zero.2 (Real.exp_pos _)
  obtain ⟨φa, ba, ea, hφa, hba, hea, haeq, hta⟩ := exists_edge_argument hq hfib hbij ha
    (P := fun t => w (1, t)) (A := fun t => F (1, t))
    (fun t => hF _ (hm (Or.inr rfl) fun h => absurd h one_ne_zero)) h₁ haa
  obtain ⟨φb, bb, eb, hφb, hbb, heb, hbeq, htb⟩ := exists_edge_argument hq hfib hbij hb
    (P := fun s => w (0, -Real.exp (-s))) (A := fun s => F (0, -Real.exp (-s)))
    (fun s => hF _ (hm (Or.inl rfl) fun _ => (hneg s).ne)) (fun s => hlow _ (hneg s)) hab'
  obtain ⟨φc, bc, ec, hφc, hbc', hec, hceq, htc⟩ := exists_edge_argument hq hfib hbij hc
    (P := fun s => w (0, Real.exp s)) (A := fun s => F (0, Real.exp s))
    (fun s => hF _ (hm (Or.inl rfl) fun _ => (Real.exp_pos s).ne'))
    (fun s => hup _ (Real.exp_pos s)) hac'
  obtain ⟨ψc, hψc, hψc0, hψcl⟩ := exists_extension_log hφc hec
  obtain ⟨ψb, hψb, hψb0, hψbl⟩ := exists_extension_log (hφb.comp continuous_neg)
    (hbb.comp tendsto_neg_atBot_atTop)
  obtain ⟨φ, hφd⟩ : ∃ φ : ℂ → ℝ, ∀ z, φ z = z.re * φa z.im + (1 - z.re) *
      ((1 + z.im / ‖z‖) / 2 * ψc z.im + (1 - (1 + z.im / ‖z‖) / 2) * ψb (-z.im)) :=
    ⟨_, fun _ => rfl⟩
  have hφc' : ContinuousOn φ puncturedStrip := by
    refine ContinuousOn.congr ?_ fun z _ => hφd z
    have hq' : ContinuousOn (fun z : ℂ => z.im / ‖z‖) puncturedStrip :=
      Complex.continuous_im.continuousOn.div continuous_norm.continuousOn
        fun z hz => norm_ne_zero_iff.2 hz.2
    fun_prop
  have hone : ∀ t : ℝ, φ (1 + t * Complex.I) = φa t := fun t => by simp [hφd]
  have hpos : ∀ t : ℝ, 0 < t → φ (t * Complex.I) = ψc t := fun t ht => by
    simp [hφd, abs_of_pos ht, ht.ne']
  have hneg' : ∀ t : ℝ, t < 0 → φ (t * Complex.I) = ψb (-t) := fun t ht => by
    simp [hφd, abs_of_neg ht, ht.ne]
  have hsp : ∀ z ∈ puncturedStrip, stripMap z ∈ puncturedTriangle ∧
      stripPoint (stripMap z) = (z.re, z.im) ∧
      diskExtension u (stripMap z) = w (z.re, z.im) := fun z hz => by
    have hp : ((z.re, z.im) : ℝ × ℝ) ∈ triangleStrip := by
      refine ⟨⟨hz.1, trivial⟩, fun h => hz.2 ?_⟩
      simp only [mem_singleton_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
      exact Complex.ext h.1 h.2
    have he : stripMap z = trianglePoint (z.re, z.im) := by
      simp [trianglePoint, Complex.re_add_im]
    refine ⟨he ▸ trianglePoint_mem hp, ?_, ?_⟩
    · simp [stripPoint, stripInv_stripMap hz.1]
    · rw [← huw _ hp, stripForm, Complex.re_add_im]
  have key := pi_mul_triangleIndex_eq hq hfib hbij ha hb hc hab hbc hac hu hΘx hΘy hΘv hμ hΨ hφc'
    (o₀ := bc) (o₁ := ba) (x₀ := eb) (x₁ := ea) (y₀ := ec) (y₁ := bb)
    (fun z hz hre σ hσ => by
      obtain ⟨hzp, hzs, hzw⟩ := hsp z hz
      rw [hΨp _ hzp, hzs, hre]
      conv_lhs => rw [show z = 1 + z.im * Complex.I from Complex.ext (by simp [hre]) (by simp),
        hone]
      exact hta _ σ (hσ.trans (by rw [hzw, hre])))
    (fun z hz hre him σ hσ => by
      obtain ⟨hzp, hzs, hzw⟩ := hsp z hz
      have e : z = z.im * Complex.I := Complex.ext (by simp [hre]) (by simp)
      rw [hΨp _ hzp, hzs, hre]
      conv_lhs => rw [e, hpos _ him, hψcl _ him]
      have h := htc (Real.log z.im) σ (hσ.trans (by rw [hzw, hre, Real.exp_log him]))
      rwa [Real.exp_log him] at h)
    (fun z hz hre him σ hσ => by
      obtain ⟨hzp, hzs, hzw⟩ := hsp z hz
      have e : z = z.im * Complex.I := Complex.ext (by simp [hre]) (by simp)
      have hexp : -Real.exp (-(-Real.log (-z.im))) = z.im := by
        rw [neg_neg, Real.exp_log (neg_pos.2 him), neg_neg]
      rw [hΨp _ hzp, hzs, hre]
      conv_lhs => rw [e, hneg' _ him, hψbl _ (neg_pos.2 him), Function.comp_apply]
      have h := htb (-Real.log (-z.im)) σ (hσ.trans (by rw [hzw, hre, hexp]))
      rwa [hexp] at h)
    ((hbc'.comp Real.tendsto_log_atTop).congr' (by
      filter_upwards [eventually_gt_atTop 0] with t ht
      exact ((hpos t ht).trans (hψcl t ht)).symm))
    (hba.congr fun t => (hone t).symm)
    ((heb.comp (tendsto_neg_atTop_atBot.comp
      (Real.tendsto_log_atTop.comp tendsto_neg_atBot_atTop))).congr' (by
      filter_upwards [eventually_lt_atBot 0] with t ht
      rw [hneg' t ht, hψbl _ (neg_pos.2 ht)]
      rfl))
    (hea.congr fun t => (hone t).symm)
    (by
      set τ : ℝ → ℝ := fun t => -Real.log (1 - Real.exp (π * t)) / π with hτd
      have h0 : Tendsto τ atBot (𝓝 0) := by
        have h1 : Tendsto (fun t => Real.exp (π * t)) atBot (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot Real.pi_pos)
        have h2 : ContinuousAt (fun e => -Real.log (1 - e) / π) 0 :=
          ((Real.continuousAt_log (by simp)).comp (by fun_prop)).neg.div_const _
        simpa [hτd, Function.comp_def] using h2.tendsto.comp h1
      refine ((hψc0 ▸ hψc.tendsto 0).comp h0).congr' ?_
      filter_upwards [eventually_lt_atBot 0] with t ht
      have hlt : Real.exp (π * t) < 1 :=
        Real.exp_lt_one_iff.2 (mul_neg_of_pos_of_neg Real.pi_pos ht)
      have hτ : 0 < τ t := div_pos (neg_pos.2 (Real.log_neg (sub_pos.2 hlt)
        (by linarith [Real.exp_pos (π * t)]))) Real.pi_pos
      show ψc (τ t) = φ (cornerInv 0 (t * Complex.I))
      rw [← hpos _ hτ, cornerInv_imaginary t hlt.le])
    (by
      set τ : ℝ → ℝ := fun t => -Real.log (1 + Real.exp (π * t)) / π with hτd
      have h0 : Tendsto τ atBot (𝓝 0) := by
        have h1 : Tendsto (fun t => Real.exp (π * t)) atBot (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot Real.pi_pos)
        have h2 : ContinuousAt (fun e => -Real.log (1 + e) / π) 0 :=
          ((Real.continuousAt_log (by simp)).comp (by fun_prop)).neg.div_const _
        simpa [hτd, Function.comp_def] using h2.tendsto.comp h1
      have h1 : Tendsto (fun s => ψb (-s)) (𝓝 0) (𝓝 bb) := by
        have h := (hψb.comp continuous_neg).tendsto 0
        simpa [Function.comp_def, hψb0] using h
      refine (h1.comp h0).congr' (Eventually.of_forall fun t => ?_)
      have hτ : τ t < 0 := div_neg_of_neg_of_pos
        (neg_neg_of_pos (Real.log_pos (lt_add_of_pos_right 1 (Real.exp_pos _)))) Real.pi_pos
      show ψb (-τ t) = φ (cornerInv 0 (1 + t * Complex.I))
      rw [← hneg' _ hτ, cornerInv_one_add t])
  rw [key, haeq, hbeq, hceq]
  ring

end FloerAnalysis.Polygon
