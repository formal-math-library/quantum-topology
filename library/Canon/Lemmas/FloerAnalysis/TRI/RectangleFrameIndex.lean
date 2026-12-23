/-
The index of a rectangle from the changes of argument in a frame along the strip.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleGauge
import Canon.Lemmas.FloerAnalysis.TRI.RectangleIndex
import Canon.Lemmas.FloerAnalysis.TRI.RectangleModels
import Canon.Lemmas.FloerAnalysis.TRI.RectangleZeroSection
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFrameIndex

/-!
# The index of a rectangle read in a frame

Let a rectangle be a map of the strip without its two punctures with a continuous complex frame
along it, both constant deep in the four ends.  The inverse of the frame is a trivialisation of the
rectangle, in which the tangent spaces of the tori are the four edge paths of totally real
subspaces, so `π μ` is the signed sum of the four changes of argument and the corner angles.

## Main results

* `FloerAnalysis.Polygon.exists_rectangle_trivialization_of_frame`: the trivialisation.
* `FloerAnalysis.Polygon.pi_mul_rectangleIndex_eq_of_frame`: the index.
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

/-- The height in the strip of the point of the circle at the angle `s`. -/
def arcHeight (s : ℝ) : ℝ :=
  (stripInv (Complex.exp (s * Complex.I))).im

/-- On the right arc the point is `1 + it`, on the left one `it`, where `tanh (π t)` is the sine
of the angle; the height is continuous there, with infinite limits at the two ends. -/
theorem arcHeight_spec :
    (∀ s ∈ Ioo (-(π / 2)) (π / 2),
      stripPoint (Complex.exp (s * Complex.I)) = (1, arcHeight s)) ∧
    (∀ s ∈ Ioo (π / 2) (3 * π / 2),
      stripPoint (Complex.exp (s * Complex.I)) = (0, arcHeight s) ∧
        Real.tanh (π * arcHeight s) = Real.sin s) ∧
    ContinuousOn arcHeight (Ioo (-(π / 2)) (π / 2)) ∧
    ContinuousOn arcHeight (Ioo (π / 2) (3 * π / 2)) ∧
    (Tendsto arcHeight (𝓝[>] (-(π / 2))) atBot ∧ Tendsto arcHeight (𝓝[<] (π / 2)) atTop) ∧
      Tendsto arcHeight (𝓝[>] (π / 2)) atTop ∧ Tendsto arcHeight (𝓝[<] (3 * π / 2)) atBot := by
  have hπ := Real.pi_pos
  have hexp : Continuous fun s : ℝ => Complex.exp (s * Complex.I) := by fun_prop
  have hn : ∀ s : ℝ, ‖Complex.exp (s * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have hre : ∀ s : ℝ, (Complex.exp (s * Complex.I)).re = Real.cos s :=
    Complex.exp_ofReal_mul_I_re
  have hne : ∀ s : ℝ, Real.cos s ≠ 0 → Complex.exp (s * Complex.I) ≠ -Complex.I ∧
      Complex.exp (s * Complex.I) ≠ Complex.I := fun s hc =>
    ⟨fun e => hc (by rw [← hre, e]; simp), fun e => hc (by rw [← hre, e]; simp)⟩
  have hr : ∀ s ∈ Ioo (-(π / 2)) (π / 2), 0 < Real.cos s := fun s hs =>
    Real.cos_pos_of_mem_Ioo hs
  have hl : ∀ s ∈ Ioo (π / 2) (3 * π / 2), Real.cos s < 0 := fun s hs =>
    Real.cos_neg_of_pi_div_two_lt_of_lt hs.1 (by linarith [hs.2])
  have hcont : ∀ {K : Set ℝ}, (∀ s ∈ K, Real.cos s ≠ 0) → ContinuousOn arcHeight K := fun hK =>
    Complex.continuous_im.comp_continuousOn (continuousOn_stripInv.comp hexp.continuousOn
      fun s hs => ⟨mem_closedBall_zero_iff.2 (hn s).le,
        by simp [(hne s (hK s hs)).1, (hne s (hK s hs)).2]⟩)
  have eI : Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    apply Complex.ext <;> simp
  have eN : Complex.exp (((-(π / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]
  have eN' : Complex.exp (((3 * π / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [show (3 * π / 2 : ℝ) = -(π / 2) + 2 * π by ring, exp_add_two_pi, eN]
  have htop : ∀ {s₀ : ℝ} {l : Filter ℝ}, l ≤ 𝓝 s₀ →
      Complex.exp ((s₀ : ℂ) * Complex.I) = Complex.I → (∀ᶠ s in l, Real.cos s ≠ 0) →
      Tendsto arcHeight l atTop := fun hl' he hne' => by
    have h := tendsto_stripInv_inv_mul_atTop one_ne_zero
    simp only [inv_one, one_mul, norm_one] at h
    refine h.comp (tendsto_nhdsWithin_iff.2 ⟨?_, hne'.mono fun s hs =>
      ⟨mem_closedBall_zero_iff.2 (hn s).le, (hne s hs).2⟩⟩)
    have h' := (hexp.tendsto _).mono_left hl'
    rwa [he] at h'
  have hbot : ∀ {s₀ : ℝ} {l : Filter ℝ}, l ≤ 𝓝 s₀ →
      Complex.exp ((s₀ : ℂ) * Complex.I) = -Complex.I → (∀ᶠ s in l, Real.cos s ≠ 0) →
      Tendsto arcHeight l atBot := fun hl' he hne' => by
    have h := tendsto_stripInv_inv_mul_atBot one_ne_zero
    simp only [inv_one, one_mul] at h
    refine h.comp (tendsto_nhdsWithin_iff.2 ⟨?_, hne'.mono fun s hs => (hne s hs).1⟩)
    have h' := (hexp.tendsto _).mono_left hl'
    rwa [he] at h'
  have hpt : ∀ {s r : ℝ}, stripInv (Complex.exp (s * Complex.I)) = r + arcHeight s * Complex.I →
      stripPoint (Complex.exp (s * Complex.I)) = (r, arcHeight s) := fun h => by
    simp [stripPoint, h]
  refine ⟨fun s hs => hpt ?_, fun s hs => ?_, hcont fun s hs => (hr s hs).ne',
    hcont fun s hs => (hl s hs).ne, ⟨hbot nhdsWithin_le_nhds eN ?_, htop nhdsWithin_le_nhds eI ?_⟩,
    htop nhdsWithin_le_nhds eI ?_, hbot nhdsWithin_le_nhds eN' ?_⟩
  · obtain ⟨-, h | h⟩ := stripInv_of_norm_eq_one (hn s) (hne s (hr s hs).ne').1
      (hne s (hr s hs).ne').2
    · exact h.2
    · exact absurd (hre s ▸ h.1) (hr s hs).not_gt
  · obtain ⟨hback, h | h⟩ := stripInv_of_norm_eq_one (hn s) (hne s (hl s hs).ne).1
      (hne s (hl s hs).ne).2
    · exact absurd (hre s ▸ h.1) (hl s hs).not_gt
    · refine ⟨hpt (by simpa [arcHeight] using h.2), ?_⟩
      rw [← im_stripMap_mul_I, ← Complex.exp_ofReal_mul_I_im]
      conv_rhs => rw [← hback, h.2]
      rfl
  · filter_upwards [Ioo_mem_nhdsGT (neg_lt_self (div_pos hπ zero_lt_two) : -(π / 2) < π / 2)] with s
      hs using (hr s hs).ne'
  · filter_upwards [Ioo_mem_nhdsLT (by linarith : -(π / 2) < π / 2)] with s hs using (hr s hs).ne'
  · filter_upwards [Ioo_mem_nhdsGT (by linarith : π / 2 < 3 * π / 2)] with s hs using (hl s hs).ne
  · filter_upwards [Ioo_mem_nhdsLT (by linarith : π / 2 < 3 * π / 2)] with s hs using (hl s hs).ne

/-- The left arc is cut by the two left vertices of the rectangle of height `h` into three, on
which the height is above `h`, between `0` and `h` and below `0`. -/
theorem arcHeight_cut {h : ℝ} (hh : 0 < h) :
    (π / 2 < π - Real.arcsin (Real.tanh (π * h)) ∧ π - Real.arcsin (Real.tanh (π * h)) < π) ∧
      arcHeight (π - Real.arcsin (Real.tanh (π * h))) = h ∧ arcHeight π = 0 ∧
      (∀ s ∈ Ioo (π / 2) (π - Real.arcsin (Real.tanh (π * h))), h < arcHeight s) ∧
      (∀ s ∈ Ioo (π - Real.arcsin (Real.tanh (π * h))) π, arcHeight s ∈ Ioo 0 h) ∧
      ∀ s ∈ Ioo π (3 * π / 2), arcHeight s < 0 := by
  obtain ⟨-, hleft, -⟩ := arcHeight_spec
  obtain ⟨-, hm0, hm1⟩ := tanh_heights hh
  set m := Real.tanh (π * h) with hm
  have hπ := Real.pi_pos
  have ha0 : 0 < Real.arcsin m := Real.arcsin_pos.2 hm0
  have ha1 : Real.arcsin m < π / 2 := Real.arcsin_lt_pi_div_two.2 hm1
  have hlt : ∀ {a b : ℝ}, Real.tanh (π * a) < Real.tanh (π * b) → a < b := fun h' =>
    lt_of_mul_lt_mul_left (strictMono_tanh.lt_iff_lt.1 h') hπ.le
  have hinj : ∀ {a b : ℝ}, Real.tanh (π * a) = Real.tanh (π * b) → a = b := fun h' =>
    mul_left_cancel₀ hπ.ne' (strictMono_tanh.injective h')
  refine ⟨⟨by linarith, sub_lt_self _ ha0⟩, hinj ?_, hinj ?_, fun s hs => hlt ?_, fun s hs =>
      ⟨hlt ?_,
    hlt ?_⟩, fun s hs => hlt ?_⟩
  · rw [(hleft _ ⟨by linarith, by linarith⟩).2, Real.sin_pi_sub,
      Real.sin_arcsin (le_trans (by norm_num) hm0.le) hm1.le]
  · rw [(hleft _ ⟨by linarith, by linarith⟩).2, Real.sin_pi, mul_zero, Real.tanh_zero]
  · rw [(hleft s ⟨hs.1, by linarith [hs.2]⟩).2, ← Real.sin_pi_sub s, ← hm]
    exact (Real.arcsin_lt_iff_lt_sin ⟨le_trans (by norm_num) hm0.le, hm1.le⟩
      ⟨by linarith [hs.2], by linarith [hs.1]⟩).1 (lt_sub_comm.1 hs.2)
  · rw [mul_zero, Real.tanh_zero, (hleft s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) hs.2
  · rw [(hleft s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2, ← Real.sin_pi_sub s, ← hm]
    exact (Real.lt_arcsin_iff_sin_lt ⟨by linarith [hs.2], (sub_le_comm.1 hs.1.le).trans ha1.le⟩
      ⟨le_trans (by norm_num) hm0.le, hm1.le⟩).1 (sub_lt_comm.1 hs.1)
  · rw [mul_zero, Real.tanh_zero, (hleft s ⟨by linarith [hs.1], hs.2⟩).2, ← Real.sin_sub_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hs.2]) (by linarith [hs.1])

variable {d : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] {q : (Fin d → S) → X}
  (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
  (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
  (hbij : ∀ p : Fin d → S, Function.Injective p →
    Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p))

variable {h : ℝ} {x y z v : X} {w : ℝ × ℝ → X} {F : ℝ × ℝ → RealLinearMaps d}
  {K : Fin 4 → RealLinearMaps d} {T : ℝ} {u : C(closedBall (0 : ℂ) 1, X)}

/-- A frame along a rectangle that is constant deep in the four ends gives a trivialisation. -/
theorem exists_rectangle_trivialization_of_frame
    (huw : ∀ p ∈ rectangleStrip h, stripForm u p = w p)
    (hF : ∀ p ∈ rectangleStrip h, IsUnit (F p) ∧ Commute (F p) (mulI d))
    (hFc : ∀ x₀, ∀ p ∈ rectangleStrip h, w p ∈ dom d x₀ →
      ContinuousWithinAt (fun p' => (change d (w p') x₀ (w p')).restrictScalars ℝ * F p')
        (rectangleStrip h) p)
    (hend : ∀ k, ∀ p ∈ rectangleStrip h, (rectangleEndCoord h k p).2 ≤ -T →
      F p = K k ∧ w p = ![x, y, z, v] k) :
    ∃ Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ), IsTrivialization u Ψ ∧
      ∀ ζ ∈ closedBall (0 : ℂ) 1 \ rectangleCorners h,
        Ψ ζ = toComplex (Ring.inverse (F (stripPoint ζ))) := by
  classical
  set P := closedBall (0 : ℂ) 1 \ rectangleCorners h with hP
  have hfin : (rectangleCorners h).Finite := rectangleCorners_eq h ▸ Set.finite_range _
  obtain ⟨Ψ, hΨd⟩ : ∃ Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ), ∀ ζ, Ψ ζ =
      if ζ ∈ P then toComplex (Ring.inverse (F (stripPoint ζ)))
      else if ζ = rectangleCorner h 0 then toComplex (Ring.inverse (K 0))
      else if ζ = rectangleCorner h 1 then toComplex (Ring.inverse (K 1))
      else if ζ = rectangleCorner h 2 then toComplex (Ring.inverse (K 2))
      else toComplex (Ring.inverse (K 3)) := ⟨_, fun _ => rfl⟩
  refine ⟨Ψ, fun z₀ hz₀ => ?_, fun ζ hζ => (hΨd ζ).trans (if_pos hζ)⟩
  have huz : ∀ ζ ∈ P, stripPoint ζ ∈ rectangleStrip h ∧
      diskExtension u ζ = w (stripPoint ζ) := fun ζ hζ => by
    obtain ⟨hp, -, hf⟩ := stripPoint_mem_rectangleStrip (X := X) hζ
    exact ⟨hp, (hf u).symm.trans (huw _ hp)⟩
  have hcomp : ∀ {A : RealLinearMaps d}, IsUnit A → Commute A (mulI d) →
      (toComplex A).comp (toComplex (Ring.inverse A)) = ContinuousLinearMap.id ℂ (Fin d → ℂ) := by
    intro A hA hAI
    have hI' : ∀ u, Ring.inverse A (Complex.I • u) = Complex.I • Ring.inverse A u := fun u =>
      (DFunLike.congr_fun (mul_ringInverse_of_intertwines hA hAI.eq) u).symm
    refine ContinuousLinearMap.ext fun u => ?_
    rw [ContinuousLinearMap.comp_apply, toComplex_apply (fun u => DFunLike.congr_fun hAI.eq u),
      toComplex_apply hI']
    exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ hA) u
  by_cases hp : z₀ ∈ P
  · obtain ⟨hp₀, hx0w⟩ := huz z₀ hp
    refine ⟨⟨toComplex (F (stripPoint z₀)), by
      rw [hΨd z₀, if_pos hp]; exact hcomp (hF _ hp₀).1 (hF _ hp₀).2⟩, ?_⟩
    set x₀ := diskExtension u z₀ with hx₀
    have hK : P ∈ 𝓝[closedBall 0 1] z₀ :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hfin.isClosed.isOpen_compl.mem_nhds hp.2))
    have hσc : ContinuousWithinAt stripPoint P z₀ :=
      (Complex.continuous_re.prodMk Complex.continuous_im).continuousAt.comp_continuousWithinAt
        ((continuousOn_stripInv.mono fun ζ hζ =>
          ⟨hζ.1, fun h' => hζ.2 (pair_subset_rectangleCorners h h')⟩) z₀ hp)
    set A : ℝ × ℝ → RealLinearMaps d := fun p =>
      (change d (w p) x₀ (w p)).restrictScalars ℝ * F p with hA
    have hmem0 : w (stripPoint z₀) ∈ dom d x₀ := by rw [← hx0w]; exact mem_chart_source _ _
    have hA0 : IsUnit (A (stripPoint z₀)) := by
      refine IsUnit.mul ?_ (hF _ hp₀).1
      rw [← hx0w, change_self (mem_chart_source _ x₀)]
      exact isUnit_one
    have hAc : ContinuousWithinAt (fun ζ => toComplex (Ring.inverse (A (stripPoint ζ)))) P z₀ := by
      obtain ⟨U, hU⟩ := hA0
      have hi : ContinuousAt Ring.inverse (A (stripPoint z₀)) :=
        hU ▸ NormedRing.inverse_continuousAt U
      exact (continuous_toComplex.continuousAt.comp hi).comp_continuousWithinAt
        (f := fun ζ => A (stripPoint ζ))
        ((hFc x₀ _ hp₀ hmem0).comp hσc fun ζ hζ => (huz ζ hζ).1)
    refine (hAc.mono_of_mem_nhdsWithin hK).congr_of_eventuallyEq_of_mem ?_ hz₀
    have hnear : ∀ᶠ ζ in 𝓝[closedBall (0 : ℂ) 1] z₀, diskExtension u ζ ∈ dom d x₀ :=
      (MultiplicityUnique.continuousOn_diskExtension u z₀ hz₀).preimage_mem_nhdsWithin
        ((chartAt (Fin d → ℂ) _).open_source.mem_nhds (mem_chart_source _ _))
    filter_upwards [hK, hnear] with ζ hζ hζx
    obtain ⟨hζp, hζw⟩ := huz ζ hζ
    rw [hζw] at hζx ⊢
    obtain ⟨hFu, hFI⟩ := hF _ hζp
    set p := stripPoint ζ
    have hC : (change d (w p) x₀ (w p)).comp (change d x₀ (w p) (w p)) =
        ContinuousLinearMap.id ℂ (Fin d → ℂ) := by
      rw [change_comp hζx (mem_chart_source _ _) hζx, change_self hζx]
    have hC' : (change d x₀ (w p) (w p)).comp (change d (w p) x₀ (w p)) =
        ContinuousLinearMap.id ℂ (Fin d → ℂ) := by
      rw [change_comp (mem_chart_source _ _) hζx (mem_chart_source _ _),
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
    rw [mfderiv_chartAt_symm hζx]
    simp only [hΨd ζ, if_pos hζ]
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
  · obtain ⟨k, hk⟩ : z₀ ∈ range (rectangleCorner h) := by
      rw [← rectangleCorners_eq]
      by_contra h'
      exact hp ⟨hz₀, h'⟩
    obtain ⟨k, hk, hK₀⟩ : ∃ k, rectangleCorner h k = z₀ ∧ Ψ z₀ = toComplex (Ring.inverse (K k)) := by
      rw [hΨd, if_neg hp]
      split_ifs with e0 e1 e2
      exacts [⟨0, e0.symm, rfl⟩, ⟨1, e1.symm, rfl⟩, ⟨2, e2.symm, rfl⟩,
        ⟨3, by fin_cases k <;> first | exact absurd hk.symm ‹_› | exact hk, rfl⟩]
    have hev : ∀ᶠ ζ in 𝓝[P] z₀, stripPoint ζ ∈ rectangleStrip h ∧
        F (stripPoint ζ) = K k ∧ w (stripPoint ζ) = ![x, y, z, v] k :=
      hk ▸ (eventually_rectangle_deep k T).mono fun ζ hζ => ⟨hζ.1, hend k _ hζ.1 hζ.2⟩
    have hne0 : (𝓝[P] z₀).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      have h1 : closedBall (0 : ℂ) 1 ⊆ closure (ball (0 : ℂ) 1) := by
        rw [closure_ball 0 one_ne_zero]
      exact closure_mono (show ball (0 : ℂ) 1 ⊆ P from fun ζ hζ => ⟨ball_subset_closedBall hζ,
        disjoint_left.1 (disjoint_ball_rectangleCorners h) hζ⟩) (h1 hz₀)
    refine ⟨?_, ?_⟩
    · obtain ⟨ζ, hζ, hζK, -⟩ := hev.exists
      obtain ⟨hA, hAI⟩ := hF _ hζ
      rw [hζK] at hA hAI
      exact ⟨toComplex (K k), hK₀ ▸ hcomp hA hAI⟩
    · have hu₀ : diskExtension u z₀ = ![x, y, z, v] k := by
        have hl : Tendsto (diskExtension u) (𝓝[P] z₀) (𝓝 (diskExtension u z₀)) :=
          ((MultiplicityUnique.continuousOn_diskExtension u) z₀ hz₀).mono sdiff_subset
        refine tendsto_nhds_unique hl (tendsto_nhds_of_eventually_eq ?_)
        filter_upwards [hev, self_mem_nhdsWithin] with ζ hζ hζP
        rw [(huz ζ hζP).2, hζ.2.2]
      refine (show ContinuousWithinAt (fun _ : ℂ => (Ψ z₀).comp
          (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
            (chartAt (Fin d → ℂ) (diskExtension u z₀)).symm
            (chartAt (Fin d → ℂ) (diskExtension u z₀) (diskExtension u z₀)) :
              (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))) _ _ from
          continuousWithinAt_const).congr_of_eventuallyEq ?_ rfl
      have hcongr : ∀ {x₀ a b : X} {L L' : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}, L = L' → a = b →
          L.comp (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (chartAt (Fin d → ℂ) x₀).symm
              (chartAt (Fin d → ℂ) x₀ a) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) =
            L'.comp (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (chartAt (Fin d → ℂ) x₀).symm
              (chartAt (Fin d → ℂ) x₀ b) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) := by
        rintro _ _ _ _ _ rfl rfl
        rfl
      have hothers : ∀ᶠ ζ in 𝓝 z₀, ζ ∈ rectangleCorners h → ζ = z₀ := by
        have := (hfin.sdiff (t := {z₀})).isClosed.isOpen_compl.mem_nhds
          (show z₀ ∈ (rectangleCorners h \ {z₀})ᶜ from fun h' => h'.2 rfl)
        filter_upwards [this] with ζ hζ hζc
        by_contra hne
        exact hζ ⟨hζc, hne⟩
      filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_iff.1 hev),
        nhdsWithin_le_nhds hothers, self_mem_nhdsWithin] with ζ hζ hζo hζb
      by_cases hζP : ζ ∈ P
      · refine hcongr ?_ ?_
        · rw [hK₀, hΨd ζ, if_pos hζP, (hζ hζP).2.1]
        · rw [(huz ζ hζP).2, (hζ hζP).2.2, hu₀]
      · rw [hζo (not_not.1 fun h' => hζP ⟨hζb, h'⟩)]
        all_goals rfl

variable {a b c e : Fin d → Circle → S}

include hq hfib hbij in
/-- **The index of a rectangle from the changes of argument.** -/
theorem pi_mul_rectangleIndex_eq_of_frame (hh : 0 < h) (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hc : IsCurveFamily c) (he : IsCurveFamily e)
    (hab : Crosses a b) (hbc : Crosses b c) (hce : Crosses c e) (hae : Crosses a e)
    (hF : ∀ p ∈ rectangleStrip h, IsUnit (F p) ∧ Commute (F p) (mulI d))
    (hFc : ∀ x₀, ∀ p ∈ rectangleStrip h, w p ∈ dom d x₀ →
      ContinuousWithinAt (fun p' => (change d (w p') x₀ (w p')).restrictScalars ℝ * F p')
        (rectangleStrip h) p)
    (hend : ∀ k, ∀ p ∈ rectangleStrip h, (rectangleEndCoord h k p).2 ≤ -T →
      F p = K k ∧ w p = ![x, y, z, v] k)
    {Fa F' : ℝ → Submodule ℝ (Fin d → ℂ)}
    (h₁ : ∀ t, ∃ σ : Fin d → Circle, q (fun i => a i (σ i)) = w (1, t) ∧
      ∀ u, u ∈ Fa t ↔ ∃ δ : Fin d → ℝ, torusVector q a σ (fun k => (δ k : ℂ)) = F (1, t) u)
    (hlow : ∀ t < (0 : ℝ), ∃ σ : Fin d → Circle, q (fun i => b i (σ i)) = w (0, t) ∧
      ∀ u, u ∈ F' t ↔ ∃ δ : Fin d → ℝ, torusVector q b σ (fun k => (δ k : ℂ)) = F (0, t) u)
    (hmid : ∀ t ∈ Ioo (0 : ℝ) h, ∃ σ : Fin d → Circle, q (fun i => c i (σ i)) = w (0, t) ∧
      ∀ u, u ∈ F' t ↔ ∃ δ : Fin d → ℝ, torusVector q c σ (fun k => (δ k : ℂ)) = F (0, t) u)
    (hup : ∀ t : ℝ, h < t → ∃ σ : Fin d → Circle, q (fun i => e i (σ i)) = w (0, t) ∧
      ∀ u, u ∈ F' t ↔ ∃ δ : Fin d → ℝ, torusVector q e σ (fun k => (δ k : ℂ)) = F (0, t) u)
    {aa ab ac ae : ℝ} (haa : IsArgumentChange Fa aa)
    (hab' : IsArgumentChange (fun s => F' (-Real.exp (-s))) ab)
    (hac' : IsArgumentChange (fun s => F' (middleTime h s)) ac)
    (hae' : IsArgumentChange (fun s => F' (h + Real.exp s)) ae)
    (huw : ∀ p ∈ rectangleStrip h, stripForm u p = w p) {Θx Θy Θz Θv : ℝ}
    (hΘx : IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) x Θx)
    (hΘy : IsCornerAngle q (fun k => range (b k)) (fun k => range (c k)) y Θy)
    (hΘz : IsCornerAngle q (fun k => range (c k)) (fun k => range (e k)) z Θz)
    (hΘv : IsCornerAngle q (fun k => range (a k)) (fun k => range (e k)) v Θv) {μ : ℤ}
    (hμ : HasRectangleIndex q a b c e x y z v 0 (Real.tanh (π * h)) u μ) :
    π * μ = aa - ab - ac - ae + Θv - Θx - Θy - Θz := by
  obtain ⟨Ψ, hΨ, hΨp⟩ := exists_rectangle_trivialization_of_frame huw hF hFc hend
  obtain ⟨Θx', Θy', Θz', Θv', k1, k2, k3, k4, hpoly⟩ := hμ
  have hf : ∀ p p' : Fin d → S, q p = q p' → ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ :=
    fun p p' => (hfib p p').1
  obtain ⟨t1, t2, t3⟩ := tangentLines ha hb hab
  obtain rfl := MaslovUnique.isCornerAngle_unique hf ha.disjoint t1 t2 t3 hΘx k1
  obtain ⟨t1, t2, t3⟩ := tangentLines hb hc hbc
  obtain rfl := MaslovUnique.isCornerAngle_unique hf hb.disjoint t1 t2 t3 hΘy k2
  obtain ⟨t1, t2, t3⟩ := tangentLines hc he hce
  obtain rfl := MaslovUnique.isCornerAngle_unique hf hc.disjoint t1 t2 t3 hΘz k3
  obtain ⟨t1, t2, t3⟩ := tangentLines ha he hae
  obtain rfl := MaslovUnique.isCornerAngle_unique hf ha.disjoint t1 t2 t3 hΘv k4
  obtain ⟨hmI, hmlog, -, -, -, -⟩ := middleTime_spec hh
  have hm : ∀ {s t : ℝ}, s = 0 ∨ s = 1 → (s = 0 → t ≠ 0 ∧ t ≠ h) →
      ((s, t) : ℝ × ℝ) ∈ rectangleStrip h := fun {s t} hs ht =>
    mem_rectangleStrip.2 ⟨by rcases hs with rfl | rfl <;> simp, ht⟩
  have hm0 : ∀ {t : ℝ}, (t < 0 ∨ t ∈ Ioo 0 h ∨ h < t) → ((0, t) : ℝ × ℝ) ∈ rectangleStrip h :=
    fun ht => hm (Or.inl rfl) fun _ => by
      rcases ht with ht | ⟨ht, ht'⟩ | ht <;> constructor <;> intro h' <;> linarith
  obtain ⟨φa, ba, ea, hφa, hba, hea, haeq, hta⟩ := exists_edge_argument hq hfib hbij ha
    (P := fun t => w (1, t)) (A := fun t => F (1, t))
    (fun t => hF _ (hm (Or.inr rfl) fun h => absurd h one_ne_zero)) h₁ haa
  obtain ⟨φb, bb, eb, hφb, hbb, heb, hbeq, htb⟩ := exists_edge_argument hq hfib hbij hb
    (P := fun s => w (0, -Real.exp (-s))) (A := fun s => F (0, -Real.exp (-s)))
    (fun s => hF _ (hm0 (Or.inl (neg_lt_zero.2 (Real.exp_pos _)))))
    (fun s => hlow _ (neg_lt_zero.2 (Real.exp_pos _))) hab'
  obtain ⟨φc, bc, ec, hφc, hbc', hec, hceq, htc⟩ := exists_edge_argument hq hfib hbij hc
    (P := fun s => w (0, middleTime h s)) (A := fun s => F (0, middleTime h s))
    (fun s => hF _ (hm0 (Or.inr (Or.inl (hmI s))))) (fun s => hmid _ (hmI s)) hac'
  obtain ⟨φe, be, ee, hφe, hbe, hee, heeq, hte⟩ := exists_edge_argument hq hfib hbij he
    (P := fun s => w (0, h + Real.exp s)) (A := fun s => F (0, h + Real.exp s))
    (fun s => hF _ (hm0 (Or.inr (Or.inr (lt_add_of_pos_right h (Real.exp_pos _))))))
    (fun s => hup _ (lt_add_of_pos_right h (Real.exp_pos _))) hae'
  obtain ⟨hright, hleft, hcr, hcl, ⟨hlim0, hlim1⟩, hlim2, hlim3⟩ := arcHeight_spec
  obtain ⟨⟨hs1, hs2⟩, hsh, hsπ, hse, hsc, hsb⟩ := arcHeight_cut hh
  set s₁ := π - Real.arcsin (Real.tanh (π * h)) with hs₁d
  have hπ := Real.pi_pos
  -- the point of an arc
  have hsp : ∀ {s r t : ℝ}, stripPoint (Complex.exp (s * Complex.I)) = (r, t) →
      Real.cos s ≠ 0 → ((r, t) : ℝ × ℝ) ∈ rectangleStrip h →
      Ψ (Complex.exp (s * Complex.I)) = toComplex (Ring.inverse (F (r, t))) ∧
        diskExtension u (Complex.exp (s * Complex.I)) = w (r, t) := by
    intro s r t hpt hcos hmem
    have hback : stripMap (r + t * Complex.I) = Complex.exp (s * Complex.I) := by
      simp only [stripPoint, Prod.mk.injEq] at hpt
      rw [← hpt.1, ← hpt.2, Complex.re_add_im]
      exact stripMap_stripInv_of_ne (Complex.norm_exp_ofReal_mul_I s).le
        (fun e' => hcos (by rw [← Complex.exp_ofReal_mul_I_re, e']; simp))
        fun e' => hcos (by rw [← Complex.exp_ofReal_mul_I_re, e']; simp)
    have hP := stripMap_mem_of_mem_rectangleStrip hmem
    rw [hback] at hP
    refine ⟨by rw [hΨp _ hP, hpt], ?_⟩
    rw [← (stripPoint_mem_rectangleStrip (X := X) hP).2.2 u, hpt, huw _ hmem]
  have hlog : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) h → 0 < t / (h - t) := fun ht =>
    div_pos ht.1 (sub_pos.2 ht.2)
  have key := hpoly.eq_edge_increases hq hfib
    (φ := fun i => match i with
      | 0 => fun s => φa (arcHeight s)
      | 1 => fun s => φe (Real.log (arcHeight s - h))
      | 2 => fun s => φc (Real.log (arcHeight s / (h - arcHeight s)))
      | _ => fun s => φb (-Real.log (-arcHeight s)))
    (A := fun i => match i with | 0 => ea | 1 => be | 2 => bc | _ => bb)
    (B := fun i => match i with | 0 => ba | 1 => ee | 2 => ec | _ => eb)
    (fun i hi => by
      match i, hi with
      | 0, _ => simp only [rectangleTimes]; linarith
      | 1, _ => simp only [rectangleTimes]; linarith
      | 2, _ => simp only [rectangleTimes, Real.arcsin_zero, sub_zero]; exact hs2
      | 3, _ => simp only [rectangleTimes, Real.arcsin_zero, sub_zero]; linarith)
    (rectangleTimes_four _ _)
    (fun i hi => by
      match i, hi with
      | 0, _ => exact ha
      | 1, _ => exact he
      | 2, _ => exact hc
      | 3, _ => exact hb) hΨ
    (fun i hi => by
      match i, hi with
      | 0, _ => exact hφa.comp_continuousOn hcr
      | 1, _ =>
        exact hφe.comp_continuousOn (ContinuousOn.log
          ((hcl.mono (Ioo_subset_Ioo le_rfl (by simp only [rectangleTimes]; linarith))).sub continuousOn_const)
          fun s hs => (sub_pos.2 (hse s hs)).ne')
      | 2, _ =>
        simp only [rectangleTimes, Real.arcsin_zero, sub_zero]
        have hc' := hcl.mono (Ioo_subset_Ioo hs1.le (by linarith) : Ioo s₁ π ⊆ _)
        exact hφc.comp_continuousOn (ContinuousOn.log
          (hc'.div (continuousOn_const.sub hc') fun s hs => (sub_pos.2 (hsc s hs).2).ne')
          fun s hs => (hlog (hsc s hs)).ne')
      | 3, _ =>
        simp only [rectangleTimes, Real.arcsin_zero, sub_zero]
        exact hφb.comp_continuousOn (ContinuousOn.log
          (hcl.mono (Ioo_subset_Ioo (hs1.le.trans hs2.le) le_rfl)).neg
          fun s hs => (neg_pos.2 (hsb s hs)).ne').neg)
    (fun i hi => by
      match i, hi with
      | 0, _ =>
        intro s hs σ hσ
        obtain ⟨e1, e2⟩ := hsp (hright s hs) (Real.cos_pos_of_mem_Ioo hs).ne'
          (hm (Or.inr rfl) fun h => absurd h one_ne_zero)
        simp only [e1]
        exact hta _ σ (hσ.trans e2)
      | 1, _ =>
        simp only [rectangleTimes]
        intro s hs σ hσ
        have ht := hse s hs
        obtain ⟨e1, e2⟩ := hsp (hleft s ⟨hs.1, by linarith [hs.2]⟩).1
          (Real.cos_neg_of_pi_div_two_lt_of_lt hs.1 (by linarith [hs.2])).ne
          (hm0 (Or.inr (Or.inr ht)))
        have hexp : h + Real.exp (Real.log (arcHeight s - h)) = arcHeight s := by
          rw [Real.exp_log (sub_pos.2 ht)]; exact add_sub_cancel _ _
        have := hte (Real.log (arcHeight s - h)) σ (hσ.trans (by rw [e2, hexp]))
        rwa [hexp, ← e1] at this
      | 2, _ =>
        simp only [rectangleTimes, Real.arcsin_zero, sub_zero]
        intro s hs σ hσ
        have ht := hsc s hs
        obtain ⟨e1, e2⟩ := hsp (hleft s ⟨hs1.le.trans_lt hs.1, by linarith [hs.2]⟩).1
          (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hs.1]) (by linarith [hs.2])).ne
          (hm0 (Or.inr (Or.inl ht)))
        have hexp := hmlog _ ht
        have := htc (Real.log (arcHeight s / (h - arcHeight s))) σ (hσ.trans (by rw [e2, hexp]))
        rwa [hexp, ← e1] at this
      | 3, _ =>
        simp only [rectangleTimes, Real.arcsin_zero, sub_zero]
        intro s hs σ hσ
        have ht := hsb s hs
        obtain ⟨e1, e2⟩ := hsp (hleft s ⟨by linarith [hs.1], hs.2⟩).1
          (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hs.1]) (by linarith [hs.2])).ne
          (hm0 (Or.inl ht))
        have hexp : -Real.exp (-(-Real.log (-arcHeight s))) = arcHeight s := by
          rw [neg_neg, Real.exp_log (neg_pos.2 ht), neg_neg]
        have := htb (-Real.log (-arcHeight s)) σ (hσ.trans (by rw [e2, hexp]))
        rwa [hexp, ← e1] at this)
    (fun i hi => by
      have hcut : ∀ s₀ ∈ Ioo (π / 2) (3 * π / 2), Tendsto arcHeight (𝓝[>] s₀) (𝓝 (arcHeight s₀)) :=
        fun s₀ hs₀ => (hcl.continuousAt (Ioo_mem_nhds hs₀.1 hs₀.2)).continuousWithinAt
      match i, hi with
      | 0, _ => exact hea.comp hlim0
      | 1, _ =>
        simp only [rectangleTimes]
        exact hbe.comp (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (-h) hlim2))
      | 2, _ =>
        simp only [rectangleTimes]
        have h1 : Tendsto arcHeight (𝓝[>] s₁) (𝓝 h) := hsh ▸ hcut s₁ ⟨hs1, by linarith⟩
        have hin : ∀ᶠ s in 𝓝[>] s₁, arcHeight s ∈ Ioo 0 h :=
          Eventually.mono (Ioo_mem_nhdsGT hs2) hsc
        refine hbc'.comp (Real.tendsto_log_atTop.comp (Tendsto.pos_mul_atTop hh h1 ?_))
        refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, hin.mono fun s hs =>
          sub_pos.2 hs.2⟩)
        simpa using h1.const_sub h
      | 3, _ =>
        simp only [rectangleTimes, Real.arcsin_zero, sub_zero]
        have h1 : Tendsto arcHeight (𝓝[>] π) (𝓝 0) := hsπ ▸ hcut π
            ⟨hs1.trans_le hs2.le, by linarith⟩
        refine hbb.comp (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
          (tendsto_nhdsWithin_iff.2 ⟨by simpa using h1.neg, ?_⟩)))
        filter_upwards [Ioo_mem_nhdsGT (show π < 3 * π / 2 by linarith)] with s hs
          using neg_pos.2 (hsb s hs))
    (fun i hi => by
      have hcut : ∀ s₀ ∈ Ioo (π / 2) (3 * π / 2), Tendsto arcHeight (𝓝[<] s₀) (𝓝 (arcHeight s₀)) :=
        fun s₀ hs₀ => (hcl.continuousAt (Ioo_mem_nhds hs₀.1 hs₀.2)).continuousWithinAt
      match i, hi with
      | 0, _ => exact hba.comp hlim1
      | 1, _ =>
        simp only [rectangleTimes]
        have h1 : Tendsto arcHeight (𝓝[<] s₁) (𝓝 h) := hsh ▸ hcut s₁ ⟨hs1, by linarith⟩
        refine hee.comp (Real.tendsto_log_nhdsGT_zero.comp
          (tendsto_nhdsWithin_iff.2 ⟨by simpa using h1.sub_const h, ?_⟩))
        filter_upwards [Ioo_mem_nhdsLT hs1] with s hs using sub_pos.2 (hse s hs)
      | 2, _ =>
        simp only [rectangleTimes, Real.arcsin_zero, sub_zero]
        have h1 : Tendsto arcHeight (𝓝[<] π) (𝓝 0) := hsπ ▸ hcut π
            ⟨hs1.trans_le hs2.le, by linarith⟩
        have hin : ∀ᶠ s in 𝓝[<] π, arcHeight s ∈ Ioo 0 h :=
          Eventually.mono (Ioo_mem_nhdsLT hs2) hsc
        refine hec.comp (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
          ⟨?_, hin.mono fun s hs => hlog hs⟩))
        simpa [hh.ne', Pi.div_def] using h1.div (h1.const_sub h) (by simp [hh.ne'])
      | 3, _ =>
        simp only [rectangleTimes]
        exact heb.comp (tendsto_neg_atTop_atBot.comp
          (Real.tendsto_log_atTop.comp (tendsto_neg_atBot_atTop.comp hlim3))))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rectangleAngles] at key
  rw [haeq, hbeq, hceq, heeq]
  linarith

end FloerAnalysis.Polygon
