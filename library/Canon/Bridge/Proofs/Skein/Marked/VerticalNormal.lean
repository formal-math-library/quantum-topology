/-
Normals which are vertical along the windows of a crossing.
-/
import Canon.Bridge.Proofs.Skein.Marked.Normal
import Canon.Bridge.Proofs.Skein.Marked.LoopReparam
import Canon.Bridge.Proofs.Skein.Marked.Parts
import Canon.Bridge.Proofs.Skein.Marked.Windows

/-!
# Normals vertical along windows

Let a band run on an interval of parameters along a strand of the standard crossing, seen in a
ball whose vertical is a positive multiple of the vertical of the thickened surface.  There the
vertical is transversal to the band, so a normal which points to its side at the middle of the
interval does so all along the interval, and can be turned into the vertical of the ball there,
unchanged away from the interval.

## Main definitions and results

* `Skein.MarkedBridge.IsUpAt`: a vector is on the upper side at a point of a ball.
* `Skein.MarkedBridge.exists_smooth_vertical`: a transversal field made vertical on a set.
* `Skein.MarkedBridge.exists_vertical_window`: made vertical along a window.
* `Skein.MarkedBridge.exists_isNormal_window`: normals of rectangles vertical along a window.
* `Skein.MarkedBridge.exists_periodicNormal_window`: fields of annuli vertical along a window.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The vector `u` is the image of a vector of space at `q` with positive height. -/
def IsUpAt (φ : EuclideanSpace ℝ (Fin 3) → F × ℝ) (q : EuclideanSpace ℝ (Fin 3)) (u : Vec3) :
    Prop :=
  ∃ v : EuclideanSpace ℝ (Fin 3), (mfderiv (𝓡 3) thickeningModel φ q v : Vec3) = u ∧ 0 < v 2

variable [IsManifold (𝓡∂ 2) ∞ F] (o : ManifoldOrientation (𝓡∂ 2) F)

/-- To lie strictly on one side with another field is an open condition. -/
theorem eventually_mul_vol_pos {X : Type*} [TopologicalSpace X] {s : Set X} {z : X}
    {A B C C' : X → FramedPoint F} (hA : ContinuousWithinAt A s z)
    (hB : ContinuousWithinAt B s z) (hC : ContinuousWithinAt C s z)
    (hC' : ContinuousWithinAt C' s z) (hAB : ∀ q ∈ insert z s, (B q).proj.1 = (A q).proj.1)
    (hAC : ∀ q ∈ insert z s, (C q).proj.1 = (A q).proj.1)
    (hAC' : ∀ q ∈ insert z s, (C' q).proj.1 = (A q).proj.1)
    (h : 0 < vol o (A z).proj.1 (A z).vector (B z).vector (C z).vector *
      vol o (A z).proj.1 (A z).vector (B z).vector (C' z).vector) :
    ∀ᶠ q in 𝓝[s] z, 0 < vol o (A q).proj.1 (A q).vector (B q).vector (C q).vector *
      vol o (A q).proj.1 (A q).vector (B q).vector (C' q).vector := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · filter_upwards [eventually_vol_pos o hA hB hC hAB hAC h1,
      eventually_vol_pos o hA hB hC' hAB hAC' h2] with q a b
    exact mul_pos a b
  · have e : ∀ q ∈ insert z s, ∀ c, vol o (B q).proj.1 (B q).vector (A q).vector c =
        -vol o (A q).proj.1 (A q).vector (B q).vector c := fun q hq c => by
      rw [hAB q hq, vol_swap_left]
    have hz := mem_insert z s
    have hBA : ∀ q ∈ insert z s, (A q).proj.1 = (B q).proj.1 := fun q hq => (hAB q hq).symm
    filter_upwards [eventually_vol_pos o hB hA hC hBA
        (fun q hq => (hAC q hq).trans (hBA q hq)) (by rw [e z hz]; linarith),
      eventually_vol_pos o hB hA hC' hBA
        (fun q hq => (hAC' q hq).trans (hBA q hq)) (by rw [e z hz]; linarith),
      self_mem_nhdsWithin] with q a b hq
    rw [e q (mem_insert_of_mem z hq)] at a b
    nlinarith

/-- **A transversal field made vertical on a closed set.**  Where a field and the vertical are
on one side of a field of planes, the field is moved to the vertical of length `δ`, inside a
given neighbourhood of the set. -/
theorem exists_smooth_vertical {D : Set ℝ} {y : ℝ → F × ℝ} {V A w : ℝ → Vec3}
    (hV : ContinuousOn (fun t => (⟨y t, V t⟩ : FramedPoint F)) D)
    (hA : ContinuousOn (fun t => (⟨y t, A t⟩ : FramedPoint F)) D)
    (hw : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (fun t => (⟨y t, w t⟩ : FramedPoint F)) D)
    (hy : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ y D)
    (hli : ∀ t ∈ D, LinearIndependent ℝ ![V t, A t, w t]) {K O : Set ℝ} (hK : IsClosed K)
    (hO : IsOpen O) (hKO : K ⊆ O) (hKD : K ⊆ D) {δ : ℝ → ℝ} (hδ : ContDiff ℝ ∞ δ)
    (hδK : ∀ t ∈ K, 0 < δ t)
    (hside : ∀ t ∈ K, 0 < vol o (y t).1 (V t) (A t) (w t) * vol o (y t).1 (V t) (A t) (0, 1)) :
    ∃ w' : ℝ → Vec3,
      ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (fun t => (⟨y t, w' t⟩ : FramedPoint F)) D ∧
      (∀ t ∈ D, LinearIndependent ℝ ![V t, A t, w' t]) ∧ (∀ t ∈ K, w' t = (0, δ t)) ∧
      ∀ t ∉ O, w' t = w t := by
  set G : Set ℝ := {t | t ∈ O ∧ 0 < δ t ∧ (t ∈ D →
    0 < vol o (y t).1 (V t) (A t) (w t) * vol o (y t).1 (V t) (A t) (0, 1))}
  have hup : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞
      (fun t => (⟨y t, ((0, 1) : Vec3)⟩ : FramedPoint F)) D :=
    contMDiffOn_vertPoint (contMDiff_fst.comp_contMDiffOn hy) (contMDiff_snd.comp_contMDiffOn hy)
      contMDiffOn_const
  set C : ℝ → Set ℝ := fun t => Icc 0 1 ∩ ({c | t ∈ K → c = 1} ∩ {c | t ∉ G → c = 0})
  have hC : ∀ t, Convex ℝ (C t) := fun t => by
    refine (convex_Icc _ _).inter (Convex.inter ?_ ?_)
    · by_cases h : t ∈ K <;> simp [h, convex_singleton, convex_univ]
    · by_cases h : t ∈ G <;> simp [h, convex_singleton, convex_univ]
  obtain ⟨μ, hμ, hμC⟩ := exists_contDiff_selection hC fun t => by
    by_cases ht : t ∈ K
    · refine ⟨1, ?_⟩
      have := eventually_mul_vol_pos o (hV t (hKD ht)) (hA t (hKD ht))
        (hw.continuousOn t (hKD ht)) (hup.continuousOn t (hKD ht)) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ => rfl) (hside t ht)
      filter_upwards [hO.mem_nhds (hKO ht),
        hδ.continuous.continuousAt.eventually (lt_mem_nhds (hδK t ht)),
        eventually_nhdsWithin_iff.1 this] with s h1 h2 h3
      exact ⟨right_mem_Icc.2 zero_le_one, fun _ => rfl, fun h => absurd ⟨h1, h2, h3⟩ h⟩
    · refine ⟨0, ?_⟩
      filter_upwards [hK.isOpen_compl.mem_nhds ht] with s hs
      exact ⟨left_mem_Icc.2 zero_le_one, fun h => absurd h hs, fun _ => rfl⟩
  refine ⟨fun t => (1 - μ t) • w t + (μ t * δ t) • ((0, 1) : Vec3),
    contMDiffOn_combination hw hup (contDiff_const.sub hμ).contDiffOn (hμ.mul hδ).contDiffOn,
    fun t ht => linearIndependent_of_vol_ne_zero o (x := (y t).1) ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · have hne : vol o (y t).1 (V t) (A t) (w t) ≠ 0 :=
      mul_ne_zero (chartSign_ne_zero o _) (det3_ne_zero_of_linearIndependent (hli t ht))
    rw [vol_add_right, vol_smul_right, vol_smul_right]
    by_cases hG : t ∈ G
    · obtain ⟨-, hd, hp⟩ := hG
      set a := vol o (y t).1 (V t) (A t) (w t)
      intro h
      have ha : 0 < a * a := mul_self_pos.2 hne
      obtain ⟨⟨h0, h1⟩, -⟩ := hμC t
      rcases h1.eq_or_lt with e | e
      · rw [e] at h
        nlinarith [mul_pos hd (hp ht), congrArg (a * ·) h]
      · nlinarith [mul_pos (sub_pos.2 e) ha, congrArg (a * ·) h,
          mul_nonneg (mul_nonneg h0 hd.le) (hp ht).le]
    · simpa [(hμC t).2.2 hG] using hne
  · simp [(hμC t).2.1 ht]
  · simp [(hμC t).2.2 fun h => ht h.1]

/-! ### The strands of the crossing in a ball -/

/-- The coordinate of a derivative is the derivative of the coordinate. -/
private theorem fderiv_coord {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : G → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ ∞ f) (p : G) (i : Fin 3) (v : G) :
    fderiv ℝ f p v i = fderiv ℝ (fun x => f x i) p v := by
  have h : HasFDerivAt (fun x => f x i) ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ f p)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p (hf.differentiable (by simp) p).hasFDerivAt
  rw [h.fderiv]
  rfl

theorem fderiv_crossStrip_crossAxis (k : Fin 2) (p v : ℝ × ℝ) :
    fderiv ℝ (crossStrip k) p v (crossAxis k) = v.1 := by
  rw [fderiv_coord (contDiff_crossStrip k)]
  simp only [crossStrip_crossAxis]
  rw [fderiv_fst]
  rfl

theorem fderiv_crossStrip_sideAxis (k : Fin 2) (p v : ℝ × ℝ) :
    fderiv ℝ (crossStrip k) p v (sideAxis k) = v.2 / 4 := by
  rw [fderiv_coord (contDiff_crossStrip k)]
  simp only [crossStrip_sideAxis]
  have h : HasFDerivAt (fun q : ℝ × ℝ => q.2 / 4) ((4 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      p := by
    simpa [div_eq_inv_mul] using (hasFDerivAt_snd (p := p)).const_mul (4 : ℝ)⁻¹
  rw [h.fderiv]
  simp [div_eq_inv_mul]

theorem fderiv_crossStrip_height (k : Fin 2) (s : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (crossStrip k) (0, s) v 2 = 0 := by
  have hh : HasFDerivAt hill (0 : ℝ →L[ℝ] ℝ) 0 := by
    have hd : DifferentiableAt ℝ hill 0 :=
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
        (contDiff_const.sub (contDiff_id.mul contDiff_id))).differentiable (by simp) 0
    have hm : IsLocalMax hill 0 := .of_forall fun x => by
      rw [show hill 0 = 1 by simp [hill, Real.smoothTransition.one_of_one_le]]
      exact Real.smoothTransition.le_one _
    exact hm.fderiv_eq_zero ▸ hd.hasFDerivAt
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => hill p.1) (0 : ℝ × ℝ →L[ℝ] ℝ) ((0 : ℝ), s) := by
    simpa [Function.comp_def] using
      HasFDerivAt.comp ((0 : ℝ), s) (g := hill) (f := Prod.fst) hh hasFDerivAt_fst
  rw [fderiv_coord (contDiff_crossStrip k)]
  fin_cases k
  · simp [crossStrip, overStrip, h1.fderiv]
  · simp [crossStrip, underStrip, fderiv_fun_neg, h1.fderiv]

private theorem crossAxis_ne (k : Fin 2) :
    crossAxis k ≠ 2 ∧ sideAxis k ≠ 2 ∧ sideAxis k ≠ crossAxis k ∧
      ∀ i, i = crossAxis k ∨ i = sideAxis k ∨ i = 2 := by
  fin_cases k <;> decide

private theorem vertical_apply (i : Fin 3) : vertical i = if i = 2 then 1 else 0 := by
  fin_cases i <;> simp [vertical]

/-- The velocities of a strand and the vertical span space. -/
theorem linearIndependent_crossStrip_vertical (k : Fin 2) (p : ℝ × ℝ) :
    LinearIndependent ℝ ![fderiv ℝ (crossStrip k) p (1, 0), fderiv ℝ (crossStrip k) p (0, 1),
      vertical] := by
  obtain ⟨h1, h2, h3, -⟩ := crossAxis_ne k
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' := fun i => congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u i) hg
  simp [Fin.sum_univ_three] at hg'
  have a := hg' (crossAxis k)
  have b := hg' (sideAxis k)
  have c := hg' 2
  simp [fderiv_crossStrip_crossAxis, fderiv_crossStrip_sideAxis, vertical_apply, h1, h2] at a b
  intro i
  fin_cases i
  · simpa using a
  · simpa using b
  · simpa [a, b, vertical_apply] using c

/-- At the middle a vector is a combination of the velocities of the strand and the vertical. -/
theorem eq_crossStrip_combination (k : Fin 2) (s : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    v = v (crossAxis k) • fderiv ℝ (crossStrip k) (0, s) (1, 0) +
      (4 * v (sideAxis k)) • fderiv ℝ (crossStrip k) (0, s) (0, 1) + v 2 • vertical := by
  obtain ⟨h1, h2, -, h⟩ := crossAxis_ne k
  ext i
  rcases h i with rfl | rfl | rfl <;>
    simp [fderiv_crossStrip_crossAxis, fderiv_crossStrip_sideAxis, fderiv_crossStrip_height,
      vertical_apply, h1, h2]
  ring

/-- The volume is unchanged in the last vector by multiples of the first two. -/
theorem vol_add_combination (x : F) (a b c : Vec3) (r r' : ℝ) :
    vol o x a b (r • a + r' • b + c) = vol o x a b c := by
  simp only [vol, det3, SmoothDisc.cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocities of a band on a window are those of the strand seen in the ball. -/
theorem mfderivWithin_window {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}
    (hφ : ContMDiff (𝓡 3) thickeningModel ∞ φ) {S : Set (ℝ × ℝ)} {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g S) {k : Fin 2} {t₀ v e : ℝ} (hv : v ≠ 0)
    (he : |e| = 1)
    (hwin : ∀ X ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (t₀ + v * X, e * s) ∈ S ∧ g (t₀ + v * X, e * s) = φ (crossStrip k (X, s)))
    {t r : ℝ} (ht : t ∈ (fun X => t₀ + v * X) '' Icc (-3) 3) (hr : r ∈ Icc (-1 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g S (t, r) ((1 : ℝ), (0 : ℝ)) : Vec3) =
        v⁻¹ • (mfderiv (𝓡 3) thickeningModel φ (crossStrip k (v⁻¹ * (t - t₀), e * r))
          (fderiv ℝ (crossStrip k) (v⁻¹ * (t - t₀), e * r) (1, 0)) : Vec3) ∧
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g S (t, r) ((0 : ℝ), (1 : ℝ)) : Vec3) =
        e • (mfderiv (𝓡 3) thickeningModel φ (crossStrip k (v⁻¹ * (t - t₀), e * r))
          (fderiv ℝ (crossStrip k) (v⁻¹ * (t - t₀), e * r) (0, 1)) : Vec3) := by
  have hee : e * e = 1 := by
    nlinarith [sq_abs e, congrArg (· ^ 2) he]
  set K : Set ℝ := (fun X => t₀ + v * X) '' Icc (-3) 3
  set P : ℝ × ℝ → ℝ × ℝ := fun p => (v⁻¹ * (p.1 - t₀), e * p.2)
  have hKconn : IsPreconnected K := isPreconnected_Icc.image _
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  set R : Set (ℝ × ℝ) := K ×ˢ Icc (-1 : ℝ) 1
  have hKuIcc : Convex ℝ K := hKconn.ordConnected.convex
  have hKint : (interior K).Nonempty := by
    rcases hv.lt_or_gt with h | h
    · refine ⟨t₀, mem_interior_iff_mem_nhds.2 (mem_of_superset (Ioo_mem_nhds
        (show t₀ + v * 3 < t₀ by linarith) (show t₀ < t₀ + v * -3 by linarith)) ?_)⟩
      exact fun t ht => ⟨(t - t₀) / v, ⟨by rw [le_div_iff_of_neg h]; linarith [ht.2],
        by rw [div_le_iff_of_neg h]; linarith [ht.1]⟩, by field_simp; ring⟩
    · refine ⟨t₀, mem_interior_iff_mem_nhds.2 (mem_of_superset (Ioo_mem_nhds
        (show t₀ + v * -3 < t₀ by linarith) (show t₀ < t₀ + v * 3 by linarith)) ?_)⟩
      exact fun t ht => ⟨(t - t₀) / v, ⟨by rw [le_div_iff₀ h]; linarith [ht.1],
        by rw [div_le_iff₀ h]; linarith [ht.2]⟩, by field_simp; ring⟩
  have hR : UniqueDiffOn ℝ R :=
    (uniqueDiffOn_convex hKuIcc hKint).prod (uniqueDiffOn_Icc (by norm_num))
  have hRS : ∀ p ∈ R, p ∈ S ∧ g p = φ (crossStrip k (P p)) := by
    rintro ⟨t, s⟩ ⟨⟨X, hX, rfl⟩, hs⟩
    have hes : e * s ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by
      rw [abs_mul, he, one_mul]; exact abs_le.2 hs)
    obtain ⟨h1, h2⟩ := hwin X hX (e * s) hes
    rw [← mul_assoc, hee, one_mul] at h1 h2
    exact ⟨h1, by simpa [P, hv] using h2⟩
  have hp : ((t, r) : ℝ × ℝ) ∈ R := ⟨ht, hr⟩
  have hP' : HasFDerivAt P ((v⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (e • ContinuousLinearMap.snd ℝ ℝ ℝ)) (t, r) :=
    ((hasFDerivAt_fst.sub_const t₀).const_mul v⁻¹).prodMk (hasFDerivAt_snd.const_mul e)
  have h1 := (((hφ _).mdifferentiableAt (by simp)).hasMFDerivAt.comp (t, r)
    (((contDiff_crossStrip k).differentiable (by simp) _).hasFDerivAt.comp (t, r)
      hP').hasMFDerivAt).hasMFDerivWithinAt (s := R) |>.congr_of_eventuallyEq
      (f₁ := g) (eventually_nhdsWithin_of_forall fun p hp => (hRS p hp).2) (hRS _ hp).2
  have hgd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel g S (t, r) :=
    (hg _ (hRS _ hp).1).mdifferentiableWithinAt (by simp)
  have h2 := hgd.hasMFDerivWithinAt.mono (fun p hp => (hRS p hp).1 : R ⊆ S)
  have e' := UniqueMDiffWithinAt.eq
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hR _ hp)) h2 h1
  constructor
  · have h3 := DFunLike.congr_fun e' ((1 : ℝ), (0 : ℝ))
    refine h3.trans ?_
    show mfderiv (𝓡 3) thickeningModel φ (crossStrip k (P (t, r)))
      (fderiv ℝ (crossStrip k) (P (t, r)) (v⁻¹ * 1, e * 0)) = _
    rw [show ((v⁻¹ * 1, e * 0) : ℝ × ℝ) = v⁻¹ • ((1 : ℝ), (0 : ℝ)) by simp, map_smul]
    exact map_smul _ _ _
  · have h3 := DFunLike.congr_fun e' ((0 : ℝ), (1 : ℝ))
    refine h3.trans ?_
    show mfderiv (𝓡 3) thickeningModel φ (crossStrip k (P (t, r)))
      (fderiv ℝ (crossStrip k) (P (t, r)) (v⁻¹ * 0, e * 1)) = _
    rw [show ((v⁻¹ * 0, e * 1) : ℝ × ℝ) = e • ((0 : ℝ), (1 : ℝ)) by simp, map_smul]
    exact map_smul _ _ _

include o in
/-- **The vertical along a window.**  `S` is the domain of the band `g`, `(t, σ t)` the line in
it and `O` an open set of parameters around the window, off which nothing changes. -/
theorem exists_vertical_window {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}
    (hφ : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hbij : ∀ p, Bijective (mfderiv (𝓡 3) thickeningModel φ p))
    (hvert : ∀ p ∈ standardBall, ∃ d > (0 : ℝ),
      (mfderiv (𝓡 3) thickeningModel φ p vertical : Vec3) = (0, d))
    {S : Set (ℝ × ℝ)} {D : Set ℝ} {g : ℝ × ℝ → F × ℝ} {σ : ℝ → ℝ} {w : ℝ → Vec3}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g S) (hS : UniqueDiffOn ℝ S)
    (hσ : ContDiff ℝ ∞ σ) (hm : MapsTo (fun t => (t, σ t)) D S)
    (hσm : ∀ t ∈ D, σ t ∈ Icc (-1 : ℝ) 1)
    (hw : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞
      (fun t => (⟨g (t, σ t), w t⟩ : FramedPoint F)) D)
    (hli : ∀ t ∈ D, LinearIndependent ℝ
      ![(mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g S (t, σ t) ((1 : ℝ), (0 : ℝ)) : Vec3),
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g S (t, σ t) ((0 : ℝ), (1 : ℝ)), w t])
    {k : Fin 2} {t₀ v e : ℝ} (hv : v ≠ 0) (he : |e| = 1)
    (hwin : ∀ X ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₀ + v * X ∈ D ∧ (t₀ + v * X, e * s) ∈ S ∧
        g (t₀ + v * X, e * s) = φ (crossStrip k (X, s)))
    (hup : IsUpAt φ (crossStrip k (0, e * σ t₀)) (w t₀)) {O : Set ℝ} (hO : IsOpen O)
    (hKO : ∀ X ∈ Icc (-3 : ℝ) 3, t₀ + v * X ∈ O) :
    ∃ w' : ℝ → Vec3,
      ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞
        (fun t => (⟨g (t, σ t), w' t⟩ : FramedPoint F)) D ∧
      (∀ t ∈ D, LinearIndependent ℝ
        ![(mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g S (t, σ t) ((1 : ℝ), (0 : ℝ)) : Vec3),
          mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g S (t, σ t) ((0 : ℝ), (1 : ℝ)), w' t]) ∧
      (∀ X ∈ Icc (-3 : ℝ) 3, w' (t₀ + v * X) = mfderiv (𝓡 3) thickeningModel φ
        (crossStrip k (X, e * σ (t₀ + v * X))) vertical) ∧
      ∀ t ∉ O, w' t = w t := by
  have hee : e * e = 1 := by
    nlinarith [sq_abs e, congrArg (· ^ 2) he]
  set K : Set ℝ := (fun X => t₀ + v * X) '' Icc (-3) 3 with hKdef
  have hKc : IsClosed K :=
    (isCompact_Icc.image (continuous_const.add (continuous_const.mul continuous_id))).isClosed
  have hKconn : IsPreconnected K := isPreconnected_Icc.image _
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hKD : K ⊆ D := by
    rintro _ ⟨X, hX, rfl⟩
    exact (hwin X hX 0 ⟨by norm_num, by norm_num⟩).1
  -- the point of space over a parameter and the height of the vertical there
  set P : ℝ × ℝ → ℝ × ℝ := fun p => (v⁻¹ * (p.1 - t₀), e * p.2)
  set q : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => crossStrip k (P (t, σ t))
  set h2 : EuclideanSpace ℝ (Fin 3) → ℝ := fun p => (φ p).2
  have hh2 : ContDiff ℝ ∞ h2 := contMDiff_iff_contDiff.1 (contMDiff_snd.comp hφ)
  have hP : ContDiff ℝ ∞ P :=
    (contDiff_const.mul (contDiff_fst.sub contDiff_const)).prodMk
      (contDiff_const.mul contDiff_snd)
  have hq : ContDiff ℝ ∞ q := (contDiff_crossStrip k).comp (hP.comp (contDiff_id.prodMk hσ))
  set δ : ℝ → ℝ := fun t => fderiv ℝ h2 (q t) vertical
  have hδ : ContDiff ℝ ∞ δ :=
    ((hh2.fderiv_right (m := ∞) le_rfl).comp hq).clm_apply contDiff_const
  have hh2' : ∀ p (u : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ h2 p u = (mfderiv (𝓡 3) thickeningModel φ p u : Vec3).2 := fun p u => by
    rw [← mfderiv_eq_fderiv]
    exact congrFun (congrArg DFunLike.coe ((hasMFDerivAt_snd _).comp p
      ((hφ p).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv) u
  have hPX : ∀ X, P (t₀ + v * X, σ (t₀ + v * X)) = (X, e * σ (t₀ + v * X)) := fun X => by
    simp [P, hv]
  have hqX : ∀ X, q (t₀ + v * X) = crossStrip k (X, e * σ (t₀ + v * X)) := fun X => by
    simp only [q, hPX]
  have hball : ∀ t ∈ K, q t ∈ standardBall := by
    rintro _ ⟨X, hX, rfl⟩ i
    rw [hqX]
    obtain ⟨h1, h2, -, h⟩ := crossAxis_ne k
    have hs : |e * σ (t₀ + v * X)| ≤ 1 := by
      rw [abs_mul, he, one_mul]
      exact abs_le.2 (hσm _ (hKD ⟨X, hX, rfl⟩))
    rcases h i with rfl | rfl | rfl
    · simpa using abs_le.2 hX
    · rw [crossStrip_sideAxis, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    · have : |hill X| ≤ 1 := by
        rw [hill, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      fin_cases k <;> simp [crossStrip, overStrip, underStrip] <;> linarith
  have hδK : ∀ t ∈ K, (mfderiv (𝓡 3) thickeningModel φ (q t) vertical : Vec3) = (0, δ t) ∧
      0 < δ t := fun t ht => by
    obtain ⟨d, hd, e'⟩ := hvert _ (hball t ht)
    have : δ t = d := (hh2' _ _).trans (by rw [e'])
    exact ⟨this ▸ e', this ▸ hd⟩
  set Vt : ℝ → Vec3 := fun t =>
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g S (t, σ t) ((1 : ℝ), (0 : ℝ))
  set At : ℝ → Vec3 := fun t =>
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g S (t, σ t) ((0 : ℝ), (1 : ℝ))
  have hder : ∀ t ∈ K,
      Vt t = v⁻¹ • (mfderiv (𝓡 3) thickeningModel φ (q t)
        (fderiv ℝ (crossStrip k) (P (t, σ t)) (1, 0)) : Vec3) ∧
      At t = e • (mfderiv (𝓡 3) thickeningModel φ (q t)
        (fderiv ℝ (crossStrip k) (P (t, σ t)) (0, 1)) : Vec3) := fun t ht =>
    mfderivWithin_window hφ hg hv he (fun X hX s hs => (hwin X hX s hs).2) ht (hσm t (hKD ht))
  have hne : ∀ t ∈ K, vol o (g (t, σ t)).1 (Vt t) (At t) (0, 1) ≠ 0 := by
    intro t ht
    set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] Vec3 := mfderiv (𝓡 3) thickeningModel φ (q t)
    obtain ⟨e1, e2⟩ := hder t ht
    change Vt t = v⁻¹ • L _ at e1
    change At t = e • L _ at e2
    have ev : L vertical = (0, δ t) := (hδK t ht).1
    set a := fderiv ℝ (crossStrip k) (P (t, σ t)) (1, 0)
    set b := fderiv ℝ (crossStrip k) (P (t, σ t)) (0, 1)
    have hl : LinearIndependent ℝ ![L a, L b, L vertical] := by
      have := (linearIndependent_crossStrip_vertical k (P (t, σ t))).map' L.toLinearMap
        (LinearMap.ker_eq_bot.2 (hbij (q t)).1)
      have e : L.toLinearMap ∘ ![a, b, vertical] = ![L a, L b, L vertical] := by
        funext i
        fin_cases i <;> rfl
      rw [e] at this
      exact this
    have hd3 : vol o (g (t, σ t)).1 (L a) (L b) (L vertical) ≠ 0 :=
      mul_ne_zero (chartSign_ne_zero o _) (det3_ne_zero_of_linearIndependent hl)
    rw [ev, show ((0, δ t) : Vec3) = δ t • ((0, 1) : Vec3) by simp, vol_smul_right] at hd3
    have hs : vol o (g (t, σ t)).1 (v⁻¹ • L a) (e • L b) (0, 1) =
        v⁻¹ * e * vol o (g (t, σ t)).1 (L a) (L b) (0, 1) := by
      rw [vol_smul_middle]
      simp only [vol, det3_smul_left]
      ring
    rw [e1, e2, hs]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hv) fun h => by simp [h] at he)
      (right_ne_zero_of_mul hd3)
  have hside : ∀ t ∈ K, 0 < vol o (g (t, σ t)).1 (Vt t) (At t) (w t) *
      vol o (g (t, σ t)).1 (Vt t) (At t) (0, 1) := by
    have ht₀ : t₀ ∈ K := ⟨0, by norm_num, by simp⟩
    -- at the middle
    have hmid : 0 < vol o (g (t₀, σ t₀)).1 (Vt t₀) (At t₀) (w t₀) *
        vol o (g (t₀, σ t₀)).1 (Vt t₀) (At t₀) (0, 1) := by
      obtain ⟨u, hu, hu2⟩ := hup
      obtain ⟨e1, e2⟩ := hder t₀ ht₀
      have hP0 : P (t₀, σ t₀) = (0, e * σ t₀) := by simpa using hPX 0
      have hq0 : q t₀ = crossStrip k (0, e * σ t₀) := by simpa using hqX 0
      obtain ⟨ev, hd⟩ := hδK t₀ ht₀
      set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] Vec3 := mfderiv (𝓡 3) thickeningModel φ (q t₀)
      have hw0 : w t₀ = (u (crossAxis k) * v) • Vt t₀ + (4 * u (sideAxis k) * e) • At t₀ +
          (u 2 * δ t₀) • ((0, 1) : Vec3) := by
        rw [← hu, ← hq0]
        show L u = _
        change L vertical = _ at ev
        change Vt t₀ = v⁻¹ • L _ at e1
        change At t₀ = e • L _ at e2
        conv_lhs => rw [eq_crossStrip_combination k (e * σ t₀) u]
        rw [map_add, map_add, map_smul, map_smul, map_smul, e1, e2, hP0]
        rw [show ((u 2 * δ t₀) • ((0, 1) : Vec3)) = u 2 • ((0, δ t₀) : Vec3) by simp, ← ev]
        simp only [smul_smul, mul_assoc, mul_inv_cancel₀ hv, mul_one, hee]
      rw [hw0, vol_add_combination, vol_smul_right, mul_assoc]
      exact mul_pos (mul_pos hu2 hd) (mul_self_pos.2 (hne t₀ ht₀))
    have hc : ∀ u : ℝ × ℝ, ContinuousOn (fun t => (⟨g (t, σ t),
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g S (t, σ t) u⟩ : FramedPoint F)) K := fun u =>
      (contMDiffOn_field hg hS (γ := fun t => (t, σ t)) (V := fun _ => u)
        (contDiff_id.prodMk hσ).contDiffOn contDiffOn_const
        (hm.mono_left hKD)).continuousOn
    intro t ht
    have h1 := vol_mul_pos_of_isPreconnected o hKconn (hc (1, 0)) (hc (0, 1))
      (hw.continuousOn.mono hKD) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun t ht => mul_ne_zero (chartSign_ne_zero o _)
        (det3_ne_zero_of_linearIndependent (hli t (hKD ht)))) ht₀ ht
    have h2 := vol_mul_pos_of_isPreconnected o hKconn (hc (1, 0)) (hc (0, 1))
      (C := fun t => (⟨g (t, σ t), ((0, 1) : Vec3)⟩ : FramedPoint F))
      ((contMDiffOn_vertPoint
        (contMDiff_fst.comp_contMDiffOn (hg.comp (contDiff_id.prodMk hσ).contMDiff.contMDiffOn
          (hm.mono_left hKD)))
        (contMDiff_snd.comp_contMDiffOn (hg.comp (contDiff_id.prodMk hσ).contMDiff.contMDiffOn
          (hm.mono_left hKD))) contMDiffOn_const).continuousOn)
      (fun _ _ => rfl) (fun _ _ => rfl) hne ht₀ ht
    simp only [Canon.Skein.FramedPoint.vector] at h1 h2
    nlinarith [mul_pos h1 h2]
  have hy : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (fun t => g (t, σ t)) D :=
    hg.comp (contDiff_id.prodMk hσ).contMDiff.contMDiffOn hm
  obtain ⟨w', h1, h2, h3, h4⟩ := exists_smooth_vertical o
    (contMDiffOn_field hg hS (γ := fun t => (t, σ t)) (V := fun _ => ((1 : ℝ), (0 : ℝ)))
      (contDiff_id.prodMk hσ).contDiffOn contDiffOn_const hm).continuousOn
    (contMDiffOn_field hg hS (γ := fun t => (t, σ t)) (V := fun _ => ((0 : ℝ), (1 : ℝ)))
      (contDiff_id.prodMk hσ).contDiffOn contDiffOn_const hm).continuousOn
    hw hy hli hKc hO (by rintro _ ⟨X, hX, rfl⟩; exact hKO X hX) hKD hδ
    (fun t ht => (hδK t ht).2) hside
  refine ⟨w', h1, h2, fun X hX => ?_, h4⟩
  have ht : t₀ + v * X ∈ K := ⟨X, hX, rfl⟩
  rw [h3 _ ht, ← (hδK _ ht).1, hqX]

include o in
/-- **A normal of a rectangle made vertical along a window.**  It is unchanged at the parameters
of a closed set `K'` away from the window. -/
theorem exists_isNormal_window {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}
    (hφ : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hbij : ∀ p, Bijective (mfderiv (𝓡 3) thickeningModel φ p))
    (hvert : ∀ p ∈ standardBall, ∃ d > (0 : ℝ),
      (mfderiv (𝓡 3) thickeningModel φ p vertical : Vec3) = (0, d))
    {g : ℝ × ℝ → F × ℝ} (hg : IsRectBand (𝓡∂ 2) g) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσm : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Icc (-1 : ℝ) 1) {w : ℝ → Vec3} (hw : IsNormal g σ w)
    {k : Fin 2} {t₀ v e : ℝ} (hv : v ≠ 0) (he : |e| = 1)
    (hwin : ∀ X ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, 0 ≤ t₀ + v * X ∧ t₀ + v * X ≤ 1 ∧
      g (t₀ + v * X, e * s) = φ (crossStrip k (X, s)))
    (hup : IsUpAt φ (crossStrip k (0, e * σ t₀)) (w t₀)) {K' : Set ℝ} (hK' : IsClosed K')
    (hdisj : ∀ X ∈ Icc (-3 : ℝ) 3, t₀ + v * X ∉ K') :
    ∃ w', IsNormal g σ w' ∧
      (∀ X ∈ Icc (-3 : ℝ) 3, w' (t₀ + v * X) = mfderiv (𝓡 3) thickeningModel φ
        (crossStrip k (X, e * σ (t₀ + v * X))) vertical) ∧
      EqOn w' w K' := by
  have hint : ∀ X ∈ Icc (-3 : ℝ) 3, t₀ + v * X ∈ Ioo (0 : ℝ) 1 := by
    intro X hX
    obtain ⟨h0, h1, h⟩ := hwin X hX 0 ⟨by norm_num, by norm_num⟩
    have hp : thickeningModel.IsInteriorPoint (g (t₀ + v * X, e * 0)) := h ▸
      (hφ.mdifferentiableAt (x := crossStrip k (X, 0)) (by simp)
        ).isInteriorPoint_of_surjective_mfderiv (hbij _).2 BoundarylessManifold.isInteriorPoint
    have hb : ¬(t₀ + v * X = 0 ∨ t₀ + v * X = 1) := fun hb =>
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hp
        ((hg.boundary_iff _ ⟨⟨h0, h1⟩, by norm_num⟩).2 hb)
    exact ⟨h0.lt_of_ne fun e => hb (.inl e.symm), h1.lt_of_ne fun e => hb (.inr e)⟩
  obtain ⟨w', h1, h2, h3, h4⟩ := exists_vertical_window o hφ hbij hvert hg.smooth uniqueDiffOn_rect
    hσ (fun t ht => ⟨ht, hσm t ht⟩) hσm hw.1 hw.2.1 hv he
    (fun X hX s hs => by
      obtain ⟨a, b, c⟩ := hwin X hX s hs
      refine ⟨⟨a, b⟩, ⟨⟨a, b⟩, abs_le.1 ?_⟩, c⟩
      rw [abs_mul, he, one_mul]
      exact abs_le.2 hs) hup
    (O := Ioo 0 1 \ K') (isOpen_Ioo.sdiff hK') (fun X hX => ⟨hint X hX, hdisj X hX⟩)
  refine ⟨w', ⟨h1, h2, fun b => ?_⟩, h3, fun t ht => h4 t fun h => h.2 ht⟩
  rw [h4 _ fun h => by cases b <;> simp [endTime] at h]
  exact hw.2.2 b

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A window of a strand of an annulus is shorter than a period. -/
theorem six_mul_abs_lt_one {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ} (hφ : InjOn φ standardBall)
    {g : ℝ × ℝ → F × ℝ} (hper : ∀ s t, g (s + 1, t) = g (s, t)) {k : Fin 2} {t₀ v e : ℝ}
    (hv : v ≠ 0)
    (hwin : ∀ X ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      g (t₀ + v * X, e * s) = φ (crossStrip k (X, s))) : 6 * |v| < 1 := by
  by_contra hcon
  have hpos : 0 < |v| := abs_pos.2 hv
  have hX : (-3 : ℝ) + |v|⁻¹ ∈ Icc (-3 : ℝ) 3 := by
    refine ⟨by linarith [inv_pos.2 hpos], ?_⟩
    have : |v|⁻¹ ≤ 6 := by rw [inv_le_iff_one_le_mul₀ hpos]; linarith
    linarith
  have h3 : (-3 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have key : g (t₀ + v * (-3 + |v|⁻¹), e * 0) = g (t₀ + v * -3, e * 0) := by
    rcases hv.lt_or_gt with h | h
    · rw [show t₀ + v * -3 = t₀ + v * (-3 + |v|⁻¹) + 1 by
        rw [abs_of_neg h]; field_simp; ring, hper]
    · rw [show t₀ + v * (-3 + |v|⁻¹) = t₀ + v * -3 + 1 by
        rw [abs_of_pos h]; field_simp; ring, hper]
  rw [hwin _ hX _ h0, hwin _ h3 _ h0] at key
  have hmem : ∀ X ∈ Icc (-3 : ℝ) 3, crossStrip k (X, 0) ∈ standardBall := fun X hX i => by
    have hh : |hill X| ≤ 1 := by
      rw [hill, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    have := abs_le.2 hX
    fin_cases k <;> fin_cases i <;> simp [crossStrip, overStrip, underStrip] <;> linarith
  have h := congrArg Prod.fst (crossStrip_injective (hφ (hmem _ hX) (hmem _ h3) key))
  simp [hv] at h

include o in
/-- **A field of period one along an annulus made vertical along a window.**  It is unchanged at
the parameters of a periodic closed set `K'` away from the window. -/
theorem exists_periodicNormal_window {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}
    (hφ : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hbij : ∀ p, Bijective (mfderiv (𝓡 3) thickeningModel φ p)) (hinj : InjOn φ standardBall)
    (hvert : ∀ p ∈ standardBall, ∃ d > (0 : ℝ),
      (mfderiv (𝓡 3) thickeningModel φ p vertical : Vec3) = (0, d))
    {n : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} (hc : IsBandFamily thickeningModel c) (i : Fin n)
    {w : ℝ → Vec3}
    (hw : ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞
      (fun t => (⟨c i (t, 0), w t⟩ : FramedPoint F)))
    (hwp : Periodic w 1)
    (hli : ∀ t, LinearIndependent ℝ ![loopVel (c i) (t, 0), loopAcross (c i) (t, 0), w t])
    {k : Fin 2} {t₀ v e : ℝ} (hv : v ≠ 0) (he : |e| = 1)
    (hwin : ∀ X ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      c i (t₀ + v * X, e * s) = φ (crossStrip k (X, s)))
    (hup : IsUpAt φ (crossStrip k (0, 0)) (w t₀)) {K' : Set ℝ} (hK' : IsClosed K')
    (hK'p : ∀ t ∈ K', ∀ z : ℤ, t + z ∈ K')
    (hdisj : ∀ X ∈ Icc (-3 : ℝ) 3, t₀ + v * X ∉ K') :
    ∃ w', ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞
        (fun t => (⟨c i (t, 0), w' t⟩ : FramedPoint F)) ∧ Periodic w' 1 ∧
      (∀ t, LinearIndependent ℝ ![loopVel (c i) (t, 0), loopAcross (c i) (t, 0), w' t]) ∧
      (∀ X ∈ Icc (-3 : ℝ) 3, w' (t₀ + v * X) =
        mfderiv (𝓡 3) thickeningModel φ (crossStrip k (X, 0)) vertical) ∧
      EqOn w' w K' := by
  have hper := hc.2.1 i
  have h6 := six_mul_abs_lt_one hinj hper hv hwin
  set ρ : ℝ := (3 * |v| + 1 / 2) / 2 with hρdef
  have hρ : 3 * |v| < ρ ∧ ρ < 1 / 2 := by constructor <;> linarith
  have hli' : ∀ t ∈ (univ : Set ℝ), LinearIndependent ℝ
      ![(mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i) univ (t, 0) ((1 : ℝ), (0 : ℝ)) : Vec3),
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i) univ (t, 0) ((0 : ℝ), (1 : ℝ)), w t] :=
    fun t _ => by simp only [mfderivWithin_univ]; exact hli t
  obtain ⟨w₁, h1, h2, h3, h4⟩ := exists_vertical_window o hφ hbij hvert (S := univ) (D := univ)
    (g := c i) (σ := fun _ => 0) (hc.1 i).contMDiffOn uniqueDiffOn_univ contDiff_const
    (mapsTo_univ _ _) (fun _ _ => by norm_num) hw.contMDiffOn hli' hv he
    (fun X hX s hs => ⟨mem_univ _, mem_univ _, hwin X hX s hs⟩) (by simpa using hup)
    (O := {s | |s - t₀| < ρ} \ K')
    ((isOpen_lt (by fun_prop) continuous_const).sdiff hK') (fun X hX => ⟨by
      show |t₀ + v * X - t₀| < ρ
      rw [add_sub_cancel_left, abs_mul]
      linarith [mul_le_mul_of_nonneg_left (abs_le.2 hX) (abs_nonneg v)], hdisj X hX⟩)
  set N : ℝ → ℤ := fun t => round (t - t₀)
  set w' : ℝ → Vec3 := fun t => w₁ (t - N t)
  have hci : ∀ t, ∀ z : ℤ, c i (t - z, 0) = c i (t, 0) := fun t z => by
    have hp : Periodic (fun t => c i (t, 0)) 1 := fun t => hper t 0
    simpa using hp.sub_int_mul_eq z
  have hwz : ∀ t, ∀ z : ℤ, w (t - z) = w t := fun t z => by simpa using hwp.sub_int_mul_eq z
  have hV : ∀ t, ∀ z : ℤ, loopVel (c i) (t - z, 0) = loopVel (c i) (t, 0) := fun t z => by
    have hp : Periodic (fun t => loopVel (c i) (t, 0)) 1 :=
      fun t => mfderiv_band_add_one (hc.1 i) hper (t, 0) _
    simpa using hp.sub_int_mul_eq (x := t) z
  have hA : ∀ t, ∀ z : ℤ, loopAcross (c i) (t - z, 0) = loopAcross (c i) (t, 0) := fun t z => by
    have hp : Periodic (fun t => loopAcross (c i) (t, 0)) 1 :=
      fun t => mfderiv_band_add_one (hc.1 i) hper (t, 0) _
    simpa using hp.sub_int_mul_eq (x := t) z
  refine ⟨w', fun t => ?_, fun t => ?_, fun t => ?_, fun X hX => ?_, fun t ht => ?_⟩
  · rcases lt_or_ge ρ (StripSurgery.gap (t - t₀)) with hfar | hnear
    · refine (hw t).congr_of_eventuallyEq ?_
      filter_upwards [(StripSurgery.continuous_gap.comp
        (continuous_id.sub continuous_const)).continuousAt.eventually (lt_mem_nhds hfar)] with s hs
      refine framedPoint_ext rfl ?_
      show w₁ (s - N s) = w s
      rw [h4 _ fun h => ?_, hwz]
      have h' : |s - N s - t₀| < ρ := h.1
      rw [sub_right_comm] at h'
      exact lt_asymm hs h'
    · have hev : ∀ᶠ s in 𝓝 t, N s = N t :=
        (continuous_id.sub continuous_const).continuousAt.eventually
          (StripSurgery.eventually_round_eq (show |t - t₀ - N t| < 1 / 2 from
            lt_of_le_of_lt hnear hρ.2))
      have hs : ContMDiffAt 𝓘(ℝ) thickeningModel.tangent ∞
          (fun s => (⟨c i (s - N t, 0), w₁ (s - N t)⟩ : FramedPoint F)) t :=
        ((contMDiffOn_univ.1 h1).comp
          (contDiff_id.sub (contDiff_const (c := (N t : ℝ)))).contMDiff) t
      refine hs.congr_of_eventuallyEq ?_
      filter_upwards [hev] with s hs
      refine framedPoint_ext (hci s (N t)).symm ?_
      show w₁ (s - N s) = w₁ (s - N t)
      rw [hs]
  · show w₁ (t + 1 - N (t + 1)) = w₁ (t - N t)
    have : N (t + 1) = N t + 1 := by
      show round (t + 1 - t₀) = round (t - t₀) + 1
      rw [show t + 1 - t₀ = t - t₀ + 1 by ring, round_add_one]
    rw [this]
    push_cast
    congr 1
    ring
  · have := h2 (t - N t) (mem_univ _)
    simp only [mfderivWithin_univ] at this
    rw [← hV t (N t), ← hA t (N t)]
    exact this
  · have hN : N (t₀ + v * X) = 0 := by
      refine StripSurgery.round_eq_of_abs_sub_lt ?_
      rw [add_sub_cancel_left, Int.cast_zero, sub_zero, abs_mul]
      linarith [mul_le_mul_of_nonneg_left (abs_le.2 hX) (abs_nonneg v)]
    show w₁ (_ - (N _ : ℝ)) = _
    rw [hN, Int.cast_zero, sub_zero, h3 X hX, mul_zero]
  · show w₁ (t - N t) = w t
    rw [h4 _ fun h => h.2 (by simpa [sub_eq_add_neg] using hK'p t ht (-N t)), hwz]

end Skein.MarkedBridge
