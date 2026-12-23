/-
The Maslov index of a disc from the changes of argument in a frame along the strip.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.CR.Frames
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.TR.GaugeFamily
import Canon.Lemmas.FloerAnalysis.TR.IndexBridge.EndAngles
import Canon.Lemmas.FloerAnalysis.TR.IndexBridge.Frame
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip

/-!
# The Maslov index read on the strip

Let a disc be a map of the strip that is constant near the ends, with a continuous complex frame
along it that is constant there.  The inverse of the frame is a trivialisation of the disc, in
which the tangent spaces of the two tori are the two edge paths of totally real subspaces.  So
twice the changes of argument of these paths are the rotations along the two arcs, the one of
`t ↦ (0, t)` with the opposite sign, and they give the Maslov index.

## Main results

* `FloerAnalysis.IndexBridge.hasMaslovIndex_of_frame`: the index from the changes of argument.
-/

open Set Filter Metric HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily
  HeegaardFloer.TrivializationFamily
open scoped Manifold Topology Real ComplexConjugate Matrix

noncomputable section

namespace FloerAnalysis.IndexBridge

open Gauge

/-- Passing to complex linear maps is continuous. -/
theorem continuous_toComplex {d : ℕ} : Continuous (toComplex (d := d)) := by
  let Λ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) :=
    { toFun := fun M => LinearMap.toContinuousLinearMap (Matrix.toLin' M)
      map_add' := fun M N => by simp only [map_add]
      map_smul' := fun z M => by simp only [map_smul, RingHom.id_apply] }
  exact (Λ.continuous_of_finiteDimensional).comp (continuous_matrix fun i k =>
    (continuous_apply i).comp (continuous_id.clm_apply continuous_const))

/-- A map commuting with `i` as a complex linear one has determinant zero only if it is singular. -/
theorem det_toComplex_ne_zero {d : ℕ} {L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hL : IsUnit L)
    (hI : ∀ v, L (Complex.I • v) = Complex.I • L v) : (toComplex L).det ≠ 0 := by
  refine (LinearEquiv.ofBijective (toComplex L).toLinearMap ?_).isUnit_det'.ne_zero
  rw [show ⇑(toComplex L).toLinearMap = ⇑L from funext (toComplex_apply hI)]
  exact ContinuousLinearMap.isUnit_iff_bijective.1 hL

/-- The point of the strip, as a pair, of a point of the disc. -/
def stripPoint (z : ℂ) : ℝ × ℝ := ((stripInv z).re, (stripInv z).im)

/-- A function of the point of the strip, extended by two values at the corners. -/
def cornerExtend {Y : Type*} (f : ℝ × ℝ → Y) (bot top : Y) (z : ℂ) : Y :=
  if z = Complex.I then top else if z = -Complex.I then bot else f (stripPoint z)

/-- Near `i` the points of the disc are `i` or deep in the positive end. -/
theorem eventually_top (T : ℝ) :
    ∀ᶠ z in 𝓝[closedBall (0 : ℂ) 1] Complex.I,
      z = Complex.I ∨ (z ≠ -Complex.I ∧ T ≤ (stripPoint z).2) := by
  have h := tendsto_stripInv_inv_mul_atTop (r := 1) one_ne_zero
  simp only [inv_one, one_mul, norm_one] at h
  have h1 := eventually_nhdsWithin_iff.1 (h.eventually (eventually_ge_atTop T))
  have h2 : ∀ᶠ z in 𝓝 Complex.I, z ≠ -Complex.I :=
    eventually_ne_nhds fun e => by
    have := congrArg Complex.im e
    norm_num at this
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with z hz hne
      hm
  by_cases hI : z = Complex.I
  · exact Or.inl hI
  · exact Or.inr ⟨hne, hz ⟨hm, hI⟩⟩

/-- Near `-i` the points of the disc are `-i` or deep in the negative end. -/
theorem eventually_bot (T : ℝ) :
    ∀ᶠ z in 𝓝[closedBall (0 : ℂ) 1] (-Complex.I),
      z = -Complex.I ∨ (z ≠ Complex.I ∧ (stripPoint z).2 ≤ T) := by
  have h := tendsto_stripInv_inv_mul_atBot (r := 1) one_ne_zero
  simp only [inv_one, one_mul] at h
  have h1 := eventually_nhdsWithin_iff.1 (h.eventually (eventually_le_atBot T))
  have h2 : ∀ᶠ z in 𝓝 (-Complex.I), z ≠ Complex.I :=
    eventually_ne_nhds fun e => by
    have := congrArg Complex.im e
    norm_num at this
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with z hz hne
  by_cases hI : z = -Complex.I
  · exact Or.inl hI
  · exact Or.inr ⟨hne, hz hI⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X]
  {q : (Fin d → S) → X}
  (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
  (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
  (hbij : ∀ p : Fin d → S, Function.Injective p →
    Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p))

include hbij in
omit [RiemannSurface S] [T2Space X] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
/-- The turn of the determinant of the velocities in a frame is twice the argument of the edge
path. -/
theorem turn_frameDet_eq {c : Fin d → Circle → S} (hc : IsCurveFamily c) {σ : Fin d → Circle}
    {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : IsUnit A) (hAI : Commute A (mulI d))
    {F : Submodule ℝ (Fin d → ℂ)}
    (hF : ∀ v, v ∈ F ↔ ∃ δ : Fin d → ℝ, torusVector q c σ (fun k => (δ k : ℂ)) = A v)
    {e : Fin d → Fin d → ℂ} (he : Submodule.span ℝ (range e) = F) {φ r : ℝ} (hr : 0 < r)
    (hdet : (Matrix.of e).det = r * Complex.exp (φ * Complex.I)) :
    frameDet q c σ (toComplex (Ring.inverse A)) ≠ 0 ∧
      turn (frameDet q c σ (toComplex (Ring.inverse A))) =
        Complex.exp ((2 * φ : ℝ) * Complex.I) := by
  classical
  have hIinv : ∀ v, Ring.inverse A (Complex.I • v) = Complex.I • Ring.inverse A v := fun v =>
    (DFunLike.congr_fun (mul_ringInverse_of_intertwines hA hAI.eq) v).symm
  have hinj : Function.Injective fun j => c j (σ j) := fun i j hij => by
    by_contra hne
    exact Set.disjoint_left.1 (hc.disjoint hne) ⟨σ i, rfl⟩ ⟨σ j, hij.symm⟩
  have h0 : frameDet q c σ (toComplex (Ring.inverse A)) ≠ 0 := by
    rw [frameDet_eq]
    exact mul_ne_zero (det_toComplex_ne_zero hA.ringInverse hIinv) (mul_ne_zero
      (LinearEquiv.ofBijective (quotientDeriv q fun j => c j (σ j)).toLinearMap
        (hbij _ hinj)).isUnit_det'.ne_zero
      (Finset.prod_ne_zero_iff.2 fun k _ => hc.velocity_ne_zero k _))
  refine ⟨h0, ?_⟩
  set h : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i k => toComplex (Ring.inverse A)
    (quotientDeriv q (fun j => c j (σ j)) (Pi.single k (velocity (c k) (σ k)))) i with hh
  have hfd : frameDet q c σ (toComplex (Ring.inverse A)) = h.det := rfl
  obtain ⟨R, hR⟩ := CR.exists_real_mul_of_span_le (g := (Matrix.of e)ᵀ) (h := h) (by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    change h.col k ∈ Submodule.span ℝ (range e)
    rw [he, hF]
    refine ⟨Pi.single k 1, ?_⟩
    have hcol : h.col k = toComplex (Ring.inverse A)
        (quotientDeriv q (fun j => c j (σ j)) (Pi.single k (velocity (c k) (σ k)))) := rfl
    rw [hcol, toComplex_apply hIinv, ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.mul_def,
      Ring.mul_inverse_cancel _ hA, one_apply_eq_self, torusVector]
    congr 1
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj])
  rw [hfd, hR, Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det, hdet]
  have hR0 : R.det ≠ 0 := fun e0 => h0 (by
    rw [hfd, hR, Matrix.det_mul, ← RingHom.map_det, e0, map_zero, mul_zero])
  have hreal : ∀ x : ℝ, x ≠ 0 → turn (x : ℂ) = 1 := fun x hx => by
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    rw [turn, Complex.norm_real, Real.norm_eq_abs]
    rcases hx.lt_or_gt with hn | hp
    · rw [abs_of_neg hn]
      push_cast
      rw [div_neg, div_self hx', neg_one_sq]
    · rw [abs_of_pos hp, div_self hx', one_pow]
  rw [turn_mul, turn_mul, hreal r hr.ne', one_mul, Complex.ofRealHom_eq_coe, hreal _ hR0, mul_one,
    turn, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

include hq hfib hbij in
omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
/-- The rotation along an arc: twice the change of argument of the edge path. -/
theorem exists_isBoundaryAngle {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    {w : ℝ × ℝ → X} {F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {Kp Km : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {T : ℝ} {x y : X} {j : ℝ}
    (hwp : ∀ t, T ≤ t → w (j, t) = y) (hwm : ∀ t, t ≤ -T → w (j, t) = x)
    (hF : ∀ t, IsUnit (F (j, t)) ∧ Commute (F (j, t)) (mulI d))
    (hFp : ∀ t, T ≤ t → F (j, t) = Kp) (hFm : ∀ t, t ≤ -T → F (j, t) = Km)
    {G : ℝ → Submodule ℝ (Fin d → ℂ)}
    (hedge : ∀ t, ∃ σ : Fin d → Circle, q (fun i => c i (σ i)) = w (j, t) ∧
      ∀ v, v ∈ G t ↔ ∃ δ : Fin d → ℝ, torusVector q c σ (fun k => (δ k : ℂ)) = F (j, t) v)
    {a : ℝ} (ha : IsArgumentChange G a) {u : C(closedBall (0 : ℂ) 1, X)}
    (hux : diskExtension u (-Complex.I) = x) (huy : diskExtension u Complex.I = y)
    (hu : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ Complex.I → z ≠ -Complex.I →
      diskExtension u z = w (stripPoint z))
    {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hΨ : Ψ = cornerExtend (fun p => toComplex (Ring.inverse (F p)))
      (toComplex (Ring.inverse Km)) (toComplex (Ring.inverse Kp)))
    {t₀ t₁ : ℝ} (harc : ∀ θ ∈ Icc t₀ t₁, Complex.exp (θ * Complex.I) ≠ Complex.I →
      Complex.exp (θ * Complex.I) ≠ -Complex.I →
        (stripPoint (Complex.exp (θ * Complex.I))).1 = j) :
    ∃ (ϑ : ℝ → ℝ) (b e : ℝ), IsBoundaryAngle q (fun k => range (c k)) u Ψ t₀ t₁ ϑ ∧ a = b - e ∧
      ∀ θ : ℝ, (Complex.exp (θ * Complex.I) = Complex.I → ϑ θ = 2 * b) ∧
        (Complex.exp (θ * Complex.I) = -Complex.I → ϑ θ = 2 * e) := by
  classical
  obtain ⟨fr, φ, -, hφ, hfr, b, e, hb, he, rfl⟩ := ha
  choose σ hσ hσG using hedge
  have hemb := isClosedEmbedding_torus hq hfib hc
  have hcore : ∀ t, frameDet q c (σ t) (toComplex (Ring.inverse (F (j, t)))) ≠ 0 ∧
      turn (frameDet q c (σ t) (toComplex (Ring.inverse (F (j, t))))) =
        Complex.exp ((2 * φ t : ℝ) * Complex.I) := fun t => by
    obtain ⟨hs, r, hr, hd⟩ := hfr t
    exact turn_frameDet_eq hbij hc (hF t).1 (hF t).2 (hσG t) hs hr hd
  have hlim : ∀ {l : Filter ℝ} [l.NeBot] {L t' : ℝ}, Tendsto φ l (𝓝 L) →
      (∀ᶠ t in l, w (j, t) = w (j, t') ∧ F (j, t) = F (j, t')) →
      turn (frameDet q c (σ t') (toComplex (Ring.inverse (F (j, t'))))) =
        Complex.exp ((2 * L : ℝ) * Complex.I) := by
    intro l _ L t' hL hev
    have hcont : Continuous fun s : ℝ => Complex.exp ((2 * s : ℝ) * Complex.I) := by fun_prop
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ((hcont.tendsto L).comp hL)
    filter_upwards [hev] with t ht
    have : σ t = σ t' := hemb.injective ((hσ t).trans (ht.1.trans (hσ t').symm))
    rw [Function.comp_apply, ← (hcore t).2, ht.2, this]
  have htop := hlim (t' := T) hb (by
    filter_upwards [eventually_ge_atTop T] with t ht
    rw [hwp t ht, hwp T le_rfl, hFp t ht, hFp T le_rfl]
    exact ⟨rfl, rfl⟩)
  have hbot := hlim (t' := -T) he (by
    filter_upwards [eventually_le_atBot (-T)] with t ht
    rw [hwm t ht, hwm (-T) le_rfl, hFm t ht, hFm (-T) le_rfl]
    exact ⟨rfl, rfl⟩)
  set g : ℂ → ℝ := cornerExtend (fun p => 2 * φ p.2) (2 * e) (2 * b) with hg
  have hgc : ContinuousOn g (closedBall (0 : ℂ) 1) := by
    intro z hz
    by_cases h1 : z = Complex.I
    · subst h1
      rw [ContinuousWithinAt, show g Complex.I = 2 * b by simp [hg, cornerExtend]]
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨M, hM⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 (hb.const_mul 2) ε hε)
      filter_upwards [eventually_top M] with z hz
      rcases hz with rfl | ⟨hne, hM'⟩
      · simpa [hg, cornerExtend] using hε
      · by_cases hI : z = Complex.I
        · simpa [hg, cornerExtend, hI] using hε
        · simpa only [hg, cornerExtend, if_neg hI, if_neg hne] using hM _ hM'
    by_cases h2 : z = -Complex.I
    · subst h2
      rw [ContinuousWithinAt, show g (-Complex.I) = 2 * e by simp [hg, cornerExtend, h1]]
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨M, hM⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 (he.const_mul 2) ε hε)
      filter_upwards [eventually_bot M] with z hz
      rcases hz with rfl | ⟨hne, hM'⟩
      · simpa [hg, cornerExtend, h1] using hε
      · by_cases hI : z = -Complex.I
        · simpa [hg, cornerExtend, hI, h1] using hε
        · simpa only [hg, cornerExtend, if_neg hI, if_neg hne] using hM _ hM'
    · have hmem : closedBall (0 : ℂ) 1 \ {-Complex.I, Complex.I} ∈ 𝓝[closedBall 0 1] z :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
          ((Set.toFinite ({-Complex.I, Complex.I} : Set ℂ)).isClosed.isOpen_compl.mem_nhds
            (by simp [h1, h2])))
      have hc' : ContinuousWithinAt (fun z => 2 * φ (stripPoint z).2)
          (closedBall (0 : ℂ) 1 \ {-Complex.I, Complex.I}) z :=
        (continuous_const.mul (hφ.comp Complex.continuous_im)).continuousAt.comp_continuousWithinAt
          (continuousOn_stripInv z ⟨hz, by simp [h1, h2]⟩)
      refine ((hc'.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq ?_ ?_)
      · filter_upwards [hmem] with y hy
        simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or] at hy
        simp [hg, cornerExtend, hy.2.1, hy.2.2]
      · simp [hg, cornerExtend, h1, h2]
  set s : ℂ → Fin d → Circle := cornerExtend (fun p => σ p.2) (σ (-T)) (σ T) with hs
  have hII : (-Complex.I : ℂ) ≠ Complex.I := fun e => by
    have := congrArg Complex.im e
    norm_num at this
  refine ⟨fun θ => g (Complex.exp (θ * Complex.I)), b, e, ⟨hgc.comp (by fun_prop) fun θ _ => by
    simp [Complex.norm_exp_ofReal_mul_I],
    fun θ i => c i (s (Complex.exp (θ * Complex.I)) i),
    fun θ i => velocity (c i) (s (Complex.exp (θ * Complex.I)) i),
    fun θ => frameDet q c (s (Complex.exp (θ * Complex.I))) (Ψ (Complex.exp (θ * Complex.I))),
    fun θ hθ => ?_⟩, rfl, fun θ => ⟨fun h => by simp [hg, cornerExtend, h],
      fun h => by simp [hg, cornerExtend, h, hII]⟩⟩
  set z := Complex.exp (θ * Complex.I) with hz
  have hzb : z ∈ closedBall (0 : ℂ) 1 := by
    simp [hz, Complex.norm_exp_ofReal_mul_I]
  have key : q (fun i => c i (s z i)) = diskExtension u z ∧
      frameDet q c (s z) (Ψ z) ≠ 0 ∧
      turn (frameDet q c (s z) (Ψ z)) = Complex.exp ((g z : ℝ) * Complex.I) := by
    by_cases h1 : z = Complex.I
    · simp only [hg, hs, hΨ, cornerExtend, if_pos h1]
      refine ⟨by rw [hσ T, hwp T le_rfl, h1, huy], ?_⟩
      rw [← hFp T le_rfl]
      exact ⟨(hcore T).1, htop⟩
    by_cases h2 : z = -Complex.I
    · simp only [hg, hs, hΨ, cornerExtend, if_neg h1, if_pos h2]
      refine ⟨by rw [hσ (-T), hwm (-T) le_rfl, h2, hux], ?_⟩
      rw [← hFm (-T) le_rfl]
      exact ⟨(hcore _).1, hbot⟩
    · simp only [hg, hs, hΨ, cornerExtend, if_neg h1, if_neg h2]
      have hp : stripPoint z = (j, (stripPoint z).2) := Prod.ext (harc θ hθ h1 h2) rfl
      refine ⟨by rw [hσ, hu z hzb h1 h2, ← hp], ?_⟩
      conv => enter [1, 1]; rw [hp]
      conv => enter [2, 1, 1]; rw [hp]
      exact hcore _
  refine ⟨key.1, fun i => ⟨mem_range_self _, ?_⟩, rfl, key.2.1, ?_⟩
  · simpa using isTangentVector_range_real_mul (hc.contMDiff i) (s z i) 1
  · rw [← key.2.2]
    exact sq_eq_norm_mul_turn key.2.1

include hq hfib hbij in
/-- **The Maslov index from the changes of argument.** -/
theorem hasMaslovIndex_of_frame {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) {w : ℝ × ℝ → X} {F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {Kp Km : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {T : ℝ} {x y : X}
    (hwp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, T ≤ t → w (s, t) = y)
    (hwm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, t ≤ -T → w (s, t) = x)
    (hF : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), IsUnit (F p) ∧ Commute (F p) (mulI d))
    (hFc : ∀ x₀, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w p ∈ dom d x₀ →
      ContinuousWithinAt (fun p' => (change d (w p') x₀ (w p')).restrictScalars ℝ * F p')
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) p)
    (hFp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, T ≤ t → F (s, t) = Kp)
    (hFm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, t ≤ -T → F (s, t) = Km)
    {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}
    (h₁ : ∀ t, ∃ σ : Fin d → Circle, q (fun i => a i (σ i)) = w (1, t) ∧
      ∀ v, v ∈ F₁ t ↔ ∃ δ : Fin d → ℝ, torusVector q a σ (fun k => (δ k : ℂ)) = F (1, t) v)
    (h₀ : ∀ t, ∃ σ : Fin d → Circle, q (fun i => b i (σ i)) = w (0, t) ∧
      ∀ v, v ∈ F₀ t ↔ ∃ δ : Fin d → ℝ, torusVector q b σ (fun k => (δ k : ℂ)) = F (0, t) v)
    {a₀ a₁ : ℝ} (ha₀ : IsArgumentChange F₀ a₀) (ha₁ : IsArgumentChange F₁ a₁)
    {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyDisk (torus.model q fun k => range (a k)) (torus.model q fun k => range (b k))
      x y u)
    (huw : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm u p = w p)
    {Θx Θy : ℝ} (hx : IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) x Θx)
    (hy : IsCornerAngle q (fun k => range (a k)) (fun k => range (b k)) y Θy) {μ : ℤ}
    (hμ : π * μ = a₁ - a₀ + Θy - Θx) :
    HasMaslovIndex q (fun k => range (a k)) (fun k => range (b k)) x y u μ := by
  have hux : diskExtension u (-Complex.I) = x := by
    rw [diskExtension, dif_pos (by simp)]
    exact hu.1 _ rfl
  have huy : diskExtension u Complex.I = y := by
    rw [diskExtension, dif_pos (by simp)]
    exact hu.2.1 _ rfl
  have hne : (-Complex.I : ℂ) ≠ Complex.I := fun e => by
    have := congrArg Complex.im e
    norm_num at this
  have hsp : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ Complex.I → z ≠ -Complex.I →
      stripPoint z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun z hz h1 h2 =>
    ⟨re_stripInv_mem (mem_closedBall_zero_iff.1 hz) h2 h1, trivial⟩
  have huz : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ Complex.I → z ≠ -Complex.I →
      diskExtension u z = w (stripPoint z) := fun z hz h1 h2 => by
    rw [← huw _ (hsp z hz h1 h2), StripDisc.stripForm_eq]
    congr 1
    rw [show Complex.equivRealProdCLM.symm (stripPoint z) = stripInv z from
      Complex.ext (StripDisc.re_equivRealProdCLM_symm _) (StripDisc.im_equivRealProdCLM_symm _),
      stripMap_stripInv_of_ne (mem_closedBall_zero_iff.1 hz) h2 h1]
  set Ψ := cornerExtend (fun p => toComplex (Ring.inverse (F p)))
    (toComplex (Ring.inverse Km)) (toComplex (Ring.inverse Kp)) with hΨ
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one⟩
  -- the two arcs
  have hre : ∀ θ : ℝ, (Complex.exp (θ * Complex.I)).re = Real.cos θ :=
    Complex.exp_ofReal_mul_I_re
  have hre0 : ∀ θ : ℝ, Complex.exp (θ * Complex.I) ≠ Complex.I →
      Complex.exp (θ * Complex.I) ≠ -Complex.I → Real.cos θ ≠ 0 := fun θ h1 h2 h0 => by
    have hs := Real.sin_sq_add_cos_sq θ
    rw [h0] at hs
    rcases sq_eq_one_iff.1 (show Real.sin θ ^ 2 = 1 by nlinarith) with h | h
    · exact h1 (Complex.ext (by simp [h0, hre]) (by simp [Complex.exp_ofReal_mul_I_im, h]))
    · exact h2 (Complex.ext (by simp [h0, hre]) (by simp [Complex.exp_ofReal_mul_I_im, h]))
  obtain ⟨ϑα, bα, eα, hα, hαab, hαv⟩ := exists_isBoundaryAngle hq hfib hbij ha
    (fun t ht => hwp 1 h01.2 t ht) (fun t ht => hwm 1 h01.2 t ht)
    (fun t => hF (1, t) ⟨h01.2, trivial⟩) (fun t ht => hFp 1 h01.2 t ht)
    (fun t ht => hFm 1 h01.2 t ht) h₁ ha₁ hux huy huz hΨ (t₀ := -(π / 2)) (t₁ := π / 2)
    fun θ hθ h1 h2 => re_stripInv_eq_one (Complex.norm_exp_ofReal_mul_I θ) (by
      rw [hre]
      exact lt_of_le_of_ne (Real.cos_nonneg_of_mem_Icc hθ) (hre0 θ h1 h2).symm)
  obtain ⟨ϑβ, bβ, eβ, hβ, hβab, hβv⟩ := exists_isBoundaryAngle hq hfib hbij hb
    (fun t ht => hwp 0 h01.1 t ht) (fun t ht => hwm 0 h01.1 t ht)
    (fun t => hF (0, t) ⟨h01.1, trivial⟩) (fun t ht => hFp 0 h01.1 t ht)
    (fun t ht => hFm 0 h01.1 t ht) h₀ ha₀ hux huy huz hΨ (t₀ := π / 2) (t₁ := 3 * π / 2)
    fun θ hθ h1 h2 => re_stripInv_eq_zero (Complex.norm_exp_ofReal_mul_I θ) (by
      rw [hre]
      exact lt_of_le_of_ne (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2]))
        (hre0 θ h1 h2))
  refine ⟨Ψ, ϑα, ϑβ, Θx, Θy, ?_, hα, hβ, hx, hy, ?_⟩
  · intro z₀ hz₀
    -- the frame at the point and its neighbours
    have hval : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ A, IsUnit A ∧ Commute A (mulI d) ∧
        Ψ z = toComplex (Ring.inverse A) := fun z hz => by
      by_cases h1 : z = Complex.I
      · refine ⟨Kp, ?_⟩
        rw [← hFp 0 h01.1 T le_rfl]
        exact ⟨(hF _ ⟨h01.1, trivial⟩).1, (hF _ ⟨h01.1, trivial⟩).2, by
          simp [hΨ, cornerExtend, h1, hFp 0 h01.1 T le_rfl]⟩
      by_cases h2 : z = -Complex.I
      · refine ⟨Km, ?_⟩
        rw [← hFm 0 h01.1 (-T) le_rfl]
        exact ⟨(hF _ ⟨h01.1, trivial⟩).1, (hF _ ⟨h01.1, trivial⟩).2, by
          simp [hΨ, cornerExtend, h2, hne, hFm 0 h01.1 (-T) le_rfl]⟩
      · exact ⟨F (stripPoint z), (hF _ (hsp z hz h1 h2)).1, (hF _ (hsp z hz h1 h2)).2,
          by simp [hΨ, cornerExtend, h1, h2]⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨A, hA, hAI, hΨA⟩ := hval z₀ hz₀
      have hI' : ∀ v, Ring.inverse A (Complex.I • v) = Complex.I • Ring.inverse A v := fun v =>
        (DFunLike.congr_fun (mul_ringInverse_of_intertwines hA hAI.eq) v).symm
      refine ⟨toComplex A, ContinuousLinearMap.ext fun v => ?_⟩
      rw [hΨA, ContinuousLinearMap.comp_apply,
        toComplex_apply (fun v => DFunLike.congr_fun hAI.eq v), toComplex_apply hI']
      exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ hA) v
    have hcongr : ∀ {x₀ a b : X} {K L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}, K = L → a = b →
        K.comp (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (chartAt (Fin d → ℂ) x₀).symm
            (chartAt (Fin d → ℂ) x₀ a) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) =
          L.comp (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (chartAt (Fin d → ℂ) x₀).symm
            (chartAt (Fin d → ℂ) x₀ b) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) := by
      rintro _ _ _ _ _ rfl rfl
      rfl
    by_cases h1 : z₀ = Complex.I
    · subst h1
      refine (show ContinuousWithinAt (fun _ : ℂ => (toComplex (Ring.inverse Kp)).comp
          (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
            (chartAt (Fin d → ℂ) (diskExtension u Complex.I)).symm
            (chartAt (Fin d → ℂ) (diskExtension u Complex.I) (diskExtension u Complex.I)) :
              (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))) _ _ from
          continuousWithinAt_const).congr_of_eventuallyEq ?_ (hcongr (by simp [hΨ, cornerExtend])
              rfl)
      filter_upwards [eventually_top T, self_mem_nhdsWithin] with z hz hzb
      by_cases h3 : z = Complex.I
      · subst h3
        exact hcongr (by simp [hΨ, cornerExtend]) rfl
      obtain ⟨hz2, hzT⟩ := hz.resolve_left h3
      have hm := (hsp z hzb h3 hz2).1
      refine hcongr ?_ ?_
      · simp only [hΨ, cornerExtend, if_neg h3, if_neg hz2]
        exact congrArg (fun L => toComplex (Ring.inverse L)) (hFp _ hm _ hzT)
      · exact (huz z hzb h3 hz2).trans ((hwp _ hm _ hzT).trans huy.symm)
    by_cases h2 : z₀ = -Complex.I
    · subst h2
      refine (show ContinuousWithinAt (fun _ : ℂ => (toComplex (Ring.inverse Km)).comp
          (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
            (chartAt (Fin d → ℂ) (diskExtension u (-Complex.I))).symm
            (chartAt (Fin d → ℂ) (diskExtension u (-Complex.I)) (diskExtension u (-Complex.I))) :
              (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))) _ _ from
          continuousWithinAt_const).congr_of_eventuallyEq ?_
        (hcongr (by simp [hΨ, cornerExtend, hne]) rfl)
      filter_upwards [eventually_bot (-T), self_mem_nhdsWithin] with z hz hzb
      by_cases h3 : z = -Complex.I
      · subst h3
        exact hcongr (by simp [hΨ, cornerExtend, hne]) rfl
      obtain ⟨hz2, hzT⟩ := hz.resolve_left h3
      have hm := (hsp z hzb hz2 h3).1
      refine hcongr ?_ ?_
      · simp only [hΨ, cornerExtend, if_neg h3, if_neg hz2]
        exact congrArg (fun L => toComplex (Ring.inverse L)) (hFm _ hm _ hzT)
      · exact (huz z hzb hz2 h3).trans ((hwm _ hm _ hzT).trans hux.symm)
    · set x₀ := diskExtension u z₀ with hx₀
      have hK : closedBall (0 : ℂ) 1 \ {-Complex.I, Complex.I} ∈ 𝓝[closedBall 0 1] z₀ :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
          ((Set.toFinite ({-Complex.I, Complex.I} : Set ℂ)).isClosed.isOpen_compl.mem_nhds
            (by simp [h1, h2])))
      have hσc : ContinuousWithinAt stripPoint (closedBall (0 : ℂ) 1 \ {-Complex.I, Complex.I})
          z₀ :=
        (Complex.continuous_re.prodMk Complex.continuous_im).continuousAt.comp_continuousWithinAt
          (continuousOn_stripInv z₀ ⟨hz₀, by simp [h1, h2]⟩)
      have hmaps : MapsTo stripPoint (closedBall (0 : ℂ) 1 \ {-Complex.I, Complex.I})
          (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := fun z hz => by
        simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or] at hz
        exact hsp z hz.1 hz.2.2 hz.2.1
      have hp₀ := hsp z₀ hz₀ h1 h2
      have hx0w : w (stripPoint z₀) = x₀ := (huz z₀ hz₀ h1 h2).symm
      set A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
        (change d (w p) x₀ (w p)).restrictScalars ℝ * F p with hA
      have hmem0 : w (stripPoint z₀) ∈ dom d x₀ := by rw [hx0w]; exact mem_chart_source _ _
      have hA0 : IsUnit (A (stripPoint z₀)) := by
        refine IsUnit.mul ?_ (hF _ hp₀).1
        rw [hx0w, change_self (mem_chart_source _ x₀)]
        exact isUnit_one
      have hAc : ContinuousWithinAt (fun z => toComplex (Ring.inverse (A (stripPoint z))))
          (closedBall (0 : ℂ) 1 \ {-Complex.I, Complex.I}) z₀ := by
        obtain ⟨U, hU⟩ := hA0
        have hi : ContinuousAt Ring.inverse (A (stripPoint z₀)) :=
          hU ▸ U.continuousAt_ringInverse
        have hcomp : ContinuousWithinAt (fun z => A (stripPoint z))
            (closedBall (0 : ℂ) 1 \ {-Complex.I, Complex.I}) z₀ :=
          (hFc x₀ _ hp₀ hmem0).comp hσc hmaps
        exact (continuous_toComplex.continuousAt.comp hi).comp_continuousWithinAt
          (f := fun z => A (stripPoint z)) hcomp
      refine (hAc.mono_of_mem_nhdsWithin hK).congr_of_eventuallyEq_of_mem ?_ hz₀
      have hnear : ∀ᶠ z in 𝓝[closedBall (0 : ℂ) 1] z₀, diskExtension u z ∈ dom d x₀ :=
        (MultiplicityUnique.continuousOn_diskExtension u z₀ hz₀).preimage_mem_nhdsWithin
          ((chartAt (Fin d → ℂ) _).open_source.mem_nhds (mem_chart_source _ _))
      filter_upwards [hK, hnear] with z hz hzx
      simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or] at hz
      rw [huz z hz.1 hz.2.2 hz.2.1] at hzx ⊢
      obtain ⟨hFu, hFI⟩ := hF _ (hsp z hz.1 hz.2.2 hz.2.1)
      set p := stripPoint z with hp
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
      have hFI' : ∀ v, F p (Complex.I • v) = Complex.I • F p v := fun v =>
        DFunLike.congr_fun hFI.eq v
      have hAI : Commute (A p) (mulI d) := by
        refine Commute.mul_left ?_ hFI
        exact ContinuousLinearMap.ext fun v => map_smul (change d (w p) x₀ (w p)) _ v
      have hI1 : ∀ v, Ring.inverse (A p) (Complex.I • v) = Complex.I • Ring.inverse (A p) v :=
        fun v => (DFunLike.congr_fun (mul_ringInverse_of_intertwines hAu hAI.eq) v).symm
      have hI2 : ∀ v, Ring.inverse (F p) (Complex.I • v) = Complex.I • Ring.inverse (F p) v :=
        fun v => (DFunLike.congr_fun (mul_ringInverse_of_intertwines hFu hFI.eq) v).symm
      rw [mfderiv_chartAt_symm hzx]
      simp only [hΨ, cornerExtend, if_neg hz.2.2, if_neg hz.2.1]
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
  · have e1 : Complex.exp ((π / 2 : ℝ) * Complex.I) = Complex.I := by
      apply Complex.ext
      · simp
      · simp
    have e2 : Complex.exp ((-(π / 2) : ℝ) * Complex.I) = -Complex.I := by
      apply Complex.ext
      · simp [Complex.exp_re]
      · simp [Complex.exp_im]
    have e3 : Complex.exp ((3 * π / 2 : ℝ) * Complex.I) = -Complex.I := by
      rw [show ((3 * π / 2 : ℝ) : ℂ) * Complex.I =
          ((π / 2 : ℝ) : ℂ) * Complex.I + π * Complex.I by push_cast; ring, Complex.exp_add,
        Complex.exp_pi_mul_I, e1, mul_neg_one]
    rw [(hαv _).1 e1, (hαv _).2 e2, (hβv _).2 e3, (hβv _).1 e1]
    linarith

end FloerAnalysis.IndexBridge
