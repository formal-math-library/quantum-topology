import Canon.CobordismLow.Framed.VerticalComposite
import Canon.Lemmas.CobordismLow.TangentSpan
import Canon.Lemmas.CobordismLow.Turning
import Canon.Lemmas.CobordismLow.Curves

/-!
# A line in a surface equivalent to the plane carries no turns

If a framed surface is equivalent, relative to the outside of a compact set, to the plane with its
constant framing, then along every horizontal line in it that is standard outside a bounded
interval the framing makes no turns, since the image of the line is an embedded line in the plane.
In particular the strand with `n ≠ 0` turns is not isomorphic to the straight strand.

## Main results

* `CobordismLow.FramedSurface.winding_line_eq_zero`
* `CobordismLow.FramedSurface.not_isEquivalent_of_twist`
* `CobordismLow.FramedTwoBordism.not_isEquivalent_id_of_isVertComp`
-/

open Set Topology Filter Complex
open scoped ContDiff Real

noncomputable section

namespace CobordismLow

/-- The time and the height of a point of `ℝ × (ℝ × ℓ²)` as a complex number. -/
def timeHeight : SurfaceSpace →L[ℝ] ℂ :=
  (ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ Ambient).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient)))) +
    I • ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient))

/-- The time is the real part and the height the imaginary part. -/
theorem timeHeight_apply (q : SurfaceSpace) : timeHeight q = q.2.1 + q.1 * I := by
  simp [timeHeight, mul_comm]

/-- A vector tangent to the plane through the origin has no component in the position. -/
theorem snd_eq_zero_of_mem_span {S : Set SurfaceSpace} (hS : ∀ q ∈ S, q.2.2 = 0)
    {p v : SurfaceSpace} (hp : p ∈ S) (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ S p)) :
    v.2.2 = 0 := by
  set L := (ContinuousLinearMap.snd ℝ ℝ Ambient).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))
  have h : HasFDerivWithinAt L (0 : SurfaceSpace →L[ℝ] Ambient) S p :=
    (hasFDerivWithinAt_const (0 : Ambient) p S).congr (fun q hq ↦ hS q hq) (hS p hp)
  exact eqOn_span_tangentConeAt L.hasFDerivWithinAt h hv

namespace FramedSurface

/-- In a surface equivalent to the standard plane through the origin, the coordinates of the
horizontal direction in the framing, along a horizontal line that is standard outside a bounded
interval, make no turns. -/
theorem winding_line_eq_zero {S : FramedSurface} {s₀ : ℝ} {c₀ c₁ : ℝ → ℝ}
    (hST : S.IsEquivalent FramedPoints.positive.sheet)
    (hmem : ∀ t : ℝ, ((s₀, (t, 0)) : SurfaceSpace) ∈ S.carrier)
    (hvec : ∀ t : ℝ, c₀ t • S.frame (s₀, (t, 0)) 0 + c₁ t • S.frame (s₀, (t, 0)) 1 =
      (0, (1, 0)))
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) :
    ∃ R : ℝ, ∀ a b, a < -R → R < b → winding (fun t ↦ (c₁ t : ℂ) + c₀ t * I) a b = 0 := by
  obtain ⟨K, hK, f, g, ⟨hf, -, hinv⟩, ⟨hfd, -⟩, ⟨hfix, -⟩, H, ⟨hHc, -, hHt, hHo⟩, hH0, hH1⟩ := hST
  obtain ⟨R, hR⟩ : ∃ R, ∀ x ∈ K, ‖x‖ ≤ R := hK.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨line, hline⟩ : ∃ line : ℝ → SurfaceSpace, line = fun t ↦ (s₀, (t, 0)) := ⟨_, rfl⟩
  have hmem' : ∀ t, line t ∈ S.carrier := fun t ↦ hline ▸ hmem t
  have hout : ∀ t, R < |t| → heightTime (line t) ∉ K := fun t ht hmemK ↦ by
    have := (hR _ hmemK)
    rw [hline, heightTime, norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at this
    linarith [this.2]
  have hline' : ∀ t, HasDerivAt line ((0, (1, 0)) : SurfaceSpace) t := fun t ↦ hline ▸
    (hasDerivAt_const t s₀).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : Ambient)))
  have hsmooth : ContDiff ℝ ∞ (f ∘ line) := by
    rw [← contDiffOn_univ]
    refine hfd.comp ?_ fun t _ ↦ hmem' t
    rw [hline, contDiffOn_univ]
    exact contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  -- the image of the line and its velocity in the framing pushed forward
  have hmemT : ∀ t, f (line t) ∈ FramedPoints.positive.sheet.carrier := fun t ↦ hf (hmem' t)
  have hzero : ∀ q ∈ FramedPoints.positive.sheet.carrier, q.2.2 = 0 := fun q hq ↦ by
    simpa [FramedPoints.sheet, FramedPoints.positive, FramedPoints.singleton] using hq
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ → ℝ → SurfaceSpace, ξ = fun τ t ↦
      c₀ t • H τ (f (line t)) 0 + c₁ t • H τ (f (line t)) 1 := ⟨_, rfl⟩
  have hvel : ∀ t, HasDerivAt (f ∘ line) (ξ 0 t) t := fun t ↦ by
    have hd := ((hfd.differentiableOn (by simp)) _ (hmem' t)).hasFDerivWithinAt.comp_hasDerivAt t
      (hline' t) (.of_forall hmem')
    refine hd.congr_deriv ?_
    have hgf : g (f (line t)) = line t := hinv.1 (hmem' t)
    simp only [hξ, hH0 _ (hmemT t), pushFrame, hgf, ← map_smul, ← map_add]
    rw [show c₀ t • S.frame (line t) 0 + c₁ t • S.frame (line t) 1 = (0, (1, 0)) from
      hline ▸ hvec t]
  have hξ0 : ∀ τ t, timeHeight (ξ τ t) ≠ 0 := fun τ t h ↦ by
    obtain ⟨-, hli, hspan⟩ := hHt τ _ (hmemT t)
    have hu : (ξ τ t).2.2 = 0 :=
      snd_eq_zero_of_mem_span hzero (hmemT t) (hξ ▸ Submodule.add_mem _
        (Submodule.smul_mem _ _ (hspan 0)) (Submodule.smul_mem _ _ (hspan 1)))
    rw [timeHeight_apply] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    have hξz : ξ τ t = 0 := Prod.ext him (Prod.ext hre hu)
    have hc : c₀ t = 0 ∧ c₁ t = 0 := by
      have := Fintype.linearIndependent_iff.1 hli ![c₀ t, c₁ t]
        (by simpa [Fin.sum_univ_two, hξ] using hξz)
      exact ⟨this 0, this 1⟩
    have := hvec t
    simp only [hc.1, hc.2, zero_smul, add_zero] at this
    exact one_ne_zero (congrArg (fun q : SurfaceSpace ↦ q.2.1) this).symm
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → ℂ, γ = fun t ↦ timeHeight (f (line t)) := ⟨_, rfl⟩
  have hγ' : ∀ t, HasDerivAt γ (timeHeight (ξ 0 t)) t := fun t ↦ hγ ▸
    timeHeight.hasFDerivAt.comp_hasDerivAt t (hvel t)
  have hderiv : deriv γ = fun t ↦ timeHeight (ξ 0 t) := funext fun t ↦ (hγ' t).deriv
  have hcd : ContDiff ℝ 1 γ := hγ ▸ (timeHeight.contDiff.comp hsmooth).of_le (by simp)
  have hinj : Function.Injective γ := fun s t h ↦ by
    simp only [hγ, timeHeight_apply] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    have heq : f (line s) = f (line t) := Prod.ext him (Prod.ext hre
      ((hzero _ (hmemT s)).trans (hzero _ (hmemT t)).symm))
    have := congrArg g heq
    rw [hinv.1 (hmem' s), hinv.1 (hmem' t)] at this
    simpa [hline] using this
  have hγout : ∀ t, R < |t| → γ t = t + s₀ * I := fun t ht ↦ by
    rw [hγ]
    simp only [hfix _ (hmem' t) (hout t ht), timeHeight_apply]
    simp [hline]
  have hder1 : ∀ t, R < |t| → deriv γ t = 1 := fun t ht ↦ by
    have : γ =ᶠ[𝓝 t] fun u : ℝ ↦ (u : ℂ) + s₀ * I := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] using fun u ↦ hγout u
    rw [this.deriv_eq]
    exact (ofRealCLM.hasDerivAt.add_const _).deriv
  refine ⟨R, fun a b ha hb ↦ ?_⟩
  have hturn := winding_deriv_eq_zero_of_straight hcd (fun t ↦ hderiv ▸ hξ0 0 t) hinj
    (fun t ht ↦ by simp [hγout t ht]) hder1 ha hb
  -- deform the pushed forward framing into the constant one
  have hcontH : ∀ i, Continuous fun x : ℝ × ℝ ↦ H x.1 (f (line x.2)) i := fun i ↦
    (continuous_apply i).comp (hHc.comp_continuous
      (continuous_fst.prodMk (hsmooth.continuous.comp continuous_snd))
      fun x ↦ ⟨trivial, hmemT x.2⟩)
  have hcont : Continuous fun x : ℝ × ℝ ↦ timeHeight (ξ x.1 x.2) := by
    rw [hξ]
    exact timeHeight.continuous.comp (((hc₀.comp continuous_snd).smul (hcontH 0)).add
      ((hc₁.comp continuous_snd).smul (hcontH 1)))
  have hfixed : ∀ t, R < |t| → ∀ τ, timeHeight (ξ τ t) = timeHeight (ξ 0 t) := fun t ht τ ↦ by
    have hne : heightTime (f (line t)) ∉ K := by rw [hfix _ (hmem' t) (hout t ht)]; exact hout t ht
    simp only [hξ, hHo _ _ (hmemT t) hne]
  have hfix' := winding_eq_of_homotopy hcont hξ0 (a := a) (b := b)
    (hfixed a (by linarith [neg_le_abs a])) (hfixed b (by linarith [le_abs_self b])) 1
  have h1 : (fun t ↦ timeHeight (ξ 1 t)) = fun t ↦ (c₁ t : ℂ) + c₀ t * I := by
    funext t
    have h0 : (f (line t)).2.2 = 0 := hzero _ (hmemT t)
    simp [hξ, hH1 _ (hmemT t), timeHeight_apply, FramedPoints.sheet, FramedPoints.positive,
      FramedPoints.singleton, h0]
  rw [← h1, hfix', ← hderiv, hturn]

/-- A surface that contains a horizontal line along which it is the strand with `n ≠ 0` turns is
not equivalent to the standard plane through the origin. -/
theorem not_isEquivalent_of_twist {S : FramedSurface} {s₀ : ℝ} {n : ℤ} (hn : n ≠ 0)
    (h : AgreeOn {q | q.1 = s₀} S (Models.twistSurface n)) :
    ¬ S.IsEquivalent FramedPoints.positive.sheet := fun hST ↦ by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ → ℝ, θ = Models.twistAngle n := ⟨_, rfl⟩
  have hθc : Continuous θ := by
    rw [hθ]
    unfold Models.twistAngle
    exact continuous_const.mul
      (Real.smoothTransition.continuous.comp (by fun_prop))
  obtain ⟨R, hR⟩ := winding_line_eq_zero (s₀ := s₀) (c₀ := fun t ↦ Real.sin (θ t))
    (c₁ := fun t ↦ Real.cos (θ t)) hST
    (fun t ↦ (h (s₀, (t, 0)) rfl).1.2 (Models.mem_twistSurface.2 rfl))
    (fun t ↦ by
      rw [(h (s₀, (t, 0)) rfl).2, Models.twistSurface_frame rfl 0, Models.twistSurface_frame rfl 1]
      simp only [Models.rotatedBasis, ← hθ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, smul_eq_mul]
      refine Prod.ext (by ring) (Prod.ext ?_ rfl)
      linear_combination Real.sin_sq_add_cos_sq (θ t))
    (by fun_prop) (by fun_prop)
  have := hR (-(|R| + 1)) (|R| + 1) (by linarith [le_abs_self R]) (by linarith [le_abs_self R])
  rw [winding_polar (r := fun _ ↦ 1) continuous_const (fun _ ↦ one_pos) hθc
    (fun t ↦ by simp [exp_mul_I, ofReal_cos, ofReal_sin])] at this
  rw [hθ] at this
  simp only [Models.twistAngle] at this
  rw [Real.smoothTransition.one_of_one_le (by linarith [abs_nonneg R]),
    Real.smoothTransition.zero_of_nonpos (by linarith [abs_nonneg R])] at this
  simp [Real.pi_ne_zero, hn] at this

end FramedSurface

namespace FramedTwoBordism

open FramedSurface

/-- No composite of 2-bordisms from the straight strand to the strand with `n ≠ 0` turns and back
is equivalent to the cylinder, so the two strands are not isomorphic. -/
theorem not_isEquivalent_id_of_isVertComp {n : ℤ} (hn : n ≠ 0)
    {M : FramedBordism FramedPoints.positive FramedPoints.positive}
    (hM : M.toSurface = FramedPoints.positive.sheet) {S : FramedTwoBordism M (Models.twist n)}
    {T : FramedTwoBordism (Models.twist n) M} {U : FramedTwoBordism M M}
    (hU : IsVertComp S T U) : ¬ U.IsEquivalent (.id M) := by
  obtain ⟨c, k₁, k₂, hk, hS, -, hUS, -⟩ := hU
  intro h
  refine not_isEquivalent_of_twist (s₀ := (k₁ + k₂) / 2) hn (fun q hq ↦ ?_)
    (hM ▸ h : U.toSurface.IsEquivalent FramedPoints.positive.sheet)
  have hlt : q ∈ belowHeight k₂ := by
    change q.1 < k₂
    linarith [show q.1 = (k₁ + k₂) / 2 from hq]
  have hgt : q ∈ aboveHeight k₁ := by
    change k₁ < q.1
    linarith [show q.1 = (k₁ + k₂) / 2 from hq]
  exact ⟨(hUS q hlt).1.trans (hS q hgt).1, (hUS q hlt).2.trans (hS q hgt).2⟩

end FramedTwoBordism

end CobordismLow
