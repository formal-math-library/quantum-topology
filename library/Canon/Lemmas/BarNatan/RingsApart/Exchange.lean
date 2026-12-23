/-
Two rings side by side change places and heights.
-/
import Canon.Lemmas.BarNatan.RingsApart.Frames
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedFamilies.Ends

/-!
# Two rings change places

Two rings lie side by side, the right one higher than the left one.  They go half a turn around the
point in the middle, and the left one rises while the right one sinks, so that each of them comes to
lie where the other one was.  Seen from above they never cross, so this is an isotopy of the plane.

## Main definitions and results

* `AdditionalLemmas.Rings.exchangeTrace`: the surface that the rings sweep out.
* `AdditionalLemmas.Rings.isShownBy_exchange`, `AdditionalLemmas.Rings.isShownBy_exchange_reverse`: it shows
  the steps that exchange the numbers of two rings, and so does the same surface seen backwards.
-/

open Diagram Diagram.Witness Knot FurtherTheorems.TangleCobordism Set
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas.Rings

/-- A ring that has gone by the angle `φ` around the point in the middle, from the left place. -/
def ringAt (φ θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[4 / 3 * (1 - Real.cos φ) + Real.cos θ, Real.sin θ - 4 / 3 * Real.sin φ, (1 - Real.cos φ) / 2]

theorem contDiff_ringAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => ringAt (f x) (g x) := by
  have h1 := Real.contDiff_cos.comp hf
  have h2 := Real.contDiff_sin.comp hf
  have h3 := Real.contDiff_cos.comp hg
  have h4 := Real.contDiff_sin.comp hg
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact (contDiff_const.mul (contDiff_const.sub h1)).add h3
  · exact h4.sub (contDiff_const.mul h2)
  · exact (contDiff_const.sub h1).div_const 2

theorem periodic_ringAt (φ : ℝ) : Function.Periodic (ringAt φ) (2 * Real.pi) := fun θ => by
  simp [ringAt]

theorem vertProj_deriv_ringAt (φ θ : ℝ) :
    vertProj (deriv (ringAt φ) θ) = !₂[-Real.sin θ, Real.cos θ] := by
  have hd : DifferentiableAt ℝ (ringAt φ) θ :=
    (contDiff_ringAt contDiff_const contDiff_id).differentiable (by simp) θ
  ext k
  fin_cases k
  · exact (deriv_euclidean_apply hd 0).trans (((Real.hasDerivAt_cos θ).const_add _).deriv)
  · exact (deriv_euclidean_apply hd 1).trans (((Real.hasDerivAt_sin θ).sub_const _).deriv)

theorem vertProj_deriv_ringAt_ne_zero (φ θ : ℝ) : vertProj (deriv (ringAt φ) θ) ≠ 0 := fun h => by
  rw [vertProj_deriv_ringAt] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  have h2 := Real.sin_sq_add_cos_sq θ
  simp only [PiLp.zero_apply] at h0 h1
  simp at h0 h1
  rw [h0, h1] at h2
  norm_num at h2

/-- Seen from above, two rings at opposite places are apart. -/
theorem sameParam_of_vertProj_ringAt (φ : ℝ) (i j : Fin 2) (s t : ℝ)
    (h : vertProj (ringAt (φ + i * Real.pi) s) = vertProj (ringAt (φ + j * Real.pi) t)) :
    SameParam i j s t := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  have h2 := Real.sin_sq_add_cos_sq φ
  have h3 := Real.sin_sq_add_cos_sq s
  have h4 := Real.sin_sq_add_cos_sq t
  fin_cases i <;> fin_cases j <;> simp [vertProj, ringAt] at h0 h1
  · exact ⟨rfl, exists_int_sub_eq_of_cos_eq_of_sin_eq h0 h1⟩
  · rw [show Real.cos φ = 3 / 8 * (Real.cos s - Real.cos t) by linarith,
      show Real.sin φ = 3 / 8 * (Real.sin s - Real.sin t) by linarith] at h2
    nlinarith [sq_nonneg (Real.cos s + Real.cos t), sq_nonneg (Real.sin s + Real.sin t)]
  · rw [show Real.cos φ = 3 / 8 * (Real.cos t - Real.cos s) by linarith,
      show Real.sin φ = 3 / 8 * (Real.sin t - Real.sin s) by linarith] at h2
    nlinarith [sq_nonneg (Real.cos s + Real.cos t), sq_nonneg (Real.sin s + Real.sin t)]
  · exact ⟨rfl, exists_int_sub_eq_of_cos_eq_of_sin_eq h0 h1⟩

/-- The two rings when they have gone by the angle `φ`. -/
def exchangeLink (φ : ℝ) : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Link.ofContDiff (fun i => ringAt (φ + i * Real.pi))
    (fun _ => contDiff_ringAt contDiff_const contDiff_id) (fun _ => periodic_ringAt _)
    (fun _ t h => vertProj_deriv_ringAt_ne_zero _ t (by rw [h]; ext k; fin_cases k <;> rfl))
    fun i j s t h => sameParam_of_vertProj_ringAt φ i j s t (congrArg vertProj h)

theorem exchangeLink_zero : exchangeLink 0 = bigonFamily 0 := by
  rw [bigonFamily_of_le (by norm_num)]
  refine Link.ext fun i θ => ?_
  fin_cases i
  · refine Eq.trans ?_ (bigonLink_zero_apply_zero θ).symm
    simp [exchangeLink, ringAt]
  · refine Eq.trans ?_ (bigonLink_zero_apply_one θ).symm
    simp [exchangeLink, ringAt]
    norm_num

theorem exchangeLink_pi (i : Fin 2) (θ : ℝ) :
    exchangeLink Real.pi i θ = bigonFamily 0 (Equiv.swap 0 1 i) θ := by
  rw [← exchangeLink_zero]
  show ringAt (Real.pi + i * Real.pi) θ = ringAt (0 + (Equiv.swap 0 1 i : Fin 2) * Real.pi) θ
  fin_cases i <;> simp [ringAt]

/-- The rings go half a turn between the times `1 / 3` and `2 / 3`. -/
def exchangeFamily (t : ℝ) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  exchangeLink (smoothStep (1 / 3) (2 / 3) t * Real.pi)

theorem exchangeFamily_of_le {t : ℝ} (ht : t ≤ 1 / 3) : exchangeFamily t = bigonFamily 0 := by
  rw [exchangeFamily, smoothStep_of_le (by norm_num) ht, zero_mul, exchangeLink_zero]

theorem exchangeFamily_of_ge {t : ℝ} (ht : 2 / 3 ≤ t) :
    exchangeFamily t = exchangeLink Real.pi := by
  rw [exchangeFamily, smoothStep_of_ge (by norm_num) ht, one_mul]

theorem contDiff_exchangeFamily (i : Fin 2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => exchangeFamily p.1 i p.2 :=
  contDiff_ringAt ((((contDiff_smoothStep _ _).comp contDiff_fst).mul contDiff_const).add
    contDiff_const) contDiff_snd

/-- **Two rings change places**: the surface that they sweep out. -/
def exchangeTrace : LinkCobordism (bigonFamily 0) (bigonFamily 0) :=
  withEnds (e₀ := Equiv.refl _) (φ₀ := fun _ => id) (e₁ := Equiv.swap 0 1) (φ₁ := fun _ => id)
    (LinkCobordism.ofFamily exchangeFamily contDiff_exchangeFamily (ε := 1 / 3) (by norm_num)
      (fun t ht => by rw [exchangeFamily_of_le ht.le, exchangeFamily_of_le (by norm_num)])
      fun t ht => by rw [exchangeFamily_of_ge (by linarith), exchangeFamily_of_ge (by norm_num)])
    ⟨fun _ => isCircleReparam_id, fun i s => by rw [exchangeFamily_of_le (by norm_num)]; rfl⟩
    ⟨fun _ => isCircleReparam_id, fun i s => by
      rw [exchangeFamily_of_ge (by norm_num), exchangeLink_pi, Equiv.swap_apply_self]; rfl⟩

variable {X Y : Σ P : PD, P.Orientation} {hX : X.1.numCrossings = 0} {hY : Y.1.numCrossings = 0}
  {p : Fin X.1.loops ≃ Fin 2} {q : Fin Y.1.loops ≃ Fin 2} {s : MovieStep X Y}

theorem isRealizedBy_exchange (hk : s.kind = .isotopy)
    (h : ∀ j j', s.loop j j' ↔ q j' = Equiv.swap 0 1 (p j)) :
    s.IsRealizedBy (apartFrame hX p) (apartFrame hY q) exchangeTrace := by
  unfold MovieStep.IsRealizedBy
  rw [hk]
  refine ⟨exchangeFamily, (Equiv.swap 0 1 : Equiv.Perm (Fin 2)), ⟨contDiff_exchangeFamily,
    exchangeFamily_of_le (by norm_num), fun i θ => ?_, fun t _ x => Iff.rfl⟩, fun t _ =>
    ⟨_, PlaneDiagram.isProjectionOf_ofLinkInjective (exchangeFamily t)
      (fun i θ => vertProj_deriv_ringAt_ne_zero _ θ) (sameParam_of_vertProj_ringAt _)⟩,
    fun d => (Fin.cast hX d.1).elim0, h, fun _ d => (Fin.cast hY d.1).elim0,
    fun d => (Fin.cast hX d.1).elim0⟩
  rw [exchangeFamily_of_ge (by norm_num)]
  exact exchangeLink_pi i θ

theorem isShownBy_exchange (hk : s.kind = .isotopy)
    (h : ∀ j j', s.loop j j' ↔ q j' = Equiv.swap 0 1 (p j)) :
    s.IsShownBy (apartFrame hX p) (apartFrame hY q) exchangeTrace :=
  isShownBy_of_isRealizedBy (isRealizedBy_exchange hk h)

/-- The rings go back on the same way. -/
theorem isShownBy_exchange_reverse (hk : s.kind = .isotopy)
    (h : ∀ j j', s.loop j j' ↔ q j' = Equiv.swap 0 1 (p j)) :
    s.IsShownBy (apartFrame hX p) (apartFrame hY q) exchangeTrace.reverse := by
  have hs : s.reverse.IsRealizedBy (apartFrame hY q) (apartFrame hX p) exchangeTrace :=
    isRealizedBy_exchange (by rw [s.kind_reverse, hk]; rfl) fun j' j => (h j j').trans
      (eq_comm.trans (Equiv.swap_apply_eq_iff))
  exact isShownBy_of_isRealizedBy (s.reverse_reverse ▸ hs.reverse)

end AdditionalLemmas.Rings

end
