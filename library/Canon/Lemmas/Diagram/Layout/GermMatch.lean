/-
Matching the germs of curves at a node of a plane layout.
-/
import Canon.Lemmas.Analysis.GermPush
import Canon.Lemmas.Diagram.Layout.Motion
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Matching germs at a node

Two transversal curves through a point are carried to two others that cross in the same direction
by the end of an isotopy of the plane with small support; so is one immersed curve to another.  If
the first branches agree already, the second one is carried to its aim without moving the first.

## Main results

* `Diagram.Layout.exists_crossMatch`, `Diagram.Layout.exists_curveMatch`.
* `Diagram.Layout.exists_branchMatch`.
-/

open Set Filter Metric Function
open scoped ContDiff Topology

noncomputable section

namespace Diagram.Layout

variable {a b A B : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ t₀ : ℝ} {N : EuclideanSpace ℝ (Fin 2)}

/-- The chart of two curves through a point: the first along the first axis, the second along the
second. -/
def crossChart (a b : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ t₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  a (s₀ + x 0) + b (t₀ + x 1) - a s₀

/-- On the first axis the chart of a crossing follows the first curve. -/
theorem crossChart_first (hN : a s₀ = b t₀) (s : ℝ) :
    crossChart a b s₀ t₀ (s • EuclideanSpace.single 0 (1 : ℝ)) = a (s₀ + s) := by
  simp [crossChart, hN]

/-- On the second axis the chart of a crossing follows the second curve. -/
theorem crossChart_second (t : ℝ) :
    crossChart a b s₀ t₀ (t • EuclideanSpace.single 1 (1 : ℝ)) = b (t₀ + t) := by
  simp [crossChart]

/-- The chart of a crossing sends the origin to the crossing point. -/
theorem crossChart_zero (hN : a s₀ = b t₀) : crossChart a b s₀ t₀ 0 = a s₀ := by
  simp [crossChart, hN]

/-- The chart of a crossing is smooth. -/
theorem contDiff_crossChart (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (crossChart a b s₀ t₀) :=
  ((ha.comp (contDiff_const.add (contDiff_euclidean.1 contDiff_id 0))).add
    (hb.comp (contDiff_const.add (contDiff_euclidean.1 contDiff_id 1)))).sub contDiff_const

/-- The derivative of the chart at the origin sends the axes to the two velocities. -/
theorem fderiv_crossChart_apply (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (crossChart a b s₀ t₀) 0 v = v 0 • deriv a s₀ + v 1 • deriv b t₀ := by
  have hp : ∀ i : Fin 2, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => x i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasDerivAt a (deriv a s₀) (s₀ + (0 : EuclideanSpace ℝ (Fin 2)) 0) := by
    simpa using (ha.differentiable (by simp) s₀).hasDerivAt
  have h2 : HasDerivAt b (deriv b t₀) (t₀ + (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    simpa using (hb.differentiable (by simp) t₀).hasDerivAt
  have h := ((h1.hasFDerivAt.comp 0 ((hp 0).const_add s₀)).add
    (h2.hasFDerivAt.comp 0 ((hp 1).const_add t₀))).sub_const (a s₀)
  rw [show crossChart a b s₀ t₀ = fun x => a (s₀ + x 0) + b (t₀ + x 1) - a s₀ from rfl]
  erw [h.fderiv]
  simp

/-- The Jacobian of the chart at the origin is the determinant of the two velocities. -/
theorem det_fderiv_crossChart (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    (fderiv ℝ (crossChart a b s₀ t₀) 0).det = planeDet (deriv a s₀) (deriv b t₀) := by
  have h := planeDet_clm (fderiv ℝ (crossChart a b s₀ t₀) 0) (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 1 1)
  simp [fderiv_crossChart_apply ha hb, planeDet] at h
  exact h.symm

/-- **Matching a crossing.**  Two transversal curves through a point are carried to two others
that cross there in the same direction by an isotopy supported near the point. -/
theorem exists_crossMatch (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (hab : a s₀ = b t₀) (hAB : A s₀ = B t₀) (haA : a s₀ = A s₀)
    (hdet : 0 < planeDet (deriv a s₀) (deriv b t₀) * planeDet (deriv A s₀) (deriv B t₀))
    {O : Set (EuclideanSpace ℝ (Fin 2))} (hO : O ∈ 𝓝 (a s₀)) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
      (φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      CompactFamily.IsIsotopy C φ ∧ C ⊆ O ∧ (∀ᶠ s in 𝓝 s₀, φ 1 (a s) = A s) ∧
        ∀ᶠ t in 𝓝 t₀, φ 1 (b t) = B t := by
  obtain ⟨C, φ, hφ, hC, he⟩ := CompactFamily.exists_isIsotopy_germ
    (contDiff_crossChart (s₀ := s₀) (t₀ := t₀) ha hb)
    (contDiff_crossChart (s₀ := s₀) (t₀ := t₀) hA hB)
    (x₀ := 0) (by rw [crossChart_zero hab, crossChart_zero hAB, haA])
    (by rwa [det_fderiv_crossChart ha hb, det_fderiv_crossChart hA hB])
    (O := O) (by rwa [crossChart_zero hab])
  refine ⟨C, φ, hφ, hC, ?_, ?_⟩
  · have hc : Tendsto (fun s : ℝ => (s - s₀) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (𝓝 s₀) (𝓝 0) :=
      ((continuous_id.sub continuous_const).smul continuous_const).tendsto' _ _ (by simp)
    filter_upwards [hc.eventually he] with s hs
    rwa [crossChart_first hab, crossChart_first hAB, add_sub_cancel] at hs
  · have hc : Tendsto (fun t : ℝ => (t - t₀) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (𝓝 t₀) (𝓝 0) :=
      ((continuous_id.sub continuous_const).smul continuous_const).tendsto' _ _ (by simp)
    filter_upwards [hc.eventually he] with t ht
    rwa [crossChart_second, crossChart_second, add_sub_cancel] at ht

/-- The quarter turn makes a positive pair of a nonzero vector. -/
theorem planeDet_quarterTurn_pos {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    0 < planeDet v !₂[-v 1, v 0] := by
  have h : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv (by ext i; fin_cases i <;> simp [hc])
  simp only [planeDet, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases h with h | h
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (v 1)]
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (v 0)]

/-- **Matching one branch.**  An immersed curve is carried near one of its points to another one
through the same point by an isotopy supported near the point. -/
theorem exists_curveMatch (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A) (haA : a s₀ = A s₀)
    (hna : deriv a s₀ ≠ 0) (hnA : deriv A s₀ ≠ 0) {O : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : O ∈ 𝓝 (a s₀)) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
      (φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      CompactFamily.IsIsotopy C φ ∧ C ⊆ O ∧ ∀ᶠ s in 𝓝 s₀, φ 1 (a s) = A s := by
  have hc : ∀ w : EuclideanSpace ℝ (Fin 2), HasDerivAt (fun t : ℝ => a s₀ + t • w) w 0 :=
    fun w => by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (a s₀)
  obtain ⟨C, φ, hφ, hC, he, -⟩ := exists_crossMatch (t₀ := (0 : ℝ)) ha
    (b := fun t => a s₀ + t • !₂[-deriv a s₀ 1, deriv a s₀ 0]) (by fun_prop) hA
    (B := fun t => a s₀ + t • !₂[-deriv A s₀ 1, deriv A s₀ 0]) (by fun_prop) (by simp)
    (by simp [haA]) haA
    (by
      rw [(hc _).deriv, (hc _).deriv]
      exact mul_pos (planeDet_quarterTurn_pos hna) (planeDet_quarterTurn_pos hnA)) hO
  exact ⟨C, φ, hφ, hC, he⟩

/-- **Matching a second branch.**  A curve crossing a branch is carried near the crossing to
another one that crosses it in the same direction, moving neither that branch near the crossing
nor a neighbourhood of any given closed set that misses the crossing. -/
theorem exists_branchMatch (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hB : ContDiff ℝ ∞ B)
    (hab : a s₀ = b t₀) (haB : a s₀ = B t₀)
    (hdet : 0 < planeDet (deriv a s₀) (deriv b t₀) * planeDet (deriv a s₀) (deriv B t₀)) :
    ∃ δ > 0, ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsClosed S → a s₀ ∉ S →
      ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
        (φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        CompactFamily.IsIsotopy C φ ∧ (∀ y ∈ S, ∀ᶠ x in 𝓝 y, φ 1 x = x) ∧
          (∀ s, |s - s₀| < δ → φ 1 (a s) = a s) ∧ ∀ᶠ t in 𝓝 t₀, φ 1 (b t) = B t := by
  set G := crossChart a B s₀ t₀ with hG
  have hGd : (fderiv ℝ G 0).det ≠ 0 := by
    rw [det_fderiv_crossChart ha hB]
    exact (mul_ne_zero_iff.1 hdet.ne').2
  obtain ⟨Cξ, ξ, hξ, -, hξe⟩ := CompactFamily.exists_isIsotopy_straighten
    (contDiff_crossChart (s₀ := s₀) (t₀ := t₀) ha hB) hGd (O := univ) univ_mem
  rw [crossChart_zero haB] at hξe
  set L := (fderiv ℝ G 0).toContinuousLinearEquivOfDetNeZero hGd with hL
  -- the chart and its inverse
  set Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x => ξ 1 (a s₀ + L x) with hΦ
  set Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y => L.symm (invFun (ξ 1) y - a s₀) with hΨ
  have hΦG : Φ =ᶠ[𝓝 0] G := hξe.mono fun x hx => by
    rw [sub_zero] at hx
    exact hx
  have hΨΦ : ∀ x, Ψ (Φ x) = x := fun x => by
    simp [hΨ, hΦ, leftInverse_invFun (hξ.bijective 1).1 (a s₀ + L x)]
  have hΦΨ : ∀ y, Φ (Ψ y) = y := fun y => by
    simp [hΨ, hΦ, rightInverse_invFun (hξ.bijective 1).2 y]
  have hΨc : ContDiff ℝ ∞ Ψ :=
    L.symm.contDiff.comp ((hξ.inverse.contDiff_apply 1).sub contDiff_const)
  have hΦ0 : Φ 0 = a s₀ := by rw [hΦG.self_of_nhds]; exact crossChart_zero haB
  have hΨ0 : Ψ (a s₀) = 0 := by rw [← hΦ0, hΨΦ]
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ) with he₁
  set ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2) with hℓ
  set c : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => Ψ (b (t₀ + t)) with hc
  have hcc : ContDiff ℝ ∞ c := hΨc.comp (hb.comp (contDiff_const.add contDiff_id))
  have hc0 : c 0 = 0 := by simp [hc, ← hab, hΨ0]
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => c t - t • e₁ with hγ
  have hγd : HasDerivAt γ (deriv c 0 - e₁) 0 := by
    have h := (hcc.differentiable (by simp) 0).hasDerivAt.sub
      ((hasDerivAt_id (0 : ℝ)).smul_const e₁)
    rwa [one_smul] at h
  have hpos : 0 < 1 + ℓ (deriv γ 0) := by
    have h1 : HasDerivAt (fun t => b (t₀ + t)) (fderiv ℝ G 0 (deriv c 0)) 0 := by
      have h2 : HasFDerivAt Φ (fderiv ℝ G 0) (c 0) := by
        rw [hc0]
        exact (((contDiff_crossChart ha hB).differentiable (by simp) 0).hasFDerivAt)
          |>.congr_of_eventuallyEq hΦG
      exact (h2.comp_hasDerivAt 0 (hcc.differentiable (by simp) 0).hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun t => (hΦΨ (b (t₀ + t))).symm)
    have h3 : deriv b t₀ = fderiv ℝ G 0 (deriv c 0) := by
      rw [← h1.deriv, deriv_comp_const_add, add_zero]
    have h4 : planeDet (deriv a s₀) (deriv b t₀)
        = deriv c 0 1 * planeDet (deriv a s₀) (deriv B t₀) := by
      rw [h3, fderiv_crossChart_apply ha hB]
      simp only [planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h4, mul_assoc] at hdet
    have h5 : 0 < deriv c 0 1 := pos_of_mul_pos_left hdet (mul_self_nonneg _)
    rw [hγd.deriv]
    simpa [hℓ, he₁] using h5
  have hax : ∀ᶠ s in 𝓝 s₀, Φ ((s - s₀) • EuclideanSpace.single 0 1) = a s := by
    have ht : Tendsto (fun s : ℝ => (s - s₀) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (𝓝 s₀) (𝓝 0) :=
      ((continuous_id.sub continuous_const).smul continuous_const).tendsto' _ _ (by simp)
    filter_upwards [ht.eventually hΦG] with s hs
    rw [hs, hG, crossChart_first haB, add_sub_cancel]
  obtain ⟨δ, hδ, hδa⟩ := Metric.eventually_nhds_iff.1 hax
  refine ⟨δ, hδ, fun S hS hNS => ?_⟩
  have hΦc : Continuous Φ :=
    (hξ.contDiff_apply 1).continuous.comp (continuous_const.add L.continuous)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hΦc.continuousAt.preimage_mem_nhds (x := 0) (hS.isOpen_compl.mem_nhds (hΦ0 ▸ hNS)))
  obtain ⟨ψ, hψ, hψℓ, hψe⟩ := CompactFamily.exists_isIsotopy_shear ℓ
    (hcc.sub (contDiff_id.smul contDiff_const) : ContDiff ℝ ∞ γ) (by simp [hc0]) hpos hr
  refine ⟨_, _, hξ.comp (((hψ.inverse.conj L).translate (a s₀)).comp hξ.inverse),
    fun y hy => ?_, fun s hs => ?_, ?_⟩
  · have hout : Ψ y ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := fun h =>
      hball h (show Φ (Ψ y) ∈ S by rwa [hΦΨ])
    filter_upwards [hΨc.continuous.continuousAt.eventually
      (isClosed_closedBall.isOpen_compl.eventually_mem hout)] with x hx
    show Φ (invFun (ψ 1) (Ψ x)) = x
    rw [hψ.inverse.eq_self 1 _ hx, hΦΨ]
  · have h := hδa (y := s) (by rwa [Real.dist_eq])
    show Φ (invFun (ψ 1) (Ψ (a s))) = a s
    rw [← h, hΨΦ]
    congr 1
    conv_lhs => rw [← hψℓ ((s - s₀) • EuclideanSpace.single 0 1) (by simp [hℓ])]
    exact leftInverse_invFun (hψ.bijective 1).1 _
  · have ht : Tendsto (fun t : ℝ => (t - t₀) • e₁) (𝓝 t₀) (𝓝 0) :=
      ((continuous_id.sub continuous_const).smul continuous_const).tendsto' _ _ (by simp)
    filter_upwards [ht.eventually (hψe.and hΦG)] with t ht'
    show Φ (invFun (ψ 1) (Ψ (b t))) = B t
    have h : ψ 1 ((t - t₀) • e₁) = Ψ (b t) := by
      rw [ht'.1]
      simp [hc, hℓ, he₁]
    rw [← h, leftInverse_invFun (hψ.bijective 1).1, ht'.2, hG, he₁, crossChart_second,
      add_sub_cancel]

end Diagram.Layout
