import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Orientation
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Tangent

/-!
# Directions along a moving arc of a cobordism

If a smooth motion of space-time that keeps the times carries a short arc into a cobordism at all
times of a stretch, then the slices at the two ends run along the moved arc both forwards or both
backwards.

## Main results

* `Canon.LinkCobordism.sameRay_iff_of_moved_arc`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- A frame of an upward and a horizontal tangent vector is positive exactly when the horizontal
one points along the slice. -/
theorem isPositiveFrame_iff_sameRay {t : ℝ} {K : Link} (hK : T.IsSliceAt t K)
    {i : Fin K.numComponents} {s : ℝ} {u : EuclideanSpace ℝ (Fin 3) × ℝ}
    {v : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ tangentSpan T.carrier (K.curve i s, t))
    (hu2 : 0 < u.2) (hv : ((v, 0) : EuclideanSpace ℝ (Fin 3) × ℝ) ∈
      tangentSpan T.carrier (K.curve i s, t)) (hv0 : v ≠ 0) :
    T.IsPositiveFrame (K.curve i s, t) u (v, 0) ↔ SameRay ℝ v (deriv (K.curve i) s) := by
  obtain ⟨w, hw, hpos⟩ := hK.2 i s
  have hd : deriv (K.curve i) s ≠ 0 := K.deriv_ne_zero i s
  constructor
  · intro h
    obtain ⟨k, hk, e⟩ := T.exists_pos_smul_of_isPositiveFrame h hpos hu2 hw
    rw [e]
    exact SameRay.sameRay_pos_smul_right v hk
  · intro hray
    obtain ⟨form, -, -, hnd, hiff⟩ := T.exists_form
    have hmem := T.mem_carrier_of_isPositiveFrame hpos
    have hli : LinearIndependent ℝ ![u, (v, 0)] := by
      rw [LinearIndependent.pair_iff]
      intro c k h
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      simp [hu2.ne'] at h₂
      subst h₂
      simp [hv0] at h₁
      exact ⟨rfl, h₁⟩
    refine (hiff _ _ _).2 ⟨hmem, hu, hv, lt_of_not_ge fun hle => ?_⟩
    have hlt := lt_of_le_of_ne hle (hnd _ hmem _ hu _ hv hli)
    have e : ((-v, 0) : EuclideanSpace ℝ (Fin 3) × ℝ) = -(v, 0) := by simp
    have hneg : T.IsPositiveFrame (K.curve i s, t) u (-v, 0) :=
      (hiff _ _ _).2 ⟨hmem, hu, e ▸ Submodule.neg_mem _ hv, by rw [e, map_neg]; exact neg_pos.2 hlt⟩
    obtain ⟨k, hk, he⟩ := T.exists_pos_smul_of_isPositiveFrame hneg hpos hu2 hw
    obtain ⟨l, hl, hle'⟩ := hray.exists_pos_left hv0 hd
    have : (l + k) • v = 0 := by rw [add_smul, hle', he, smul_neg, neg_add_cancel]
    exact hv0 ((smul_eq_zero.1 this).resolve_left (add_pos hl hk).ne')

/-- An arc carried by a motion of space-time into the surface at all times of a stretch is followed
by the two end slices in one direction. -/
theorem sameRay_iff_of_moved_arc {a b : ℝ} (hab : a < b)
    {Φ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (htime : ∀ z, (Φ z).2 = z.2) {σ : ℝ → EuclideanSpace ℝ (Fin 3)} {u₀ : ℝ}
    (hσ : DifferentiableAt ℝ σ u₀)
    (hmem : ∀ᶠ u in 𝓝 u₀, ∀ τ ∈ Icc a b, Φ (σ u, τ) ∈ T.carrier)
    (hne : ∀ τ ∈ Icc a b, deriv (fun u => (Φ (σ u, τ)).1) u₀ ≠ 0)
    {K K' : Link} (hK : T.IsSliceAt a K) (hK' : T.IsSliceAt b K')
    {i : Fin K.numComponents} {j : Fin K'.numComponents} {s r : ℝ}
    (hi : K.curve i s = (Φ (σ u₀, a)).1) (hj : K'.curve j r = (Φ (σ u₀, b)).1) :
    SameRay ℝ (deriv (fun u => (Φ (σ u, a)).1) u₀) (deriv (K.curve i) s) ↔
      SameRay ℝ (deriv (fun u => (Φ (σ u, b)).1) u₀) (deriv (K'.curve j) r) := by
  set D : EuclideanSpace ℝ (Fin 3) × ℝ →
      EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ := fderiv ℝ Φ
  set γ := fun τ : ℝ => Φ (σ u₀, τ)
  set U := fun τ : ℝ => D (σ u₀, τ) (0, 1)
  set V := fun τ : ℝ => D (σ u₀, τ) (deriv σ u₀, 0)
  have hpath : Continuous fun τ : ℝ => ((σ u₀, τ) : EuclideanSpace ℝ (Fin 3) × ℝ) := by fun_prop
  have hD : Continuous fun τ : ℝ => D (σ u₀, τ) :=
    (hΦ.continuous_fderiv (by simp)).comp hpath
  have hγd : ∀ τ, HasDerivAt γ (U τ) τ := fun τ =>
    (hΦ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ
      ((hasDerivAt_const τ (σ u₀)).prodMk (hasDerivAt_id τ))
  have hVd : ∀ τ, HasDerivAt (fun u => Φ (σ u, τ)) (V τ) u₀ := fun τ =>
    (hΦ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u₀
      (hσ.hasDerivAt.prodMk (hasDerivAt_const u₀ τ))
  have hU2 : ∀ τ, (U τ).2 = 1 := fun τ => by
    have h1 : HasDerivAt (fun r => (γ r).2) (U τ).2 τ :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp_hasDerivAt τ
        (hγd τ)
    simp only [γ, htime] at h1
    exact h1.unique (hasDerivAt_id τ)
  have hV : ∀ τ, V τ = (deriv (fun u => (Φ (σ u, τ)).1) u₀, 0) := fun τ => by
    refine Prod.ext ?_ ?_
    · exact ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp_hasDerivAt
        u₀ (hVd τ)).deriv.symm
    · have h1 : HasDerivAt (fun u => (Φ (σ u, τ)).2) (V τ).2 u₀ :=
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp_hasDerivAt u₀
          (hVd τ)
      simp only [htime] at h1
      exact h1.unique (hasDerivAt_const u₀ τ)
  have htan : ∀ τ ∈ Icc a b, γ τ ∈ T.carrier ∧ U τ ∈ tangentSpan T.carrier (γ τ) ∧
      V τ ∈ tangentSpan T.carrier (γ τ) ∧ LinearIndependent ℝ ![U τ, V τ] := by
    refine fun τ hτ => ⟨hmem.self_of_nhds τ hτ,
      mem_tangentSpan_of_hasDerivWithinAt (γ := γ) (A := Icc a b) (hγd τ).hasDerivWithinAt
        ((uniqueDiffOn_Icc hab τ hτ).accPt) fun t ht => hmem.self_of_nhds t ht,
      mem_tangentSpan_of_eventually (γ := fun u => Φ (σ u, τ)) (hVd τ)
        (hmem.mono fun u hu => hu τ hτ), ?_⟩
    rw [LinearIndependent.pair_iff]
    intro c k h
    rw [hV] at h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    simp [hU2] at h₂
    subst h₂
    simp [hne τ hτ] at h₁
    exact ⟨rfl, h₁⟩
  have key : ∀ τ ∈ Icc a b, ∀ {K : Link} (_ : T.IsSliceAt τ K) {i : Fin K.numComponents} {s : ℝ},
      K.curve i s = (Φ (σ u₀, τ)).1 → (T.IsPositiveFrame (γ τ) (U τ) (V τ) ↔
        SameRay ℝ (deriv (fun u => (Φ (σ u, τ)).1) u₀) (deriv (K.curve i) s)) := by
    intro τ hτ K hK i s hi
    obtain ⟨-, hu, hv, -⟩ := htan τ hτ
    have hγ : γ τ = (K.curve i s, τ) := Prod.ext hi.symm (htime _)
    rw [hγ] at hu hv ⊢
    rw [hV] at hv ⊢
    exact T.isPositiveFrame_iff_sameRay hK hu (by rw [hU2]; exact one_pos) hv (hne τ hτ)
  rw [← key a (left_mem_Icc.2 hab.le) hK hi, ← key b (right_mem_Icc.2 hab.le) hK' hj]
  exact T.isPositiveFrame_iff_of_path hab.le (hΦ.continuous.comp hpath).continuousOn
    (hD.clm_apply continuous_const).continuousOn (hD.clm_apply continuous_const).continuousOn htan

end Canon.LinkCobordism

end
