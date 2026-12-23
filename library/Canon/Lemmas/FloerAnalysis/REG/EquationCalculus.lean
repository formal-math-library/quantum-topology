/-
The Laplacian and the gradient of a solution of a Cauchy-Riemann system.
-/
import Canon.Lemmas.FloerAnalysis.REG.EdgeFamily

/-!
# Calculus of the Cauchy-Riemann system

For a solution of `∂u/∂s + a ∂u/∂t = b` with `a² = -1` the Laplacian contains first derivatives
of `u` only, and the gradient is bounded by the gradient of `P u` when `v ↦ (P v, P (a v))` is
injective.  These are the two facts that let the maximum principle act on `P u`.
-/

open Filter Set
open scoped Topology

namespace FloerAnalysis

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The norm of a linear map of the plane is at most the sum of the norms of its values at the
two coordinate vectors. -/
theorem norm_clm_plane_le (L : ℝ × ℝ →L[ℝ] E) : ‖L‖ ≤ ‖L (1, 0)‖ + ‖L (0, 1)‖ := by
  refine L.opNorm_le_bound (by positivity) fun z => ?_
  have hz : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  calc ‖L z‖ = ‖z.1 • L (1, 0) + z.2 • L (0, 1)‖ := by
        conv_lhs => rw [hz, map_add, map_smul, map_smul]
    _ ≤ ‖z.1‖ * ‖L (1, 0)‖ + ‖z.2‖ * ‖L (0, 1)‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul])
    _ ≤ ‖z‖ * ‖L (1, 0)‖ + ‖z‖ * ‖L (0, 1)‖ := by
        gcongr
        · exact norm_fst_le z
        · exact norm_snd_le z
    _ = (‖L (1, 0)‖ + ‖L (0, 1)‖) * ‖z‖ := by ring

/-- The derivative in a coordinate direction is bounded by the derivative. -/
theorem norm_dirDeriv_le {e : ℝ × ℝ} (he : ‖e‖ ≤ 1) (f : ℝ × ℝ → E) (p : ℝ × ℝ) :
    ‖dirDeriv e f p‖ ≤ ‖fderiv ℝ f p‖ :=
  ((fderiv ℝ f p).le_opNorm e).trans (mul_le_of_le_one_right (norm_nonneg _) he)

/-- The derivative is bounded by the sum of the two partial derivatives. -/
theorem norm_fderiv_le_dirDeriv (f : ℝ × ℝ → E) (p : ℝ × ℝ) :
    ‖fderiv ℝ f p‖ ≤ ‖dirDeriv (1, 0) f p‖ + ‖dirDeriv (0, 1) f p‖ :=
  norm_clm_plane_le _

theorem norm_basis_fst_le : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]

theorem norm_basis_snd_le : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]

/-- A solution of `∂u/∂s + a ∂u/∂t = b` with `a² = -1` has Laplacian
`∂b/∂s - (∂a/∂s) ∂u/∂t - a ∂b/∂t + a (∂a/∂t) ∂u/∂t`. -/
theorem planeLaplacian_eq_of_equation {u b : ℝ × ℝ → E} {a : ℝ × ℝ → E →L[ℝ] E} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    (heq : ∀ᶠ q in 𝓝 p, dirDeriv (1, 0) u q + a q (dirDeriv (0, 1) u q) = b q)
    (hsq : ∀ v, a p (a p v) = -v) :
    planeLaplacian u p = dirDeriv (1, 0) b p - dirDeriv (1, 0) a p (dirDeriv (0, 1) u p)
      - a p (dirDeriv (0, 1) b p) + a p (dirDeriv (0, 1) a p (dirDeriv (0, 1) u p)) := by
  have hut : DifferentiableAt ℝ (dirDeriv (0, 1) u) p :=
    (contDiffAt_dirDeriv (m := 1) hu (by norm_num)).differentiableAt (by norm_num)
  have hev : dirDeriv (1, 0) u =ᶠ[𝓝 p] fun q => b q + -(a q (dirDeriv (0, 1) u q)) := by
    filter_upwards [heq] with q hq
    rw [← hq]
    abel
  have hstep (e : ℝ × ℝ) : dirDeriv e (dirDeriv (1, 0) u) p = dirDeriv e b p +
      -(a p (dirDeriv e (dirDeriv (0, 1) u) p) + dirDeriv e a p (dirDeriv (0, 1) u p)) := by
    rw [(dirDeriv_congr hev).eq_of_nhds,
      dirDeriv_add (f := b) (g := fun q => -(a q (dirDeriv (0, 1) u q))) hb
        (ha.clm_apply hut).neg, dirDeriv_neg, dirDeriv_clm_apply ha hut]
  rw [planeLaplacian, hstep (1, 0), dirDeriv_comm hu (e := (1, 0)) (e' := (0, 1)), hstep (0, 1)]
  simp only [map_add, map_neg, hsq]
  abel

/-- If `w + a v = b` and `v ↦ (P v, P (a v))` is injective with bound `c`, then `v` and `w` are
bounded by `P v`, `P w` and `b`. -/
theorem norm_add_norm_le_of_equation {P : E →L[ℝ] W} {a : E →L[ℝ] E} {c Λ β : ℝ} {v w b : E}
    (hc : 0 ≤ c) (hinj : ∀ x, ‖x‖ ≤ c * (‖P x‖ + ‖P (a x)‖)) (ha : ‖a‖ ≤ Λ)
    (hb : ‖b‖ ≤ β) (heq : w + a v = b) :
    ‖w‖ + ‖v‖ ≤ (1 + Λ) * c * (‖P v‖ + ‖P w‖ + ‖P‖ * β) + β := by
  have h1 : P (a v) = P b - P w := by rw [← heq, map_add, add_sub_cancel_left]
  have h2 : ‖P (a v)‖ ≤ ‖P‖ * β + ‖P w‖ := by
    rw [h1]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    exact (P.le_opNorm b).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg P))
  have hv : ‖v‖ ≤ c * (‖P v‖ + ‖P w‖ + ‖P‖ * β) := by
    refine (hinj v).trans (mul_le_mul_of_nonneg_left ?_ hc)
    linarith
  have h3 : ‖w‖ ≤ β + Λ * ‖v‖ := by
    have hw : w = b - a v := eq_sub_of_add_eq heq
    rw [hw]
    exact (norm_sub_le _ _).trans (add_le_add hb (a.le_of_opNorm_le ha v))
  have hΛ : 0 ≤ 1 + Λ := by linarith [norm_nonneg a]
  calc ‖w‖ + ‖v‖ ≤ β + (1 + Λ) * ‖v‖ := by linarith
    _ ≤ β + (1 + Λ) * (c * (‖P v‖ + ‖P w‖ + ‖P‖ * β)) := by gcongr
    _ = _ := by ring

/-- The derivative along a graph, in the direction `e`. -/
theorem dirDeriv_comp_graph {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : (ℝ × ℝ) × E → F} {u : ℝ × ℝ → E} {p e : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (p, u p)) (hu : DifferentiableAt ℝ u p) :
    dirDeriv e (fun q => g (q, u q)) p = fderiv ℝ g (p, u p) (e, dirDeriv e u p) := by
  rw [dirDeriv_comp (φ := g) (f := fun q => (q, u q)) hg (differentiableAt_id.prodMk hu)]
  simp [dirDeriv, DifferentiableAt.fderiv_prodMk differentiableAt_fun_id hu]

/-- A family with bounded derivatives of order at most two on an open convex set is bounded,
Lipschitz and has Lipschitz derivative there, uniformly in the index. -/
theorem HasUniformDerivBounds.exists_bounds_two {ι X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ι → X → Y} {s t : Set X}
    (h : HasUniformDerivBounds ⊤ f s) (hs : UniqueDiffOn ℝ s) (ht : IsOpen t)
    (ht' : Convex ℝ t) (hts : t ⊆ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ t, DifferentiableAt ℝ (f i) x ∧ ‖f i x‖ ≤ C ∧
      ‖fderiv ℝ (f i) x‖ ≤ C ∧ ∀ y ∈ t, ‖f i y - f i x‖ ≤ C * ‖y - x‖ ∧
        ‖fderiv ℝ (f i) y - fderiv ℝ (f i) x‖ ≤ C * ‖y - x‖ := by
  have h' := h.mono hts ht.uniqueDiffOn hs
  obtain ⟨C₀, hC₀⟩ := h'.exists_norm_le
  obtain ⟨C₁, hC₁⟩ := h'.exists_norm_fderivWithin_le le_top ht.uniqueDiffOn
  obtain ⟨C₂, hC₂⟩ := h'.2 2 le_top
  have hd (i : ι) (x : X) (hx : x ∈ t) : ContDiffAt ℝ 2 (f i) x :=
    ((h'.1 i).contDiffAt (ht.mem_nhds hx)).of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hb₁ (i : ι) (x : X) (hx : x ∈ t) : ‖fderiv ℝ (f i) x‖ ≤ C₁ := by
    rw [← fderivWithin_of_isOpen ht hx]
    exact hC₁.2 i x hx
  have hb₂ (i : ι) (x : X) (hx : x ∈ t) : ‖fderiv ℝ (fderiv ℝ (f i)) x‖ ≤ C₂ := by
    have := hC₂ i x hx
    rwa [iteratedFDerivWithin_of_isOpen 2 ht hx, ← norm_iteratedFDeriv_fderiv,
      norm_iteratedFDeriv_one] at this
  refine ⟨max C₀ (max C₁ (max C₂ 0)), le_max_of_le_right (le_max_of_le_right (le_max_right _ _)),
    fun i x hx => ⟨(hd i x hx).differentiableAt (by norm_num), ?_, ?_, fun y hy => ⟨?_, ?_⟩⟩⟩
  · exact (hC₀.2 i x hx).trans (le_max_left _ _)
  · exact (hb₁ i x hx).trans (le_max_of_le_right (le_max_left _ _))
  · refine ht'.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hd i z hz).differentiableAt (by norm_num)) (fun z hz => ?_) hx hy
    exact (hb₁ i z hz).trans (le_max_of_le_right (le_max_left _ _))
  · refine ht'.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ (f i))
      (fun z hz => ((hd i z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)) (fun z hz => ?_) hx hy
    exact (hb₂ i z hz).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))

/-- The difference of two values of linear maps at vectors. -/
theorem norm_clm_apply_sub_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T T' : X →L[ℝ] Y} {v v' : X} {K N δ δ' : ℝ}
    (hT : ‖T‖ ≤ K) (hv : ‖v'‖ ≤ N) (hdT : ‖T' - T‖ ≤ δ) (hdv : ‖v' - v‖ ≤ δ') :
    ‖T' v' - T v‖ ≤ δ * N + K * δ' := by
  have h : T' v' - T v = (T' - T) v' + T (v' - v) := by simp
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((T' - T).le_opNorm v').trans
      (mul_le_mul hdT hv (norm_nonneg _) ((norm_nonneg _).trans hdT))
  · exact (T.le_opNorm _).trans
      (mul_le_mul hT hdv (norm_nonneg _) ((norm_nonneg _).trans hT))

end FloerAnalysis
