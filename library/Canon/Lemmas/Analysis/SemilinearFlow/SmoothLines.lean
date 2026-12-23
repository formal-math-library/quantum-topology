/-
Solutions of semilinear equations are smooth in every order of a scale.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.AllOrders
import Canon.Lemmas.Analysis.SemilinearFlow.TimeRegularity
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Solutions are smooth sections

Let a vector field be smooth in every order of the scale of a solvable operator `T`.  A continuous
solution of its flow on an open set of times is smooth in the time, so it lies in every order, and
its values are smooth vectors.

## Main results

* `SemilinearFlow.exists_inner_inclusion_basis`: the inclusions are diagonal, of order one.
* `SemilinearFlow.isSolution_embed`: paths of smooth vectors are solutions.
* `SemilinearFlow.exists_section_of_contDiffOn`, `SemilinearFlow.exists_section`: the smooth
  vectors.
* `SemilinearFlow.exists_contDiff_embed`: paths over an open set go on to all times.
-/

open Set UniformSpace Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open FurtherProofs.InstantonKnot (HasSmoothCore)
open SpectralFlow (SolvableOperator)
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : Module.End ℝ S}
  {ι : Type*} {hT : SolvableOperator T} {b : HilbertBasis ι ℝ (Completion S)} {lam : ι → ℝ}

/-- The inclusion of the orders is diagonal in a basis of eigenvectors, and of order one. -/
theorem exists_inner_inclusion_basis (hb : ∀ k, ∃ v : S, b k = v ∧ T v = -lam k • v) :
    ∃ (ρ : ι → ℝ) (c : ℝ), 0 < c ∧ (∀ k x, ⟪b k, hT.inclusion x⟫ = ρ k * ⟪b k, x⟫) ∧
      ∀ k, c ≤ |ρ k| * (1 + |lam k|) := by
  have h0 (k : ι) : -lam k - hT.shiftConst ≠ 0 := fun h0 => by
    have h1 := inner_inclusion_basis (hT := hT) hb k (b k)
    rw [h0, zero_mul, real_inner_self_eq_norm_sq, b.orthonormal.1] at h1
    norm_num at h1
  refine ⟨fun k => (-lam k - hT.shiftConst)⁻¹, (1 + |hT.shiftConst|)⁻¹, by positivity,
    fun k x => ?_, fun k => ?_⟩
  · rw [← inner_inclusion_basis hb k x, inv_mul_cancel_left₀ (h0 k)]
  · rw [abs_inv, inv_mul_eq_div, le_div_iff₀ (abs_pos.2 (h0 k)), inv_mul_eq_div,
      div_le_iff₀ (by positivity)]
    have h1 := abs_sub (-lam k) hT.shiftConst
    rw [abs_neg] at h1
    nlinarith [abs_nonneg (lam k), abs_nonneg hT.shiftConst]

/-- The coordinates of a smooth vector in an order. -/
theorem inner_embed_basis (hb : ∀ k, ∃ v : S, b k = v ∧ T v = -lam k • v) (k : ι) (n : ℕ) (v : S) :
    ⟪b k, hT.embed n v⟫ = (-lam k - hT.shiftConst) ^ n * ⟪b k, (v : Completion S)⟫ := by
  induction n with
  | zero => exact (one_mul _).symm
  | succ n ih =>
    rw [← inner_inclusion_basis (hT := hT) hb k, hT.inclusion_embed, ih, pow_succ', mul_assoc]

/-- The operator in the coordinates of an order. -/
theorem inner_embed_apply (hb : ∀ k, ∃ v : S, b k = v ∧ T v = -lam k • v) (k : ι) (n : ℕ) (v : S) :
    ⟪b k, hT.embed n (T v)⟫ = -lam k * ⟪b k, hT.embed n v⟫ := by
  obtain ⟨x, hx, h1⟩ := hb k
  rw [hx, SolvableOperator.embed_apply, SolvableOperator.embed_apply, Completion.inner_coe,
    Completion.inner_coe, ← hT.apply_shiftEquiv_pow, ← hT.isSymmetric, h1, real_inner_smul_left]

/-- **Paths of smooth vectors are solutions** in every order. -/
theorem isSolution_embed (hb : ∀ k, ∃ v : S, b k = v ∧ T v = -lam k • v) {n : ℕ} {v v' : ℝ → S}
    (h : ∀ t, HasDerivAt (fun t => hT.embed n (v t)) (hT.embed n (v' t)) t) :
    IsSolution b lam (fun t => hT.embed n (v' t - T (v t))) fun t => hT.embed n (v t) := by
  intro k t
  refine ((hasDerivAt_const t (b k)).inner ℝ (h t)).congr_deriv ?_
  beta_reduce
  rw [map_sub, inner_sub_right, inner_embed_apply hb, inner_zero_left]
  ring

/-- The orders of a vector field may be counted from any one of them. -/
theorem IsScaleField.shift {U : Set (Completion S)} {N : ℕ → Completion S → Completion S}
    (h : IsScaleField hT b lam U N) (m : ℕ) : IsScaleField hT b lam U fun n => N (m + n) where
  exists_eigenvector := h.exists_eigenvector
  isOpen := h.isOpen
  inclusion_mem_iff := h.inclusion_mem_iff
  contDiffOn n := h.contDiffOn (m + n)
  inclusion_apply n := h.inclusion_apply (m + n)

/-- **Families of solutions are smooth sections**, if they are smooth in the parameter and the time.
The vector field may depend on both. -/
theorem exists_section_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Completion S)} {N : ℕ → E × ℝ → Completion S → Completion S}
    (h : ∀ p, IsScaleField hT b lam U fun n => N n p)
    (hN : ∀ n, ContDiffOn ℝ ∞ (fun q : (E × ℝ) × Completion S => N n q.1 q.2) (univ ×ˢ U))
    (hc : HasSmoothCore hT) {W : Set (E × ℝ)} (hW : IsOpen W) {y : E × ℝ → Completion S}
    (hy : ContDiffOn ℝ ∞ y W) (hs : ∀ k, ∀ p ∈ W, HasDerivAt (fun t => ⟪b k, y (p.1, t)⟫)
      (⟪b k, -N 0 p (y p)⟫ - lam k * ⟪b k, y p⟫) p.2) (hU : ∀ p ∈ W, y p ∈ U) (m : ℕ) :
    ∃ v : E × ℝ → S, (∀ p ∈ W, hT.embed m (v p) = y p) ∧
      ∀ n, ContDiffOn ℝ ∞ (fun p => hT.embed n (v p)) W := by
  obtain ⟨ρ, c, hc0, hR, hρ⟩ := exists_inner_inclusion_basis (hT := hT) (h 0).exists_eigenvector
  have hmem (n : ℕ) (x : Completion S) : (hT.inclusion ^ n) x ∈ U ↔ x ∈ U := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, (h 0).inclusion_mem_iff, ih]
  choose z hz hzy using exists_contDiffOn_order hR hc0 hρ (U := U) (N := N)
    (fun n => (hN n).mono fun p hp => ⟨mem_univ _, (hmem n p.2).1 hp⟩) (fun n p x hx =>
      (h p).inclusion_apply n (((h p).inclusion_mem_iff x).1 ((hmem n _).1 hx))) hW hy hU hs
  have h3 (p : E × ℝ) : ∃ v : S, p ∈ W → hT.embed m v = y p := by
    by_cases hp : p ∈ W
    · obtain ⟨s, hs⟩ := hc (y p) fun n => ⟨z n p, hzy n p hp⟩
      obtain ⟨v, hv⟩ := (hT.shiftEquiv ^ m).surjective s
      exact ⟨v, fun _ => (congrArg Completion.coe' hv).trans hs⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose v hv using h3
  refine ⟨v, hv, fun n => ContDiffOn.congr (f := fun p => (hT.inclusion ^ m) (z n p))
    ((hT.inclusion ^ m).contDiff.comp_contDiffOn (hz n)) fun p hp => ?_⟩
  rw [← hT.injective_inclusion_pow n
    ((hT.inclusion_pow_embed m n (v p)).trans ((hv p hp).trans (hzy n p hp).symm)), add_comm m n,
    hT.inclusion_pow_embed]

/-- **Solutions are smooth sections** at the times in an open set, also if the vector field depends
on the time. -/
theorem exists_section {U : Set (Completion S)} {N : ℕ → ℝ → Completion S → Completion S}
    (h : ∀ t, IsScaleField hT b lam U fun n => N n t)
    (hN : ∀ n, ContDiffOn ℝ ∞ (fun p : ℝ × Completion S => N n p.1 p.2) (univ ×ˢ U))
    (hc : HasSmoothCore hT) {I : Set ℝ} (hI : IsOpen I) {y : ℝ → Completion S}
    (hy : ContinuousOn y I) (hs : ∀ k, ∀ t ∈ I,
      HasDerivAt (fun t => ⟪b k, y t⟫) (⟪b k, -N 0 t (y t)⟫ - lam k * ⟪b k, y t⟫) t)
    (hU : ∀ t ∈ I, y t ∈ U) (m : ℕ) : ∃ v : ℝ → S, (∀ t ∈ I, hT.embed m (v t) = y t) ∧
      ∀ n, ContDiffOn ℝ ∞ (fun t => hT.embed n (v t)) I := by
  have h1 : ContDiffOn ℝ ∞ y I := contDiffOn_of_isSolution (n := ⊤) (F := fun p => -N 0 p.1 p.2)
    (W := univ ×ˢ U) (isOpen_univ.prod (h 0).isOpen) hI hy (fun t ht => ⟨mem_univ _, hU t ht⟩)
    (hN 0).neg hs
  obtain ⟨v, hv, hvs⟩ := exists_section_of_contDiffOn (E := ℝ) (N := fun n p => N n p.2)
    (fun p => h p.2) (fun n => (hN n).comp
      (f := fun q : (ℝ × ℝ) × Completion S => (q.1.2, q.2)) (by fun_prop)
      fun q hq => ⟨mem_univ _, hq.2⟩) hc (isOpen_univ.prod hI) (y := fun p => y p.2)
    (h1.comp contDiffOn_snd fun p hp => hp.2) (fun k p hp => hs k p.2 hp.2)
    (fun p hp => hU _ hp.2) m
  exact ⟨fun t => v (0, t), fun t ht => hv _ ⟨mem_univ _, ht⟩, fun n =>
    (hvs n).comp (contDiffOn_const.prodMk contDiffOn_id) fun t ht => ⟨mem_univ _, ht⟩⟩

/-- Solutions for a vector field that does not depend on the time are smooth sections. -/
theorem IsScaleField.exists_section {U : Set (Completion S)} {N : ℕ → Completion S → Completion S}
    (h : IsScaleField hT b lam U N) (hc : HasSmoothCore hT) {I : Set ℝ} (hI : IsOpen I)
    {y : ℝ → Completion S} (hy : ContinuousOn y I) (hs : ∀ k, ∀ t ∈ I,
      HasDerivAt (fun t => ⟪b k, y t⟫) (⟪b k, -N 0 (y t)⟫ - lam k * ⟪b k, y t⟫) t)
    (hU : ∀ t ∈ I, y t ∈ U) (m : ℕ) : ∃ v : ℝ → S, (∀ t ∈ I, hT.embed m (v t) = y t) ∧
      ∀ n, ContDiffOn ℝ ∞ (fun t => hT.embed n (v t)) I :=
  SemilinearFlow.exists_section (N := fun n _ => N n) (fun _ => h)
    (fun n => (h.contDiffOn n).comp contDiffOn_snd fun _ hp => hp.2) hc hI hy hs hU m

/-- Smooth paths over an open set agree near a closed subset with paths over all times. -/
theorem exists_contDiff_embed (hT : SolvableOperator T) {I J : Set ℝ} (hI : IsClosed I)
    (hJ : IsOpen J) (hIJ : I ⊆ J) {v : ℝ → S}
    (hv : ∀ n, ContDiffOn ℝ ∞ (fun t => hT.embed n (v t)) J) :
    ∃ w : ℝ → S, (∀ n, ContDiff ℝ ∞ fun t => hT.embed n (w t)) ∧ ∀ t ∈ I, w =ᶠ[𝓝 t] v := by
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ, ℝ)
    hJ.isClosed_compl hI (disjoint_left.2 fun t ht ht' => ht (hIJ ht'))
  refine ⟨fun t => χ t • v t, fun n => contDiff_iff_contDiffAt.2 fun t => ?_, fun t ht => ?_⟩
  · simp only [map_smul]
    by_cases ht : t ∈ J
    · exact χ.contMDiff.contDiff.contDiffAt.smul ((hv n).contDiffAt (hJ.mem_nhds ht))
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsSet_iff_forall.1 h0 t ht] with s hs
      rw [hs, zero_smul]
  · filter_upwards [eventually_nhdsSet_iff_forall.1 h1 t ht] with s hs
    rw [hs, one_smul]

end SemilinearFlow
