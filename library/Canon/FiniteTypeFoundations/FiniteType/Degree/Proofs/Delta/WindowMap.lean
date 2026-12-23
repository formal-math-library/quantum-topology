/-
Affine maps of a window into a box, and maps which agree with a given one near lines.
-/
import Canon.Lemmas.FiniteTypeFoundations.Capping.BoxTubes
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.PlacedTangle
import Canon.Lemmas.FiniteTypeFoundations.Topology.FacePatch
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Confine
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Window
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.WindowSurgery

/-!
# Windows in boxes

A window with vertical lines is put into the box of a tangle by a map which stretches the two
horizontal coordinates by one factor and the height by another.  A map of the window which is
smooth near the lines agrees near them with a map smooth everywhere.

## Main results

* `FiniteTypeFoundations.exists_lineBumps`, `FiniteTypeFoundations.exists_lineSmoothing`.
* `FiniteTypeFoundations.IsTopologicalRegluing.conj`: regluings seen through a homeomorphism.
-/

open Set Metric Topology
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- A regluing seen through a homeomorphism of the space is a regluing. -/
theorem IsTopologicalRegluing.conj {ι M : Type*} [TopologicalSpace M] {κ : ι → ℝ × ℂ → M}
    {φ : M → M} {ν : ι → ℝ × ℂ → M} (h : IsTopologicalRegluing κ φ ν) (e : M ≃ₜ M) :
    IsTopologicalRegluing (fun i q => e (κ i q)) (fun x => e (φ (e.symm x)))
      (fun i q => e (ν i q)) := by
  obtain ⟨h1, ⟨h2, h2'⟩, h3, h4, h5⟩ := h
  have hc : Clasper.GraphClasper.tubeCores (fun i q => e (κ i q)) =
      e.symm ⁻¹' Clasper.GraphClasper.tubeCores κ := by
    simp only [Clasper.GraphClasper.tubeCores, preimage_iUnion]
    refine iUnion_congr fun i => ?_
    ext y
    simp only [mem_range, mem_preimage]
    exact exists_congr fun t => e.eq_symm_apply.symm
  refine ⟨?_, ⟨fun i => ⟨e.continuous.comp_continuousOn (h2 i).1, e.isOpenMap.comp (h2 i).2⟩,
    fun i i' q hq q' hq' => ?_⟩, fun i s => ?_, ?_, fun i t θ r hr => ?_⟩
  · let e' : ((Clasper.GraphClasper.tubeCores fun i q => e (κ i q))ᶜ : Set M) ≃ₜ
        ((Clasper.GraphClasper.tubeCores κ)ᶜ : Set M) :=
      e.symm.subtype fun x => by simp [hc]
    exact (e.isOpenEmbedding.comp h1).comp e'.isOpenEmbedding
  · rw [← h2' i i' q hq q' hq']
    exact e.injective.eq_iff
  · rintro ⟨x, hx, hxe⟩
    exact h3 i s ⟨e.symm x, fun hm => hx (hc ▸ hm), e.injective hxe⟩
  · refine eq_univ_of_forall fun y => ?_
    rcases h4.ge (mem_univ (e.symm y)) with ⟨x, hx, hxe⟩ | hy
    · exact Or.inl ⟨e x, fun hm => hx (by simpa [hc] using hm), by
        show e (φ (e.symm (e x))) = y
        rw [e.symm_apply_apply, hxe, e.apply_symm_apply]⟩
    · obtain ⟨i, q, hq, hqe⟩ := mem_iUnion.1 hy
      exact Or.inr (mem_iUnion.2 ⟨i, q, hq, (congrArg e hqe).trans (e.apply_symm_apply y)⟩)
  · simp only [e.symm_apply_apply]
    exact congrArg e (h5 i t θ r hr)

/-- A tube along a framed curve is one for every framing which differs from this by a positive
factor and a tangent vector. -/
theorem IsTubeAlong.reframe {γ v v' : ℝ → Space} {s : Set ℝ} {L : ℝ × ℂ → Space}
    (h : IsTubeAlong γ v s L)
    (hv : ∀ t ∈ s, ∃ A B : ℝ, 0 < A ∧ v t = A • v' t + B • deriv γ t) :
    IsTubeAlong γ v' s L := by
  refine ⟨h.1, fun t ht => ⟨(h.2 t ht).1, ?_⟩⟩
  obtain ⟨c, d, hc, hd⟩ := (h.2 t ht).2
  obtain ⟨A, B, hA, e⟩ := hv t ht
  exact ⟨c * A, c * B + d, mul_pos hc hA, by rw [hd, e]; module⟩

/-- The point of the box with given window coordinates. -/
def chartPoint (a ε ζ δ : ℝ) (x : Space) : ℝ × ℝ × ℝ :=
  (a + ε * x 0, ε * x 1, ζ + δ * x 2)

/-- The window coordinates of a point of the box. -/
def chartCoord (a ε ζ δ : ℝ) (q : ℝ × ℝ × ℝ) : Space :=
  !₂[(q.1 - a) / ε, q.2.1 / ε, (q.2.2 - ζ) / δ]

/-- The linear part of `chartPoint`. -/
def chartVec (ε δ : ℝ) : Space →L[ℝ] ℝ × ℝ × ℝ :=
  (ε • PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0).prod
    ((ε • PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1).prod (δ • PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2))

variable {a ε ζ δ : ℝ}

@[simp] theorem chartVec_apply (v : Space) :
    chartVec ε δ v = (ε * v 0, ε * v 1, δ * v 2) := by
  simp [chartVec]

theorem chartPoint_eq (x : Space) :
    chartPoint a ε ζ δ x = (a, 0, ζ) + chartVec ε δ x := by
  simp [chartPoint]

theorem chartPoint_chartCoord (hε : ε ≠ 0) (hδ : δ ≠ 0) (q : ℝ × ℝ × ℝ) :
    chartPoint a ε ζ δ (chartCoord a ε ζ δ q) = q := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [chartPoint, chartCoord] <;> field_simp <;> ring

theorem chartCoord_chartPoint (hε : ε ≠ 0) (hδ : δ ≠ 0) (x : Space) :
    chartCoord a ε ζ δ (chartPoint a ε ζ δ x) = x := by
  ext i
  fin_cases i <;> simp [chartPoint, chartCoord] <;> field_simp

theorem contDiff_chartPoint : ContDiff ℝ ∞ (chartPoint a ε ζ δ) := by
  rw [show chartPoint a ε ζ δ = fun x => (a, 0, ζ) + chartVec ε δ x from funext chartPoint_eq]
  exact contDiff_const.add (chartVec ε δ).contDiff

theorem contDiff_chartCoord : ContDiff ℝ ∞ (chartCoord a ε ζ δ) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [chartCoord] <;> fun_prop

theorem hasFDerivAt_chartPoint (x : Space) :
    HasFDerivAt (chartPoint a ε ζ δ) (chartVec ε δ) x := by
  rw [show chartPoint a ε ζ δ = fun x => (a, 0, ζ) + chartVec ε δ x from funext chartPoint_eq]
  exact (chartVec ε δ).hasFDerivAt.const_add _

variable {m : ℕ}

/-- Two different lines have distance at least one. -/
theorem one_le_norm_lineCoord_add {p p' : Fin m} (x : Space) (h : p ≠ p') :
    1 ≤ ‖lineCoord p x‖ + ‖lineCoord p' x‖ := by
  refine le_trans ?_ (norm_sub_le _ _)
  have e : lineCoord p x - lineCoord p' x = ((((p' : ℕ) : ℤ) - (p : ℕ) : ℤ) : ℂ) := by
    apply Complex.ext <;> simp [lineCoord]
  rw [e, Complex.norm_intCast]
  have : ((p' : ℕ) : ℤ) - (p : ℕ) ≠ 0 := fun e => h (Fin.ext (by omega))
  exact_mod_cast Int.one_le_abs this

/-- **Bumps around the lines**, at most one of them nonzero at each point. -/
theorem exists_lineBumps {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ ≤ 1 / 2) :
    ∃ β : Fin m → Space → ℝ, (∀ p, ContDiff ℝ ∞ (β p)) ∧
      (∀ p x, ‖lineCoord p x‖ ≤ ρ₁ → β p x = 1) ∧
      (∀ p x, ρ₂ ≤ ‖lineCoord p x‖ → β p x = 0) ∧
      ∀ p x, ‖lineCoord p x‖ < ρ₂ → ∀ p', p' ≠ p → β p' x = 0 := by
  have hpos : 0 < ρ₂ ^ 2 - ρ₁ ^ 2 := by nlinarith
  let β : Fin m → Space → ℝ := fun p x =>
    1 - Real.smoothTransition ((Complex.normSq (lineCoord p x) - ρ₁ ^ 2) / (ρ₂ ^ 2 - ρ₁ ^ 2))
  have h0 : ∀ p x, ρ₂ ≤ ‖lineCoord p x‖ → β p x = 0 := fun p x h => by
    simp only [β]
    rw [Real.smoothTransition.one_of_one_le, sub_self]
    rw [one_le_div hpos, Complex.normSq_eq_norm_sq]
    nlinarith
  refine ⟨β, fun p => ?_, fun p x h => ?_, h0,
    fun p x h p' hp' => h0 p' x (by linarith [one_le_norm_lineCoord_add x hp'])⟩
  · have hsq : ContDiff ℝ ∞ fun x : Space => Complex.normSq (lineCoord p x) := by
      simp only [Complex.normSq_apply, lineCoord]
      fun_prop
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((hsq.sub contDiff_const).div_const _))
  · simp only [β]
    rw [Real.smoothTransition.zero_of_nonpos, sub_zero]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hpos.le
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (lineCoord p x)]

/-- **A smooth map with the germ of `f` near the lines.**  It is the identity where `f` is. -/
theorem exists_lineSmoothing {f : Space → Space} {O : Set Space} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) {R : ℝ} (hR₀ : 0 < R) (hR : R ≤ 1 / 2)
    (hfar : ∀ x ∉ O, ∀ p : Fin m, R ≤ ‖lineCoord p x‖) :
    ∃ f' : Space → Space, ContDiff ℝ ∞ f' ∧ (∀ x, f x = x → f' x = x) ∧
      ∀ x (p : Fin m), ‖lineCoord p x‖ < R / 2 → f' =ᶠ[𝓝 x] f := by
  obtain ⟨β, hβ, hβ1, hβ0, hβd⟩ := exists_lineBumps (m := m) (half_pos hR₀)
    (show R / 2 < 3 * R / 4 by linarith) (by linarith)
  refine ⟨fun x => x + (∑ p, β p x) • (f x - x), contDiff_iff_contDiffAt.2 fun x => ?_,
    fun x hx => by simp [hx], fun x p hx => ?_⟩
  · by_cases h : ∀ p : Fin m, 3 * R / 4 < ‖lineCoord p x‖
    · refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [Filter.eventually_all.2 fun p : Fin m =>
        (continuous_lineCoord p).norm.continuousAt.eventually (lt_mem_nhds (h p))] with y hy
      simp [hβ0 _ y (hy _).le]
    · obtain ⟨p, hp⟩ := not_forall.1 h
      have hxO : x ∈ O := by
        by_contra hn
        linarith [hfar x hn p, not_lt.1 hp]
      exact contDiffAt_id.add ((ContDiff.sum fun p _ => hβ p).contDiffAt.smul
        ((hf.contDiffAt (hO.mem_nhds hxO)).sub contDiffAt_id))
  · filter_upwards [(continuous_lineCoord p).norm.continuousAt.eventually (gt_mem_nhds hx)]
      with y hy
    have hs : ∑ p', β p' y = 1 := by
      rw [Finset.sum_eq_single p (fun p' _ hp' => hβd p y (by linarith) p' hp') (by simp),
        hβ1 p y hy.le]
    rw [hs, one_smul]
    abel

end FiniteTypeFoundations

end
