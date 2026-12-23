/-
Layers with small base times span at every irreducible meeting of a splitting pair.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.LayerTransverse
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerSpan
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Spanning with small base times

Smallness of a perturbation asks for small times, while the words spanning the kernel of the
differential of the relator at a tuple use fixed ones.  The velocities at the base `r • c` are
analytic in `r`, so their derivatives at `0` up to some order span as well; a grid of bases
`j r • c`, `j ≤ m`, then spans for all small positive `r` and all tuples nearby, as by Rolle's
theorem a covector vanishing on the grid has small derivatives' zeros near `0`.  By compactness one
word of fixed letters serves all irreducible meetings.

## Main definitions

* `FarTopology.InstantonClosed.Casson.layerVelocity`: the velocity of a word, linear in the times.

## Main results

* `FarTopology.InstantonClosed.Casson.eventually_span_of_iteratedDeriv`: the grid spans.
* `FarTopology.InstantonClosed.Casson.exists_smallSpan`: one word, all small base times.
-/

noncomputable section

open Set Filter Topology Function Matrix SU2Rep
open Canon.CassonHeegaard Canon.CassonHeegaard.Transverse
open scoped ContDiff

namespace FarTopology.InstantonClosed.Casson

variable {g N M : ℕ}

/-! ### Grids -/

/-- Zeros at `m + 1` equally spaced points give a zero of each of the first `m` derivatives
between the outermost ones. -/
theorem exists_iteratedDeriv_eq_zero_of_grid {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {m : ℕ} {r : ℝ}
    (hr : 0 < r) (hz : ∀ j : ℕ, j ≤ m → φ (j * r) = 0) {k : ℕ} (hk : k ≤ m) :
    ∃ s ∈ Icc 0 ((m : ℝ) * r), iteratedDeriv k φ s = 0 := by
  suffices h : ∀ k ≤ m, ∃ p : ℕ → ℝ, (∀ i, i + k < m → p i < p (i + 1)) ∧
      ∀ i, i + k ≤ m → p i ∈ Icc 0 ((m : ℝ) * r) ∧ iteratedDeriv k φ (p i) = 0 by
    obtain ⟨p, -, hp⟩ := h k hk
    exact ⟨p 0, hp 0 (by omega)⟩
  intro k
  induction k with
  | zero =>
    refine fun _ => ⟨fun i => i * r, fun i _ => ?_, fun i hi => ⟨⟨by positivity, ?_⟩, ?_⟩⟩
    · exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) hr
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : i ≤ m)) hr.le
    · simpa using hz i (by omega)
  | succ k ih =>
    intro hk
    obtain ⟨p, hlt, hp⟩ := ih (by omega)
    have hstep : ∀ i, i + (k + 1) ≤ m → ∃ q ∈ Ioo (p i) (p (i + 1)),
        iteratedDeriv (k + 1) φ q = 0 := fun i hi => by
      rw [iteratedDeriv_succ]
      exact exists_deriv_eq_zero (hlt i (by omega))
        (hφ.continuous_iteratedDeriv k (by exact_mod_cast le_top)).continuousOn
        (by rw [(hp i (by omega)).2, (hp (i + 1) (by omega)).2])
    choose! q hq hq0 using hstep
    exact ⟨q, fun i hi => ((hq i (by omega)).2).trans ((hq (i + 1) (by omega)).1),
      fun i hi => ⟨⟨(hp i (by omega)).1.1.trans (hq i hi).1.le,
        (hq i hi).2.le.trans (hp (i + 1) (by omega)).1.2⟩, hq0 i hi⟩⟩

/-- The derivatives in the first variable of a smooth map are smooth in both variables. -/
theorem exists_iteratedDeriv_smooth {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {h : ℝ × P → V} (hh : ContDiff ℝ ∞ h) (k : ℕ) :
    ∃ hk : ℝ × P → V, ContDiff ℝ ∞ hk ∧
      ∀ p r, iteratedDeriv k (fun t => h (t, p)) r = hk (r, p) := by
  induction k with
  | zero => exact ⟨h, hh, fun p r => by simp⟩
  | succ k ih =>
    obtain ⟨f, hf, hfe⟩ := ih
    refine ⟨fun z => fderiv ℝ f z (1, 0),
      (hf.fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const, fun p r => ?_⟩
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun t => h (t, p)) = fun t => f (t, p) from
      funext (hfe p)]
    exact (((hf.differentiable (by simp)) (r, p)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r p))).deriv

/-- Derivatives of a linear image. -/
theorem iteratedDeriv_clm_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ξ : V →L[ℝ] ℝ) {f : ℝ → V} (hf : ContDiff ℝ ∞ f) (k : ℕ) (s : ℝ) :
    iteratedDeriv k (fun t => ξ (f t)) s = ξ (iteratedDeriv k f s) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    show (fun t => ξ (f t)) = ξ ∘ f from rfl,
    ξ.iteratedFDeriv_comp_left hf.contDiffAt (by exact_mod_cast le_top)]
  rfl

/-- If the derivatives at `0` of finitely many smooth families fill the space together with a
subspace, then for some `m` so do their values on the grid of step `r` of `m + 1` points, for
every small positive `r` and every parameter nearby. -/
theorem eventually_span_of_iteratedDeriv {ι P V : Type*} [Finite ι] [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {h : ι → ℝ × P → V} (hh : ∀ i, ContDiff ℝ ∞ (h i)) (C : Submodule ℝ V) {p₀ : P}
    (hspan : ∀ ξ : V →L[ℝ] ℝ,
      (∀ i k, ξ (iteratedDeriv k (fun r => h i (r, p₀)) 0) = 0) → (∀ c ∈ C, ξ c = 0) → ξ = 0) :
    ∃ m : ℕ, ∀ᶠ z in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 p₀, Submodule.span ℝ
      {v | ∃ i, ∃ j : ℕ, j ≤ m ∧ h i (j * z.1, z.2) = v} ⊔ C = ⊤ := by
  choose hk hks hke using fun i k => exists_iteratedDeriv_smooth (hh i) k
  set S := Metric.sphere (0 : V →L[ℝ] ℝ) 1
  have hS : IsCompact S := isCompact_sphere _ _
  -- one order serves all covectors
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ ξ ∈ S,
      (∃ c ∈ C, ξ c ≠ 0) ∨ ∃ i, ∃ k ≤ m, ξ (hk i k (0, p₀)) ≠ 0 := by
    let U : ℕ → Set (V →L[ℝ] ℝ) := fun m =>
      (⋃ c ∈ C, {ξ | ξ c ≠ 0}) ∪ ⋃ i, ⋃ k ∈ Iic m, {ξ | ξ (hk i k (0, p₀)) ≠ 0}
    have hev : ∀ v : V, IsOpen {ξ : V →L[ℝ] ℝ | ξ v ≠ 0} := fun v =>
      isOpen_ne_fun ((ContinuousLinearMap.apply ℝ ℝ v).continuous) continuous_const
    have hcov : S ⊆ ⋃ m, U m := fun ξ hξ => by
      have hne : ξ ≠ 0 := fun e => by simp [S, e] at hξ
      by_contra hn
      simp only [U, mem_iUnion, mem_union, mem_ofPred_eq, mem_Iic, not_exists, not_or] at hn
      exact hne (hspan ξ (fun i k => by
        rw [hke i k]
        by_contra h'
        exact (hn k).2 i k le_rfl h') fun c hc => by
          by_contra h'
          exact (hn 0).1 c hc h')
    obtain ⟨m, hm⟩ := hS.elim_directed_cover U
      (fun m => (isOpen_biUnion fun c _ => hev c).union
        (isOpen_iUnion fun i => isOpen_biUnion fun k _ => hev _)) hcov
      (directed_of_isDirected_le fun a b hab => union_subset_union_right _
        (iUnion_mono fun i => biUnion_mono (Iic_subset_Iic.2 hab) fun k _ => subset_rfl))
    refine ⟨m, fun ξ hξ => ?_⟩
    have := hm hξ
    simp only [U, mem_iUnion, mem_union, mem_ofPred_eq, mem_Iic] at this
    exact this.imp (fun ⟨c, hc, h⟩ => ⟨c, hc, h⟩) fun ⟨i, k, hk, h⟩ => ⟨i, k, hk, h⟩
  refine ⟨m, ?_⟩
  -- near `0` no covector has all these derivatives small
  have hunif : ∀ᶠ z : ℝ × P in 𝓝 (0, p₀), ∀ ξ ∈ S, (∃ c ∈ C, ξ c ≠ 0) ∨
      ∃ i, ∃ k ≤ m, ∀ s ∈ Icc 0 ((m : ℝ) * z.1), ξ (hk i k (s, z.2)) ≠ 0 := by
    refine hS.eventually_forall_of_forall_eventually fun ξ hξ => ?_
    rcases hm ξ hξ with ⟨c, hc, hne⟩ | ⟨i, k, hkm, hne⟩
    · have hcont : Continuous fun w : (ℝ × P) × (V →L[ℝ] ℝ) => w.2 c :=
        (ContinuousLinearMap.apply ℝ ℝ c).continuous.comp continuous_snd
      exact (hcont.continuousAt.eventually_ne hne).mono fun w hw => Or.inl ⟨c, hc, hw⟩
    · have hcont : Continuous fun w : (ℝ × P) × (V →L[ℝ] ℝ) => w.2 (hk i k w.1) :=
        continuous_snd.clm_apply ((hks i k).continuous.comp continuous_fst)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
        (hcont.continuousAt.eventually_ne (x := ((0, p₀), ξ)) hne)
      refine Metric.eventually_nhds_iff.2 ⟨ε / (m + 1), by positivity, fun w hw => ?_⟩
      refine Or.inr ⟨i, k, hkm, fun s hs => hball (y := ((s, w.1.2), w.2)) ?_⟩
      simp only [Prod.dist_eq, max_lt_iff, Real.dist_0_eq_abs] at hw ⊢
      have hle : ε / (m + 1) ≤ ε := div_le_self hε.le (by simp)
      refine ⟨⟨?_, hw.1.2.trans_le hle⟩, hw.2.trans_le hle⟩
      have h1 : (m : ℝ) * w.1.1 ≤ m * (ε / (m + 1)) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hw.1.1.le) (by positivity)
      have h2 : (m : ℝ) * (ε / (m + 1)) < ε := by
        have := mul_div_assoc (m : ℝ) ε (m + 1)
        rw [← this, div_lt_iff₀ (by positivity)]
        nlinarith
      rw [abs_of_nonneg hs.1]
      exact (hs.2.trans h1).trans_lt h2
  have hpos : ∀ᶠ z in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 p₀, 0 < z.1 :=
    tendsto_fst.eventually self_mem_nhdsWithin
  have hle : (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 p₀ ≤ 𝓝 (0, p₀) := by
    rw [nhds_prod_eq]
    exact prod_mono nhdsWithin_le_nhds le_rfl
  filter_upwards [hunif.filter_mono hle, hpos] with z hz hr
  set W := Submodule.span ℝ {v | ∃ i, ∃ j : ℕ, j ≤ m ∧ h i (j * z.1, z.2) = v} ⊔ C with hW
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
    inferInstance
  set ζ := LinearMap.toContinuousLinearMap f
  have hζ0 : ζ ≠ 0 := fun e => hf0 (LinearMap.toContinuousLinearMap.injective
    (by simpa [ζ] using e))
  set ξ := ‖ζ‖⁻¹ • ζ with hξdef
  have hξ : ξ ∈ S := by
    simp [S, hξdef, norm_smul, norm_ne_zero_iff.2 hζ0]
  have hvan : ∀ v ∈ W, ξ v = 0 := fun v hv => by
    have hfv : f v = 0 := (Submodule.mem_bot ℝ).1 (hf ▸ Submodule.mem_map_of_mem hv)
    simp [hξdef, ζ, hfv]
  rcases hz ξ hξ with ⟨c, hc, hne'⟩ | ⟨i, k, hkm, hne'⟩
  · exact hne' (hvan c (Submodule.mem_sup_right hc))
  · have hφ : ContDiff ℝ ∞ fun s => h i (s, z.2) :=
      (hh i).comp (contDiff_id.prodMk contDiff_const)
    obtain ⟨s, hs, hs0⟩ := exists_iteratedDeriv_eq_zero_of_grid (φ := fun s => ξ (h i (s, z.2)))
      (ξ.contDiff.comp hφ) hr
      (fun j hj => hvan _ (Submodule.mem_sup_left (Submodule.subset_span ⟨i, j, hj, rfl⟩))) hkm
    refine hne' s hs ?_
    rw [← hke i k z.2 s, ← hs0]
    exact (iteratedDeriv_clm_comp ξ hφ k s).symm

/-! ### Velocities -/

/-- The velocity at `y` of lines of times through `c`, linear in their direction, for a word
acting as the identity with the times `c`. -/
def layerVelocity (T : Fin N → TwistCurve g) (c : Fin N → ℝ)
    (y : SUTwoTuple (Fin g × Fin 2)) : (Fin N → ℝ) →L[ℝ] ((Fin g × Fin 2) × Fin 3 → ℝ) :=
  fderiv ℝ (fun v => tupleChart y (layerWord T (c + v) y)) 0

/-- The velocity through the entries of an extension of the word. -/
theorem layerVelocity_eq (T : Fin N → TwistCurve g) (c σ : Fin N → ℝ)
    (y : SUTwoTuple (Fin g × Fin 2)) (hc : layerWord T c y = y) {E : (Fin N → ℝ) → Entries g}
    (hE : Differentiable ℝ E) (hEc : ∀ p, E p = entries (layerWord T p y)) :
    layerVelocity T c y σ =
      fun k => su2CoordLin k.2 (Matrix.of (fderiv ℝ E c σ k.1) * ((y k.1)⁻¹).1) := by
  have h : HasDerivAt (fun t : ℝ => E (c + t • σ)) (fderiv ℝ E c σ) 0 := by
    have := (hE c).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (((hasDerivAt_id (0 : ℝ)).smul_const σ).const_add c) (by simp)
    simpa [Function.comp_def] using this
  simp only [hEc] at h
  have h' := hasDerivAt_tupleChart (c := fun t : ℝ => layerWord T (c + t • σ) y)
    (D := fun r => Matrix.of (fderiv ℝ E c σ r))
    fun r p q => hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1 h r) p) q
  simp only [zero_smul, add_zero, hc, su2Coord_eq_su2CoordLin] at h'
  exact (hasDerivAt_layerWord_line T c y hc σ).unique h'

/-- The velocities of a word acting as the identity lie in the kernel of the differential of the
relator. -/
theorem cocycleAt_layerVelocity (T : Fin N → TwistCurve g) (c σ : Fin N → ℝ)
    (y : SUTwoTuple (Fin g × Fin 2)) (hc : layerWord T c y = y) :
    cocycleAt y (WittenVolume.relator FreeGroup.of g) (layerVelocity T c y σ) = 0 :=
  cocycleAt_eq_zero (c := fun t : ℝ => layerWord T (c + t • σ) y) (by simp [hc])
    (continuous_layerWord_line T c σ y).continuousAt (hasDerivAt_layerWord_line T c y hc σ)
    fun t => by rw [lift_relator, lift_relator, relator_layerWord]

/-- A concatenation of two words acting as the identity has the velocities of both. -/
theorem range_layerVelocity_le_append {T : Fin N → TwistCurve g} {T' : Fin M → TwistCurve g}
    {c : Fin N → ℝ} {c' : Fin M → ℝ} (hc : ∀ y, layerWord T c y = y)
    (hc' : ∀ y, layerWord T' c' y = y) (y : SUTwoTuple (Fin g × Fin 2)) :
    LinearMap.range (layerVelocity T c y).toLinearMap ⊔
        LinearMap.range (layerVelocity T' c' y).toLinearMap ≤
      LinearMap.range (layerVelocity (Fin.append T T') (Fin.append c c') y).toLinearMap := by
  have hid : layerWord (Fin.append T T') (Fin.append c c') y = y := by
    rw [layerWord_append, hc, hc']
  have hline := hasDerivAt_layerWord_line (Fin.append T T') (Fin.append c c') y hid
  refine sup_le ?_ ?_
  · rintro _ ⟨σ, rfl⟩
    refine ⟨Fin.append σ 0, (hline _).unique ?_⟩
    simp only [append_add_smul, layerWord_append, smul_zero, add_zero, hc']
    exact hasDerivAt_layerWord_line T c y (hc y) σ
  · rintro _ ⟨σ, rfl⟩
    refine ⟨Fin.append 0 σ, (hline _).unique ?_⟩
    simp only [append_add_smul, layerWord_append, smul_zero, add_zero, hc]
    exact hasDerivAt_layerWord_line T' c' y (hc' y) σ

/-- The word of the blocks with bases `j • c`, `j ≤ m`, has the velocities of all of them at
every multiple of its base. -/
theorem exists_gridWord (T : Fin N → TwistCurve g) (c : Fin N → ℝ)
    (hid : ∀ (r : ℝ) y, layerWord T (r • c) y = y) (m : ℕ) :
    ∃ (M : ℕ) (T' : Fin M → TwistCurve g) (c' : Fin M → ℝ),
      (∀ (r : ℝ) y, layerWord T' (r • c') y = y) ∧ ∀ (r : ℝ) y, ∀ j ≤ m,
        LinearMap.range (layerVelocity T (((j : ℝ) * r) • c) y).toLinearMap ≤
          LinearMap.range (layerVelocity T' (r • c') y).toLinearMap := by
  induction m with
  | zero =>
    refine ⟨N, T, 0, fun r y => by simp [layerWord_zero], fun r y j hj => ?_⟩
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    simp
  | succ m ih =>
    obtain ⟨M, T', c', hid', hrange⟩ := ih
    refine ⟨M + N, Fin.append T' T, Fin.append c' ((m + 1 : ℕ) • c), fun r y => ?_,
      fun r y j hj => ?_⟩
    · rw [smul_append, layerWord_append, hid', ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hid]
    · have e : r • ((m + 1 : ℕ) • c) = (((m + 1 : ℕ) : ℝ) * r) • c := by
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm]
      rw [smul_append, e]
      refine le_trans ?_ (range_layerVelocity_le_append (fun z => hid' r z) (hid _) y)
      rcases hj.lt_or_eq with hj | rfl
      · exact le_sup_of_le_left (hrange r y j (by omega))
      · exact le_sup_right

/-! ### Analyticity -/

/-- A twist flow is analytic in the time and the tuple. -/
theorem contDiff_omega_twistFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : TwistCurve g) {τ : E → ℝ} (hτ : ContDiff ℝ ω τ)
    {X : E → SUTwoTuple (Fin g × Fin 2)} (hX : ∀ r p q, ContDiff ℝ ω fun e => (X e r).1 p q)
    (r : Fin g × Fin 2) (p q : Fin 2) :
    ContDiff ℝ ω fun e => (twistFlow T (τ e) (X e) r).1 p q := by
  have hmul : ∀ {U W : E → SUTwoGroup}, (∀ p q, ContDiff ℝ ω fun e => (U e).1 p q) →
      (∀ p q, ContDiff ℝ ω fun e => (W e).1 p q) →
      ∀ p q, ContDiff ℝ ω fun e => (U e * W e).1 p q := fun {U W} hU hW p q => by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      ((hU p 0).mul (hW 0 q)).add ((hU p 1).mul (hW 1 q))
  have hinv : ∀ {U : E → SUTwoGroup}, (∀ p q, ContDiff ℝ ω fun e => (U e).1 p q) →
      ∀ p q, ContDiff ℝ ω fun e => ((U e)⁻¹).1 p q := fun {U} hU p q => by
    simp only [coe_inv_su2, Matrix.star_apply]
    exact Complex.conjCLE.contDiff.comp (hU q p)
  have hpow : ∀ {U : E → SUTwoGroup}, (∀ p q, ContDiff ℝ ω fun e => (U e).1 p q) →
      ∀ p q, ContDiff ℝ ω fun e => (twistPower (τ e) (U e)).1 p q := fun {U} hU p q => by
    let := Matrix.linftyOpNormedRing (n := Fin 2) (α := ℂ)
    let := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := Fin 2) (α := ℂ)
    let := Matrix.linftyOpNormedAlgebra (R := ℂ) (n := Fin 2) (α := ℂ)
    have hM : ContDiff ℝ ω fun e => (τ e / 2 : ℝ) • ((U e).1 - star (U e).1) := by
      have e : (fun e => (τ e / 2 : ℝ) • ((U e).1 - star (U e).1)) = fun e => ∑ i, ∑ j,
          ((τ e / 2 : ℝ) • ((U e).1 i j - (starRingEnd ℂ) ((U e).1 j i))) •
            Matrix.single i j (1 : ℂ) := by
        funext e
        conv_lhs => rw [Matrix.matrix_eq_sum_single ((τ e / 2 : ℝ) • ((U e).1 - star (U e).1))]
        simp [Matrix.smul_single, Matrix.star_apply]
      rw [e]
      exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => ((hτ.div_const 2).smul ((hU i j).sub
        (Complex.conjCLE.contDiff.comp (hU j i)))).smul contDiff_const
    have hexp : ContDiff ℝ ω (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℂ → _) :=
      AnalyticOnNhd.contDiff fun z _ => NormedSpace.exp_analytic z
    exact (LinearMap.toContinuousLinearMap
      ({ toFun := fun A => A p q, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℂ)).contDiff.comp (hexp.comp hM)
  cases T with
  | first i =>
    have hci := hinv (hpow (hX (i, 0)))
    simp only [twistFlow, twistMove, curveValue, Function.update_apply]
    split_ifs
    exacts [hmul (hX _) hci p q, hX _ p q]
  | second i =>
    have hci := hinv (hpow (hX (i, 1)))
    simp only [twistFlow, twistMove, curveValue, Function.update_apply]
    split_ifs
    exacts [hmul (hX _) hci p q, hX _ p q]
  | mix i j hij =>
    have hc := hpow (hmul (hinv (hX (i, 1)))
      (hmul (hmul (hX (j, 0)) (hX (j, 1))) (hinv (hX (j, 0)))))
    simp only [twistFlow, twistMove, curveValue, mixValue, Function.update_apply]
    split_ifs
    exacts [hmul hc (hX _) p q, hmul (hmul hc (hX _)) (hinv hc) p q, hmul (hX _) (hinv hc) p q,
      hX _ p q]

/-- A word of layers is analytic in the times and the tuple. -/
theorem contDiff_omega_layerWord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Fin N → TwistCurve g) {s : E → Fin N → ℝ} (hs : ContDiff ℝ ω s)
    {X : E → SUTwoTuple (Fin g × Fin 2)} (hX : ∀ r p q, ContDiff ℝ ω fun e => (X e r).1 p q)
    (r : Fin g × Fin 2) (p q : Fin 2) :
    ContDiff ℝ ω fun e => (layerWord T (s e) (X e) r).1 p q := by
  induction N generalizing X with
  | zero => simpa using hX r p q
  | succ N ih =>
    simp only [layerWord_succ]
    exact ih (fun i => T i.succ) (contDiff_pi.2 fun i => contDiff_pi.1 hs i.succ)
      (contDiff_omega_twistFlow (T 0) (contDiff_pi.1 hs 0) hX)

/-! ### Spanning -/

/-- The values of a crossed homomorphism with given values on the generators depend continuously
on the representation. -/
theorem continuous_freeCocycle_tuple {ι : Type*} (X : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (z : FreeGroup ι) : Continuous fun y : ι → SUTwoGroup =>
      freeCocycle (FreeGroup.lift y) X z := by
  have hcoe : ∀ v : FreeGroup ι, Continuous fun y : ι → SUTwoGroup =>
      (FreeGroup.lift y v).1 := fun v => by
    induction v using FreeGroup.induction_on with
    | C1 => simpa using continuous_const
    | of i =>
      simp only [FreeGroup.lift_apply_of]
      exact continuous_subtype_val.comp (continuous_apply i)
    | inv_of i ih => simpa [map_inv, SU2Rep.coe_inv] using ih.star
    | mul v w hv hw =>
      simp only [map_mul, Submonoid.coe_mul]
      exact hv.mul hw
  induction z using FreeGroup.induction_on with
  | C1 => simpa [freeCocycle_one] using continuous_const
  | of i => simpa [freeCocycle_of] using continuous_const
  | inv_of i ih =>
    simp only [cocycle_inv _ (freeCocycle_mul _ _), SU2Rep.coe_inv]
    exact (((hcoe _).mul ih).mul (hcoe _).star).neg
  | mul v w hv hw =>
    simp only [freeCocycle_mul, SU2Rep.coe_inv]
    exact hv.add (((hcoe _).mul hw).mul (hcoe _).star)

/-- Near a tuple with two entries that do not commute one word of layers, acting as the identity
with all multiples of its base, spans with every small positive multiple. -/
theorem exists_smallSpan_nhds {x : SUTwoTuple (Fin g × Fin 2)}
    (hx : ∃ p q, ¬ Commute (x p) (x q)) :
    ∃ (M : ℕ) (T : Fin M → TwistCurve g) (c : Fin M → ℝ),
      (∀ (r : ℝ) y, layerWord T (r • c) y = y) ∧
      ∀ᶠ z in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 x,
        LinearMap.ker (cocycleAt z.2 (WittenVolume.relator FreeGroup.of g)) ≤
          LinearMap.range (layerVelocity T (z.1 • c) z.2).toLinearMap := by
  set w := WittenVolume.relator (FreeGroup.of : Fin g × Fin 2 → _) g
  obtain ⟨N, T, c, hid, hspan⟩ := exists_spanning_word hx
  obtain ⟨G, hG, hGx⟩ := exists_layerWord_extension T
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker (cocycleAt x w))
  -- the velocities as smooth families in the base and the entries of the tuple and its inverse
  let L : Fin g × Fin 2 → Fin 3 → (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℝ := fun _ l =>
    LinearMap.toContinuousLinearMap ((su2CoordLin l).comp (Matrix.ofLinearEquiv ℝ).toLinearMap)
  let h : Fin N → ℝ × (Entries g × Entries g) → ((Fin g × Fin 2) × Fin 3 → ℝ) := fun i z k =>
    L k.1 k.2 fun a b => ∑ e,
      fderiv ℝ G (z.1 • c, z.2.1) (Pi.single i 1, 0) k.1 a e * z.2.2 k.1 e b
  have hh : ∀ i, ContDiff ℝ ∞ (h i) := fun i => contDiff_pi.2 fun k => by
    refine (L k.1 k.2).contDiff.comp (contDiff_pi.2 fun a => contDiff_pi.2 fun b =>
      ContDiff.sum fun e _ => ContDiff.mul ?_ ?_)
    · exact contDiff_pi.1 (contDiff_pi.1 (contDiff_pi.1 (((hG.fderiv_right le_rfl).comp
        ((contDiff_fst.smul contDiff_const).prodMk (contDiff_fst.comp contDiff_snd))).clm_apply
          contDiff_const) k.1) a) e
    · exact contDiff_pi.1 (contDiff_pi.1 (contDiff_pi.1 (contDiff_snd.comp contDiff_snd) k.1) e) b
  let pr : SUTwoTuple (Fin g × Fin 2) → Entries g × Entries g := fun y =>
    (entries y, entries fun k => (y k)⁻¹)
  have hval : ∀ i s y, h i (s, pr y) = layerVelocity T (s • c) y (Pi.single i 1) := fun i s y => by
    have hd : Differentiable ℝ fun p => G (p, entries y) :=
      (hG.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
    rw [layerVelocity_eq T _ _ y (hid s y) hd fun p => hGx p y]
    funext k
    have e : fderiv ℝ (fun p => G (p, entries y)) (s • c) (Pi.single i 1) =
        fderiv ℝ G (s • c, entries y) (Pi.single i 1, 0) := by
      have h1 : HasFDerivAt (fun p => G (p, entries y)) _ (s • c) :=
        ((hG.differentiable (by simp)) _).hasFDerivAt.comp (s • c)
          ((hasFDerivAt_id (s • c)).prodMk (hasFDerivAt_const (entries y) (s • c)))
      rw [h1.fderiv]
      rfl
    rw [e]
    rfl
  -- the derivatives at `0` fill the space with the complement, by analyticity
  have hjets : ∀ ξ : ((Fin g × Fin 2) × Fin 3 → ℝ) →L[ℝ] ℝ,
      (∀ i k, ξ (iteratedDeriv k (fun r => h i (r, pr x)) 0) = 0) → (∀ a ∈ C, ξ a = 0) →
        ξ = 0 := fun ξ hk hCξ => by
    have hE : ContDiff ℝ ω fun p => entries (layerWord T p x) :=
      contDiff_pi.2 fun k => contDiff_pi.2 fun a => contDiff_pi.2 fun b =>
        contDiff_omega_layerWord T contDiff_id (X := fun _ => x) (fun _ _ _ => contDiff_const) k a b
    have han : ∀ i, AnalyticOnNhd ℝ (fun r : ℝ => ξ (h i (r, pr x))) univ := fun i => by
      have hfd : ContDiff ℝ ω fun r : ℝ =>
          fderiv ℝ (fun p => entries (layerWord T p x)) (r • c) (Pi.single i 1) :=
        ((hE.fderiv_right le_top).comp (contDiff_id.smul contDiff_const)).clm_apply contDiff_const
      have e : (fun r : ℝ => h i (r, pr x)) = fun r => fun k => L k.1 k.2 fun a b => ∑ l,
          fderiv ℝ (fun p => entries (layerWord T p x)) (r • c) (Pi.single i 1) k.1 a l *
            (pr x).2 k.1 l b := by
        funext r
        rw [hval, layerVelocity_eq T _ _ x (hid r x) (hE.differentiable (by simp)) fun p => rfl]
        rfl
      have hc' : ContDiff ℝ ω fun r : ℝ => h i (r, pr x) := by
        rw [e]
        exact contDiff_pi.2 fun k => (L k.1 k.2).contDiff.comp (contDiff_pi.2 fun a =>
          contDiff_pi.2 fun b => ContDiff.sum fun l _ => (contDiff_pi.1 (contDiff_pi.1
            (contDiff_pi.1 hfd k.1) a) l).mul contDiff_const)
      exact (ξ.contDiff.comp hc').analyticOnNhd
    have hzero : ∀ i, ξ (h i (1, pr x)) = 0 := fun i => by
      have h0 := han i 0 (mem_univ 0)
      have htop : analyticOrderAt (fun r : ℝ => ξ (h i (r, pr x))) 0 = ⊤ :=
        ENat.eq_top_iff_forall_ge.2 fun n =>
          (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h0).2 fun k _ => by
            have hφ : ContDiff ℝ ∞ fun s => h i (s, pr x) :=
              (hh i).comp (contDiff_id.prodMk contDiff_const)
            exact (iteratedDeriv_clm_comp ξ hφ k 0).trans (hk i k)
      exact (han i).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (mem_univ 0) (analyticOrderAt_eq_top.1 htop) (mem_univ 1)
    have hvel : ξ.comp (layerVelocity T c x) = 0 :=
      ContinuousLinearMap.coe_inj.1 (LinearMap.pi_ext' fun i => LinearMap.ext_ring (by
        have := hzero i
        rw [hval, one_smul] at this
        simpa using this))
    ext u
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
      ((Submodule.eq_top_iff'.1 hC.sup_eq_top) u)
    obtain ⟨σ, hσ⟩ := hspan a ha
    have ea : layerVelocity T c x σ = a :=
      (hasDerivAt_layerWord_line T c x (by simpa using hid 1 x) σ).unique hσ
    have e0 := DFunLike.congr_fun hvel σ
    simp only [ContinuousLinearMap.comp_apply, ea, _root_.zero_apply] at e0
    simp [e0, hCξ b hb]
  obtain ⟨m, hm⟩ := eventually_span_of_iteratedDeriv hh C hjets
  obtain ⟨M, T', c', hid', hrange⟩ := exists_gridWord T c hid m
  refine ⟨M, T', c', hid', ?_⟩
  have hpr : Continuous pr := continuous_entries.prodMk
    (continuous_entries.comp (continuous_pi fun k => (continuous_apply k).inv))
  -- the complement stays one
  let R : SUTwoTuple (Fin g × Fin 2) →
      ((Fin g × Fin 2) × Fin 3 → ℝ) →L[ℝ] (Fin 2 → Fin 2 → ℂ) := fun y =>
    LinearMap.toContinuousLinearMap
      ((Matrix.ofLinearEquiv ℝ).symm.toLinearMap.comp (cocycleAt y w))
  have hRc : Continuous fun y => (R y).comp C.subtypeL := continuous_clm_apply.2 fun a =>
    continuous_freeCocycle_tuple (su2Family _ (a : (Fin g × Fin 2) × Fin 3 → ℝ)) w
  have hinj : ∀ᶠ y in 𝓝 x, Injective ((R y).comp C.subtypeL) := by
    refine hRc.continuousAt.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
    intro a b hab
    refine sub_eq_zero.1 (Subtype.ext (Submodule.disjoint_def.1 hC.disjoint _ ?_ (a - b).2))
    have e : R x (a : (Fin g × Fin 2) × Fin 3 → ℝ) = R x b := hab
    rw [Submodule.coe_sub, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact e
  filter_upwards [(tendsto_fst.prodMk ((hpr.tendsto x).comp tendsto_snd)).eventually hm,
    tendsto_snd.eventually hinj] with z hz hy ξ hξ
  have hle : Submodule.span ℝ {v | ∃ i, ∃ j : ℕ, j ≤ m ∧ h i (j * z.1, pr z.2) = v} ≤
      LinearMap.range (layerVelocity T' (z.1 • c') z.2).toLinearMap :=
    Submodule.span_le.2 fun v ⟨i, j, hj, hv⟩ =>
      hrange z.1 z.2 j hj ⟨Pi.single i 1, (hval i _ _).symm.trans hv⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 ((Submodule.eq_top_iff'.1 hz) ξ)
  obtain ⟨σ, hσ⟩ := hle ha
  have hb0 : (⟨b, hb⟩ : C) = 0 := hy (by
    have e1 := LinearMap.mem_ker.1 hξ
    rw [map_add, ← hσ, ContinuousLinearMap.coe_coe,
      cocycleAt_layerVelocity _ _ _ _ (hid' _ _), zero_add] at e1
    rw [map_zero]
    exact e1)
  exact ⟨σ, by rw [show b = 0 from congrArg Subtype.val hb0, add_zero, hσ]⟩

/-- **Small span.**  A splitting pair has one word of layers, acting as the identity with all
multiples of its base `c`, whose velocities at every small positive multiple fill the tangents of
the surface at every irreducible meeting. -/
theorem exists_smallSpan {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)}
    (hp : IsSplittingPair wU wV) :
    ∃ (N : ℕ) (T : Fin N → TwistCurve g) (c : Fin N → ℝ),
      (∀ (r : ℝ) y, layerWord T (r • c) y = y) ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
        ∀ u v, IsIrreducibleTuple u → IsIrreducibleTuple v →
          restriction wU u = restriction wV v → ∀ ξ,
            freeCocycle (FreeGroup.lift (restriction wU u)) (su2Family _ ξ)
              (WittenVolume.relator FreeGroup.of g) = 0 →
            ∃ σ : Fin N → ℝ, HasDerivAt (fun t : ℝ => tupleChart (restriction wU u)
              (layerWord T (r • c + t • σ) (restriction wU u))) ξ 0 := by
  have hU := isSurfaceMap_restriction hp.closure_range_left hp.relator_left
  set w := WittenVolume.relator (FreeGroup.of : Fin g × Fin 2 → _) g
  let Good : Set (SUTwoTuple (Fin g × Fin 2)) → Prop := fun s =>
    ∃ (N : ℕ) (T : Fin N → TwistCurve g) (c : Fin N → ℝ),
      (∀ (r : ℝ) y, layerWord T (r • c) y = y) ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ y ∈ s,
        LinearMap.ker (cocycleAt y w) ≤ LinearMap.range (layerVelocity T (r • c) y).toLinearMap
  set K := (fun z : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) => restriction wU z.1) ''
    {z | IsIrreducibleTuple z.1 ∧ IsIrreducibleTuple z.2 ∧
      restriction wU z.1 = restriction wV z.2}
  suffices hK : Good K by
    obtain ⟨N, T, c, hid, hK⟩ := hK
    refine ⟨N, T, c, hid, hK.mono fun r hr u v hu hv he ξ hξ => ?_⟩
    obtain ⟨σ, hσ⟩ := hr _ ⟨(u, v), ⟨hu, hv, he⟩, rfl⟩
      (show ξ ∈ LinearMap.ker (cocycleAt (restriction wU u) w) from hξ)
    exact ⟨σ, hσ ▸ hasDerivAt_layerWord_line T (r • c) _ (hid r _) σ⟩
  have hKc : IsCompact K :=
    hp.isCompact_meetings.image ((continuous_restriction wU).comp continuous_fst)
  refine hKc.induction_on (p := Good) ?_ ?_ ?_ ?_
  · exact ⟨0, Fin.elim0, Fin.elim0, fun r y => layerWord_nil _ _ _,
      Eventually.of_forall fun r y hy => hy.elim⟩
  · rintro s t hst ⟨N, T, c, hid, h⟩
    exact ⟨N, T, c, hid, h.mono fun r hr y hy => hr y (hst hy)⟩
  · rintro s t ⟨N, T, c, hid, h⟩ ⟨M, T', c', hid', h'⟩
    refine ⟨N + M, Fin.append T T', Fin.append c c', fun r y => by
      rw [smul_append, layerWord_append, hid, hid'], ?_⟩
    filter_upwards [h, h'] with r hr hr' y hy
    rw [smul_append]
    refine le_trans ?_ (range_layerVelocity_le_append (hid r) (hid' r) y)
    exact hy.elim (fun hy => le_sup_of_le_left (hr y hy)) fun hy => le_sup_of_le_right (hr' y hy)
  · rintro x ⟨⟨u, v⟩, ⟨hu, -, -⟩, rfl⟩
    obtain ⟨M, T, c, hid, h⟩ := exists_smallSpan_nhds
      ((isIrreducibleTuple_iff _).1 (hU.mem u hu).2)
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 h
    exact ⟨{y | Q y}, mem_nhdsWithin_of_mem_nhds hQ, M, T, c, hid,
      hP.mono fun r hr y hy => hPQ hr hy⟩

end FarTopology.InstantonClosed.Casson

end
