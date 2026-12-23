/-
Smoothing of p₁-structures.
-/
import Canon.Lemmas.Bordism.P1.LinearFamily
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smoothing of p₁-structures

A p₁-structure is a continuous family of linear maps from the tangent spaces to `ℂ³`.  A partition
of unity gives a smooth family of linear maps near it, and a turn of the first coordinate by a
smooth phase makes the determinants real again.  The same turn along the segments between the two
families is a homotopy.

## Main results

* `Manifold.P1Lift.Smoothing.exists_smooth_family`: a path of p₁-structures is homotopic to a
  smooth one.
* `Manifold.P1Lift.Smoothing.exists_path_smooth`: every p₁-structure is joined by a path with a
  smooth one.
* `Manifold.P1Lift.Smoothing.exists_homotopic_smooth`: every p₁-structure of a three-manifold
  is homotopic to a smooth one.
* `Manifold.P1Lift.Smoothing.exists_smooth_path`: homotopic smooth p₁-structures are joined by
  a smooth path that is constant near its ends.
* `Manifold.P1Lift.Smoothing.exists_path_smooth_end`: the end of a path of p₁-structures can be
  made smooth without a change of the path on a closed set.
-/

open Set Module Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.P1Lift.Smoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Orientation I M} {k : ℕ} {ε : ℝ}

variable (I k) in
/-- The model of the product of a line and the stabilized tangent bundle. -/
abbrev lineModel : ModelWithCorners ℝ (ℝ × (Fin k → ℝ) × E × E)
    (ModelProd ℝ (ModelProd (Fin k → ℝ) (ModelProd H E))) :=
  𝓘(ℝ, ℝ).prod (𝓘(ℝ, Fin k → ℝ).prod I.tangent)

theorem contMDiffAt_frameMatrix (h : k + finrank ℝ E = 3)
    {B : ℝ → (x : M) → (Fin k → ℝ) × TangentSpace I x →ₗ[ℝ] (Fin 3 → ℂ)}
    (hB : ContMDiff (lineModel I k) 𝓘(ℝ, Fin 3 → ℂ) ∞ (total B))
    {x₀ : M} {z : ℝ × M} (hz : z.2 ∈ chartBase I x₀) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, Fin 3 → Fin 3 → ℂ) ∞
      (fun z i j => frameMatrix h B x₀ z i j) z := by
  refine contMDiffAt_pi_space.2 fun i => contMDiffAt_pi_space.2 fun j => ?_
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (lineModel I k) ∞
      (fun z : ℝ × M => (z.1, stableVector (I := I) h x₀ j z.2)) z :=
    contMDiffAt_fst.prodMk ((contMDiffAt_stableVector h hz j).comp z contMDiffAt_snd)
  exact contMDiffAt_pi_space.1 ((hB _).comp z h1) i

/-- Near every point there is a smooth family of linear maps near a continuous family of
p₁-structures. -/
theorem exists_local_isNear {F : ℝ → P1Lift o k} (hF : Continuous (total fun t => (F t).toFun))
    (z₀ : ℝ × M) (hε : 0 < ε) :
    ∃ L : (x : M) → (Fin k → ℝ) × TangentSpace I x →ₗ[ℝ] (Fin 3 → ℂ), ∀ᶠ z in 𝓝 z₀,
      (∀ q : ℝ × (Fin k → ℝ) × TangentBundle I M, q.2.2.proj = z.2 →
        ContMDiffAt (lineModel I k) 𝓘(ℝ, Fin 3 → ℂ) ∞ (total fun _ => L) q) ∧
      IsNear ε ((F z.1).toFun z.2) (L z.2) := by
  let e := trivializationAt E (TangentSpace I (M := M)) z₀.2
  have hz₀ : z₀.2 ∈ e.baseSet := mem_chartBase z₀.2
  let T := (F z₀.1).toFun z₀.2
  let L (x : M) : (Fin k → ℝ) × TangentSpace I x →ₗ[ℝ] (Fin 3 → ℂ) :=
    T ∘ₗ LinearMap.prodMap LinearMap.id (e.symmₗ ℝ z₀.2 ∘ₗ e.linearMapAt ℝ x)
  have hL₀ : L z₀.2 = T := by
    refine LinearMap.ext fun v => ?_
    simp only [L, LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.id_apply,
      e.symmₗ_linearMapAt hz₀]
  have hL : ∀ q : ℝ × (Fin k → ℝ) × TangentBundle I M, q.2.2.proj ∈ e.baseSet →
      ContMDiffAt (lineModel I k) 𝓘(ℝ, Fin 3 → ℂ) ∞ (total fun _ => L) q := fun q hq => by
    have hqb : q.2.2 ∈ e.source := e.mem_source.2 hq
    have h1 : ContMDiffAt (lineModel I k) 𝓘(ℝ, E) ∞
        (fun q : ℝ × (Fin k → ℝ) × TangentBundle I M => (e q.2.2).2) q :=
      contMDiffAt_snd.comp q (((e.contMDiffOn (IB := I) (n := ∞)).contMDiffAt
        (e.open_source.mem_nhds hqb)).comp q (contMDiffAt_snd.comp q contMDiffAt_snd))
    have h2 : ContMDiffAt (lineModel I k) 𝓘(ℝ, Fin k → ℝ) ∞
        (fun q : ℝ × (Fin k → ℝ) × TangentBundle I M => q.2.1) q :=
      contMDiffAt_fst.comp q contMDiffAt_snd
    let T₁ : (Fin k → ℝ) →L[ℝ] (Fin 3 → ℂ) :=
      LinearMap.toContinuousLinearMap (T ∘ₗ LinearMap.inl ℝ _ _)
    let T₂ : E →L[ℝ] (Fin 3 → ℂ) :=
      LinearMap.toContinuousLinearMap (T ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ e.symmₗ ℝ z₀.2)
    refine ((T₁.contMDiff.contMDiffAt.comp q h2).add
      (T₂.contMDiff.contMDiffAt.comp q h1)).congr_of_eventuallyEq ?_
    have h3 : ∀ᶠ q' : ℝ × (Fin k → ℝ) × TangentBundle I M in 𝓝 q, q'.2.2 ∈ e.source :=
      (continuousAt_snd.comp continuousAt_snd).eventually (e.open_source.mem_nhds hqb)
    filter_upwards [h3] with q' hq'
    have h4 : e.linearMapAt ℝ q'.2.2.proj q'.2.2.2 = (e q'.2.2).2 :=
      (e.linearMapAt_apply _).trans (if_pos (e.mem_source.1 hq'))
    show L q'.2.2.proj (q'.2.1, q'.2.2.2) = T (q'.2.1, 0) + T (0, e.symmₗ ℝ z₀.2 (e q'.2.2).2)
    rw [← map_add, ← h4]
    simp [L]
  refine ⟨L, ?_⟩
  filter_upwards [eventually_isNear (B := fun _ => L) hF (fun v hv =>
    (hL (z₀.1, v) (hv ▸ hz₀)).continuousAt) hL₀ hε, eventually_mem_chartBase hz₀] with z h1 h2
  exact ⟨fun q hq => hL q (hq ▸ h2), h1⟩

/-- There is a smooth family of linear maps near a continuous family of p₁-structures, with given
values on a closed set around which these are smooth and near to the family. -/
theorem exists_smooth_isNear [T2Space M] [SigmaCompactSpace M] {F : ℝ → P1Lift o k}
    (hF : Continuous (total fun t => (F t).toFun)) {S U : Set (ℝ × M)} (hS : IsClosed S)
    (hU : IsOpen U) (hSU : S ⊆ U)
    {C : ℝ → (x : M) → (Fin k → ℝ) × TangentSpace I x →ₗ[ℝ] (Fin 3 → ℂ)}
    (hCU : ∀ q : ℝ × (Fin k → ℝ) × TangentBundle I M, (q.1, q.2.2.proj) ∈ U →
      ContMDiffAt (lineModel I k) 𝓘(ℝ, Fin 3 → ℂ) ∞ (total C) q)
    (hCn : ∀ z ∈ U, IsNear ε ((F z.1).toFun z.2) (C z.1 z.2)) (hε : 0 < ε) :
    ∃ B : ℝ → (x : M) → (Fin k → ℝ) × TangentSpace I x →ₗ[ℝ] (Fin 3 → ℂ),
      ContMDiff (lineModel I k) 𝓘(ℝ, Fin 3 → ℂ) ∞ (total B) ∧
      (∀ z ∈ S, B z.1 z.2 = C z.1 z.2) ∧
      ∀ z : ℝ × M, IsNear ε ((F z.1).toFun z.2) (B z.1 z.2) := by
  have hloc : ∀ z₀ : ℝ × M, ∃ L : ℝ → (x : M) → (Fin k → ℝ) × TangentSpace I x →ₗ[ℝ] (Fin 3 → ℂ),
      ∃ W : Set (ℝ × M), IsOpen W ∧ z₀ ∈ W ∧ ∀ z ∈ W,
        (∀ q : ℝ × (Fin k → ℝ) × TangentBundle I M, (q.1, q.2.2.proj) = z →
          ContMDiffAt (lineModel I k) 𝓘(ℝ, Fin 3 → ℂ) ∞ (total L) q) ∧
        IsNear ε ((F z.1).toFun z.2) (L z.1 z.2) ∧
        (z ∈ S → L z.1 z.2 = C z.1 z.2) := fun z₀ => by
    by_cases hz : z₀ ∈ S
    · exact ⟨C, U, hU, hSU hz, fun z hzU =>
        ⟨fun q hq => hCU q (hq ▸ hzU), hCn z hzU, fun _ => rfl⟩⟩
    · obtain ⟨L, hL⟩ := exists_local_isNear hF z₀ hε
      obtain ⟨W, hW, hWo, hzW⟩ := eventually_nhds_iff.1 (hL.and (hS.isOpen_compl.mem_nhds hz))
      exact ⟨fun _ => L, W, hWo, hzW, fun z hzW => ⟨fun q hq => (hW z hzW).1.1 q (hq ▸ rfl),
        (hW z hzW).1.2, fun h => absurd h (hW z hzW).2⟩⟩
  choose L W hWo hzW hW using hloc
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, ℝ).prod I)
    (isClosed_univ (X := ℝ × M)) W hWo fun z _ => mem_iUnion.2 ⟨z, hzW z⟩
  have hmem : ∀ i z, ρ i z ≠ 0 → z ∈ W i := fun i z hz => hρ i (subset_closure (mem_support.2 hz))
  have hfin : ∀ z : ℝ × M, (support fun i => ρ i z • L i z.1 z.2).Finite := fun z =>
    (ρ.locallyFinite.point_finite z).subset fun i hi => left_ne_zero_of_smul (mem_support.1 hi)
  refine ⟨fun t x => ∑ᶠ i, ρ i (t, x) • L i t x, ?_, fun z hz => ?_, fun z => ?_⟩
  · let pr : ℝ × (Fin k → ℝ) × TangentBundle I M → ℝ × M := fun q => (q.1, q.2.2.proj)
    have hpr : ContMDiff (lineModel I k) (𝓘(ℝ, ℝ).prod I) ∞ pr :=
      contMDiff_fst.prodMk ((Bundle.contMDiff_proj (TangentSpace I (M := M))).comp
        (contMDiff_snd.comp contMDiff_snd))
    have h1 : ContMDiff (lineModel I k) 𝓘(ℝ, Fin 3 → ℂ) ∞
        fun q => ∑ᶠ i, ρ i (pr q) • total (L i) q := by
      refine contMDiff_finsum (fun i => contMDiff_of_tsupport fun q hq => ?_)
        ((ρ.locallyFinite.preimage_continuous hpr.continuous).subset fun i q hq =>
          left_ne_zero_of_smul (mem_support.1 hq))
      have h2 : pr q ∈ tsupport (ρ i) :=
        tsupport_comp_subset_preimage _ hpr.continuous (tsupport_smul_subset_left _ _ hq)
      exact (((ρ i).contMDiff.contMDiffAt).comp q hpr.contMDiffAt).smul
        ((hW i (pr q) (hρ i h2)).1 q rfl)
    refine h1.congr fun q => ?_
    exact map_finsum ((LinearMap.applyₗ (R := ℝ) ((q.2.1, q.2.2.2) :
      (Fin k → ℝ) × TangentSpace I q.2.2.proj)).toAddMonoidHom) (hfin (pr q))
  · have h1 := (convex_singleton (C z.1 z.2)).finsum_mem (fun i => ρ.nonneg i z)
      (ρ.sum_eq_one (mem_univ z)) fun i hi => (hW i z (hmem i z hi)).2.2 hz
    exact h1
  · exact (convex_isNear ε _).finsum_mem (fun i => ρ.nonneg i z) (ρ.sum_eq_one (mem_univ z))
      fun i hi => (hW i z (hmem i z hi)).2.1

/-- Real numbers of the same sign have the same phase. -/
theorem phase_ofReal_eq {r s : ℝ} (h : 0 < s * r) : phase s = phase r := by
  have hr : r ≠ 0 := fun h0 => by simp [h0] at h
  have h1 : phase ((s : ℂ) * r) = 1 := by
    rw [← Complex.ofReal_mul]
    exact phase_ofReal_of_pos h
  have h2 : phase ((r : ℂ) * r) = 1 := by
    rw [← Complex.ofReal_mul]
    exact phase_ofReal_of_pos (mul_self_pos.2 hr)
  rw [phase_mul] at h1 h2
  exact mul_right_cancel₀ (right_ne_zero_of_mul (h2 ▸ one_ne_zero)) (h1.trans h2.symm)

/-- The phase of a smooth family near a continuous family of p₁-structures is smooth. -/
theorem contMDiff_phase {F : ℝ → P1Lift o k}
    {B : ℝ → (x : M) → (Fin k → ℝ) × TangentSpace I x →ₗ[ℝ] (Fin 3 → ℂ)}
    (hF : Continuous (total fun q => (F q).toFun))
    (hB : ContMDiff (lineModel I k) 𝓘(ℝ, Fin 3 → ℂ) ∞ (total B)) (hN : IsRegular F B) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ fun z : ℝ × M => phase (ratio F B z).det := by
  intro z₀
  have h := (F z₀.1).add_finrank
  have hz₀ : z₀.2 ∈ chartBase I z₀.2 := mem_chartBase z₀.2
  obtain ⟨r, hr, hd⟩ := det_frameMatrix_ne_zero (F := F) hz₀
  have hdet : Continuous fun A : Matrix (Fin 3) (Fin 3) ℂ => A.det := continuous_id.matrix_det
  have hdet' : ContDiff ℝ ∞ fun A : Fin 3 → Fin 3 → ℂ => (Matrix.of A).det := by
    simp only [Matrix.det_fin_three, Matrix.of_apply]
    fun_prop
  -- the determinants in the frame of the trivialization
  have hmul : ∀ z : ℝ × M, z.2 ∈ chartBase I z₀.2 →
      (ratio F B z).det * (frameMatrix h (fun q => (F q).toFun) z₀.2 z).det =
        (frameMatrix h B z₀.2 z).det := fun z hz => by
    rw [← ratioAt_eq_ratio hz, ← Matrix.det_mul]
    exact congrArg _ (ratioAt_mul hz)
  have h1 : ∀ᶠ z : ℝ × M in 𝓝 z₀,
      phase (frameMatrix h (fun q => (F q).toFun) z₀.2 z).det = phase r := by
    have h2 : ContinuousAt (fun z : ℝ × M =>
        (frameMatrix h (fun q => (F q).toFun) z₀.2 z).det.re * r) z₀ :=
      (Complex.continuous_re.continuousAt.comp (hdet.continuousAt.comp
        (continuousAt_frameMatrix h hz₀ fun v _ => hF.continuousAt))).mul continuousAt_const
    have h3 : 0 < (frameMatrix h (fun q => (F q).toFun) z₀.2 z₀).det.re * r := by
      rw [hd, Complex.ofReal_re]
      exact mul_self_pos.2 hr
    filter_upwards [eventually_mem_chartBase hz₀, h2.eventually (lt_mem_nhds h3)] with z hz hpos
    obtain ⟨s, -, hs⟩ := det_frameMatrix_ne_zero (F := F) hz
    rw [hs, Complex.ofReal_re] at hpos
    rw [hs]
    exact phase_ofReal_eq hpos
  have hne : (frameMatrix h B z₀.2 z₀).det ≠ 0 := by
    rw [← hmul z₀ hz₀, hd]
    exact mul_ne_zero (hN z₀) (Complex.ofReal_ne_zero.2 hr)
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞
      (fun z : ℝ × M => (frameMatrix h B z₀.2 z).det) z₀ :=
    hdet'.contMDiff.contMDiffAt.comp z₀ (contMDiffAt_frameMatrix h hB hz₀)
  have h3 : ContDiffAt ℝ ∞ (fun d => phase d * phase r) (frameMatrix h B z₀.2 z₀).det :=
    (contDiffAt_phase hne).mul contDiffAt_const
  refine (h3.contMDiffAt.comp z₀ h2).congr_of_eventuallyEq ?_
  filter_upwards [eventually_mem_chartBase hz₀, h1] with z hz h4
  have h5 : phase r * phase r = 1 := by
    rw [← phase_mul, ← Complex.ofReal_mul]
    exact phase_ofReal_of_pos (mul_self_pos.2 hr)
  rw [Function.comp_apply, ← hmul z hz, phase_mul, h4, mul_assoc, h5, mul_one]

/-- The turned family of a smooth family is smooth. -/
theorem contMDiff_turned {F : ℝ → P1Lift o k}
    {B : ℝ → (x : M) → (Fin k → ℝ) × TangentSpace I x →ₗ[ℝ] (Fin 3 → ℂ)}
    (hF : Continuous (total fun q => (F q).toFun))
    (hB : ContMDiff (lineModel I k) 𝓘(ℝ, Fin 3 → ℂ) ∞ (total B)) (hN : IsRegular F B) :
    ContMDiff (lineModel I k) 𝓘(ℝ, Fin 3 → ℂ) ∞ (total (turned F B)) := by
  have hpr : ContMDiff (lineModel I k) (𝓘(ℝ, ℝ).prod I) ∞
      fun q : ℝ × (Fin k → ℝ) × TangentBundle I M => (q.1, q.2.2.proj) :=
    contMDiff_fst.prodMk ((Bundle.contMDiff_proj (TangentSpace I (M := M))).comp
      (contMDiff_snd.comp contMDiff_snd))
  refine contMDiff_pi_space.2 fun i => ?_
  have h1 := contMDiff_pi_space.1 hB i
  by_cases hi : i = 0
  · subst hi
    refine ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
      (((contMDiff_phase hF hB hN).comp hpr).prodMk_space h1)).congr fun q => ?_
    simp [total, turned, turn]
  · refine h1.congr fun q => ?_
    simp [total, turned, turn, hi]

/-- **Smoothing of the end of a homotopy.**  The end of a homotopy of families of p₁-structures can
be made smooth without a change of the homotopy on a closed set, when on this set the end has the
values of a family which is smooth around it; the new end is this family near the closed set. -/
theorem exists_smoothing [T2Space M] [SigmaCompactSpace M] {K : unitInterval × ℝ → P1Lift o k}
    (hK : Continuous (total fun s => (K s).toFun)) {S W : Set (ℝ × M)} (hS : IsClosed S)
    (hW : IsOpen W) (hSW : S ⊆ W)
    {C : ℝ → (x : M) → (Fin k → ℝ) × TangentSpace I x →ₗ[ℝ] (Fin 3 → ℂ)}
    (hC : ∀ q : ℝ × (Fin k → ℝ) × TangentBundle I M, (q.1, q.2.2.proj) ∈ W →
      ContMDiffAt (lineModel I k) 𝓘(ℝ, Fin 3 → ℂ) ∞ (total C) q)
    (hdet : ∀ (h : k + finrank ℝ E = 3), ∀ z ∈ W,
      ∀ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I z.2),
        ∃ r : ℝ, frameDet h (C z.1 z.2) b = r)
    (hCK : ∀ z ∈ S, C z.1 z.2 = (K (1, z.1)).toFun z.2) :
    ∃ K' : unitInterval × ℝ → P1Lift o k, Continuous (total fun s => (K' s).toFun) ∧
      (∀ t, K' (0, t) = K (0, t)) ∧
      ContMDiff (lineModel I k) 𝓘(ℝ, Fin 3 → ℂ) ∞ (total fun t => (K' (1, t)).toFun) ∧
      (∀ s, ∀ z ∈ S, (K' (s, z.1)).toFun z.2 = (K (s, z.1)).toFun z.2) ∧
      ∃ V : Set (ℝ × M), IsOpen V ∧ S ⊆ V ∧ ∀ z ∈ V, (K' (1, z.1)).toFun z.2 = C z.1 z.2 := by
  obtain ⟨ε, hε, hpos⟩ := exists_forall_det_re_pos
  let F : ℝ → P1Lift o k := fun t => K (1, t)
  have hF : Continuous (total fun t => (F t).toFun) :=
    hK.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  -- the given values are near to the end around the closed set
  let U : Set (ℝ × M) := interior {z | z ∈ W ∧ IsNear ε ((F z.1).toFun z.2) (C z.1 z.2)}
  have hSU : S ⊆ U := fun z hz => mem_interior_iff_mem_nhds.2 ((hW.eventually_mem (hSW hz)).and
    (eventually_isNear hF (fun v hv => (hC (z.1, v) (by rw [hv]; exact hSW hz)).continuousAt)
      (hCK z hz) hε))
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨V, hVo, hSV, hVU⟩ := normal_exists_closure_subset hS isOpen_interior hSU
  have hU : ∀ z ∈ U, z ∈ W ∧ IsNear ε ((F z.1).toFun z.2) (C z.1 z.2) := fun z hz => by
    have h1 := interior_subset hz
    exact h1
  obtain ⟨B, hB, hBC, hBn⟩ := exists_smooth_isNear hF isClosed_closure isOpen_interior hVU
    (fun q hq => hC q (hU _ hq).1) (fun z hz => (hU z hz).2) hε
  -- the matrices from the end to the smooth family
  have hN : Continuous (ratio F B) := continuous_iff_continuousAt.2 fun z =>
    continuousAt_ratio hF fun v _ => hB.continuous.continuousAt
  have hNn : ∀ z i j, ‖ratio F B z i j - (1 : Matrix (Fin 3) (Fin 3) ℂ) i j‖ < ε := fun z => by
    obtain ⟨N, h1, h2⟩ := hBn z
    rwa [ratio_eq h2]
  let N : (unitInterval × ℝ) × M → Matrix (Fin 3) (Fin 3) ℂ := fun z =>
    (1 - (z.1.1 : ℝ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) + (z.1.1 : ℝ) • ratio F B (z.1.2, z.2)
  let B' : unitInterval × ℝ → (x : M) → (Fin k → ℝ) × TangentSpace I x →ₗ[ℝ] (Fin 3 → ℂ) :=
    fun s x => ((N (s, x)).mulVecLin.restrictScalars ℝ) ∘ₗ (K s).toFun x
  have hNB : ∀ z, ratio K B' z = N z := fun z => ratio_eq fun v => rfl
  have hNpos : ∀ z, 0 < (N z).det.re := fun z => hpos _ fun i j => by
    have h1 := convex_ball ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j) ε (Metric.mem_ball_self hε)
      (mem_ball_iff_norm.2 (hNn (z.1.2, z.2) i j)) (sub_nonneg.2 z.1.1.2.2) z.1.1.2.1
      (sub_add_cancel 1 (z.1.1 : ℝ))
    exact mem_ball_iff_norm.1 h1
  have hreg : IsRegular K B' := fun z h => by
    have h1 := hNpos z
    rw [← hNB z, h, Complex.zero_re] at h1
    exact lt_irrefl _ h1
  have hregF : IsRegular F B := fun z h => by
    have h1 := hpos _ (hNn z)
    rw [h, Complex.zero_re] at h1
    exact lt_irrefl _ h1
  have hB' : Continuous (total B') := by
    have h1 : Continuous N := by
      have h2 : Continuous fun z : (unitInterval × ℝ) × M => (z.1.1 : ℝ) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
      have h3 : Continuous fun z : (unitInterval × ℝ) × M => ratio F B (z.1.2, z.2) :=
        hN.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
      exact ((continuous_const.sub h2).smul continuous_const).add (h2.smul h3)
    have h4 : Continuous fun q : (unitInterval × ℝ) × (Fin k → ℝ) × TangentBundle I M =>
        N (q.1, q.2.2.proj) := h1.comp (continuous_fst.prodMk
      ((FiberBundle.continuous_proj E (TangentSpace I)).comp (continuous_snd.comp continuous_snd)))
    exact h4.matrix_mulVec hK
  have hB0 : ∀ t x, B' (0, t) x = (K (0, t)).toFun x := fun t x => by
    have h1 : N ((0, t), x) = 1 := by simp [N]
    refine LinearMap.ext fun v => ?_
    show (N ((0, t), x)).mulVec _ = _
    rw [h1, Matrix.one_mulVec]
  have hB1 : ∀ t x, B' (1, t) x = B t x := fun t x => by
    have h1 : N ((1, t), x) = ratio F B (t, x) := by simp [N]
    refine LinearMap.ext fun v => ?_
    show (N ((1, t), x)).mulVec _ = _
    rw [h1]
    exact (ratio_mulVec (F := F) (B := B) (t, x) v).symm
  refine ⟨ofRegular hK hB' hreg, continuous_turned hK hB' hreg, fun t => ext_toFun ?_, ?_, ?_,
    V, hVo, hSV, fun z hz => ?_⟩
  · funext x
    exact turned_eq_of_eq (F := K) (B := B') (q := (0, t)) (hB0 t x)
  · have h1 : ∀ t x, turned K B' (1, t) x = turned F B t x := fun t x => by
      have h2 : ratio K B' ((1, t), x) = ratio F B (t, x) := by
        rw [hNB]
        simp [N]
      rw [turned, turned, h2, hB1]
    exact (contMDiff_turned hF hB hregF).congr fun q => LinearMap.congr_fun (h1 q.1 q.2.2.proj) _
  · intro s z hz
    refine turned_eq_of_eq (F := K) (B := B') (q := (s, z.1)) (x := z.2) ?_
    have h1 : N ((s, z.1), z.2) = 1 := by
      have h2 : ratio F B (z.1, z.2) = 1 :=
        ratio_eq_one ((hBC z (subset_closure (hSV hz))).trans (hCK z hz))
      simp only [N, h2]
      rw [← add_smul, sub_add_cancel, one_smul]
    refine LinearMap.ext fun v => ?_
    show (N ((s, z.1), z.2)).mulVec _ = _
    rw [h1, Matrix.one_mulVec]
  · have h := (F z.1).add_finrank
    obtain ⟨b, -⟩ := exists_basis_chartFrame (I := I) (mem_chartBase z.2)
    have h1 : B z.1 z.2 = C z.1 z.2 := hBC z (subset_closure hz)
    obtain ⟨r, hr, -, hd⟩ := (F z.1).det_sign z.2 b
    obtain ⟨s, hs⟩ := hdet h z (hU z (hVU (subset_closure hz))).1 b
    have h2 : (ratio F B z).det = ((s / r : ℝ) : ℂ) := by
      have h3 := frameDet_eq_mul h (ratio_mulVec (F := F) (B := B) z) b
      rw [h1, hs, frameDet, hd] at h3
      rw [Complex.ofReal_div, h3, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 hr)]
    have h3 : 0 < s / r := by
      have h4 := hpos _ (hNn z)
      rwa [h2, Complex.ofReal_re] at h4
    have h4 : ratio K B' ((1, z.1), z.2) = ratio F B z := by
      rw [hNB]
      simp [N]
    exact (turned_eq (F := K) (B := B') (q := (1, z.1)) (x := z.2) h3
      (by rw [h4, h2])).trans ((hB1 z.1 z.2).trans h1)

/-- **Smoothing of a family of p₁-structures.**  A continuous family is homotopic to a smooth one,
by a homotopy that is constant on a closed set near which the family is smooth. -/
theorem exists_smooth_family [T2Space M] [SigmaCompactSpace M] {F : ℝ → P1Lift o k}
    (hF : Continuous (total fun t => (F t).toFun)) {S U : Set (ℝ × M)} (hS : IsClosed S)
    (hU : IsOpen U) (hSU : S ⊆ U)
    (hFU : ∀ q : ℝ × (Fin k → ℝ) × TangentBundle I M, (q.1, q.2.2.proj) ∈ U →
      ContMDiffAt (lineModel I k) 𝓘(ℝ, Fin 3 → ℂ) ∞ (total fun t => (F t).toFun) q) :
    ∃ K : unitInterval × ℝ → P1Lift o k, Continuous (total fun s => (K s).toFun) ∧
      (∀ t, K (0, t) = F t) ∧
      ContMDiff (lineModel I k) 𝓘(ℝ, Fin 3 → ℂ) ∞ (total fun t => (K (1, t)).toFun) ∧
      ∀ s, ∀ z ∈ S, (K (s, z.1)).toFun z.2 = (F z.1).toFun z.2 := by
  obtain ⟨K, hK, hK0, hK1, hKS, -⟩ := exists_smoothing (K := fun s => F s.2)
    (hF.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)) hS hU hSU hFU
    (fun h z _ b => by
      obtain ⟨r, -, -, hd⟩ := (F z.1).det_sign z.2 b
      exact ⟨r, hd⟩) fun _ _ => rfl
  exact ⟨K, hK, hK0, hK1, hKS⟩

/-- **Every p₁-structure is the beginning of a path to a smooth one**, in all dimensions. -/
theorem exists_path_smooth [T2Space M] [SigmaCompactSpace M] (α : P1Lift o k) :
    ∃ K : unitInterval → P1Lift o k,
      (Continuous fun q : unitInterval × (Fin k → ℝ) × TangentBundle I M =>
        (K q.1).toFun q.2.2.proj (q.2.1, q.2.2.2)) ∧ K 0 = α ∧
      ContMDiff (𝓘(ℝ, Fin k → ℝ).prod I.tangent) 𝓘(ℝ, Fin 3 → ℂ) ∞
        fun q : (Fin k → ℝ) × TangentBundle I M => (K 1).toFun q.2.proj (q.1, q.2.2) := by
  obtain ⟨K, hK, hK0, hK1, -⟩ := exists_smooth_family (F := fun _ => α)
    (α.continuous_toFun.comp continuous_snd) isClosed_empty isOpen_empty Subset.rfl
    fun q hq => hq.elim
  refine ⟨fun s => K (s, 0),
    hK.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd), hK0 0, ?_⟩
  have h1 : ContMDiff (𝓘(ℝ, Fin k → ℝ).prod I.tangent) (lineModel I k) ∞
      fun q : (Fin k → ℝ) × TangentBundle I M => ((0 : ℝ), q) := contMDiff_const.prodMk contMDiff_id
  exact hK1.comp h1

omit [FiniteDimensional ℝ E] in
/-- A p₁-structure of a three-manifold is smooth as a family of linear maps when it is smooth on
the tangent bundle. -/
theorem contMDiffAt_total_iff {B : ℝ → (x : M) → (Fin 0 → ℝ) × TangentSpace I x →ₗ[ℝ] (Fin 3 → ℂ)}
    (q : ℝ × TangentBundle I M) :
    ContMDiffAt (lineModel I 0) 𝓘(ℝ, Fin 3 → ℂ) ∞ (total B) (q.1, 0, q.2) ↔
      ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, Fin 3 → ℂ) ∞
        (fun q : ℝ × TangentBundle I M => B q.1 q.2.proj (0, q.2.2)) q := by
  constructor
  · intro h
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) (lineModel I 0) ∞
        (fun q : ℝ × TangentBundle I M => (q.1, (0 : Fin 0 → ℝ), q.2)) q :=
      contMDiffAt_fst.prodMk (contMDiffAt_const.prodMk contMDiffAt_snd)
    exact h.comp q h1
  · intro h
    have h1 : ContMDiffAt (lineModel I 0) (𝓘(ℝ, ℝ).prod I.tangent) ∞
        (fun q : ℝ × (Fin 0 → ℝ) × TangentBundle I M => (q.1, q.2.2)) (q.1, 0, q.2) :=
      contMDiffAt_fst.prodMk (contMDiffAt_snd.comp _ contMDiffAt_snd)
    refine (ContMDiffAt.comp (q.1, 0, q.2) h h1).congr_of_eventuallyEq (.of_forall fun p => ?_)
    simp only [total, Function.comp_apply, Subsingleton.elim p.2.1 0]

omit [FiniteDimensional ℝ E] in
/-- A linear family that does not depend on the parameter is smooth when it is smooth on the tangent
bundle. -/
theorem contMDiffAt_total_const_iff
    {B : (x : M) → (Fin 0 → ℝ) × TangentSpace I x →ₗ[ℝ] (Fin 3 → ℂ)}
    (q : ℝ × (Fin 0 → ℝ) × TangentBundle I M) :
    ContMDiffAt (lineModel I 0) 𝓘(ℝ, Fin 3 → ℂ) ∞ (total fun _ => B) q ↔
      ContMDiffAt I.tangent 𝓘(ℝ, Fin 3 → ℂ) ∞
        (fun v : TangentBundle I M => B v.proj (0, v.2)) q.2.2 := by
  obtain ⟨t, a, v⟩ := q
  obtain rfl : a = 0 := Subsingleton.elim a 0
  refine (contMDiffAt_total_iff (t, v)).trans ⟨fun h => ?_, fun h => h.comp (t, v) contMDiffAt_snd⟩
  have h1 : ContMDiffAt I.tangent (𝓘(ℝ, ℝ).prod I.tangent) ∞
      (fun v : TangentBundle I M => (t, v)) v := contMDiffAt_const.prodMk contMDiffAt_id
  exact h.comp v h1

/-- **Every p₁-structure is homotopic to a smooth one.**  The structure is not changed on a closed
set that contains the boundary and near which it is smooth. -/
theorem exists_homotopic_smooth [T2Space M] [SigmaCompactSpace M] (α : P1Lift o 0)
    {S U : Set M} (hS : IsClosed S) (hU : IsOpen U) (hSU : S ⊆ U) (hb : I.boundary M ⊆ S)
    (hα : ∀ q : TangentBundle I M, q.proj ∈ U → ContMDiffAt I.tangent 𝓘(ℝ, Fin 3 → ℂ) ∞
      (fun q : TangentBundle I M => α.toFun q.proj (0, q.2)) q) :
    ∃ β : P1Lift o 0, α.Homotopic β ∧
      (ContMDiff I.tangent 𝓘(ℝ, Fin 3 → ℂ) ∞
        fun q : TangentBundle I M => β.toFun q.proj (0, q.2)) ∧
      ∀ x ∈ S, β.toFun x = α.toFun x := by
  obtain ⟨K, hK, hK0, hK1, hKS⟩ := exists_smooth_family (F := fun _ => α)
    (α.continuous_toFun.comp continuous_snd) (hS.preimage continuous_snd)
    (hU.preimage continuous_snd) (preimage_mono hSU)
    fun q hq => (contMDiffAt_total_const_iff q).2 (hα q.2.2 hq)
  refine ⟨K (1, 0), ⟨fun s => K (s, 0), hK0 0, rfl, ?_, fun s x hx => hKS s (0, x) (hb hx)⟩, ?_,
    fun x hx => hKS 1 (0, x) hx⟩
  · exact hK.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  · intro v
    have h1 := (contMDiffAt_total_iff (B := fun t => (K (1, t)).toFun) (0, v)).1 (hK1 _)
    have h2 : ContMDiffAt I.tangent (𝓘(ℝ, ℝ).prod I.tangent) ∞
        (fun v : TangentBundle I M => ((0 : ℝ), v)) v := contMDiffAt_const.prodMk contMDiffAt_id
    exact h1.comp v h2

/-- **Smoothing of a homotopy.**  Homotopic smooth p₁-structures are joined by a smooth family of
p₁-structures that is constant near its ends. -/
theorem exists_smooth_path [T2Space M] [SigmaCompactSpace M] {α β : P1Lift o 0}
    (h : α.Homotopic β)
    (hα : ContMDiff I.tangent 𝓘(ℝ, Fin 3 → ℂ) ∞
      fun q : TangentBundle I M => α.toFun q.proj (0, q.2))
    (hβ : ContMDiff I.tangent 𝓘(ℝ, Fin 3 → ℂ) ∞
      fun q : TangentBundle I M => β.toFun q.proj (0, q.2)) :
    ∃ G : ℝ → P1Lift o 0,
      (ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, Fin 3 → ℂ) ∞
        fun q : ℝ × TangentBundle I M => (G q.1).toFun q.2.proj (0, q.2.2)) ∧
      (∀ t ≤ 1 / 3, G t = α) ∧ ∀ t, 2 / 3 ≤ t → G t = β := by
  obtain ⟨K₀, hK₀, hK₁, hK, -⟩ := h
  let F : ℝ → P1Lift o 0 := fun t => K₀ (projIcc 0 1 zero_le_one (6 * t - 5 / 2))
  have hF : Continuous (total fun t => (F t).toFun) :=
    hK.comp (((continuous_projIcc (h := zero_le_one' ℝ)).comp (by fun_prop)).prodMk continuous_snd)
  have hF0 : ∀ t ≤ 5 / 12, F t = α := fun t ht => by
    simp only [F]
    rw [projIcc_of_le_left zero_le_one (by linarith)]
    exact hK₀
  have hF1 : ∀ t, 7 / 12 ≤ t → F t = β := fun t ht => by
    simp only [F]
    rw [projIcc_of_right_le zero_le_one (by linarith)]
    exact hK₁
  obtain ⟨K, -, -, hK1, hKS⟩ := exists_smooth_family hF
    (S := Prod.fst ⁻¹' (Iic (1 / 3) ∪ Ici (2 / 3)))
    (U := Prod.fst ⁻¹' (Iio (5 / 12) ∪ Ioi (7 / 12)))
    ((isClosed_Iic.union isClosed_Ici).preimage continuous_fst)
    ((isOpen_Iio.union isOpen_Ioi).preimage continuous_fst)
    (preimage_mono (union_subset_union (Iic_subset_Iio.2 (by norm_num))
      (Ici_subset_Ioi.2 (by norm_num)))) (fun q hq => by
      rcases hq with ht | ht
      · refine ((contMDiffAt_total_const_iff q).2 (hα q.2.2)).congr_of_eventuallyEq ?_
        filter_upwards [continuousAt_fst.eventually (isOpen_Iio.mem_nhds ht)] with p hp
        simp only [total, hF0 p.1 hp.le]
      · refine ((contMDiffAt_total_const_iff q).2 (hβ q.2.2)).congr_of_eventuallyEq ?_
        filter_upwards [continuousAt_fst.eventually (isOpen_Ioi.mem_nhds ht)] with p hp
        simp only [total, hF1 p.1 hp.le])
  refine ⟨fun t => K (1, t), fun q =>
      (contMDiffAt_total_iff (B := fun t => (K (1, t)).toFun) q).1 (hK1 _),
    fun t ht => ext_toFun (funext fun x => ?_), fun t ht => ext_toFun (funext fun x => ?_)⟩
  · rw [hKS 1 (t, x) (Or.inl ht), hF0 t (ht.trans (by norm_num))]
  · rw [hKS 1 (t, x) (Or.inr ht), hF1 t (le_trans (by norm_num) ht)]

/-- **Smoothing of the end of a path.**  The end of a path of p₁-structures of a three-manifold can
be made smooth without a change of the path on a closed set, when on this set the end has the values
of a linear family which is smooth and has real determinants around it. -/
theorem exists_path_smooth_end [T2Space M] [SigmaCompactSpace M]
    {K : unitInterval → P1Lift o 0} (hK : Continuous (total fun s => (K s).toFun))
    {S W : Set M} (hS : IsClosed S) (hW : IsOpen W) (hSW : S ⊆ W)
    {C : (x : M) → (Fin 0 → ℝ) × TangentSpace I x →ₗ[ℝ] (Fin 3 → ℂ)}
    (hC : ∀ v : TangentBundle I M, v.proj ∈ W → ContMDiffAt I.tangent 𝓘(ℝ, Fin 3 → ℂ) ∞
      (fun v : TangentBundle I M => C v.proj (0, v.2)) v)
    (hdet : ∀ (h : 0 + finrank ℝ E = 3), ∀ x ∈ W,
      ∀ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x), ∃ r : ℝ, frameDet h (C x) b = r)
    (hCK : ∀ x ∈ S, C x = (K 1).toFun x) :
    ∃ K' : unitInterval → P1Lift o 0, Continuous (total fun s => (K' s).toFun) ∧
      K' 0 = K 0 ∧
      (ContMDiff I.tangent 𝓘(ℝ, Fin 3 → ℂ) ∞
        fun v : TangentBundle I M => (K' 1).toFun v.proj (0, v.2)) ∧
      (∀ s, ∀ x ∈ S, (K' s).toFun x = (K s).toFun x) ∧
      ∃ V : Set M, IsOpen V ∧ S ⊆ V ∧ ∀ x ∈ V, (K' 1).toFun x = C x := by
  obtain ⟨K', hK', hK0, hK1, hKS, V, hV, hSV, hKV⟩ := exists_smoothing (K := fun s => K s.1)
    (hK.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    (hS.preimage continuous_snd) (hW.preimage continuous_snd) (preimage_mono hSW)
    (C := fun _ => C) (fun q hq => (contMDiffAt_total_const_iff q).2 (hC q.2.2 hq))
    (fun h z hz b => hdet h z.2 hz b) fun z hz => hCK z.2 hz
  have hc : Continuous fun x : M => ((0 : ℝ), x) := continuous_const.prodMk continuous_id
  refine ⟨fun s => K' (s, 0), ?_, hK0 0, fun v => ?_, fun s x hx => hKS s (0, x) hx,
    (fun x : M => ((0 : ℝ), x)) ⁻¹' V, hV.preimage hc, fun x hx => hSV (a := (0, x)) hx,
    fun x hx => hKV (0, x) hx⟩
  · exact hK'.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  · have h1 := (contMDiffAt_total_iff (B := fun t => (K' (1, t)).toFun) (0, v)).1 (hK1 _)
    have h2 : ContMDiffAt I.tangent (𝓘(ℝ, ℝ).prod I.tangent) ∞
        (fun v : TangentBundle I M => ((0 : ℝ), v)) v := contMDiffAt_const.prodMk contMDiffAt_id
    exact h1.comp v h2

end Manifold.P1Lift.Smoothing
