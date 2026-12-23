/-
Tubular bands: a closed curve with a nowhere-tangent field in a normed space thickens to an
embedded annulus.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Fintype.Lattice

/-!
# Tubular bands around closed curves

Let `c i : ℝ → F` (`i : Fin n`) be `T`-periodic curves of class `C¹` in a real normed space,
jointly injective modulo the period, and let `v i` be `T`-periodic fields of class `C¹` along
them, such that the velocity of `c i` and the vector `v i t` are linearly independent at every
parameter. The band maps `(t, u) ↦ c i t + u • v i t` are then embeddings of annuli for small
`u`: there is `ε > 0` such that

* two parameters `(i, s, u)`, `(j, t, w)` with `|u|, |w| ≤ ε` have the same image only if
  `i = j`, `u = w` and `s - t` is a multiple of the period
  (`NormalBand.exists_pos_forall_eq`);
* the two partial derivatives of each band map are linearly independent where `|u| ≤ ε`
  (`NormalBand.exists_pos_forall_linearIndependent`).

Both are collected in `NormalBand.exists_pos_band`. This is the statement that a link with a
normal vector field has a tubular band; no completeness or finite dimension of `F` is needed.
For a family of such curves and fields depending on a parameter in `[0, 1]`, one `ε` serves all
members of the family (`NormalBand.exists_pos_band_family`).
-/

open Set Filter Topology

namespace NormalBand

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map with an injective strict derivative at a point of a finite-dimensional space is
injective on a neighbourhood of that point. -/
theorem exists_nhds_injOn_of_hasStrictFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasStrictFDerivAt f f' x) (hinj : Function.Injective f') :
    ∃ U ∈ 𝓝 x, Set.InjOn f U := by
  obtain ⟨K, hK0, hK⟩ := (f' : E →ₗ[ℝ] F).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hinj)
  have hc : (0 : NNReal) < K⁻¹ / 2 := by positivity
  obtain ⟨U, hU, hUf⟩ := hf.approximates_deriv_on_nhds (Or.inr hc)
  refine ⟨U, hU, fun a ha b hb hab => ?_⟩
  have h1 : ‖f a - f b - f' (a - b)‖ ≤ (K⁻¹ / 2 : NNReal) * ‖a - b‖ := hUf a ha b hb
  have h2 : ‖a - b‖ ≤ K * ‖f' (a - b)‖ := by
    have := hK.le_mul_dist a b
    simpa [dist_eq_norm, ← map_sub] using this
  rw [hab, sub_self, zero_sub, norm_neg] at h1
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK0
  have h3 : ‖a - b‖ ≤ K * ((K⁻¹ / 2 : NNReal) * ‖a - b‖) :=
    h2.trans (mul_le_mul_of_nonneg_left h1 hKpos.le)
  have h4 : (K : ℝ) * ((K⁻¹ / 2 : NNReal) * ‖a - b‖) = ‖a - b‖ / 2 := by
    push_cast
    field_simp
  rw [h4] at h3
  have h5 : ‖a - b‖ = 0 := by
    have := norm_nonneg (a - b)
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 h5)

/-- A compactness principle. On a compact set `K` with a continuous level function `h`, let `S`
be a closed set of pairs and `R` an open set of pairs. If every pair of `S` at level `≤ 0` lies
in `R`, then so does every pair of `S` at level `≤ ε`, for some `ε > 0`. -/
theorem exists_pos_forall_mem_of_isCompact {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    (hK : IsCompact K) {h : Y → ℝ} (hh : Continuous h) {S R : Set (Y × Y)}
    (hS : IsClosed S) (hR : IsOpen R)
    (h0 : ∀ p ∈ K, ∀ q ∈ K, (p, q) ∈ S → h p ≤ 0 → h q ≤ 0 → (p, q) ∈ R) :
    ∃ ε > 0, ∀ p ∈ K, ∀ q ∈ K, (p, q) ∈ S → h p ≤ ε → h q ≤ ε → (p, q) ∈ R := by
  set C : Set (Y × Y) := (K ×ˢ K) ∩ (S ∩ Rᶜ) with hC
  have hCc : IsCompact C := (hK.prod hK).inter_right (hS.inter hR.isClosed_compl)
  set g : Y × Y → ℝ := fun z => max (h z.1) (h z.2) with hg
  have hgc : Continuous g := (hh.comp continuous_fst).max (hh.comp continuous_snd)
  rcases C.eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, one_pos, fun p hp q hq hpq _ _ => ?_⟩
    by_contra hR'
    have : (p, q) ∈ C := ⟨⟨hp, hq⟩, hpq, hR'⟩
    rw [hempty] at this
    exact this
  · obtain ⟨z, hz, hzmin⟩ := hCc.exists_isMinOn hne hgc.continuousOn
    have hzpos : 0 < g z := by
      by_contra hle
      have hle' : g z ≤ 0 := not_lt.1 hle
      have h1 : h z.1 ≤ 0 := (le_max_left _ _).trans hle'
      have h2 : h z.2 ≤ 0 := (le_max_right _ _).trans hle'
      exact hz.2.2 (h0 z.1 hz.1.1 z.2 hz.1.2 hz.2.1 h1 h2)
    refine ⟨g z / 2, by positivity, fun p hp q hq hpq h1 h2 => ?_⟩
    by_contra hR'
    have hmem : (p, q) ∈ C := ⟨⟨hp, hq⟩, hpq, hR'⟩
    have h3 : g z ≤ g (p, q) := hzmin hmem
    have h4 : g (p, q) ≤ g z / 2 := max_le h1 h2
    linarith

/-- A finite family of positive reals has a positive lower bound. -/
theorem exists_pos_forall_le {ι : Type*} [Finite ι] (ε : ι → ℝ) (h : ∀ i, 0 < ε i) :
    ∃ δ > 0, ∀ i, δ ≤ ε i := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min ε
    exact ⟨ε i₀, h i₀, hi₀⟩

/-- The derivative of a periodic function is periodic. -/
theorem periodic_deriv {c : ℝ → F} {T : ℝ} (hc : Function.Periodic c T) :
    Function.Periodic (deriv c) T := by
  intro t
  have h := deriv_comp_add_const c T t
  have h2 : (fun x => c (x + T)) = c := funext hc
  rw [h2] at h
  exact h.symm

/-- A periodic function takes the same value at `t` and at the reduction of `t` modulo the
period into `[0, T)`. -/
theorem periodic_toIcoMod {α : Type*} {c : ℝ → α} {T : ℝ} (hc : Function.Periodic c T)
    (hT : 0 < T) (t : ℝ) : c (toIcoMod hT 0 t) = c t := by
  have h := toIcoMod_add_toIcoDiv_zsmul hT 0 t
  have h2 := (hc.zsmul (toIcoDiv hT 0 t)) (toIcoMod hT 0 t)
  rw [h] at h2
  exact h2.symm

/-- The band map of a curve `c` with a field `v`: the point of parameter `(t, u)` is
`c t + u • v t`. -/
def bandMap (c v : ℝ → F) (p : ℝ × ℝ) : F := c p.1 + p.2 • v p.1

/-- The derivative of the band map at `p`, as a continuous linear map: it sends `(a, b)` to
`a • (c' + u • v') + b • v`, with `c'`, `v'`, `v` taken at the first coordinate `t` of `p` and
`u` the second coordinate. -/
noncomputable def bandDeriv (c v : ℝ → F) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] F :=
  (ContinuousLinearMap.toSpanSingleton ℝ (deriv c p.1)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (p.2 • (ContinuousLinearMap.toSpanSingleton ℝ (deriv v p.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (v p.1))

/-- The value of the derivative of the band map. -/
theorem bandDeriv_apply (c v : ℝ → F) (p q : ℝ × ℝ) :
    bandDeriv c v p q = q.1 • (deriv c p.1 + p.2 • deriv v p.1) + q.2 • v p.1 := by
  simp only [bandDeriv, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_snd', smul_add, smul_smul, mul_comm]
  abel

/-- The band map of a `C¹` curve with a `C¹` field is strictly differentiable, with derivative
`bandDeriv`. -/
theorem hasStrictFDerivAt_bandMap {c v : ℝ → F} (hc : ContDiff ℝ 1 c) (hv : ContDiff ℝ 1 v)
    (p : ℝ × ℝ) : HasStrictFDerivAt (bandMap c v) (bandDeriv c v p) p := by
  have h1 : HasStrictFDerivAt (fun q : ℝ × ℝ => c q.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv c p.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    ((hc.contDiffAt.hasStrictDerivAt one_ne_zero).hasStrictFDerivAt).comp p hasStrictFDerivAt_fst
  have h2 : HasStrictFDerivAt (fun q : ℝ × ℝ => v q.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv v p.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    ((hv.contDiffAt.hasStrictDerivAt one_ne_zero).hasStrictFDerivAt).comp p hasStrictFDerivAt_fst
  have h3 : HasStrictFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasStrictFDerivAt_snd
  exact h1.add (h3.smul h2)

/-- The derivative of the band map is injective where the two partial derivatives are linearly
independent. -/
theorem bandDeriv_injective {c v : ℝ → F} {p : ℝ × ℝ}
    (h : LinearIndependent ℝ ![deriv c p.1 + p.2 • deriv v p.1, v p.1]) :
    Function.Injective (bandDeriv c v p) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  rw [bandDeriv_apply] at hq
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h q.1 q.2 hq
  exact Prod.ext h1 h2

/-- The band map of a continuous curve with a continuous field is continuous. -/
theorem continuous_bandMap {c v : ℝ → F} (hc : Continuous c) (hv : Continuous v) :
    Continuous (bandMap c v) :=
  (hc.comp continuous_fst).add (continuous_snd.smul (hv.comp continuous_fst))

/-- Local injectivity of the band map at a point of the curve where the velocity and the field
are linearly independent. -/
theorem exists_isOpen_injOn_bandMap {c v : ℝ → F} (hc : ContDiff ℝ 1 c) (hv : ContDiff ℝ 1 v)
    {t : ℝ} (hind : LinearIndependent ℝ ![deriv c t, v t]) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (t, (0 : ℝ)) ∈ U ∧ InjOn (bandMap c v) U := by
  have hinj : Function.Injective (bandDeriv c v (t, 0)) := by
    apply bandDeriv_injective
    simpa using hind
  obtain ⟨U₀, hU₀, hU₀inj⟩ :=
    exists_nhds_injOn_of_hasStrictFDerivAt (hasStrictFDerivAt_bandMap hc hv (t, 0)) hinj
  obtain ⟨U, hUU₀, hUo, hU⟩ := mem_nhds_iff.1 hU₀
  exact ⟨U, hUo, hU, hU₀inj.mono hUU₀⟩

/-- Immersion, one component: for a periodic `C¹` curve with a periodic `C¹` field that is
nowhere tangent, the two partial derivatives `c' + u • v'` and `v` of the band map are linearly
independent at all parameters with `|u| ≤ ε`, for some `ε > 0`. -/
theorem exists_pos_forall_linearIndependent_single {c v : ℝ → F} {T : ℝ} (hT : 0 < T)
    (hc : ContDiff ℝ 1 c) (hv : ContDiff ℝ 1 v)
    (hcT : Function.Periodic c T) (hvT : Function.Periodic v T)
    (hind : ∀ t, LinearIndependent ℝ ![deriv c t, v t]) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t u : ℝ, |u| ≤ ε →
      LinearIndependent ℝ ![deriv c t + u • deriv v t, v t] := by
  set G : ℝ × ℝ → (Fin 2 → F) := fun p => ![deriv c p.1 + p.2 • deriv v p.1, v p.1] with hG
  have hGc : Continuous G := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact ((hc.continuous_deriv le_rfl).comp continuous_fst).add
        (continuous_snd.smul ((hv.continuous_deriv le_rfl).comp continuous_fst))
    · exact hv.continuous.comp continuous_fst
  have hO : IsOpen (G ⁻¹' {f | LinearIndependent ℝ f}) :=
    isOpen_setOfPred_linearIndependent.preimage hGc
  have hsub : Icc (0 : ℝ) T ×ˢ ({0} : Set ℝ) ⊆ G ⁻¹' {f | LinearIndependent ℝ f} := by
    rintro ⟨t, u⟩ ⟨-, hu⟩
    have hu0 : u = 0 := hu
    simp only [mem_preimage, mem_ofPred_eq, hG, hu0, zero_smul, add_zero]
    exact hind t
  obtain ⟨U, V, -, hVo, hU, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hO hsub
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hVo 0 (hV rfl)
  refine ⟨δ / 2, by positivity, fun t u hu => ?_⟩
  have hmem : (toIcoMod hT 0 t, u) ∈ U ×ˢ V := by
    refine ⟨hU ?_, hδV ?_⟩
    · have := toIcoMod_mem_Ico hT 0 t
      rw [zero_add] at this
      exact ⟨this.1, this.2.le⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      linarith
  have h := hUV hmem
  simp only [mem_preimage, mem_ofPred_eq, hG] at h
  rwa [periodic_toIcoMod (periodic_deriv hcT) hT, periodic_toIcoMod (periodic_deriv hvT) hT,
    periodic_toIcoMod hvT hT] at h

/-- Immersion: for a finite family of periodic `C¹` curves with periodic `C¹` fields that are
nowhere tangent, the two partial derivatives of each band map are linearly independent at all
parameters with `|u| ≤ ε`, for some `ε > 0`. -/
theorem exists_pos_forall_linearIndependent {n : ℕ} {c v : Fin n → ℝ → F} {T : ℝ} (hT : 0 < T)
    (hc : ∀ i, ContDiff ℝ 1 (c i)) (hv : ∀ i, ContDiff ℝ 1 (v i))
    (hcT : ∀ i, Function.Periodic (c i) T) (hvT : ∀ i, Function.Periodic (v i) T)
    (hind : ∀ i t, LinearIndependent ℝ ![deriv (c i) t, v i t]) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (i : Fin n) (t u : ℝ), |u| ≤ ε →
      LinearIndependent ℝ ![deriv (c i) t + u • deriv (v i) t, v i t] := by
  choose ε hε hεi using fun i =>
    exists_pos_forall_linearIndependent_single hT (hc i) (hv i) (hcT i) (hvT i) (hind i)
  obtain ⟨δ, hδ, hδi⟩ := exists_pos_forall_le ε hε
  exact ⟨δ, hδ, fun i t u hu => hεi i t u (hu.trans (hδi i))⟩

/-- Injectivity: the band maps of a finite family of periodic `C¹` curves, jointly injective
modulo the period, with periodic `C¹` fields that are nowhere tangent, are jointly injective
modulo the period at all parameters with `|u| ≤ ε`, for some `ε > 0`. -/
theorem exists_pos_forall_eq {n : ℕ} {c v : Fin n → ℝ → F} {T : ℝ} (hT : 0 < T)
    (hc : ∀ i, ContDiff ℝ 1 (c i)) (hv : ∀ i, ContDiff ℝ 1 (v i))
    (hcT : ∀ i, Function.Periodic (c i) T) (hvT : ∀ i, Function.Periodic (v i) T)
    (hinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, s - t = k * T)
    (hind : ∀ i t, LinearIndependent ℝ ![deriv (c i) t, v i t]) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (i j : Fin n) (s t u w : ℝ), |u| ≤ ε → |w| ≤ ε →
      c i s + u • v i s = c j t + w • v j t → i = j ∧ u = w ∧ ∃ k : ℤ, s - t = k * T := by
  -- the parameters of all components, the component being a discrete first coordinate
  set Ψ : Fin n × ℝ × ℝ → F := fun y => bandMap (c y.1) (v y.1) y.2 with hΨ
  have hΨc : Continuous Ψ :=
    continuous_prod_of_discrete_left.2 fun i =>
      continuous_bandMap (hc i).continuous (hv i).continuous
  set K : Set (Fin n × ℝ × ℝ) := univ ×ˢ (Icc 0 T ×ˢ Icc (-1) 1) with hKdef
  have hK : IsCompact K := isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  set h : Fin n × ℝ × ℝ → ℝ := fun y => |y.2.2| with hh
  have hhc : Continuous h := (continuous_snd.comp continuous_snd).abs
  set S : Set ((Fin n × ℝ × ℝ) × (Fin n × ℝ × ℝ)) := {z | Ψ z.1 = Ψ z.2} with hSdef
  have hS : IsClosed S := isClosed_eq (hΨc.comp continuous_fst) (hΨc.comp continuous_snd)
  -- the good pairs: same component, and after a shift by a period both parameters lie in an
  -- open set on which the band map is injective
  set R : Set ((Fin n × ℝ × ℝ) × (Fin n × ℝ × ℝ)) :=
    {z | z.1.1 = z.2.1 ∧ ∃ (k : ℤ) (U : Set (ℝ × ℝ)), IsOpen U ∧
      InjOn (bandMap (c z.1.1) (v z.1.1)) U ∧ z.1.2 ∈ U ∧ (z.2.2.1 + k * T, z.2.2.2) ∈ U}
    with hRdef
  have hR : IsOpen R := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hij, k, U, hUo, hUinj, h1, h2⟩
    set N : Set ((Fin n × ℝ × ℝ) × (Fin n × ℝ × ℝ)) :=
      {z' | z'.1.1 = z.1.1 ∧ z'.2.1 = z.1.1 ∧ z'.1.2 ∈ U ∧ (z'.2.2.1 + k * T, z'.2.2.2) ∈ U}
      with hN
    have hNo : IsOpen N := by
      have e1 : IsOpen {z' : (Fin n × ℝ × ℝ) × (Fin n × ℝ × ℝ) | z'.1.1 = z.1.1} :=
        (isOpen_discrete {z.1.1}).preimage (continuous_fst.comp continuous_fst)
      have e2 : IsOpen {z' : (Fin n × ℝ × ℝ) × (Fin n × ℝ × ℝ) | z'.2.1 = z.1.1} :=
        (isOpen_discrete {z.1.1}).preimage (continuous_fst.comp continuous_snd)
      have e3 : IsOpen {z' : (Fin n × ℝ × ℝ) × (Fin n × ℝ × ℝ) | z'.1.2 ∈ U} :=
        hUo.preimage (continuous_snd.comp continuous_fst)
      have e4 : IsOpen {z' : (Fin n × ℝ × ℝ) × (Fin n × ℝ × ℝ) |
          (z'.2.2.1 + k * T, z'.2.2.2) ∈ U} := by
        refine hUo.preimage ?_
        exact (((continuous_fst.comp continuous_snd).comp continuous_snd).add
          continuous_const).prodMk ((continuous_snd.comp continuous_snd).comp continuous_snd)
      exact e1.inter (e2.inter (e3.inter e4))
    have hzN : z ∈ N := ⟨rfl, hij.symm, h1, h2⟩
    refine Filter.mem_of_superset (hNo.mem_nhds hzN) ?_
    rintro z' ⟨g1, g2, g3, g4⟩
    refine ⟨g1.trans g2.symm, k, U, hUo, ?_, g3, g4⟩
    rw [g1]
    exact hUinj
  have h0 : ∀ p ∈ K, ∀ q ∈ K, (p, q) ∈ S → h p ≤ 0 → h q ≤ 0 → (p, q) ∈ R := by
    rintro ⟨i, s, u⟩ - ⟨j, t, w⟩ - hpq hu hw
    have hu0 : u = 0 := abs_nonpos_iff.1 hu
    have hw0 : w = 0 := abs_nonpos_iff.1 hw
    subst hu0 hw0
    have hcc : c i s = c j t := by
      have : Ψ (i, s, 0) = Ψ (j, t, 0) := hpq
      simpa [hΨ, bandMap] using this
    obtain ⟨hij, k, hk⟩ := hinj i j s t hcc
    obtain ⟨U, hUo, hU, hUinj⟩ := exists_isOpen_injOn_bandMap (hc i) (hv i) (hind i s)
    refine ⟨hij, k, U, hUo, hUinj, hU, ?_⟩
    have : t + k * T = s := by linarith
    simpa [this] using hU
  obtain ⟨ε₀, hε₀, hmain⟩ := exists_pos_forall_mem_of_isCompact hK hhc hS hR h0
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, fun i j s t u w hu hw heq => ?_⟩
  set s₀ := toIcoMod hT 0 s with hs₀
  set t₀ := toIcoMod hT 0 t with ht₀
  have hs₀mem : s₀ ∈ Icc (0 : ℝ) T := by
    have := toIcoMod_mem_Ico hT 0 s
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  have ht₀mem : t₀ ∈ Icc (0 : ℝ) T := by
    have := toIcoMod_mem_Ico hT 0 t
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  have hu1 : |u| ≤ 1 := hu.trans (min_le_right _ _)
  have hw1 : |w| ≤ 1 := hw.trans (min_le_right _ _)
  have hpK : ((i, s₀, u) : Fin n × ℝ × ℝ) ∈ K := ⟨mem_univ _, hs₀mem, abs_le.1 hu1⟩
  have hqK : ((j, t₀, w) : Fin n × ℝ × ℝ) ∈ K := ⟨mem_univ _, ht₀mem, abs_le.1 hw1⟩
  have hpqS : (((i, s₀, u), (j, t₀, w)) : (Fin n × ℝ × ℝ) × (Fin n × ℝ × ℝ)) ∈ S := by
    show bandMap (c i) (v i) (s₀, u) = bandMap (c j) (v j) (t₀, w)
    simp only [bandMap]
    rw [hs₀, ht₀, periodic_toIcoMod (hcT i) hT, periodic_toIcoMod (hvT i) hT,
      periodic_toIcoMod (hcT j) hT, periodic_toIcoMod (hvT j) hT]
    exact heq
  obtain ⟨hij, k, U, hUo, hUinj, hpU, hqU⟩ :=
    hmain _ hpK _ hqK hpqS (hu.trans (min_le_left _ _)) (hw.trans (min_le_left _ _))
  have hij' : i = j := hij
  subst hij'
  have hval : bandMap (c i) (v i) (s₀, u) = bandMap (c i) (v i) (t₀ + k * T, w) := by
    have e : bandMap (c i) (v i) (t₀ + k * T, w) = bandMap (c i) (v i) (t₀, w) := by
      simp only [bandMap]
      rw [(hcT i).int_mul k t₀, (hvT i).int_mul k t₀]
    rw [e]
    exact hpqS
  have hpair := hUinj hpU hqU hval
  have e1 : s₀ = t₀ + k * T := congrArg Prod.fst hpair
  have e2 : u = w := congrArg Prod.snd hpair
  refine ⟨rfl, e2, k + toIcoDiv hT 0 s - toIcoDiv hT 0 t, ?_⟩
  have hs := toIcoMod_add_toIcoDiv_zsmul hT 0 s
  have ht := toIcoMod_add_toIcoDiv_zsmul hT 0 t
  rw [zsmul_eq_mul] at hs ht
  push_cast
  rw [← hs₀] at hs
  rw [← ht₀] at ht
  linarith

/-- The tubular band of a framed link. Let `c i` (`i : Fin n`) be `T`-periodic `C¹` curves in a
real normed space, jointly injective modulo the period, and `v i` be `T`-periodic `C¹` fields
along them, with the velocity of `c i` and `v i t` linearly independent at every parameter. Then
for some `ε > 0` the band maps `(t, u) ↦ c i t + u • v i t`, restricted to `|u| ≤ ε`, are jointly
injective modulo the period and have linearly independent partial derivatives. -/
theorem exists_pos_band {n : ℕ} {c v : Fin n → ℝ → F} {T : ℝ} (hT : 0 < T)
    (hc : ∀ i, ContDiff ℝ 1 (c i)) (hv : ∀ i, ContDiff ℝ 1 (v i))
    (hcT : ∀ i, Function.Periodic (c i) T) (hvT : ∀ i, Function.Periodic (v i) T)
    (hinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, s - t = k * T)
    (hind : ∀ i t, LinearIndependent ℝ ![deriv (c i) t, v i t]) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ (i j : Fin n) (s t u w : ℝ), |u| ≤ ε → |w| ≤ ε →
        c i s + u • v i s = c j t + w • v j t → i = j ∧ u = w ∧ ∃ k : ℤ, s - t = k * T) ∧
      ∀ (i : Fin n) (t u : ℝ), |u| ≤ ε →
        LinearIndependent ℝ ![deriv (c i) t + u • deriv (v i) t, v i t] := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_pos_forall_eq hT hc hv hcT hvT hinj hind
  obtain ⟨ε₂, hε₂, h2⟩ := exists_pos_forall_linearIndependent hT hc hv hcT hvT hind
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun i j s t u w hu hw => ?_, fun i t u hu => ?_⟩
  · exact h1 i j s t u w (hu.trans (min_le_left _ _)) (hw.trans (min_le_left _ _))
  · exact h2 i t u (hu.trans (min_le_right _ _))

/-! ### A uniform width along a family

A family of framed closed curves depending on a parameter `u ∈ [0, 1]`, of class `C¹` in the
parameter and the point together, has tubular bands of one common width: the `ε` of
`NormalBand.exists_pos_band` can be chosen independently of `u`
(`NormalBand.exists_pos_band_family`). -/
/-- A compactness principle for injectivity up to shifts.  Let `Φ i : X → Z` be finitely many
continuous maps, `K` a compact set of `X` and `h` a continuous level function.  Suppose that two
points of `K` at level `≤ 0` with the same image lie on the same map and that, after one of the
continuous shifts `τ k`, both lie in an open set on which that map is injective.  Then the same
holds for the points of `K` at level `≤ ε`, for some `ε > 0`. -/
theorem exists_pos_forall_injOn_shift {ι X Z : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [CompactSpace ι] [TopologicalSpace X] [TopologicalSpace Z] [T2Space Z]
    {Φ : ι → X → Z} (hΦ : ∀ i, Continuous (Φ i)) {τ : ℤ → X → X} (hτ : ∀ k, Continuous (τ k))
    {K : Set X} (hK : IsCompact K) {h : X → ℝ} (hh : Continuous h)
    (h0 : ∀ i j, ∀ x ∈ K, ∀ y ∈ K, h x ≤ 0 → h y ≤ 0 → Φ i x = Φ j y →
      i = j ∧ ∃ (k : ℤ) (U : Set X), IsOpen U ∧ InjOn (Φ i) U ∧ x ∈ U ∧ τ k y ∈ U) :
    ∃ ε > 0, ∀ i j, ∀ x ∈ K, ∀ y ∈ K, h x ≤ ε → h y ≤ ε → Φ i x = Φ j y →
      i = j ∧ ∃ (k : ℤ) (U : Set X), IsOpen U ∧ InjOn (Φ i) U ∧ x ∈ U ∧ τ k y ∈ U := by
  set Ψ : ι × X → Z := fun y => Φ y.1 y.2 with hΨ
  have hΨc : Continuous Ψ := continuous_prod_of_discrete_left.2 hΦ
  set K' : Set (ι × X) := univ ×ˢ K with hK'def
  have hK' : IsCompact K' := isCompact_univ.prod hK
  set h' : ι × X → ℝ := fun y => h y.2 with hh'
  have hh'c : Continuous h' := hh.comp continuous_snd
  set S : Set ((ι × X) × (ι × X)) := {z | Ψ z.1 = Ψ z.2} with hSdef
  have hS : IsClosed S := isClosed_eq (hΨc.comp continuous_fst) (hΨc.comp continuous_snd)
  set R : Set ((ι × X) × (ι × X)) :=
    {z | z.1.1 = z.2.1 ∧ ∃ (k : ℤ) (U : Set X), IsOpen U ∧ InjOn (Φ z.1.1) U ∧ z.1.2 ∈ U ∧
      τ k z.2.2 ∈ U} with hRdef
  have hR : IsOpen R := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hij, k, U, hUo, hUinj, h1, h2⟩
    set N : Set ((ι × X) × (ι × X)) :=
      {z' | z'.1.1 = z.1.1 ∧ z'.2.1 = z.1.1 ∧ z'.1.2 ∈ U ∧ τ k z'.2.2 ∈ U} with hN
    have hNo : IsOpen N := by
      have e1 : IsOpen {z' : (ι × X) × (ι × X) | z'.1.1 = z.1.1} :=
        (isOpen_discrete {z.1.1}).preimage (continuous_fst.comp continuous_fst)
      have e2 : IsOpen {z' : (ι × X) × (ι × X) | z'.2.1 = z.1.1} :=
        (isOpen_discrete {z.1.1}).preimage (continuous_fst.comp continuous_snd)
      have e3 : IsOpen {z' : (ι × X) × (ι × X) | z'.1.2 ∈ U} :=
        hUo.preimage (continuous_snd.comp continuous_fst)
      have e4 : IsOpen {z' : (ι × X) × (ι × X) | τ k z'.2.2 ∈ U} :=
        hUo.preimage ((hτ k).comp (continuous_snd.comp continuous_snd))
      exact e1.inter (e2.inter (e3.inter e4))
    have hzN : z ∈ N := ⟨rfl, hij.symm, h1, h2⟩
    refine Filter.mem_of_superset (hNo.mem_nhds hzN) ?_
    rintro z' ⟨g1, g2, g3, g4⟩
    refine ⟨g1.trans g2.symm, k, U, hUo, ?_, g3, g4⟩
    rw [g1]
    exact hUinj
  have h0' : ∀ p ∈ K', ∀ q ∈ K', (p, q) ∈ S → h' p ≤ 0 → h' q ≤ 0 → (p, q) ∈ R := by
    rintro ⟨i, x⟩ ⟨-, hx⟩ ⟨j, y⟩ ⟨-, hy⟩ hpq hx0 hy0
    exact h0 i j x hx y hy hx0 hy0 hpq
  obtain ⟨ε, hε, hmain⟩ := exists_pos_forall_mem_of_isCompact hK' hh'c hS hR h0'
  refine ⟨ε, hε, fun i j x hx y hy hxε hyε heq => ?_⟩
  exact hmain (i, x) ⟨mem_univ _, hx⟩ (j, y) ⟨mem_univ _, hy⟩ heq hxε hyε

/-- The partial derivative in the second variable of a function of two real variables of class
`C¹`, as a value of the total derivative. -/
theorem deriv_eq_fderiv_snd {c : ℝ → ℝ → F} (hc : ContDiff ℝ 1 fun p : ℝ × ℝ => c p.1 p.2)
    (u s : ℝ) : deriv (c u) s = fderiv ℝ (fun p : ℝ × ℝ => c p.1 p.2) (u, s) (0, 1) := by
  have hD : HasFDerivAt (fun p : ℝ × ℝ => c p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => c p.1 p.2) (u, s)) (u, s) :=
    (hc.differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have h : HasDerivAt (fun r : ℝ => c u r)
      (fderiv ℝ (fun p : ℝ × ℝ => c p.1 p.2) (u, s) (0, 1)) s :=
    hD.comp_hasDerivAt s ((hasDerivAt_const s u).prodMk (hasDerivAt_id s))
  exact h.deriv

/-- The partial derivative in the second variable of a function of two real variables of class
`C¹` is continuous in both variables. -/
theorem continuous_deriv_snd {c : ℝ → ℝ → F} (hc : ContDiff ℝ 1 fun p : ℝ × ℝ => c p.1 p.2) :
    Continuous fun p : ℝ × ℝ => deriv (c p.1) p.2 := by
  have h : (fun p : ℝ × ℝ => deriv (c p.1) p.2) =
      fun p : ℝ × ℝ => fderiv ℝ (fun p : ℝ × ℝ => c p.1 p.2) p (0, 1) :=
    funext fun p => deriv_eq_fderiv_snd hc p.1 p.2
  rw [h]
  exact (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The band map of a family of curves `c u` with fields `v u`, with the parameter `u` kept as a
coordinate: the point of parameter `(u, s, a)` is `(u, c u s + a • v u s)`. -/
def familyBandMap (c v : ℝ → ℝ → F) (x : ℝ × ℝ × ℝ) : ℝ × F :=
  (x.1, c x.1 x.2.1 + x.2.2 • v x.1 x.2.1)

/-- The band map of a family is continuous when the curves and fields are jointly continuous. -/
theorem continuous_familyBandMap {c v : ℝ → ℝ → F}
    (hc : Continuous fun p : ℝ × ℝ => c p.1 p.2) (hv : Continuous fun p : ℝ × ℝ => v p.1 p.2) :
    Continuous (familyBandMap c v) := by
  have hπ : Continuous fun x : ℝ × ℝ × ℝ => (x.1, x.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  exact continuous_fst.prodMk ((hc.comp hπ).add
    ((continuous_snd.comp continuous_snd).smul (hv.comp hπ)))

/-- The band map of a family of class `C¹` has injective derivative at the points of the curves
where the velocity and the field are linearly independent, and is strictly differentiable
there. -/
theorem exists_hasStrictFDerivAt_familyBandMap {c v : ℝ → ℝ → F}
    (hc : ContDiff ℝ 1 fun p : ℝ × ℝ => c p.1 p.2)
    (hv : ContDiff ℝ 1 fun p : ℝ × ℝ => v p.1 p.2) {u s : ℝ}
    (hind : LinearIndependent ℝ ![deriv (c u) s, v u s]) :
    ∃ D : ℝ × ℝ × ℝ →L[ℝ] ℝ × F, HasStrictFDerivAt (familyBandMap c v) D (u, s, 0) ∧
      Function.Injective D := by
  set cc : ℝ × ℝ → F := fun p => c p.1 p.2 with hcc
  set vv : ℝ × ℝ → F := fun p => v p.1 p.2 with hvv
  have hDc : HasStrictFDerivAt cc (fderiv ℝ cc (u, s)) (u, s) := hc.hasStrictFDerivAt one_ne_zero
  have hDv : HasStrictFDerivAt vv (fderiv ℝ vv (u, s)) (u, s) := hv.hasStrictFDerivAt one_ne_zero
  set π : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) with hπ
  have h1 : HasStrictFDerivAt (fun x : ℝ × ℝ × ℝ => cc (x.1, x.2.1))
      ((fderiv ℝ cc (u, s)).comp π) (u, s, 0) :=
    hDc.comp (u, s, (0 : ℝ)) π.hasStrictFDerivAt
  have h2 : HasStrictFDerivAt (fun x : ℝ × ℝ × ℝ => vv (x.1, x.2.1))
      ((fderiv ℝ vv (u, s)).comp π) (u, s, 0) :=
    hDv.comp (u, s, (0 : ℝ)) π.hasStrictFDerivAt
  have h3 : HasStrictFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (u, s, 0) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasStrictFDerivAt
  have h4 := h1.add (h3.smul h2)
  have h5 : HasStrictFDerivAt (familyBandMap c v) _ (u, s, 0) := hasStrictFDerivAt_fst.prodMk h4
  refine ⟨_, h5, ?_⟩
  rw [injective_iff_map_eq_zero]
  rintro ⟨du, ds, da⟩ hw
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_snd', zero_smul, zero_add, Prod.mk_eq_zero, hπ] at hw
  obtain ⟨hdu, hw2⟩ := hw
  subst hdu
  have e1 : ((0 : ℝ), ds) = ds • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [e1, map_smul, ← deriv_eq_fderiv_snd hc u s] at hw2
  obtain ⟨g1, g2⟩ := LinearIndependent.pair_iff.1 hind ds da hw2
  rw [g1, g2]
  rfl

/-- Immersion with a uniform width: for a family of periodic curves with periodic fields, of
class `C¹` in the parameter `u` and the point together and nowhere tangent for `u ∈ [0, 1]`, the
two partial derivatives `c' + a • v'` and `v` of the band maps are linearly independent at all
parameters with `|a| ≤ ε`, for some `ε > 0` independent of `u ∈ [0, 1]`. -/
theorem exists_pos_forall_linearIndependent_family {n : ℕ} {c v : ℝ → Fin n → ℝ → F} {T : ℝ}
    (hT : 0 < T) (hc : ∀ i, ContDiff ℝ 1 fun p : ℝ × ℝ => c p.1 i p.2)
    (hv : ∀ i, ContDiff ℝ 1 fun p : ℝ × ℝ => v p.1 i p.2)
    (hcT : ∀ u i, Function.Periodic (c u i) T) (hvT : ∀ u i, Function.Periodic (v u i) T)
    (hind : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, LinearIndependent ℝ ![deriv (c u i) t, v u i t]) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ (i : Fin n) (t a : ℝ), |a| ≤ ε →
      LinearIndependent ℝ ![deriv (c u i) t + a • deriv (v u i) t, v u i t] := by
  have key : ∀ i : Fin n, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ t a : ℝ, |a| ≤ ε →
      LinearIndependent ℝ ![deriv (c u i) t + a • deriv (v u i) t, v u i t] := by
    intro i
    set G : (ℝ × ℝ) × ℝ → (Fin 2 → F) := fun q =>
      ![deriv (c q.1.1 i) q.1.2 + q.2 • deriv (v q.1.1 i) q.1.2, v q.1.1 i q.1.2] with hG
    have hGc : Continuous G := by
      refine continuous_pi fun j => ?_
      fin_cases j
      · exact ((continuous_deriv_snd (c := fun u => c u i) (hc i)).comp continuous_fst).add
          (continuous_snd.smul
            ((continuous_deriv_snd (c := fun u => v u i) (hv i)).comp continuous_fst))
      · exact (hv i).continuous.comp continuous_fst
    have hO : IsOpen (G ⁻¹' {f | LinearIndependent ℝ f}) :=
      isOpen_setOfPred_linearIndependent.preimage hGc
    have hsub : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) ×ˢ ({0} : Set ℝ) ⊆
        G ⁻¹' {f | LinearIndependent ℝ f} := by
      rintro ⟨⟨u, t⟩, a⟩ ⟨⟨hu, -⟩, ha⟩
      have ha0 : a = 0 := ha
      simp only [mem_preimage, mem_ofPred_eq, hG, ha0, zero_smul, add_zero]
      exact hind u hu i t
    obtain ⟨U, V, -, hVo, hU, hV, hUV⟩ :=
      generalized_tube_lemma (isCompact_Icc.prod isCompact_Icc) isCompact_singleton hO hsub
    obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hVo 0 (hV rfl)
    refine ⟨δ / 2, by positivity, fun u hu t a ha => ?_⟩
    have hmem : ((u, toIcoMod hT 0 t), a) ∈ U ×ˢ V := by
      refine ⟨hU ⟨hu, ?_⟩, hδV ?_⟩
      · have := toIcoMod_mem_Ico hT 0 t
        rw [zero_add] at this
        exact ⟨this.1, this.2.le⟩
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        linarith
    have h := hUV hmem
    simp only [mem_preimage, mem_ofPred_eq, hG] at h
    rwa [periodic_toIcoMod (periodic_deriv (hcT u i)) hT,
      periodic_toIcoMod (periodic_deriv (hvT u i)) hT, periodic_toIcoMod (hvT u i) hT] at h
  choose ε hε hεi using key
  obtain ⟨δ, hδ, hδi⟩ := exists_pos_forall_le ε hε
  exact ⟨δ, hδ, fun u hu i t a ha => hεi i u hu t a (ha.trans (hδi i))⟩

/-- Injectivity with a uniform width: for a family of periodic curves with periodic fields, of
class `C¹` in the parameter `u` and the point together, jointly injective modulo the period and
nowhere tangent for `u ∈ [0, 1]`, the band maps are jointly injective modulo the period at all
parameters with `|a| ≤ ε`, for some `ε > 0` independent of `u ∈ [0, 1]`. -/
theorem exists_pos_forall_eq_family {n : ℕ} {c v : ℝ → Fin n → ℝ → F} {T : ℝ} (hT : 0 < T)
    (hc : ∀ i, ContDiff ℝ 1 fun p : ℝ × ℝ => c p.1 i p.2)
    (hv : ∀ i, ContDiff ℝ 1 fun p : ℝ × ℝ => v p.1 i p.2)
    (hcT : ∀ u i, Function.Periodic (c u i) T) (hvT : ∀ u i, Function.Periodic (v u i) T)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, c u i s = c u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * T)
    (hind : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, LinearIndependent ℝ ![deriv (c u i) t, v u i t]) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ (i j : Fin n) (s t a b : ℝ), |a| ≤ ε → |b| ≤ ε →
      c u i s + a • v u i s = c u j t + b • v u j t →
        i = j ∧ a = b ∧ ∃ k : ℤ, s - t = k * T := by
  set Φ : Fin n → ℝ × ℝ × ℝ → ℝ × F :=
    fun i => familyBandMap (fun u => c u i) (fun u => v u i) with hΦ
  have hΦc : ∀ i, Continuous (Φ i) := fun i =>
    continuous_familyBandMap (hc i).continuous (hv i).continuous
  set τ : ℤ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun k x => (x.1, x.2.1 + k * T, x.2.2) with hτ
  have hτc : ∀ k, Continuous (τ k) := fun k =>
    continuous_fst.prodMk (((continuous_fst.comp continuous_snd).add continuous_const).prodMk
      (continuous_snd.comp continuous_snd))
  have hΦτ : ∀ i k x, Φ i (τ k x) = Φ i x := by
    intro i k x
    simp only [hΦ, hτ, familyBandMap]
    rw [(hcT x.1 i).int_mul k x.2.1, (hvT x.1 i).int_mul k x.2.1]
  set K : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 T ×ˢ Icc (-1) 1 with hKdef
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  set h : ℝ × ℝ × ℝ → ℝ := fun x => |x.2.2| with hh
  have hhc : Continuous h := (continuous_snd.comp continuous_snd).abs
  have h0 : ∀ i j, ∀ x ∈ K, ∀ y ∈ K, h x ≤ 0 → h y ≤ 0 → Φ i x = Φ j y →
      i = j ∧ ∃ (k : ℤ) (U : Set (ℝ × ℝ × ℝ)), IsOpen U ∧ InjOn (Φ i) U ∧ x ∈ U ∧
        τ k y ∈ U := by
    rintro i j ⟨u, s, a⟩ ⟨hu, -⟩ ⟨u', t, b⟩ - ha hb heq
    have ha0 : a = 0 := abs_nonpos_iff.1 ha
    have hb0 : b = 0 := abs_nonpos_iff.1 hb
    subst ha0 hb0
    simp only [hΦ, familyBandMap, zero_smul, add_zero, Prod.mk.injEq] at heq
    obtain ⟨huu, hcc⟩ := heq
    subst huu
    obtain ⟨hij, k, hk⟩ := hinj u hu i j s t hcc
    obtain ⟨D, hD, hDinj⟩ := exists_hasStrictFDerivAt_familyBandMap
      (c := fun u => c u i) (v := fun u => v u i) (hc i) (hv i) (hind u hu i s)
    obtain ⟨U₀, hU₀, hU₀inj⟩ := exists_nhds_injOn_of_hasStrictFDerivAt hD hDinj
    obtain ⟨U, hUU₀, hUo, hU⟩ := mem_nhds_iff.1 hU₀
    refine ⟨hij, k, U, hUo, hU₀inj.mono hUU₀, hU, ?_⟩
    have : t + k * T = s := by linarith
    simpa [hτ, this] using hU
  obtain ⟨ε₀, hε₀, hmain⟩ := exists_pos_forall_injOn_shift hΦc hτc hK hhc h0
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, fun u hu i j s t a b ha hb heq => ?_⟩
  set s₀ := toIcoMod hT 0 s with hs₀
  set t₀ := toIcoMod hT 0 t with ht₀
  have hs₀mem : s₀ ∈ Icc (0 : ℝ) T := by
    have := toIcoMod_mem_Ico hT 0 s
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  have ht₀mem : t₀ ∈ Icc (0 : ℝ) T := by
    have := toIcoMod_mem_Ico hT 0 t
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  have ha1 : |a| ≤ 1 := ha.trans (min_le_right _ _)
  have hb1 : |b| ≤ 1 := hb.trans (min_le_right _ _)
  have hxK : ((u, s₀, a) : ℝ × ℝ × ℝ) ∈ K := ⟨hu, hs₀mem, abs_le.1 ha1⟩
  have hyK : ((u, t₀, b) : ℝ × ℝ × ℝ) ∈ K := ⟨hu, ht₀mem, abs_le.1 hb1⟩
  have hxy : Φ i (u, s₀, a) = Φ j (u, t₀, b) := by
    simp only [hΦ, familyBandMap]
    rw [hs₀, ht₀, periodic_toIcoMod (hcT u i) hT, periodic_toIcoMod (hvT u i) hT,
      periodic_toIcoMod (hcT u j) hT, periodic_toIcoMod (hvT u j) hT, heq]
  obtain ⟨hij, k, U, hUo, hUinj, hxU, hyU⟩ :=
    hmain i j _ hxK _ hyK (ha.trans (min_le_left _ _)) (hb.trans (min_le_left _ _)) hxy
  subst hij
  have hval : Φ i (u, s₀, a) = Φ i (τ k (u, t₀, b)) := by
    rw [hΦτ]
    exact hxy
  have hpair := hUinj hxU hyU hval
  simp only [hτ, Prod.mk.injEq, true_and] at hpair
  obtain ⟨e1, e2⟩ := hpair
  refine ⟨rfl, e2, k + toIcoDiv hT 0 s - toIcoDiv hT 0 t, ?_⟩
  have hs := toIcoMod_add_toIcoDiv_zsmul hT 0 s
  have ht := toIcoMod_add_toIcoDiv_zsmul hT 0 t
  rw [zsmul_eq_mul] at hs ht
  push_cast
  rw [← hs₀] at hs
  rw [← ht₀] at ht
  linarith

/-- Tubular bands of uniform width along a family.  Let `c u i` (`i : Fin n`) be `T`-periodic
curves in a real normed space and `v u i` be `T`-periodic fields along them, of class `C¹` in
the parameter `u` and the point together; for every `u ∈ [0, 1]` let the curves be jointly
injective modulo the period and let the velocity of `c u i` and `v u i t` be linearly independent
at every parameter.  Then there is one `ε > 0` such that for every `u ∈ [0, 1]` the band maps
`(t, a) ↦ c u i t + a • v u i t`, restricted to `|a| ≤ ε`, are jointly injective modulo the
period and have linearly independent partial derivatives. -/
theorem exists_pos_band_family {n : ℕ} {c v : ℝ → Fin n → ℝ → F} {T : ℝ} (hT : 0 < T)
    (hc : ∀ i, ContDiff ℝ 1 fun p : ℝ × ℝ => c p.1 i p.2)
    (hv : ∀ i, ContDiff ℝ 1 fun p : ℝ × ℝ => v p.1 i p.2)
    (hcT : ∀ u i, Function.Periodic (c u i) T) (hvT : ∀ u i, Function.Periodic (v u i) T)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, c u i s = c u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * T)
    (hind : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, LinearIndependent ℝ ![deriv (c u i) t, v u i t]) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ (i j : Fin n) (s t a b : ℝ), |a| ≤ ε → |b| ≤ ε →
        c u i s + a • v u i s = c u j t + b • v u j t →
          i = j ∧ a = b ∧ ∃ k : ℤ, s - t = k * T) ∧
      ∀ (i : Fin n) (t a : ℝ), |a| ≤ ε →
        LinearIndependent ℝ ![deriv (c u i) t + a • deriv (v u i) t, v u i t] := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_pos_forall_eq_family hT hc hv hcT hvT hinj hind
  obtain ⟨ε₂, hε₂, h2⟩ := exists_pos_forall_linearIndependent_family hT hc hv hcT hvT hind
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun u hu => ⟨fun i j s t a b ha hb => ?_,
    fun i t a ha => ?_⟩⟩
  · exact h1 u hu i j s t a b (ha.trans (min_le_left _ _)) (hb.trans (min_le_left _ _))
  · exact h2 u hu i t a (ha.trans (min_le_right _ _))

end NormalBand
