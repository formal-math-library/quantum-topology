/-
A transverse field replaced inside a solid torus by one given in a frame of the orthogonal planes.
-/
import Canon.Knot.Complement
import Canon.Lemmas.EulerStructure.Locus.Transport
import Canon.Lemmas.EulerStructure.Locus.TubeReplace

/-!
# Filling a transverse field across the core

Along a solid torus the planes orthogonal to a field without zeros have a frame, made from any
vector field independent of it on a longitude.  A field given off the core is replaced inside the
solid torus by one given by its ratio to the frame and its coefficient along the field.

## Main results

* `Knot.Tube.exists_planeFrame`: the frame.
* `Knot.Tube.exists_fill`: the replaced field.
-/

open scoped RealInnerProductSpace Manifold ContDiff Real
open Set Filter Topology Metric SmoothEulerStructure.Locus

noncomputable section

namespace Knot.Tube

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] {K : Link (𝓡 3) M 1}

/-- **A frame of the orthogonal planes.** -/
theorem exists_planeFrame [T2Space M] (D : Tube K) {U X : M → E3}
    (hU : ContinuousOn U D.closedTube) (hU0 : ∀ x ∈ D.closedTube, U x ≠ 0)
    (hX : Continuous fun t : ℝ => X (D 0 (t, 1)))
    (hind : ∀ t : ℝ, LinearIndependent ℝ ![U (D 0 (t, 1)), X (D 0 (t, 1))]) :
    ∃ e : ℝ × ℂ → E3, ContinuousOn e {p | ‖p.2‖ ≤ 1} ∧
      (∀ t z, e (t + 2 * π, z) = e (t, z)) ∧
      ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → ⟪U (D 0 p), e p⟫ = 0 ∧ e p ≠ 0 := by
  classical
  have hmem : ∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 → D 0 (t, z) ∈ D.closedTube := fun t z hz =>
    mem_iUnion.2 ⟨0, (t, z), ⟨mem_univ _, mem_closedBall_zero_iff.2 hz⟩, rfl⟩
  let cl : ℂ → ℂ := fun z => ((max 1 ‖z‖)⁻¹ : ℝ) • z
  have hcl : Continuous cl :=
    ((continuous_const.max continuous_norm).inv₀ fun z =>
      (lt_of_lt_of_le one_pos (le_max_left 1 ‖z‖)).ne').smul continuous_id
  have hcln : ∀ z, ‖cl z‖ ≤ 1 := fun z => by
    have h : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    simp only [cl, norm_smul, norm_inv, Real.norm_of_nonneg h.le]
    rw [← div_eq_inv_mul, div_le_one h]
    exact le_max_right _ _
  have hpath : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖(1 - s : ℝ) • (1 : ℂ) + s • z‖ ≤ 1 :=
    fun s hs z hz => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.2]),
        Real.norm_of_nonneg hs.1, norm_one]
      nlinarith [hs.1, mul_le_mul_of_nonneg_left hz hs.1]
  -- the homotopy and the section, as functions on the solid torus
  let γ : C(ℝ, ℝ) := ⟨fun s => max 0 (min 1 s), by fun_prop⟩
  have hγ : ∀ s, γ s ∈ Icc (0 : ℝ) 1 := fun s => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hgc : Continuous fun q : (ℝ × ℂ) × ℝ =>
      U (D 0 (q.1.1, (1 - γ q.2) • (1 : ℂ) + γ q.2 • cl q.1.2)) :=
    hU.comp_continuous ((D.continuous 0).comp (by fun_prop)) fun q =>
      hmem _ _ (hpath _ (hγ _) _ (hcln _))
  let G : ℝ × ℂ → C(ℝ, E3) := ContinuousMap.curry ⟨_, hgc⟩
  obtain ⟨H₁, hH₁c, hH₁in, -⟩ := D.exists_replace 2 (f := fun _ => G (0, 2)) (A := D.closedTube)
    continuousOn_const (fun _ => G) (fun _ => (map_continuous (ContinuousMap.curry ⟨_, hgc⟩)).continuousOn)
    (fun _ t z => ContinuousMap.ext fun s => by
      show U (D 0 (t + 2 * π, _)) = U (D 0 (t, _))
      rw [D.periodic])
    (fun i p hp hA => by
      obtain ⟨j, q, ⟨-, hq⟩, e⟩ := mem_iUnion.1 hA
      rw [(D.injective e).2.1, mem_closedBall_zero_iff] at hq
      linarith)
  obtain ⟨s, hsc, hsin, -⟩ := D.exists_replace 2
    (f := fun _ => planePart (U (D 0 (0, 1))) (X (D 0 (0, 1)))) (A := D.closedTube) continuousOn_const
    (fun _ p => planePart (U (D 0 (p.1, 1))) (X (D 0 (p.1, 1))))
    (fun _ => continuousOn_planePart
      (hU.comp ((D.continuous 0).comp (by fun_prop)).continuousOn fun p _ => hmem p.1 1 (by simp))
      (hX.comp continuous_fst).continuousOn fun p _ => hU0 _ (hmem p.1 1 (by simp)))
    (fun _ t z => by simp only [D.periodic])
    (fun i p hp hA => by
      obtain ⟨j, q, ⟨-, hq⟩, e⟩ := mem_iUnion.1 hA
      rw [(D.injective e).2.1, mem_closedBall_zero_iff] at hq
      linarith)
  set H : ℝ × M → E3 := fun q => H₁ q.2 q.1 with hH
  have hHv : ∀ (r : ℝ) (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
      H (r, D 0 p) = U (D 0 (p.1, (1 - γ r) • (1 : ℂ) + γ r • cl p.2)) := fun r p hp => by
    simp only [H, hH₁in 0 p (hp.trans one_le_two)]
    rfl
  have hHc : ContinuousOn H (Icc 0 1 ×ˢ D.closedTube) :=
    (continuous_eval (F := C(ℝ, E3)) (X := ℝ) (Y := E3)).comp_continuousOn
      ((hH₁c.comp continuous_snd.continuousOn fun q hq => hq.2).prodMk continuous_fst.continuousOn)
  obtain ⟨S, hS, hSperp, hS0, -⟩ := exists_transport D.isCompact_closedTube hHc
    (fun q hq => by
      obtain ⟨r, x⟩ := q
      obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hq.2
      rw [Fin.fin_one_eq_zero i, hHv r p (mem_closedBall_zero_iff.1 hp)]
      exact hU0 _ (hmem _ _ (hpath _ (hγ _) _ (hcln _))))
    hsc (fun x hx => by
      obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hx
      rw [Fin.fin_one_eq_zero i, hHv 0 p (mem_closedBall_zero_iff.1 hp),
        hsin 0 p ((mem_closedBall_zero_iff.1 hp).trans one_le_two)]
      simp only [γ, ContinuousMap.coe_mk, min_eq_right zero_le_one, max_self, sub_zero, one_smul,
        zero_smul, add_zero]
      exact inner_planePart (hU0 _ (hmem _ _ (by simp))) _)
  refine ⟨fun p => S (D 0 p), hS.comp (D.continuous 0).continuousOn fun p hp => hmem p.1 p.2 hp,
    fun t z => by simp only [D.periodic], fun p hp => ⟨?_, hS0 _ (hmem p.1 p.2 hp) ?_⟩⟩
  · have h := hSperp _ (hmem p.1 p.2 hp)
    have e : H (1, D 0 p) = U (D 0 p) := by
      rw [hHv 1 p hp]
      simp [γ, cl, max_eq_left hp]
    rwa [e] at h
  · rw [hsin 0 p (hp.trans one_le_two)]
    exact (linearIndependent_iff_planePart (hU0 _ (hmem p.1 1 (by simp)))).1 (hind p.1)

/-- The plane part of a vector given in a frame. -/
theorem planePart_turn_add_smul {u e : E3} (hu : u ≠ 0) (he : ⟪u, e⟫ = 0) (c : ℂ) (μ : ℝ) :
    planePart u (turn u c e + μ • u) = turn u c e := by
  have hn : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
  rw [planePart, inner_add_right, inner_smul_right, inner_turn he, zero_add,
    real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _ hn, add_sub_cancel_right]

/-- **A field replaced inside a solid torus.** -/
theorem exists_fill [T2Space M] (D : Tube K) {A : Set M} (hA : D.closedTube ⊆ A) {U X : M → E3}
    (hU : ContinuousOn U A) (hU0 : ∀ x ∈ A, U x ≠ 0) (hX : ContinuousOn X (A \ K.carrier))
    {e : ℝ × ℂ → E3} (hec : ContinuousOn e {p | ‖p.2‖ ≤ 1})
    (heper : ∀ t z, e (t + 2 * π, z) = e (t, z))
    (he : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → ⟪U (D 0 p), e p⟫ = 0 ∧ e p ≠ 0)
    {h : ℝ × ℂ → ℂ} (hh : ContinuousOn h {p | ‖p.2‖ ≤ 1})
    (hhper : ∀ t z, h (t + 2 * π, z) = h (t, z)) {μ : ℝ × ℂ → ℝ}
    (hμ : ContinuousOn μ {p | ‖p.2‖ ≤ 1}) (hμper : ∀ t z, μ (t + 2 * π, z) = μ (t, z))
    (hmatch : ∀ p : ℝ × ℂ, ‖p.2‖ = 1 →
      turn (U (D 0 p)) (h p) (e p) + μ p • U (D 0 p) = X (D 0 p)) :
    ∃ X' : M → E3, ContinuousOn X' A ∧ (∀ x ∈ A, x ∉ D.openTube → X' x = X x) ∧
      (∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → X' (D 0 p) = turn (U (D 0 p)) (h p) (e p) + μ p • U (D 0 p)) ∧
      ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → h p ≠ 0 → LinearIndependent ℝ ![U (D 0 p), X' (D 0 p)] := by
  set g : ℝ × ℂ → E3 := fun p => turn (U (D 0 p)) (h p) (e p) + μ p • U (D 0 p) with hg
  have hmem : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → D 0 p ∈ A := fun p hp =>
    hA (mem_iUnion.2 ⟨0, p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩, rfl⟩)
  have hUD : ContinuousOn (fun p => U (D 0 p)) {p : ℝ × ℂ | ‖p.2‖ ≤ 1} :=
    hU.comp (D.continuous 0).continuousOn fun p hp => hmem p hp
  have hgc : ContinuousOn g {p | ‖p.2‖ ≤ 1} :=
    (continuousOn_turn hUD hh hec fun p hp => hU0 _ (hmem p hp)).add (hμ.smul hUD)
  obtain ⟨X', hX'c, hX'in, hX'out⟩ := D.exists_replace 1 hX (fun _ => g)
    (fun i => hgc.mono fun p hp => hp.2)
    (fun _ t z => by simp only [g, D.periodic, hhper, heper, hμper])
    (fun i p hp _ => by rw [Fin.fin_one_eq_zero i]; exact hmatch p hp)
  refine ⟨X', fun x hx => ?_, fun x hxA hx => ?_, fun p hp => hX'in 0 p hp, fun p hp hh0 => ?_⟩
  · by_cases hc : x ∈ K.carrier
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hc
      rw [Fin.fin_one_eq_zero i, ← D.core]
      refine ContinuousAt.continuousWithinAt ?_
      show Tendsto X' (𝓝 (D 0 (t, 0))) (𝓝 (X' (D 0 (t, 0))))
      refine Tendsto.mono_left ?_ ((D.isOpenMap 0).nhds_le (t, 0))
      have hn : {p : ℝ × ℂ | ‖p.2‖ ≤ 1} ∈ 𝓝 ((t, 0) : ℝ × ℂ) :=
        mem_of_superset ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
          (show ‖((t, 0) : ℝ × ℂ).2‖ < 1 by simp)) fun p (hp : ‖p.2‖ < 1) => hp.le
      rw [tendsto_map'_iff, hX'in 0 _ (by simp)]
      exact (hgc.continuousAt hn).tendsto.congr'
        (Filter.mem_of_superset hn fun p hp => (hX'in 0 p hp).symm)
    · refine (hX'c x ⟨hx, hc⟩).mono_of_mem_nhdsWithin ?_
      rw [Set.sdiff_eq, inter_comm]
      exact inter_mem (mem_nhdsWithin_of_mem_nhds (K.isCompact_carrier.isClosed.isOpen_compl.mem_nhds hc))
        self_mem_nhdsWithin
  · by_cases hp : ∃ p : ℝ × ℂ, ‖p.2‖ ≤ 1 ∧ D 0 p = x
    · obtain ⟨p, hp, rfl⟩ := hp
      rw [hX'in 0 p hp]
      refine hmatch p (le_antisymm hp (not_lt.1 fun hlt =>
        hx (mem_iUnion.2 ⟨0, p, ⟨mem_univ _, mem_ball_zero_iff.2 hlt⟩, rfl⟩)))
    · simp only [not_exists, not_and] at hp
      exact hX'out x fun i p hp1 => by rw [Fin.fin_one_eq_zero i]; exact hp p hp1
  · have hu := hU0 _ (hmem p hp)
    rw [hX'in 0 p hp, linearIndependent_iff_planePart hu,
      planePart_turn_add_smul hu (he p hp).1]
    exact turn_ne_zero hu (he p hp).1 (he p hp).2 hh0

end Knot.Tube
