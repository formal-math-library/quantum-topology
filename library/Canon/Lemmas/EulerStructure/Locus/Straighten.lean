/-
A field straightened inside a solid torus, and a transverse field carried along.
-/
import Canon.Lemmas.EulerStructure.Locus.NullLoop
import Canon.Lemmas.EulerStructure.Locus.Transport
import Canon.Lemmas.EulerStructure.Locus.TubeReplace
import Mathlib.Topology.CompactOpen

/-!
# Straightening inside a solid torus

A field of non-zero vectors of space is deformed inside a solid torus to any field given on the
solid torus of radius `1 / 2`; a field independent of it on the torus is carried along.

## Main results

* `Knot.Tube.exists_straighten`: the deformation.
-/

open scoped RealInnerProductSpace Manifold ContDiff unitInterval Real
open Set Filter Topology Metric

noncomputable section

namespace Knot.Tube

open SmoothEulerStructure.Locus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] {l : Link (𝓡 3) M 1}

/-- **A straightened field.**  `U` is deformed inside the open solid torus to the field `E` on the
solid torus of radius `1 / 2`, and `W`, independent of `U` on the solid torus, is carried along. -/
theorem exists_straighten [T2Space M] (V : Tube l) {A : Set M} (hV : V.closedTube ⊆ A)
    {U W : M → E3} (hU : ContinuousOn U A) (hW : ContinuousOn W A) (hU0 : ∀ x ∈ A, U x ≠ 0)
    (hind : ∀ x ∈ V.closedTube, LinearIndependent ℝ ![U x, W x])
    {E : ℝ × ℂ → E3} (hE : Continuous E) (hEper : ∀ t z, E (t + 2 * π, z) = E (t, z))
    (hE0 : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → E p ≠ 0) :
    ∃ (H : ℝ × M → E3) (W' : M → E3), ContinuousOn H (Icc 0 1 ×ˢ A) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, H (s, x) ≠ 0) ∧ (∀ x ∈ A, H (0, x) = U x) ∧
      (∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 / 2 → H (1, V 0 (t, z)) = E (t, z)) ∧
      (∀ s, ∀ x ∈ A, x ∉ V.openTube → H (s, x) = U x) ∧
      ContinuousOn W' A ∧ (∀ x ∈ A, x ∉ V.openTube → W' x = W x) ∧
      ∀ x ∈ V.closedTube, LinearIndependent ℝ ![H (1, x), W' x] := by
  classical
  let cl : ℂ → ℂ := fun z => ((max 1 ‖z‖)⁻¹ : ℝ) • z
  have hcl : Continuous cl :=
    ((continuous_const.max continuous_norm).inv₀ fun z =>
      (lt_of_lt_of_le one_pos (le_max_left 1 ‖z‖)).ne').smul continuous_id
  have hcln : ∀ z, ‖cl z‖ ≤ 1 := fun z => by
    have h : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    simp only [cl, norm_smul, norm_inv, Real.norm_of_nonneg h.le]
    rw [← div_eq_inv_mul, div_le_one h]
    exact le_max_right _ _
  have hclid : ∀ {z : ℂ}, ‖z‖ ≤ 1 → cl z = z := fun {z} hz => by
    simp [cl, max_eq_left hz]
  have hmem : ∀ (t : ℝ) z, ‖z‖ ≤ 1 → V 0 (t, z) ∈ A := fun t z hz =>
    hV (mem_iUnion.2 ⟨0, (t, z), ⟨mem_univ _, mem_closedBall_zero_iff.2 hz⟩, rfl⟩)
  set Uv : ℝ × ℂ → E3 := fun p => U (V 0 (p.1, cl p.2)) with hUv
  have hUvc : Continuous Uv :=
    hU.comp_continuous ((V.continuous 0).comp (by fun_prop)) fun p => hmem _ _ (hcln _)
  have hUv0 : ∀ p, Uv p ≠ 0 := fun p => hU0 _ (hmem _ _ (hcln _))
  set Ev : ℝ × ℂ → E3 := fun p => E (p.1, cl p.2) with hEv
  have hEvc : Continuous Ev := hE.comp (by fun_prop)
  have hEv0 : ∀ p, Ev p ≠ 0 := fun p => hE0 _ (hcln _)
  have hUvp : ∀ t z, Uv (t + 2 * π, z) = Uv (t, z) := fun t z => by simp [Uv, V.periodic]
  obtain ⟨G, hG, hG0, hGp, hGl, hGr⟩ := exists_periodic_homotopy_const
    (c := fun t => Uv (t, 0)) (by fun_prop) (fun t => hUvp t 0) (fun t => hUv0 _)
    (p := Uv (0, 0)) (hUv0 _)
  obtain ⟨G', hG', hG'0, hG'p, hG'l, hG'r⟩ := exists_periodic_homotopy_const
    (c := fun t => Ev (t, 0)) (by fun_prop) (fun t => hEper t _) (fun t => hEv0 _)
    (p := Uv (0, 0)) (hUv0 _)
  let P : ℝ × ℝ × ℂ → E3 := fun q =>
    if q.1 ≤ 1 / 2 then
      (if q.1 ≤ 1 / 4 then Uv (q.2.1, (1 - 4 * q.1) • cl q.2.2) else G (4 * q.1 - 1, q.2.1))
    else
      (if q.1 ≤ 3 / 4 then G' (3 - 4 * q.1, q.2.1) else Ev (q.2.1, (4 * q.1 - 3) • cl q.2.2))
  have hP : Continuous P := by
    refine Continuous.if_le ?_ ?_ continuous_fst continuous_const fun q hq => ?_
    · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_fst continuous_const
        fun q hq => ?_
      rw [show (4 : ℝ) * q.1 - 1 = 0 by rw [hq]; norm_num, hGl _ _ le_rfl]
      norm_num [hq]
    · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_fst continuous_const
        fun q hq => ?_
      rw [show (3 : ℝ) - 4 * q.1 = 0 by rw [hq]; norm_num, hG'l _ _ le_rfl]
      norm_num [hq]
    · rw [if_neg (by rw [hq]; norm_num), if_pos (by rw [hq]; norm_num), hGr _ _ (by rw [hq]; norm_num),
        hG'r _ _ (by rw [hq]; norm_num)]
  have hP0 : ∀ q, P q ≠ 0 := fun q => by
    simp only [P]
    split_ifs <;> first | exact hUv0 _ | exact hG0 _ | exact hG'0 _ | exact hEv0 _
  have hPper : ∀ τ t z, P (τ, t + 2 * π, z) = P (τ, t, z) := fun τ t z => by
    simp only [P, hGp, hG'p, hUvp]
    split_ifs <;> first | rfl | exact hEper _ _
  let ψ : ℂ → ℝ := fun z => max 0 (min 1 (3 - 4 * ‖z‖))
  have hψ0 : ∀ {z : ℂ}, 3 / 4 ≤ ‖z‖ → ψ z = 0 := fun {z} hz =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hψ1 : ∀ {z : ℂ}, ‖z‖ ≤ 1 / 2 → ψ z = 1 := fun {z} hz => by
    simp only [ψ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  let g : ℝ × ℂ → C(I, E3) := fun p => ⟨fun s => P ((s : ℝ) * ψ p.2, p.1, p.2), by fun_prop⟩
  have hg : Continuous g :=
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      show Continuous fun q : (ℝ × ℂ) × I => P ((q.2 : ℝ) * ψ q.1.2, q.1.1, q.1.2)
      fun_prop)
  obtain ⟨F, hFc, hFin, hFout⟩ := V.exists_replace 1 (f := fun x => ContinuousMap.const I (U x))
    (A := A) (ContinuousMap.continuous_const'.comp_continuousOn hU) (fun _ => g)
    (fun _ => hg.continuousOn) (fun _ t z => ContinuousMap.ext fun s => hPper _ t z)
    (fun i p hp _ => ContinuousMap.ext fun s => by
      rw [Fin.fin_one_eq_zero i]
      simp [g, P, hψ0 (show 3 / 4 ≤ ‖p.2‖ by rw [hp]; norm_num), Uv, hclid hp.le])
  set H : ℝ × M → E3 := fun q => F q.2 (projIcc 0 1 zero_le_one q.1) with hH
  have hHc : ContinuousOn H (Icc 0 1 ×ˢ A) := by
    have h1 : ContinuousOn (fun q : ℝ × M => F q.2) (Icc 0 1 ×ˢ A) :=
      hFc.comp continuous_snd.continuousOn fun q hq => hq.2
    have h2 : Continuous fun q : ℝ × M => projIcc (0 : ℝ) 1 zero_le_one q.1 :=
      continuous_projIcc.comp continuous_fst
    exact (continuous_eval (F := C(I, E3)) (X := I) (Y := E3)).comp_continuousOn (h1.prodMk h2.continuousOn)
  have hHin : ∀ s (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
      H (s, V 0 p) = P ((projIcc 0 1 zero_le_one s : ℝ) * ψ p.2, p.1, p.2) := fun s p hp => by
    simp only [H, hFin 0 p hp]
    rfl
  have hHout : ∀ s, ∀ x ∈ A, x ∉ V.openTube → H (s, x) = U x := by
    intro s x _ hx
    by_cases h : ∃ p : ℝ × ℂ, ‖p.2‖ ≤ 1 ∧ V 0 p = x
    · obtain ⟨p, hp, rfl⟩ := h
      have h1 : ‖p.2‖ = 1 := le_antisymm hp (not_lt.1 fun hlt =>
        hx (mem_iUnion.2 ⟨0, p, ⟨mem_univ _, mem_ball_zero_iff.2 hlt⟩, rfl⟩))
      rw [hHin s p hp]
      simp [P, hψ0 (show 3 / 4 ≤ ‖p.2‖ by rw [h1]; norm_num), Uv, hclid hp]
    · simp only [not_exists, not_and] at h
      simp [H, hFout x fun i p hp => by rw [Fin.fin_one_eq_zero i]; exact h p hp]
  have hH0 : ∀ x ∈ A, H (0, x) = U x := fun x hx => by
    by_cases h : x ∈ V.openTube
    · obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 h
      rw [Fin.fin_one_eq_zero i, hHin 0 p (mem_ball_zero_iff.1 hp).le]
      simp [P, Uv, hclid (mem_ball_zero_iff.1 hp).le]
    · exact hHout 0 x hx h
  have hHne : ∀ s, ∀ x ∈ A, H (s, x) ≠ 0 := fun s x hx => by
    by_cases h : x ∈ V.openTube
    · obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 h
      rw [Fin.fin_one_eq_zero i, hHin s p (mem_ball_zero_iff.1 hp).le]
      exact hP0 _
    · exact hHout s x hx h ▸ hU0 x hx
  -- the transverse field
  have hK : IsCompact V.closedTube := V.isCompact_closedTube
  obtain ⟨S, hS, hSperp, hS0, hSeq⟩ := exists_transport hK (H := H)
    (hHc.mono (prod_mono subset_rfl hV)) (fun q hq => hHne _ _ (hV hq.2))
    (s := fun x => planePart (U x) (W x))
    (continuousOn_planePart (hU.mono hV) (hW.mono hV) fun x hx => hU0 x (hV hx))
    (fun x hx => by rw [hH0 x (hV hx)]; exact inner_planePart (hU0 x (hV hx)) _)
  let lam : M → ℝ := fun x => ⟪U x, W x⟫ / ‖U x‖ ^ 2
  have hlam : ContinuousOn lam A := (hU.inner hW).div (hU.norm.pow 2) fun x hx =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 (hU0 x hx))
  have hH1 : ContinuousOn (fun x => H (1, x)) A :=
    hHc.comp (Continuous.continuousOn (by fun_prop)) fun x hx => ⟨⟨zero_le_one, le_rfl⟩, hx⟩
  obtain ⟨W', hW'c, hW'in, hW'out⟩ := V.exists_replace 1 hW
    (fun _ p => S (V 0 p) + lam (V 0 p) • H (1, V 0 p))
    (fun i => by
      rw [Fin.fin_one_eq_zero i]
      have hmaps : MapsTo (V 0) {p : ℝ × ℂ | V 0 p ∈ A ∧ ‖p.2‖ ≤ 1} V.closedTube := fun p hp =>
        mem_iUnion.2 ⟨0, p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp.2⟩, rfl⟩
      exact ((hS.comp (V.continuous 0).continuousOn hmaps)).add
        ((hlam.comp (V.continuous 0).continuousOn fun p hp => hp.1).smul
          (hH1.comp (V.continuous 0).continuousOn fun p hp => hp.1)))
    (fun _ t z => by simp only [V.periodic])
    (fun i p hp hA => by
      rw [Fin.fin_one_eq_zero i] at hA ⊢
      have hx : V 0 p ∉ V.openTube := fun hm => by
        obtain ⟨j, q, ⟨-, hq⟩, e⟩ := mem_iUnion.1 hm
        rw [(V.injective e).2.1, mem_ball_zero_iff] at hq
        exact hq.ne hp
      rw [hSeq _ (mem_iUnion.2 ⟨0, p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp.le⟩, rfl⟩)
        (fun s _ => by rw [hHout s _ hA hx, hHout 0 _ hA hx]), hHout 1 _ hA hx]
      simp only [lam, planePart, sub_add_cancel])
  refine ⟨H, W', hHc, fun s _ => hHne s, hH0, fun t z hz => ?_, hHout, hW'c, fun x hxA hx => ?_,
    fun x hx => ?_⟩
  · rw [hHin 1 (t, z) (show ‖z‖ ≤ 1 by linarith)]
    norm_num [P, hψ1 hz, Ev, hclid (show ‖z‖ ≤ 1 by linarith)]
  · by_cases h : ∃ p : ℝ × ℂ, ‖p.2‖ ≤ 1 ∧ V 0 p = x
    · obtain ⟨p, hp, rfl⟩ := h
      rw [hW'in 0 p hp, hSeq _ (mem_iUnion.2 ⟨0, p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩, rfl⟩)
        (fun s _ => by rw [hHout s _ hxA hx, hHout 0 _ hxA hx]), hHout 1 _ hxA hx]
      simp only [lam, planePart, sub_add_cancel]
    · simp only [not_exists, not_and] at h
      exact hW'out x fun i p hp => by rw [Fin.fin_one_eq_zero i]; exact h p hp
  · obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hx
    have hxA := hV hx
    rw [Fin.fin_one_eq_zero i] at hx hxA ⊢
    have hne := hHne 1 _ hxA
    rw [hW'in 0 p (mem_closedBall_zero_iff.1 hp), linearIndependent_iff_planePart hne]
    have hn : ‖H (1, V 0 p)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hne)
    have e : planePart (H (1, V 0 p)) (S (V 0 p) + lam (V 0 p) • H (1, V 0 p)) = S (V 0 p) := by
      rw [planePart, inner_add_right, inner_smul_right, hSperp _ hx, zero_add,
        real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _ hn, add_sub_cancel_right]
    rw [e]
    exact hS0 _ hx ((linearIndependent_iff_planePart (hU0 _ hxA)).1 (hind _ hx))

end Knot.Tube
