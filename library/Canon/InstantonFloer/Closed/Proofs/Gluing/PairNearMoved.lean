/-
Paths near two trajectories stay so about nearby centres.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedNear
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeJets
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation

/-!
# Nearby centres of paths near two pieces

The derivatives of a trajectory in every order have bounded velocity, so the trajectory moved
in time by a small amount is near itself in every order, uniformly in time.  Hence paths near
two trajectories about given centres are near them about centres which differ by amounts
tending to zero.

## Main results

* `FarTopology.InstantonClosed.exists_norm_embed_sub_le_mul_abs`: trajectories are Lipschitz.
* `FarTopology.InstantonClosed.IsNearPieces.of_tendsto_centres`: nearby centres.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {α β α' β' : Form M} {A B : ℝ → Form M}

/-- **Trajectories are Lipschitz in every order**, uniformly in time. -/
theorem exists_norm_embed_sub_le_mul_abs (h : IsFlowLine P π α β A) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t s (ht : IsConnection (A t)) (hs : IsConnection (A s)),
      ‖(trivialScale e).embed n (formField e (A t) ht) -
        (trivialScale e).embed n (formField e (A s) hs)‖ ≤ C * |t - s| := by
  obtain ⟨C, hC, hle⟩ := exists_norm_embed_formField_le_sup (e := e) n
  obtain ⟨δ, hδ, hdec⟩ := (velocity_mem_sections h).2.2.2
  choose D hD using fun w => hdec 0 w
  obtain ⟨V, hV⟩ := ((List.finite_length_le (Fin 3) n).image fun w => |D w|).bddAbove
  have hA := isSmoothPath_of_isFlowLine h
  refine ⟨C * |V|, by positivity, fun t s ht hs => ?_⟩
  have hd : IsConnection (A t - A s) := isConnection_sub_base ht hs
  rw [← map_sub, show formField e (A t) ht - formField e (A s) hs =
    formField e (A t - A s) hd from toPair_injective (by
      rw [map_sub, toPair_formField, toPair_formField, toPair_formField, Prod.mk_sub_mk,
        sub_zero]), mul_assoc]
  refine hle _ hd _ (by positivity) fun w hw a x => ?_
  rw [Pi.sub_apply, iteratedDeriv_sub_apply e w (ht a).1 (hs a).1]
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
    (f := fun r => e.iteratedDeriv w (A r a) x)
    (fun r _ => (hasDerivAt_iteratedDeriv_family e (hA a) w r x).hasDerivWithinAt)
    (fun r _ => ?_) convex_univ (mem_univ s) (mem_univ t)
  have h1 : ‖e.iteratedDeriv w (fun y => deriv (fun u => A u a y) r) x‖ ≤
      D w * Real.exp (-δ * |r|) := (hD w r (mem_univ r) x).2 a
  refine h1.trans ?_
  calc D w * Real.exp (-δ * |r|) ≤ |D w| * 1 := mul_le_mul (le_abs_self _)
        (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg r])) (Real.exp_pos _).le (abs_nonneg _)
    _ ≤ |V| := by
      rw [mul_one]
      exact (hV (mem_image_of_mem _ hw)).trans (le_abs_self V)

/-- **Nearby centres.**  Paths near two trajectories are near them about centres which differ
from the given ones by amounts tending to zero. -/
theorem IsNearPieces.of_tendsto_centres {X : Type*} {l : Filter X} {a b a' b' : X → ℝ}
    {p : X → ℝ → Form M} (h : IsNearPieces e l a b A B p) (hA : IsFlowLine P π α β A)
    (hB : IsFlowLine P π α' β' B) (ha : Tendsto (fun x => a' x - a x) l (𝓝 0))
    (hb : Tendsto (fun x => b' x - b x) l (𝓝 0)) :
    IsNearPieces e l a' b' A B p := by
  intro n ρ ε hε
  obtain ⟨C, hC, hCA⟩ := exists_norm_embed_sub_le_mul_abs hA n
  obtain ⟨D, hD, hDB⟩ := exists_norm_embed_sub_le_mul_abs hB n
  have hsmall : ∀ {c : X → ℝ}, Tendsto c l (𝓝 0) → ∀ {r : ℝ}, 0 < r → ∀ᶠ x in l, |c x| ≤ r :=
    fun {c} hc {r} hr => (Metric.tendsto_nhds.1 hc r hr).mono fun x hx => by
      simpa using hx.le
  set r := min 1 (ε / 2 / (C + D + 1))
  have hr : 0 < r := lt_min one_pos (by positivity)
  have hrε : (C + D + 1) * r ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)).trans_eq ?_
    field_simp
  filter_upwards [h n (ρ + 1) (ε / 2) (half_pos hε), hsmall ha hr, hsmall hb hr]
    with x hx hax hbx
  have h1 : r ≤ 1 := min_le_left _ _
  rw [abs_le] at hax hbx
  refine ⟨fun t ht hp hAc => ?_, fun t ht hp hBc => ?_⟩
  · refine (norm_sub_le_norm_sub_add_norm_sub _
      ((trivialScale e).embed n (formField e (A (t - a x)) (hA.1 _))) _).trans ?_
    have g := hCA (t - a x) (t - a' x) (hA.1 _) hAc
    have g' : |t - a x - (t - a' x)| ≤ r := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [hx.1 t (by linarith) hp (hA.1 _)]
  · refine (norm_sub_le_norm_sub_add_norm_sub _
      ((trivialScale e).embed n (formField e (B (t - b x)) (hB.1 _))) _).trans ?_
    have g := hDB (t - b x) (t - b' x) (hB.1 _) hBc
    have g' : |t - b x - (t - b' x)| ≤ r := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [hx.2 t (by linarith) hp (hB.1 _)]

end FarTopology.InstantonClosed

end
