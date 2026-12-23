/-
Loops near the centre of a cap are null in the side.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.MovingDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandSide
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler

/-!
# Loops near the centre of a cap

When the core of a band of a level surface lies on a simply connected collared set of the side, the
loops of the band that stay near the core are null in the side.

## Main results

* `CyclicSurgery.homotopic_circleCurve_of_loops`
* `CyclicSurgery.LevelSide.exists_nhd_centre`
-/

noncomputable section

open Set Metric Function Topology Canon
open scoped Manifold ContDiff Real

namespace CyclicSurgery

/-- Loops that are homotopic through loops trace homotopic closed curves. -/
theorem homotopic_circleCurve_of_loops {Y : Type*} [TopologicalSpace Y] {x y : Y} {p : Path x x}
    {q : Path y y} (H : C(unitInterval × unitInterval, Y)) (h0 : ∀ t, H (0, t) = p t)
    (h1 : ∀ t, H (1, t) = q t) (hloop : ∀ s, H (s, 1) = H (s, 0)) :
    p.circleCurve.Homotopic q.circleCurve := by
  have hq : IsQuotientMap fun w : unitInterval × unitInterval =>
      (w.1, Circle.exp (2 * π * w.2)) :=
    IsQuotientMap.of_surjective_continuous
      (Function.surjective_id.prodMap surjective_exp_two_pi) (by fun_prop)
  let l : ∀ s, Path (H (s, 0)) (H (s, 0)) := fun s =>
    ⟨⟨fun t => H (s, t), by fun_prop⟩, rfl, hloop s⟩
  have hG : ∀ w : unitInterval × unitInterval,
      (l w.1).circleCurve (Circle.exp (2 * π * w.2)) = H w := fun w => Path.circleCurve_exp _ _
  refine ⟨⟨⟨fun w => (l w.1).circleCurve w.2, hq.continuous_iff.2 ?_⟩, fun z => ?_, fun z => ?_⟩⟩
  · exact H.continuous.congr fun w => (hG w).symm
  · obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
    exact (hG (0, t)).trans ((h0 t).trans (p.circleCurve_exp t).symm)
  · obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
    exact (hG (1, t)).trans ((h1 t).trans (q.circleCurve_exp t).symm)

namespace LevelSide

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : ClosedOrientedManifold 2} {P : Set S.carrier} (L : LevelSide S P N)

/-- A loop near the centre of a cap is null in the side. -/
theorem exists_nhd_centre (C : TwoSidedCut L.side) [SimplyConnectedSpace C.surface]
    {e : ℝ × ℝ → S.carrier} (he : IsAnnularBand (𝓡 2) e)
    (hcore : ∀ t, ∃ h : e (t, 0) ∈ (Pᶜ : Set S.carrier), L.inclusion ⟨_, h⟩ ∈ C.surface) :
    ∃ ε > 0, ∀ {x : (Pᶜ : Set S.carrier)} (l : Path x x)
      (v : C(unitInterval, {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0})), v 1 = v 0 →
      (∀ t, ‖(v t).1‖ < ε ∧ (l t : S.carrier) = bandPolar e (v t).1) →
        (l.map L.inclusion.continuous).Homotopic (Path.refl (L.inclusion x)) := by
  obtain ⟨b, hb, hbe⟩ := he.exists_isOpenEmbedding_circle
  have hzero : ∀ u : Circle, ∃ h : b (u, 0) ∈ (Pᶜ : Set S.carrier),
      L.inclusion ⟨_, h⟩ ∈ C.surface := fun u => by
    obtain ⟨t, rfl⟩ := surjective_exp_two_pi u
    obtain ⟨h, hC⟩ := hcore t
    exact ⟨(hbe t 0).symm ▸ h, by convert hC using 3; exact hbe t 0⟩
  obtain ⟨U, O, -, hO, hU, h0, hUO⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : ℝ))) (L.finite.isClosed.isOpen_compl.preimage hb.continuous)
    (fun q hq => by
      obtain ⟨u, s⟩ := q
      obtain rfl : s = 0 := hq.2
      exact (hzero u).1)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO 0 (h0 rfl)
  refine ⟨ε, hε, fun {x} l v hv01 hlv => ?_⟩
  let ι : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hn : ∀ t, ι (v t).1 / (‖(v t).1‖ : ℂ) ∈ sphere (0 : ℂ) 1 := fun t => by
    rw [mem_sphere_zero_iff_norm, norm_div, LinearIsometryEquiv.norm_map, Complex.norm_real,
      norm_norm, div_self (norm_ne_zero_iff.2 (v t).2)]
  let u : C(unitInterval, Circle) := ⟨fun t => ⟨ι (v t).1 / (‖(v t).1‖ : ℂ), hn t⟩,
    Continuous.subtype_mk (Continuous.div₀ (by fun_prop) (by fun_prop) fun t =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (v t).2)) hn⟩
  have hlu : ∀ t, (l t : S.carrier) = b (u t, ‖(v t).1‖) := fun t => by
    rw [(hlv t).2, bandPolar, ← hbe]
    refine congrArg (fun w => b (w, ‖(v t).1‖)) (Subtype.ext ?_)
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.coe_exp]
    show _ = ι (v t).1 / (‖(v t).1‖ : ℂ)
    rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (v t).2)), mul_comm,
      ← ι.norm_map]
    exact Complex.norm_mul_exp_arg_mul_I _
  -- the loop slides to the rim
  have hmem : ∀ s t : unitInterval, b (u t, (1 - (s : ℝ)) * ‖(v t).1‖) ∈ (Pᶜ : Set S.carrier) :=
    fun s t => hUO (show (u t, _) ∈ U ×ˢ O from ⟨hU (mem_univ _), hball <| by
      rw [mem_ball_zero_iff, norm_mul, norm_norm,
        Real.norm_of_nonneg (sub_nonneg.2 s.2.2)]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ s.2.1))
        (hlv t).1⟩)
  let H : C(unitInterval × unitInterval, (Pᶜ : Set S.carrier)) :=
    ⟨fun q => ⟨b (u q.2, (1 - (q.1 : ℝ)) * ‖(v q.2).1‖), hmem q.1 q.2⟩,
      (hb.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hu : u 1 = u 0 := Subtype.ext (by
    show ι (v 1).1 / _ = ι (v 0).1 / _
    rw [hv01])
  let m : Path (⟨L.inclusion ⟨b (u 0, 0), (hzero _).1⟩, (hzero _).2⟩ : C.surface)
      ⟨L.inclusion ⟨b (u 0, 0), (hzero _).1⟩, (hzero _).2⟩ :=
    { toFun := fun t => ⟨L.inclusion ⟨b (u t, 0), (hzero _).1⟩, (hzero _).2⟩
      continuous_toFun := (L.inclusion.continuous.comp
        ((hb.continuous.comp (by fun_prop)).subtype_mk _)).subtype_mk _
      source' := rfl
      target' := by simp only [hu] }
  refine homotopic_refl_of_nullhomotopic_circleCurve ?_
  obtain ⟨c, hc⟩ := nullhomotopic_circleCurve ((SimplyConnectedSpace.paths_homotopic m
    (Path.refl _)).map (⟨Subtype.val, continuous_subtype_val⟩ : C(C.surface, L.side)))
  refine ⟨c, ContinuousMap.Homotopic.trans
    (homotopic_circleCurve_of_loops (L.inclusion.comp H) (fun t => ?_) (fun t => ?_)
      fun s => ?_) hc⟩
  · exact congrArg L.inclusion (Subtype.ext (by simp [H, hlu]))
  · exact congrArg L.inclusion (Subtype.ext (by simp [H]))
  · refine congrArg L.inclusion (Subtype.ext ?_)
    simp [H, hu, hv01]

end LevelSide

end CyclicSurgery

end
