/-
The frame of a holomorphic curve at an end in a tube, in terms of a section of the contact planes.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.TubePotential
import Canon.Lemmas.EmbeddedContact.Nearby.TubeEnd
import Canon.Lemmas.FloerApplications.Taubes.Gluing.NearEnds

/-!
# Frames at an end and sections of the contact planes

In a tube about a closed orbit the frame of an end and a section of the contact planes are functions
of the time. The quotient of these is the limit of the frame of the curve in terms of the normal
part of the section.

## Main result

* `EmbeddedContact.IsTubeEnd.exists_frame_eq`
-/

universe u

open Complex EmbeddedContact.Ends FarFloer.Taubes Filter Manifold3 Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

/-- What holds on small circles about a puncture, uniformly in the angle, holds near it. -/
theorem eventually_of_endPoint_im {M : Type u} {v : Parametrisation M} {p : v.Domain} {s : ℤˣ}
    {P : v.Domain → ℝ → Prop} (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ, P (v.endPoint p s (r, t)) t) :
    ∀ᶠ z in 𝓝[≠] p, P z (endCoordinate v p s z).im := by
  have h1 : Tendsto (fun z => Real.exp (-(2 * Real.pi * (s : ℤ) * (endCoordinate v p s z).re)))
      (𝓝[≠] p) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun z => Real.exp_pos _⟩
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (((tendsto_re_endCoordinate p s).const_mul_atTop Real.two_pi_pos).congr fun z => ?_)
    exact (mul_assoc _ _ _).symm
  filter_upwards [h1.eventually h, self_mem_nhdsWithin, nhdsWithin_le_nhds
    ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))] with z h2 h3 h4
  have h5 := h2 (endCoordinate v p s z).im
  rwa [show v.endPoint p s (Real.exp (-(2 * Real.pi * (s : ℤ) * (endCoordinate v p s z).re)),
    (endCoordinate v p s z).im) = z from endMap_endCoordinate s h4 h3] at h5

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {σ : v.Domain → ℤˣ}
  {e : v.Domain → ℝ × Space} {Ψ : ℝ × ℂ → M} {c θ : ℝ} {u : ℝ → ℂ} {p : v.Domain}

/-- **The frame of an end** in terms of the section `χ` of the contact planes, which is `b` in the
discs of the tube. -/
theorem IsTubeEnd.exists_frame_eq [T2Space M] (h : IsTubeEnd α J v σ e Ψ c θ u p)
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (hv : v.IsCurve α J)
    (hp : p ∈ v.punctures) {m : ℕ} (hi : v.IsEnd α p (σ p) (range fun t => Ψ (t, 0)) m)
    (hΨJ : ∀ (t : ℝ) (w : ℂ), J (Ψ (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, w)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, I * w)) {χ : (x : M) → TangentSpace (𝓡 3) x}
    (hχ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, χ x⟩ : TangentBundle (𝓡 3) M))
    (hχα : IsFrameOn α χ (range fun t => Ψ (t, 0))) (hχ0 : ∀ x, α x (fun _ => χ x) = 0)
    {b : ℝ → ℂ} (hb1 : ∀ t, ‖b t‖ = 1) (hb : ∀ t, modelDeriv Ψ (t, 0) (0, b t) = χ (Ψ (t, 0))) :
    ∃ W : v.Domain → ℂ, (∀ᶠ z in 𝓝[≠] p, e z = complexLine α J (v.map z).2
        (normalPart α J v z (0, χ (v.map z).2)) (W z)) ∧
      Tendsto (fun z => let t := (endCoordinate v p (σ p) z).im
        W z - conj (b (c * t + θ)) * u t) (𝓝[≠] p) (𝓝 0) := by
  have : T2Space v.Domain := hv.2.1
  obtain ⟨hW, ψ, k, b', hψ, hframe, hb', hu⟩ := h
  let q (y : M) : ℂ := frameCoord α J χ y (ψ y)
  have hq (t : ℝ) : q (Ψ (t, 0)) = conj (b t) * b' t := by
    have h1 : ψ (Ψ (t, 0)) = frameVector J χ (Ψ (t, 0)) (conj (b t) * b' t) := by
      rw [frameVector_axis hΨJ (hb t), ← mul_assoc, mul_conj', hb1, ← hb']
      exact congrArg (fun w => modelDeriv Ψ (t, 0) (0, w)) (by simp)
    change frameCoord α J χ (Ψ (t, 0)) (ψ (Ψ (t, 0))) = _
    rw [h1]
    exact frameCoord_frameVector hα hJ hχα (mem_range_self t) _
  have hqc : Tendsto (fun z => q (v.map z).2 -
      q (Ψ (c * (endCoordinate v p (σ p) z).im + θ, 0))) (𝓝[≠] p) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => eventually_of_endPoint_im (s := σ p)
      (P := fun z t => dist (q (v.map z).2 - q (Ψ (c * t + θ, 0))) 0 < ε)
      ((hW {y | y.2 ∈ (range fun t => Ψ (t, 0)) → dist (q y.1 - q y.2) 0 < ε} ?_).mono
        fun r hr t => hr t (mem_range_self _))
    refine mem_nhdsSet_iff_forall.2 ?_
    rintro ⟨y, y'⟩ (rfl : y = y')
    by_cases hC : y ∈ range fun t => Ψ (t, 0)
    · have h1 : ContinuousAt q y := (continuousWithinAt_univ _ _).1
        (continuousWithinAt_frameCoord hα hJ (f := id) hχ.continuous.continuousWithinAt
          hψ.contMDiff.continuous.continuousWithinAt (hχα y hC))
      have h2 : ContinuousAt (fun y : M × M => q y.1 - q y.2) (y, y) :=
        (h1.comp (x := (y, y)) continuousAt_fst).sub (h1.comp (x := (y, y)) continuousAt_snd)
      have h3 := Metric.tendsto_nhds.1 (h2.tendsto.trans_eq (congrArg 𝓝 (sub_self (q y)))) ε hε
      exact h3.mono fun y hy _ => hy
    · have h0 := (isCompact_of_mem_reebOrbits hα hi.mem_reebOrbits).isClosed
      have h1 := h0.isOpen_compl.mem_nhds hC
      exact ((continuous_snd.tendsto (y, y)).eventually h1).mono fun y hy hy' => (hy hy').elim
  refine ⟨fun z => q (v.map z).2 * endTurn v p (σ p) (k p) z, ?_, ?_⟩
  · filter_upwards [hframe.eventually_eq p hp, eventually_section_ne_zero hα hJ hχ hχ0 hi hχα,
      eventually_mem_interior p] with z h1 h2 h3
    have h4 : ψ (v.map z).2 = frameVector J χ (v.map z).2 (q (v.map z).2) :=
      (frameVector_frameCoord hα hJ (C := {(v.map z).2}) (by rintro _ rfl; exact ⟨hχ0 _, h2⟩) rfl
        (hψ.contact_apply _)).symm
    have h5 : ((0, ψ (v.map z).2) : ℝ × Space) =
        complexLine α J (v.map z).2 (0, χ (v.map z).2) (q (v.map z).2) := by
      rw [← frameMap_eq_complexLine (hχ0 _)]
      exact Prod.ext (by simp [FarFloer.Taubes.frameMap]) h4
    refine h1.trans ((congrArg (fun w => complexLine α J (v.map z).2 (normalPart α J v z w)
      (endTurn v p (σ p) (k p) z)) h5).trans ?_)
    rw [normalPart_complexLine hα hJ (hv.2.2.2.2.2.1 z h3), complexLine_complexLine hα hJ, mul_comm]
  · refine squeeze_zero_norm (fun z => le_of_eq ?_) (hqc.norm.trans_eq (by rw [norm_zero]))
    have h1 : exp (2 * Real.pi * k p * (endCoordinate v p (σ p) z).im * I) =
      endTurn v p (σ p) (k p) z := rfl
    dsimp only
    rw [hu, hq, h1, ← mul_assoc, ← sub_mul, norm_mul, norm_endTurn, mul_one]

end EmbeddedContact
