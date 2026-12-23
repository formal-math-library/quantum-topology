/-
Surfaces in a symplectisation with given braids as ends.
-/
import Canon.Lemmas.EmbeddedContact.FrameTurns
import Canon.Lemmas.EmbeddedContact.Index.Copy
import Canon.Lemmas.EmbeddedContact.Index.CylinderPoint
import Canon.Lemmas.EmbeddedContact.Index.EndTurns
import Canon.Lemmas.Manifold.PunctureHomotopy
import Mathlib.Topology.UniformSpace.OfCompactT2

/-!
# Braids as ends

A punctured surface that tends to covers of closed orbits at its punctures can be changed near them,
so that its slices there become given embedded braids.

## Main definitions

* `EmbeddedContact.braidPoint`: the points of a braid near a closed orbit.

## Main results

* `EmbeddedContact.Parametrisation.IsEnd.exists_braid`: a braid near an end.
* `EmbeddedContact.IsFramedSurface.exists_braid_ends`: the changed surface.
-/

universe u

open Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {Ψ : ℝ × ℂ → M} {γ : ℝ → M} {T θ₀ : ℝ} {m : ℕ} {σ : ℤˣ}

/-- The coordinate of the points on small circles about a puncture. -/
theorem eventually_chartAt_sub_endPoint (u : Parametrisation M) (p : u.Domain) (σ : ℤˣ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t : ℝ, chartAt ℂ p (u.endPoint p σ (r, t)) - chartAt ℂ p p =
      r * Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * t : ℝ) * Complex.I) := by
  have h1 := ((tendsto_circle (chartAt ℂ p p) σ).mono_right nhdsWithin_le_nhds).eventually
    ((chartAt ℂ p).open_target.mem_nhds ((chartAt ℂ p).map_source (mem_chart_source ℂ p)))
  rw [← principal_univ, eventually_prod_principal_iff] at h1
  filter_upwards [h1] with r h1 t
  rw [Parametrisation.endPoint, (chartAt ℂ p).right_inv (h1 t (mem_univ t)), add_sub_cancel_left]

/-- The point with the coordinate `q.2` across a closed orbit, over the angle on the orbit that the
`m`-fold cover gives to the argument of `q.1`. -/
def braidPoint (Ψ : ℝ × ℂ → M) (σ : ℤˣ) (m : ℕ) (θ₀ : ℝ) (q : ℂ × ℂ) : M :=
  (cylinderPoint Ψ (Complex.exp (2 * Real.pi * θ₀ * Complex.I) *
    (q.1 ^ m) ^ (-((σ : ℤ))), q.2)).2

theorem braidPoint_mul_exp (hΨ : ∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w)) {r : ℝ} (hr : 0 < r) (t : ℝ)
    (w : ℂ) : braidPoint Ψ σ m θ₀
      (r * Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * t : ℝ) * Complex.I), w) =
        Ψ (m * t + θ₀, w) := by
  have hσ : ((σ : ℤ) : ℂ) * ((σ : ℤ) : ℂ) = 1 := by exact_mod_cast Int.units_coe_mul_self σ
  have h1 : Complex.exp (2 * Real.pi * θ₀ * Complex.I) * ((r * Complex.exp
      (-((σ : ℤ) : ℂ) * (2 * Real.pi * t : ℝ) * Complex.I)) ^ m) ^ (-((σ : ℤ))) =
        Complex.exp ((-((σ : ℤ) * m * Real.log r) : ℝ) +
          (2 * Real.pi * (m * t + θ₀) : ℝ) * Complex.I) := by
    have h2 : (r : ℂ) = Complex.exp (Real.log r) := by
      rw [← Complex.ofReal_exp, Real.exp_log hr]
    conv_lhs => rw [h2]
    rw [← Complex.exp_add, ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (m * (2 * Real.pi * t) * Complex.I : ℂ) * hσ
  rw [braidPoint, h1, cylinderPoint_exp hΨ]
  refine congrArg (fun θ => Ψ (θ, w)) ?_
  rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.I_im]
  field_simp

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem contMDiffAt_braidPoint (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ)
    (hΨ1 : ∀ θ w, Ψ (θ + 1, w) = Ψ (θ, w)) {q : ℂ × ℂ} (hq : q.1 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 3) ∞ (braidPoint Ψ σ m θ₀) q := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => (q.1 ^ m) ^ (-((σ : ℤ)))) q := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · have h2 := (contDiffAt_inv (n := ∞) ℝ (pow_ne_zero m hq)).comp q (contDiffAt_fst.pow m)
      exact h2.congr_of_eventuallyEq (.of_forall fun x => by simp)
    · simpa using contDiffAt_fst.pow m
  have h2 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => (Complex.exp (2 * Real.pi * θ₀ * Complex.I) *
      (q.1 ^ m) ^ (-((σ : ℤ))), q.2)) q := (contDiffAt_const.mul h1).prodMk contDiffAt_snd
  have h3 := contMDiffAt_cylinderPoint (q := (Complex.exp (2 * Real.pi * θ₀ * Complex.I) *
      (q.1 ^ m) ^ (-((σ : ℤ))), q.2)) hΨ hΨ1
    (mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero _ (pow_ne_zero m hq)))
  exact (h3.comp q h2.contMDiffAt).snd

variable [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M}

/-- The points of a narrow tube are close to the points of the orbit in the same disc. -/
theorem IsOrbitTube.eventually_forall_pair_mem (hΨ : IsOrbitTube α γ T Ψ) {W : Set (M × M)}
    (hW : W ∈ 𝓝ˢ (diagonal M)) : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ θ, (Ψ (θ, 0), Ψ (θ, w)) ∈ W := by
  have h1 : Continuous fun q : ℂ × ℝ => (Ψ (q.2, 0), Ψ (q.2, q.1)) :=
    (hΨ.contMDiff.continuous.comp (by fun_prop)).prodMk (hΨ.contMDiff.continuous.comp (by fun_prop))
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := (0 : ℂ))
    (K := Icc (0 : ℝ) 1) (P := fun w θ => (Ψ (θ, 0), Ψ (θ, w)) ∈ W) fun θ _ =>
      h1.continuousAt.preimage_mem_nhds (mem_nhdsSet_iff_forall.1 hW _ rfl)] with w hw θ
  have h2 (w : ℂ) : Ψ (Int.fract θ, w) = Ψ (θ, w) := by
    have h3 : Function.Periodic (fun θ => Ψ (θ, w)) 1 := fun θ => hΨ.map_add_one θ w
    simpa [Int.self_sub_floor] using h3.sub_int_mul_eq (x := θ) ⌊θ⌋
  have h3 := hw (Int.fract θ) ⟨Int.fract_nonneg θ, (Int.fract_lt_one θ).le⟩
  rwa [h2, h2] at h3

variable [T2Space M] [CompactSpace M]

/-- **A braid near an end**: near the orbit of an end there is a surface whose slices are embedded
braids and whose points are close to those of the end. -/
theorem Parametrisation.IsEnd.exists_braid {u : Parametrisation M} [IsManifold 𝓘(ℝ, ℂ) ∞ u.Domain]
    {p : u.Domain} {C : Set M} (hα : IsContactForm o α) (h : u.IsEnd α p σ C m)
    (hγ : IsReebOrbit α γ T) (hC : range γ = C) (hΨ : IsOrbitTube α γ T Ψ) (c : ℂ) :
    ∃ (g : u.Domain → M) (θ₀ : ℝ), (∀ᶠ z in 𝓝[≠] p, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ g z) ∧
      (∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t : ℝ, g (u.endPoint p σ (r, t)) = Ψ (m * t + θ₀, c * (r *
        Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * t : ℝ) * Complex.I)))) ∧
      ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ z in 𝓝[≠] p, ((u.map z).2, g z) ∈ W := by
  obtain ⟨-, γ', T', c', hγ', hC', -, hW⟩ := h
  obtain ⟨rfl, a, ha⟩ := exists_eq_shift hα hγ hγ' (hC.trans hC'.symm)
  let g (z : u.Domain) : M := braidPoint Ψ σ m ((a + c') / T')
    (chartAt ℂ p z - chartAt ℂ p p, c * (chartAt ℂ p z - chartAt ℂ p p))
  have hg : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t : ℝ, g (u.endPoint p σ (r, t)) =
      Ψ (m * t + (a + c') / T', c * (r *
        Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * t : ℝ) * Complex.I))) := by
    filter_upwards [eventually_chartAt_sub_endPoint u p σ, self_mem_nhdsWithin] with r h1 hr t
    simp only [g, h1]
    exact braidPoint_mul_exp hΨ.map_add_one hr t _
  refine ⟨g, (a + c') / T', ?_, hg, fun W hW' => ?_⟩
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (chart_source_mem_nhds ℂ p)] with z hzp hz
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ p) z := contMDiffAt_extChartAt' hz
    have h2 : ContDiff ℝ ∞ fun ζ : ℂ => (ζ - chartAt ℂ p p, c * (ζ - chartAt ℂ p p)) := by fun_prop
    exact (contMDiffAt_braidPoint hΨ.contMDiff hΨ.map_add_one (sub_ne_zero.2 fun e => hzp
      ((chartAt ℂ p).injOn hz (mem_chart_source ℂ p) e))).comp z
        (h2.contMDiff.contMDiffAt.comp z h1)
  · let := uniformSpaceOfCompactR1 (γ := M)
    rw [nhdsSet_diagonal_eq_uniformity] at hW'
    obtain ⟨V, hV, hVW⟩ := comp_mem_uniformity_sets hW'
    rw [← nhdsSet_diagonal_eq_uniformity] at hV
    have h1 : Tendsto (fun q : ℝ × ℝ => c * (q.1 *
        Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * q.2 : ℝ) * Complex.I))) (𝓝[>] 0 ×ˢ ⊤)
          (𝓝 0) := by
      simpa using ((tendsto_circle 0 σ).mono_right nhdsWithin_le_nhds).const_mul c
    have h2 := h1.eventually (hΨ.eventually_forall_pair_mem hV)
    rw [← principal_univ, eventually_prod_principal_iff] at h2
    refine eventually_nhdsWithin_iff.2 (Parametrisation.eventually_of_endPoint σ ?_)
    filter_upwards [hg, hW V hV, h2] with r hg hW h2 t
    refine hVW ⟨_, hW t, ?_⟩
    rw [hg]
    have h3 := h2 t (mem_univ t) (m * t + (a + c') / T')
    rw [hΨ.map_zero] at h3
    convert h3 using 2
    rw [ha]
    congr 1
    have := hγ'.1.ne'
    field_simp
    ring

/-- **A framed surface with braids as ends**: the heights are changed to a function `h` with values
between minus one and one, and the projection is changed by a homotopy `F` near the punctures, so
that the slices near the ends are embedded braids. -/
theorem IsFramedSurface.exists_braid_ends {ψ : (x : M) → TangentSpace (𝓡 3) x}
    {u : Parametrisation M} (hα : IsContactForm o α) (hu : IsFramedSurface α ψ u)
    {σ : u.Domain → ℤˣ} {C : u.Domain → Set M} {m : u.Domain → ℕ}
    (hσ : ∀ p ∈ u.punctures, u.IsEnd α p (σ p) (C p) (m p)) {γ : u.Domain → ℝ → M}
    {T : u.Domain → ℝ} {Ψ : u.Domain → ℝ × ℂ → M} (hΨ : ∀ p ∈ u.punctures,
      IsReebOrbit α (γ p) (T p) ∧ range (γ p) = C p ∧ IsOrbitTube α (γ p) (T p) (Ψ p))
    (c : u.Domain → ℂ) : ∃ (h : u.Domain → ℝ) (F : ℝ × u.Domain → M) (θ₀ : u.Domain → ℝ),
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ h u.interior ∧ (∀ z ∈ u.interior, |h z| < 1) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ F (univ ×ˢ u.interior) ∧
      (∀ z, F (0, z) = (u.map z).2) ∧ ∀ p ∈ u.punctures,
        (∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t : ℝ, h (u.endPoint p (σ p) (r, t)) = (σ p : ℤ) * (1 - r) ∧
          F (1, u.endPoint p (σ p) (r, t)) = Ψ p (m p * t + θ₀ p, c p * (r *
            Complex.exp (-((σ p : ℤ) : ℂ) * (2 * Real.pi * t : ℝ) * Complex.I)))) ∧
        ∀ O ∈ 𝓝ˢ (C p), ∀ᶠ z in 𝓝[≠] p, ∀ t ∈ Icc (0 : ℝ) 1, F (t, z) ∈ O := by
  obtain ⟨hman, hcomp, hT2, hsm, -⟩ := hu
  have : IsManifold 𝓘(ℝ, ℂ) ∞ u.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real u.Domain
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun _ => 0, fun q => (u.map q.2).2, fun _ => 0, contMDiffOn_const, by simp,
      fun q => isEmptyElim (u.map q.2).2, fun _ => rfl, fun p => isEmptyElim (u.map p).2⟩
  have hg := fun p hp => (hσ p hp).exists_braid hα (hΨ p hp).1 (hΨ p hp).2.1 (hΨ p hp).2.2 (c p)
  choose! g θ₀ hgs hge hgW using hg
  obtain ⟨F, hF, hF0, hFp⟩ := Manifold.exists_homotopy_near_points (I := 𝓘(ℝ, ℂ))
    u.punctures.finite_toSet (contMDiff_snd.comp_contMDiffOn hsm) hgs hgW
  obtain ⟨h, hh, hh1, hhp⟩ := Manifold.exists_function_near_points (I := 𝓘(ℝ, ℂ))
    u.punctures.finite_toSet (k := fun p z => (σ p : ℤ) * (1 - ‖chartAt ℂ p z - chartAt ℂ p p‖))
    fun p hp => by
      have h1 : ContinuousAt (fun z => ‖chartAt ℂ p z - chartAt ℂ p p‖) p :=
        (((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).sub continuousAt_const).norm
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (chart_source_mem_nhds ℂ p),
        mem_nhdsWithin_of_mem_nhds (h1.eventually_lt_const (by simp : _ < (1 : ℝ)))]
        with z hzp hz hz1
      have h2 : chartAt ℂ p z - chartAt ℂ p p ≠ 0 := sub_ne_zero.2 fun e => hzp
        ((chartAt ℂ p).injOn hz (mem_chart_source ℂ p) e)
      have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ p) z := contMDiffAt_extChartAt' hz
      have h4 : ContDiffAt ℝ ∞ (fun ζ : ℂ => ((σ p : ℤ) : ℝ) * (1 - ‖ζ - chartAt ℂ p p‖))
          (chartAt ℂ p z) := contDiffAt_const.mul
        (contDiffAt_const.sub ((contDiffAt_id.sub contDiffAt_const).norm ℝ h2))
      refine ⟨h4.contMDiffAt.comp z h3, ?_⟩
      rw [abs_mul, ← Int.cast_abs, Int.isUnit_iff_abs_eq.1 (σ p).isUnit, Int.cast_one, one_mul,
        abs_of_pos (sub_pos.2 hz1)]
      exact sub_lt_self _ (norm_pos_iff.2 h2)
  refine ⟨h, F, θ₀, hh, hh1, hF, hF0, fun p hp => ⟨?_, fun O hO => ?_⟩⟩
  · filter_upwards [Parametrisation.eventually_endPoint (σ p) (hhp p hp),
      Parametrisation.eventually_endPoint (σ p) (hFp p hp).1, hge p hp,
      eventually_chartAt_sub_endPoint u p (σ p), self_mem_nhdsWithin] with r h1 h2 h3 h4 hr t
    refine ⟨?_, (h2 t).trans (h3 t)⟩
    rw [h1, h4, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp]
    simp
  · have hC : IsCompact (C p) := isCompact_of_mem_reebOrbits hα ⟨_, _, (hΨ p hp).1, (hΨ p hp).2.1⟩
    obtain ⟨O', hO', hCO', hO'O⟩ := mem_nhdsSet_iff_exists.1 hO
    obtain ⟨N, hN, hCN, hNO⟩ := normal_exists_closure_subset hC.isClosed hO' hCO'
    have h1 : {q : M × M | q.1 ∈ (closure N)ᶜ ∨ q.2 ∈ O'} ∈ 𝓝ˢ (diagonal M) :=
      ((isClosed_closure.isOpen_compl.preimage continuous_fst).union
        (hO'.preimage continuous_snd)).mem_nhdsSet.2 fun q (hq : q.1 = q.2) =>
          or_iff_not_imp_left.2 fun h => show q.2 ∈ O' from hq ▸ hNO (not_not.1 h)
    filter_upwards [(hFp p hp).2 _ h1, ((hσ p hp).tendsToEnd hα).near (hN.mem_nhdsSet.2 hCN)]
      with z hz hz' t ht
    exact hO'O ((hz t ht).resolve_left (not_not.2 (subset_closure (hz' t ht))))

end EmbeddedContact
