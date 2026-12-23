/-
Tests of the extended Rogers dilogarithm of flattenings and of oriented hyperbolic manifolds.
-/
import Canon.FiniteTypeFoundations.ComplexVolume
import Canon.Hyperbolic.ChernSimons.Sanity
import Canon.Hyperbolic.SimplexSign
import Canon.Lemmas.ExtendedBloch.RegulatorHom
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.ExtendedRogers
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.OrientedQuotient
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.PositiveOriented
import Canon.Lemmas.FiniteTypeFoundations.RefinedBlochInvariant.Existence
import Canon.Lemmas.FiniteTypeFoundations.WhiteheadTriangulation.DegreeOne
import Canon.Lemmas.FiniteTypeFoundations.WhiteheadTriangulation.Orientation
import Canon.Lemmas.Hyperbolic.CuspTorus
import Canon.Lemmas.Hyperbolic.SiteCells.ParabolicCentres
import Canon.Lemmas.Hyperbolic.Whitehead.Volume
import Canon.Lemmas.StateIntegral.Volume
import Canon.RingTheory.KTheory.FlattenedBloch.Sanity
import Canon.StateIntegral.Dilogarithm

/-!
# Tests of the notions of the complex volume formula

* `continuousAt_extendedRogers`: the value is continuous in the two log-parameters, across both
  cuts and between the sheets, so at a real shape it is the limit from non-real shapes.
* `tendsto_extendedRogers_below`: on `(1, ∞)` it is the limit from below on the same sheet.
* `extendedRogers_fiveTerm`: the functional equation on every lifted five-term configuration, of
  any parities; `extendedRogers_transfer`: the transfer relation.
* `extendedRogers_add_one_sub`, `extendedRogers_half`, `extendedRogers_sixth`,
  `extendedRogers_figureEight`: values; `extendedRogers_two_ne`: modulo `π²`, not half of it.
* `exp_logParam_two_ne`, `extendedRogers_relabel_sixth`: the parity at `02`, `13`, and why vertex
  orders must agree on common faces.
* `extendedRogers_eq_rogers`: agreement with the map on flattenings of even parities;
  `extendedRogers_eq_rogersDilogAt`: agreement with the dilogarithm of the state integrals.
* `isOrientedUniformisation_euclidean`, `IsOrientedUniformisation.not_neg`,
  `IsOrientedUniformisation.mirror`, `IsOrientedUniformisation.isOriented`: the orientation of a
  hyperbolic structure, which makes its group one of Möbius transformations.
* `isOrientedUniformisation_whitehead`, `sum_extendedRogers_whitehead`: the complement of the
  Whitehead link is an example of finite volume, and the real part of its sum of values is
  `-π²/4`.
-/

noncomputable section

open Complex Filter Set
open scoped ContDiff Manifold Real Topology

namespace FiniteTypeFoundations.ComplexVolumeSanity

open FlattenedBloch RogersSheets

/-- The extended Rogers dilogarithm is continuous in the two log-parameters. -/
theorem continuousAt_extendedRogers (F : Flattening) :
    Tendsto extendedRogers
      ((𝓝 (F.logParam 0, F.logParam 1)).comap
        fun G : Flattening => (G.logParam 0, G.logParam 1))
      (𝓝 (extendedRogers F)) :=
  FiniteTypeFoundations.continuousAt_extendedRogers F

/-- Flattenings of non-real shape lie arbitrarily near a flattening of real shape. -/
theorem nonReal_neBot (F : Flattening) (hF : F.z.1.im = 0) :
    ((𝓝 (F.logParam 0, F.logParam 1)).comap
        fun G : Flattening => (G.logParam 0, G.logParam 1)) ⊓
      𝓟 {G | G.z.1.im ≠ 0} ≠ ⊥ :=
  FiniteTypeFoundations.nonReal_neBot F hF

/-- On the cut `(1, ∞)` the value is the limit from the lower half-plane on the same sheet. -/
theorem tendsto_extendedRogers_below (z : PreBloch.Shape) (hz : z.1.im = 0) (hx : 1 < z.1.re)
    (p q : ℤ) (G : ℝ → Flattening)
    (hG : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (G ε).z.1 = z.1 - ε * I ∧ (G ε).p = p ∧ (G ε).q = q) :
    Tendsto (fun ε => extendedRogers (G ε)) (𝓝[>] 0) (𝓝 (extendedRogers ⟨z, p, q⟩)) := by
  refine (continuousAt_extendedRogers ⟨z, p, q⟩).comp (tendsto_comap_iff.2 ?_)
  have hre : 0 < z.1.re := by linarith
  have h0 : Tendsto (fun ε : ℝ => z.1 - ε * I) (𝓝[>] 0) (𝓝 z.1) := by
    simpa using ((by fun_prop : Continuous fun ε : ℝ => z.1 - ε * I).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hl0 : Tendsto (fun ε : ℝ => log (z.1 - ε * I)) (𝓝[>] 0) (𝓝 (log z.1)) :=
    h0.clog (mem_slitPlane_iff.2 (Or.inl hre))
  have hl1 : Tendsto (fun ε : ℝ => log (1 - (z.1 - ε * I))) (𝓝[>] 0) (𝓝 (log (1 - z.1))) := by
    refine (continuousWithinAt_log_of_re_neg_of_im_zero (z := 1 - z.1) (by simpa using hx)
      (by simp [hz])).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (h0.const_sub 1) ?_)
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simpa [hz] using hε.le
  refine ((hl0.add_const (p * π * I)).prodMk_nhds (hl1.neg.add_const (q * π * I))).congr' ?_
  filter_upwards [hG] with ε hε
  simp [Flattening.logParam, hε.1, hε.2.1, hε.2.2]

/-- The functional equation: the alternating sum over a lifted five-term configuration, whatever
the parities, vanishes modulo `π²`. -/
theorem extendedRogers_fiveTerm (F : Fin 5 → Flattening) (hF : IsLiftedFiveTerm F) :
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • extendedRogers (F i) = 0 :=
  FiniteTypeFoundations.extendedRogers_fiveTerm F hF

/-- The transfer relation is a functional equation. -/
theorem extendedRogers_transfer (z : PreBloch.Shape) (p q p' q' : ℤ) :
    extendedRogers ⟨z, p, q⟩ + extendedRogers ⟨z, p', q'⟩ =
      extendedRogers ⟨z, p, q'⟩ + extendedRogers ⟨z, p', q⟩ := by
  simp only [extendedRogers, ← QuotientAddGroup.mk_add]
  congr 1
  ring

/-- The reflection: `R (z; p, q) + R (1 - z; -q, -p) = -π²/6` between the two cuts. -/
theorem extendedRogers_add_one_sub (z : PreBloch.Shape) (hz : z.1 ∈ slitPlane)
    (hz' : 1 - z.1 ∈ slitPlane) (p q : ℤ) :
    extendedRogers ⟨z, p, q⟩ +
        extendedRogers ⟨⟨1 - z.1, sub_ne_zero.2 z.2.2.symm, fun h => z.2.1 (sub_eq_self.1 h)⟩,
          -q, -p⟩ =
      QuotientAddGroup.mk (-((π : ℂ) ^ 2 / 6)) := by
  rw [extendedRogers, extendedRogers, ← QuotientAddGroup.mk_add,
    ← principal_add_principal_one_sub hz hz']
  simp only [RogersSheets.principal, sub_sub_cancel, Int.cast_neg]
  congr 1
  ring

/-- At `1/2` twice the principal value is `-π²/6`, so the value is not zero. -/
theorem extendedRogers_half :
    let h : Flattening := ⟨⟨1 / 2, by norm_num, by norm_num⟩, 0, 0⟩
    extendedRogers h + extendedRogers h = QuotientAddGroup.mk (-((π : ℂ) ^ 2 / 6)) ∧
      extendedRogers h ≠ 0 := by
  intro h
  have hs : (1 / 2 : ℂ) ∈ slitPlane := by rw [mem_slitPlane_iff]; norm_num
  have he : extendedRogers h + extendedRogers h = QuotientAddGroup.mk (-((π : ℂ) ^ 2 / 6)) := by
    have := extendedRogers_add_one_sub h.z hs (by norm_num; simpa using hs) 0 0
    simpa [h, show (1 : ℂ) - 2⁻¹ = 2⁻¹ by norm_num] using this
  refine ⟨he, fun h0 => ?_⟩
  rw [h0, add_zero, eq_comm, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at he
  obtain ⟨n, hn⟩ := he
  rw [zsmul_eq_mul] at hn
  have hpi : (π : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 Real.pi_ne_zero)
  have h6 : ((6 * n : ℤ) : ℂ) = (-1 : ℤ) := by
    push_cast
    exact mul_right_cancel₀ hpi (by linear_combination 6 * hn)
  have : 6 * n = -1 := Int.cast_injective h6
  omega

/-- The value is known modulo `π²` and no less: at the shape `2` the first integer `1` moves it by
half of `π²`. -/
theorem extendedRogers_two_ne :
    let z : PreBloch.Shape := ⟨2, by norm_num, by norm_num⟩
    extendedRogers ⟨z, 1, 0⟩ ≠ extendedRogers ⟨z, 0, 0⟩ := fun h => by
  rw [extendedRogers, extendedRogers, QuotientAddGroup.eq_iff_sub_mem,
    AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨n, hn⟩ := h
  rw [zsmul_eq_mul, show (1 : ℂ) - 2 = -1 by norm_num, log_neg_one] at hn
  have hpi : (π : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 Real.pi_ne_zero)
  have h2 : ((2 * n : ℤ) : ℂ) = (-1 : ℤ) := by
    push_cast at hn ⊢
    exact mul_right_cancel₀ hpi (by linear_combination 2 * hn + (π : ℂ) ^ 2 * I_sq)
  have : 2 * n = -1 := Int.cast_injective h2
  omega

/-- The shape of the regular ideal tetrahedron. -/
def sixth : PreBloch.Shape :=
  ⟨Complex.exp (π * I / 3), exp_ne_zero _, fun h => exp_ne_zero (-(π : ℂ) * I / 3) (by
    rw [← one_sub_exp_pi_div_three_mul_I, h, sub_self])⟩

/-- The shape of the regular ideal tetrahedron with the opposite vertex order. -/
def fiveSixths : PreBloch.Shape :=
  ⟨Complex.exp (-(π : ℂ) * I / 3), exp_ne_zero _, fun h => exp_ne_zero ((π : ℂ) * I / 3) (by
    have := one_sub_exp_pi_div_three_mul_I
    rw [h] at this
    linear_combination -this)⟩

/-- The values at the regular shape: real part `(2p - 2q - 1) π²/12`, imaginary part the volume
of the regular ideal tetrahedron, for every flattening. -/
theorem extendedRogers_sixth (p q : ℤ) :
    extendedRogers ⟨sixth, p, q⟩ = QuotientAddGroup.mk ((2 * p - 2 * q - 1) * (π : ℂ) ^ 2 / 12 +
      I * (Hyperbolic.figureEightVolume 0 / 2 : ℝ)) := by
  have hπ := Real.pi_pos
  have hre : ((dilog (Complex.exp (π * I / 3))).re : ℂ) = (π : ℂ) ^ 2 / 36 := by
    rw [show (π : ℂ) * I / 3 = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring,
      dilog_exp_mul_I_re (by positivity) (by linarith)]
    push_cast
    ring
  rw [extendedRogers]
  simp only [sixth]
  rw [one_sub_exp_pi_div_three_mul_I, log_exp (by simp; linarith) (by simp; linarith),
    log_exp (by simp; linarith) (by simp; linarith),
    ← two_mul_im_dilog_eq_figureEightVolume]
  nth_rw 1 [← re_add_im (dilog _)]
  rw [hre]
  congr 1
  push_cast
  linear_combination ((π : ℂ) ^ 2 * (-1 / 18 + ((q : ℂ) - p) / 6)) * I_sq

/-- The parity at the edges `02`, `13` is `p + q + 1`: taken as `-p - q`, or as `p + q`, it would
contradict the edge equations, as `exp w₂` is never `(-1)^(p+q)` times the shape `1 - 1/z` there. -/
theorem exp_logParam_two_ne (F : Flattening) :
    exp (F.logParam 2) ≠ (-1 : ℂ) ^ (F.p + F.q : ZMod 2).val * (1 - F.z.1⁻¹) := by
  have h : F.parity 2 = (F.p + F.q : ZMod 2) + 1 := rfl
  have hz : 1 - F.z.1⁻¹ ≠ 0 := sub_ne_zero.2 fun e => F.z.2.2 (inv_eq_one.1 e.symm)
  rw [FlattenedBlochSanity.exp_logParam F 2, h]
  intro e
  have e' := mul_right_cancel₀ hz e
  rcases FlattenedBlochSanity.two_cases (F.p + F.q : ZMod 2) with ha | ha <;>
    norm_num [ha, show (1 + 1 : ZMod 2) = 0 from rfl, ZMod.val_one] at e'

/-- Why vertex orders agree on common faces: the cyclic relabelling of one regular tetrahedron
keeps its shape and permutes its log-parameters cyclically, so keeps every edge and path
condition, but moves its value by `(3q + 1) π²/6`, never a multiple of `π²`. -/
theorem extendedRogers_relabel_sixth (p q : ℤ) :
    let F : Flattening := ⟨sixth, p, q⟩
    let G : Flattening := ⟨sixth, q, -p - q - 1⟩
    (G.logParam 0 = F.logParam 1 ∧ G.logParam 1 = F.logParam 2 ∧ G.logParam 2 = F.logParam 0) ∧
      extendedRogers G ≠ extendedRogers F := by
  intro F G
  have hπ := Real.pi_pos
  have l₀ : log sixth.1 = π * I / 3 := log_exp (by simp; linarith) (by simp; linarith)
  have l₁ : log (1 - sixth.1) = -(π : ℂ) * I / 3 := by
    simp only [sixth, one_sub_exp_pi_div_three_mul_I]
    exact log_exp (by simp; linarith) (by simp; linarith)
  refine ⟨⟨?_, ?_, ?_⟩, fun h => ?_⟩
  · simp [F, G, Flattening.logParam, l₀, l₁]; ring
  · simp [F, G, Flattening.logParam, l₀, l₁]; ring
  · simp [F, G, Flattening.logParam, l₀, l₁]; ring
  · rw [extendedRogers_sixth, extendedRogers_sixth, QuotientAddGroup.eq_iff_sub_mem,
      AddSubgroup.mem_zmultiples_iff] at h
    obtain ⟨n, hn⟩ := h
    rw [zsmul_eq_mul] at hn
    push_cast at hn
    have hpi : (π : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 Real.pi_ne_zero)
    have h6 : ((6 * n : ℤ) : ℂ) = ((3 * q + 1 : ℤ) : ℂ) := by
      push_cast
      exact mul_right_cancel₀ hpi (by linear_combination 6 * hn)
    have : 6 * n = 3 * q + 1 := Int.cast_injective h6
    omega

/-- The two flattened tetrahedra of the figure-eight knot complement, with their signs, sum to
`i` times its volume: no real part, as the Chern–Simons invariant vanishes. -/
theorem extendedRogers_figureEight :
    extendedRogers ⟨sixth, 0, -1⟩ - extendedRogers ⟨fiveSixths, 0, 1⟩ =
        QuotientAddGroup.mk (I * (Hyperbolic.figureEightVolume 0 : ℝ)) ∧
      Hyperbolic.figureEightVolume 0 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · have hs : sixth.1 ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      refine Or.inl ?_
      show 0 < (Complex.exp ((π : ℂ) * I / 3)).re
      rw [show (π : ℂ) * I / 3 = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring,
        exp_ofReal_mul_I_re, Real.cos_pi_div_three]
      norm_num
    have hs' : 1 - sixth.1 ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      refine Or.inl ?_
      show 0 < (1 - Complex.exp ((π : ℂ) * I / 3)).re
      rw [one_sub_exp_pi_div_three_mul_I,
        show -(π : ℂ) * I / 3 = ((-(π / 3) : ℝ) : ℂ) * I by push_cast; ring,
        exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_three]
      norm_num
    have hr := extendedRogers_add_one_sub sixth hs hs' (-1) 0
    simp only [sixth, one_sub_exp_pi_div_three_mul_I, neg_neg, neg_zero] at hr
    rw [show (⟨fiveSixths, 0, 1⟩ : Flattening) = ⟨⟨Complex.exp (-(π : ℂ) * I / 3), fiveSixths.2⟩,
      0, 1⟩ from rfl, eq_sub_of_add_eq' hr, show (⟨⟨Complex.exp (π * I / 3), sixth.2⟩, -1, 0⟩ :
        Flattening) = ⟨sixth, -1, 0⟩ from rfl, extendedRogers_sixth, extendedRogers_sixth,
      ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub]
    congr 1
    push_cast
    ring
  · have := Hyperbolic.figureEightVolume_zero_bounds
    linarith [this.1]

/-- On flattenings of even parities it is the extended Rogers dilogarithm of the cover of pairs
of logarithms, the second log-parameter negated. -/
theorem extendedRogers_eq_rogers (w : ExtendedBloch.Cover) (G : Flattening)
    (hp : Even G.p) (hq : Even G.q) (h₀ : G.logParam 0 = w.1.1) (h₁ : G.logParam 1 = -w.1.2) :
    extendedRogers G = ExtendedBloch.rogers w := by
  obtain ⟨-, h⟩ := eq_shiftedValue G 0 0 (by simpa using hp) (by simpa using hq)
  rw [h, ← ExtendedBloch.modPiSq_regulator, ExtendedBloch.regulator_eq_value]
  simp [shiftedValue, h₀, h₁]

/-- Where the second integer vanishes it is the Rogers dilogarithm of the state integrals, lifted
by the first log-parameter as the chosen logarithm of the shape. -/
theorem extendedRogers_eq_rogersDilogAt (F : Flattening) (hq : F.q = 0) :
    extendedRogers F = QuotientAddGroup.mk (rogersDilogAt F.z.1 (F.logParam 0)) := by
  rw [extendedRogers, rogersDilogAt, hq]
  congr 1
  simp only [Flattening.logParam, Matrix.cons_val_zero, Int.cast_zero]
  ring

/-! ### Oriented hyperbolic manifolds -/

section Orientation

open Hyperbolic Hyperbolic.CoordinateModels

/-- Example and non-example: hyperbolic space with the orientation of its coordinates, and with
the opposite one. -/
theorem isOrientedUniformisation_euclidean :
    IsOrientedUniformisation (Manifold.Orientation.euclidean 3) euclideanStructure ∧
      ¬ IsOrientedUniformisation (-Manifold.Orientation.euclidean 3) euclideanStructure :=
  ChernSimonsSanity.euclideanStructure_isPositive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I₀ : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I₀ 1 M]

/-- A structure orients a manifold in one way only. -/
theorem IsOrientedUniformisation.not_neg {o : Manifold.Orientation I₀ M} {S : CompleteStructure M}
    (h : IsOrientedUniformisation o S) : ¬ IsOrientedUniformisation (-o) S :=
  fun h' => (h 0).not_neg (h' 0)

/-- The mirror image of the structure of an oriented manifold is that of the opposite one. -/
theorem IsOrientedUniformisation.mirror {o : Manifold.Orientation I₀ M} {S : CompleteStructure M}
    (h : IsOrientedUniformisation o S) :
    IsOrientedUniformisation (-o) (ChernSimonsSanity.mirror S) :=
  ChernSimonsSanity.isPositive_mirror h

/-- The group of an oriented manifold consists of Möbius transformations: an orientation-reversing
element would make the projection both preserve and reverse the orientation. -/
theorem IsOrientedUniformisation.isOriented {o : Manifold.Orientation I₀ M}
    {S : CompleteStructure M} (h : IsOrientedUniformisation o S) : S.IsOriented :=
  CompleteStructure.IsPositive.isOriented h

/-- Example of finite volume: the complement of the Whitehead link is a connected non-compact
oriented hyperbolic manifold, so a case of the complex volume formula. -/
theorem isOrientedUniformisation_whitehead :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3))
          (MulAction.orbitRel.Quotient Whitehead.group UpperHalfSpace))
      (_ : IsManifold (𝓡 3) ∞ (MulAction.orbitRel.Quotient Whitehead.group UpperHalfSpace))
      (o : Manifold.Orientation (𝓡 3) (MulAction.orbitRel.Quotient Whitehead.group UpperHalfSpace)),
      IsOrientedUniformisation o Whitehead.model ∧ Whitehead.model.volume < ⊤ ∧
        ConnectedSpace (MulAction.orbitRel.Quotient Whitehead.group UpperHalfSpace) ∧
        NoncompactSpace (MulAction.orbitRel.Quotient Whitehead.group UpperHalfSpace) := by
  have hS := FiniteTypeFoundations.Whitehead.isOriented_model
  obtain ⟨cs, hm, o, ho⟩ := Whitehead.model.exists_isPositive hS
  refine ⟨cs, hm, o, ho, ?_, ?_, not_compactSpace_iff.1 fun hc => ?_⟩
  · rw [Hyperbolic.Whitehead.volume_eq_eight_mul_lobachevsky_of_Γ_eq_group Whitehead.model rfl]
    exact ENNReal.ofReal_lt_top
  · have : ConnectedSpace UpperHalfSpace := logChartHomeomorph.surjective.connectedSpace
      logChartHomeomorph.continuous
    exact Whitehead.model.proj_surj.connectedSpace
      Whitehead.model.proj_isQuotientCoveringMap.continuous
  · obtain ⟨K, hK, hsub⟩ := Whitehead.model.exists_isCompact_subset_proj_image isCompact_univ
    refine Whitehead.model.not_isParabolicFixedPoint_of_cocompact hK (fun p => ?_) _
      (FiniteTypeFoundations.Whitehead.isCuspCoordinates.isParabolicFixedPoint_centre hS
        (A := 1) (by rw [map_one]; exact Whitehead.model.Γ.one_mem) 0)
    obtain ⟨q, hq, e⟩ := hsub (Set.mem_univ (Whitehead.model.proj p))
    obtain ⟨γ, hγ, rfl⟩ := Whitehead.model.proj_eq_iff_exists_mem.1 e.symm
    exact ⟨γ, hγ, hq⟩

end Orientation

open FiniteTypeFoundations.Whitehead (octData octFlattening)

/-- The real parts of the four values at the Whitehead link sum to `-π²/4`: the triangulation has
the shapes `i, -i, -i, i`, the first integers `-1, 0, 0, -1` and the signs `1, -1, -1, 1`. -/
theorem sum_extendedRogers_whitehead :
    ∑ t : Fin 4, octData.sign t • extendedRogers (octFlattening t) =
      QuotientAddGroup.mk (-((π : ℂ) ^ 2 / 4) + I * (2 * ((dilog I).im - (dilog (-I)).im) : ℝ)) := by
  have hπ := Real.pi_pos
  have hI : Complex.exp ((π / 2 : ℝ) * I) = I := by
    rw [show ((π / 2 : ℝ) : ℂ) * I = π / 2 * I by push_cast; ring, exp_pi_div_two_mul_I]
  have hJ : Complex.exp ((3 * π / 2 : ℝ) * I) = -I := by
    rw [show ((3 * π / 2 : ℝ) : ℂ) * I = π * I + π / 2 * I by push_cast; ring, exp_add,
      exp_pi_mul_I, exp_pi_div_two_mul_I, neg_one_mul]
  have r₁ : (dilog I).re = π ^ 2 / 6 - π / 2 * (2 * π - π / 2) / 4 := by
    conv_lhs => rw [← hI]
    exact dilog_exp_mul_I_re (by positivity) (by linarith)
  have r₂ : (dilog (-I)).re = π ^ 2 / 6 - 3 * π / 2 * (2 * π - 3 * π / 2) / 4 := by
    conv_lhs => rw [← hJ]
    exact dilog_exp_mul_I_re (by positivity) (by linarith)
  obtain ⟨l₁, l₂⟩ := FiniteTypeFoundations.Whitehead.log_one_sub_octShape
  simp only [Fin.sum_univ_four, FiniteTypeFoundations.Whitehead.sign_octData,
    FiniteTypeFoundations.Whitehead.octSign, extendedRogers, octFlattening,
    FiniteTypeFoundations.Whitehead.octShape, Matrix.cons_val, one_smul, neg_smul, sub_neg_eq_add,
    log_I, log_neg_I, l₁, l₂, ← QuotientAddGroup.mk_neg, ← QuotientAddGroup.mk_add]
  congr 1
  have e₁ := (re_add_im (dilog I)).symm
  have e₂ := (re_add_im (dilog (-I))).symm
  rw [r₁] at e₁
  rw [r₂] at e₂
  generalize (dilog I).im = a at e₁ ⊢
  generalize (dilog (-I)).im = b at e₂ ⊢
  rw [e₁, e₂]
  push_cast
  linear_combination ((π : ℂ) ^ 2 / 4) * I_sq

end FiniteTypeFoundations.ComplexVolumeSanity

end
