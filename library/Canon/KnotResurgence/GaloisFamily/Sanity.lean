/-
Tests of the exponential families at the critical points and at the Galois orbit of a datum.
-/
import Canon.KnotResurgence.Asymptotics.Sanity
import Canon.KnotResurgence.ComplexVolume.Sanity
import Canon.KnotResurgence.CriticalPoint.Sanity
import Canon.KnotResurgence.GaloisFamily
import Canon.KnotResurgence.NeumannZagier.Sanity
import Canon.KnotResurgence.Stokes.Sanity
import Canon.Lemmas.Algebra.ComplexAutomorphism
import Canon.Lemmas.KnotResurgence.ConjugateSeries
import Canon.Lemmas.KnotResurgence.RegularPairCriticalPoints
import Canon.Lemmas.KnotResurgence.SecondCoefficient

/-!
# Tests of the exponential series of a knot

* Every datum with `det B ≠ 0` has a family of expansions at its critical points.  Where the
  Galois orbit consists of such points this is the family at all of them, and it restricts to the
  family at the orbit, whose series are Galois conjugate; a datum with a degenerate solution has
  none.  A datum of the figure-eight knot has a critical point that is no conjugate of its solution.
* For algebraic shapes the Galois orbit is that of the automorphisms of `ℂ`, and finite.
* For the datum of the figure-eight knot with its meridian these are the series printed by
  Garoufalidis, Gu and Mariño: at `σ₁ = e^(-π i / 3)` exponent `i Vol` and
  `3^(-1/4) (1 + 11 ħ / (72 √-3) + ⋯)`, at `σ₂` exponent `-i Vol` and
  `i 3^(-1/4) (1 - 11 ħ / (72 √-3) + ⋯)`, with `ħ = 2 π i τ`; the next printed coefficient agrees.
* Two families differ only by the ambiguity of Dimofte and Garoufalidis: one eighth root of
  unity, one `exp (k ħ / 24)` and one shift in `π² / 6 · ℤ`, signs, and lifts; lifts by `4 π²` are
  the translates by powers of `q̃`, and for the figure-eight knot the critical values are exact up
  to these.
* With the trivial connection adjoined, a branch point of the Borel transform at the old
  members' exponent differences gives Stokes constants `-2 π i` to and from it; the unknot's
  family has none, and the figure-eight knot's has the three series, the first `1 + 4 π² τ² + ⋯`
  from its coloured Jones polynomials.
* Their singular points lie on the vertical lines with real parts `0` and `± Vol / π`, and with
  the trivial connection also `± Vol / (2 π)`.
-/

noncomputable section

open Complex Finset Filter

open scoped Real Topology

namespace NeumannZagierDatum.GaloisFamilySanity

open ConjugateSeries FurtherTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)

/-- The normalised series starts with `1` and `A₁ + n / 24`. -/
theorem coeff_normalisedSeries (n : ℤ) :
    PowerSeries.coeff 0 (D.normalisedSeries n) = 1 ∧
      PowerSeries.coeff 1 (D.normalisedSeries n) =
        PowerSeries.coeff 1 D.perturbativeSeries + (n : ℂ) / 24 := by
  have h0 := Sanity.coeff_zero_perturbativeSeries D
  rw [PowerSeries.coeff_zero_eq_constantCoeff] at h0
  simp [normalisedSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_mul,
    Finset.Nat.antidiagonal_succ, PowerSeries.coeff_exp, h0]

/-- The series at a conjugate solution has the conjugate coefficients. -/
theorem normalisedSeries_conjugate (n : ℤ) (σ : ℂ →+* ℂ) :
    (D.conjugate σ).normalisedSeries n = PowerSeries.map σ (D.normalisedSeries n) := by
  have h : (D.conjugate σ).perturbativeSeries = PowerSeries.map σ D.perturbativeSeries :=
    PowerSeries.ext fun k => by rw [coeff_perturbativeSeries_conjugate, PowerSeries.coeff_map]
  rw [normalisedSeries, normalisedSeries, map_mul, h]
  congr 1
  refine PowerSeries.ext fun k => ?_
  simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_div₀, map_ofNat]

/-- At each critical point there are expansions with any given shift, factor and root of unity. -/
theorem exists_expansion (m n : ℤ) {ω : ℂ} (p : D.nondegenerateCriticalPoints) :
    ∃ (V : ℂ) (f : PowerSeries ℂ), (D.atCriticalPoint p.2.1).IsLeadingValue m V ∧
      ∃ c : ℂ, c ^ 2 * (2 * (D.atCriticalPoint p.2.1).oneLoop) = ω ∧
        f = c • PowerSeries.rescale (2 * π * I) ((D.atCriticalPoint p.2.1).normalisedSeries n) := by
  obtain ⟨-, -, Z, Z'', hexp, heq, -⟩ := (CriticalPointSanity.z_mem_criticalShapes_iff
    (D.atCriticalPoint p.2.1)).1 p.2.1
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq
    (ω * (2 * (D.atCriticalPoint p.2.1).oneLoop)⁻¹) two_pos
  exact ⟨_, _, ⟨Z, Z'', hexp, heq, rfl⟩, c, by
    rw [hc, mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero (p.2.2 _)), mul_one], rfl⟩

/-- **The expansions exist at every datum of the source's domain.** -/
theorem exists_isSolutionFamily (hB : D.B.det ≠ 0) : ∃ F, D.IsSolutionFamily F := by
  choose V f hV hf using fun p => exists_expansion D 0 0 (ω := 1) p
  exact ⟨⟨V, f⟩, hB, 0, 0, 1, one_pow 4, fun p => ⟨hV p, hf p⟩⟩

/-- The Galois orbit is Mathlib's orbit of the shapes under the endomorphisms of the field of complex
numbers, which act on each shape. -/
theorem galoisOrbit_eq_orbit_ringHom : D.galoisOrbit = MulAction.orbit (ℂ →+* ℂ) D.z := by
  ext z
  exact ⟨fun ⟨σ, h⟩ => ⟨σ, (funext h).symm⟩, fun ⟨σ, h⟩ => ⟨σ, fun t => (congrFun h t).symm⟩⟩

/-- **The series at the conjugates are Galois conjugate**: a family on the orbit consists of the
expansions there exactly when, with one `m`, `n` and `ω`, its member at `σ z` has the exponent of
the conjugate datum and the series `c σ(φ)`, where `φ` is the series at `z` and `c² σ(δ) = ω`. -/
theorem isGaloisFamily_iff (F : Resurgence.ExponentialFamily D.galoisOrbit) :
    D.IsGaloisFamily F ↔ D.B.det ≠ 0 ∧ ∃ (m n : ℤ) (ω : ℂ), ω ^ 4 = 1 ∧
      ∀ (p : D.galoisOrbit) (σ : ℂ →+* ℂ), (∀ t, (p : ι → ℂ) t = σ (D.z t)) →
        (D.conjugate σ).IsLeadingValue m (F.action p) ∧
          ∃ c : ℂ, c ^ 2 * σ (2 * D.oneLoop) = ω ∧
            F.series p =
              c • PowerSeries.rescale (2 * π * I) (PowerSeries.map σ (D.normalisedSeries n)) := by
  classical
  constructor
  · rintro ⟨-, G, ⟨hB, m, n, ω, hω, hG⟩, hF⟩
    refine ⟨hB, m, n, ω, hω, fun p σ hσ => ?_⟩
    obtain ⟨z, hz⟩ := p
    obtain rfl : z = fun t => σ (D.z t) := funext hσ
    obtain ⟨h, hV, hs⟩ := hF ⟨_, hz⟩
    have hp := hG ⟨_, h⟩
    rw [show D.atCriticalPoint h.1 = D.conjugate σ from rfl, oneLoop_conjugate,
      normalisedSeries_conjugate, ← hV, ← hs] at hp
    rwa [map_mul, map_ofNat]
  · rintro ⟨hB, m, n, ω, hω, hF⟩
    have hω0 : ω ≠ 0 := fun h => by simp [h] at hω
    have hmem : ∀ p : D.galoisOrbit, (p : ι → ℂ) ∈ D.nondegenerateCriticalPoints := by
      rintro ⟨z, σ, hσ⟩
      obtain rfl : z = fun t => σ (D.z t) := funext hσ
      obtain ⟨hV, c, hc, -⟩ := hF ⟨_, σ, hσ⟩ σ fun _ => rfl
      refine ⟨(CriticalPointSanity.z_mem_criticalShapes_iff (D.conjugate σ)).2 ⟨_, m, hV⟩,
        fun h h0 => hω0 ?_⟩
      rw [show D.atCriticalPoint h = D.conjugate σ from rfl, oneLoop_conjugate] at h0
      rw [← hc, map_mul, h0, mul_zero, mul_zero]
    choose V f hV hf using fun p => exists_expansion D m n (ω := ω) p
    refine ⟨subset_rfl,
      ⟨fun p => if h : (p : ι → ℂ) ∈ D.galoisOrbit then F.action ⟨p, h⟩ else V p,
      fun p => if h : (p : ι → ℂ) ∈ D.galoisOrbit then F.series ⟨p, h⟩ else f p⟩,
      ⟨hB, m, n, ω, hω, fun p => ?_⟩, fun p => ⟨hmem p, by simp, by simp⟩⟩
    by_cases h : (p : ι → ℂ) ∈ D.galoisOrbit
    · obtain ⟨z, hz⟩ := p
      obtain ⟨σ, hσ⟩ := h
      obtain rfl : z = fun t => σ (D.z t) := funext hσ
      obtain ⟨hV, c, hc, hs⟩ := hF ⟨_, σ, hσ⟩ σ fun _ => rfl
      have h' : (fun t => σ (D.z t)) ∈ D.galoisOrbit := ⟨σ, hσ⟩
      simp only [dif_pos h']
      rw [show D.atCriticalPoint hz.1 = D.conjugate σ from rfl, oneLoop_conjugate,
        normalisedSeries_conjugate]
      exact ⟨hV, c, by rw [← hc, map_mul, map_ofNat], hs⟩
    · simp only [dif_neg h]
      exact ⟨hV p, hf p⟩

/-- **The family at all the critical points is that of the source**, where the conjugates are
among them. -/
theorem isGaloisFamily_iff_isSolutionFamily (h : D.galoisOrbit ⊆ D.nondegenerateCriticalPoints)
    (F : Resurgence.ExponentialFamily D.nondegenerateCriticalPoints) :
    D.IsGaloisFamily F ↔ D.IsSolutionFamily F := by
  refine ⟨fun ⟨_, G, hG, hF⟩ => ?_, fun hF => ⟨h, F, hF, fun p => ⟨p.2, rfl, rfl⟩⟩⟩
  have ha : F.action = G.action := funext fun p => (hF p).2.1
  have hs : F.series = G.series := funext fun p => (hF p).2.2
  obtain ⟨V, f⟩ := F
  obtain rfl : V = G.action := ha
  obtain rfl : f = G.series := hs
  exact hG

/-- **Families restrict**: a family of expansions at all the critical points gives one at every set
of them that contains the Galois orbit. -/
theorem isGaloisFamily_restrict {F : Resurgence.ExponentialFamily D.nondegenerateCriticalPoints}
    (hF : D.IsSolutionFamily F) {P : Set (ι → ℂ)} (hP : D.galoisOrbit ⊆ P)
    (h : P ⊆ D.nondegenerateCriticalPoints) :
    D.IsGaloisFamily (⟨F.action ∘ Set.inclusion h, F.series ∘ Set.inclusion h⟩ :
      Resurgence.ExponentialFamily P) :=
  ⟨hP, F, hF, fun p => ⟨h p.2, rfl, rfl⟩⟩

/-- The expansions at a set of points exist exactly when these are non-degenerate critical points,
the conjugates are among them and the datum is in the source's domain. -/
theorem exists_isGaloisFamily_iff {P : Set (ι → ℂ)} :
    (∃ F : Resurgence.ExponentialFamily P, D.IsGaloisFamily F) ↔
      D.B.det ≠ 0 ∧ D.galoisOrbit ⊆ P ∧ P ⊆ D.nondegenerateCriticalPoints := by
  refine ⟨fun ⟨F, hP, G, hG, hF⟩ => ⟨hG.1, hP, fun z hz => (hF ⟨z, hz⟩).1⟩,
    fun ⟨hB, hP, h⟩ => ?_⟩
  obtain ⟨G, hG⟩ := exists_isSolutionFamily D hB
  exact ⟨_, isGaloisFamily_restrict D hG hP h⟩

/-- **Degenerate solutions have no such family**: the shapes `(2, 2)` of a datum along a curve of
constant holonomy are a critical point with `δ = 0`, where the state integral has no expansion. -/
theorem not_isGaloisFamily_fibreSlope
    (F : Resurgence.ExponentialFamily FibreSlope.datum.galoisOrbit) :
    FibreSlope.datum.B.det ≠ 0 ∧ FibreSlope.datum.z ∈ FibreSlope.datum.criticalShapes ∧
      ¬ FibreSlope.datum.IsGaloisFamily F := by
  obtain ⟨hB, hz, h0⟩ := CriticalPointSanity.nondegenerateCriticalPoints_fibreSlope
  refine ⟨hB, hz, fun h => ?_⟩
  have := ((exists_isGaloisFamily_iff _).1 ⟨F, h⟩).2.2 ⟨RingHom.id ℂ, fun _ => rfl⟩
  simp [h0] at this

/-- The orbit contains the shapes, is stable under every embedding and consists of solutions of
the gluing equations. -/
theorem galoisOrbit_properties (σ : ℂ →+* ℂ) :
    D.z ∈ D.galoisOrbit ∧ (D.conjugate σ).galoisOrbit ⊆ D.galoisOrbit ∧
      ∀ z ∈ D.galoisOrbit, ∀ i,
        (∏ j, z j ^ D.A i j * (1 - 1 / z j) ^ D.B i j) = (-1 : ℂ) ^ D.ν i := by
  refine ⟨⟨RingHom.id ℂ, fun _ => rfl⟩, fun z ⟨ρ, hρ⟩ => ⟨ρ.comp σ, hρ⟩, fun z ⟨ρ, hρ⟩ => ?_⟩
  rw [show z = (D.conjugate ρ).z from funext hρ]
  exact (D.conjugate ρ).equation

/-- **The orbit is that of the absolute Galois group**: for algebraic shapes it is their orbit under
the automorphisms of `ℂ`, and it is finite. -/
theorem galoisOrbit_eq_orbit_of_isAlgebraic (h : ∀ t, IsAlgebraic ℚ (D.z t)) :
    D.galoisOrbit = MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) D.z ∧ D.galoisOrbit.Finite := by
  have : IsAlgClosure ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgClosure ℚ ℂ
  refine ⟨Set.ext fun z => ⟨fun ⟨σ, hσ⟩ => ?_, ?_⟩, ?_⟩
  · obtain ⟨τ, hτ⟩ := Complex.exists_ringEquiv_extending
      (σ.toRatAlgHom.restrictNormal' (algebraicClosure ℚ ℂ))
    refine ⟨AlgEquiv.ofRingEquiv (f := τ) fun r => map_ratCast τ r, funext fun t => ?_⟩
    let a : algebraicClosure ℚ ℂ := ⟨D.z t, mem_algebraicClosure_iff.2 (h t)⟩
    exact ((hτ a).trans (σ.toRatAlgHom.restrictNormal_commutes _ a)).trans (hσ t).symm
  · rintro ⟨τ, rfl⟩
    exact ⟨τ.toRingEquiv.toRingHom, fun _ => rfl⟩
  · refine (Set.Finite.pi' fun t => (minpoly ℚ (D.z t)).rootSet_finite ℂ).subset ?_
    rintro z ⟨σ, hσ⟩ t
    rw [Polynomial.mem_rootSet, hσ t]
    exact ⟨minpoly.ne_zero (h t).isIntegral,
      (Polynomial.aeval_algHom_apply σ.toRatAlgHom _ _).trans (by simp)⟩

/-! ### Critical points that are no conjugates -/

section OtherCurve

open CriticalPointSanity RegularPairCriticalPoints

/-- Along the other curve of the figure-eight knot the shapes of the complete structure and their
conjugates are non-degenerate critical points. -/
theorem galoisOrbit_subset_eightDatum :
    eightDatum.galoisOrbit ⊆ eightDatum.nondegenerateCriticalPoints := by
  rintro z ⟨σ, hσ⟩
  obtain rfl : z = fun t => σ (eightDatum.z t) := funext hσ
  refine ⟨?_, fun h => ?_⟩
  · rw [show (fun t => σ (eightDatum.z t)) = fun _ => σ regularShape from rfl]
    rcases map_regularShape σ with h | h <;> rw [h]
    · exact z_mem_criticalShapes_eightDatum
    · refine eightDatum.mem_criticalShapes_iff.2 ⟨fun j => ⟨conj_regularShape ▸ exp_ne_zero _,
        fun h => regularShape_ne_one (by simpa using congrArg (starRingEnd ℂ) h)⟩,
        fun _ => -π * I / 3, fun _ => -π * I / 3 + 2 * π * I,
        fun j => ⟨conj_regularShape.symm, ?_⟩, fun i => ?_⟩
      · rw [exp_add, exp_two_pi_mul_I, mul_one, one_sub_one_div_conj_regularShape,
          conj_regularShape]
      · fin_cases i <;> simp [eightDatum, goldenPair, Fin.sum_univ_two] <;> ring
  · rw [show eightDatum.atCriticalPoint h = eightDatum.conjugate σ from rfl, oneLoop_conjugate]
    refine (map_ne_zero σ).2 ?_
    have hi : regularShape⁻¹ = 1 - regularShape := by rw [← one_div, one_div_regularShape']
    simp only [oneLoop, eightDatum, goldenPair, Matrix.det_fin_two, Matrix.add_apply,
      Fin.prod_univ_two, one_div]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp [show regularShape ≠ 0 from exp_ne_zero _, hi]
    intro h
    have h2 := regularShape_sq
    rw [show regularShape = -1 by linear_combination h / 4] at h2
    norm_num at h2

/-- **Not every critical point is a conjugate of the solution**: along that curve there is also the
real point `(1 - √5) / 2`.  The family at all the critical points exists and has a member there,
beyond those at the Galois orbit. -/
theorem exists_isGaloisFamily_eightDatum :
    (∃ F : Resurgence.ExponentialFamily eightDatum.nondegenerateCriticalPoints,
      eightDatum.IsGaloisFamily F) ∧
      (fun _ => (goldenRoot : ℂ)) ∈ eightDatum.nondegenerateCriticalPoints \
        eightDatum.galoisOrbit := by
  refine ⟨(exists_isGaloisFamily_iff _).2 ⟨?_, galoisOrbit_subset_eightDatum, subset_rfl⟩,
    goldenRoot_mem_nondegenerateCriticalPoints, fun ⟨σ, hσ⟩ => ?_⟩
  · simp [eightDatum, goldenPair, Matrix.det_fin_two]
  · have h := congrArg σ regularShape_sq
    have e : σ regularShape = goldenRoot := (hσ 0).symm
    have ht : (goldenRoot : ℂ) ^ 2 = goldenRoot + 1 := by exact_mod_cast goldenRoot_sq
    rw [map_pow, map_sub, map_one, e, ht] at h
    norm_num [sub_eq_add_neg] at h

/-- So there are critical points that are no conjugates, at which the family has members. -/
theorem exists_isGaloisFamily_notMem_galoisOrbit :
    ∃ (D : NeumannZagierDatum (Fin 2))
      (F : Resurgence.ExponentialFamily D.nondegenerateCriticalPoints)
      (p : D.nondegenerateCriticalPoints), D.IsGaloisFamily F ∧ (p : Fin 2 → ℂ) ∉ D.galoisOrbit :=
  let ⟨⟨F, hF⟩, hz, hn⟩ := exists_isGaloisFamily_eightDatum
  ⟨eightDatum, F, ⟨_, hz⟩, hF, hn⟩

/-- A family at the solution of the figure-eight knot alone, without the complex conjugate point, is
no Galois family. -/
theorem not_isGaloisFamily_regularShape
    (F : Resurgence.ExponentialFamily ({fun _ => regularShape} : Set (Fin 2 → ℂ))) :
    ¬ regularPair.IsGaloisFamily F := fun h =>
  conj_regularShape_ne (Set.eq_of_mem_singleton (h.1 ⟨starRingEnd ℂ, fun _ => rfl⟩)).symm

end OtherCurve

/-! ### The choices left free -/

/-- Square roots of `ω / δ` and `ω' / δ` differ by a square root of `ω' / ω` and a sign. -/
theorem eq_or_eq_neg_of_sq_mul_eq {c c' δ ω ω' ζ : ℂ} (hω : ω ≠ 0) (hc : c ^ 2 * δ = ω)
    (hc' : c' ^ 2 * δ = ω') (hζ : ζ ^ 2 * ω = ω') : c' = ζ * c ∨ c' = -(ζ * c) := by
  have hδ : δ ≠ 0 := fun h => hω (by rw [← hc, h, mul_zero])
  refine sq_eq_sq_iff_eq_or_eq_neg.mp (mul_right_cancel₀ hδ ?_)
  rw [hc', mul_pow, mul_assoc, hc, hζ]

/-- The shift of `n` is the factor `exp (k ħ / 24)`. -/
theorem normalisedSeries_shift (n n' : ℤ) :
    D.normalisedSeries n' =
      PowerSeries.rescale (((n' - n : ℤ) : ℂ) / 24) (PowerSeries.exp ℂ) *
        D.normalisedSeries n := by
  rw [normalisedSeries, normalisedSeries, ← mul_assoc, PowerSeries.exp_mul_exp_eq_exp_add]
  push_cast
  ring_nf

/-- Exponents with two shifts differ by the difference of the shifts and of two lifts. -/
theorem exists_sub_eq_of_isLeadingValue {m₁ m₂ : ℤ} {x y : ℂ}
    (hx : D.IsLeadingValue m₁ x) (hy : D.IsLeadingValue m₂ y) :
    ∃ V W, D.IsLeadingValue 0 V ∧ D.IsLeadingValue 0 W ∧
      y - x = ((m₂ - m₁ : ℤ) : ℂ) * (π ^ 2 / 6 : ℝ) + (W - V) := by
  obtain ⟨Z, Z'', hexp, heq, rfl⟩ := hx
  obtain ⟨W, W'', hexp', heq', rfl⟩ := hy
  exact ⟨_, _, ⟨Z, Z'', hexp, heq, rfl⟩, ⟨W, W'', hexp', heq', rfl⟩, by push_cast; ring⟩

/-- **The choices left free are DG's ambiguity and no more**: of two families of expansions the
second is the first times one `ζ exp (k ħ / 24)` with `ζ^8 = 1`, a sign at each point, and
exponents moved by one multiple of `π² / 6` and changes of lift, in all multiples of `π² / 6`. -/
theorem isSolutionFamily_ambiguity
    {F G : Resurgence.ExponentialFamily D.nondegenerateCriticalPoints}
    (hF : D.IsSolutionFamily F) (hG : D.IsSolutionFamily G) :
    ∃ (j k : ℤ) (ζ : ℂ), ζ ^ 8 = 1 ∧ ∀ p,
      ((∃ m : ℤ, G.action p - F.action p = (m : ℂ) * (π ^ 2 / 6 : ℝ)) ∧
        ∃ V W, (D.atCriticalPoint p.2.1).IsLeadingValue 0 V ∧
          (D.atCriticalPoint p.2.1).IsLeadingValue 0 W ∧
          G.action p - F.action p = (j : ℂ) * (π ^ 2 / 6 : ℝ) + (W - V)) ∧
        ∃ s : ℂ, (s = ζ ∨ s = -ζ) ∧ G.series p =
          s • (PowerSeries.rescale (2 * π * I)
            (PowerSeries.rescale ((k : ℂ) / 24) (PowerSeries.exp ℂ)) * F.series p) := by
  obtain ⟨-, m₁, n, ω, hω, hf⟩ := hF
  obtain ⟨-, m₂, n', ω', hω', hg⟩ := hG
  have h0 : ω ≠ 0 := fun h => by simp [h] at hω
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (ω' / ω) two_pos
  refine ⟨m₂ - m₁, n' - n, ζ, ?_, fun p => ?_⟩
  · rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, hζ, div_pow, hω, hω', div_one]
  obtain ⟨hV, c, hc, hs⟩ := hf p
  obtain ⟨hV', c', hc', hs'⟩ := hg p
  refine ⟨⟨ComplexVolumeTests.isComplexVolume_sub _ ⟨_, hV'⟩ ⟨_, hV⟩,
    exists_sub_eq_of_isLeadingValue _ hV hV'⟩, ?_⟩
  obtain h | h :=
    eq_or_eq_neg_of_sq_mul_eq h0 hc hc' (by rw [hζ, div_mul_cancel₀ _ h0] : ζ ^ 2 * ω = ω')
  · refine ⟨ζ, Or.inl rfl, ?_⟩
    rw [hs', hs, normalisedSeries_shift _ n n', map_mul, h, mul_smul_comm, smul_smul]
  · refine ⟨-ζ, Or.inr rfl, ?_⟩
    rw [hs', hs, normalisedSeries_shift _ n n', map_mul, h, mul_smul_comm, smul_smul, neg_mul]

/-- **The same for the Galois conjugates**, with one `ζ exp (k ħ / 24)` for the whole orbit. -/
theorem isGaloisFamily_ambiguity {F G : Resurgence.ExponentialFamily D.galoisOrbit}
    (hF : D.IsGaloisFamily F) (hG : D.IsGaloisFamily G) :
    ∃ (j k : ℤ) (ζ : ℂ), ζ ^ 8 = 1 ∧ ∀ p,
      ((∃ m : ℤ, G.action p - F.action p = (m : ℂ) * (π ^ 2 / 6 : ℝ)) ∧
        ∃ σ : ℂ →+* ℂ, (∀ t, (p : ι → ℂ) t = σ (D.z t)) ∧ ∃ V W,
          (D.conjugate σ).IsLeadingValue 0 V ∧ (D.conjugate σ).IsLeadingValue 0 W ∧
          G.action p - F.action p = (j : ℂ) * (π ^ 2 / 6 : ℝ) + (W - V)) ∧
        ∃ s : ℂ, (s = ζ ∨ s = -ζ) ∧ G.series p =
          s • (PowerSeries.rescale (2 * π * I)
            (PowerSeries.rescale ((k : ℂ) / 24) (PowerSeries.exp ℂ)) * F.series p) := by
  obtain ⟨-, m₁, n, ω, hω, hf⟩ := (isGaloisFamily_iff D F).1 hF
  obtain ⟨-, m₂, n', ω', hω', hg⟩ := (isGaloisFamily_iff D G).1 hG
  have h0 : ω ≠ 0 := fun h => by simp [h] at hω
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (ω' / ω) two_pos
  refine ⟨m₂ - m₁, n' - n, ζ, ?_, fun p => ?_⟩
  · rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, hζ, div_pow, hω, hω', div_one]
  obtain ⟨σ, hσ⟩ := p.2
  obtain ⟨hV, c, hc, hs⟩ := hf p σ hσ
  obtain ⟨hV', c', hc', hs'⟩ := hg p σ hσ
  refine ⟨⟨ComplexVolumeTests.isComplexVolume_sub _ ⟨_, hV'⟩ ⟨_, hV⟩, σ, hσ,
    exists_sub_eq_of_isLeadingValue _ hV hV'⟩, ?_⟩
  rw [← normalisedSeries_conjugate] at hs hs'
  obtain h | h :=
    eq_or_eq_neg_of_sq_mul_eq h0 hc hc' (by rw [hζ, div_mul_cancel₀ _ h0] : ζ ^ 2 * ω = ω')
  · refine ⟨ζ, Or.inl rfl, ?_⟩
    rw [hs', hs, normalisedSeries_shift _ n n', map_mul, h, mul_smul_comm, smul_smul]
  · refine ⟨-ζ, Or.inr rfl, ?_⟩
    rw [hs', hs, normalisedSeries_shift _ n n', map_mul, h, mul_smul_comm, smul_smul, neg_mul]

/-- **The translates `q̃^μ Φ_σ`**: lifts of the exponents moved by `4 π² μ` have the same
singular points with `k` renumbered, and `k` is the power of `q̃ = exp (-2 π i / τ)`. -/
theorem singularPoint_lifts {J : Type*} (F : Resurgence.ExponentialFamily J) (μ : J → ℤ)
    (a b : J) (k : ℤ) (τ : ℂ) :
    (⟨fun j => F.action j + 4 * π ^ 2 * μ j, F.series⟩ :
        Resurgence.ExponentialFamily J).singularPoint a b k =
      F.singularPoint a b (k - μ a + μ b) ∧
    Complex.exp (-F.singularPoint a b k / τ) =
      Complex.exp (-2 * π * I / τ) ^ k * Complex.exp (-F.singularPoint a b 0 / τ) := by
  refine ⟨?_, ?_⟩
  · simp only [Resurgence.ExponentialFamily.singularPoint]
    push_cast
    field_simp
    linear_combination (4 * (π : ℂ) ^ 2 * (μ a - μ b)) * Complex.I_sq
  · rw [← Complex.exp_int_mul, ← Complex.exp_add]
    simp only [Resurgence.ExponentialFamily.singularPoint]
    push_cast
    ring_nf

/-! ### The figure-eight knot -/

open RegularPairCriticalPoints Resurgence.StokesSanity.Branch

/-- The Galois orbit of the figure-eight shapes is both regular pairs, all the critical points. -/
theorem galoisOrbit_figureEight :
    regularPair.galoisOrbit = {fun _ => regularShape, fun _ => starRingEnd ℂ regularShape} ∧
      regularPair.galoisOrbit = regularPair.nondegenerateCriticalPoints := by
  have h : regularPair.galoisOrbit =
      {fun _ => regularShape, fun _ => starRingEnd ℂ regularShape} := by
    refine Set.Subset.antisymm (fun z ⟨σ, hσ⟩ => ?_) ?_
    · rcases map_regularShape σ with h | h
      · exact Or.inl (funext fun t => (hσ t).trans h)
      · exact Or.inr (funext fun t => (hσ t).trans h)
    · rintro z (rfl | rfl)
      exacts [⟨RingHom.id ℂ, fun _ => rfl⟩, ⟨starRingEnd ℂ, fun _ => rfl⟩]
  exact ⟨h, h.trans nondegenerateCriticalPoints_regularPair.symm⟩

/-- `σ₁` of the figure-eight knot, the critical point `e^(-π i / 3)`. -/
def sigmaOne : regularPair.nondegenerateCriticalPoints :=
  ⟨fun _ => starRingEnd ℂ regularShape,
    nondegenerateCriticalPoints_regularPair ▸ Or.inr rfl⟩

/-- `σ₂` of the figure-eight knot, the critical point `e^(π i / 3)`. -/
def sigmaTwo : regularPair.nondegenerateCriticalPoints :=
  ⟨fun _ => regularShape, nondegenerateCriticalPoints_regularPair ▸ Or.inl rfl⟩

/-- The two critical points are all of them and differ. -/
theorem eq_sigmaOne_or_eq_sigmaTwo :
    (∀ p, p = sigmaOne ∨ p = sigmaTwo) ∧ sigmaOne ≠ sigmaTwo := by
  refine ⟨fun p => ?_, fun h =>
    conj_regularShape_ne (congrArg Subtype.val h).symm⟩
  obtain ⟨z, hz⟩ := p
  have := hz
  rw [nondegenerateCriticalPoints_regularPair] at this
  rcases this with rfl | rfl
  exacts [Or.inr rfl, Or.inl rfl]

/-- The positive number `3^(-1/4)`. -/
def fourthRoot : ℂ := (((Real.sqrt 3)⁻¹).sqrt : ℝ)

/-- `(3^(-1/4))²` is the inverse of `√3`. -/
theorem fourthRoot_sq : fourthRoot ^ 2 * Real.sqrt 3 = 1 ∧ fourthRoot ^ 4 = 1 / 3 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h : fourthRoot ^ 2 = (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) := by
    rw [fourthRoot, ← ofReal_pow, Real.sq_sqrt (by positivity)]
  refine ⟨?_, ?_⟩
  · rw [h, ← ofReal_mul, inv_mul_cancel₀ h3.ne', ofReal_one]
  · rw [show fourthRoot ^ 4 = (fourthRoot ^ 2) ^ 2 by ring, h, ← ofReal_pow, inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num

/-- **The series printed by Garoufalidis, Gu and Mariño** are a family of expansions of the
datum, with the shift `3 / 24`: `σ₁` grows with `V = Vol` and begins
`3^(-1/4) (1 + 11 ħ / (72 √-3))`, and `σ₂` begins
with `i` times the conjugate, `Φ_σ₂(τ) = i Φ_σ₁(-τ)`. -/
theorem exists_isSolutionFamily_figureEight :
    ∃ F, regularPair.IsSolutionFamily F ∧
      F.action sigmaOne = I * (Hyperbolic.figureEightVolume 0 : ℂ) ∧
      F.action sigmaTwo = -(I * (Hyperbolic.figureEightVolume 0 : ℂ)) ∧
      PowerSeries.coeff 0 (F.series sigmaOne) = fourthRoot ∧
      PowerSeries.coeff 1 (F.series sigmaOne) =
        fourthRoot * (2 * π * I) * (11 / (72 * (I * Real.sqrt 3))) ∧
      PowerSeries.coeff 0 (F.series sigmaTwo) = I * fourthRoot ∧
      PowerSeries.coeff 1 (F.series sigmaTwo) =
        I * fourthRoot * (2 * π * I) * -(11 / (72 * (I * Real.sqrt 3))) := by
  classical
  obtain ⟨hall, hne⟩ := eq_sigmaOne_or_eq_sigmaTwo
  obtain ⟨hr2, -⟩ := fourthRoot_sq
  let F : Resurgence.ExponentialFamily regularPair.nondegenerateCriticalPoints :=
    { action := fun p => if p = sigmaOne then I * (Hyperbolic.figureEightVolume 0 : ℂ)
        else -(I * (Hyperbolic.figureEightVolume 0 : ℂ))
      series := fun p => if p = sigmaOne then
          fourthRoot • PowerSeries.rescale (2 * π * I)
            ((regularPair.conjugate (starRingEnd ℂ)).normalisedSeries 3)
        else (I * fourthRoot) •
          PowerSeries.rescale (2 * π * I) (regularPair.normalisedSeries 3) }
  obtain ⟨hA, hA'⟩ := coeff_one_regularPair_two
  refine ⟨F, ⟨by simp [regularPair, Matrix.det_fin_two], -3, 3, -I, ?_, fun p => ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [neg_pow, show (I : ℂ) ^ 4 = (I ^ 2) ^ 2 by ring, I_sq]
    norm_num
  · rcases hall p with rfl | rfl
    · rw [show regularPair.atCriticalPoint sigmaOne.2.1 = regularPair.conjugate (starRingEnd ℂ)
        from rfl]
      refine ⟨?_, fourthRoot, ?_, by simp [F]⟩
      · simpa [F] using isLeadingValue_regularPair_two.2
      · rw [oneLoop_regularPair_conj]
        linear_combination (-I) * hr2
    · rw [show regularPair.atCriticalPoint sigmaTwo.2.1 = regularPair from rfl]
      refine ⟨?_, I * fourthRoot, ?_, by simp [F, hne.symm]⟩
      · simpa [F, hne.symm] using isLeadingValue_regularPair_two.1
      · rw [oneLoop_regularPair, mul_pow, I_sq]
        linear_combination (-I) * hr2
  · simp [F]
  · simp [F, hne.symm]
  · simp [F, PowerSeries.coeff_rescale, (coeff_normalisedSeries _ 3).1,
      -PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [F, PowerSeries.coeff_rescale, (coeff_normalisedSeries _ 3).2, hA']
    ring
  · simp [F, hne.symm, PowerSeries.coeff_rescale, (coeff_normalisedSeries _ 3).1,
      -PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [F, hne.symm, PowerSeries.coeff_rescale, (coeff_normalisedSeries _ 3).2, hA]
    ring

/-- **What every family of expansions of the figure-eight knot has**: exponential growth at `σ₁`
alone, leading coefficients of eighth power `1/9` whose squares are opposite, and first
coefficients that differ from the printed ones by one common shift `n / 24`. -/
theorem isSolutionFamily_figureEight
    {F : Resurgence.ExponentialFamily regularPair.nondegenerateCriticalPoints}
    (hF : regularPair.IsSolutionFamily F) :
    (F.action sigmaOne).im = Hyperbolic.figureEightVolume 0 ∧
      (F.action sigmaTwo).im = -Hyperbolic.figureEightVolume 0 ∧
      PowerSeries.coeff 0 (F.series sigmaOne) ^ 8 = 1 / 9 ∧
      PowerSeries.coeff 0 (F.series sigmaTwo) ^ 2 =
        -(PowerSeries.coeff 0 (F.series sigmaOne) ^ 2) ∧
      ∃ n : ℤ,
        PowerSeries.coeff 1 (F.series sigmaOne) = PowerSeries.coeff 0 (F.series sigmaOne) *
          (2 * π * I) * (11 / (72 * (I * Real.sqrt 3)) + n / 24) ∧
        PowerSeries.coeff 1 (F.series sigmaTwo) = PowerSeries.coeff 0 (F.series sigmaTwo) *
          (2 * π * I) * (-(11 / (72 * (I * Real.sqrt 3))) + n / 24) := by
  obtain ⟨-, m, n, ω, hω, hp⟩ := hF
  obtain ⟨hV₁, c₁, hc₁, hs₁⟩ := hp sigmaOne
  obtain ⟨hV₂, c₂, hc₂, hs₂⟩ := hp sigmaTwo
  rw [show regularPair.atCriticalPoint sigmaOne.2.1 =
    regularPair.conjugate (starRingEnd ℂ) from rfl] at hV₁ hc₁ hs₁
  rw [show regularPair.atCriticalPoint sigmaTwo.2.1 = regularPair from rfl] at hV₂ hc₂ hs₂
  rw [oneLoop_regularPair_conj] at hc₁
  rw [oneLoop_regularPair] at hc₂
  have him : ∀ {E : NeumannZagierDatum (Fin 2)} {V V' : ℂ}, E.IsComplexVolume V →
      E.IsComplexVolume V' → V.im = V'.im := fun h h' => by
    obtain ⟨m, hm⟩ := ComplexVolumeTests.isComplexVolume_sub _ h h'
    have := congrArg Complex.im hm
    simp [pow_two] at this
    linarith
  have e₁ : PowerSeries.coeff 0 (F.series sigmaOne) = c₁ := by
    simp [hs₁, PowerSeries.coeff_rescale, (coeff_normalisedSeries _ n).1,
      -PowerSeries.coeff_zero_eq_constantCoeff]
  have e₂ : PowerSeries.coeff 0 (F.series sigmaTwo) = c₂ := by
    simp [hs₂, PowerSeries.coeff_rescale, (coeff_normalisedSeries _ n).1,
      -PowerSeries.coeff_zero_eq_constantCoeff]
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  rw [e₁, e₂]
  refine ⟨(him ⟨_, hV₁⟩ isComplexVolume_regularPair_two.2).trans (by simp),
    (him ⟨_, hV₂⟩ isComplexVolume_regularPair_two.1).trans (by simp), ?_, ?_, n - 3, ?_, ?_⟩
  · have h4 : (c₁ ^ 2 * (2 * -(I * Real.sqrt 3 / 2))) ^ 4 = 1 := by rw [hc₁, hω]
    have hI : (I : ℂ) ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, I_sq]; norm_num
    linear_combination (1 / 9) * h4 - (1 / 9) * c₁ ^ 8 * (Real.sqrt 3 : ℂ) ^ 4 * hI -
      (1 / 9) * c₁ ^ 8 * ((Real.sqrt 3 : ℂ) ^ 2 + 3) * hs
  · have := hc₂.trans hc₁.symm
    refine mul_right_cancel₀ (mul_ne_zero I_ne_zero h3) ?_
    linear_combination this
  · simp [hs₁, PowerSeries.coeff_rescale, (coeff_normalisedSeries _ n).2,
      coeff_one_regularPair_two.2]
    ring
  · simp [hs₂, PowerSeries.coeff_rescale, (coeff_normalisedSeries _ n).2,
      coeff_one_regularPair_two.1]
    ring

/-- **The second printed coefficient**: where the member at `σ₁` has the printed first coefficient
`11 / (72 √-3)` of `ħ`, that of `ħ²` is the printed `697 / (2 (72 √-3)²)`. -/
theorem coeff_two_figureEight
    {F : Resurgence.ExponentialFamily regularPair.nondegenerateCriticalPoints}
    (hF : regularPair.IsSolutionFamily F)
    (h : PowerSeries.coeff 1 (F.series sigmaOne) = PowerSeries.coeff 0 (F.series sigmaOne) *
      (2 * π * I) * (11 / (72 * (I * Real.sqrt 3)))) :
    PowerSeries.coeff 2 (F.series sigmaOne) = PowerSeries.coeff 0 (F.series sigmaOne) *
      (2 * π * I) ^ 2 * (697 / (2 * (72 * (I * Real.sqrt 3)) ^ 2)) := by
  obtain ⟨-, m, n, ω, hω, hp⟩ := hF
  obtain ⟨-, c, hc, hs⟩ := hp sigmaOne
  rw [show regularPair.atCriticalPoint sigmaOne.2.1 =
    regularPair.conjugate (starRingEnd ℂ) from rfl] at hc hs
  have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hc; simp [← hc] at hω
  have e0 : PowerSeries.coeff 0 (F.series sigmaOne) = c := by
    simp [hs, PowerSeries.coeff_rescale, (coeff_normalisedSeries _ n).1,
      -PowerSeries.coeff_zero_eq_constantCoeff]
  have hI : I * (Real.sqrt 3 : ℂ) = 2 * regularShape - 1 := by
    refine Complex.ext ?_ ?_
    · have : regularShape.re = 1 / 2 := by
        rw [regularShape_eq, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
      simp [this]
    · simp [im_regularShape]
      ring
  have hn : (n : ℂ) = 3 := by
    have e1 : PowerSeries.coeff 1 (F.series sigmaOne) = c * (2 * π * I) *
        (11 / (72 * (I * Real.sqrt 3)) - 1 / 8 + n / 24) := by
      simp [hs, PowerSeries.coeff_rescale, (coeff_normalisedSeries _ n).2,
        coeff_one_regularPair_two.2]
      ring
    rw [e0, e1] at h
    linear_combination 24 * mul_left_cancel₀ (mul_ne_zero hc0 (by simp [Real.pi_ne_zero])) h
  have e2 : PowerSeries.coeff 2 (F.series sigmaOne) = c * (2 * π * I) ^ 2 *
      (PowerSeries.coeff 2 (regularPair.conjugate (starRingEnd ℂ)).perturbativeSeries +
        PowerSeries.coeff 1 (regularPair.conjugate (starRingEnd ℂ)).perturbativeSeries * (n / 24) +
          (n / 24) ^ 2 / 2) := by
    have h0 := Sanity.coeff_zero_perturbativeSeries (regularPair.conjugate (starRingEnd ℂ))
    rw [PowerSeries.coeff_zero_eq_constantCoeff] at h0
    simp [hs, normalisedSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_mul,
      Finset.Nat.antidiagonal_succ, PowerSeries.coeff_exp, h0]
    ring
  rw [e0, e2, hn, coeff_one_regularPair_two.2, coeff_perturbativeSeries_conjugate,
    coeff_two_regularPair, hI]
  have h3 : (2 * regularShape - 1) ^ 2 = -3 := by linear_combination 4 * regularShape_sq
  have hi : 11 / (72 * (2 * regularShape - 1)) = -(11 / 216) * (2 * regularShape - 1) := by
    rw [div_eq_iff (mul_ne_zero (by norm_num) fun h => by simp [h] at h3)]
    linear_combination 11 / 3 * h3
  rw [hi, mul_pow 72, h3]
  simp only [map_sub, map_neg, map_mul, map_div₀, map_ofNat, conj_regularShape_eq]
  ring

/-- **The critical values are exact**: in every family of expansions of the figure-eight knot the
singular points from `σ₁` towards `σ₂` are `Vol / π + 2 π i k`, and the exponents differ by
`2 i Vol` up to `4 π²`. -/
theorem singularPoint_lattice_figureEight
    {F : Resurgence.ExponentialFamily regularPair.nondegenerateCriticalPoints}
    (hF : regularPair.IsSolutionFamily F) (k : ℤ) :
    ∃ l : ℤ, F.singularPoint sigmaOne sigmaTwo k =
      Hyperbolic.figureEightVolume 0 / π + 2 * π * I * l := by
  obtain ⟨-, m, n, ω, hω, hp⟩ := hF
  obtain ⟨hV₁, -⟩ := hp sigmaOne
  obtain ⟨hV₂, -⟩ := hp sigmaTwo
  obtain ⟨μ, hμ⟩ := (exists_eq_of_isLeadingValue_regularPair m _).2
    (show (regularPair.conjugate (starRingEnd ℂ)).IsLeadingValue m (F.action sigmaOne) from hV₁)
  obtain ⟨ν, hν⟩ := (exists_eq_of_isLeadingValue_regularPair m _).1
    (show regularPair.IsLeadingValue m (F.action sigmaTwo) from hV₂)
  refine ⟨k - μ + ν, ?_⟩
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [Resurgence.ExponentialFamily.singularPoint, hμ, hν]
  push_cast
  field_simp
  linear_combination (24 * (π : ℂ) ^ 2 * (μ - ν)) * I_sq

/-- **The same on the Galois orbit**: one shift for the whole orbit. -/
theorem action_sub_figureEight
    {F : Resurgence.ExponentialFamily regularPair.galoisOrbit}
    (hF : regularPair.IsGaloisFamily F) (p q : regularPair.galoisOrbit)
    (hp : (p : Fin 2 → ℂ) = fun _ => starRingEnd ℂ regularShape)
    (hq : (q : Fin 2 → ℂ) = fun _ => regularShape) :
    ∃ μ : ℤ, F.action p - F.action q =
      2 * I * (Hyperbolic.figureEightVolume 0 : ℂ) + 4 * π ^ 2 * μ := by
  obtain ⟨-, m, n, ω, hω, h⟩ := (isGaloisFamily_iff _ F).1 hF
  obtain ⟨hV₁, -⟩ := h p (starRingEnd ℂ) fun t => congrFun hp t
  obtain ⟨hV₂, -⟩ := h q (RingHom.id ℂ) fun t => congrFun hq t
  obtain ⟨μ, hμ⟩ := (exists_eq_of_isLeadingValue_regularPair m _).2 hV₁
  obtain ⟨ν, hν⟩ := (exists_eq_of_isLeadingValue_regularPair m _).1 hV₂
  refine ⟨μ - ν, ?_⟩
  rw [hμ, hν]
  push_cast
  ring

/-- The printed series are also a Galois family on the orbit, which is all of `P` here. -/
theorem exists_isGaloisFamily_figureEight :
    ∃ (F : Resurgence.ExponentialFamily regularPair.galoisOrbit) (p : regularPair.galoisOrbit),
      regularPair.IsGaloisFamily F ∧ (p : Fin 2 → ℂ) = (fun _ => starRingEnd ℂ regularShape) ∧
        F.action p = I * (Hyperbolic.figureEightVolume 0 : ℂ) ∧
        PowerSeries.coeff 0 (F.series p) = fourthRoot ∧
        PowerSeries.coeff 1 (F.series p) =
          fourthRoot * (2 * π * I) * (11 / (72 * (I * Real.sqrt 3))) := by
  obtain ⟨F, hF, hV, -, h0, h1, -⟩ := exists_isSolutionFamily_figureEight
  exact ⟨_, ⟨_, galoisOrbit_figureEight.2.symm ▸ sigmaOne.2⟩,
    isGaloisFamily_restrict _ hF subset_rfl galoisOrbit_figureEight.2.le, rfl, hV, h0, h1⟩

/-- **What every Galois family of the figure-eight knot has**: growth at `e^(-π i / 3)` alone,
leading coefficients of eighth power `1/9` with opposite squares, and first coefficients that
are conjugate. -/
theorem isGaloisFamily_figureEight
    {F : Resurgence.ExponentialFamily regularPair.galoisOrbit}
    (hF : regularPair.IsGaloisFamily F) (p q : regularPair.galoisOrbit)
    (hp : (p : Fin 2 → ℂ) = fun _ => starRingEnd ℂ regularShape)
    (hq : (q : Fin 2 → ℂ) = fun _ => regularShape) :
    (F.action p).im = Hyperbolic.figureEightVolume 0 ∧
      (F.action q).im = -Hyperbolic.figureEightVolume 0 ∧
      PowerSeries.coeff 0 (F.series p) ^ 8 = 1 / 9 ∧
      PowerSeries.coeff 0 (F.series q) ^ 2 = -(PowerSeries.coeff 0 (F.series p) ^ 2) ∧
      ∃ n : ℤ,
        PowerSeries.coeff 1 (F.series p) = PowerSeries.coeff 0 (F.series p) *
          (2 * π * I) * (11 / (72 * (I * Real.sqrt 3)) + n / 24) ∧
        PowerSeries.coeff 1 (F.series q) = PowerSeries.coeff 0 (F.series q) *
          (2 * π * I) * (-(11 / (72 * (I * Real.sqrt 3))) + n / 24) := by
  obtain ⟨-, G, hG, hF⟩ := hF
  obtain ⟨h₁, hV₁, hs₁⟩ := hF p
  obtain ⟨h₂, hV₂, hs₂⟩ := hF q
  rw [hV₁, hV₂, hs₁, hs₂, show (⟨p, h₁⟩ : regularPair.nondegenerateCriticalPoints) = sigmaOne from
    Subtype.ext hp, show (⟨q, h₂⟩ : regularPair.nondegenerateCriticalPoints) = sigmaTwo from
    Subtype.ext hq]
  exact isSolutionFamily_figureEight hG

/-- **The singular points of the figure-eight knot** with the trivial connection adjoined: on
the lines `± Vol / π` between the two pairs and `± Vol / (2 π)` towards the trivial connection,
`2 π i` apart. -/
theorem singularPoint_figureEight
    {F : Resurgence.ExponentialFamily regularPair.nondegenerateCriticalPoints}
    (hF : regularPair.IsSolutionFamily F) (φ₀ : PowerSeries ℂ) (k : ℤ) :
    let G := F.adjoinTrivial φ₀
    (G.singularPoint (some sigmaOne) (some sigmaTwo) k).re = Hyperbolic.figureEightVolume 0 / π ∧
      (G.singularPoint (some sigmaOne) none k).re = Hyperbolic.figureEightVolume 0 / (2 * π) ∧
      (G.singularPoint none (some sigmaOne) k).re = -Hyperbolic.figureEightVolume 0 / (2 * π) ∧
      (G.singularPoint none (some sigmaTwo) k).re = Hyperbolic.figureEightVolume 0 / (2 * π) ∧
      G.singularPoint none none k = 2 * π * I * k := by
  obtain ⟨h₁, h₂, -⟩ := isSolutionFamily_figureEight hF
  have hπ := Real.pi_ne_zero
  intro G
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [G, Resurgence.ExponentialFamily.singularPoint,
      Resurgence.ExponentialFamily.adjoinTrivial, Complex.div_re, Complex.normSq, h₁, h₂] <;>
    field_simp
  ring

/-- Towards the trivial connection, of exponent `0`, the singular points are at minus the
exponents over `2 π i`, and back from it at plus the same, up to the lattice. -/
theorem singularPoint_adjoinTrivial {J : Type*} (F : Resurgence.ExponentialFamily J)
    (φ₀ : PowerSeries ℂ) (j : J) :
    (F.adjoinTrivial φ₀).singularPoint none (some j) 0 = -F.action j / (2 * π * I) ∧
      (F.adjoinTrivial φ₀).singularPoint (some j) none 0 = F.action j / (2 * π * I) := by
  simp [Resurgence.ExponentialFamily.singularPoint, Resurgence.ExponentialFamily.adjoinTrivial,
    neg_div]

/-! ### The trivial connection adjoined -/

/-- Stokes data move along a renumbering of the members and a common shift of the exponents. -/
theorem isStokesData_of_equiv {J K : Type*} {F : Resurgence.ExponentialFamily J}
    {G : Resurgence.ExponentialFamily K} (e : J ≃ K) (c : ℂ)
    (hV : ∀ j, G.action (e j) = F.action j + c) (hs : ∀ j, G.series (e j) = F.series j)
    {S : J → J → ℤ → ℂ} (h : F.IsStokesData S) :
    G.IsStokesData fun a b k => S (e.symm a) (e.symm b) k := by
  have hp : ∀ a b k, G.singularPoint (e a) (e b) k = F.singularPoint a b k := fun a b k => by
    simp [Resurgence.ExponentialFamily.singularPoint, hV]
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, fun a b k hk => ?_, fun θ => ?_⟩
  · obtain ⟨a, rfl⟩ := e.surjective a
    rw [hs]
    convert h1 a using 1
    ext ι
    exact ⟨fun ⟨b, k, hb⟩ => ⟨e.symm b, k, by rw [← hp]; simpa using hb⟩,
      fun ⟨b, k, hb⟩ => ⟨e b, k, by rw [hp]; exact hb⟩⟩
  · obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [hp] at hk
    simpa using h2 a b k hk
  · obtain ⟨r, hr, hθ⟩ := h3 θ
    refine ⟨r, hr, fun t ht => ?_⟩
    obtain ⟨u, l, hul, hsum⟩ := hθ t ht
    refine ⟨u ∘ e.symm, l ∘ e.symm, fun a => ?_, fun a => ?_⟩
    · obtain ⟨a, rfl⟩ := e.surjective a
      simpa [hs] using hul a
    · obtain ⟨a, rfl⟩ := e.surjective a
      let f : F.onRay a θ ≃ G.onRay (e a) θ :=
        (e.prodCongr (Equiv.refl ℤ)).subtypeEquiv fun p => by
          simp [Resurgence.ExponentialFamily.onRay, hp]
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      refine (f.hasSum_iff).1 ?_
      convert hsum a using 1
      ext ⟨⟨b, k⟩, hb⟩
      show S a (e.symm (e b)) k * Complex.exp (-G.singularPoint (e a) (e b) k / _) *
        l (e.symm (e b)) = _
      rw [hp, Equiv.symm_apply_apply]

/-- The two members of Stokes' example, the first at the trivial connection. -/
def trivialFirst : Fin 2 ≃ Option Unit where
  toFun := ![none, some ()]
  invFun o := o.elim 0 fun _ => 1
  left_inv j := by fin_cases j <;> rfl
  right_inv o := by rcases o with _ | ⟨⟩ <;> rfl

/-- The two members of Stokes' example, the second at the trivial connection. -/
def trivialLast : Fin 2 ≃ Option Unit where
  toFun := ![some (), none]
  invFun o := o.elim 1 fun _ => 0
  left_inv j := by fin_cases j <;> rfl
  right_inv o := by rcases o with _ | ⟨⟩ <;> rfl

/-- **The adjoined series has Stokes constants towards the old members**: with Borel transform
`log (1 + ζ)` at the trivial connection and one member of exponent `2 π i` and series `1`, the
constant from the trivial connection to it is `-2 π i` and there is no other. -/
theorem isStokesData_adjoinTrivial_logSeries :
    ((⟨fun _ : Unit => 2 * π * I, fun _ => 1⟩ : Resurgence.ExponentialFamily Unit).adjoinTrivial
        PowerSeries.LogLaplace.logSeries).IsStokesData
      (fun a b k => if a = none ∧ b = some () ∧ k = 0 then -(2 * π * I) else 0) := by
  convert isStokesData_of_equiv trivialFirst (2 * π * I) (fun j => ?_) (fun j => ?_)
    isStokesData_branchFamily using 1
  · funext a b k
    rcases a with _ | ⟨⟩ <;> rcases b with _ | ⟨⟩ <;>
      simp [single, branchConstants, trivialFirst]
  all_goals fin_cases j <;>
    simp [Resurgence.ExponentialFamily.adjoinTrivial, trivialFirst, branchFamily]

/-- **The trivial connection completes the Stokes data**: a member of exponent `-2 π i` with
Borel transform `log (1 + ζ)` has none by itself, and with the series `1` at exponent `0` adjoined
it has the constant `-2 π i` towards the trivial connection. -/
theorem isStokesData_adjoinTrivial_one :
    let F : Resurgence.ExponentialFamily Unit :=
      ⟨fun _ => -(2 * π * I), fun _ => PowerSeries.LogLaplace.logSeries⟩
    (F.adjoinTrivial 1).IsStokesData
        (fun a b k => if a = some () ∧ b = none ∧ k = 0 then -(2 * π * I) else 0) ∧
      (∀ S, (F.adjoinTrivial 1).IsStokesData S → S (some ()) none 0 = -(2 * π * I)) ∧
      ∀ S, ¬ F.IsStokesData S := by
  intro F
  refine ⟨?_, fun S hS => ?_, fun S hS => ?_⟩
  · convert isStokesData_of_equiv trivialLast 0 (fun j => ?_) (fun j => ?_)
      isStokesData_branchFamily using 1
    · funext a b k
      rcases a with _ | ⟨⟩ <;> rcases b with _ | ⟨⟩ <;>
        simp [single, branchConstants, trivialLast]
    all_goals fin_cases j <;>
      simp [F, Resurgence.ExponentialFamily.adjoinTrivial, trivialLast, branchFamily]
  · exact stokesData_branchFamily_eq (isStokesData_of_equiv (G := branchFamily)
      trivialLast.symm 0 (fun o => by
        rcases o with _ | ⟨⟩ <;>
          simp [F, Resurgence.ExponentialFamily.adjoinTrivial, trivialLast, branchFamily])
      (fun o => by
        rcases o with _ | ⟨⟩ <;>
          simp [F, Resurgence.ExponentialFamily.adjoinTrivial, trivialLast, branchFamily]) hS)
  · exact not_isStokesData_logSeries_alone _ (isStokesData_of_equiv
      (F := F) (G := ⟨fun _ => 0, fun _ => PowerSeries.LogLaplace.logSeries⟩)
      (Equiv.refl Unit) (2 * π * I) (fun _ => by simp [F]) (fun _ => rfl) hS)

/-- **The unknot**: no critical points, and its series `1` at the trivial connection makes a
family whose Stokes constants all vanish. -/
theorem isStokesData_adjoinTrivial_unknot {φ₀ : PowerSeries ℂ}
    (hφ : ColoredJones.IsTrivialConnectionSeries Knot.unknot.toSphere φ₀)
    (F : Resurgence.ExponentialFamily Empty) :
    (F.adjoinTrivial (PowerSeries.rescale (2 * π * I) φ₀)).IsStokesData 0 := by
  obtain rfl := hφ.eq KnotResurgence.AsymptoticsSanity.isTrivialConnectionSeries_unknot
  exact isStokesData_of_equiv
    (G := F.adjoinTrivial (PowerSeries.rescale (2 * π * I) 1))
    ⟨fun _ => none, fun _ => (), fun _ => rfl, fun o => by cases o; rfl; rename_i e; exact e.elim⟩
    0 (fun _ => by simp [Resurgence.ExponentialFamily.adjoinTrivial,
      Resurgence.StokesSanity.constant])
    (fun _ => by simp [Resurgence.ExponentialFamily.adjoinTrivial,
      Resurgence.StokesSanity.constant])
    Resurgence.StokesSanity.isStokesData_constant

/-- The coloured Jones polynomials of the figure-eight knot have no term linear in `h`. -/
theorem coeff_one_figureEight {f : PowerSeries ℂ}
    (hf : ColoredJones.IsTrivialConnectionSeries Knot.figureEight.toSphere f) :
    PowerSeries.coeff 1 f = 0 := by
  obtain ⟨P, hP0, hP⟩ := hf 1
  have h : P = 0 := Polynomial.eq_of_infinite_eval_eq _ _
    (Set.infinite_of_injective_forall_mem (f := fun N : ℕ => ((N + 1 : ℕ) : ℂ))
      (fun a b hab => by simpa using hab) fun N => by
        simp only [Set.mem_ofPred_eq]
        rw [hP _ (by omega), KnotResurgence.AsymptoticsSanity.sum_quarter,
          ColoredJones.moment_figureEight_eq]
        simp only [show (1 : ℕ) / 2 + 1 = 1 from rfl, Finset.sum_range_one, Finset.prod_range_zero,
          if_pos (show 0 < N + 1 by omega)]
        rw [show (1 : LaurentPolynomial ℤ) = LaurentPolynomial.C 1 * LaurentPolynomial.T 0 by simp,
          ← LaurentPolynomial.single_eq_C_mul_T,
          AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
        simp)
  simp [hP0, h]

/-- **The transseries of the figure-eight knot**: the series of the trivial connection, read off
from the coloured Jones polynomials as `1 - h² + ⋯`, beside the two at the critical points.  At
exponent `0` the adjoined member begins `1 + 4 π² τ²`, the three series differ, and all singular
points have real part `0`, `± Vol / π` or `± Vol / (2 π)`. -/
theorem transseries_figureEight {φ₀ : PowerSeries ℂ}
    (hφ : ColoredJones.IsTrivialConnectionSeries Knot.figureEight.toSphere φ₀)
    {F : Resurgence.ExponentialFamily regularPair.nondegenerateCriticalPoints}
    (hF : regularPair.IsSolutionFamily F) :
    let G := F.adjoinTrivial (PowerSeries.rescale (2 * π * I) φ₀)
    let v := Hyperbolic.figureEightVolume 0
    PowerSeries.coeff 0 (G.series none) = 1 ∧ PowerSeries.coeff 1 (G.series none) = 0 ∧
      PowerSeries.coeff 2 (G.series none) = 4 * π ^ 2 ∧
      Function.Injective G.series ∧
      ∀ a b k, (G.singularPoint a b k).re ∈
        ({0, v / π, -v / π, v / (2 * π), -v / (2 * π)} : Set ℝ) := by
  obtain ⟨h₁, h₂, hc, hsq, -⟩ := isSolutionFamily_figureEight hF
  obtain ⟨hall, -⟩ := eq_sigmaOne_or_eq_sigmaTwo
  intro G v
  have g0 : PowerSeries.coeff 0 (G.series none) = 1 := by
    simp [G, Resurgence.ExponentialFamily.adjoinTrivial, PowerSeries.coeff_rescale,
      KnotResurgence.AsymptoticsSanity.coeff_zero_figureEight hφ,
      -PowerSeries.coeff_zero_eq_constantCoeff]
  have hne : ∀ p, PowerSeries.coeff 0 (F.series p) ≠ 1 := fun p h => by
    rcases hall p with rfl | rfl
    · norm_num [h] at hc
    · rw [h, one_pow] at hsq
      have e : PowerSeries.coeff 0 (F.series sigmaOne) ^ 2 = -1 := by linear_combination hsq
      have h8 : PowerSeries.coeff 0 (F.series sigmaOne) ^ 8 = 1 := by
        rw [show ∀ z : ℂ, z ^ 8 = (z ^ 2) ^ 4 from fun z => by ring, e]
        norm_num
      rw [h8] at hc
      norm_num at hc
  refine ⟨g0, ?_, ?_, ?_, fun a b k => ?_⟩
  · simp [G, Resurgence.ExponentialFamily.adjoinTrivial, PowerSeries.coeff_rescale,
      coeff_one_figureEight hφ]
  · simp [G, Resurgence.ExponentialFamily.adjoinTrivial, PowerSeries.coeff_rescale,
      KnotResurgence.AsymptoticsSanity.coeff_two_figureEight hφ]
    linear_combination (-4 * (π : ℂ) ^ 2) * I_sq
  · have hold : F.series sigmaOne ≠ F.series sigmaTwo := fun h => by
      rw [h] at hc hsq
      have h0 : PowerSeries.coeff 0 (F.series sigmaTwo) ^ 2 = 0 := by linear_combination hsq / 2
      rw [show ∀ z : ℂ, z ^ 8 = (z ^ 2) ^ 4 from fun z => by ring, h0] at hc
      norm_num at hc
    have hnone : ∀ p, G.series (some p) ≠ G.series none := fun p h =>
      hne p ((congrArg (PowerSeries.coeff 0) h).trans g0)
    rintro (_ | p) (_ | q) h
    · rfl
    · exact absurd h.symm (hnone q)
    · exact absurd h (hnone p)
    · rcases hall p with rfl | rfl <;> rcases hall q with rfl | rfl
      exacts [rfl, absurd h hold, absurd h.symm hold, rfl]
  · have hπ := Real.pi_ne_zero
    obtain ⟨hab, h10, h01, h02, -⟩ :=
      singularPoint_figureEight hF (PowerSeries.rescale (2 * π * I) φ₀) k
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have hneg : ∀ a b, (G.singularPoint a b k).re = -(G.singularPoint b a k).re := fun a b => by
      simp [Resurgence.ExponentialFamily.singularPoint, Complex.div_re, Complex.normSq]
      ring
    have hzero : ∀ a, (G.singularPoint a a k).re = 0 := fun a => by
      simp [Resurgence.ExponentialFamily.singularPoint]
    rcases a with _ | p <;> rcases b with _ | q
    · simp [hzero]
    · rcases hall q with rfl | rfl
      · simp only [G, v, h01]; tauto
      · simp only [G, v, h02]; tauto
    · rcases hall p with rfl | rfl
      · simp only [G, v, h10]; tauto
      · simp only [hneg (some sigmaTwo) none, G, v, h02, neg_div]; tauto
    · rcases hall p with rfl | rfl <;> rcases hall q with rfl | rfl
      · simp [hzero]
      · simp only [G, v, hab]; tauto
      · simp only [hneg (some sigmaTwo) (some sigmaOne), G, v, hab, neg_div]; tauto
      · simp [hzero]

/-- The transseries of the figure-eight knot exist, with all three members. -/
theorem exists_transseries_figureEight :
    ∃ φ₀ F, ColoredJones.IsTrivialConnectionSeries Knot.figureEight.toSphere φ₀ ∧
      regularPair.IsSolutionFamily F ∧
      let G := F.adjoinTrivial (PowerSeries.rescale (2 * π * I) φ₀)
      PowerSeries.coeff 2 (G.series none) = 4 * π ^ 2 ∧
        PowerSeries.coeff 0 (G.series (some sigmaOne)) = fourthRoot ∧
        PowerSeries.coeff 1 (G.series (some sigmaOne)) =
          fourthRoot * (2 * π * I) * (11 / (72 * (I * Real.sqrt 3))) := by
  obtain ⟨φ₀, hφ⟩ := KnotResurgence.AsymptoticsSanity.exists_isTrivialConnectionSeries_figureEight
  obtain ⟨F, hF, -, -, h0, h1, -⟩ := exists_isSolutionFamily_figureEight
  exact ⟨φ₀, F, hφ, hF, (transseries_figureEight hφ hF).2.2.1, h0, h1⟩

/-- A datum with `det B = 0` is outside the domain. -/
theorem exists_forall_not_isSolutionFamily : ∃ E : NeumannZagierDatum (Fin 2),
    (∀ F, ¬ E.IsSolutionFamily F) ∧ ∀ (P : Set (Fin 2 → ℂ)) (F : Resurgence.ExponentialFamily P),
      ¬ E.IsGaloisFamily F := by
  obtain ⟨E, hE, -⟩ := Sanity.exists_datum_det_zero
  exact ⟨E, fun _ h => h.1 hE, fun _ _ ⟨_, _, h, _⟩ => h.1 hE⟩

end NeumannZagierDatum.GaloisFamilySanity

end
