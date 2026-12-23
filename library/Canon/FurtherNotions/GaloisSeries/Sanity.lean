/-
Tests of the normalised series at the Galois conjugates of a solution.
-/
import Canon.KnotResurgence.GaloisFamily.Sanity
import Canon.KnotResurgence.GeometricShape
import Canon.KnotResurgence.NeumannZagier.Sanity
import Canon.Lemmas.ExtendedBloch.TupleSymbol
import Canon.Lemmas.FurtherTheory.KnotResurgence.QuadType.RealDilogarithm
import Canon.Lemmas.FiniteTypeFoundations.BlochWignerAngles
import Canon.Lemmas.Supplements.KnotResurgence.ExponentLattice
import Canon.Lemmas.Supplements.KnotResurgence.FigureEightConjugates
import Canon.Lemmas.Supplements.KnotResurgence.OtherFlattening
import Canon.Lemmas.Supplements.KnotResurgence.RowOrder
import Canon.Lemmas.Supplements.KnotResurgence.TurnedLeadingValue
import Canon.Lemmas.FurtherNotions.PrintedFigureEight
import Canon.FurtherNotions.GaloisSeries

/-!
# Tests of the normalised series at the Galois conjugates

* A system of lifts has complex volumes as values, with the volumes of the conjugates as imaginary
  parts; so it is positive at geometric shapes.  It exists exactly when the conjugates are critical
  points.  For the exterior of a knot and a loop along its meridian this is so, and the systems are
  the translates of one by multiples of `4 π²` at each conjugate and one multiple of `π² / 6` for
  all.
* A normalised family consists of the expansions of the state integral, listed at the complex
  conjugate solutions, with a square root of `1 / δ` before each.  A datum has one, for either sign,
  exactly when it has expansions at the conjugates of its solution.  When one series is known, the
  others are determined up to their signs.
* All this does not depend on the flattening of the datum, and the complex volumes and the torsion
  do not depend on its quad types.  The multiple of `π² / 6` and the factor `exp (n ħ / 24)` do:
  with a fixed multiple or factor the volumes and the series would depend on these choices.
* With the datum of the figure-eight knot that Dimofte and Garoufalidis print, the series that
  Garoufalidis, Gu and Mariño print are such a family: exponent `i Vol` and
  `3^(-1/4) (1 + 11 ħ / (72 √-3) + ⋯)` at the geometric shapes `e^(π i / 3)`, exponent `-i Vol` and
  `i 3^(-1/4) (1 - 11 ħ / (72 √-3) + ⋯)` at their conjugates.
* Numbering the edges of the triangulation in another order changes the one-loop invariant by the
  sign of the permutation, and the normalised families are the same if `ε` is changed along with it.
-/

noncomputable section

open Complex NeumannZagierDatum FurtherNotions FurtherNotions.FigureEightSeries AdditionalLemmas

open NeumannZagierDatum.GaloisFamilySanity hiding coeff_normalisedSeries

open scoped Real

namespace Supplements.GaloisSeriesSanity

open Supplements.NeumannZagierDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)

/-! ### Complex conjugate solutions -/

/-- The complex conjugate of a conjugate of the solution is one too. -/
def conjPoint (p : D.galoisOrbit) : D.galoisOrbit :=
  ⟨fun t => starRingEnd ℂ ((p : ι → ℂ) t), by
    obtain ⟨σ, hσ⟩ := p.2
    exact ⟨(starRingEnd ℂ).comp σ, fun t => congrArg (starRingEnd ℂ) (hσ t)⟩⟩

/-- Conjugating twice changes nothing. -/
theorem conjPoint_conjPoint (p : D.galoisOrbit) : conjPoint D (conjPoint D p) = p :=
  Subtype.ext (funext fun _ => Complex.conj_conj _)

/-! ### Complex volumes with lifts -/

/-- **The values are complex volumes** of the solutions. -/
theorem isComplexVolume_of_isComplexVolumeLift {V : D.galoisOrbit → ℂ}
    (hV : IsComplexVolumeLift D V) (p : D.galoisOrbit) (σ : ℂ →+* ℂ)
    (hσ : ∀ t, starRingEnd ℂ ((p : ι → ℂ) t) = σ (D.z t)) :
    (D.conjugate σ).IsComplexVolume (V p) := by
  obtain ⟨m, h⟩ := hV
  obtain ⟨k, hk⟩ := h p σ hσ
  convert ComplexVolumeTests.isComplexVolume_add _ ⟨m, hk⟩ (-24 * k) using 1
  push_cast
  ring

open FiniteTypeFoundations in
/-- The Bloch–Wigner function takes one value at `z` and at the inverse of its complex conjugate. -/
theorem blochWigner_inv_conj (z : ℂ) :
    Complex.blochWigner (starRingEnd ℂ z)⁻¹ = Complex.blochWigner z := by
  by_cases him : z.im = 0
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = z := ⟨z.re, Complex.ext rfl him.symm⟩
    rw [conj_ofReal, ← ofReal_inv, FurtherTheory.QuadType.blochWigner_ofReal,
      FurtherTheory.QuadType.blochWigner_ofReal]
  have hs {u : ℂ} (h : u.im ≠ 0) : 1 - u ∈ slitPlane :=
    mem_slitPlane_iff.2 (.inr (by simpa using h))
  have hne {u : ℂ} (h : u.im ≠ 0) : u ≠ 0 ∧ u ≠ 1 := ⟨fun e => h (by simp [e]),
    fun e => h (by simp [e])⟩
  have hD {u : ℂ} (h : u.im ≠ 0) : Complex.blochWigner u = wignerShape ⟨u, hne h⟩ := by
    rw [wignerShape_eq_dilog _ (hs h), Complex.blochWigner, log_re, log_im, mul_comm]
  have h₁ : (starRingEnd ℂ z).im ≠ 0 := by simpa using him
  have h₂ : (starRingEnd ℂ z)⁻¹.im ≠ 0 := by
    rw [inv_im]
    exact div_ne_zero (neg_ne_zero.2 h₁) (normSq_pos.2 (hne h₁).1).ne'
  have hx {u : ℂ} (h : u.im ≠ 0) (x : Fin 4 → OnePoint ℂ)
      (hu : PreBloch.crossRatio (x 0) (x 1) (x 2) (x 3) = u) :
      blochWignerHom (PreBloch.tupleSymbol x) = Complex.blochWigner u := by
    subst hu
    rw [PreBloch.tupleSymbol_of_injective ((PreBloch.injective_iff_crossRatio x).2 (hne h)),
      blochWignerHom_symbol, hD h]
    rfl
  have h := congrArg blochWignerHom (PreBloch.tupleSymbol_swap_left ((0 : ℂ) : OnePoint ℂ)
    OnePoint.infty ((1 : ℂ) : OnePoint ℂ) (starRingEnd ℂ z : OnePoint ℂ))
  rw [map_neg, hx h₂ _ (by simp [PreBloch.crossRatio, PreBloch.det, PreBloch.coord]),
    hx h₁ _ (by simp [PreBloch.crossRatio, PreBloch.det, PreBloch.coord])] at h
  rw [h, hD h₁, hD him, wignerShape_of_eq_conj (z := ⟨z, hne him⟩) (hs him) rfl, neg_neg]

/-- **The imaginary part of `V(σ)` is the volume at `σ`**, the sum of the Bloch–Wigner dilogarithms
of the shapes. -/
theorem im_eq_sum {V : D.galoisOrbit → ℂ} (hV : IsComplexVolumeLift D V) (p : D.galoisOrbit) :
    (V p).im = ∑ t, Complex.blochWigner ((p : ι → ℂ) t) := by
  obtain ⟨σ, hσ⟩ := (conjPoint D p).2
  rw [ComplexVolumeTests.im_eq_sum_of_isComplexVolume _
    (isComplexVolume_of_isComplexVolumeLift D hV p σ hσ)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [show (D.conjugate σ).z t = starRingEnd ℂ ((p : ι → ℂ) t) from (hσ t).symm, one_div]
  exact blochWigner_inv_conj _

/-- **The geometric solution has its own volume**, not that of its mirror image: the value there has
positive imaginary part. -/
theorem im_pos_of_isGeometricShape {M : Type*} [TopologicalSpace M]
    {T : TuraevViro.GluedTetrahedra M} [DecidableEq T.Tet] (D : NeumannZagierDatum T.Tet)
    {V : D.galoisOrbit → ℂ} (hV : IsComplexVolumeLift D V) (p : D.galoisOrbit)
    (hp : T.IsGeometricShape p) : 0 < (V p).im := by
  rw [im_eq_sum D hV]
  exact hp.2.1

/-- **Every lift is allowed**, and one shift of all values by a multiple of `π² / 6`. -/
theorem isComplexVolumeLift_add {V : D.galoisOrbit → ℂ} (hV : IsComplexVolumeLift D V) (j : ℤ)
    (l : D.galoisOrbit → ℤ) :
    IsComplexVolumeLift D fun p => V p + j * (π ^ 2 / 6 : ℝ) + 4 * π ^ 2 * l p := by
  obtain ⟨m, h⟩ := hV
  refine ⟨m + j, fun p σ hσ => ?_⟩
  obtain ⟨k, hk⟩ := h p σ hσ
  refine ⟨k - l p, ?_⟩
  convert isLeadingValue_add hk j using 1
  push_cast
  ring

/-- Leading exponents over the same shapes differ by multiples of `2 π²`. -/
theorem sub_eq_of_isLeadingValue {m : ℤ} {V V' : ℂ} (h : D.IsLeadingValue m V)
    (h' : D.IsLeadingValue m V') : ∃ j : ℤ, V - V' = 2 * π ^ 2 * j :=
  have ⟨_, _, _, _, e⟩ := ExponentLattice.exists_sub_eq_of_isLeadingValue h h'
  ⟨_, e⟩

/-- **The shift is the same at all conjugates**: two systems of complex volumes of a datum differ by
one multiple of `π² / 6`, up to multiples of `2 π²`. -/
theorem exists_sub_eq_of_isComplexVolumeLift {V W : D.galoisOrbit → ℂ}
    (hV : IsComplexVolumeLift D V) (hW : IsComplexVolumeLift D W) :
    ∃ m : ℤ, ∀ p, ∃ j : ℤ, V p - W p = m * (π ^ 2 / 6 : ℝ) + 2 * π ^ 2 * j := by
  obtain ⟨m, hV⟩ := hV
  obtain ⟨n, hW⟩ := hW
  refine ⟨m - n, fun p => ?_⟩
  obtain ⟨σ, hσ⟩ := (conjPoint D p).2
  obtain ⟨k, hk⟩ := hV p σ hσ
  obtain ⟨l, hl⟩ := hW p σ hσ
  obtain ⟨j, hj⟩ := sub_eq_of_isLeadingValue _ hk
    (add_sub_cancel n m ▸ isLeadingValue_add hl (m - n))
  refine ⟨j - 2 * k + 2 * l, ?_⟩
  push_cast at hj ⊢
  linear_combination hj

/-- **One value fixes the others**, up to multiples of `2 π²`. -/
theorem exists_sub_eq_of_eq {V W : D.galoisOrbit → ℂ} (hV : IsComplexVolumeLift D V)
    (hW : IsComplexVolumeLift D W) {p₀ : D.galoisOrbit} (h : V p₀ = W p₀) (p : D.galoisOrbit) :
    ∃ j : ℤ, V p - W p = 2 * π ^ 2 * j := by
  obtain ⟨m, hm⟩ := exists_sub_eq_of_isComplexVolumeLift D hV hW
  obtain ⟨j₀, hj₀⟩ := hm p₀
  obtain ⟨j, hj⟩ := hm p
  refine ⟨j - j₀, ?_⟩
  rw [h, sub_self] at hj₀
  push_cast
  linear_combination hj - hj₀

/-- **The complex volumes do not depend on the flattening** of the datum. -/
theorem isComplexVolumeLift_withFlattening {f f'' : ι → ℤ}
    (h : D.A.mulVec f + D.B.mulVec f'' = D.ν) (V : D.galoisOrbit → ℂ) :
    IsComplexVolumeLift (withFlattening D h) V ↔ IsComplexVolumeLift D V :=
  (Equiv.subRight (3 * ∑ j, (f j - D.f j) * (D.f'' j + f'' j))).exists_congr fun _ =>
    forall_congr' fun _ => forall_congr' fun σ => forall_congr' fun _ => exists_congr fun _ =>
      isLeadingValue_withFlattening_iff (D.conjugate σ) h

open FurtherTheory.QuadType in
/-- The conjugates of a datum with other quad types have those quad types. -/
theorem conjugate_withQuadTypes (s : Finset ι) (σ : ℂ →+* ℂ) :
    (withQuadTypes D s).conjugate σ = withQuadTypes (D.conjugate σ) s := by
  have h : (fun j => σ (if j ∈ s then 1 - 1 / D.z j else D.z j)) =
      fun j => if j ∈ s then 1 - 1 / σ (D.z j) else σ (D.z j) := by
    funext j
    split_ifs <;> simp
  simp only [NeumannZagierDatum.conjugate, withQuadTypes, h]

open FurtherTheory.QuadType in
/-- A conjugate of the solution, as shapes for other quad types. -/
def turnPoint (s : Finset ι) (p : D.galoisOrbit) : (withQuadTypes D s).galoisOrbit :=
  ⟨fun j => if j ∈ s then 1 - 1 / (p : ι → ℂ) j else (p : ι → ℂ) j, by
    obtain ⟨σ, hσ⟩ := p.2
    refine ⟨σ, fun j => ?_⟩
    simp only [hσ j]
    exact (congrFun (congrArg NeumannZagierDatum.z (conjugate_withQuadTypes D s σ)) j).symm⟩

open FurtherTheory.QuadType in
/-- The embedding of the turned shapes is that of the shapes. -/
theorem conj_turnPoint_iff (s : Finset ι) (σ : ℂ →+* ℂ) (p : D.galoisOrbit) (j : ι) :
    starRingEnd ℂ ((turnPoint D s p : ι → ℂ) j) = σ ((withQuadTypes D s).z j) ↔
      starRingEnd ℂ ((p : ι → ℂ) j) = σ (D.z j) := by
  by_cases hj : j ∈ s <;> simp [turnPoint, withQuadTypes, hj]

open FurtherTheory.QuadType in
/-- **The complex volumes do not depend on the quad types** of the datum. -/
theorem isComplexVolumeLift_withQuadTypes (s : Finset ι)
    (V : (withQuadTypes D s).galoisOrbit → ℂ) :
    IsComplexVolumeLift (withQuadTypes D s) V ↔
      IsComplexVolumeLift D fun p => V (turnPoint D s p) := by
  refine (Equiv.addRight (∑ j, if j ∈ s then 1 + 3 * D.f'' j * (2 * D.f j + D.f'' j - 2)
    else 0)).exists_congr fun m => ⟨fun h p σ hσ => ?_, fun h q σ hσ => ?_⟩
  · have := h (turnPoint D s p) σ fun j => (conj_turnPoint_iff D s σ p j).2 (hσ j)
    rw [conjugate_withQuadTypes] at this
    exact (exists_isLeadingValue_withQuadTypes_iff (D.conjugate σ) s).1 this
  · obtain ⟨p, rfl⟩ : ∃ p, turnPoint D s p = q := by
      obtain ⟨ρ, hρ⟩ := q.2
      refine ⟨⟨fun j => ρ (D.z j), ρ, fun _ => rfl⟩, Subtype.ext (funext fun j => ?_)⟩
      rw [hρ j]
      exact (congrFun (congrArg NeumannZagierDatum.z (conjugate_withQuadTypes D s ρ)) j).symm
    rw [conjugate_withQuadTypes]
    exact (exists_isLeadingValue_withQuadTypes_iff (D.conjugate σ) s).2
      (h p σ fun j => (conj_turnPoint_iff D s σ p j).1 (hσ j))

/-- **Complex volumes exist exactly at critical points**: a datum has a system of lifts when the
state integral has all conjugates of its solution as critical points. -/
theorem exists_isComplexVolumeLift_iff :
    (∃ V, IsComplexVolumeLift D V) ↔ D.galoisOrbit ⊆ D.criticalShapes := by
  constructor
  · rintro ⟨V, hV⟩ z ⟨σ, hσ⟩
    obtain rfl : z = fun t => σ (D.z t) := funext hσ
    exact (CriticalPointSanity.z_mem_criticalShapes_iff (D.conjugate σ)).2
      ⟨_, isComplexVolume_of_isComplexVolumeLift D hV (conjPoint D ⟨_, σ, hσ⟩) σ fun t =>
        Complex.conj_conj _⟩
  · intro h
    have key (p : D.galoisOrbit) : ∃ V, ∀ σ : ℂ →+* ℂ,
        (∀ t, starRingEnd ℂ ((p : ι → ℂ) t) = σ (D.z t)) →
          (D.conjugate σ).IsLeadingValue 0 V := by
      obtain ⟨σ, hσ⟩ := (conjPoint D p).2
      have hp : (D.conjugate σ).z ∈ D.criticalShapes := by
        rw [show (D.conjugate σ).z = conjPoint D p from (funext hσ).symm]
        exact h (conjPoint D p).2
      obtain ⟨-, Z, Z'', hexp, heq⟩ := D.mem_criticalShapes_iff.1 hp
      obtain ⟨V, hV⟩ : ∃ V, (D.conjugate σ).IsLeadingValue 0 V := ⟨_, Z, Z'', hexp, heq, rfl⟩
      refine ⟨V, fun ρ hρ => ?_⟩
      rwa [conjugate_congr D fun t => (hρ t).symm.trans (hσ t)]
    choose V hV using key
    exact ⟨V, 0, fun p σ hσ => ⟨0, by simpa using hV p σ hσ⟩⟩

open scoped Manifold in
/-- **The complex volumes of a knot.**  For a triangulation of the exterior of a knot and a loop
along its meridian there is a system of complex volumes, and the others differ from it by one
multiple of `π² / 6` and by any multiples of `4 π²`. -/
theorem exists_isComplexVolumeLift_iff_of_isMeridianLoop
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {N : Knot.Tube K} {T : TuraevViro.GluedTetrahedra ↥N.exterior} {L : T.CuspLoop}
    [DecidableEq T.Tet] {D : NeumannZagierDatum T.Tet} (hL : N.IsMeridianLoop T L)
    (hD : T.IsNeumannZagierDatum L D) :
    ∃ V₀ : D.galoisOrbit → ℂ, ∀ V, IsComplexVolumeLift D V ↔ ∃ (m : ℤ) (l : D.galoisOrbit → ℤ),
      V = fun p => V₀ p + m * (π ^ 2 / 6 : ℝ) + 4 * π ^ 2 * l p := by
  obtain ⟨V₀, h₀⟩ := (exists_isComplexVolumeLift_iff D).2
    (FurtherTheory.CriticalSolutions.galoisOrbit_subset_criticalShapes hL hD)
  refine ⟨V₀, fun V => ⟨fun ⟨m, h⟩ => ?_, ?_⟩⟩
  · obtain ⟨n, h₀⟩ := h₀
    have key (p : D.galoisOrbit) : ∃ l : ℤ,
        V p = V₀ p + (m - n : ℤ) * (π ^ 2 / 6 : ℝ) + 4 * π ^ 2 * l := by
      obtain ⟨σ, hσ⟩ := (conjPoint D p).2
      obtain ⟨k, hk⟩ := h p σ hσ
      obtain ⟨k₀, hk₀⟩ := h₀ p σ hσ
      obtain ⟨j, hj⟩ := ExponentLattice.exists_sub_eq_of_isMeridianLoop (D := D.conjugate σ)
        hD.1 hL hD.2.2.1 hk (add_sub_cancel n m ▸ isLeadingValue_add hk₀ (m - n))
      refine ⟨j - k + k₀, ?_⟩
      push_cast at hj ⊢
      linear_combination hj
    choose l hl using key
    exact ⟨m - n, l, funext hl⟩
  · rintro ⟨m, l, rfl⟩
    exact isComplexVolumeLift_add D h₀ m l

/-- The printed datum is the one that the tests of Neumann–Zagier data use. -/
theorem printedPair_eq : printedPair = NeumannZagierDatum.Sanity.figureEightDG := by
  have h : regularShape = NeumannZagierDatum.Sanity.w := by
    rw [regularShape_eq]
    apply Complex.ext
    · rw [exp_ofReal_mul_I_re, Real.cos_pi_div_three, NeumannZagierDatum.Sanity.w]
    · rw [exp_ofReal_mul_I_im, Real.sin_pi_div_three, NeumannZagierDatum.Sanity.w]
  simp only [printedPair, NeumannZagierDatum.Sanity.figureEightDG, h]

/-- **The complex volumes of the figure-eight knot**: `i Vol` at the geometric shapes `e^(π i / 3)`
and `-i Vol` at their conjugates, up to multiples of `4 π²` and one multiple of `π² / 6`. -/
theorem isComplexVolumeLift_figureEight_iff (V : printedPair.galoisOrbit → ℂ)
    (p q : printedPair.galoisOrbit) (hp : (p : Fin 2 → ℂ) = fun _ => regularShape)
    (hq : (q : Fin 2 → ℂ) = fun _ => starRingEnd ℂ regularShape) :
    IsComplexVolumeLift printedPair V ↔ ∃ m a b : ℤ,
      V p = I * (Hyperbolic.figureEightVolume 0 : ℂ) + m * (π ^ 2 / 6 : ℝ) + 4 * π ^ 2 * a ∧
        V q = -(I * (Hyperbolic.figureEightVolume 0 : ℂ)) + m * (π ^ 2 / 6 : ℝ) +
          4 * π ^ 2 * b := by
  constructor
  · rintro ⟨m, h⟩
    obtain ⟨k, hk⟩ := h p (starRingEnd ℂ) fun t => by
      rw [hp]
      rfl
    obtain ⟨l, hl⟩ := h q (RingHom.id ℂ) fun t => by
      rw [hq]
      exact Complex.conj_conj _
    obtain ⟨μ, hμ⟩ := (exists_eq_of_isLeadingValue_printedPair _).2
      (add_neg_cancel m ▸ isLeadingValue_add hk (-m))
    obtain ⟨ν, hν⟩ := (exists_eq_of_isLeadingValue_printedPair _).1
      (add_neg_cancel m ▸ isLeadingValue_add hl (-m))
    refine ⟨m, μ - k, ν - l, ?_, ?_⟩
    · push_cast at hμ ⊢
      linear_combination hμ
    · push_cast at hν ⊢
      linear_combination hν
  · rintro ⟨m, a, b, ha, hb⟩
    refine ⟨m, fun r σ hσ => ?_⟩
    obtain ⟨p', q', E, V', -, hall, hE, hV, ⟨hp', hVp, -⟩, hq', hVq, -⟩ :=
      exists_conjugates_printedPair
    rw [hE r σ hσ]
    rcases hall r with rfl | rfl
    · obtain rfl : r = p := Subtype.ext (hp'.trans hp.symm)
      exact ⟨-a, by
        convert zero_add m ▸ isLeadingValue_add (hV r).1 m using 1
        rw [ha, hVp]
        push_cast
        ring⟩
    · obtain rfl : r = q := Subtype.ext (hq'.trans hq.symm)
      exact ⟨-b, by
        convert zero_add m ▸ isLeadingValue_add (hV r).1 m using 1
        rw [hb, hVq]
        push_cast
        ring⟩

/-! ### Normalised families -/

/-- The square of a sign is `1`. -/
theorem units_sq (ε : ℤˣ) : ((ε : ℤ) : ℂ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- **The members are the expansions of the state integral**, listed at the complex conjugate
solutions, with lifts as exponents and a square root of `1 / δ` as leading coefficient. -/
theorem isNormalisedGaloisFamily_iff (ε : ℤˣ) (F : Resurgence.ExponentialFamily D.galoisOrbit) :
    IsNormalisedGaloisFamily D ε F ↔
      IsComplexVolumeLift D F.action ∧
      (∃ V, D.IsGaloisFamily ⟨V, fun p => F.series (conjPoint D p)⟩) ∧
      ∀ (p : D.galoisOrbit) (σ : ℂ →+* ℂ), (∀ t, starRingEnd ℂ ((p : ι → ℂ) t) = σ (D.z t)) →
        PowerSeries.constantCoeff (F.series p) ^ 2 * (2 * I * (ε : ℤ) * σ D.oneLoop) = 1 := by
  have hε := units_sq ε
  have hc (p : D.galoisOrbit) (σ : ℂ →+* ℂ) (hσ : ∀ t, (p : ι → ℂ) t = σ (D.z t)) (t : ι) :
      starRingEnd ℂ ((conjPoint D p : ι → ℂ) t) = σ (D.z t) := (Complex.conj_conj _).trans (hσ t)
  constructor
  · rintro ⟨hB, hV, n, h⟩
    refine ⟨hV, ?_, fun p σ hσ => ?_⟩
    · obtain ⟨m, hm⟩ := hV
      choose σ hσ using fun p : D.galoisOrbit => p.2
      choose k hk using fun p => hm (conjPoint D p) (σ p) (hc p (σ p) (hσ p))
      refine ⟨fun p => F.action (conjPoint D p) + 4 * π ^ 2 * k p, (isGaloisFamily_iff D _).2
        ⟨hB, m, n, -I * (ε : ℤ), ?_, fun p ρ hρ => ⟨?_, ?_⟩⟩⟩
      · rw [mul_pow, neg_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul I, I_sq, pow_mul (ε : ℂ), hε]
        norm_num
      · rw [conjugate_congr D fun t => (hρ t).symm.trans (hσ p t)]
        exact hk p
      · obtain ⟨c, hc, hs⟩ := h (conjPoint D p) ρ (hc p ρ hρ)
        rw [ComplexVolumeTests.oneLoop_conjugate] at hc
        refine ⟨c, ?_, by rw [hs, normalisedSeries_conjugate]⟩
        rw [map_mul, map_ofNat]
        linear_combination (-I * (ε : ℤ)) * hc + 2 * c ^ 2 * ρ D.oneLoop * (ε : ℤ) ^ 2 * I_sq -
          2 * c ^ 2 * ρ D.oneLoop * hε
    · obtain ⟨c, hc, hs⟩ := h p σ hσ
      rwa [hs, constantCoeff_smul_expansion, ← ComplexVolumeTests.oneLoop_conjugate]
  · rintro ⟨hV, ⟨V, hF⟩, hr⟩
    obtain ⟨hB, m, n, ω, -, h⟩ := (isGaloisFamily_iff D _).1 hF
    refine ⟨hB, hV, n, fun p σ hσ => ?_⟩
    obtain ⟨-, c, -, hs⟩ := h (conjPoint D p) σ hσ
    simp only [conjPoint_conjPoint, ← normalisedSeries_conjugate] at hs
    have := hr p σ hσ
    rw [hs, constantCoeff_smul_expansion] at this
    exact ⟨c, by rwa [ComplexVolumeTests.oneLoop_conjugate], hs⟩

/-- **A datum has a normalised family, for either sign, exactly when it has expansions at the
conjugates** of its solution. -/
theorem exists_isNormalisedGaloisFamily_iff (ε : ℤˣ) :
    (∃ F, IsNormalisedGaloisFamily D ε F) ↔
      ∃ F : Resurgence.ExponentialFamily D.galoisOrbit, D.IsGaloisFamily F := by
  refine ⟨fun ⟨F, hF⟩ => ?_, fun ⟨F, hF⟩ => ?_⟩
  · obtain ⟨-, ⟨V, hV⟩, -⟩ := (isNormalisedGaloisFamily_iff D ε F).1 hF
    exact ⟨_, hV⟩
  obtain ⟨hB, m, n, ω, hω, h⟩ := (isGaloisFamily_iff D F).1 hF
  have hω0 : ω ≠ 0 := fun h => by simp [h] at hω
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-I * (ε : ℤ) / ω) two_pos
  refine ⟨⟨fun p => F.action (conjPoint D p), fun p => ζ • F.series (conjPoint D p)⟩, hB,
    ⟨m, fun p σ hσ => ⟨0, ?_⟩⟩, n, fun p σ hσ => ?_⟩
  · simpa using (h (conjPoint D p) σ hσ).1
  obtain ⟨-, c, hc, hs⟩ := h (conjPoint D p) σ hσ
  refine ⟨ζ * c, ?_, by simp only [hs, smul_smul, normalisedSeries_conjugate]⟩
  rw [map_mul, map_ofNat] at hc
  have h1 : ζ ^ 2 * ω = -I * (ε : ℤ) := by rw [hζ, div_mul_cancel₀ _ hω0]
  rw [ComplexVolumeTests.oneLoop_conjugate]
  linear_combination ζ ^ 2 * I * (ε : ℤ) * hc + I * (ε : ℤ) * h1 - (ε : ℤ) ^ 2 * I_sq + units_sq ε

open scoped Manifold in
/-- **The normalised families of a knot**: for a triangulation of the exterior of a knot and a loop
along its meridian there is one for either sign, if `det B` and the one-loop invariant are not
zero. -/
theorem exists_isNormalisedGaloisFamily_of_isMeridianLoop
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {N : Knot.Tube K} {T : TuraevViro.GluedTetrahedra ↥N.exterior} {L : T.CuspLoop}
    [DecidableEq T.Tet] {D : NeumannZagierDatum T.Tet} (hL : N.IsMeridianLoop T L)
    (hD : T.IsNeumannZagierDatum L D) (hB : D.B.det ≠ 0) (hτ : D.oneLoop ≠ 0) (ε : ℤˣ) :
    ∃ F, IsNormalisedGaloisFamily D ε F := by
  refine (exists_isNormalisedGaloisFamily_iff D ε).2 ((exists_isGaloisFamily_iff D).2
    ⟨hB, subset_rfl, fun z hz => ⟨FurtherTheory.CriticalSolutions.galoisOrbit_subset_criticalShapes
      hL hD hz, fun _ => ?_⟩⟩)
  obtain ⟨σ, hσ⟩ := hz
  obtain rfl : z = fun t => σ (D.z t) := funext hσ
  change (D.conjugate σ).oneLoop ≠ 0
  rw [ComplexVolumeTests.oneLoop_conjugate]
  exact (map_ne_zero σ).2 hτ

/-- **The choices that remain**: two normalised families for one sign have the same series up to one
factor `exp (k ħ / 24)` and a sign at each conjugate, and the same exponents up to one multiple of
`π² / 6` and multiples of `2 π²`. -/
theorem isNormalisedGaloisFamily_ambiguity {ε : ℤˣ}
    {F G : Resurgence.ExponentialFamily D.galoisOrbit}
    (hF : IsNormalisedGaloisFamily D ε F) (hG : IsNormalisedGaloisFamily D ε G) :
    ∃ m k : ℤ, ∀ p,
      (∃ j : ℤ, G.action p - F.action p = m * (π ^ 2 / 6 : ℝ) + 2 * π ^ 2 * j) ∧
      ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ G.series p =
        s • (PowerSeries.rescale (2 * π * I)
          (PowerSeries.rescale ((k : ℂ) / 24) (PowerSeries.exp ℂ)) * F.series p) := by
  obtain ⟨-, hV, n, h⟩ := hF
  obtain ⟨-, hW, n', h'⟩ := hG
  obtain ⟨m, hm⟩ := exists_sub_eq_of_isComplexVolumeLift D hW hV
  refine ⟨m, n' - n, fun p => ⟨hm p, ?_⟩⟩
  obtain ⟨σ, hσ⟩ := (conjPoint D p).2
  obtain ⟨c, hc, hs⟩ := h p σ hσ
  obtain ⟨c', hc', hs'⟩ := h' p σ hσ
  rcases eq_or_eq_neg_of_sq_mul_eq one_ne_zero hc hc' (ζ := 1) (by simp) with e | e
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [hs', hs, normalisedSeries_shift _ n n', map_mul, e, one_mul, one_smul, mul_smul_comm]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [hs', hs, normalisedSeries_shift _ n n', map_mul, e, one_mul, mul_smul_comm, neg_smul,
      neg_smul, one_smul]

/-- **One series fixes the others**, up to their signs. -/
theorem series_eq_or_eq_neg {ε : ℤˣ} {F G : Resurgence.ExponentialFamily D.galoisOrbit}
    (hF : IsNormalisedGaloisFamily D ε F) (hG : IsNormalisedGaloisFamily D ε G)
    {p₀ : D.galoisOrbit} (h : G.series p₀ = F.series p₀) (p : D.galoisOrbit) :
    G.series p = F.series p ∨ G.series p = -F.series p := by
  obtain ⟨m, k, hk⟩ := isNormalisedGaloisFamily_ambiguity D hF hG
  set e := PowerSeries.rescale (2 * π * I : ℂ)
    (PowerSeries.rescale ((k : ℂ) / 24) (PowerSeries.exp ℂ)) with he
  have he1 : e = 1 := by
    obtain ⟨-, s, hs, h₀⟩ := hk p₀
    obtain ⟨σ, hσ⟩ := (conjPoint D p₀).2
    obtain ⟨-, -, n, hn⟩ := hF
    obtain ⟨c, hc, hc'⟩ := hn p₀ σ hσ
    have h0 : PowerSeries.constantCoeff (F.series p₀) ≠ 0 := fun h0 => by
      rw [hc', constantCoeff_smul_expansion] at h0
      simp [h0] at hc
    have hne : F.series p₀ ≠ 0 := fun h => h0 (by rw [h, map_zero])
    have h1 : s • e = 1 := mul_right_cancel₀ hne (by rw [smul_mul_assoc, ← h₀, h, one_mul])
    have h2 : PowerSeries.constantCoeff e = 1 := by
      rw [he, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [PowerSeries.coeff_rescale]
    have h3 : s = 1 := by simpa [h2] using congrArg PowerSeries.constantCoeff h1
    rwa [h3, one_smul] at h1
  obtain ⟨-, s, hs, h⟩ := hk p
  rw [he1, one_mul] at h
  rcases hs with rfl | rfl
  · exact Or.inl (by rw [h, one_smul])
  · exact Or.inr (by rw [h, neg_smul, one_smul])

/-- **The normalised families do not depend on the flattening** of the datum, if the sign `ε`
changes along with the one-loop invariant. -/
theorem isNormalisedGaloisFamily_withFlattening {f f'' : ι → ℤ}
    (h : D.A.mulVec f + D.B.mulVec f'' = D.ν) (ε : ℤˣ)
    (F : Resurgence.ExponentialFamily D.galoisOrbit) :
    IsNormalisedGaloisFamily (withFlattening D h)
        ((∑ j, (D.f j * f'' j - D.f'' j * f j)).negOnePow * ε) F ↔
      IsNormalisedGaloisFamily D ε F := by
  refine and_congr_right fun hB => ?_
  rw [isComplexVolumeLift_withFlattening]
  refine and_congr_right fun ⟨m, hm⟩ => ?_
  refine (Equiv.subRight (3 * ∑ j, (f j + D.f j) * (f'' j - D.f'' j))).exists_congr fun n =>
    forall_congr' fun p => forall_congr' fun σ => forall_congr' fun hσ => exists_congr fun c => ?_
  obtain ⟨k, hk⟩ := hm p σ hσ
  have ho : ((withFlattening D h).conjugate σ).oneLoop =
      (((∑ j, (D.f j * f'' j - D.f'' j * f j)).negOnePow : ℤ) : ℂ) * (D.conjugate σ).oneLoop :=
    oneLoop_withFlattening (D.conjugate σ) h hk
  have hs : ((withFlattening D h).conjugate σ).normalisedSeries n =
      (D.conjugate σ).normalisedSeries (n - 3 * ∑ j, (f j + D.f j) * (f'' j - D.f'' j)) :=
    normalisedSeries_withFlattening (D.conjugate σ) h hB n
  have e (s : ℤˣ) (τ : ℂ) : 2 * I * ((s * ε : ℤˣ) : ℤ) * ((s : ℤ) * τ) = 2 * I * (ε : ℤ) * τ := by
    push_cast
    linear_combination 2 * I * (ε : ℤ) * τ * units_sq s
  rw [ho, hs, e]
  rfl

open FurtherTheory.QuadType in
/-- **The torsion does not depend on the quad types** of the datum: the leading coefficients of the
normalised series are the same up to signs, if the sign `ε` changes along with the one-loop
invariant. -/
theorem constantCoeff_sq_withQuadTypes (s : Finset ι) {ε : ℤˣ}
    {F : Resurgence.ExponentialFamily (withQuadTypes D s).galoisOrbit}
    {G : Resurgence.ExponentialFamily D.galoisOrbit}
    (hF : IsNormalisedGaloisFamily (withQuadTypes D s)
      ((∏ j ∈ s, (1 + D.f'' j).negOnePow) * ε) F) (hG : IsNormalisedGaloisFamily D ε G)
    (p : D.galoisOrbit) :
    PowerSeries.constantCoeff (F.series (turnPoint D s p)) ^ 2 =
      PowerSeries.constantCoeff (G.series p) ^ 2 := by
  obtain ⟨σ, hσ⟩ := (conjPoint D p).2
  obtain ⟨-, -, hF⟩ := (isNormalisedGaloisFamily_iff _ _ F).1 hF
  obtain ⟨-, -, hG⟩ := (isNormalisedGaloisFamily_iff D ε G).1 hG
  have h1 := hF (turnPoint D s p) σ fun j => (conj_turnPoint_iff D s σ p j).2 (hσ j)
  have h2 := hG p σ hσ
  have hu := units_sq (∏ j ∈ s, (1 + D.f'' j).negOnePow)
  rw [oneLoop_withQuadTypes, map_mul, map_intCast, Units.val_mul, Int.cast_mul] at h1
  have h0 : 2 * I * (ε : ℤ) * σ D.oneLoop ≠ 0 := right_ne_zero_of_mul_eq_one h2
  refine mul_right_cancel₀ h0 ?_
  linear_combination h1 - h2 - PowerSeries.constantCoeff (F.series (turnPoint D s p)) ^ 2 *
    (2 * I * (ε : ℤ) * σ D.oneLoop) * hu

/-- **The two signs differ by a factor `i`**: the series of one sign times `i` are those of the
other, and no family is normalised for both. -/
theorem isNormalisedGaloisFamily_neg (ε : ℤˣ) (F : Resurgence.ExponentialFamily D.galoisOrbit) :
    (IsNormalisedGaloisFamily D (-ε) ⟨F.action, fun p => I • F.series p⟩ ↔
      IsNormalisedGaloisFamily D ε F) ∧
      (IsNormalisedGaloisFamily D ε F → ¬ IsNormalisedGaloisFamily D (-ε) F) := by
  refine ⟨⟨fun ⟨hB, hV, n, h⟩ => ⟨hB, hV, n, fun p σ hσ => ?_⟩,
    fun ⟨hB, hV, n, h⟩ => ⟨hB, hV, n, fun p σ hσ => ?_⟩⟩, fun ⟨_, _, n, h⟩ ⟨_, _, n', h'⟩ => ?_⟩
  · obtain ⟨c, hc, hs⟩ := h p σ hσ
    refine ⟨-I * c, ?_, ?_⟩
    · push_cast at hc
      linear_combination hc + 2 * c ^ 2 * I * (ε : ℤ) * (D.conjugate σ).oneLoop * I_sq
    · have : F.series p = -I • (I • F.series p) := by
        rw [smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]
      rw [this, show I • F.series p = _ from hs, smul_smul]
  · obtain ⟨c, hc, hs⟩ := h p σ hσ
    refine ⟨I * c, ?_, by simp only [hs, smul_smul]⟩
    push_cast
    linear_combination hc - 2 * c ^ 2 * I * (ε : ℤ) * (D.conjugate σ).oneLoop * I_sq
  · let p : D.galoisOrbit := ⟨D.z, RingHom.id ℂ, fun _ => rfl⟩
    obtain ⟨σ, hσ⟩ := (conjPoint D p).2
    obtain ⟨c, hc, hs⟩ := h p σ hσ
    obtain ⟨c', hc', hs'⟩ := h' p σ hσ
    have e : c = c' := by
      rw [← constantCoeff_smul_expansion (D.conjugate σ) c (2 * π * I) n, ← hs, hs',
        constantCoeff_smul_expansion]
    push_cast at hc'
    rw [← e] at hc'
    have : (2 : ℂ) = 0 := by linear_combination -hc - hc'
    exact two_ne_zero this

/-! ### The figure-eight knot -/

/-- **The series that Garoufalidis, Gu and Mariño print for the figure-eight knot are normalised**,
with the datum that Dimofte and Garoufalidis print: at the geometric shapes `e^(π i / 3)` the
exponent is `i Vol` and the series begins `3^(-1/4) (1 + 11 ħ / (72 √-3))`, at their conjugates the
exponent is `-i Vol` and the series begins `i 3^(-1/4) (1 - 11 ħ / (72 √-3))`. -/
theorem exists_isNormalisedGaloisFamily_figureEight :
    ∃ (F : Resurgence.ExponentialFamily printedPair.galoisOrbit)
      (p q : printedPair.galoisOrbit), IsNormalisedGaloisFamily printedPair 1 F ∧
      ((p : Fin 2 → ℂ) = fun _ => regularShape) ∧
      ((q : Fin 2 → ℂ) = fun _ => starRingEnd ℂ regularShape) ∧
      (F.action p = I * (Hyperbolic.figureEightVolume 0 : ℂ) ∧
        PowerSeries.coeff 0 (F.series p) = (((Real.sqrt 3)⁻¹.sqrt : ℝ) : ℂ) ∧
        PowerSeries.coeff 1 (F.series p) = (((Real.sqrt 3)⁻¹.sqrt : ℝ) : ℂ) * (2 * π * I) *
          (11 / (72 * (I * Real.sqrt 3)))) ∧
      F.action q = -(I * (Hyperbolic.figureEightVolume 0 : ℂ)) ∧
        PowerSeries.coeff 0 (F.series q) = I * (((Real.sqrt 3)⁻¹.sqrt : ℝ) : ℂ) ∧
        PowerSeries.coeff 1 (F.series q) = I * (((Real.sqrt 3)⁻¹.sqrt : ℝ) : ℂ) * (2 * π * I) *
          -(11 / (72 * (I * Real.sqrt 3))) := by
  classical
  obtain ⟨p, q, E, V, hne, hall, hE, hV, ⟨hp, hVp, hτp, hsp⟩, hq, hVq, hτq, hsq⟩ :=
    exists_conjugates_printedPair
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (((Real.sqrt 3)⁻¹.sqrt : ℝ) : ℂ) := ⟨_, rfl⟩
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr : c ^ 2 * Real.sqrt 3 = 1 := by
    rw [hc, ← ofReal_pow, Real.sq_sqrt (by positivity), ← ofReal_mul, inv_mul_cancel₀ h3.ne',
      ofReal_one]
  rw [← hc]
  let d (r : printedPair.galoisOrbit) : ℂ := if r = p then c else I * c
  have hdp : d p = c := if_pos rfl
  have hdq : d q = I * c := if_neg hne.symm
  have h0 (r) : PowerSeries.coeff 0 (d r • PowerSeries.rescale (2 * π * I)
      (E r).perturbativeSeries) = d r := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_smul_perturbativeSeries]
  have h1 (r) : PowerSeries.coeff 1 (d r • PowerSeries.rescale (2 * π * I)
      (E r).perturbativeSeries) =
        d r * (2 * π * I) * PowerSeries.coeff 1 (E r).perturbativeSeries := by
    rw [map_smul, smul_eq_mul, PowerSeries.coeff_rescale, pow_one]
    ring
  refine ⟨⟨V, fun r => d r • PowerSeries.rescale (2 * π * I) (E r).perturbativeSeries⟩, p, q,
    ⟨by simp [printedPair, Matrix.det_fin_two], ⟨0, fun r σ hσ => ⟨0, by simpa [hE r σ hσ] using
      (hV r).1⟩⟩, 0, fun r σ hσ => ⟨d r, ?_, by rw [hE r σ hσ, normalisedSeries_zero]⟩⟩, hp, hq,
    ⟨hVp, (h0 p).trans hdp, (h1 p).trans (by rw [hdp, hsp])⟩, hVq, (h0 q).trans hdq,
    (h1 q).trans (by rw [hdq, hsq])⟩
  rw [hE r σ hσ, Units.val_one, Int.cast_one, mul_one]
  rcases hall r with rfl | rfl
  · rw [hdp, hτp, hr]
  · rw [hdq, hτq]
    linear_combination hr - c ^ 2 * Real.sqrt 3 * I_sq

/-- **What every normalised family of the figure-eight knot has**: the printed exponents up to
multiples of `4 π²` and one multiple of `π² / 6`, `± ε / √3` as squares of the leading coefficients,
and the printed second coefficients up to one `n / 24`. -/
theorem isNormalisedGaloisFamily_figureEight {ε : ℤˣ}
    {F : Resurgence.ExponentialFamily printedPair.galoisOrbit}
    (hF : IsNormalisedGaloisFamily printedPair ε F) (p q : printedPair.galoisOrbit)
    (hp : (p : Fin 2 → ℂ) = fun _ => regularShape)
    (hq : (q : Fin 2 → ℂ) = fun _ => starRingEnd ℂ regularShape) :
    (∃ m a b : ℤ,
      F.action p = I * (Hyperbolic.figureEightVolume 0 : ℂ) + m * (π ^ 2 / 6 : ℝ) +
          4 * π ^ 2 * a ∧
        F.action q = -(I * (Hyperbolic.figureEightVolume 0 : ℂ)) + m * (π ^ 2 / 6 : ℝ) +
          4 * π ^ 2 * b) ∧
      PowerSeries.constantCoeff (F.series p) ^ 2 * Real.sqrt 3 = (ε : ℤ) ∧
      PowerSeries.constantCoeff (F.series q) ^ 2 * Real.sqrt 3 = -(ε : ℤ) ∧
      ∃ n : ℤ, PowerSeries.coeff 1 (F.series p) = PowerSeries.coeff 0 (F.series p) *
          (2 * π * I) * (11 / (72 * (I * Real.sqrt 3)) + n / 24) ∧
        PowerSeries.coeff 1 (F.series q) = PowerSeries.coeff 0 (F.series q) *
          (2 * π * I) * (-(11 / (72 * (I * Real.sqrt 3))) + n / 24) := by
  obtain ⟨p', q', E, V, -, hall, hE, hV, ⟨hp', -, hτp, hsp⟩, hq', -, hτq, hsq⟩ :=
    exists_conjugates_printedPair
  obtain rfl : p = p' := Subtype.ext (hp.trans hp'.symm)
  obtain rfl : q = q' := Subtype.ext (hq.trans hq'.symm)
  obtain ⟨-, hL, n, h⟩ := hF
  have key (r : printedPair.galoisOrbit) :
      PowerSeries.constantCoeff (F.series r) ^ 2 * (2 * I * (ε : ℤ) * (E r).oneLoop) = 1 ∧
        PowerSeries.coeff 1 (F.series r) = PowerSeries.coeff 0 (F.series r) * (2 * π * I) *
          (PowerSeries.coeff 1 (E r).perturbativeSeries + n / 24) := by
    obtain ⟨σ, hσ⟩ := (conjPoint _ r).2
    obtain ⟨c, hc, hs⟩ := h r σ hσ
    rw [hE r σ hσ] at hc hs
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hs, constantCoeff_smul_expansion]
    refine ⟨hc, ?_⟩
    rw [map_smul, smul_eq_mul, PowerSeries.coeff_rescale, pow_one, (coeff_normalisedSeries _ n).2]
    ring
  refine ⟨(isComplexVolumeLift_figureEight_iff _ p q hp hq).1 hL, ?_, ?_, n,
    by rw [(key p).2, hsp], by rw [(key q).2, hsq]⟩
  · linear_combination (ε : ℤ) * (key p).1 -
      (ε : ℤ) ^ 2 * PowerSeries.constantCoeff (F.series p) ^ 2 * hτp -
      PowerSeries.constantCoeff (F.series p) ^ 2 * Real.sqrt 3 * units_sq ε
  · linear_combination -(ε : ℤ) * (key q).1 +
      (ε : ℤ) ^ 2 * PowerSeries.constantCoeff (F.series q) ^ 2 * hτq -
      PowerSeries.constantCoeff (F.series q) ^ 2 * Real.sqrt 3 * units_sq ε

/-! ### The numbering of the edges -/

/-- The expansions do not depend on the numbering of the edges. -/
theorem normalisedSeries_permuteRows (e : Equiv.Perm ι) (n : ℤ) :
    (permuteRows e D).normalisedSeries n = D.normalisedSeries n := by
  rw [normalisedSeries, normalisedSeries, perturbativeSeries_permuteRows]

/-- **The normalised families do not depend on the numbering** of the edges, if the sign `ε` changes
with the sign of the permutation. -/
theorem isNormalisedGaloisFamily_permuteRows (e : Equiv.Perm ι) (ε : ℤˣ)
    (F : Resurgence.ExponentialFamily D.galoisOrbit) :
    IsNormalisedGaloisFamily (permuteRows e D) (Equiv.Perm.sign e * ε) F ↔
      IsNormalisedGaloisFamily D ε F := by
  have hV : IsComplexVolumeLift (permuteRows e D) F.action ↔ IsComplexVolumeLift D F.action :=
    exists_congr fun m => forall_congr' fun p => forall_congr' fun σ => forall_congr' fun _ =>
      exists_congr fun k => isLeadingValue_permuteRows_iff e (D.conjugate σ)
  refine and_congr (det_permuteRows_ne_zero_iff e D) (and_congr hV (exists_congr fun n =>
    forall_congr' fun p => forall_congr' fun σ => forall_congr' fun _ => exists_congr fun c => ?_))
  rw [show (permuteRows e D).conjugate σ = permuteRows e (D.conjugate σ) from rfl,
    oneLoop_permuteRows, normalisedSeries_permuteRows]
  refine and_congr_left fun _ => ?_
  have : 2 * I * ((Equiv.Perm.sign e * ε : ℤˣ) : ℤ) * ((Equiv.Perm.sign e : ℤ) *
      (D.conjugate σ).oneLoop) = 2 * I * (ε : ℤ) * (D.conjugate σ).oneLoop := by
    push_cast
    linear_combination 2 * I * (ε : ℤ) * (D.conjugate σ).oneLoop * units_sq (Equiv.Perm.sign e)
  rw [this]

/-- With two edges numbered the other way round the normalised families for `ε` are those for
`-ε`. -/
theorem isNormalisedGaloisFamily_swap {i j : ι} (h : i ≠ j) (ε : ℤˣ)
    (F : Resurgence.ExponentialFamily D.galoisOrbit) :
    IsNormalisedGaloisFamily (permuteRows (Equiv.swap i j) D) ε F ↔
      IsNormalisedGaloisFamily D (-ε) F := by
  rw [← isNormalisedGaloisFamily_permuteRows D (Equiv.swap i j) (-ε), Equiv.Perm.sign_swap h]
  simp

/-- **The integrality conjecture does not depend on the numbering** of the edges: a claim `P` about
the normalised families for one of the two signs, and about the expansions with a property `κ`,
holds for all numberings or for none. -/
theorem exists_sign_permuteRows (e : Equiv.Perm ι)
    (κ P : Resurgence.ExponentialFamily D.galoisOrbit → Prop) :
    (∃ ε : ℤˣ, ∀ F : Resurgence.ExponentialFamily D.galoisOrbit,
      IsNormalisedGaloisFamily (permuteRows e D) ε F ∨ (permuteRows e D).IsGaloisFamily F ∧ κ F →
        P F) ↔
    ∃ ε : ℤˣ, ∀ F : Resurgence.ExponentialFamily D.galoisOrbit,
      IsNormalisedGaloisFamily D ε F ∨ D.IsGaloisFamily F ∧ κ F → P F := by
  refine (Equiv.mulLeft (Equiv.Perm.sign e)).exists_congr_left.trans (exists_congr fun ε =>
    forall_congr' fun F => ?_)
  rw [isGaloisFamily_permuteRows_iff, ← isNormalisedGaloisFamily_permuteRows D e ε]
  simp

end Supplements.GaloisSeriesSanity

end
