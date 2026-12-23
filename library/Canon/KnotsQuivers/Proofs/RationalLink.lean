/-
Every rational link has a quiver matching its symmetrically coloured invariants.
-/
import Canon.KnotsQuivers.Statements
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.QuiverSeries.Bridge.ClosedBraidPlat
import Canon.Lemmas.QuiverSeries.Bridge.Model
import Canon.Lemmas.QuiverSeries.Bridge.TraceValue
import Canon.Lemmas.QuiverSeries.RationalForm.AQField
import Canon.Lemmas.QuiverSeries.RibbonSkein.PlatSpecialise

/-!
# Knots and quivers for rational links

The proof of `KnotsQuivers.exists_quiver_rationalLink`.
-/

noncomputable section

namespace KnotsQuivers

open Homfly CategoryTheory MonoidalCategory
open Homfly.SymColour (Specialises powHom)
open QuiverSeries QuiverSeries.RibbonSkein QuiverSeries.SkeinModel
open scoped Manifold

attribute [local instance] Idempotents.Karoubi.monoidalCategoryStruct
  Idempotents.Karoubi.monoidalCategory Idempotents.Karoubi.braidedCategory
  Idempotents.Karoubi.rightRigidCategory Idempotents.Karoubi.linear

/-- At `a = u ^ n`, `q = u`, with `u = t ^ (2 n)` and `n` odd, the value of the cable of a braid
word whose plat agrees with the plat `W` up to `e` curls is computed from `platSeq`. -/
theorem rowCableTrace_eq_platSeq {n : ℕ} (hn : Odd n) (v : (RatFunc ℚ)ˣ)
    (hq : ∀ m, 0 < m → (SLnSkein.qParam n v : RatFunc ℚ) ^ m ≠ 1) {k : ℕ}
    {w : List (Fin (k - 1) × Bool)} {W : List (Fin (2 * 2 - 1) × Bool)}
    (hW : Kontsevich.Plat.IsPlatWord W) {e : ℤ}
    (hcurl : CurlEq (Kontsevich.Plat.platSlabs (Kontsevich.Plat.platWord w.reverse))
      (Kontsevich.Plat.platSlabs W) e)
    {p : ℕ} {f : Fin p → Fin k} (hf : ∀ j, ∃! c, (Braid.strandPerm w).SameCycle (f c) j) (r : ℕ) :
    rowCableTrace (SLnSkein.qParam n v ^ n)⁻¹ (SLnSkein.qParam n v) r w f =
      twistFactor (SLnSkein.qParam n v : RatFunc ℚ)
          ((SLnSkein.qParam n v ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) r ^ e *
        platSeq (SLnSkein.qParam n v : RatFunc ℚ)
          ((SLnSkein.qParam n v ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) W r *
        symTrace (SLnSkein.qParam n v : RatFunc ℚ)
          ((SLnSkein.qParam n v ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) 0 r := by
  have : MonoidalLinear (RatFunc ℚ) (Idempotents.Karoubi (SLnSkein.HeckeCat (RatFunc ℚ) n v)) :=
    Idempotents.Karoubi.monoidalLinear _
  have hX := SLnSkein.HeckeCat.isHeckeObject_envelopeStrand v hn hq
  refine rowCableTrace_eq_mul hX ?_ (SLnSkein.HeckeCat.unitEntry n v)
    (SLnSkein.HeckeCat.unitEntry_id v) hcurl hf fun V => hX.eval_platSlabs V hW _
  rw [Units.val_pow_eq_pow_val, ← pow_mul]
  exact hq _ (Nat.mul_pos hn.pos two_pos)

/-- The value of the unknot is the closure factor of the symmetriser. -/
theorem symmetricUnknotValue_eq_symTrace (r : ℕ) :
    symmetricUnknotValue r = symTrace (AQField.q : AQField) (AQField.a : AQField) 0 r := by
  simp [symmetricUnknotValue, symTrace, stepTrace, Units.val_inv_eq_inv_val, mul_comm]

/-- Route: every link has reduced symmetrically coloured invariants by
`QuiverSeries.SkeinModel.exists_isReducedSymmetricColouredHomfly`. The continued fraction of the
source is replaced by a plat on four strands with the first strand passive. A position with at most
two maxima gives the plat, and a closed braid with framing zero agrees with it up to curls
(`QuiverSeries.exists_platSlabs_curlEq`); the classification by fractions, quoted from Murasugi, is
not needed. The skein theory of webs of Murakami, Ohtsuki and Yamada is replaced by values in the
categories `SLnSkein.HeckeCat` of odd rank, from which the invariant is found by interpolation
(`QuiverSeries.SkeinModel.specialises_rowCableTrace`, `QuiverSeries.rowCableTrace_eq_mul`,
`QuiverSeries.RibbonSkein.IsHeckeObject.eval_platSlabs`). The rules by which crossings act on the
coordinates in the webs, which the source takes from Wedrich, are
`QuiverSeries.RibbonSkein.IsHeckeObject.triCross_triState`; they keep quiver form
(`QuiverSeries.RibbonSkein.isQuiverSeq_platSeq`). The two `q`-identities that the source quotes from
Kucharski, Reineke, Stošić and Sułkowski are replaced by one splitting of the coefficients of a
`q`-Pochhammer symbol (`QuiverSeries.pochCoeff_sum`, `QuiverSeries.IsQuiverFamily.split`). -/
theorem exists_quiver_rationalLink_proved {c : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c) (hL : Knot.IsRationalLink L) :
    (∃ P, IsReducedSymmetricColouredHomfly L P) ∧
      ∀ P, IsReducedSymmetricColouredHomfly L P →
        ∃ (f : Fin c → ℤ) (m : ℕ) (C : Matrix (Fin m) (Fin m) ℕ) (σ : Fin m → Fin 2)
          (α l : Fin m → ℤ), C.IsSymm ∧
          specializedSeries (C.map Nat.cast)
              (fun i => (((-1) ^ (σ i : ℕ) * AQField.a ^ α i * AQField.q ^ l i : AQFieldˣ) :
                AQField)) =
            PowerSeries.mk fun r => P r * ∏ j,
              ((((-1) ^ r * AQField.a ^ r * AQField.q ^ (r * (r - 1)) : AQFieldˣ) ^ f j :
                AQFieldˣ) : AQField) := by
  refine ⟨exists_isReducedSymmetricColouredHomfly L, fun P hP => ?_⟩
  obtain ⟨W, hW, hWc⟩ := exists_platSlabs_curlEq hL
  obtain ⟨k, w, e₀, hfc⟩ :=
    (⟨L.toSphere, fun _ => 0⟩ : Knot.IntFramedLink (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) c).exists_isFramedClosure
  obtain ⟨f₀, L₀, hL₀, hiso, -, -⟩ := id hfc
  obtain ⟨e, hcurl⟩ := hWc hL₀ (Knot.Link.isotopic_toSphere_iff.1 hiso)
  set q : AQField := (AQField.q : AQField)
  set a : AQField := (AQField.a : AQField)
  have hPeq : ∀ r, P r = twistFactor q a r ^ e * platSeq q a W r := fun r => by
    refine mul_right_cancel₀ (symmetricUnknotValue_ne_zero r) ?_
    refine SymColour.eq_of_forall_exists_specialises (L := RatFunc ℚ) fun B => ?_
    set n := 2 * B + 1 with hn
    set t : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    set u := SLnSkein.qParam n t with hu
    have hn2 : 0 < 2 * n := by omega
    have huQ : Transcendental ℚ (u : RatFunc ℚ) := by
      simpa [hu, SLnSkein.qParam, t] using SymColour.transcendental_t.2.pow hn2
    have huZ : @Transcendental ℤ (RatFunc ℚ) _ _ (Ring.toIntAlgebra _) (u : RatFunc ℚ) :=
      (transcendental_int_unit_pow (u := t) SymColour.transcendental_t.1).1 _ hn2
    have hq : ∀ m, 0 < m → (u : RatFunc ℚ) ^ m ≠ 1 :=
      fun m hm => (transcendental_int_unit_pow huZ).2 m hm.ne'
    obtain ⟨f, hf, hsat⟩ := specialises_rowCableTrace hP hfc r huZ (show 0 < n by omega)
    refine ⟨u, n, _, huQ, by simp; omega, hsat, ?_⟩
    rw [rowCableTrace_eq_platSeq ⟨B, hn⟩ t hq hW hcurl hf r, symmetricUnknotValue_eq_symTrace]
    have hsq := SymColour.specialises_q u (n : ℤ)
    have hsa := SymColour.specialises_a u (n : ℤ)
    rw [zpow_natCast] at hsa
    have hne := Units.ne_zero (u ^ n)
    exact (((specialises_twistFactor hsq hsa r).zpow
        (mul_ne_zero (pow_ne_zero _ hne) (pow_ne_zero _ u.ne_zero)) e).mul
      (specialises_platSeq hsq u.ne_zero hq hsa hne W r)).mul
        (specialises_symTrace hsq u.ne_zero hq hsa hne 0 r)
  have hS := isQuiverSeq_platSeq (aq_q_pow_ne_one) AQField.q.ne_zero AQField.a.ne_zero W
  have hlin : IsLinForm fun g : Fin 1 → ℕ => e * (g 0 : ℤ) := (IsLinForm.coord 0).const_mul e
  have hμ : IsQuadMonomial q a fun g : Fin 1 → ℕ => twistFactor q a (g 0) ^ e := by
    obtain ⟨k, hk⟩ : (2 : ℤ) ∣ e * e - e := by
      rw [show e * e - e = e * (e - 1) by ring]
      exact (Int.even_mul_pred_self e).two_dvd
    refine .mk .zero hlin (((IsQuadExp.sq hlin).sub
      (IsQuadExp.twoMul ((IsLinForm.coord 0).const_mul k) (IsLinForm.coord 0))).sub
        (IsQuadExp.lin hlin)) fun g => ?_
    rw [twistFactor_eq_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, zpow_zero, one_mul, mul_comm e]
    congr 2
    linear_combination (-(g 0 : ℤ) * g 0) * hk
  have hPs : IsQuiverSeq q a P := by
    have h := hS.monomial_mul AQField.q.ne_zero AQField.a.ne_zero hμ
    unfold IsQuiverSeq
    convert h using 1
    funext g
    exact hPeq (g 0)
  exact hPs.exists_specializedSeries (by rcases hL.1 with h | h <;> omega)

end KnotsQuivers
