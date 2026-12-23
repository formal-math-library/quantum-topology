/-
Knots of bridge number two with given lens spaces as branched double coverings.
-/
import Canon.Lemmas.ComplementaryLemmas.TwoBridge.Cover
import Canon.Lemmas.ComplementaryLemmas.TwoBridge.Knot
import Canon.Lemmas.BranchedCover.Models
import Canon.Lemmas.BranchedCover.Sphere
import Canon.Lemmas.Knot.BranchedCoverUnique
import Canon.Lemmas.Knot.OpenBookUnknot
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TorusKnotSwap
import Canon.Lemmas.Manifold3.LensSpace.Covering

/-!
# A knot of bridge number two for every lens space of odd order

For every odd `p > 1` and every `m` coprime to `p` there is a knot of `ℝ³` of bridge number two
such that the lens space `L(p, m)` is a double covering of the 3-sphere branched along its image.
The knot lies on Schubert's normal form.  For `m = 1` it is the torus knot `T(p, 2)`.

Nothing here uses the definition of two-bridge knots.

## Main results

* `ComplementaryLemmas.TwoBridge.two_le_bridgeNumber`
* `ComplementaryLemmas.TwoBridge.exists_bridgeNumber_eq_two`
* `ComplementaryLemmas.TwoBridge.exists_isotopicB_torusKnot`
-/

open Metric Knot Knot.PillowLink Manifold3
open scoped Manifold

namespace ComplementaryLemmas.TwoBridge

/-- A knot along which a lens space other than the 3-sphere covers the 3-sphere twice is not
trivial. -/
theorem two_le_bridgeNumber {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {p : ℕ} {m : ℤ}
    (hp : 1 < p) (hpm : IsCoprime (p : ℤ) m)
    {Ψ : LensSpace p m → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΨ : IsDoubleBranchedCover Ψ K.toSphere.carrier) : 2 ≤ bridgeNumber K := by
  refine (two_le_bridgeNumber_iff K).2 fun h => ?_
  have hsq : IsDoubleBranchedCover BranchedCover.sphereSq unknot.toSphere.carrier := by
    rw [OpenBook.carrier_unknot_toSphere]
    exact ⟨fun x hx => BranchedCover.isEvenlyCovered_sphereSq hx, fun b hb =>
      (BranchedCover.exists_charts_sq_iff_polarDouble _ _ b).1
        (BranchedCover.exists_charts_sphereSq hb)⟩
  obtain ⟨e⟩ := Link.nonempty_homeomorph_of_isDoubleBranchedCover_of_isotopic
    (Link.isotopic_toSphere_iff.2 h) hΨ hsq
  exact (ComplexSphere.isEmpty_homeomorph_sphere_of_cyclic (f := LensSpace.mk p m)
    isQuotientMap_quotient_mk' (Circle.isPrimitiveRoot_exp_two_pi_div p (by omega)) hp hpm
    fun _ _ => Quotient.eq (r := lensSetoid p m)).false e

/-- For coprime odd `p > 1` and `q`, the closed curve over Schubert's normal form of slope `(q, p)`
is isotopic to the image of a knot of bridge number two, along which `L(p, q)` is a double covering
of the 3-sphere. -/
theorem exists_isotopicB_of_curve {p : ℕ} (hp : 1 < p) (hodd : Odd p) {q : ℤ} (hq : Odd q)
    (hpq : IsCoprime (p : ℤ) q) {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : ∀ i t, (K i t : EuclideanSpace ℝ (Fin 4)) =
      ‖curve p q 0 ((2 : ℕ) * t)‖⁻¹ • curve p q 0 ((2 : ℕ) * t)) :
    ∃ K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K₀.toSphere ∧ bridgeNumber K₀ = 2 ∧
        ∃ Ψ : LensSpace p q → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          IsDoubleBranchedCover Ψ K₀.toSphere.carrier := by
  obtain ⟨g, -, hg, -⟩ := exists_homeomorph_arcs hpq hq two_pos (c := fun _ : Fin 1 => 0)
    (fun b => ⟨0, -b, by
      obtain ⟨r, hr⟩ := hodd
      exact ⟨-(b * r), by rw [hr]; push_cast; ring⟩⟩) hK
  obtain ⟨K₀, hK₀, hheight⟩ := exists_isotopicB_toSphere hodd hpq hq (K := K)
    fun i t => by simpa using hK i t
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  obtain ⟨φ, hφ⟩ := hK₀.coarseEquivalent_carrier_sphere
  obtain ⟨Ψ, hΨ⟩ := exists_isDoubleBranchedCover_arcs (p := p) (by omega) hq hpq
  have hcov := BranchedCover.isDoubleBranchedCover_homeomorph_comp hΨ (g.symm.trans φ)
  rw [show (g.symm.trans φ) '' arcs p q = K₀.toSphere.carrier by
    rw [← hφ, show arcs p q = g '' K.carrier from hg.symm, Set.image_image]
    simp] at hcov
  exact ⟨K₀, hK₀, le_antisymm (bridgeNumber_le_two hheight) (two_le_bridgeNumber hp hpq hcov), _,
    hcov⟩

/-- For odd `p` and `q` coprime to `p` the closed curve over Schubert's normal form is a knot. -/
theorem exists_knot {p : ℕ} (hodd : Odd p) {q : ℤ} (hq : Odd q) (hpq : IsCoprime (p : ℤ) q) :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, ∀ i t,
      (K i t : EuclideanSpace ℝ (Fin 4)) =
        ‖curve p q 0 ((2 : ℕ) * t)‖⁻¹ • curve p q 0 ((2 : ℕ) * t) :=
  exists_link hpq hq two_pos (fun _ => 0) (by simp) fun i j k h => ⟨Subsingleton.elim i j,
    (Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_left.2 hodd)).dvd_of_dvd_mul_right
      (by simpa using h)⟩

/-- For every odd `p > 1` and every `m` coprime to `p` there is a knot of bridge number two such
that `L(p, m)` is a double covering of the 3-sphere branched along its image. -/
theorem exists_bridgeNumber_eq_two {p : ℕ} (hp : 1 < p) (hodd : Odd p) {m : ℤ}
    (hpm : IsCoprime (p : ℤ) m) :
    ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, bridgeNumber K = 2 ∧
      ∃ Ψ : LensSpace p m → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        IsDoubleBranchedCover Ψ K.toSphere.carrier := by
  obtain ⟨q, hq, hmq⟩ : ∃ q : ℤ, Odd q ∧ m ≡ q [ZMOD p] := by
    rcases Int.even_or_odd m with h | h
    · exact ⟨m + p, h.add_odd (by exact_mod_cast hodd), by simp [Int.ModEq]⟩
    · exact ⟨m, h, rfl⟩
  have hpq : IsCoprime (p : ℤ) q := by
    obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.1 hmq
    rw [show q = m + p * a by linarith]
    exact hpm.add_mul_left_right a
  obtain ⟨K₁, hK₁⟩ := exists_knot hodd hq hpq
  obtain ⟨K, -, hK, Ψ, hΨ⟩ := exists_isotopicB_of_curve hp hodd hq hpq hK₁
  obtain ⟨e, -⟩ := ComplexSphere.exists_homeomorph_of_modEq
    (isQuotientMap_quotient_mk' : Topology.IsQuotientMap (LensSpace.mk p m))
    (isQuotientMap_quotient_mk' : Topology.IsQuotientMap (LensSpace.mk p q))
    (Circle.exp_two_pi_div_pow_self p) (fun _ _ => Quotient.eq (r := lensSetoid p m))
    (fun _ _ => Quotient.eq (r := lensSetoid p q)) hmq
  exact ⟨K, hK, _, BranchedCover.isDoubleBranchedCover_comp_homeomorph hΨ e⟩

/-- For odd `p > 1` the torus knot `T(p, 2)` is isotopic to the image of a knot of bridge number
two, along which `L(p, 1)` is a double covering of the 3-sphere. -/
theorem exists_isotopicB_torusKnot {p : ℕ} (hp : 1 < p) (h : Int.gcd p 2 = 1) :
    ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (torusKnot p 2 h).IsotopicB K.toSphere ∧ bridgeNumber K = 2 ∧
        ∃ Ψ : LensSpace p 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          IsDoubleBranchedCover Ψ K.toSphere.carrier := by
  have hodd : Odd p := Nat.coprime_two_right.1 h
  obtain ⟨K₁, hK₁⟩ := exists_knot hodd odd_one isCoprime_one_right
  obtain ⟨K, hK, hrest⟩ := exists_isotopicB_of_curve hp hodd odd_one isCoprime_one_right hK₁
  refine ⟨K, .trans (.symm ?_) hK, hrest⟩
  obtain ⟨L, hL, hi⟩ := exists_isotopicB_braid two_pos (c := fun _ : Fin 1 => 0) (p := p) (by simp)
    (fun i j k h => ⟨Subsingleton.elim i j,
      (Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_left.2 hodd)).dvd_of_dvd_mul_right
        (by simpa using h)⟩) hK₁
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have h1 := L.isotopic_rotate_coordRotation h12 (-(Real.pi / 2))
  have h2 := (L.rotate (InnerProductGeometry.coordRotation 1 2 h12 (-(Real.pi / 2))))
    |>.isotopic_rotate_coordRotation h23 Real.pi
  have e : (L.rotate (InnerProductGeometry.coordRotation 1 2 h12 (-(Real.pi / 2)))).rotate
      (InnerProductGeometry.coordRotation 2 3 h23 Real.pi) = torusKnot p 2 h := by
    refine Link.ext fun i t => Subtype.ext ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have ht : Real.pi * (((0 : ℤ) : ℝ) - p * ((2 : ℕ) * t / (2 * Real.pi))) = -(p * t) := by
      push_cast
      field_simp
      ring
    rw [Link.coe_rotate_apply, Link.coe_rotate_apply, coe_torusKnot, hL, ht]
    ext k
    simp only [InnerProductGeometry.coordRotation_apply]
    fin_cases k <;> simp [torusPoint]
  exact hi.trans (h1.trans (e ▸ h2))

end ComplementaryLemmas.TwoBridge
