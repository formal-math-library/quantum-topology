/-
Greene's theorems from the knots of the Berge list.
-/
import Canon.Knot.DoublyPrimitive.Proofs.ClassOfSurgery
import Canon.Knot.DoublyPrimitive.Proofs.GridHomologyReduction
import Canon.Knot.DoublyPrimitive.Proofs.OrientedClass
import Canon.Knot.DoublyPrimitive.Proofs.Reductions
import Canon.Knot.DoublyPrimitive.Proofs.TorsionIdentity
import Canon.Lemmas.FloerLinks.Greene.Gamma.Proofs.WalkerConstant
import Canon.Lemmas.FloerLinks.Greene.LensInverse
import Canon.Lemmas.FloerLinks.Greene.TorsionDetermines
import Canon.Lemmas.LinkPoly.SymmetrizedAlexanderKnot

/-!
# Lens space surgeries from the Berge knots

The two theorems of Greene follow from one statement, a hypothesis here (`hE`): for every pair
`(n, k)` of the Berge list some doubly primitive knot realises a class `± k ^ ± 1`.  The torsion of
a lens space surgery (`exists_torsion_identity`) gives the exponent `a` of the dual knot with
`q a ^ 2 ≡ -1`; `exists_isBergeParameter_of_surgery` puts `a` on the list up to sign and
inversion; the knot of the list for it has an `n`-surgery `L(n, q)`, orientations included, as its
class squares with `q` or its inverse to `-1`, and its torsion and its `Γ` are then those of the
given knot, so it has the same Alexander polynomial.

## Main results

* `FloerLinks.Greene.exists_isDoublyPrimitive_alexander_of_pos_slope`: the positive slopes.
* `FloerLinks.Greene.exists_lensSpace_surgery_iff_exists_isDoublyPrimitive_of_list`,
  `FloerLinks.Greene.exists_isDoublyPrimitive_surgery_gridHomology_of_list`: the theorems.
-/

open Metric Set Topology
open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

namespace FloerLinks.Greene

open Manifold3 Knot LaurentPolynomial
open _root_.Greene (IsBergeParameter)
open SphereTunnel (S3)

variable
  (hE : ∀ (n : ℕ) (k : ℤ), 2 ≤ n → IsBergeParameter n k → ∃ k₂ : ℤ, IsLensRealised n k₂ ∧
    ((n : ℤ) ∣ k₂ - k ∨ (n : ℤ) ∣ k₂ + k ∨ (n : ℤ) ∣ k₂ * k - 1 ∨ (n : ℤ) ∣ k₂ * k + 1))

include hE in
/-- **The positive slopes.**  An integral surgery of slope `n ≥ 2` that gives an oriented
`L(n, q)` is shared with a doubly primitive knot of the same Alexander polynomial. -/
theorem exists_isDoublyPrimitive_alexander_of_pos_slope
    (K : Link (𝓡 3) S3 1) (T : Tube K) (hT : T.IsZeroFramed) (n : ℕ) (q : ℤ) (hn : 2 ≤ n)
    (hq : IsCoprime (n : ℤ) q)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(n : ℤ)] ![1] oM)
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [IsManifold (𝓡 3) ∞ L] (oL : Manifold.Orientation (𝓡 3) L)
    (hL : IsOrientedLensSpace n q oL) (h : M ≃ₜ L) (hh : oM.HomeomorphPreserves oL h) :
    ∃ (B : Link (𝓡 3) S3 1) (T' : Tube B) (M' : Type) (_ : TopologicalSpace M')
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M') (_ : IsManifold (𝓡 3) ∞ M')
      (oM' : Manifold.Orientation (𝓡 3) M') (h' : M' ≃ₜ L),
      IsDoublyPrimitive B ∧ T'.IsZeroFramed ∧
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![(n : ℤ)] ![1] oM' ∧
        oM'.HomeomorphPreserves oL h' ∧
        ∃ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ ∧
          Alexander.IsNormalizedAlexanderPolynomial ↥B.complement Δ := by
  have hn0 : 0 < n := by omega
  obtain ⟨C, hC⟩ := exists_isSurgeryCore hM
  obtain ⟨-, π, hπ, ho⟩ := hL
  obtain ⟨a, ha⟩ := exists_hasExponent hπ.isQuotientMap hn0 hq hπ.eq_iff_exists_zpow
    (γ := fun t => h (C 0 t)) (h.continuous.comp (C.contMDiff 0).continuous)
    (by simpa using congrArg h (C.periodic 0 0))
  obtain ⟨Δ, hΔ, -⟩ := Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K
  obtain ⟨hqa, ε, j, hid⟩ := exists_torsion_identity K T hT n q hn
    oM hM oL π hπ ho h hh C hC a ha Δ hΔ.1
  obtain ⟨⟨k₀, hk₀, hka₀⟩, hd⟩ :=
    exists_isBergeParameter_of_surgery hT hn hM ⟨hn0, π, hπ, ho⟩ hh hΔ hqa ⟨ε, j, hid⟩
  obtain ⟨k, hB₀, hkk⟩ := hE n k₀ hn hk₀
  have hka := class_trans hkk hka₀
  -- the parameter that goes with the class
  obtain ⟨r, s, hr, hrk, hpair⟩ := exists_parameter_of_class hq hqa hka
  have hLr : IsOrientedLensSpace n r oL := by
    rcases hr with rfl | hr
    · exact ⟨hn0, π, hπ, ho⟩
    · exact isOrientedLensSpace_inverse ⟨hn0, π, hπ, ho⟩ hr
  obtain ⟨B, T', M', i₁, i₂, i₃, oM', C', a', e, hB, hT', hM', hC', ha', he⟩ := hB₀
  obtain ⟨Δ', hΔ', -⟩ := Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement B
  have hγ : Continuous fun t => C' 0 t := (C'.contMDiff 0).continuous
  have hper : C' 0 (2 * Real.pi) = C' 0 0 := by simpa using C'.periodic 0 0
  have hrefl : oM'.HomeomorphPreserves oM' (Homeomorph.refl M') :=
    Manifold.Orientation.homeomorphPreserves_id _
  obtain ⟨h', hh'⟩ := exists_homeomorphPreserves_of_exponent hM' ha' e hγ hper he
    (fun q' π' hπ' ho' hk' => (exists_torsion_identity B T' hT' n q' hn oM' hM' oM' π' hπ' ho'
      (Homeomorph.refl M') hrefl C' hC' k hk' Δ' hΔ'.1).1) hLr hrk
  -- the Alexander polynomials agree
  obtain ⟨q', π', -, hπ', ho', hk'⟩ := exists_projection_of_homeomorph hM' hn0 ha' e hγ hper he
  obtain ⟨hqk, ε', j', hid'⟩ := exists_torsion_identity B T' hT' n q' hn
    oM' hM' oM' π' hπ' ho'
    (Homeomorph.refl M') hrefl C' hC' k hk' Δ' hΔ'.1
  obtain ⟨-, hd'⟩ := exists_isBergeParameter_of_surgery hT' hn hM' ⟨hn0, π', hπ', ho'⟩ hrefl hΔ'
    hqk ⟨ε', j', hid'⟩
  have hqr : q' * k ≡ r * k [ZMOD n] := by
    obtain ⟨c, hc⟩ := hqk
    obtain ⟨d, hd⟩ := hrk
    exact Int.modEq_iff_dvd.2 ⟨q' * k * (-d) + r * k * c, by
      linear_combination r * k * hc - q' * k * hd⟩
  obtain ⟨j'', hid''⟩ := exists_torsion_congr (s := s) (x := a) (y := q * a) hid'
    (hpair.imp (And.imp_right hqr.trans) (And.imp_right hqr.trans))
  refine ⟨B, T', M', i₁, i₂, i₃, oM', h', hB, hT', hM', hh', Δ, hΔ, ?_⟩
  rwa [eq_of_torsion hn hq hqa hΔ hΔ' hd hd' hid hid''
    (gamma_eq_of_lensSpace_surgery hT hn0 hM ⟨hn0, π, hπ, ho⟩ hh hΔ.1)
    (gamma_eq_of_lensSpace_surgery hT' hn0 hM' ⟨hn0, π, hπ, ho⟩ hh' hΔ'.1)]

include hE in
/-- **Greene's lens space realisation theorem from the list.** -/
theorem exists_lensSpace_surgery_iff_exists_isDoublyPrimitive_of_list (p : ℕ) (q : ℤ) (hp : 2 ≤ p)
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [IsManifold (𝓡 3) ∞ L] (oL : Manifold.Orientation (𝓡 3) L)
    (hL : IsOrientedLensSpace p q oL) :
    (∃ (K : Link (𝓡 3) S3 1) (T : Tube K) (n : ℤ) (M : Type) (_ : TopologicalSpace M)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
        (oM : Manifold.Orientation (𝓡 3) M) (h : M ≃ₜ L),
        T.IsZeroFramed ∧
          IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM ∧
          oM.HomeomorphPreserves oL h) ↔
      ∃ (B : Link (𝓡 3) S3 1) (T : Tube B) (m : ℤ) (M : Type) (_ : TopologicalSpace M)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
        (oM : Manifold.Orientation (𝓡 3) M) (h : M ≃ₜ L),
        IsDoublyPrimitive B ∧ T.IsZeroFramed ∧
          IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![m] ![1] oM ∧
          oM.HomeomorphPreserves oL h :=
  exists_lensSpace_surgery_iff_exists_isDoublyPrimitive_of_pos_slope
    (fun K T hT n q hn _ _ _ _ oM hM _ _ _ _ oL hL h hh => by
      obtain ⟨B, T', M', i₁, i₂, i₃, oM', h', hB, hT', hM', hh', -⟩ :=
        exists_isDoublyPrimitive_alexander_of_pos_slope hE K T hT n q hn
          (hL.2.elim fun _ h => h.1.isCoprime (by omega)) oM hM oL hL h hh
      exact ⟨B, T', M', i₁, i₂, i₃, oM', h', hB, hT', hM', hh'⟩) p q hp oL hL

include hE in
/-- **Greene's theorem on lens space surgery knots from the list.** -/
theorem exists_isDoublyPrimitive_surgery_gridHomology_of_list (p : ℕ) (q : ℤ) (hp : 2 ≤ p)
    (hpq : IsCoprime (p : ℤ) q)
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [IsManifold (𝓡 3) ∞ L] (oL : Manifold.Orientation (𝓡 3) L)
    (hL : IsOrientedLensSpace p q oL) (K : Link (𝓡 3) S3 1) (T : Tube K) (hT : T.IsZeroFramed)
    (n : ℤ) {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM)
    (h : M ≃ₜ L) (hh : oM.HomeomorphPreserves oL h) :
    ∃ (B : Link (𝓡 3) S3 1) (T' : Tube B)
      (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M')
      (_ : IsManifold (𝓡 3) ∞ M') (oM' : Manifold.Orientation (𝓡 3) M') (h' : M' ≃ₜ L),
      IsDoublyPrimitive B ∧ T'.IsZeroFramed ∧
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![n] ![1] oM' ∧
        oM'.HomeomorphPreserves oL h' ∧
        (∃ (a : ℕ) (G : Grid.Diagram a), G.Presents K) ∧
        (∃ (b : ℕ) (G' : Grid.Diagram b), G'.Presents B) ∧
        ∀ (a b : ℕ) (G : Grid.Diagram a) (G' : Grid.Diagram b), G.Presents K → G'.Presents B →
          ∀ (i : Fin a) (j : Fin b) (d s : ℤ),
            Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) {i} d (fun _ => (s : ℚ)) ≃ₗ[ZMod 2]
              G'.gridHomology (ZMod 2) (fun _ => 1) {j} d (fun _ => (s : ℚ))) :=
  exists_isDoublyPrimitive_surgery_gridHomology_of_pos_slope
    (exists_isDoublyPrimitive_alexander_of_pos_slope hE) p q hp hpq hL K T hT n hM h hh

end FloerLinks.Greene

end
