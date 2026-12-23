/-
A knot with a surgery of slope `1 / n` that is the oriented sphere: every hook is a line.
-/
import Canon.KnotFloer.MappingCone.Proofs.Rational
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.KnotFloer.HatCone.HatRank
import Canon.Lemmas.KnotFloer.PlusCone.AlexanderMoments
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Lemmas.Manifold3.SurgeryRationalHomologySphere
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.LensSpace.UnknotSurgery
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.Invariance.Proofs.SpinPlusInvariance
import Canon.Lemmas.FurtherProofs.RationalSurgery.IntegralGamma.Proofs.Slopes
import Canon.Manifold3.OrientedLensSpace

/-!
# A sphere of slope `1 / n`

Let the surgery of slope `1 / n`, `n > 0`, on a knot be the oriented sphere.  The hat group of
the class is read from the plus cone, so it has the rank of that of the unknot, whose slopes `1`
and `1 / 2` both give the sphere and so have rank one.  So every hook of the knot is a line, and
`Δ''(1) = 0` by Lescop's formula.  This takes the place of the theorem of Gordon and Luecke on
surgeries that give the sphere.

## Main results

* `FarFloer.Cosmetic.exists_lineComplex_of_sphere_slope`
-/

noncomputable section

open HeegaardFloer KnotFloer FloerAnalysis Module
open scoped Manifold ContDiff LaurentPolynomial Polynomial
open Metric (sphere)
open FurtherProofs.RationalSurgery FurtherProofs.RationalSurgery.FarFloer
  FurtherProofs.RationalSurgery.FloerAnalysis FurtherProofs.RationalSurgery.HeegaardFloer
  FurtherProofs.RationalSurgery.KnotFloer

namespace FarFloer.Cosmetic

/-- The count of the elements killed by the variable at slope `1 / q` is `2 ^ r` for
`r = 1 + 2 max 0 (e q - 1) + q R`, with `R = 0` only if every hook is a line. -/
theorem exists_killedCard_formula {G : Type*} {C : KnotComplex G}
    (hcol : SurgeryFormula.HasSphereColumn C) (hC : HasFlipEquivalence C) :
    ∃ e R : ℤ, 0 ≤ R ∧ (R = 0 → ∀ s, finrank (ZMod 2) (HatCone.hatSpace C s) = 1) ∧
      ∀ q : ℤ, 0 < q → ∃ r : ℕ, (r : ℤ) = 1 + 2 * max 0 (e * q - 1) + q * R ∧
        ∏ i : Fin (1 : ℤ).natAbs, HatCone.killedCard (ZMod 2)
          (coneHomology C hC (fun k => ((i : ℤ) + 1 * k) / q) 1) = 2 ^ r := by
  obtain ⟨ν, μ, hv, hh⟩ := HatCone.exists_thresholds hcol hC
  obtain ⟨M, hM⟩ := HatCone.exists_finrank_eq_one hcol hC
  refine ⟨ν + μ - 1, _, Finset.sum_nonneg fun t _ => ?_,
    HatCone.finrank_hatSpace_eq_one_of_sum hcol hM,
    fun q hq => ⟨_, ?_, HatCone.prod_killedCard_eq hcol hC hq one_ne_zero hv hh hM⟩⟩
  · have := HatCone.one_le_finrank hcol t
    omega
  · push_cast
    exact HatCone.coneRank_of_pos (V := fun s => HatCone.hatSpace C s) hq one_pos hv hh hM

/-- The surgeries of slope `1 / q` and `1 / q'` on a knot with one complex: the second moment is
`Γ`, and the cone of each is the plus homology of a structure of its surgery. -/
theorem exists_sphereSlopeComplex {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : Knot.Tube K} (hT : T.IsZeroFramed) {q q' : ℤ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    {N N' : BordismB.ClosedOrientedManifold 3}
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 1)
      (fun _ => q) N.orientation)
    (hN' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 1)
      (fun _ => q') N'.orientation) :
    ∃ (G : Type) (C : KnotComplex G) (hC : HasFlipEquivalence C),
      GridConcordance.IsHatKnotComplex K (SurgeryFormula.knotColumn C) ∧
      SurgeryFormula.HasSphereColumn C ∧
      (∃ Δ : ℤ[T;T⁻¹], Alexander.IsAlexanderPolynomial ↥K.complement Δ ∧
        (PlusCone.eulerMoment C 2 : ℚ) = Casson.IsWalkerInvariant.gamma Δ) ∧
      ∀ i : Fin (1 : ℤ).natAbs,
        (∃ s, IsSpinPlusHomology N.orientation s
          (coneHomologyDegree C hC (fun k => ((i : ℤ) + 1 * k) / q) 1)) ∧
        ∃ s, IsSpinPlusHomology N'.orientation s
          (coneHomologyDegree C hC (fun k => ((i : ℤ) + 1 * k) / q') 1) := by
  classical
  have := hN.pathConnectedSpace_of_sphere
  have := hN'.pathConnectedSpace_of_sphere
  obtain ⟨D₀, z₀, hg, hK₀⟩ := SurgeryFormula.exists_isSecondBasepoint K
  obtain ⟨_, _, _, _, hknot⟩ := SurgeryFormula.exists_knotComplex_invariant
    hatComplex_equivalent_tensor_vPower_proved exists_minusComplex_invariant_proved K
  obtain ⟨-, t, -, hcone⟩ := exists_bijective_rationalSurgery_proved K T hT 1 q one_ne_zero hq
    (Int.isCoprime_iff_gcd_eq_one.1 isCoprime_one_left) N.carrier N.orientation hN
  obtain ⟨-, t', -, hcone'⟩ := exists_bijective_rationalSurgery_proved K T hT 1 q' one_ne_zero hq'
    (Int.isCoprime_iff_gcd_eq_one.1 isCoprime_one_left) N'.carrier N'.orientation hN'
  obtain ⟨J, hJ, hJ', hJc⟩ := FlavourLevels.exists_path_and D₀ (hcone D₀ z₀ hg hK₀)
    (FlavourLevels.holdsForGenericPath_and D₀ (hcone' D₀ z₀ hg hK₀)
      (hknot K (.of_eq rfl) D₀ z₀ hg hK₀))
  obtain ⟨⟨C, hC⟩, hJ⟩ := hJ
  obtain ⟨hflip, -, hpieces⟩ := hJ C hC
  obtain ⟨_, -, hpieces'⟩ := hJ'.2 C hC
  obtain ⟨-, hcolumn, hcol, -⟩ := hJc.2 C hC
  obtain ⟨-, -, h2⟩ := PlusCone.eulerMoment_of_isKnotComplex hC
  exact ⟨_, C, hflip, hcolumn, hcol, h2, fun i => ⟨⟨t i, hpieces i⟩, t' i, hpieces' i⟩⟩

/-- Two plus homologies of the sphere have one count of elements killed by the variable. -/
theorem killedCard_eq_of_diffeomorphic {N N' : BordismB.ClosedOrientedManifold 3}
    [ConnectedSpace N.carrier] [ConnectedSpace N'.carrier]
    [Subsingleton (Manifold.VectorFieldClass (𝓡 3) N'.carrier)]
    (hN' : Manifold3.IsRationalHomologySphere (𝓡 3) N'.carrier)
    (hd : N.orientation.Diffeomorphic N'.orientation)
    {V W : Type} [AddCommGroup V] [Module (ZMod 2)[X] V] [AddCommGroup W] [Module (ZMod 2)[X] W]
    {P : ℤ → AddSubgroup V} {Q : ℤ → AddSubgroup W}
    {s : Manifold.VectorFieldClass (𝓡 3) N.carrier}
    {s' : Manifold.VectorFieldClass (𝓡 3) N'.carrier}
    (hP : IsSpinPlusHomology N.orientation s P) (hQ : IsSpinPlusHomology N'.orientation s' Q) :
    HatCone.killedCard (ZMod 2) V = HatCone.killedCard (ZMod 2) W := by
  obtain ⟨f, hf⟩ := exists_equiv_isSpinPlusHomology_invariant hN' hd
  obtain ⟨φ, -, -⟩ := hf s V W P Q hP (Subsingleton.elim (f s) s' ▸ hQ)
  exact HatCone.killedCard_congr φ

attribute [local instance] Manifold3.finrank_real_complexPlane_eq_three_add_one in
/-- The standardly oriented sphere is the oriented lens space `L(1, q)`. -/
private theorem isOrientedLensSpace_one_sphere (q : ℤ) :
    Manifold3.IsOrientedLensSpace 1 q (Manifold.sphereOrientation 3) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have e : Manifold3.complexCoordinates = Manifold3.coordSphere :=
    funext fun _ => Subtype.ext rfl
  refine ⟨one_pos, id, ⟨?_, ?_, fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩,
    fun x => Manifold.Orientation.preservesAt_id _ x⟩
  · rw [Function.id_comp, e]
    exact Manifold3.coordSphere.isLocalDiffeomorph
  · rw [Function.id_comp, e]
    exact Manifold3.coordSphere.toEquiv.surjective
  · rw [Function.id_comp, e] at h
    exact congrArg _ (Manifold3.coordSphere.toEquiv.injective h)
  · exact congrArg _ (Manifold3.LensSpace.mk_injective_of_exp_eq_one (by simp) q h)

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}

/-- **A sphere of slope `1 / n`.**  If the surgery of slope `1 / n`, `n > 0`, is the oriented
sphere, the knot has a complex whose hooks are lines and whose second moment vanishes. -/
theorem exists_lineComplex_of_sphere_slope (hT : T.IsZeroFramed) {n : ℤ} (hn : 0 < n)
    {N : BordismB.ClosedOrientedManifold 3}
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 1)
      (fun _ => n) N.orientation)
    (hd : N.orientation.Diffeomorphic (Manifold.sphereOrientation 3)) :
    ∃ (G : Type) (C : KnotComplex G),
      GridConcordance.IsHatKnotComplex K (SurgeryFormula.knotColumn C) ∧
      SurgeryFormula.HasSphereColumn C ∧ PlusCone.eulerMoment C 2 = 0 ∧
      ∀ s, finrank (ZMod 2) (HatCone.hatSpace C s) = 1 := by
  have hc : ∀ x : ℤ, (![x] : Fin 1 → ℤ) = fun _ => x := fun x =>
    funext fun i => by fin_cases i; rfl
  let S : BordismB.ClosedOrientedManifold 3 :=
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 }
  -- the surgeries of the unknot
  obtain ⟨U, hU, hUq⟩ : ∃ U : Knot.Tube Knot.unknot.toSphere, U.IsZeroFramed ∧
      ∀ k : ℤ, Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U (fun _ => 1)
        (fun _ => k) (Manifold.sphereOrientation 3) :=
    Knot.SphereTube.greatCircle_eq_unknot_toSphere ▸
      ⟨Knot.SphereTube.tube 0, (Knot.SphereTube.tube_isZeroFramed_iff 0).2 rfl, fun k => by
        simpa [hc] using LensSpace.isOrientedDehnSurgery_tube_zero (q := -k)
          (isOrientedLensSpace_one_sphere (-k))⟩
  have hS : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U (fun _ => 1)
      (fun _ => (1 : ℤ)) S.orientation := hUq 1
  have := hN.pathConnectedSpace_of_sphere
  have := hS.pathConnectedSpace_of_sphere
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hhS := hS.isRationalHomologySphere hU one_ne_zero
  obtain ⟨G, C, hC, hmodel, hcol, ⟨Δ, hΔ, h2⟩, hK⟩ := exists_sphereSlopeComplex hT hn hn hN hN
  obtain ⟨G₀, C₀, hC₀, -, hcol₀, -, hU₀⟩ := exists_sphereSlopeComplex hU le_rfl one_le_two
    (N := S) (N' := S) hS (hUq 2)
  -- one structure on the sphere
  have : Subsingleton (Manifold.VectorFieldClass (𝓡 3) S.carrier) := by
    obtain ⟨-, t, ht, -⟩ := exists_bijective_rationalSurgery_proved _ U hU 1 1 one_ne_zero le_rfl
      rfl S.carrier S.orientation hS
    have : Subsingleton (Fin (1 : ℤ).natAbs) := inferInstanceAs (Subsingleton (Fin 1))
    exact ht.surjective.subsingleton
  refine ⟨G, C, hmodel, hcol, ?_, ?_⟩
  · obtain ⟨Δ₀, h₀, -⟩ :=
      Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement Knot.unknot.toSphere
    have hg := IntegralGamma.gamma_sub_dedekindSum_eq (p := 1) hT hU one_pos hN
      (hUq 0) hd hΔ h₀.1
    have hg' : Casson.IsWalkerInvariant.gamma Δ = 0 := by simpa [dedekindSum, hn.ne'] using hg
    rw [hg', Int.cast_eq_zero] at h2
    exact h2
  obtain ⟨e, R, hR, hline, hrank⟩ := exists_killedCard_formula hcol hC
  obtain ⟨e₀, R₀, hR₀, -, hrank₀⟩ := exists_killedCard_formula hcol₀ hC₀
  obtain ⟨r, hr, hrk⟩ := hrank n hn
  obtain ⟨r₁, hr₁, hrk₁⟩ := hrank₀ 1 one_pos
  obtain ⟨r₂, hr₂, hrk₂⟩ := hrank₀ 2 two_pos
  have h12 : r₁ = r₂ := Nat.pow_right_injective le_rfl <| hrk₁.symm.trans <|
    (Finset.prod_congr rfl fun i _ => killedCard_eq_of_diffeomorphic hhS
      ⟨Diffeomorph.refl _ _ _, fun x => Manifold.Orientation.preservesAt_id _ x⟩
      (hU₀ i).1.choose_spec (hU₀ i).2.choose_spec).trans hrk₂
  have h01 : r = r₁ := Nat.pow_right_injective le_rfl <| hrk.symm.trans <|
    (Finset.prod_congr rfl fun i _ => killedCard_eq_of_diffeomorphic hhS hd (hK i).1.choose_spec
      (hU₀ i).1.choose_spec).trans hrk₁
  have h1 : (r : ℤ) = 1 := by omega
  have hnR := mul_nonneg hn.le hR
  have : n * R = 0 := by
    have := le_max_left 0 (e * n - 1)
    omega
  exact hline ((mul_eq_zero.1 this).resolve_left hn.ne')

end FarFloer.Cosmetic

end
