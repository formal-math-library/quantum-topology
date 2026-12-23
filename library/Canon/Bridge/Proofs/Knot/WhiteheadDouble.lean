import Canon.Bridge.Proofs.Hyperbolic.ComplementHomeomorph
import Canon.Bridge.Proofs.Knot.SolidTorus
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Bridge.Proofs.KnotPolynomial.WhiteheadGrowth
import Canon.Knot.WhiteheadDouble
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.TubeTwist

/-!
# The complement of a twisted Whitehead double of `T(2, b)`

A torus about the companion cuts the complement of a Whitehead double of `T(2, b)` into a Seifert
fibred piece and a copy of the complement of the Whitehead link, however often the two strands of
the double are twisted: the twists only change the framing of the tube about the companion.

## Main result

* `VolumeConjecture.TwistedDouble.hasJSJVolume_complement`
-/

noncomputable section

open scoped Manifold
open Real Set Metric

namespace VolumeConjecture.TwistedDouble

/-- The total hyperbolic volume of the complement of a double of `T(2, b)` with any number of full
twists is the volume of the complement of the Whitehead link. -/
theorem hasJSJVolume_complement {b : ℤ} (hb : Odd b) (hb' : 3 ≤ |b|)
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {C K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {t : ℤ} {ε : Bool}
    (hK : Knot.IsWhiteheadDouble o C t ε K) {c : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hc : C.IsotopicB c.toSphere) (hcT : c.toPeriodOne.IsIsotopic (Canon.Link.torusLink 2 b)) :
    Canon.HasJSJVolume ↥K.complement (8 * Canon.lobachevsky (π / 4)) := by
  obtain ⟨T, -, -, D, hD, hKD⟩ := hK
  -- a tube takes up the twists and the sign of the clasp, an isotopy its size
  obtain ⟨U, hU⟩ : ∃ U : Knot.Tube C, ∀ s, D 0 s =
      U 0 (3 * π / 2 * sin s, ⟨1 / 2 + 1 / 4 * cos s, -(1 / 4) * sin (2 * s)⟩) := by
    cases ε
    · refine ⟨T.twist fun _ => t, fun s => (hD s).trans (congrArg ((T.twist fun _ => t) 0)
        (a₁ := Knot.whiteheadClasp false s) (Prod.ext rfl (Complex.ext ?_ ?_)))⟩ <;>
        simp [Knot.whiteheadClasp, div_eq_inv_mul]
    · refine ⟨(T.twist fun _ => t).conj, fun s => (hD s).trans (congrArg ((T.twist fun _ => t) 0)
        (a₁ := Knot.whiteheadClasp true s) (Prod.ext rfl (Complex.ext ?_ ?_)))⟩ <;>
        simp [Knot.whiteheadClasp, Knot.Tube.discConj, div_eq_inv_mul]
  have hπ := pi_pos
  have hDU := U.claspKnot_isotopic 0 (c := 3 * π / 2) (a := 1 / 2) (r := 1 / 4) (ρ := -(1 / 4))
    (c' := 4 * π / 3) (a' := 0) (r' := 1 / 2) (ρ' := -(1 / 8)) (by positivity) (by linarith)
    (by linarith) (by norm_num) (by norm_num) (by positivity) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (mul_pos (by linarith) (by linarith)) (by norm_num) (by norm_num)
  rw [show U.claspKnot 0 (3 * π / 2) _ _ _ _ _ _ _ _ = D from Knot.Link.ext fun i s => by
    rw [Subsingleton.elim i 0, hU]; rfl] at hDU
  set D' := U.claspKnot 0 (4 * π / 3) _ _ _ _ _ _ _ _
  -- an isotopy of the sphere takes the companion to the torus knot
  obtain ⟨e, he⟩ := Knot.Link.exists_isotopicB_ofPeriodOne hcT
  obtain ⟨ψ, hψs, hψ0, hψ⟩ :=
    (hc.trans (Knot.Link.isotopic_toSphere_iff.2 he)).exists_diffeomorph_family_sphere
  let V := (U.mapDiffeo (ψ 1)).copy _ fun i t => (hψ i t).symm
  let f : Circle × ℂ → Canon.SphereThree := fun p => V.circleTube 0 (p.1, -Complex.I * p.2)
  have hτ : Canon.IsTube (Canon.closedUnitTube f) := ⟨f, (V.isOpenEmbedding_circleTube 0).comp
    ((Homeomorph.refl _).prodCongr (Homeomorph.mulLeft₀ (-Complex.I) (by simp))).isOpenEmbedding,
    fun _ => rfl⟩
  have hcar : ∀ L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      range (L 0) = L.carrier := fun L => by ext; simp [Knot.Link.carrier, Fin.exists_fin_one]
  have hcore : Canon.tubeCore (Canon.closedUnitTube f) =
      (Canon.Link.torusLink 2 b).sphereImage := by
    rw [Knot.Link.sphereImage_eq_carrier_toSphere _ e, ← hcar, ← V.range_circleTube_core]
    exact congrArg range (funext fun z => by simp [Canon.closedUnitTube, f, Canon.SolidTorus.core])
  obtain ⟨R⟩ := Knot.Tube.nonempty_sphere (D'.mapDiffeo (ψ 1))
  have hRD : Canon.tubeCore R.solidTorus = (D'.mapDiffeo (ψ 1)).carrier :=
    (R.range_circleTube_core 0).trans (hcar _)
  have hR : Canon.tubeCore R.solidTorus = Canon.closedUnitTube f '' Canon.whiteheadPattern := by
    have h2 : (fun x => 2 * π * x).Surjective := mul_left_surjective₀ two_pi_pos.ne'
    rw [hRD, ← hcar, Canon.whiteheadPattern, ← range_comp, ← h2.range_comp]
    refine congrArg range (funext fun x => .trans ?_ (V.circleTube_exp 0 _ _).symm)
    refine congrArg (fun w => ψ 1 (U 0 (_, w))) (Complex.ext ?_ ?_)
    · simp [Canon.whiteheadDisc, div_eq_inv_mul]
    · simp [Canon.whiteheadDisc, sin_two_mul]
      ring
  -- the companion is Seifert fibred, and its boundary torus is incompressible
  have hb2 := Int.isCoprime_two_left.2 hb
  obtain ⟨hinj, x, z, g, k, hz, hzg, hzk, hgk⟩ :=
    Canon.TwoStrandTorusKnot.peripheral_torusKnot hb hb' hb2 hτ hcore
  have hV := hτ.hasJSJVolume_satellite
    (Canon.whiteheadPattern_eq_range ▸ (isCompact_range Canon.whiteheadCurve.continuous).isClosed)
    Canon.isSatellitePattern_whiteheadPattern.subset_openPart R.isTube_solidTorus hR
    Canon.WhiteheadOctagon.hasHyperbolicVolume_openPart_diff_whiteheadPattern
    (hcore ▸ Canon.Link.IsTorusKnot.isSeifertFibred_compl
      ⟨2, b, hb2, Canon.Link.isIsotopicUnoriented_refl _⟩) hinj hz hzg hzk hgk
  obtain ⟨F⟩ := (hKD.trans (hDU.trans (Knot.Link.isotopic_of_smoothAmbientIsotopic
    (L' := D'.mapDiffeo (ψ 1))
    ⟨inferInstance, inferInstance, ψ, hψs, hψ0, rfl⟩))).nonempty_homeomorph_complement
  exact (hRD ▸ hV).congr F.symm

end VolumeConjecture.TwistedDouble
