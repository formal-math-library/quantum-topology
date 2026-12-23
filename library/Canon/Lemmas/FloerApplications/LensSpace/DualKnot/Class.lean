/-
The class of a knot whose new core is a simple knot of a lens space.
-/
import Canon.Lemmas.FloerApplications.LensSpace.DualKnot.GreatCircleTurns
import Canon.Lemmas.FloerApplications.LensSpace.Separation.Links
import Canon.Lemmas.FloerApplications.LensSpace.Torsion.Separated
import Canon.Lemmas.FloerApplications.LensSpace.UnknotSurgery
import Canon.Lemmas.Knot.LinkAmbientOrient

/-!
# The class of the dual knot

Let the surgery with slope `p` on a knot `B` be `L(p, q)` with new core a knot that lifts to the
sphere with the argument of the second coordinate rising by `2π j/p` over a period, where
`j ≡ q i` and `p ∣ q i² + 1`.  The new core misses the core circle of the other surgery, the one
on the great circle, and is there a knot that winds `± j` times round the great circle.  So the
torsion identity of `B` holds for the class `i`.

## Main results

* `FarFloer.LensDual.wDirection_pow_eq`: the argument in the coordinates of the surgery.
* `FarFloer.LensDual.hasTurns_exp_comp_flip`: turns after a change of parameter.
* `FarFloer.LensDual.exists_torsion_identity_of_core`: the identity.
-/

open Set Metric Real
open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

namespace FarFloer.LensDual

open Knot Knot.SphereTube Manifold3.UnknotSurgery AddMonoidAlgebra
open FarFloer.LensSpace (sphereSwap sideMap scaledTube)

variable {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L] {π₀ : S3 → L} {p : ℕ} {q n : ℤ}

/-- The `p`-th power of the direction of a lift is the direction in the parametrisation of the
complement of the great circle. -/
theorem wDirection_pow_eq (hp : 0 < p)
    (hπ : Manifold3.IsLensSpaceProjection (𝓡 3) p q (π₀ ∘ Manifold3.complexCoordinates))
    {x : ℝ × ℂ} {v : S3} (h : sideMap π₀ p n x = π₀ v) :
    wDirection v ^ p = wDirection (complMap x : S3) := by
  obtain ⟨k, -, hw⟩ := (LensSpace.projection_eq_iff hπ _ _).1 h
  rw [LensSpace.wCoord_sphereSwap, (LensSpace.coords_scaledTube p n x).1] at hw
  have hv : wDirection v = Circle.exp (2 * π / p) ^ (q * k) * Circle.exp (x.1 / p) := by
    refine wDirection_eq (inv_pos.2 (rho_pos x)) ?_
    rw [hw, Circle.coe_mul, Circle.coe_exp (x.1 / p)]
    ring
  have hc : wDirection (complMap x : S3) = Circle.exp x.1 := by
    refine wDirection_eq (inv_pos.2 (rho_pos x)) ?_
    rw [LensSpace.coe_complMap, LensSpace.wCoord_sphereSwap, coe_tubeMap, zCoord_tubeFun,
      Circle.coe_exp]
  rw [hv, hc, mul_pow, ← zpow_natCast (Circle.exp (2 * π / p) ^ (q * k)), ← zpow_mul,
    mul_comm (q * k) (p : ℤ), zpow_mul, zpow_natCast, Circle.exp_two_pi_div_pow_self, one_zpow,
    one_mul, ← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hp.ne')]

/-- The exponential of a function that rises by `2π j` a period, after a change of parameter,
turns `± j` times. -/
theorem hasTurns_exp_comp_flip {E : ℝ → ℝ} (hE : Continuous E) {j : ℤ}
    (h : ∀ x, E (x + 2 * π) = E x + j * (2 * π)) (ε : Bool) (θ : ℝ ≃o ℝ)
    (hθ : ∀ t, θ (t + 2 * π) = θ t + 2 * π) :
    Circle.HasTurns (fun τ => Circle.exp (E (Link.flip ε (θ (2 * π * τ)))))
      (bif ε then -j else j) := by
  have hf : Continuous (Link.flip ε) := by
    cases ε
    · exact continuous_id
    · exact continuous_neg
  refine ⟨⟨fun τ => E (Link.flip ε (θ (2 * π * τ))),
    hE.comp (hf.comp (θ.continuous.comp (by fun_prop)))⟩, fun τ => rfl, fun τ => ?_⟩
  show E (Link.flip ε (θ (2 * π * (τ + 1)))) = E (Link.flip ε (θ (2 * π * τ))) + _
  rw [mul_add, mul_one, hθ]
  cases ε
  · simp only [Link.flip_false, cond_false, h]
  · have h' := h (-(θ (2 * π * τ) + 2 * π))
    rw [show -(θ (2 * π * τ) + 2 * π) + 2 * π = -θ (2 * π * τ) by ring] at h'
    simp only [Link.flip_true, cond_true]
    push_cast
    linarith

variable [T2Space L] {oL : Manifold.Orientation (𝓡 3) L} {i j : ℤ}

/-- **The class of the dual knot.**  If the surgery map of slope `p` on `B` leaves out a knot of
`L(p, q)` whose lift has second argument rising by `2π j / p`, then the torsion identity of `B`
holds with the class `i`, where `j ≡ q i` and `p ∣ q i² + 1`. -/
theorem exists_torsion_identity_of_core (hp : 0 < p)
    (hπ : Manifold3.IsLensSpaceProjection (𝓡 3) p q (π₀ ∘ Manifold3.complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves oL π₀) (hij : (p : ℤ) ∣ q * i ^ 2 + 1)
    (hj : (p : ℤ) ∣ j - q * i) {C : Link (𝓡 3) L 1} {F : ℝ → S3}
    (hlift : ∀ θ, π₀ (F θ) = C 0 θ) {r B : ℝ → ℝ} (hr : ∀ θ, 0 < r θ) (hBc : Continuous B)
    (hB : ∀ θ, B (θ + 2 * π) = B θ + 2 * π * j / p)
    (hwc : ∀ θ, wCoord (F θ : EuclideanSpace ℝ (Fin 4)) = r θ * (Circle.exp (B θ) : ℂ))
    {K : Link (𝓡 3) S3 1} {T : Tube K} (hT : T.IsZeroFramed) {g : S3 → L}
    (hg : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T ![(p : ℤ)] ![1] oL g)
    (hcore : (g '' (K.complement : Set S3))ᶜ = range (C 0))
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) :
    ∃ (η : ℤˣ) (m : ZMod p),
      mapDomain (Int.cast : ℤ → ZMod p) Δ * (single (i : ZMod p) 1 - 1) *
          (single ((q * i : ℤ) : ZMod p) 1 - 1) =
        (η : ℤ) • (single m 1 * (single 1 1 - 1) ^ 2) := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  set n : ℤ := -(i * i) with hn
  have hqn : q * n ≡ 1 [ZMOD p] := Int.modEq_iff_dvd.2 (by
    rw [hn, show 1 - q * -(i * i) = q * i ^ 2 + 1 by ring]; exact hij)
  obtain ⟨g', hg', hg'c⟩ := LensSpace.exists_isSurgeryMap_of_projection hp hπ ho hqn
  have e₁ : ∀ x : ℤ, (fun _ : Fin 1 => x) = ![x] := fun x => funext fun k => by fin_cases k; rfl
  rw [e₁, e₁] at hg'
  have hw0 : ∀ θ, wCoord (F θ : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun θ => by
    rw [hwc]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hr θ).ne') (Circle.coe_ne_zero _)
  -- the simple knot misses the core of the surgery on the great circle
  have hoff : ∀ θ, ∃ y : ℝ × ℂ, sideMap π₀ p n y = π₀ (F θ) := fun θ => by
    have hsw : (sphereSwap (F θ) : S3) ∈ range (tubeMap 0) := by
      obtain ⟨y, hy⟩ := surjective_complMap
        ⟨F θ, (Manifold3.UnknotSurgery.mem_complement_greatCircle _).2 (hw0 θ)⟩
      refine ⟨y, ?_⟩
      rw [← LensSpace.sphereSwap_sphereSwap (tubeMap 0 y), ← LensSpace.coe_complMap, hy]
    obtain ⟨⟨a, z⟩, hx⟩ := hsw
    refine ⟨(p * a, z * Complex.exp (-((n : ℂ) * a * Complex.I))), ?_⟩
    rw [sideMap, LensSpace.scaledTube_eq, ← LensSpace.sphereSwap_sphereSwap (F θ), ← hx]
    congr 2
    apply Subtype.ext
    simp only [coe_tubeMap, mul_div_cancel_left₀ _ hp', tubeFun, SphereTube.rho, twist,
      Int.cast_zero, zero_mul, Complex.exp_zero, one_mul, norm_mul]
    rw [mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one,
      show -((n : ℂ) * a * Complex.I) = ((-(n * a) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  obtain ⟨Lk, Lk', Tk, Tk', c, r₀, s₀, r₁, s₁, ρ, ρ', hdet, -, hρ, hρ', hK, hA, hTk, hTk', hTkT,
      hTkA, h₁, h₂, hJ⟩ :=
    LensSpace.exists_separated_links_of_surgeryMap hg hg'
      (Φ := Diffeomorph.refl (𝓡 3) L ∞) (Manifold.Orientation.preservesAt_id oL) fun x hx => by
        obtain ⟨θ, rfl⟩ := hcore.subset hx
        obtain ⟨y, hy⟩ := hoff θ
        exact ⟨_, (complMap y).2, (hg'c y).trans (hy.trans (hlift θ))⟩
  simp only [Diffeomorph.coe_refl, id_eq] at hJ
  -- the winding of `J` round the great circle
  have hA0 : ∀ t, Lk' 0 t = greatCircle 0 t := fun t =>
    congrArg (fun M : Link (𝓡 3) S3 1 => M 0 t) hA
  have hJmem : ∀ t, Lk' 1 t ∈ greatCircle.complement := fun t =>
    (Link.mem_complement _ _).2 fun k s hs => by
      rw [Subsingleton.elim k 0, ← hA0] at hs
      exact absurd (Lk'.injective hs).1 (by decide)
  have hg'inj : InjOn g' (greatCircle.complement : Set S3) := hg'.injOn
  obtain ⟨ε, θ, hθ, hθC⟩ := Circle.exists_orderIso_flip_of_range_eq (a := fun t => g' (Lk' 1 t))
    (b := C 0) (hg'.continuousOn.comp_continuous (Lk'.contMDiff 1).continuous hJmem)
    (C.contMDiff 0).continuous (fun t => congrArg g' (Lk'.periodic 1 t)) (C.periodic 0)
    (fun s t hst => (Lk'.injective (hg'inj (hJmem s) (hJmem t) hst)).2)
    (fun s t hst => (C.injective hst).2)
    (by rw [← hcore]; ext x; exact (hJ x).symm)
  have hlink : Circle.HasTurns (fun τ => wDirection (Lk' 1 (2 * π * τ)))
      (bif ε then -j else j) := by
    convert hasTurns_exp_comp_flip (E := fun x => p * B x) (hBc.const_mul (p : ℝ)) (j := j)
      (fun x => by rw [hB]; field_simp) ε θ hθ using 2 with τ
    obtain ⟨y, hy⟩ := surjective_complMap ⟨_, hJmem (2 * π * τ)⟩
    have hyJ : (complMap y : S3) = Lk' 1 (2 * π * τ) := congrArg Subtype.val hy
    rw [← hyJ, ← wDirection_pow_eq hp hπ (n := n)
        (v := F (Link.flip ε (θ (2 * π * τ)))) (by rw [← hg'c, hyJ, hlift]; exact hθC _),
      wDirection_eq (hr _) (hwc _), ← Circle.exp_nsmul, nsmul_eq_mul]
  have hl : Lk'.sphereLinkingNumber 0 1 = bif ε then -j else j := by
    refine (hlink.unique (hasTurns_sphereLinkingNumber Tk' hTk' zero_ne_one
      (continuous_wDirection_comp continuous_subtype_val fun x => ?_) ?_)).symm
    · refine (Manifold3.UnknotSurgery.mem_complement_greatCircle _).1 ((Link.mem_complement _ _).2
        fun k s hs => x.2 ⟨s, ?_⟩)
      rw [hA0, ← Subsingleton.elim k 0]
      exact hs
    · obtain ⟨u', hu'⟩ := LensSpace.exists_univBall_exp hρ' 0
      refine ⟨⟨fun τ => 2 * π * τ, by fun_prop⟩, fun τ => ?_, fun τ => ?_⟩
      · refine (wDirection_eq (c := (SphereTube.rho (0, Complex.exp ((u' : ℂ) +
          ((2 * π * τ : ℝ) : ℂ) * Complex.I)))⁻¹ * Real.exp u')
          (mul_pos (inv_pos.2 (rho_pos _)) (Real.exp_pos _)) ?_).symm
        have hz : Complex.exp (2 * π * τ * Complex.I) =
            Complex.exp (((0 : ℝ) : ℂ) + ((2 * π * τ : ℝ) : ℂ) * Complex.I) := by simp
        rw [hTkA, hz, hu']
        show wCoord (tubeMap 0 (0, _) : EuclideanSpace ℝ (Fin 4)) = _
        rw [wCoord_tubeMap_zero, Circle.coe_exp, Complex.exp_add, ← Complex.ofReal_exp]
        simp only [ContinuousMap.coe_mk]
        push_cast
        ring
      · show 2 * π * (τ + 1) = 2 * π * τ + _
        push_cast
        ring
  -- the identity
  obtain ⟨η, m, -, hid⟩ := LensSpace.exists_torsion_identity_linkingNumber (q := n) hp.ne'
    (by simpa using hdet) T hT Lk Lk' Tk Tk' hK hA hTk hTk' hρ hρ' hTkT hTkA c
    (fun y a b u hy => by simpa using h₁ y a b u hy)
    (fun y a b u hy => by simpa using h₂ y a b u hy) hΔ
  have hcast : ((q * i : ℤ) : ZMod p) = j :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).2 hj
  have hnj : ((n * j : ℤ) : ZMod p) = i := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    obtain ⟨a, ha⟩ := hij
    obtain ⟨b, hb⟩ := hj
    exact ⟨i * a + i * i * b, by rw [hn]; linear_combination i * ha + i * i * hb⟩
  cases ε
  · refine ⟨η, m, ?_⟩
    rw [hl, cond_false, hnj, ← hcast] at hid
    rw [mul_right_comm, hid]
  · refine ⟨η, m + (i + j), ?_⟩
    rw [hl, cond_true, mul_neg, Int.cast_neg, Int.cast_neg, hnj] at hid
    have key : ∀ a : ZMod p,
        (single a 1 - 1 : AddMonoidAlgebra ℤ (ZMod p)) = -(single a 1 * (single (-a) 1 - 1)) := by
      intro a
      rw [mul_sub, mul_one, single_mul_single, add_neg_cancel, one_mul, ← one_def, neg_sub]
    rw [hcast, key (i : ZMod p), key (j : ZMod p)]
    calc _ = single ((i : ZMod p) + j) 1 *
          (mapDomain (Int.cast : ℤ → ZMod p) Δ * (single (-(j : ZMod p)) 1 - 1) *
            (single (-(i : ZMod p)) 1 - 1)) := by
          rw [← one_mul (1 : ℤ), ← single_mul_single]
          ring
      _ = _ := by
        rw [hid, mul_smul_comm, ← mul_assoc, single_mul_single, one_mul, add_comm m]

end FarFloer.LensDual

end
