/-
The symmetry of the linking of a knot with the great circle, in turns.
-/
import Canon.Lemmas.FloerApplications.LensSpace.DualKnot.Turns
import Canon.Lemmas.Knot.GreatCircleLinking
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold3.UnknotSurgery

/-!
# Linking with the great circle

For a knot of the 3-sphere that misses the great circle, a map of its complement that winds once
along the meridians turns along the great circle as often as the argument of the last two
coordinates turns along the knot: both are the linking number of the two.

## Main results

* `FarFloer.LensDual.wDirection`: the direction of the last two coordinates.
* `FarFloer.LensDual.hasTurns_greatCircle_of_wDirection`: the exchange.
-/

open Set Metric unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensDual

open Knot Knot.SphereTube Manifold3.UnknotSurgery

/-- The direction `w / |w|` of the last two coordinates `w` of a point of the 3-sphere, `1` where
they vanish. -/
def wDirection (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Circle := by
  classical exact if h : wCoord (x : EuclideanSpace ℝ (Fin 4)) = 0 then 1
    else Circle.unitVector _ h

/-- The last two coordinates, as a function on the sphere, are continuous. -/
theorem continuous_wCoord_coe :
    Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      wCoord (x : EuclideanSpace ℝ (Fin 4)) :=
  contDiff_wCoord.continuous.comp continuous_subtype_val

/-- If the last two coordinates are a positive multiple of `z`, then `z` is the direction. -/
theorem wDirection_eq {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {c : ℝ} (hc : 0 < c)
    {z : Circle} (h : wCoord (x : EuclideanSpace ℝ (Fin 4)) = c * (z : ℂ)) :
    wDirection x = z := by
  obtain ⟨hv, hz⟩ := Circle.eq_unitVector hc h
  rw [hz, wDirection, dif_neg hv]

/-- The direction is continuous where the last two coordinates do not vanish. -/
theorem continuous_wDirection_comp {X : Type*} [TopologicalSpace X]
    {f : X → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hf : Continuous f)
    (h : ∀ a, wCoord (f a : EuclideanSpace ℝ (Fin 4)) ≠ 0) :
    Continuous fun a => wDirection (f a) := by
  refine ((Circle.unitVectorMap _ (continuous_wCoord_coe.comp hf) h).continuous).congr fun a => ?_
  simp only [Circle.unitVectorMap_apply, wDirection, dif_neg (h a)]
  rfl

/-- **The linking number as turns.**  A map to the circle that is continuous off a component of a
link of the 3-sphere and turns once along its meridian turns along another component as often as
the two link. -/
theorem hasTurns_sphereLinkingNumber {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (T : Tube L) (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) {i j : Fin 2}
    (hij : i ≠ j) {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Circle}
    (hg : Continuous fun x : ↥(range (L i))ᶜ => g x)
    (h1 : Circle.HasTurns
      (fun τ => g (T i (0, Complex.exp (2 * Real.pi * τ * Complex.I)))) 1) :
    Circle.HasTurns (fun τ => g (L j (2 * Real.pi * τ))) (L.sphereLinkingNumber i j) := by
  have : PathConnectedSpace ↥(range (L i))ᶜ := L.pathConnectedSpace_compl_range_sphere i
  have hmem : ∀ t, L j t ∈ (range (L i))ᶜ := by
    rintro t ⟨s, hs⟩
    exact hij (L.injective hs).1
  obtain ⟨N, hN⟩ := Circle.exists_hasTurns (f := fun τ => g (L j (2 * Real.pi * τ)))
    (hg.comp (f := fun τ : ℝ => (⟨_, hmem (2 * Real.pi * τ)⟩ : ↥(range (L i))ᶜ))
      (((L.contMDiff j).continuous.comp (by fun_prop)).subtype_mk _))
    fun τ => by rw [mul_add, mul_one, L.periodic j]
  let x : ↥(range (L i))ᶜ := ⟨L j 0, hmem 0⟩
  let b : ↥(range (L i))ᶜ := ⟨T i (0, 1), T.apply_mem_compl_range i 0 one_ne_zero⟩
  let l : Path x x :=
    { toFun := fun s => ⟨L j (2 * Real.pi * s), hmem _⟩
      continuous_toFun := ((L.contMDiff j).continuous.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by simp [x])
      target' := Subtype.ext (by simpa [x] using L.periodic j 0) }
  let μ : Path b b :=
    { toFun := fun s => ⟨T i (0, Complex.exp (2 * Real.pi * s * Complex.I)),
        T.apply_mem_compl_range i 0 (Complex.exp_ne_zero _)⟩
      continuous_toFun := ((T.contMDiff i).continuous.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by simp [b])
      target' := Subtype.ext (by simp [b, Complex.exp_two_pi_mul_I]) }
  let G : C(↥(range (L i))ᶜ, Circle) := ⟨_, hg⟩
  let φ : FundamentalGroup ↥(range (L i))ᶜ b →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv (G b)).toMonoidHom.comp (FundamentalGroup.map G b)
  have key := T.monoidHom_component_eq_sphereLinkingNumber hij
    ((Tube.preservesOrientation_sphere_iff T).1 ho i (0, 0)) l μ (PathConnectedSpace.somePath x b)
    (fun _ => rfl) (fun _ => rfl) φ (h1.fundamentalGroupEquiv_eq (μ.map G.continuous) fun _ => rfl)
  rw [MonoidHom.comp_apply, FundamentalGroup.map_fundamentalGroupMulEquivOfPath] at key
  have h2 := hN.fundamentalGroupEquiv_eq (l.map G.continuous) fun _ => rfl
  have h3 : Multiplicative.ofAdd N = Multiplicative.ofAdd (L.sphereLinkingNumber i j) :=
    (h2.symm.trans (Circle.fundamentalGroupEquiv_mulEquivOfPath _ _).symm).trans key
  rwa [Multiplicative.ofAdd.injective h3] at hN

/-- The last two coordinates of the standard tube of the great circle are a positive multiple of
the disc coordinate. -/
theorem wCoord_tubeMap_zero (t : ℝ) (w : ℂ) :
    wCoord (SphereTube.tubeMap 0 (t, w) : EuclideanSpace ℝ (Fin 4)) =
      ((SphereTube.rho (t, w))⁻¹ : ℝ) * w := by
  rw [SphereTube.coe_tubeMap, SphereTube.tubeFun]
  apply Complex.ext <;> simp [wCoord, SphereTube.twist]

/-- **Exchange with the great circle.**  If the direction of the last two coordinates turns `N`
times along a knot that misses the great circle, then a map of the complement of the knot that
winds once along the meridians turns `N` times along the great circle. -/
theorem hasTurns_greatCircle_of_wDirection
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : ∀ t, wCoord (K 0 t : EuclideanSpace ℝ (Fin 4)) ≠ 0) {u : C(↥K.complement, Circle)}
    (hm : ∀ (x : K.complement) (g : FundamentalGroup K.complement x), K.IsMeridian 0 g →
      Circle.fundamentalGroupEquiv (u x) (FundamentalGroup.map u x g) = Multiplicative.ofAdd 1)
    {N : ℤ} (hN : Circle.HasTurns (fun τ => wDirection (K 0 (2 * Real.pi * τ))) N) :
    Circle.HasTurns (fun τ => K.extendOne u (SphereTube.greatCircle 0 (2 * Real.pi * τ))) N := by
  have hne : ∀ s t, K 0 s ≠ SphereTube.greatCircle 0 t := fun s t h => by
    refine hK s ?_
    rw [h]
    show wCoord ((SphereTube.greatCircle 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = 0
    apply Complex.ext <;> simp [wCoord, SphereTube.coe_greatCircle]
  -- the link of the great circle and the knot
  let P : Fin 2 → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
    ![SphereTube.greatCircle, K]
  let L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
    { toFun := fun i => P i 0
      contMDiff' := fun i => (P i).contMDiff 0
      periodic' := fun i => (P i).periodic 0
      mfderiv_ne_zero' := fun i => (P i).mfderiv_ne_zero 0
      injective' := fun i j s t h => by
        fin_cases i <;> fin_cases j
        · exact ⟨rfl, (SphereTube.greatCircle.injective h).2⟩
        · exact absurd h.symm (hne t s)
        · exact absurd h (hne s t)
        · exact ⟨rfl, (K.injective h).2⟩ }
  obtain ⟨T, -, ho, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (subset_univ _)
  -- the tubes of the two components as knots
  let tubeOf : ∀ i : Fin 2, Tube (P i) := fun i =>
    { toFun := fun _ => T i
      contMDiff' := fun _ => T.contMDiff i
      periodic' := fun _ => T.periodic i
      mfderiv_injective' := fun _ => T.mfderiv_injective i
      injective' := fun _ _ _ _ _ _ h => ⟨Subsingleton.elim _ _, (T.injective h).2⟩
      core' := fun k t => by rw [T.core, Subsingleton.elim k 0] }
  have hoP : ∀ i, (tubeOf i).PreservesOrientation (Manifold.sphereOrientation 3) := fun i _ => ho i
  -- the direction turns once around the great circle
  have hg0 : Continuous fun x : SphereTube.greatCircle.complement => wDirection x :=
    continuous_wDirection_comp continuous_subtype_val fun x =>
      (Manifold3.UnknotSurgery.mem_complement_greatCircle x.1).1 x.2
  obtain ⟨u₀, -, hm₀⟩ := SphereTube.greatCircle.exists_circle_map_complement
  have hT0 : (SphereTube.tube 0).PreservesOrientation (Manifold.sphereOrientation 3) := fun _ =>
    SphereTube.preserves_sphereOrientation 0 0
  have hstd : Circle.HasTurns (fun τ => wDirection
      (SphereTube.tube 0 0 (0, Complex.exp (2 * Real.pi * τ * Complex.I)))) 1 := by
    refine ⟨⟨fun τ => 2 * Real.pi * τ, by fun_prop⟩, fun τ => ?_, fun τ => ?_⟩
    · refine (wDirection_eq
        (c := (SphereTube.rho (0, Complex.exp (2 * Real.pi * τ * Complex.I)))⁻¹)
        (inv_pos.2 (SphereTube.rho_pos _)) ?_).symm
      show wCoord (SphereTube.tubeMap 0 (0, _) : EuclideanSpace ℝ (Fin 4)) = _
      rw [wCoord_tubeMap_zero, Circle.coe_exp]
      congr 2
      simp only [ContinuousMap.coe_mk]
      push_cast
      ring
    · show 2 * Real.pi * (τ + 1) = 2 * Real.pi * τ + _
      push_cast
      ring
  obtain ⟨f, hf⟩ := exists_lift_zpow hT0 hm₀ hg0 hstd
  have h10 : Circle.HasTurns
      (fun τ => wDirection (T 0 (0, Complex.exp (2 * Real.pi * τ * Complex.I)))) 1 := by
    have := hasTurns_of_lift hf (continuous_meridianCurve (tubeOf 0))
      (fun τ => by simp only [exp_two_pi_add_one])
      (fun τ => (tubeOf 0).mem_complement 0 0 (Complex.exp_ne_zero _))
      (hasTurns_meridian (hoP 0) hm₀)
    rwa [mul_one] at this
  have hcompl : ∀ i x, x ∈ (range (L i))ᶜ → x ∈ (P i).complement := fun i x hx => by
    rw [Link.mem_complement]
    intro k t ht
    rw [Subsingleton.elim k 0] at ht
    exact hx ⟨t, ht⟩
  have hl0 := hasTurns_sphereLinkingNumber T ho (i := 0) (j := 1) (by simp)
    (hg0.comp (f := fun x : ↥(range (L 0))ᶜ =>
      (⟨x.1, hcompl 0 x.1 x.2⟩ : SphereTube.greatCircle.complement))
      (continuous_subtype_val.subtype_mk _)) h10
  have hl1 := hasTurns_sphereLinkingNumber T ho (i := 1) (j := 0) (by simp)
    (K.continuous_extendOne_comp u continuous_subtype_val fun x => hcompl 1 x.1 x.2)
    (hasTurns_meridian (hoP 1) hm)
  rw [hN.unique hl0, Link.sphereLinkingNumber_symm]
  exact hl1

end FarFloer.LensDual

end
