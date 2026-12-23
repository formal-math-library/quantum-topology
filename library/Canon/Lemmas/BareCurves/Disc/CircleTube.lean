/-
The values in space of closed braids along the plane circle.
-/
import Canon.Lemmas.BareCurves.PlaneCircle
import Canon.Lemmas.BareCurves.Tube.Separation
import Canon.Lemmas.Homfly.Satellite.CoreLink
import Canon.Lemmas.Knot.PlaneFraming
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HahnMap

/-!
# Closed braids along the plane circle

The value in space of a closed braid is a combination of the values of the unknot, with the
coefficients of the braid.  This holds for all values of the framing variable, as both sides are
Laurent polynomials in it.  The value does not change when the braid runs along the unit circle
backwards: turn space half round.

## Main results

* `BareCurves.planeInvariant_eq_sum`: the value of a closed braid.
* `BareCurves.exists_circleTube`: the values along the plane circle, as power series in `z`.
-/

open LowDimensionalTopology.OoguriVafa Homfly SkeinCount
open scoped ContDiff LaurentSeries PowerSeries

noncomputable section

namespace BareCurves

/-- Maps of the coefficients keep the series `s`. -/
theorem map_halfPowerSeries {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →+* B) : PowerSeries.map f (halfPowerSeries A) = halfPowerSeries B := by
  have h : PowerSeries.map f (evenRoot A) = evenRoot B := by
    ext n
    simp only [evenRoot, PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_expand,
      PowerSeries.binomialSeries_coeff]
    split_ifs <;> simp [Algebra.smul_def, RingHom.map_rat_algebraMap]
  show PowerSeries.map f (evenRoot A + _) = evenRoot B + _
  rw [map_add, h, map_mul, PowerSeries.map_C, PowerSeries.map_X, RingHom.map_rat_algebraMap]

/-- The map of Laurent series on power series. -/
theorem hahnMapRingHom_ofPowerSeries {A B : Type*} [Semiring A] [Semiring B] (f : A →+* B)
    (p : A⟦X⟧) : QuasiRFactorisation.hahnMapRingHom f (HahnSeries.ofPowerSeries ℤ A p) =
      HahnSeries.ofPowerSeries ℤ B (p.map f) := by
  ext n
  rw [QuasiRFactorisation.coeff_hahnMapRingHom, PowerSeries.coeff_coe, PowerSeries.coeff_coe,
    apply_ite f, map_zero, PowerSeries.coeff_map]

/-- **The value in the plane of a closed braid** in terms of its coefficients. -/
theorem skeinTrace_ofBraid_eq_sum {K : Type} [Field K] {ψ : ℚ⟦X⟧ →+* K}
    (hψ : Function.Injective ψ) {v s : Kˣ} (hv : (v : K) ^ 2 ≠ 1)
    (hs : s = Units.map ψ.toMonoidHom (halfPowerSeries ℚ)) {k : ℕ}
    {χ : Braid.BraidGroup k → YoungDiagram → ℚ⟦X⟧} (hχ : IsBraidCharacter k χ)
    (β : Braid.BraidGroup k) :
    skeinTrace 1 v s k (SkeinAlgebra.ofBraid _ _ β) =
      ∑ μ ∈ YoungDiagram.ofCard k, ψ (χ β μ) *
        LaurentPolynomial.eval₂ (RingHom.id K) v⁻¹ (hookContent s μ) := by
  let _ := (ψ.comp PowerSeries.C).toAlgebra
  have hst : Transcendental ℤ (s : K) := hs ▸ transcendental_halfPowerSeries hψ
  have hz : IsUnit ((s : K) - ((s⁻¹ : Kˣ) : K)) :=
    isUnit_iff_ne_zero.2 (by simpa using sub_inv_ne_zero hst)
  obtain ⟨g, hg0, hg⟩ := Annulus.exists_linkingFunctional hz (RingHom.id K) (x := 1) (x' := 1)
    (v := v) (v' := v) (s' := s) rfl rfl (by simp) hv (planeValue 1 v hz) (planeValue_mk 1 v hz)
  choose W hW using Annulus.exists_isIdempotentClosure 1 v s
    (admissible_and_injective_eval₂ hst).1
  have h1 := congrArg (g 0) (hχ K ψ v s hs W hW β)
  rw [finsum_mem_eq_finite_toFinset_sum _ (YoungDiagram.finite_setOf_card k), map_sum] at h1
  refine Eq.trans ?_ (h1.trans (Finset.sum_congr rfl fun μ _ => ?_))
  · cases k with
    | zero =>
      rw [(Braid.BraidGroup.subsingleton_of_le_one zero_le_one).elim β 1,
        Annulus.braidClosure_zero, hg0, map_one, skeinTrace_apply, map_one,
        HeckeAlgebraB.Induced.family_one, mul_one, pow_zero]
    | succ m =>
      refine Eq.trans ?_ ((skeinTrace_mul_linkingBraid 1 v s m 0
        (SkeinAlgebra.ofBraid _ _ β)).symm.trans ?_)
      · rw [pow_zero, pow_zero, mul_one, mul_one, skeinTrace_apply]
        rfl
      · rw [hg, map_mul (SkeinAlgebra.ofBraid _ _), SkeinAlgebra.incl, SkeinAlgebra.lift_ofBraid]
        rfl
  · rw [map_smul, linkingFunctional_idempotentClosure hst hv hg0 hg (hW μ), pow_zero, mul_one,
      smul_eq_mul]

open LaurentPolynomial in
/-- Homomorphisms from the Laurent polynomials to a field, at the value of the unknot. -/
theorem map_hookContent {K F : Type*} [Field K] [Field F] (φ : K[T;T⁻¹] →+* F) {u : Fˣ}
    (hu : φ (T 1) = u) (s : Kˣ) (μ : YoungDiagram) : φ (hookContent s μ) =
      eval₂ (RingHom.id F) u (hookContent (Units.map (φ.comp C).toMonoidHom s) μ) := by
  have hu' : φ (T (-1)) = ((u⁻¹ : Fˣ) : F) := by
    rw [← mul_right_inj' u.ne_zero, ← hu, ← map_mul, ← T_add, hu, Units.mul_inv]
    simp
  have h (m : ℤ) : φ (C ((s ^ m : Kˣ) : K)) =
      ((Units.map (φ.comp C).toMonoidHom s ^ m : Fˣ) : F) := by
    rw [← map_zpow]
    rfl
  rw [hookContent, hookContent, map_prod, map_prod]
  refine Finset.prod_congr rfl fun c _ => ?_
  have h1 (x : K) : φ (C x⁻¹) = (φ (C x))⁻¹ := map_inv₀ (φ.comp C) x
  simp only [map_mul, map_sub, eval₂_C, eval₂_T, RingHom.id_apply, h, h1, hu, hu', zpow_one,
    map_pow]
  simp

open LaurentPolynomial in
/-- **The value in the plane of a closed braid**, for all values of the framing variable. -/
theorem planeInvariant_eq_sum {K : Type} [Field K] {ψ : ℚ⟦X⟧ →+* K} (hψ : Function.Injective ψ)
    {a s : Kˣ} (hs : s = Units.map ψ.toMonoidHom (halfPowerSeries ℚ)) {z : K} (hz : IsUnit z)
    (hzs : z = (s : K) - (s : K)⁻¹) {k : ℕ} {χ : Braid.BraidGroup k → YoungDiagram → ℚ⟦X⟧}
    (hχ : IsBraidCharacter k χ) (β : Braid.BraidGroup k) {L : ClosedLink (Set.univ : Set ℂ)}
    (hL : Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle Set.univ ∅ ∅)) L =
      AnnulusLoop.braidClass mem_interior_univ β) :
    planeInvariant 1 a⁻¹ hz L = ∑ μ ∈ YoungDiagram.ofCard k,
      ψ (χ β μ) * eval₂ (RingHom.id K) a (hookContent s μ) := by
  let φ := algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹])
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  let u : K[T;T⁻¹]ˣ := ⟨T 1, T (-1), by rw [← T_add]; simp, by rw [← T_add]; simp⟩
  let s' := Units.map (φ.comp C).toMonoidHom s
  have hz' : IsUnit (C z : K[T;T⁻¹]) := hz.map C
  have hzz : φ (C z) = (s' : FractionRing K[T;T⁻¹]) - (s' : FractionRing K[T;T⁻¹])⁻¹ := by
    rw [hzs, map_sub, map_sub]
    exact congrArg _ (map_inv₀ (φ.comp C) (s : K))
  have hv : (((Units.map φ.toMonoidHom u)⁻¹ : (FractionRing K[T;T⁻¹])ˣ) :
      FractionRing K[T;T⁻¹]) ^ 2 ≠ 1 := fun h => by
    rw [← map_inv, Units.coe_map] at h
    have h1 : (T (-1) : K[T;T⁻¹]) ^ 2 = 1 := hφ ((map_pow φ _ 2).trans (h.trans (map_one φ).symm))
    rw [T_pow, ← T_zero] at h1
    simpa using congrArg (fun p : K[T;T⁻¹] => p.coeff 0) h1
  have h1 : planeInvariant 1 u⁻¹ hz' L =
      ∑ μ ∈ YoungDiagram.ofCard k, C (ψ (χ β μ)) * hookContent s μ := hφ (by
    rw [map_planeInvariant 1 u⁻¹ hz' φ (hzz ▸ hz'.map φ) (x' := 1)
      (v' := (Units.map φ.toMonoidHom u)⁻¹) (by simp) rfl hzz,
      planeInvariant_of_mk_eq_braidClass 1 _ s' _ hv _ β hL,
      skeinTrace_ofBraid_eq_sum (ψ := (φ.comp C).comp ψ)
        ((φ.comp C).injective.comp hψ) hv (by subst hs; rfl) hχ β, map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_mul, map_hookContent φ (u := Units.map φ.toMonoidHom u) rfl, inv_inv]
    rfl)
  rw [← map_planeInvariant 1 u⁻¹ hz' (eval₂ (RingHom.id K) a) hz (x' := 1) (v' := a⁻¹) (by simp)
    (by simp [u]) (by simp), h1, map_sum]
  exact Finset.sum_congr rfl fun μ _ => by rw [map_mul, eval₂_C, RingHom.id_apply]

/-- The core of the thickened annulus is isotopic to the unit circle, run backwards and framed by
the downward normal: turn space half round about the first axis. -/
theorem exists_coreLink_isotopicB : ∃ L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
    (coreLink 1 1 0).IsotopicB L ∧ ∀ t, L.toFun 0 t = planeCircle 0 (-t) ∧
      L.framing 0 t = (2 / 3 : ℝ) • circleNormal (-t) := by
  let c : ℝ → ℝ := fun u => Real.exp (u * Real.log (2 / 3))
  let A : ℝ → EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := fun u =>
    (Knot.rotX (u * Real.pi)).trans
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (c u) (Real.exp_pos _).ne'))
  have hA {f : ℝ → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ fun p : ℝ × ℝ => A p.1 (f p.2) :=
    (show ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 by fun_prop).smul
      (Knot.contDiff_rotX_comp (by fun_prop) (hf.comp contDiff_snd))
  have hA0 (p : EuclideanSpace ℝ (Fin 3)) : A 0 p = p := by
    show c 0 • Knot.rotX (0 * Real.pi) p = p
    rw [zero_mul, Knot.rotX_zero]
    simp [c]
  have hA1 (p : EuclideanSpace ℝ (Fin 3)) : A 1 p = (2 / 3 : ℝ) • !₂[p 0, -p 1, -p 2] := by
    rw [show (2 / 3 : ℝ) = c 1 by simp [c, Real.exp_log]]
    ext i
    fin_cases i <;> simp [A, Knot.rotX_apply]
  refine ⟨(coreLink 1 1 0).mapEquiv (A 1), ⟨fun u => (coreLink 1 1 0).mapEquiv (A u),
    fun i => hA ((coreLink 1 1 0).toLink.contDiff i),
    fun i => hA ((coreLink 1 1 0).contDiff_framing i),
    Knot.FramedLink.ext' (fun _ _ => hA0 _) fun _ _ => hA0 _, rfl⟩, fun t => ⟨?_, ?_⟩⟩
  · rw [Knot.FramedLink.mapEquiv_toFun, hA1]
    ext i
    fin_cases i <;> simp [coreLink_toFun, Braid.ClosedBraid.cyl, planeCircle,
      KnotContact.ovalKnot_apply, KnotContact.ovalCurve]
    all_goals ring
  · rw [Knot.FramedLink.mapEquiv_framing, hA1]
    ext i
    fin_cases i <;> simp [coreLink_framing, vertical, circleNormal]

/-- The inclusion of the thickened annulus is a tube of its core. -/
theorem isTubularFamily_coreLink : IsTubularFamily (coreLink 1 1 0) fun _ : Fin 1 => id :=
  ⟨isEmbeddingFamily_id_univ, fun i t => ⟨by simp [coreLink_toFun], 1, 0, one_pos, by
    simp [coreLink_framing]⟩⟩

/-- **The values in space of closed braids along the circle**, run backwards and framed by the
downward normal. -/
theorem exists_circleTube : ∃ (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (E : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hE : IsTubularFamily L E),
    (∀ t, L.toFun 0 t = planeCircle 0 (-t) ∧ ∃ r c : ℝ, 0 < r ∧
      L.framing 0 t = r • circleNormal (-t) + c • deriv (planeCircle 0) (-t)) ∧
    ∀ (k : ℕ) (M : ℤ), ∃ H : Braid.BraidGroup k → ℚ⟦X⟧,
      (∀ β, ClosedSkein.pushMap hE.isEmbeddingFamily 1 (rootVar ^ M)⁻¹ (↑rootVar - ↑rootVar⁻¹)
        (fun _ => Annulus.braidClosure 1 (rootVar ^ M)⁻¹ _ β) =
          (HahnSeries.ofPowerSeries ℤ _ ((H β).map LaurentPolynomial.C) : Scalars) •
            ClosedSkein.mk 1 (rootVar ^ M)⁻¹ _ (ClosedLink.empty Set.univ)) ∧
      ∀ χ, IsBraidCharacter k χ → ∀ β, ((H β : ℚ⟦X⟧) : ℚ⸨X⸩) =
        ∑ μ ∈ YoungDiagram.ofCard k, ((χ β μ : ℚ⟦X⟧) : ℚ⸨X⸩) * unknotValue M μ := by
  obtain ⟨L, hL, hLt⟩ := exists_coreLink_isotopicB
  obtain ⟨E, hE⟩ := exists_isTubularFamily L
  refine ⟨L, E, hE, fun t => ⟨(hLt t).1, 2 / 3, 0, by norm_num, by
    rw [(hLt t).2, zero_smul, add_zero]⟩, fun k M => ?_⟩
  let f := HahnSeries.ofPowerSeries ℤ ℚ
  have hs (m : ℤ) : ((halfPower ℚ ^ m : ℚ⸨X⸩ˣ) : ℚ⸨X⸩) =
      f ((halfPowerSeries ℚ ^ m : ℚ⟦X⟧ˣ)) := by
    rw [show halfPower ℚ = Units.map f.toMonoidHom (halfPowerSeries ℚ) from rfl, ← map_zpow]
    rfl
  have hz : IsUnit ((halfPower ℚ : ℚ⸨X⸩) - (((halfPower ℚ)⁻¹ : ℚ⸨X⸩ˣ) : ℚ⸨X⸩)) := by
    rw [halfPower_sub_inv]
    exact isUnit_iff_ne_zero.2 (HahnSeries.single_ne_zero one_ne_zero)
  choose D hD using fun β : Braid.BraidGroup k =>
    Quot.exists_rep (AnnulusLoop.braidClass mem_interior_univ β)
  have hp (β : Braid.BraidGroup k) : ∃ p : ℚ⟦X⟧, ClosedSkein.mk 1 (halfPower ℚ ^ M)⁻¹
      ((halfPower ℚ : ℚ⸨X⸩) - (((halfPower ℚ)⁻¹ : ℚ⸨X⸩ˣ) : ℚ⸨X⸩)) (D β) =
        (p : ℚ⸨X⸩) • ClosedSkein.mk 1 (halfPower ℚ ^ M)⁻¹ _ (ClosedLink.empty Set.univ) := by
    obtain ⟨_, ⟨p, rfl⟩, hc⟩ := exists_mem_mk_eq_smul_empty (x := 1) (v := (halfPower ℚ ^ M)⁻¹)
      (S := f.range) (δ := f (QuantumGroup.qInt (halfPowerSeries ℚ) M)) (by simp) (by simp)
      ⟨_, by rw [← zpow_neg, hs]⟩ ⟨_, by rw [inv_inv, hs]⟩
      ⟨PowerSeries.X, by rw [halfPower_sub_inv, HahnSeries.ofPowerSeries_X]⟩ ⟨_, rfl⟩ hz (by
        rw [inv_inv, ← zpow_neg, hs, hs, ← map_sub, ← QuantumGroup.sub_inv_mul_qInt, map_mul,
          halfPowerSeries_sub_inv, HahnSeries.ofPowerSeries_X, halfPower_sub_inv]) (D β)
    exact ⟨p, hc⟩
  choose H hH using hp
  refine ⟨H, fun β => ?_, fun χ hχ β => ?_⟩
  · let ι := QuasiRFactorisation.hahnMapRingHom (LaurentPolynomial.C (R := ℚ))
    have hι : Units.map (ι : ℚ⸨X⸩ →* Scalars) (halfPower ℚ) = rootVar :=
      Units.ext ((hahnMapRingHom_ofPowerSeries _ _).trans (congrArg _ (map_halfPowerSeries _)))
    have hv : Units.map (ι : ℚ⸨X⸩ →* Scalars) (halfPower ℚ ^ M)⁻¹ = (rootVar ^ M)⁻¹ := by
      rw [map_inv, map_zpow, hι]
    have hpm : ParamMap ι 1 (halfPower ℚ ^ M)⁻¹
        ((halfPower ℚ : ℚ⸨X⸩) - (((halfPower ℚ)⁻¹ : ℚ⸨X⸩ˣ) : ℚ⸨X⸩)) 1 (rootVar ^ M)⁻¹
        (↑rootVar - ↑rootVar⁻¹) := ⟨by simp, congrArg Units.val hv, by
      rw [map_sub, ← hι, ← map_inv]
      rfl⟩
    have h := congrArg (ClosedSkein.map hpm) (hH β)
    rw [ClosedSkein.map_mk, LinearMap.map_smulₛₗ, ClosedSkein.map_mk,
      hahnMapRingHom_ofPowerSeries] at h
    rw [← isTubularFamily_coreLink.pushMap_eq_of_isotopicB hE hL,
      pushMap_eq_proj_of_id mem_interior_univ, ← hD β]
    exact h
  · have h := congrArg (planeValue 1 _ hz) (hH β)
    rw [map_smul, planeValue_empty, planeValue_mk, planeInvariant_eq_sum
      (s := halfPower ℚ) HahnSeries.ofPowerSeries_injective rfl hz (by simp) hχ β (hD β),
      smul_eq_mul, mul_one] at h
    exact h.symm

end BareCurves
