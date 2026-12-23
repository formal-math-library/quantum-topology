import Canon.Casson.Walker
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.Knot.ChainLinkKlein
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.Manifold3.SurgeryKnotGroup
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# A knot whose rational longitude has order two

Let `M` be the surgery on the two outer circles of the chain of three circles with framing `2` on
each, that is `L(2, 1) # L(2, 1)`, and let `K` be the image of the middle circle with its framing
`1`.  The group of `K` is that of the Klein bottle, `⟨a, b | a² = b²⟩`.  So the parallel has order
two in the homology of the exterior, the Alexander polynomial is `1 + t` and `Γ = 1/4`, and
Walker's formula is used with `δ = 2`.

## Main results

* `Casson.IsWalkerInvariant.exists_kleinBottle_knot`: the knot and its group.
* `Casson.IsWalkerInvariant.exists_isLongitude_two`: `δ = 2` and `Γ = 1/4`.
-/

noncomputable section

open scoped Manifold ContDiff
open FundamentalGroup SemidirectProduct Alexander.KleinBottle
open Knot.ChainLink (middleLast kleinTube)

namespace Manifold3

/-- A surgery on a knot with the group of the Klein bottle is a rational homology sphere when
the slope has non-zero degree. -/
theorem IsOrientedDehnSurgery.isRationalHomologySphere_of_kleinBottle
    {M N : BordismB.ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) M.carrier 1} {T : Knot.Tube K}
    [PathConnectedSpace K.complement] {p q : ℤ}
    (hs : IsOrientedDehnSurgery M.orientation T (fun _ => p) (fun _ => q) N.orientation)
    (ψ : FundamentalGroup K.complement (T.basePoint 0) ≃* Gp)
    (h : rightHom (ψ (T.meridianClass 0 ^ p * T.parallelClass 0 ^ q)) ≠ 1) :
    IsRationalHomologySphere (𝓡 3) N.carrier := by
  obtain ⟨z, ⟨E⟩⟩ := hs.exists_mulEquiv_quotient_normalClosure (T.torusLoop 0 p q) fun _ => rfl
  have : ConnectedSpace N.carrier := by
    obtain ⟨_, -, e, h, r, s, he, -, -, hhs, -, hcov, -, hglue⟩ := hs
    exact SurgeryData.connectedSpace he.continuous (hhs 0).continuous hcov hglue
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) N.carrier
  let f : Gp →* Abelianization (FundamentalGroup N.carrier z) :=
    Abelianization.of.comp (E.symm.toMonoidHom.comp
      ((QuotientGroup.mk' _).comp ψ.symm.toMonoidHom))
  have hf : Function.Surjective f :=
    (QuotientGroup.mk'_surjective _).comp
      (E.symm.surjective.comp ((QuotientGroup.mk'_surjective _).comp ψ.symm.surjective))
  have hfg : f (ψ (T.meridianClass 0 ^ p * T.parallelClass 0 ^ q)) = 1 := by
    have e : T.meridianClass 0 ^ p * T.parallelClass 0 ^ q =
        fromPath (Path.Homotopic.Quotient.mk (T.torusLoop 0 p q)) :=
      (T.fromPath_torusLoop 0 p q).symm
    have h1 : QuotientGroup.mk' (Subgroup.normalClosure
        {fromPath (Path.Homotopic.Quotient.mk (T.torusLoop 0 p q))})
        (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop 0 p q))) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
    simp only [f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, e]
    rw [h1, map_one, map_one]
  have := finite_of_surjective f hf h hfg
  have : Finite (Additive (Abelianization (FundamentalGroup N.carrier z))) :=
    Finite.of_equiv _ Additive.ofMul
  exact ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
    Finite.of_equiv _ (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      ULift.moduleEquiv z).toEquiv⟩

end Manifold3

namespace Casson.IsWalkerInvariant

/-- **A knot with the group of the Klein bottle** in an oriented closed manifold, with a tube
whose meridian has degree `-2` and whose parallel has degree `0` and odd parity. -/
theorem exists_kleinBottle_knot :
    ∃ (M : BordismB.ClosedOrientedManifold 3) (K : Knot.Link (𝓡 3) M.carrier 1) (T : Knot.Tube K)
      (_ : PathConnectedSpace K.complement)
      (ψ : FundamentalGroup K.complement (T.basePoint 0) ≃* Gp),
      T.PreservesOrientation M.orientation ∧
      rightHom (ψ (T.meridianClass 0)) = Multiplicative.ofAdd (-2) ∧
      rightHom (ψ (T.parallelClass 0)) = 1 ∧
      parity (ψ (T.parallelClass 0)) = Multiplicative.ofAdd 1 := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hT' : kleinTube.PreservesOrientation (Manifold.sphereOrientation 3) := fun i =>
    Knot.Tube.twist_preserves _ (Knot.ChainLink.preservesOrientation_middleLastTube i)
  obtain ⟨M, hs⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      orientation := Manifold.sphereOrientation 3 }
    (kleinTube.sublink (Fin.castSuccEmb : Fin 2 ↪ Fin 3)) (fun i => hT' i.castSucc)
    (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_one_right
  obtain ⟨g, hg⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hs
  let e₁ : Fin 1 ↪ Fin 3 := ⟨fun _ => Fin.last 2, fun a b _ => Subsingleton.elim a b⟩
  obtain ⟨K, T, hTg⟩ := hg.exists_tube (kleinTube.sublink e₁) fun _ x =>
    Manifold3.tube_last_mem_complement_init kleinTube x
  have hTo : T.PreservesOrientation M.orientation := fun i x => by
    have hx := Manifold3.tube_last_mem_complement_init kleinTube x
    obtain ⟨h1, h2⟩ := hg.contMDiffAt_preservesAt hx
    rw [show (T i : ℝ × ℂ → M.carrier) = g ∘ kleinTube (Fin.last 2) from funext (hTg i)]
    exact h2.comp (hT' _ x) (h1.mdifferentiableAt (by simp))
      ((kleinTube.contMDiff_self _ x).mdifferentiableAt (by simp))
  obtain ⟨F, hF, hFg⟩ := hg.exists_map_complement (T := kleinTube) (U := T) (fun _ _ => rfl)
    (hTg 0)
  set b := kleinTube.basePoint (Fin.last 2) with hb
  have hFb : F b = T.basePoint 0 := by
    refine Subtype.ext ((hF b).trans ?_)
    show g (kleinTube (Fin.last 2) _) = T 0 _
    rw [hTg]
    rfl
  have : PathConnectedSpace middleLast.complement := isPathConnected_iff_pathConnectedSpace.1
    (Manifold3.isPathConnected_complement_of_tube kleinTube)
  have : PathConnectedSpace M.carrier := hs.pathConnectedSpace
  have hK : PathConnectedSpace K.complement := by
    refine isPathConnected_iff_pathConnectedSpace.1 ?_
    rw [Knot.Tube.coe_complement_eq_compl_range K]
    exact T.isPathConnected_compl_range 0
  let ρ := (fundamentalGroupMulEquivOfPath ((Path.refl _).cast rfl hFb.symm :
    Path (F b) (T.basePoint 0))).toMonoidHom.comp (FundamentalGroup.map F b)
  have hρ : Function.Surjective ρ :=
    (fundamentalGroupMulEquivOfPath _).surjective.comp (hFg b).1
  have hloop : ∀ a c : ℤ, ρ (fromPath (Path.Homotopic.Quotient.mk
      (kleinTube.torusLoop (Fin.last 2) a c))) =
        fromPath (Path.Homotopic.Quotient.mk (T.torusLoop 0 a c)) := by
    intro a c
    have key : ∀ (y : K.complement) (e : F b = y) (P : Path y y),
        (∀ s, (P s : M.carrier) = F (kleinTube.torusLoop (Fin.last 2) a c s)) →
        fundamentalGroupMulEquivOfPath ((Path.refl _).cast rfl e.symm)
            (FundamentalGroup.map F b
              (fromPath (Path.Homotopic.Quotient.mk (kleinTube.torusLoop (Fin.last 2) a c)))) =
          fromPath (Path.Homotopic.Quotient.mk P) := by
      rintro _ rfl P hP
      rw [show (Path.refl (F b)).cast rfl rfl = Path.refl (F b) from rfl,
        fundamentalGroupMulEquivOfPath_refl,
        show P = (kleinTube.torusLoop (Fin.last 2) a c).map F.continuous from
          Path.ext (funext fun s => Subtype.ext (hP s))]
      rfl
    refine key _ hFb _ fun s => ?_
    rw [hF]
    show T 0 _ = g (kleinTube (Fin.last 2) _)
    rw [hTg]
    rfl
  let Q : ∀ i : Fin 2, Path (kleinTube.basePoint i.castSucc) b :=
    fun _ => PathConnectedSpace.somePath _ _
  obtain ⟨H, hH, hker, hμ, hl, hpar⟩ := Knot.ChainLink.exists_monoidHom_kleinBottle Q
  have hρker : ρ.ker = H.ker := by
    rw [hker, ← (hFg b).2 Q]
    ext c
    simp [ρ, MonoidHom.mem_ker]
  let ψ : FundamentalGroup K.complement (T.basePoint 0) ≃* Gp :=
    (QuotientGroup.quotientKerEquivOfSurjective ρ hρ).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hρker).trans
        (QuotientGroup.quotientKerEquivOfSurjective H hH))
  have hψ : ∀ c, ψ (ρ c) = H c := fun c => by
    simp only [ψ, MulEquiv.trans_apply]
    rw [show (QuotientGroup.quotientKerEquivOfSurjective ρ hρ).symm (ρ c) = QuotientGroup.mk c from
      (MulEquiv.symm_apply_eq _).2 rfl]
    rfl
  refine ⟨M, K, T, hK, ψ, hTo, ?_, ?_, ?_⟩
  · rw [show T.meridianClass 0 = ρ (kleinTube.meridianClass (Fin.last 2)) from (hloop 1 0).symm, hψ]
    exact hμ
  · rw [show T.parallelClass 0 = ρ (kleinTube.parallelClass (Fin.last 2)) from (hloop 0 1).symm, hψ]
    exact hl
  · rw [show T.parallelClass 0 = ρ (kleinTube.parallelClass (Fin.last 2)) from (hloop 0 1).symm, hψ]
    exact hpar

/-- The number `Γ` of `1 + t` is `1/4`. -/
theorem gamma_one_add_T : gamma (1 + LaurentPolynomial.T 1) = 1 / 4 := by
  have h : ∀ f : ℤ → ℤ → ℚ, (∀ a, f a 0 = 0) → (∀ a b c, f a (b + c) = f a b + f a c) →
      (1 + LaurentPolynomial.T 1 : LaurentPolynomial ℤ).coeff.sum f = f 0 1 + f 1 1 := by
    intro f h0 hadd
    rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T, LaurentPolynomial.T,
      AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' h0 hadd, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (h0 0),
      Finsupp.sum_single_index (h0 1)]
  rw [gamma, h _ (fun _ => by simp) fun _ _ _ => by push_cast; ring,
    h _ (fun _ => by simp) fun _ _ _ => by push_cast; ring,
    h _ (fun _ => by simp) fun _ _ _ => by push_cast; ring]
  norm_num

/-- **A knot with `δ = 2`**: in a rational homology sphere there are a knot and an oriented tube
whose parallel has order two in the homology of the exterior, and `Γ = 1/4` for its Alexander
module; every slope other than the parallel gives a rational homology sphere. -/
theorem exists_isLongitude_two :
    ∃ (M : BordismB.ClosedOrientedManifold 3) (K : Knot.Link (𝓡 3) M.carrier 1) (T : Knot.Tube K),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier ∧ T.PreservesOrientation M.orientation ∧
      IsLongitude (torusClass T) (1, 0) (0, 1) 2 ∧
      (∀ (N : BordismB.ClosedOrientedManifold 3) (p q : ℤ), p ≠ 0 →
        Manifold3.IsOrientedDehnSurgery M.orientation T (fun _ => p) (fun _ => q) N.orientation →
        Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier) ∧
      ∃ (φ : FundamentalGroup K.complement (T.basePoint 0) →* Multiplicative ℤ)
        (hφ : Function.Surjective φ) (Δ : AddMonoidAlgebra ℤ ℤ),
        Module.IsOrderB (AddMonoidAlgebra ℤ ℤ) (Alexander.Module φ hφ) Δ ∧ gamma Δ = 1 / 4 := by
  obtain ⟨M, K, T, hK, ψ, hTo, hμ, hl, hpar⟩ := exists_kleinBottle_knot
  have hdeg : ∀ p q : ℤ, p ≠ 0 →
      rightHom (ψ (T.meridianClass 0 ^ p * T.parallelClass 0 ^ q)) ≠ 1 := fun p q hp h => by
    rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow, hμ, hl, one_zpow, mul_one,
      ← ofAdd_zsmul] at h
    simp at h
    omega
  have hlong : IsLongitude (torusClass T) (1, 0) (0, 1) 2 := by
    refine ⟨by simp [bracket], two_pos, addOrderOf_eq_prime ?_ ?_⟩
    · let f := Abelianization.of.comp ψ.symm.toMonoidHom
      have h := map_sq_eq_one f hl
      simp only [f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at h
      simpa [torusClass] using congrArg Additive.ofMul h
    · intro h
      have h' : Abelianization.of (T.parallelClass 0) = 1 := by
        simpa [torusClass] using h
      have := congrArg (Abelianization.lift (parity.comp ψ.toMonoidHom)) h'
      rw [Abelianization.lift_apply_of, map_one, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        hpar] at this
      exact absurd this (by decide)
  refine ⟨M, K, T,
    (Manifold3.isOrientedDehnSurgery_one_zero M.orientation T hTo)
      |>.isRationalHomologySphere_of_kleinBottle ψ (hdeg 1 0 one_ne_zero), hTo, hlong,
    fun N p q hp hs => hs.isRationalHomologySphere_of_kleinBottle ψ (hdeg p q hp),
    rightHom.comp ψ.toMonoidHom, rightHom_surjective.comp ψ.surjective, _,
    (Alexander.isOrder_congr _ _ _ rightHom_surjective ψ rfl _).2 isOrder_module, gamma_one_add_T⟩

end Casson.IsWalkerInvariant
