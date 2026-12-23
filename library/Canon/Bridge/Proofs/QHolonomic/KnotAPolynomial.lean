/-
A-polynomials of knots in the two parts of the library.
-/
import Canon.Bridge.Proofs.CharacterVariety.APolynomial
import Canon.Bridge.Proofs.Knot.SeifertFramed
import Canon.Lemmas.APolynomial.Knot
import Canon.Other.Proofs.CharacterVariety.KnotAPolynomial
import Canon.Other.Proofs.Lemmas.CharacterVariety.APolynomial.Isotopy
import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.PreferredFraming
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Homotopy

/-!
# A-polynomials of knots in the two parts of the library

`Knot.IsAPolynomial` uses the peripheral pair of a zero-framed tube of a parametrised knot, and
`Canon.CharacterVariety.IsKnotAPolynomial` an arbitrary tame Seifert-framed tube about the image.
The exterior of such a tube is carried onto that of any zero-framed tube with the two boundary
coordinates kept or both inverted, so the eigenvalue pairs agree and the two A-polynomials differ
by a constant.

## Main results

* `Canon.CharacterVariety.eigenvalueSet_inv_inv`: inverting two commuting elements keeps the pairs
  of eigenvalues.
* `Knot.Tube.exists_mulEquiv_solidTorus`: the classes of a tube and of its solid torus agree.
* `Knot.IsPeripheralPair.eigenvalueSet_eq_of_tube`: any tame Seifert-framed tube has the same
  eigenvalue pairs.
* `Knot.IsAPolynomial.exists_C_mul_toIterated_eq`: the two A-polynomials differ by a constant.
-/

noncomputable section

open scoped Manifold Polynomial
open Metric

namespace Canon.CharacterVariety

variable {G : Type*} [Group G] {μ lam : G}

/-- A pair of eigenvalues of two commuting elements is one of the inverse elements too. -/
theorem mem_eigenvalueSet_inv_inv (hc : Commute μ lam) {x : ℂ × ℂ}
    (hx : x ∈ eigenvalueSet μ lam) : x ∈ eigenvalueSet μ⁻¹ lam⁻¹ := by
  obtain ⟨ρ, ha, hb, hl, hm⟩ := (APolynomial.mem_eigenvalueSet_iff_other lam μ x).1 hx
  have hcomm : (ρ lam).1 * (ρ μ).1 = (ρ μ).1 * (ρ lam).1 :=
    congrArg Subtype.val (hc.symm.map ρ).eq
  replace hcomm := congrFun (congrFun hcomm 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hcomm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hl hm
  -- the second eigenvector of the two triangular matrices
  suffices ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ ρ lam 0 1 * w 1 = (ρ lam 1 1 - ρ lam 0 0) * w 0 ∧
      ρ μ 0 1 * w 1 = (ρ μ 1 1 - ρ μ 0 0) * w 0 by
    obtain ⟨w, hw, h₁, h₂⟩ := this
    refine ⟨ρ, w, hw, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [map_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, ha, hb, ← hl, ← hm]
    · linear_combination -h₁
    · linear_combination -h₂
  by_cases h₁ : ![ρ lam 0 1, ρ lam 1 1 - ρ lam 0 0] = 0
  · by_cases h₂ : ![ρ μ 0 1, ρ μ 1 1 - ρ μ 0 0] = 0
    · simp only [Matrix.cons_eq_zero_iff] at h₁ h₂
      exact ⟨![1, 0], by simp, by simp [h₁.2.1], by simp [h₂.2.1]⟩
    · exact ⟨_, h₂, by simp; linear_combination hcomm, by simp; ring⟩
  · exact ⟨_, h₁, by simp; ring, by simp; linear_combination -hcomm⟩

/-- Inverting two commuting elements does not change the pairs of eigenvalues. -/
theorem eigenvalueSet_inv_inv (hc : Commute μ lam) :
    eigenvalueSet μ⁻¹ lam⁻¹ = eigenvalueSet μ lam :=
  Set.ext fun _ => ⟨fun h => by simpa using mem_eigenvalueSet_inv_inv hc.inv_inv h,
    mem_eigenvalueSet_inv_inv hc⟩

/-- An isomorphism of groups keeps the pairs of eigenvalues of a pair and of its image under a
sign. -/
theorem eigenvalueSet_eq_of_mulEquiv {H : Type*} [Group H] (e : G ≃* H) {μ' lam' : H} {s : ℤ}
    (hs : s = 1 ∨ s = -1) (hc : Commute μ' lam') (hμ : e μ = μ' ^ s) (hl : e lam = lam' ^ s) :
    eigenvalueSet μ lam = eigenvalueSet μ' lam' := by
  rw [← eigenvalueSet_mulEquiv e, hμ, hl]
  rcases hs with rfl | rfl
  · simp
  · simpa using eigenvalueSet_inv_inv hc

end Canon.CharacterVariety

namespace Canon.IsTube

/-- The induced map of fundamental groups at the image of the base point. -/
theorem map_eq_mapOfEq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (x : X) (g : FundamentalGroup X x) :
    FundamentalGroup.map f x g = FundamentalGroup.mapOfEq f rfl g :=
  ((FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm

variable {τ σ : SolidTorus → SphereThree}

/-- The meridian class is the image of the class of the first circle of the torus. -/
theorem mapOfEq_torusBaseClass_one_zero (hτ : IsTube τ) :
    FundamentalGroup.mapOfEq hτ.torusToCompl rfl (torusBaseClass 1 0) = hτ.meridianClass :=
  mapOfEq_torusBaseClass hτ.torusToCompl hτ.meridianLoop 1 0
    (fun z => by simp [IsTube.meridianLoop, torusCurve]) rfl

/-- The longitude class is the image of the class of the second circle of the torus. -/
theorem mapOfEq_torusBaseClass_zero_one (hτ : IsTube τ) :
    FundamentalGroup.mapOfEq hτ.torusToCompl rfl (torusBaseClass 0 1) = hτ.longitudeClass :=
  mapOfEq_torusBaseClass hτ.torusToCompl hτ.longitudeLoop 0 1
    (fun z => by simp [IsTube.longitudeLoop, torusCurve]) rfl

/-- The meridian and the longitude of a tube commute. -/
theorem commute_meridianClass_longitudeClass (hτ : IsTube τ) :
    Commute hτ.meridianClass hτ.longitudeClass := by
  rw [← hτ.mapOfEq_torusBaseClass_one_zero, ← hτ.mapOfEq_torusBaseClass_zero_one]
  refine Commute.map ?_ (FundamentalGroup.mapOfEq hτ.torusToCompl rfl)
  rw [Commute, SemiconjBy, torusBaseClass_mul, torusBaseClass_mul]
  simp

/-- A homeomorphism of exteriors that keeps or inverts both boundary coordinates gives an
isomorphism of the groups that keeps or inverts meridian and longitude. -/
theorem exists_mulEquiv_of_exteriorHomeomorph (hτ : IsTube τ) (hσ : IsTube σ) {s : ℤ}
    (e : knotExterior τ ≃ₜ knotExterior σ)
    (he : ∀ p : Torus, e (hτ.isTubeFamily.boundaryTorus () p) =
      hσ.isTubeFamily.boundaryTorus () (p.1 ^ s, p.2 ^ s)) :
    ∃ φ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl 1) ≃*
        FundamentalGroup ↥(tubeCore σ)ᶜ (hσ.torusToCompl 1),
      φ hτ.meridianClass = hσ.meridianClass ^ s ∧ φ hτ.longitudeClass = hσ.longitudeClass ^ s := by
  let bτ : C(Torus, ↥(knotExterior τ)) :=
    ⟨hτ.isTubeFamily.boundaryTorus (), hτ.continuous_boundaryTorus⟩
  let bσ : C(Torus, ↥(knotExterior σ)) :=
    ⟨hσ.isTubeFamily.boundaryTorus (), hσ.continuous_boundaryTorus⟩
  have heb : ((e : C(knotExterior τ, knotExterior σ)).comp bτ) =
      bσ.comp (torusMatrixMap s 0 0 s) := by
    refine ContinuousMap.ext fun p => (he p).trans ?_
    simp [bσ, torusMatrixMap, torusCharacter]
  have hb : e (bτ 1) = bσ 1 := by
    have := congrArg (fun f : C(Torus, ↥(knotExterior σ)) => f 1) heb
    simpa [torusMatrixMap_one] using this
  obtain ⟨φ₀, hφ₀⟩ := exists_mulEquiv_mapOfEq e hb
  let iτ : FundamentalGroup ↥(knotExterior τ) (bτ 1) ≃*
      FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl 1) :=
    MulEquiv.ofBijective (FundamentalGroup.map (knotExteriorToCompl τ) (bτ 1))
      (hτ.bijective_map_knotExteriorToCompl _)
  let iσ : FundamentalGroup ↥(knotExterior σ) (bσ 1) ≃*
      FundamentalGroup ↥(tubeCore σ)ᶜ (hσ.torusToCompl 1) :=
    MulEquiv.ofBijective (FundamentalGroup.map (knotExteriorToCompl σ) (bσ 1))
      (hσ.bijective_map_knotExteriorToCompl _)
  have hcomp : ∀ a b : ℤ, (iτ.symm.trans (φ₀.trans iσ))
      (FundamentalGroup.mapOfEq hτ.torusToCompl rfl (torusBaseClass a b)) =
      (FundamentalGroup.mapOfEq hσ.torusToCompl rfl (torusBaseClass a b)) ^ s := by
    intro a b
    have h1 : iτ (FundamentalGroup.mapOfEq bτ rfl (torusBaseClass a b)) =
        FundamentalGroup.mapOfEq hτ.torusToCompl rfl (torusBaseClass a b) := by
      exact (map_eq_mapOfEq (knotExteriorToCompl τ) _ _).trans
        (mapOfEq_comp (knotExteriorToCompl τ) bτ rfl rfl rfl _)
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply, ← h1, MulEquiv.symm_apply_apply, hφ₀,
      mapOfEq_comp _ _ rfl hb (by simpa using hb), mapOfEq_congr heb _ (by simp [torusMatrixMap_one]),
      ← mapOfEq_comp bσ (torusMatrixMap s 0 0 s) (torusMatrixMap_one ..) rfl,
      mapOfEq_torusMatrixMap, zero_mul, zero_mul, zero_add, add_zero, ← torusBaseClass_zpow,
      map_zpow, map_zpow]
    congr 1
    exact (map_eq_mapOfEq (knotExteriorToCompl σ) _ _).trans
      (mapOfEq_comp (knotExteriorToCompl σ) bσ rfl rfl rfl _)
  refine ⟨iτ.symm.trans (φ₀.trans iσ), ?_, ?_⟩
  · rw [← hτ.mapOfEq_torusBaseClass_one_zero, hcomp, hσ.mapOfEq_torusBaseClass_one_zero]
  · rw [← hτ.mapOfEq_torusBaseClass_zero_one, hcomp, hσ.mapOfEq_torusBaseClass_zero_one]

end Canon.IsTube

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The group of the complement of the core of the solid torus of a tube is the group of the knot,
meridian to meridian and longitude to parallel. -/
theorem Tube.exists_mulEquiv_solidTorus (T : Tube K) :
    ∃ φ : FundamentalGroup ↥(Canon.tubeCore T.solidTorus)ᶜ
          (T.isTube_solidTorus.torusToCompl 1) ≃* FundamentalGroup K.complement (T.basePoint 0),
      φ T.isTube_solidTorus.meridianClass = T.meridianClass 0 ∧
        φ T.isTube_solidTorus.longitudeClass = T.parallelClass 0 := by
  let c : ↥(Canon.tubeCore T.solidTorus)ᶜ ≃ₜ K.complement :=
    Homeomorph.setCongr (by rw [T.tubeCore_solidTorus]; rfl)
  have hval : ∀ (z w : Circle), ((c (T.isTube_solidTorus.torusToCompl (z, w))) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T 0 (Complex.arg (z : ℂ), (w : ℂ)) :=
    fun z w => T.solidTorus_boundaryMap (z, w)
  have hb : c (T.isTube_solidTorus.torusToCompl 1) = T.basePoint 0 :=
    Subtype.ext ((hval 1 1).trans (by simp [Tube.basePoint]))
  obtain ⟨φ, hφ⟩ := Canon.exists_mulEquiv_mapOfEq c hb
  refine ⟨φ, ?_, ?_⟩
  · rw [hφ, Canon.IsTube.meridianClass, Canon.curveClass, Tube.meridianClass]
    refine (FundamentalGroup.mapOfEq_apply _ _ _).trans ?_
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => Subtype.ext ?_))
    refine (hval 1 (Circle.exp (2 * Real.pi * u))).trans ?_
    simp [Tube.torusLoop, Circle.coe_exp]
  · rw [hφ, Canon.IsTube.longitudeClass, Canon.curveClass, Tube.parallelClass]
    refine (FundamentalGroup.mapOfEq_apply _ _ _).trans ?_
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => Subtype.ext ?_))
    refine (hval (Circle.exp (2 * Real.pi * u)) 1).trans ?_
    rw [Circle.coe_one, T.apply_arg_exp]
    simp [Tube.torusLoop]

/-- Every tame Seifert-framed tube about the image of a knot has the eigenvalue pairs of every
peripheral pair of the knot. -/
theorem IsPeripheralPair.eigenvalueSet_eq_of_tube {x : K.complement}
    {μ ℓ : FundamentalGroup K.complement x} (hp : IsPeripheralPair K μ ℓ)
    {τ : Canon.SolidTorus → Canon.SphereThree} (hτ : Canon.IsTube τ)
    (ho : Canon.IsOrientationPreservingTube τ) (hS : Canon.IsSeifertFramed τ)
    (hK : Canon.tubeCore τ = K.carrier) :
    Canon.CharacterVariety.eigenvalueSet hτ.meridianClass hτ.longitudeClass =
      Canon.CharacterVariety.eigenvalueSet μ ℓ := by
  obtain ⟨T, h0, hT, γ, hμ, hℓ⟩ := hp
  obtain ⟨s, e, hs, he⟩ := T.exists_exteriorHomeomorph_of_preferred h0 hT hτ ho hS hK
  obtain ⟨φ, hφμ, hφℓ⟩ := hτ.exists_mulEquiv_of_exteriorHomeomorph T.isTube_solidTorus (s := s)
    (e.trans (Homeomorph.setCongr T.knotExterior_solidTorus.symm))
    fun p => Subtype.ext ((he p).trans (T.solidTorus_boundaryMap (p.1 ^ s, p.2 ^ s)).symm)
  refine (Canon.CharacterVariety.eigenvalueSet_eq_of_mulEquiv φ hs
    T.isTube_solidTorus.commute_meridianClass_longitudeClass hφμ hφℓ).trans ?_
  obtain ⟨ψ, hψμ, hψℓ⟩ := T.exists_mulEquiv_solidTorus
  refine Canon.CharacterVariety.eigenvalueSet_eq_of_mulEquiv
    (ψ.trans (FundamentalGroup.fundamentalGroupMulEquivOfPath γ)) (s := 1) (Or.inl rfl) ?_
    (by simp [hψμ, hμ]) (by simp [hψℓ, hℓ])
  rw [← hμ, ← hℓ, ← hψμ, ← hψℓ]
  exact (T.isTube_solidTorus.commute_meridianClass_longitudeClass.map _).map _

end Knot

open APolynomial MvPolynomial in
/-- An A-polynomial of a pair and one of the other part of the library differ by a constant factor. -/
theorem IsAPolynomial.exists_C_mul_toIterated_eq {G : Type*} [Group G] {ℓ μ : G}
    {A : MvPolynomial (Fin 2) ℤ} (hA : IsAPolynomial G ℓ μ A) {B : ℂ[X][X]}
    (hB : Canon.CharacterVariety.IsAPolynomialOf μ ℓ B) :
    ∃ c : ℂ, c ≠ 0 ∧
      toIterated (map (Int.castRingHom ℂ) A) = Polynomial.C (Polynomial.C c) * B := by
  set f := map (Int.castRingHom ℂ) A with hf
  have hzero : zeroLocus ℂ (Ideal.span {f}) = purePart ℂ 1 (eigenvalueSet G ℓ μ) :=
    hA.2.2.trans (purePart_zeroLocus_vanishingIdeal 1 _)
  have hBzero : zeroLocus ℂ (Ideal.span {toIterated.symm B}) =
      purePart ℂ 1 (eigenvalueSet G ℓ μ) := by
    ext x
    have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
    rw [zeroLocus_span, hx, ← mem_curvePart_iff_mem_purePart (x 0, x 1),
      hB.curvePart_eigenvalueSet]
    simp only [Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq]
    rw [← evalEval_toIterated, RingEquiv.apply_symm_apply]
  obtain ⟨c, hc, hfc⟩ := PlaneLocus.exists_C_mul_eq_of_zeroLocus_eq
    (PlaneLocus.squarefree_ringEquiv toIterated.symm hB.1) hA.2.1 (hBzero.trans hzero.symm)
  refine ⟨c, hc, ?_⟩
  rw [show f = C c * toIterated.symm B from hfc, map_mul, RingEquiv.apply_symm_apply]
  simp [toIterated]

open APolynomial in
/-- An A-polynomial of a knot of the sphere and one of its image in the other part of the library differ by
a constant factor. -/
theorem Knot.IsAPolynomial.exists_C_mul_toIterated_eq
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {A : MvPolynomial (Fin 2) ℤ} (hA : Knot.IsAPolynomial K A) {B : ℂ[X][X]}
    (hB : Canon.CharacterVariety.IsKnotAPolynomial K.carrier B) :
    ∃ c : ℂ, c ≠ 0 ∧
      toIterated (MvPolynomial.map (Int.castRingHom ℂ) A) =
        Polynomial.C (Polynomial.C c) * B := by
  obtain ⟨x, μ, ℓ, hp, hA⟩ := hA
  obtain ⟨τ, hτ, ho, hS, hK, hB⟩ := hB
  refine _root_.IsAPolynomial.exists_C_mul_toIterated_eq hA ?_
  unfold Canon.CharacterVariety.IsAPolynomialOf at hB ⊢
  rwa [← hp.eigenvalueSet_eq_of_tube hτ ho hS hK]

end
