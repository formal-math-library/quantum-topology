/-
Khovanov's chains over the integers among those over the Gaussian integers.
-/
import Canon.Bridge.Proofs.LevineZemke.HeightParts
import Canon.Bridge.Proofs.LevineZemke.LinearDots

/-!
# Integral chains and Gaussian chains

The differential and the dots have integral coefficients, so a Gaussian chain is two integral ones
on which they act apart.  Hence dots that are injective on rational homology in a bidegree are so on
Gaussian cycles, up to torsion.

## Main definitions

* `ClarkMorrisonWalker.gaussianChain`, `ClarkMorrisonWalker.realChain`.

## Main results

* `Canon.LinkHomology.exists_smul_mem_range_of_pointDots`: from rational injectivity of the dots
  to Gaussian cycles.
-/

noncomputable section

open Canon.LinkHomology (khovanovDifferential componentAction signedDot componentPoint)

namespace ClarkMorrisonWalker

/-- An integral chain as a Gaussian one. -/
def gaussianChain (D : Canon.LinkDiagram) :
    Canon.LinkHomology.Chains ℤ D →ₗ[ℤ] Canon.LinkHomology.Chains GaussianInt D :=
  (Algebra.linearMap ℤ GaussianInt).compLeft _

/-- The real parts of a Gaussian chain. -/
def realChain (D : Canon.LinkDiagram) :
    Canon.LinkHomology.Chains GaussianInt D →ₗ[ℤ] Canon.LinkHomology.Chains ℤ D :=
  (AddMonoidHom.mk' (fun z : GaussianInt => z.re) fun _ _ => rfl).toIntLinearMap.compLeft _

variable {D : Canon.LinkDiagram}

theorem gaussianChain_apply (v : Canon.LinkHomology.Chains ℤ D)
    (g : Canon.LinkHomology.KhovanovGenerator D.toUnorientedDiagram) :
    gaussianChain D v g = (v g : GaussianInt) := rfl

theorem realChain_gaussianChain (v : Canon.LinkHomology.Chains ℤ D) :
    realChain D (gaussianChain D v) = v := funext fun g => Zsqrtd.re_intCast (d := -1) (v g)

/-- The coefficients of the differential are integers. -/
theorem cast_differentialCoeff (g g' : Canon.LinkHomology.KhovanovGenerator D.toUnorientedDiagram) :
    Canon.LinkHomology.KhovanovGenerator.differentialCoeff (0 : GaussianInt) 0 g g' =
      (Canon.LinkHomology.KhovanovGenerator.differentialCoeff (0 : ℤ) 0 g g' : ℤ) := by
  simp only [Canon.LinkHomology.KhovanovGenerator.differentialCoeff, Int.cast_sum]
  exact Finset.sum_congr rfl fun a _ => by
    split <;> simp [Canon.LinkHomology.cast_edgeCoeff]

theorem khovanovDifferential_gaussianChain (v : Canon.LinkHomology.Chains ℤ D) :
    khovanovDifferential GaussianInt D (gaussianChain D v) =
      gaussianChain D (khovanovDifferential ℤ D v) := by
  funext g'
  simp only [khovanovDifferential, Canon.LinkHomology.bracketDifferential, Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, Matrix.of_apply, gaussianChain_apply, cast_differentialCoeff,
    Int.cast_sum, Int.cast_mul]

theorem realChain_khovanovDifferential (v : Canon.LinkHomology.Chains GaussianInt D) :
    realChain D (khovanovDifferential GaussianInt D v) =
      khovanovDifferential ℤ D (realChain D v) := by
  funext g'
  simp only [khovanovDifferential, Canon.LinkHomology.bracketDifferential, Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine Eq.trans (map_sum (AddMonoidHom.mk' (fun z : GaussianInt => z.re) fun _ _ => rfl) _ _)
    (Finset.sum_congr rfl fun g _ => ?_)
  show (Canon.LinkHomology.KhovanovGenerator.differentialCoeff (0 : GaussianInt) 0 g g' * v g).re =
    _ * (v g).re
  rw [cast_differentialCoeff]
  simp [Zsqrtd.re_mul]

theorem gaussianChain_pointDot (p : Canon.LinkHomology.MarkedPoint D.toUnorientedDiagram)
    (v : Canon.LinkHomology.Chains ℤ D) :
    gaussianChain D (Canon.LinkHomology.pointDot ℤ D p v) =
      Canon.LinkHomology.pointDot GaussianInt D p (gaussianChain D v) := by
  funext g
  obtain ⟨B, l⟩ := g
  rw [gaussianChain_apply, Canon.LinkHomology.pointDot_apply, Canon.LinkHomology.pointDot_apply]
  split_ifs <;> simp [gaussianChain_apply]

/-- A linear form in the components acts on an integral chain as over the integers. -/
theorem componentAction_gaussianChain (W : Canon.DrawnDiagram)
    (c : Fin W.link.numComponents → ℤ) (z : Canon.LinkHomology.Chains ℤ W.diagram) :
    componentAction GaussianInt W (∑ i, c i • MvPolynomial.X i) (gaussianChain W.diagram z) =
      gaussianChain W.diagram ((∑ i, c i • signedDot ℤ W (componentPoint W i)) z) := by
  simp only [map_sum, map_zsmul, Canon.LinkHomology.componentAction_X, LinearMap.sum_apply,
    LinearMap.smul_apply, Canon.LinkHomology.signedDot, gaussianChain_pointDot]

end ClarkMorrisonWalker

namespace Canon.LinkHomology

open KhovanovGenerator

variable {R : Type*} [CommRing R] {D : LinkDiagram}

/-- A dot lowers the quantum degree by two. -/
theorem pointDot_mem_khovanovChains (p : MarkedPoint D.toUnorientedDiagram) {i j : ℤ}
    {v : Chains R D} (hv : v ∈ khovanovChains R D i j) :
    pointDot R D p v ∈ khovanovChains R D i (j - 2) := by
  classical
  rintro ⟨B, l⟩ hg
  rw [pointDot_apply]
  split_ifs with hl
  · refine hv _ fun h => hg ⟨h.1, ?_⟩
    have e := quantumDegree_flipAt p (⟨B, l⟩ : KhovanovGenerator D.toUnorientedDiagram)
    rw [if_pos hl] at e
    have hf : flipAt p (⟨B, l⟩ : KhovanovGenerator D.toUnorientedDiagram) =
        ⟨B, Function.update l (markedCircle p B) .one⟩ := by
      simp [flipAt, hl, exchangeLabel]
    rw [hf] at e
    linarith [h.2]
  · rfl

open _root_.ClarkMorrisonWalker in
/-- **Dots injective over the rational numbers are so on Gaussian cycles up to torsion.** -/
theorem exists_smul_mem_range_of_pointDots (hD : D.IsPlanar) {ι : Type*}
    (p : ι → MarkedPoint D.toUnorientedDiagram) {i j : ℤ}
    (hrat : ∀ z ∈ khovanovChains ℚ D i j, khovanovDifferential ℚ D z = 0 →
      (∀ a, ∃ u ∈ khovanovChains ℚ D (i - 1) (j - 2),
        khovanovDifferential ℚ D u = pointDot ℚ D (p a) z) →
      z ∈ LinearMap.range (khovanovDifferential ℚ D))
    {v : Chains GaussianInt D} (hv : v ∈ khovanovChains GaussianInt D i j)
    (hd : khovanovDifferential GaussianInt D v = 0)
    (hdot : ∀ a, ∃ n : ℤ, n ≠ 0 ∧
      n • pointDot GaussianInt D (p a) v ∈ LinearMap.range (khovanovDifferential GaussianInt D)) :
    ∃ n : ℤ, n ≠ 0 ∧ n • v ∈ LinearMap.range (khovanovDifferential GaussianInt D) := by
  have key : ∀ c : GaussianInt, ∃ n : ℤ, n ≠ 0 ∧ ∃ w,
      khovanovDifferential ℤ D w = n • realChain D (c • v) := fun c => by
    have hmem : realChain D (c • v) ∈ khovanovChains ℤ D i j := fun g hg => by
      show (c * v g).re = 0
      rw [hv g hg, mul_zero]
      rfl
    have hcast := castChain_mem_khovanovChains.2 hmem
    obtain ⟨u, hu⟩ := hrat _ hcast (by
      rw [khovanovDifferential_castChain, ← realChain_khovanovDifferential, map_smul, hd,
        smul_zero, map_zero, map_zero]) fun a => by
      obtain ⟨n, hn, u, hu⟩ := hdot a
      refine exists_mem_khovanovChains_of_mem_range hD (pointDot_mem_khovanovChains _ hcast)
        ⟨(n : ℚ)⁻¹ • castChain D (realChain D (c • u)), ?_⟩
      have e : realChain D (c • pointDot GaussianInt D (p a) v) =
          pointDot ℤ D (p a) (realChain D (c • v)) := by
        funext ⟨B, l⟩
        show (c * pointDot GaussianInt D (p a) v ⟨B, l⟩).re = _
        rw [pointDot_apply, pointDot_apply]
        split_ifs <;> simp [realChain]
      rw [map_smul, khovanovDifferential_castChain, ← realChain_khovanovDifferential, map_smul, hu,
        smul_comm c n, map_zsmul, map_zsmul, e, castChain_pointDot, ← Int.cast_smul_eq_zsmul ℚ,
        inv_smul_smul₀ (Int.cast_ne_zero.2 hn)]
    obtain ⟨N, w, hw⟩ : ∃ N : nonZeroDivisors ℤ, ∃ w, castChain D w = (N : ℤ) • u := by
      obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) u
      choose w hw using hN
      exact ⟨N, w, funext fun g => by
        rw [castChain_apply, ← eq_intCast (algebraMap ℤ ℚ), hw, Pi.smul_apply]⟩
    exact ⟨N, nonZeroDivisors.coe_ne_zero N, w, castChain_injective (by
      rw [← khovanovDifferential_castChain, hw, map_zsmul, hu, map_zsmul])⟩
  obtain ⟨n₁, hn₁, w₁, h₁⟩ := key 1
  obtain ⟨n₂, hn₂, w₂, h₂⟩ := key (-⟨0, 1⟩)
  refine ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂,
    n₂ • gaussianChain D w₁ + n₁ • ((⟨0, 1⟩ : GaussianInt) • gaussianChain D w₂), ?_⟩
  rw [map_add, map_zsmul, map_zsmul, map_smul, khovanovDifferential_gaussianChain,
    khovanovDifferential_gaussianChain, h₁, h₂, map_zsmul, map_zsmul, smul_comm _ n₂, smul_smul,
    smul_smul, mul_comm n₂ n₁, ← smul_add]
  refine congrArg _ (funext fun g => ?_)
  show ((1 * v g).re : GaussianInt) + ⟨0, 1⟩ * ((-⟨0, 1⟩ * v g).re : GaussianInt) = v g
  ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]

end Canon.LinkHomology

end
