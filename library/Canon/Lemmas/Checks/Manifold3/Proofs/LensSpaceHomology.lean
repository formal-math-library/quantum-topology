/-
The integral homology of lens spaces.
-/
import Canon.Lemmas.Checks.Manifold3.HomologySphere
import Canon.Lemmas.Checks.Manifold3.Proofs.RationalHomologySphere
import Canon.Lemmas.Manifold3.LensSpace.Covering
import Canon.Lemmas.SingularHomology.HurewiczCyclic
import Canon.Lemmas.SingularHomology.NoncompactVanishing
import Canon.Manifold3.LensSpace

/-!
# The homology of lens spaces

The integral homology groups of the lens space `L(p, q)`, for `p ≥ 1` and `q` coprime to `p`, are
`ℤ`, `ℤ/p`, `0` and `ℤ` in the degrees from `0` to `3`, and trivial above.  The first group comes
from the universal covering by the sphere; the others are those of every rational homology
3-sphere.

## Main results

* `Checks.LensSpace.homology_two_three`: the homology of a rational homology 3-sphere in the
  degrees two and three.
* `Checks.LensSpace.homology_lensSpace`: the homology of a lens space.
-/

open AlgebraicTopology CategoryTheory Manifold3 Real Set Topology TopManifold
open scoped Manifold ContDiff

namespace Checks.LensSpace

/-- The second homology of a rational homology 3-sphere vanishes, and the third is infinite
cyclic. -/
theorem homology_two_three {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (h : IsRationalHomologySphere (𝓡 3) M) :
    Subsingleton (singularHomology ℤ 2 M) ∧ Nonempty (singularHomology ℤ 3 M ≃ₗ[ℤ] ℤ) := by
  have h1 := RationalHomologySphere.bettiNumber_one_eq_zero h
  obtain ⟨-, _, _, -, _, -⟩ := id h
  obtain ⟨⟨μ⟩, -⟩ := RationalHomologySphere.isRationalHomologySphere_iff_bettiNumber.1 h
  obtain ⟨⟨N, hN, -⟩, h2, h3⟩ := RationalHomologySphere.toNat_bettiNumber_two_three h1
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hT : IsTopologicalManifold 3 M := .of_chartedSpace_euclideanSpace
  constructor
  · let e : singularHomology ℤ 2 M ≃ₗ[ℤ] (singularChainComplexB ℤ (univ : Set M)).homology 2 :=
      (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
        (Homeomorph.Set.univ M)).symm
    have : Module.Finite ℤ (singularHomology ℤ 2 M) := hN 2
    rw [toNat_bettiNumber] at h2
    refine ⟨fun a b => sub_eq_zero.1 (e.injective ?_)⟩
    obtain ⟨k, hk, hk0⟩ := Module.finrank_eq_zero_iff.1 h2 (a - b)
    exact (HomologySphere.eq_zero_of_zsmul_eq_zero hT μ hk
      ((map_zsmul e k _).symm.trans ((congrArg e ((int_smul_eq_zsmul _ k _).symm.trans hk0)).trans
        (map_zero e)))).trans (map_zero e).symm
  · obtain ⟨f, hf⟩ := RationalHomologySphere.exists_injective_homology_three (M := M)
    have : Module.Finite ℤ (singularHomology ℤ 3 M) := hN 3
    have : Module.IsTorsionFree ℤ (singularHomology ℤ 3 M) := hf.moduleIsTorsionFree f f.map_smul
    rw [toNat_bettiNumber] at h3
    exact ⟨LinearEquiv.ofFinrankEq _ _ (h3.trans (Module.finrank_self ℤ).symm)⟩

/-- **The homology of a lens space.**  For `p ≥ 1` and `q` coprime to `p` the integral homology
groups of `L(p, q)` are `ℤ`, `ℤ/p`, `0` and `ℤ`, and trivial above degree three. -/
theorem homology_lensSpace {p : ℕ} (hp : 0 < p) {q : ℤ} (hpq : IsCoprime (p : ℤ) q) :
    Nonempty (singularHomology ℤ 0 (LensSpace p q) ≃ₗ[ℤ] ℤ) ∧
      Nonempty (singularHomology ℤ 1 (LensSpace p q) ≃ₗ[ℤ] ZMod p) ∧
      Subsingleton (singularHomology ℤ 2 (LensSpace p q)) ∧
      Nonempty (singularHomology ℤ 3 (LensSpace p q) ≃ₗ[ℤ] ℤ) ∧
      ∀ i, 3 < i → Subsingleton (singularHomology ℤ i (LensSpace p q)) := by
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne'
  have hf : IsQuotientMap (LensSpace.mk p q) := isQuotientMap_quotient_mk'
  have hfib : ∀ x y, LensSpace.mk p q x = LensSpace.mk p q y ↔ lensSetoid p q x y :=
    fun _ _ => Quotient.eq
  have := ComplexSphere.compactSpace_of_isQuotientMap hf
  have := ComplexSphere.connectedSpace_of_isQuotientMap hf
  have := ComplexSphere.t2Space_of_cyclic hf hζ.pow_eq_one hp hfib
  obtain ⟨_, -⟩ := ComplexSphere.exists_chartedSpace_isManifold_of_cyclic hf hζ hp hpq hfib
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) (LensSpace p q)
  have : PathConnectedSpace (LensSpace p q) := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨e⟩ := Hurewicz.nonempty_homologyOne_linearEquiv_zmod_of_cyclic
    (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv hf hζ hp hpq hfib
  have : NeZero p := ⟨hp.ne'⟩
  have h := homology_two_three (M := LensSpace p q) ⟨finrank_euclideanSpace_fin, inferInstance,
    inferInstance, inferInstance, inferInstance, Finite.of_equiv _ e.symm.toEquiv⟩
  exact ⟨⟨(singularHomologyZeroLinearEquivOfPathConnected _ _).trans ULift.moduleEquiv⟩, ⟨e⟩, h.1,
    h.2, fun i hi => subsingleton_singularHomology_of_lt ℤ
      (Manifold.exists_chart_halfSpace (d := 2)) hi _ ULift.moduleEquiv⟩

end Checks.LensSpace
