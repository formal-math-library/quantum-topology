/-
The image of the projective unitary representation is dense, from the operators of the curves.
-/
import Canon.Bridge.Proofs.WRT.SO3Implementers.TwistColours
import Canon.Bridge.Proofs.WRT.SO3Implementers.UnitaryImage
import Canon.Lemmas.WRT.LarsenWang.HumphriesFive
import Canon.Lemmas.WRT.LarsenWang.HumphriesSeven

/-!
# The dense image

For a positive form and an orthonormal basis the unitaries over the closure of the image contain
the twists of a Humphries system, which have scalar commutant and the braid relations. If also
the matrices of two curves crossing once are a pair of curve operators, those of disjoint curves
commute and one of them has the colour of the empty curve, then the image is dense.

## Main results

* `WRT.HeegaardSplitting.denseRange_of_curveOperators`
-/

noncomputable section

open Set Function Polynomial Matrix
open scoped Manifold ContDiff
open Skein
open WRT.LarsenWang (colourValue IsTorusPair)

namespace WRT.HeegaardSplitting

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
  {o : Manifold.Orientation (𝓡 2) S} {g : ℕ} {s : HeegaardSplitting o g} {A : ℂˣ} {m n : ℕ}
  {B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
  {b : Module.Basis (Fin n) ℂ (BHMVSpace s ℂ A)}
  {ρ : Skein.SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ (BHMVSpace s ℂ A)} {c : ℕ → Set S}
  {τ : ℕ → Surface.Mod o (∅ : Set S)}
  {φ : Surface.Mod o (∅ : Set S) →*
    unitaryGroup (Fin n) ℂ ⧸ Subgroup.center (unitaryGroup (Fin n) ℂ)}

/-- **The image is dense** when the curves of a Humphries system act by pairs of curve operators
at the crossings, commute otherwise and take the colour of the empty curve somewhere. -/
theorem denseRange_of_curveOperators (hB : IsMirrorForm s A B)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (hρ : ∀ x, ρ x = skeinOperator s ℂ A x) (hsurj : Surjective ρ)
    (hp : (2 * m + 1).Prime) (h5 : 5 ≤ 2 * m + 1)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (hg : 2 ≤ g)
    (hc : Surface.IsHumphriesSystem g c)
    (hsm : ∀ i ∈ Surface.humphriesIndices g, Surface.IsSmoothLoop (𝓡 2) (c i))
    (htop : Algebra.adjoin ℂ ((fun i => curveClass o ℂ A (c i)) ''
      (Surface.humphriesIndices g : Set ℕ)) = ⊤)
    (hτ : ∀ i ∈ Surface.humphriesIndices g, Surface.IsDehnTwist o ∅ (c i) (τ i))
    (hφ : ∀ f (U : unitaryGroup (Fin n) ℂ),
      (∃ T, Intertwines s A f T ∧ LinearMap.toMatrix b b T.toLinearMap = U) ↔
        (QuotientGroup.mk U : _ ⧸ Subgroup.center (unitaryGroup (Fin n) ℂ)) =
          φ (QuotientGroup.mk f))
    (hpair : ∀ i ∈ Surface.humphriesIndices g, ∀ j ∈ Surface.humphriesIndices g,
      Surface.humphriesMeets i j → IsTorusPair A m
        (Matrix.toEuclideanLin (LinearMap.toMatrixAlgEquiv b (ρ (curveClass o ℂ A (c i)))))
        (Matrix.toEuclideanLin (LinearMap.toMatrixAlgEquiv b (ρ (curveClass o ℂ A (c j))))))
    (hcomm : ∀ i ∈ Surface.humphriesIndices g, ∀ j ∈ Surface.humphriesIndices g,
      ¬ Surface.humphriesMeets i j → Commute
        (LinearMap.toMatrixAlgEquiv b (ρ (curveClass o ℂ A (c i))))
        (LinearMap.toMatrixAlgEquiv b (ρ (curveClass o ℂ A (c j)))))
    (hvac : ∃ i ∈ Surface.humphriesIndices g, ∃ v, v ≠ 0 ∧
      Matrix.toEuclideanLin (LinearMap.toMatrixAlgEquiv b (ρ (curveClass o ℂ A (c i)))) v =
        colourValue A (m - 1 : ℕ) • v) :
    DenseRange φ := by
  have hidx : Surface.humphriesIndices g = Finset.range (2 * g + 1) := if_pos hg
  have hm : 1 ≤ m := by omega
  obtain ⟨hcl, hmul, hstar, hu, hsc, hmem⟩ := unitaryImage_properties φ
  refine denseRange_of_unitaryImage φ fun U hU => ?_
  obtain ⟨ζ, k, hζ, hk, hQ⟩ := Canon.Skein.exists_eval_oddTwistPolynomial_colourValue hA
  obtain ⟨X, hX⟩ : ∃ X : ℕ → Matrix (Fin n) (Fin n) ℂ,
      ∀ i, X i = LinearMap.toMatrixAlgEquiv b (ρ (curveClass o ℂ A (c i))) :=
    ⟨_, fun i => rfl⟩
  have hx : ∀ i ∈ Surface.humphriesIndices g,
      aeval (X i) (Canon.Skein.oddTwistPolynomial A m) ∈ unitaryImage φ := fun i hi => by
    obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (τ i)
    obtain ⟨V, T, hT, hTV, hV⟩ :=
      exists_unitary_twist hB hb hm hA hρ hc hsm htop hi (hτ i hi) hf
    obtain ⟨a, ha⟩ := (hsm i hi).exists_simpleClosedCurve
    obtain ⟨-, -, -, -, hspec⟩ := spectral_curve hB hb hm hA a hρ
    rw [ha] at hspec
    have he : aeval (X i) (Canon.Skein.oddTwistPolynomial A m) = V := by
      rw [hX, hV, hspec]
      exact Finset.sum_congr rfl fun j hj => by
        rw [Canon.Skein.eval_oddTwistPolynomial (IsPrimitiveRoot.coe_units_iff.1 hA)
          (Finset.mem_range.1 hj)]
    exact he ▸ hmem _ V ((hφ f V).1 ⟨T, hT, hTV⟩)
  have hirr : ∀ M, (∀ i ∈ Surface.humphriesIndices g,
      M * aeval (X i) (Canon.Skein.oddTwistPolynomial A m) =
        aeval (X i) (Canon.Skein.oddTwistPolynomial A m) * M) → ∃ z : ℂ, M = z • 1 := fun M hM =>
    exists_eq_smul_one_of_commute_twists hρ hm hA hsurj hp hsm htop fun i hi => by
      rw [← hX]; exact hM i hi
  have hbraid : ∀ i ∈ Surface.humphriesIndices g, ∀ j ∈ Surface.humphriesIndices g,
      Surface.humphriesMeets i j →
      aeval (X i) (Canon.Skein.oddTwistPolynomial A m) *
          aeval (X j) (Canon.Skein.oddTwistPolynomial A m) *
          aeval (X i) (Canon.Skein.oddTwistPolynomial A m) =
        aeval (X j) (Canon.Skein.oddTwistPolynomial A m) *
          aeval (X i) (Canon.Skein.oddTwistPolynomial A m) *
          aeval (X j) (Canon.Skein.oddTwistPolynomial A m) := fun i hi j hj h => by
    obtain ⟨a, ha⟩ := (hsm i hi).exists_simpleClosedCurve
    obtain ⟨a', ha'⟩ := (hsm j hj).exists_simpleClosedCurve
    have e := toMatrix_twist_braid (b := b) hρ hm hA (a := a) (a' := a')
      (by rw [ha, ha']; exact hc.crossOnce i hi j hj h) (φ := τ i) (φ' := τ j)
      (by rw [ha]; exact hτ i hi) (by rw [ha']; exact hτ j hj)
    rw [hX, hX, ← ha, ← ha']
    exact e
  simp only [← hX] at hpair hcomm hvac
  simp only [hidx] at hx hirr hbraid hpair hcomm hvac
  rcases eq_or_ne m 2 with rfl | h2
  · exact LarsenWang.forall_unitary_mem_of_humphries_five hcl hmul hu hstar hsc hA hζ hk hQ hg hx
      hirr hpair hbraid hcomm hvac hU
  · have h7 : 7 ≤ 2 * m + 1 := by omega
    exact LarsenWang.forall_unitary_mem_of_humphries_seven hcl hmul hu hstar hsc hp h7 hA hζ hk hQ
      hg hx hirr hpair hbraid hcomm hvac hU

end WRT.HeegaardSplitting
