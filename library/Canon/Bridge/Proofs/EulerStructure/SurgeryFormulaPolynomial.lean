/-
The surgery formula with its polynomial, in a second model.
-/
import Canon.Bridge.Proofs.EulerStructure.SurgeryFormula
import Canon.Bridge.Proofs.EulerStructure.SurgeryPolynomial
import Canon.Lemmas.EulerStructure.CanonicalModelChange

/-!
# The surgery formula with its polynomial

The multiplier of the surgery formula may be taken to be one for two or more components and
`μ - 1` for a knot, and then the polynomial exists.  The formula is stated for a structure of a
model `J` with a change to charts over `ℝ³`, as for manifolds charted over the half-space.

* `SmoothEulerStructure.IsMaximalAbelianTorsion.changeModel`: the torsion in a second model.
* `SmoothEulerStructure.exists_laurent_mul_eq_of_hasCharge`: the formula.
-/

open CategoryTheory AlgebraicTopology Topology Set Complex AddMonoidAlgebra
open scoped Manifold ContDiff Real

noncomputable section

universe u

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}

/-- The torsion of a structure is that of its image in a second model. -/
theorem IsMaximalAbelianTorsion.changeModel {M : Type u} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ChartedSpace H' M]
    [IsManifold J 1 M] [BoundarylessManifold I M] [BoundarylessManifold J M]
    (h : ContMDiff I J 1 (id : M → M)) (h' : ContMDiff J I 1 (id : M → M))
    {v : ∀ x : M, TangentSpace I x} {hv : IsRelativeVectorField I v}
    {w : AlgebraicTopology.HomologyOrientation M} {q}
    (hq : IsMaximalAbelianTorsion I (mk v hv) w q) :
    IsMaximalAbelianTorsion J
      (mk (fun x => mfderiv I J (id : M → M) x (v x)) (hv.changeModel h h')) w q := by
  obtain ⟨⟨T, cw, fin, E₀, hE, hqE⟩, hall⟩ := hq
  refine ⟨⟨T, cw, fin, E₀, IsCanonical.changeModel (cw := cw) (fin := fin) h h' hE, hqE⟩,
    fun T' cw' fin' E' hE' => hall T' cw' fin' E' ?_⟩
  have h1 := IsCanonical.changeModel (cw := cw') (fin := fin') h' h hE'
  have h2 : mk (fun x => mfderiv J I (id : M → M) x (mfderiv I J (id : M → M) x (v x)))
      ((hv.changeModel h h').changeModel h' h) = mk v hv := by
    congr 1
    exact funext fun x => mfderiv_id_mfderiv_id h' h x (v x)
  exact h2 ▸ h1

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **The surgery formula with its polynomial.**  For a charge `k` of the field of a structure
and meridians `μ j` of infinite order there are a sign and a Laurent polynomial `Q`, the monomial
of the charge times the Alexander–Conway function times `t ^ 2 - 1` for a knot, so that the
torsion times `∏ (μ j - 1)`, and once more for a knot, is the signed image of `Q`. -/
theorem exists_laurent_mul_eq_of_hasCharge {H₀ : Type*} [TopologicalSpace H₀]
    {I₀ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H₀} [ChartedSpace H₀ M]
    [IsManifold I₀ 1 M] [BoundarylessManifold I₀ M]
    (h : ContMDiff I₀ (𝓡 3) 1 (id : M → M)) (h' : ContMDiff (𝓡 3) I₀ 1 (id : M → M))
    (o : Manifold.Orientation (𝓡 3) M) (w : AlgebraicTopology.HomologyOrientation M)
    (X : Canon.ClosedOrientedManifold 3) [ConnectedSpace X.carrier]
    (e : X.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (he : Canon.IsOrientationPreserving X.orientation o.toOther e)
    (L : Canon.SpatialFramedLink)
    (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (ψ : Canon.SphereThree → X.carrier) (σ : Fin L.numComponents → ℝ × ℂ → X.carrier)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber) (v : ∀ x : M, TangentSpace I₀ x)
    (hv : IsRelativeVectorField I₀ v) (k : Fin L.numComponents → ℤ)
    (hk : L.toLink.HasCharge X.orientation τ ψ σ
      (pullField e (fun x => mfderiv I₀ (𝓡 3) (id : M → M) x (v x)) (hv.changeModel h h')) k)
    (μ : Fin L.numComponents → ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (hμ : ∀ i (γ : C(Circle, ↥L.toLink.imageᶜ)) (γ' : C(Circle, X.carrier)),
      Canon.IsMeridianLoop (Canon.standardOrientation 3) L.toLink.image (L.curve i) Set.univ γ →
      (∀ z, γ' z = ψ (Canon.toSphereThree (γ z))) →
        μ i = Hurewicz.loopClass (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) _ (Additive.ofMul
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            (FundamentalGroup.circleLoop (ContinuousMap.comp ⟨e, e.continuous⟩ γ'))))))
    (hμtor : ∀ i, ¬ IsOfFinAddOrder (μ i))
    {fA : (Fin L.numComponents → ℂ) → ℂ} (hfA : L.toLink.IsAlexanderConwayFunction fA) :
    ∃ (ν : ℤˣ) (Q : AddMonoidAlgebra ℤ (Fin L.numComponents → ℤ)),
      (∀ s : Fin L.numComponents → ℂ, (∀ j, exp (2 * s j) ≠ 1) →
        (if L.numComponents = 1 then ∏ j, (exp (2 * s j) - 1) else 1) *
            ((∏ j, exp ((k j : ℂ) * s j)) * fA s) =
          Q.coeff.sum fun n c => (c : ℂ) * exp (2 * ∑ j, (n j : ℂ) * s j)) ∧
      ∀ q, IsMaximalAbelianTorsion I₀ (mk v hv) w q →
        q * algebraMap _ _ ((if L.numComponents = 1 then
              ∏ j, (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (μ j)) - 1) else 1) *
            ∏ j, (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (μ j)) - 1)) =
          algebraMap _ _ ((ν : ℤ) • AddMonoidAlgebra.toMultiplicative ℤ _
            (AddMonoidAlgebra.mapDomain (fun n => ∑ j, n j • μ j) Q)) := by
  classical
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨Q, hQ⟩ := hfA.exists_laurent_eq k fun j => by
    have hdvd := Canon.SpatialFramedLink.two_dvd_of_hasCharge hk j
    convert hdvd using 2
    conv_lhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), dif_pos rfl, zero_add]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Canon.SpatialFramedLink.linkingMatrix, dif_neg (Finset.ne_of_mem_erase hl).symm,
      dif_neg (Finset.ne_of_mem_erase hl).symm]
  let D : AddMonoidAlgebra ℤ (Fin L.numComponents → ℤ) :=
    if L.numComponents = 1 then ∏ j, (single (Pi.single j 1) 1 - 1) else 1
  obtain ⟨ν, hν⟩ := exists_mul_eq_of_hasCharge o w X e he L τ ψ σ hτ _ (hv.changeModel h h') k hk
    μ hμ hμtor hfA D Q fun s hs => by
      rw [← hQ s hs, ← Canon.squaresHom_castExponents]
      congr 1
      simp only [D]
      split_ifs
      · simp only [map_prod, map_sub, map_one, Canon.castExponents_single,
          Canon.squaresHom_single]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [Pi.single_apply, apply_ite (Int.cast (R := ℚ)), apply_ite (Rat.cast (K := ℂ))]
      · simp
  refine ⟨ν, Q, hQ, fun q hq => ?_⟩
  have hD : AddMonoidAlgebra.toMultiplicative ℤ _
      (AddMonoidAlgebra.mapDomain (fun n => ∑ j, n j • μ j) D) =
      if L.numComponents = 1 then
        ∏ j, (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (μ j)) - 1) else 1 := by
    let F : (Fin L.numComponents → ℤ) →+ ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) :=
      { toFun := fun n => ∑ j, n j • μ j
        map_zero' := by simp
        map_add' := fun a b =>
          (Finset.sum_congr rfl fun j _ => add_zsmul (μ j) (a j) (b j)).trans
            Finset.sum_add_distrib }
    show AddMonoidAlgebra.toMultiplicative ℤ _ (AddMonoidAlgebra.mapDomainRingHom ℤ F D) = _
    simp only [D]
    split_ifs
    · simp only [map_prod, map_sub, map_one]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [F, Pi.single_apply, AddMonoidAlgebra.toMultiplicative_single, ite_smul]
    · simp
  rw [← hD]
  exact hν q (IsMaximalAbelianTorsion.changeModel h h' hq)

end SmoothEulerStructure

end
