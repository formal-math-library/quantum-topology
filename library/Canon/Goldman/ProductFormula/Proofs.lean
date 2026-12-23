/-
Proof of Goldman's product formula.
-/
import Canon.Goldman.ProductFormula.Statements
import Canon.Lemmas.Goldman.Product.MatrixData
import Canon.Lemmas.Goldman.Representation.SmoothCurve
import Canon.Lemmas.Goldman.Product.TraceBracket

/-!
# Proof of the product formula

The crossing cocycle of the class of `β` is dual to the differential of its trace function, and
the differential of the trace function of `α` takes on it the trace of the bracket of the classes,
which is Goldman's sum as the curves are transversal.

## Main results

* `Goldman.poissonBracket_realCharacter_proved`.
-/

open scoped Manifold ContDiff Matrix.Norms.Operator Quaternion
open groupCohomology LieGroup.ChartCalculus

noncomputable section

namespace Goldman

-- These instances come with the lemmas; at their usual priority they would change the type below.
attribute [local instance 50] CommCStarAlgebra.toNormedCommRing Matrix.instCompleteSpace
  Module.free_of_finite_type_torsion_free'

-- `Units.instChartedSpace` for matrices needs this option.
set_option backward.isDefEq.respectTransparency false in
/-- Goldman's product formula for `GL(n, K)`.

Route: Goldman deduces it from his product formula 3.5 and the fact that the variation of the
character is the inclusion of the group in the matrices. The latter is the computation of the
differentials (`exists_matrix_differential`); the symplectic form is
`exists_matrix_fundamentalForm`; formula 3.5 for the trace enters as `exists_traceCocycle`, with
Goldman's sum over the crossings equal to the pairing of the classes by
`loopBracket_eq_classPairing`. Departure: 3.5 is proved for trace functions of an algebra only,
by duality for the crossing cocycle of the second curve. -/
theorem poissonBracket_realCharacter_proved
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    (oS : Manifold.Orientation (𝓡 2) S) (x : S)
    {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]
    [CompleteSpace K]
    (_hK : Nonempty (K ≃ₐ[ℝ] ℝ) ∨ Nonempty (K ≃ₐ[ℝ] ℂ) ∨ Nonempty (K ≃ₐ[ℝ] ℍ[ℝ])) (n : ℕ)
    (φ : (FundamentalGroup S x)ᵐᵒᵖ →* (Matrix (Fin n) (Fin n) K)ˣ)
    (hφ : Module.finrank ℝ (Subalgebra.centralizer ℝ
        (Set.range fun γ => (φ γ : Matrix (Fin n) (Fin n) K))) =
      Module.finrank ℝ (Subalgebra.center ℝ (Matrix (Fin n) (Fin n) K))) :
    let I := 𝓘(ℝ, Matrix (Fin n) (Fin n) K)
    let A := Rep.of ((LieGroup.adRepresentation I (Matrix (Fin n) (Fin n) K)ˣ).comp φ)
    let f := fun (γ : (FundamentalGroup S x)ᵐᵒᵖ)
        (ψ : (FundamentalGroup S x)ᵐᵒᵖ →* (Matrix (Fin n) (Fin n) K)ˣ) =>
      realCharacter (ψ γ : Matrix (Fin n) (Fin n) K)
    (∀ u : cocycles₁ A, ∃ c, IsSmoothCurve I c ∧ c 0 = φ ∧ ∀ δ, u δ = velocity I c δ) ∧
    (∀ c, IsSmoothCurve I c → c 0 = φ → ∃ u : cocycles₁ A, ∀ δ, u δ = velocity I c δ) ∧
    (∀ γ, ∃ L : H1 A →ₗ[ℝ] ℝ, IsDifferentialAt I φ (f γ) L) ∧
    (∃ c, IsFundamentalGroupCycle oS x c) ∧
    ∃ Ω : LinearMap.BilinForm ℝ (H1 A), Ω.IsAlt ∧ Ω.Nondegenerate ∧
      (∀ c, IsFundamentalGroupCycle oS x c → ∀ u v : cocycles₁ A,
        Ω (H1π A u) (H1π A v) = cupPairing I (realTraceForm K (Fin n)) φ c u v) ∧
      ∀ α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯, MeetsInGeneralPosition α β →
        ∀ γα γβ : (FundamentalGroup S x)ᵐᵒᵖ,
          FundamentalGroup.RepresentsLoop γα.unop ⟨α, α.contMDiff.continuous⟩ →
          FundamentalGroup.RepresentsLoop γβ.unop ⟨β, β.contMDiff.continuous⟩ →
          ∀ g : {st : Circle × Circle // α st.1 = β st.2} → (FundamentalGroup S x)ᵐᵒᵖ,
            (∀ st, FundamentalGroup.RepresentsLoop (g st).unop
              (productLoop α β st.1.1 st.1.2 st.2)) →
            ∀ Lα Lβ : H1 A →ₗ[ℝ] ℝ,
              IsDifferentialAt I φ (f γα) Lα → IsDifferentialAt I φ (f γβ) Lβ →
              LinearMap.BilinForm.IsPoissonBracket Ω Lα Lβ
                (∑ᶠ st, (intersectionSign oS α β st.1.1 st.1.2 : ℝ) * f (g st) φ) := by
  classical
  intro I A f
  obtain ⟨h1, h2, hc, Ω, halt, hnd, hΩ, -⟩ := exists_matrix_fundamentalForm oS x φ hφ
  refine ⟨h1, h2, (fun γ => ?_), hc, Ω, halt, hnd, hΩ, ?_⟩
  · obtain ⟨L, hL⟩ := exists_matrix_differential φ γ
    refine ⟨L, fun cv hcv hcv0 u hu => ?_⟩
    rw [← hL cv hcv hcv0 u hu]
    exact (characterFunctional.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_units_curve γ (hcv.contMDiffAt γ))).differentiableAt.hasDerivAt
  intro α β hαβ γα γβ hα hβ g hg Lα Lβ hLα hLβ
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨c, hc⟩ := hc
  have hτ : ∀ a b : Matrix (Fin n) (Fin n) K,
      characterFunctional (a * b) = characterFunctional (b * a) := fun a b =>
    realCharacter_mul_comm a b
  obtain ⟨F, hF⟩ := exists_classTrace hτ φ
  obtain ⟨w, hw, hdual, hval⟩ := exists_traceCocycle oS hτ φ hF γβ
  have hAd : ∀ (k : (Matrix (Fin n) (Fin n) K)ˣ) (X : Matrix (Fin n) (Fin n) K),
      (chartAd 𝓘(ℝ, Matrix (Fin n) (Fin n) K) k : Matrix (Fin n) (Fin n) K →L[ℝ] _) X =
        (k : Matrix (Fin n) (Fin n) K) * X * (↑k⁻¹ : Matrix (Fin n) (Fin n) K) :=
    fun k X => (adRepresentation_apply (E := Matrix (Fin n) (Fin n) K) k X).symm.trans
      (adRepresentation_units_apply k X)
  obtain ⟨u, hu⟩ := exists_cocycleValues_eq (𝕜 := ℝ) (E := Matrix (Fin n) (Fin n) K)
    (G := (Matrix (Fin n) (Fin n) K)ˣ) (φ := φ) (v := w) fun a b => by
    rw [hAd]
    exact hw a b
  -- the value of a differential on a cocycle
  have hL : ∀ γ L, IsDifferentialAt I φ (f γ) L → ∀ v : cocycles₁ A, L (H1π A v) =
      realCharacter (cocycleValues φ v γ * (φ γ : Matrix (Fin n) (Fin n) K)) := by
    intro γ L hLγ v
    obtain ⟨cv, hcv, hcv0, hv⟩ := h1 v
    rw [← (hLγ cv hcv hcv0 v hv).deriv]
    have hd := (characterFunctional.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_units_curve γ (hcv.contMDiffAt γ))).deriv
    refine hd.trans ?_
    show realCharacter (_ * (cv 0 γ : Matrix (Fin n) (Fin n) K)) = _
    rw [hcv0]
    exact congrArg (fun z : Matrix (Fin n) (Fin n) K =>
      realCharacter (z * (φ γ : Matrix (Fin n) (Fin n) K))) (hv γ).symm
  refine ⟨halt, hnd, H1π A u, fun Y => ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
      (inferInstance : CategoryTheory.Epi (H1π A)) Y
    rw [hΩ c hc, hL γβ Lβ hLβ]
    refine Eq.trans ?_ (hdual c hc (cocycleValues φ v) fun a b => by
      rw [cocycleValues_mul, hAd])
    rw [Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun ab _ => congrArg _ ?_
    show realCharacter (cocycleValues φ u ab.1 * _) = _
    rw [hu]
    exact congrArg (fun z => realCharacter (w ab.1 * z))
      (adRepresentation_units_apply (φ ab.1) (cocycleValues φ v ab.2))
  · rw [hL γα Lα hLα, hu]
    refine (hval γα).symm.trans ?_
    have : Finite {st : Circle × Circle // α st.1 = β st.2} := hαβ.2.2.1.to_subtype
    rw [freeClassOf_of_representsLoop hα, freeClassOf_of_representsLoop hβ,
      show FreeLoopClass.mk (⟨α, α.contMDiff.continuous⟩ : C(Circle, S)) = curveClass α from rfl,
      show FreeLoopClass.mk (⟨β, β.contMDiff.continuous⟩ : C(Circle, S)) = curveClass β from rfl,
      ← loopBracket_eq_classPairing oS hαβ.2.1 fun s t e => (hαβ.2.2.2 s t e).1, loopBracket,
      map_finsum _ (Set.toFinite _)]
    refine finsum_congr fun st => ?_
    rw [Finsupp.linearCombination_single, zsmul_eq_mul,
      ← freeClassOf_of_representsLoop (hg st), hF]
    rfl

end Goldman

end
