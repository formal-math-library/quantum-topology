/-
The signature formula for spanning surfaces that need not be connected: proof.
-/
import Canon.Lemmas.FurtherTheorems.GordonLitherland.Proofs.AnyLink
import Canon.FurtherTheorems.GordonLitherland.Statements

/-!
# The signature formula for spanning surfaces that need not be connected

For every orientation of a link the signature of the link is the signature of a spanning surface
plus half the oriented Euler number of the surface.  The averages over the orientations give the
Murasugi invariant.

## Main results

* `FurtherTheorems.GordonLitherland.surfaceSignature_sub_half_slope_eq_murasugiInvariant_proved`.
-/

open scoped Manifold BigOperators
open AlgebraicTopology Knot Knot.GordonLitherland

noncomputable section

namespace FurtherTheorems.GordonLitherland

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- A link has one signature at most. -/
theorem isSignature_iff_eq {σ σ' : ℤ} (hσ : IsSignature L σ) : IsSignature L σ' ↔ σ' = σ := by
  refine ⟨fun h => ?_, fun h => h ▸ hσ⟩
  obtain ⟨k, A, hA⟩ := hσ.1
  rw [← hσ.2 k A hA, h.2 k A hA]

/-- The signature of a spanning surface is that of the matrix of its form in any basis. -/
theorem isSurfaceSignature_iff_eq (hF : L.IsSpanningSurface F)
    {G : LinearMap.BilinForm ℤ (SingularHomology.integralH1 F)} (hG : IsGordonLitherlandForm F G)
    {r : ℕ} (v : Module.Basis (Fin r) ℤ (SingularHomology.integralH1 F)) {k : ℤ} :
    IsSurfaceSignature F k ↔
      k = ((LinearMap.BilinForm.toMatrix v G).map (Int.cast : ℤ → ℝ)).signature := by
  have hv : IsSurfaceSignature.IsGoeritzMatrix F (LinearMap.BilinForm.toMatrix v G) :=
    ⟨G, v, hG, fun i j => LinearMap.BilinForm.toMatrix_apply _ _ _ _⟩
  refine ⟨fun h => (h.2 _ _ hv).symm, ?_⟩
  rintro rfl
  refine ⟨⟨_, _, hv⟩, fun m A ⟨G', w, hG', hA⟩ => ?_⟩
  obtain rfl := isGordonLitherlandForm_unique hF hG hG'
  obtain rfl : A = LinearMap.BilinForm.toMatrix w G' := Matrix.ext fun i j =>
    (hA i j).trans (LinearMap.BilinForm.toMatrix_apply _ _ _ _).symm
  exact signature_toMatrix_eq w v (isSymm_form hF hG)

/-- **The signature formula.**  The proof of
`FurtherTheorems.GordonLitherland.surfaceSignature_sub_half_slope_eq_murasugiInvariant`.

Route: the source refers to Gordon and Litherland for the formula.  The surface carries one form
(`exists_isGordonLitherlandForm`, `isGordonLitherlandForm_unique`), which is symmetric
(`isSymm_form`), and every orientation of the link has one signature (`exists_signature`) and one
Euler number of the surface (`exists_isBoundaryEulerNumber`).  The formula for one orientation is
`two_mul_signature`.  Where the columns of transfer numbers sum to zero, one auxiliary surface
crosses the surface and a Seifert surface in circles (`exists_crossedPairs_seifertSurface`), so
their forms have one signature (`IsCrossedPair.isSymm_and_signature_eq`); crosscaps at the
components bring every surface to this case (`isSymm_and_four_mul_signature_eq`).  The link without
components spans only the empty surface and has signature zero (`isSignature_iff_of_empty`).  The
average over the orientations of the link gives the Murasugi invariant.
Departures: Gordon and Litherland compare two surfaces through the signatures of branched double
covers; here no cover is used, and the forms are compared by linking numbers in `ℝ³`. -/
theorem surfaceSignature_sub_half_slope_eq_murasugiInvariant_proved
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ ξ : ℚ, (∀ ξ', IsMurasugiInvariant L ξ' ↔ ξ' = ξ) ∧
      ∀ F : Set (EuclideanSpace ℝ (Fin 3)), L.IsSpanningSurface F →
        ∃ (G : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F))) (k : ℤ) (s : ℚ),
          (∀ G', IsGordonLitherlandForm F G' ↔ G' = G) ∧ G.IsSymm ∧
          (∀ k', IsSurfaceSignature F k' ↔ k' = k) ∧ (∀ s', IsSlope L F s' ↔ s' = s) ∧
          k - s / 2 = ξ ∧
          ∀ ε : Fin n → Bool, ∃ σ e : ℤ, (∀ σ', IsSignature (L.reorient ε) σ' ↔ σ' = σ) ∧
            (∀ e', (L.reorient ε).IsBoundaryEulerNumber F e' ↔ e' = e) ∧
            (σ : ℚ) = k + (e : ℚ) / 2 := by
  choose σ hσ using fun ε => exists_signature (L.reorient ε)
  refine ⟨𝔼 ε, (σ ε : ℚ), fun ξ' => ⟨?_, fun h => ⟨σ, hσ, h⟩⟩, fun F hF => ?_⟩
  · rintro ⟨σ', hσ', rfl⟩
    simp only [fun ε => (isSignature_iff_eq (hσ ε)).1 (hσ' ε)]
  have hF' : ∀ ε, (L.reorient ε).IsSpanningSurface F := fun ε => by
    rwa [Link.IsSpanningSurface, Link.carrier_reorient]
  obtain ⟨G, hG⟩ := exists_isGordonLitherlandForm hF
  obtain ⟨r, v, -⟩ := exists_loop_basis hF
  choose e he hu using fun ε => exists_isBoundaryEulerNumber (hF' ε)
  set k := ((LinearMap.BilinForm.toMatrix v G).map (Int.cast : ℤ → ℝ)).signature
  have key : ∀ ε, (σ ε : ℚ) = k + (e ε : ℚ) / 2 := fun ε => by
    have h : (2 * σ ε : ℚ) = 2 * k + e ε := by
      exact_mod_cast two_mul_signature (hF' ε) hG (he ε) (hσ ε) v
    linarith
  refine ⟨G, k, -𝔼 ε, (e ε : ℚ), fun G' => ⟨isGordonLitherlandForm_unique hF hG, fun h => h ▸ hG⟩,
    isSymm_form hF hG, fun k' => isSurfaceSignature_iff_eq hF hG v,
    fun s' => ⟨?_, fun h => ⟨e, he, h⟩⟩, ?_, fun ε => ⟨σ ε, e ε,
      fun σ' => isSignature_iff_eq (hσ ε), fun e' => ⟨hu ε e', fun h => h ▸ he ε⟩, key ε⟩⟩
  · rintro ⟨e', he', rfl⟩
    simp only [fun ε => hu ε _ (he' ε)]
  · simp only [key, Finset.expect_add_distrib, ← Finset.expect_div, Fintype.expect_const]
    ring

end FurtherTheorems.GordonLitherland
