/-
The signature formula of Gordon and Litherland: proof.
-/
import Canon.Knot.GordonLitherland.Statements
import Canon.Lemmas.FurtherTheorems.GordonLitherland.Proofs.Signature

/-!
# The Gordon–Litherland signature formula

A spanning surface of zero slope and a Seifert surface cross one auxiliary surface as crossed
pairs, so their forms have one signature, which is that of the link.  A crosscap at a component
changes the slope of that component by two and the signature of the form by one, so induction on
the slopes gives the formula for every spanning surface.

## Main results

* `Knot.signature_eq_gordonLitherlandForm_add_half_eulerNumber_proved`.
-/

open scoped Manifold
open AlgebraicTopology Knot.GordonLitherland FurtherTheorems.GordonLitherland

noncomputable section

namespace Knot

variable {n : ℕ}

/-- **The Gordon–Litherland signature formula.**  The proof of
`Knot.signature_eq_gordonLitherlandForm_add_half_eulerNumber`.

Route: the source only cites Gordon and Litherland.  The first homology has a basis carried by
loops, `FurtherTheorems.GordonLitherland.exists_loop_basis`, in which the transfer linking numbers are
the matrix of the only Gordon–Litherland form
(`FurtherTheorems.GordonLitherland.exists_isGordonLitherlandForm`,
`FurtherTheorems.GordonLitherland.isGordonLitherlandForm_unique`).  Twice the boundary Euler number is
minus the sum of the transfer numbers of the components,
`Knot.GordonLitherland.two_mul_boundaryEulerNumber`.  Every link has a signature, an invariant of
isotopy (`Knot.GordonLitherland.exists_isSignature`,
`Knot.GordonLitherland.isSignature_of_isotopicB`).  The form of a Seifert surface is `V + Vᵀ`, as
with Gordon and Litherland, by `Knot.GordonLitherland.isTransferMatrix_add_transpose`.  Where every
column of transfer numbers sums to zero, the surface and a Seifert surface are crossed in circles by
one auxiliary surface, `Knot.GordonLitherland.exists_crossedPairs_seifertSurface`, and crossed
surfaces have forms of one signature, `Knot.GordonLitherland.IsCrossedPair.isSymm_and_signature_eq`.
The other surfaces come down to this case by induction in
`FurtherTheorems.GordonLitherland.isSymm_and_four_mul_signature_eq`: column sums are multiples of four
(`Knot.GordonLitherland.four_dvd_sum_transfer`), and a crosscap moves one of them by four
(`Knot.GordonLitherland.EdgeBox.exists_transfer_arcLink`) and the signature by one
(`Matrix.signature_fromBlocks_unit`), since its core is one more loop, of transfer number `±1` with
itself (`Knot.GordonLitherland.EdgeBox.isTransferLinkingNumber_coreLoop`).

Departures: the intersection form of the branched double cover of the ball, the signature theorem
for such covers and Novikov additivity are not used, and neither are moves between any two spanning
surfaces; the forms of two surfaces are compared directly by linking numbers in `ℝ³`.  The
connectedness of the surface is not used. -/
theorem signature_eq_gordonLitherlandForm_add_half_eulerNumber_proved (hn : 0 < n)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (F : Set (EuclideanSpace ℝ (Fin 3)))
    (hF : L.IsSpanningSurface F) (_hconn : IsConnected F) :
    ∃ (G : LinearMap.BilinForm ℤ
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F)))
      (e σ : ℤ),
      IsGordonLitherlandForm F G ∧ G.IsSymm ∧
      (∀ G', IsGordonLitherlandForm F G' → G' = G) ∧
      L.IsBoundaryEulerNumber F e ∧ (∀ e', L.IsBoundaryEulerNumber F e' → e' = e) ∧
      IsSignature L σ ∧ (∀ σ', IsSignature L σ' → σ' = σ) ∧
      (∃ r, Nonempty (Module.Basis (Fin r) ℤ
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F)))) ∧
      ∀ (r : ℕ) (v : Module.Basis (Fin r) ℤ
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F))),
        2 * σ = 2 * ((LinearMap.BilinForm.toMatrix v G).map (Int.cast : ℤ → ℝ)).signature + e := by
  obtain ⟨G, hG⟩ := exists_isGordonLitherlandForm hF
  obtain ⟨e, he, hu⟩ := exists_isBoundaryEulerNumber hF
  obtain ⟨σ, hσ⟩ := exists_isSignature hn L
  obtain ⟨r, v, -⟩ := exists_loop_basis hF
  refine ⟨G, e, σ, hG, isSymm_of_isGordonLitherlandForm hn hF hG,
    fun _ => isGordonLitherlandForm_unique hF hG, he, hu, hσ, fun σ' hσ' => ?_, ⟨r, ⟨v⟩⟩,
    fun _ => two_mul_signature_eq hn hF hG he hσ⟩
  obtain ⟨k, A, hA⟩ := hσ.1
  rw [← hσ.2 k A hA, hσ'.2 k A hA]

end Knot
