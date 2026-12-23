/-
The ground states of a pointed Levin–Wen model correct local errors: proof.
-/
import Canon.LatticeConjectures.LevinWen.Statements
import Canon.LatticeConjectures.LevinWen.Proofs.PointedGroundCode
import Canon.Lemmas.LatticeConjectures.Surface.GaugeRegion

/-!
# Proof of the pointed case of the Levin–Wen code conjecture
-/

namespace LatticeConjectures

universe u

/-- **Pointed Levin–Wen ground states correct local errors.** The labels form a group and the
ground states are the functions on the flat labellings that gauge transformations move by their
phases. A change of a flat labelling in a disc is a gauge transformation supported in the disc,
and all flat labellings look alike there, so an operator in the disc acts as a scalar.

Route: the cited source states a conjecture and gives no proof; departure: own proof, by
`Pointed.exists_group`, `Surface.exists_isGaugeRegion_of_meeting` and
`Pointed.exists_starProjection_groundSpace_comp_eq`. -/
theorem levinWen_groundSpace_errorCorrecting_of_isPointed_proved {M D : Type u} [Fintype M]
    [DecidableEq M] (T : FusionTheory M) (hT : IsPointed T) {V E F : Type*} [Fintype D]
    [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype F]
    [DecidableEq F] (Γ : CombinatorialMapB D V E F) (hΓ : Γ.IsTrivalent)
    (b : {dir : E → D // Γ.IsBranching dir}) (A : Set (E ⊕ V))
    (hA : Γ.LiesInDisc
      {p | ∃ d d', Γ.face d = p ∧ Γ.vert d' = Γ.vert d ∧
        (Sum.inl (Γ.edge d') ∈ A ∨ Sum.inr (Γ.vert d) ∈ A)})
    (O : T.LevinWenSpace Γ →L[ℂ] T.LevinWenSpace Γ)
    (hO : Quantum.support O ⊆ A) :
    ∃ c : ℂ, (Quantum.groundSpace (T.levinWenHamiltonian Γ b)).starProjection ∘L O ∘L
        (Quantum.groundSpace (T.levinWenHamiltonian Γ b)).starProjection =
      c • (Quantum.groundSpace (T.levinWenHamiltonian Γ b)).starProjection := by
  obtain ⟨_, hV⟩ := Pointed.exists_group T hT
  obtain ⟨Fc, W, hR⟩ := Surface.exists_isGaugeRegion_of_meeting hΓ M A hA
  exact Pointed.exists_starProjection_groundSpace_comp_eq hV Γ hΓ b hR O hO

end LatticeConjectures
