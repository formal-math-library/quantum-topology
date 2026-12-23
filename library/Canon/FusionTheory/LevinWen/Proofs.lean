/-
The ground states of the Levin–Wen model correct local errors: proof.
-/
import Canon.FusionTheory.LevinWen.Statements
import Canon.LatticeConjectures.LevinWen.Proofs.Sandwich
import Canon.Lemmas.LatticeConjectures.LevinWen.General.MeetingHull
import Canon.Lemmas.LatticeConjectures.LevinWen.General.RegionCode

/-!
# The ground states of the Levin–Wen model form an error-correcting code: proof

The faces that meet the set of sites lie in a hull without cycles of its own. On families of vertex
states the projection of the hull compresses an operator inside it to a scalar, because string
segments carry every boundary condition to the vacuum and the plaquettes carry every labelling
inside to the vacuum. The product of all terms of the Hamiltonian absorbs this projection.
-/

namespace FusionTheory

open LatticeConjectures LatticeConjectures.LevinWenNet

universe u

/-- **Levin–Wen ground states correct local errors.** For a unitary fusion category in
coordinates, an operator on sites whose closed faces lie in a disc is compressed by the ground
projection to a multiple of that projection.

Route: the cited source states a conjecture and gives no proof. Qiu and Wang, *Ground subspaces of
topological phases of matter as error correcting codes*, Section 4, prove the property TQO1 for
their reformulated Levin–Wen model by cutting along an annulus in the Turaev–Viro theory;
departure: own proof, without the field theory, by
`LevinWenNet.exists_meetingHull` (a hull from `Surface.exists_hull`),
`LevinWenNet.exists_regionProjection_mul_mul_eq_smul` (segment strings, `exists_legMove`, and
plaquette moves, `exists_mulVec_eq_of_face`, carry a hull to the vacuum by
`exists_mul_mul_eq_smul_of_moves`), `LevinWenNet.exists_termProduct_mul_mul_eq_smul` and
`LevinWen.exists_starProjection_comp_eq`. -/
theorem levinWen_groundSpace_errorCorrecting_proved {M D : Type u} [Fintype M] [DecidableEq M]
    (T : FusionTheory M) {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    (Γ : CombinatorialMapB D V E F) (hΓ : Γ.IsTrivalent) (b : {dir : E → D // Γ.IsBranching dir})
    (A : Set (E ⊕ V))
    (hA : Γ.LiesInDisc
      {p | ∃ d d', Γ.face d = p ∧ Γ.vert d' = Γ.vert d ∧
        (Sum.inl (Γ.edge d') ∈ A ∨ Sum.inr (Γ.vert d) ∈ A)})
    (O : T.LevinWenSpace Γ →L[ℂ] T.LevinWenSpace Γ)
    (hO : Quantum.support O ⊆ A) :
    ∃ c : ℂ, (Quantum.groundSpace (T.levinWenHamiltonian Γ b)).starProjection ∘L O ∘L
        (Quantum.groundSpace (T.levinWenHamiltonian Γ b)).starProjection =
      c • (Quantum.groundSpace (T.levinWenHamiltonian Γ b)).starProjection := by
  classical
  obtain ⟨H, hout, hcyc, hE, hV⟩ := exists_meetingHull hΓ A hA
  obtain ⟨c, hc⟩ := exists_regionProjection_mul_mul_eq_smul (T := T) (dir := b.1)
    (I := innerVerts Γ H)
    (isNormalisedGauge_bondGauge T) hΓ b.2 hout hcyc (innerVerts_subset H)
    (fun d hd => face_mem_of_mem_innerVerts hd) (isLocalOn_liftMatrix b.2 hO hE hV)
  exact LevinWen.exists_starProjection_comp_eq b hΓ
    (exists_termProduct_mul_mul_eq_smul hΓ b hO hE hV hc)

end FusionTheory
