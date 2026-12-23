/-
The double and the conjugacy classes are quasi-Hamiltonian spaces: the proof.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian.Statements
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ConjugacyClassSpace
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Double

/-!
# The basic examples of quasi-Hamiltonian spaces: proof

## Main results

* `LieGroup.isQuasiHamiltonian_double_and_conjugacyClass_proved`.
-/

open Set Function Manifold
open scoped Manifold ContDiff

universe u

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]

/-- The double and the conjugacy classes are quasi-Hamiltonian, proved.

Route: after Alekseev, Malkin and Meinrenken, the form of a class is determined by its values on
generating fields and pulls back along `g ↦ g c g⁻¹` to `(1/2) ((g c)^*θ, g⁻¹^*θ̄)`, whose
derivative is computed by the multiplication identity
(`LieGroup.extDeriv_wedgeOne_pullback_conj`,
`LieGroup.exists_isQuasiHamiltonian_of_homogeneous`).  Departures: the double for simultaneous
conjugation is obtained as the fusion of the two factors of the double with moment map
`(a b, a⁻¹ b⁻¹)`, but the fused form is checked pointwise (`QuasiHamiltonian.double_fused`) and
not by the proposition on this double and the theorem on fusion products that the source cites;
the kernel is read off from the triviality of its intersection with that of the derivative of the
moment map (`LieGroup.isQuasiHamiltonian_of_disjoint`); classes get their charts from orbit slices
(`Manifold.nonempty_sliceAt_orbit`). -/
theorem isQuasiHamiltonian_double_and_conjugacyClass_proved
    (m : OrthogonalStructure I G) (_hm : ∀ X, X ≠ 0 → 0 < m.form X X) :
    (letI : MulAction G (G × G) := MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
      ∃ σ : (p : G × G) → TangentSpace (I.prod I) p [⋀^Fin 2]→L[ℝ] ℝ,
        IsQuasiHamiltonian (I.prod I) m σ (fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹)) ∧
    ∀ c : G,
      letI : MulAction G (MulAction.orbit (ConjAct G) c) :=
        MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
      ∃ (n : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (MulAction.orbit (ConjAct G) c))
        (_ : IsManifold (𝓡 n) ∞ (MulAction.orbit (ConjAct G) c)),
        Manifold.IsEmbeddedSubmanifold (𝓡 n) I
          (Subtype.val : MulAction.orbit (ConjAct G) c → G) ∧
        (∀ p : MulAction.orbit (ConjAct G) c,
          Function.Surjective fun ξ : GroupLieAlgebra I G =>
            generatingVectorField I (𝓡 n) ξ p) ∧
        ∃ σ : (p : MulAction.orbit (ConjAct G) c) → TangentSpace (𝓡 n) p [⋀^Fin 2]→L[ℝ] ℝ,
          m.IsConjugacyClassForm (𝓡 n) Subtype.val σ ∧
          (∀ σ', m.IsConjugacyClassForm (𝓡 n) Subtype.val σ' → σ' = σ) ∧
          IsQuasiHamiltonian (𝓡 n) m σ Subtype.val := by
  refine ⟨⟨_, isQuasiHamiltonian_double m _hm⟩, fun c => ?_⟩
  let : MulAction G (MulAction.orbit (ConjAct G) c) :=
    MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
  obtain ⟨n, i₁, i₂, hemb, hsurj, σ, hσ, huniq, hq⟩ :=
    exists_isQuasiHamiltonian_conjugacyClass m _hm c
  have hgen : ∀ (p : MulAction.orbit (ConjAct G) c) (ζ : GroupLieAlgebra I G),
      mfderiv (𝓡 n) I Subtype.val p (generatingVectorField I (𝓡 n) ζ p) =
        mfderiv I I (fun h : G => h * p.1 * h⁻¹) 1 ζ := fun p ζ => by
    have := hq.contMDiffSMul
    have hg : MDifferentiableAt I (𝓡 n) (fun g : G => g • p) 1 :=
      ((contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable
        (n := ∞) (by simp)) 1
    have hc := mfderiv_comp_apply (g := (Subtype.val : MulAction.orbit (ConjAct G) c → G))
      (f := fun g : G => g • p) 1 ((hemb.contMDiff.mdifferentiable (n := ∞) (by simp)) _) hg ζ
    rw [show (1 : G) • p = p from one_smul G p] at hc
    exact hc.symm
  refine ⟨n, i₁, i₂, hemb, hsurj, σ, fun p v w ξ η hv hw => ?_, fun σ' hσ' => ?_, hq⟩
  · rw [hemb.injective_mfderiv p (hv.trans (hgen p ξ).symm),
      hemb.injective_mfderiv p (hw.trans (hgen p η).symm)]
    exact hσ p ξ η
  · exact huniq σ' fun p ξ η => hσ' p _ _ ξ η (hgen p ξ) (hgen p η)

end LieGroup

end
