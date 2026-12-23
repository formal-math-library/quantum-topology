import Canon.EulerStructure.Opposite
import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.Setup

/-!
# The conjugation of the Euler structures of a closed manifold

* `ConjectureProofs.GPPV.conj_mk_eq`: the conjugate of the class of a field is that of its
  negative.
* `ConjectureProofs.GPPV.conj_conj`: conjugation is an involution.
-/

open SmoothEulerStructure Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace ConjectureProofs.GPPV

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace.MetrizableSpace M]

/-- The conjugate of the class of `u` is the class of `-u`. -/
theorem conj_mk_eq {u : ∀ x : M, TangentSpace (𝓡 3) x} (hu : IsRelativeVectorField (𝓡 3) u) :
    (mk u hu).conj = mk (fun x => -u x) hu.neg := by
  have hb : ∀ x : M, x ∉ (𝓡 3).boundary M := fun x hx => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)
  have h : IsOppositeField (𝓡 3) u fun x => -u x :=
    ⟨fun _ => 0, fun _ x => -u x, fun x hx => absurd hx (hb x),
      Manifold.continuousOn_tangent_neg (p := fun z : ℝ × M => z.2)
        (hu.1.comp continuous_snd).continuousOn,
      fun _ _ x => neg_ne_zero.2 (hu.2.1 x), fun _ => ⟨rfl, rfl⟩,
      fun _ _ x hx => absurd hx (hb x)⟩
  exact Quotient.sound ((Classical.choose_spec (exists_isOppositeField hu)).homologous h
    (Homologous.of_isRelativeVectorField hu))

/-- Conjugation is an involution of the Euler structures of a closed manifold. -/
theorem conj_conj (σ : Euler M) : σ.conj.conj = σ := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quotient.exists_rep σ
  show (mk u hu).conj.conj = mk u hu
  rw [conj_mk_eq hu, conj_mk_eq]
  congr 1
  exact funext fun x => neg_neg _

end ConjectureProofs.GPPV
