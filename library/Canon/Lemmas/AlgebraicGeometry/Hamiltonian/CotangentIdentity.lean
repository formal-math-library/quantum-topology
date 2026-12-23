import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentBundle
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.UnitLeft
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.UnitRight
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.ZeroFibre
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.CotangentUnit

/-!
# The cotangent bundles are the identities

Hamiltonian algebras of two groups compose by Hamiltonian reduction. The cotangent bundle `T*G` is
the identity of `G`, and this describes it: an algebra that composes in this way is `T*G`.

## Main results

* `HamiltonianAlgebra.exists_isCotangent_iff_isomorphic`: every group has a cotangent bundle, and
  only one up to isomorphism.
* `HamiltonianAlgebra.isCotangent_iff_isComposite`: the cotangent bundles are the identities.
-/

namespace HamiltonianAlgebra

variable {G : ComplexAlgebraicGroup}

/-- **Every group has a cotangent bundle**, and it is unique up to isomorphism. -/
theorem exists_isCotangent_iff_isomorphic (G : ComplexAlgebraicGroup) :
    ∃ T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ G),
      ∀ T', T'.IsCotangent ↔ T.Isomorphic T' := by
  have := G.finiteType
  have := HopfAlgebra.smooth_of_finiteType_of_charZero ℂ G.functions
  obtain ⟨T, hT, -⟩ := exists_isCotangent_of_smooth G
  exact ⟨T, fun T' ↦ ⟨fun h ↦ (isComposite_cotangent_left T' h T).iff_isomorphic.1
    (isComposite_cotangent_right T' T hT), hT.of_isomorphic⟩⟩

/-- **The cotangent bundle `T*G` is the identity of `G`**: an algebra `T` of `G × G` is `T*G`
exactly when the composite of `T` with every algebra `X` of `G` and another group is `X`. -/
theorem isCotangent_iff_isComposite
    {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ G)} :
    T.IsCotangent ↔ ∀ (H : ComplexAlgebraicGroup)
      (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ H)),
        IsComposite T X X := by
  have := G.finiteType
  have := HopfAlgebra.smooth_of_finiteType_of_charZero ℂ G.functions
  refine ⟨fun h _ ↦ isComposite_cotangent_left T h, fun h ↦ ?_⟩
  obtain ⟨C, hC⟩ := exists_isCotangent_iff_isomorphic G
  have hC' : C.IsCotangent := (hC C).2 ⟨.refl, by simp⟩
  exact (hC T).2 ((h G C).iff_isomorphic.1 (isComposite_cotangent_right T C hC'))

end HamiltonianAlgebra
