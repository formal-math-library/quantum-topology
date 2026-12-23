/-
Duals of tilting modules are tilting: proof.
-/
import Canon.Export.QuantumGroup.DualTiltingModule.Statements
import Canon.Lemmas.Export.QuantumGroup.DualTilting

/-!
# The dual of a tilting module: proof

Passing to annihilators turns a Weyl filtration into a filtration by duals of Weyl modules.  A
pivotal element identifies a finite-dimensional module with its double dual, so it turns a
filtration by duals of Weyl modules into one by Weyl modules.
-/

namespace Export

open QuantumGroup Tilting

/-- The dual of a finite-dimensional tilting module is tilting.

Route: the annihilators of a Weyl filtration, `Tilting.HasFiltration.dual`, for the dual Weyl
filtration; `Export.HasFiltration.of_dual`, by the isomorphism with the double dual that the
pivotal element gives, for the Weyl filtration.  The older theorem `isTilting_rightDual` has the
same two steps over older definitions. -/
theorem isTilting_dualRep_of_isPivotalElem_proved {I : Type*} [Fintype I] (C : CartanDatum I)
    (hC : C.IsFiniteType) {k : Type*} [Field k] (ζ : kˣ)
    {g : RestrictedUq (RootDatum.rootLattice C) k ζ}
    (hg : letI := restrictedHopfAlgebra (RootDatum.rootLattice C) k ζ hC
      Hopf.IsPivotalElem k g)
    (X : Type*) [AddCommGroup X] [Module k X]
    [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) X] [FiniteDimensional k X]
    (h : IsTiltingOfIsFiniteType C hC k ζ X) :
    letI := restrictedHopfAlgebra (RootDatum.rootLattice C) k ζ hC
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k X) :=
      Module.compHom _ (Hopf.dualRep (Algebra.lsmul k k X :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X)).toRingHom
    IsTiltingOfIsFiniteType C hC k ζ (Module.Dual k X) := by
  let _ := restrictedHopfAlgebra (RootDatum.rootLattice C) k ζ hC
  let W : {x : I → ℤ // C.IsDominant x} → Type _ := fun x => Tilting.WeylModule C k ζ x.1
  let _ : ∀ i, Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k (W i)) :=
    fun i => dualModule k _ (W i)
  have hact : ∀ i : {x : I → ℤ // C.IsDominant x},
      Tilting.WeylModule.action C k ζ i.1 = Algebra.lsmul k k (W i) :=
    fun i => AlgHom.ext fun u => LinearMap.ext fun w => rfl
  refine ⟨HasFiltration.of_dual (W := W) hg ?_, ?_⟩
  · obtain ⟨n, F, h0, h1, hle, hquot⟩ := h.2
    refine ⟨n, F, h0, h1, hle, fun j => ?_⟩
    obtain ⟨x, e, he⟩ := hquot j
    exact ⟨x, ⟨{ e with map_smul' := fun u q => (he u q).trans (by rw [hact x]; rfl) }⟩⟩
  · obtain ⟨n, F, h0, h1, hle, hquot⟩ := Tilting.HasFiltration.dual (k := k) (W := W) h.1
    refine ⟨n, F, h0, h1, hle, fun j => ?_⟩
    obtain ⟨x, ⟨e⟩⟩ := hquot j
    exact ⟨x, e.toAddEquiv, fun u q => (e.map_smul u q).trans (by rw [hact x]; rfl)⟩

end Export
