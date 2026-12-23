import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.HomologyVanishes
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.OrthogonalModel
import Canon.Lemmas.InfinityCat.DerivedCategory.RightOrthogonal
import Canon.Lemmas.InfinityCat.RightOrthogonalEquivalence

/-!
# The coconnective representations are the right orthogonal of the connective ones

An equivalence of the derived category of representations with the derived infinity-category of
comodules matches connective and coconnective objects with those of the standard t-structure, so
the right orthogonal of the connective representations is the coconnective ones.

## Main results

* `DerivedGeometry.IsDerivedRepresentationCategory.mem_connectiveRepresentations_iff`,
  `DerivedGeometry.IsDerivedRepresentationCategory.mem_coconnectiveRepresentations_iff`;
* `DerivedGeometry.IsDerivedRepresentationCategory.rightOrthogonal_connectiveRepresentations`.
-/

universe u

open CategoryTheory Limits SSet Simplicial InfinityCat Opposite EnrichedDGCategory

noncomputable section

namespace DerivedGeometry.IsDerivedRepresentationCategory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}} {l : nerve (ComoduleTuple k H) ⟶ L}
  (h : IsDerivedRepresentationCategory k H p l)
  {e : (underlying p : SSet.{u + 1}) ⟶ derivedInfinityCategory (Comod.{u, u, u} k H)}
  (he : ∀ y M, IsPresentedBy p l y M → ∀ i,
    Nonempty ((DerivedHo.complexOf (e.app (op ⦋0⦌) y)).homology i ≅ M.toCochain.homology i))

/-- The homology of the image vanishes where that of a presenting complex does. -/
theorem isZero_homology_iff_homologyVanishes {y : (underlying p : SSet.{u + 1}) _⦋0⦌}
    {M : ComoduleComplex k H} (he : ∀ i, Nonempty ((DerivedHo.complexOf
      (e.app (op ⦋0⦌) y)).homology i ≅ M.toCochain.homology i)) (n : ℤ) :
    IsZero ((derivedUnderlying _ (e.app (op ⦋0⦌) y)).homology n) ↔
      M.toDGModule.HomologyVanishes n := by
  rw [M.homologyVanishes_iff n]
  exact ((homologyReindexIso _ (-n) n (neg_neg n)).symm ≪≫ (he (-n)).some).isZero_iff

include h he

/-- The connective representations are those with image without homology in negative degrees. -/
theorem mem_connectiveRepresentations_iff (y : (underlying p : SSet.{u + 1}) _⦋0⦌) :
    y ∈ connectiveRepresentations p l ↔ e.app (op ⦋0⦌) y ∈ derivedGE _ 0 := by
  refine ⟨fun ⟨M, hM, hv⟩ i hi => (isZero_homology_iff_homologyVanishes (he y M hM) i).2 (hv i hi),
    fun hy => ?_⟩
  obtain ⟨M, hM⟩ := h.exists_isPresentedBy y
  exact ⟨M, hM, fun n hn => (isZero_homology_iff_homologyVanishes (he y M hM) n).1 (hy n hn)⟩

/-- The coconnective representations are those with image without homology in positive
degrees. -/
theorem mem_coconnectiveRepresentations_iff (y : (underlying p : SSet.{u + 1}) _⦋0⦌) :
    y ∈ coconnectiveRepresentations p l ↔ e.app (op ⦋0⦌) y ∈ derivedLE _ 0 := by
  refine ⟨fun ⟨M, hM, hv⟩ i hi => (isZero_homology_iff_homologyVanishes (he y M hM) i).2 (hv i hi),
    fun hy => ?_⟩
  obtain ⟨M, hM⟩ := h.exists_isPresentedBy y
  exact ⟨M, hM, fun n hn => (isZero_homology_iff_homologyVanishes (he y M hM) n).1 (hy n hn)⟩

omit he in
/-- The right orthogonal of the connective representations consists of the coconnective ones,
when cofibres of comodule complexes are mapping cones and the derived infinity-category of
comodules is stable. -/
theorem rightOrthogonal_connectiveRepresentations
    (hC : IsStableCategory (derivedInfinityCategory (Comod.{u, u, u} k H)))
    (hA : DerivedHo.HasConeCofibres (Comod.{u, u, u} k H)) :
    InfinityCat.rightOrthogonal (underlying p : SSet.{u + 1}) (connectiveRepresentations p l) =
      coconnectiveRepresentations p l := by
  obtain ⟨e, heq, he⟩ := h.exists_derivedModel
  have := heq.1
  have := heq.2.1
  ext y
  rw [mem_coconnectiveRepresentations_iff h he,
    ← rightOrthogonal_derivedGE.{u} hA (exists_isSuspension_to hC)]
  exact (heq.mem_rightOrthogonal_iff (fun x => (mem_connectiveRepresentations_iff h he x).symm)
    (fun i hq => mem_derivedGE_of_iso i hq) y).symm

end DerivedGeometry.IsDerivedRepresentationCategory

end
