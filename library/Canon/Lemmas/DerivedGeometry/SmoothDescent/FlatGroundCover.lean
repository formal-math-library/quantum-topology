import Canon.Lemmas.DerivedGeometry.DGModule.TensorPolynomial
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveSections
import Canon.Lemmas.DerivedGeometry.Postnikov.ConerveImage
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CoveredDescent

/-!
# Descent to the points over algebras under a faithfully flat one

Let `S` be a semifree algebra that is faithfully flat over the ground ring, for instance a
resolution of an extension of a ground field.  Over any left fibration coCartesian sections of the
family of modules descend to the points over the algebras that receive a map from `S`: under an
algebra `R` these are the algebras receiving a map from `S ⊗ R`, which is faithfully flat over `R`.

## Main results

* `DerivedGeometry.isFaithfullyFlatMap_tensorRight`: products with faithfully flat algebras.
* `DerivedGeometry.descends_of_pointsUnder`: descent.
* `DerivedGeometry.isFaithfullyFlatMap_resolvedObj`: resolutions over a field.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends)
open CommDGAlgCat (IsFaithfullyFlatMap homologyZeroMap tensorRight tensorLeft tensorDesc tensorMap
  eq_zero_of_mem_degreeZeroDeg zeroClassEquiv)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {A Q : CommDGAlgCat.{u} k}

/-- The second factor of a product with a faithfully flat algebra is faithfully flat. -/
theorem isFaithfullyFlatMap_tensorRight (η : groundAlgebra k ⟶ A) (hη : IsFaithfullyFlatMap η)
    (hQ : IsSemifree Q) : IsFaithfullyFlatMap (tensorRight A Q) := by
  have hη' : CommDGAlgCat.IsFlatMap η := ⟨hη.1.flat, hη.2⟩
  refine ⟨?_, (isFlatMap_tensorRight η hη' hQ).2⟩
  have h₁ := CommDGAlgCat.bijective_homologyZeroMap_of_isHomologyBijective
    (isHomologyBijective_tensorRight_groundAlgebra Q)
  have h₂ := faithfullyFlat_homologyZeroMap_tensor η hQ hη' hη.1
  rw [tensorRight_eq_comp η, CommDGAlgCat.homologyZeroMap_comp]
  exact RingHom.FaithfullyFlat.stableUnderComposition _ _ (.of_bijective h₁) h₂

variable [Algebra ℚ k] {R S T : (semifreeAlgebras k).Obj}

/-- The product with `S` receives maps under `R` exactly as `S` does. -/
theorem nonempty_edge_tensorRight_iff
    (b : (altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)) _⦋0⦌) :
    Nonempty (Edge (altSlice.edgeVertex (algebraVertex R)
      (algebraEdge (S := ⟨_, isSemifree_tensor S.2 R.2⟩) (tensorRight S.1 R.1))) b) ↔
    Nonempty (Edge (algebraVertex S)
      ((altSlice.forget (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)).app _ b)) := by
  have := quasicategory_dgAlgebra k
  let P : (semifreeAlgebras k).Obj := ⟨_, isSemifree_tensor S.2 R.2⟩
  constructor
  · rintro ⟨e⟩
    have hP : leftFibrations
        (altSlice.forget (SSet.const (algebraVertex S) : Δ[0] ⟶ DGAlgebra k)) :=
      altSlice.leftFibrations_forget _
    refine (mem_imageVertices_forget_iff _ _).1 (imageVertices_of_edge hP
      ((e.map (altSlice.forget _)).ofEq (forget_app_edgeVertex _) rfl)
      ((mem_imageVertices_forget_iff _ _).2 ⟨algebraEdge (S := P) (tensorLeft S.1 R.1)⟩))
  · rintro ⟨σ⟩
    obtain ⟨T, hT⟩ : ∃ T, algebraVertex T =
        (altSlice.forget (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)).app _ b :=
      ⟨algebraOf _, algebraVertex_algebraOf _⟩
    obtain ⟨s, hs⟩ := exists_algebraEdge_eq (σ.ofEq rfl hT.symm)
    obtain ⟨r, hr⟩ := exists_algebraEdge_eq ((slicePointEdge b).ofEq rfl hT.symm)
    obtain ⟨e, -⟩ := exists_edge_edgeVertex_comp (S := P) (tensorRight S.1 R.1) (tensorDesc s r)
    refine ⟨e.ofEq rfl (eq_of_slicePointEdge_eq ?_)⟩
    rw [slicePointEdge_edgeVertex, CommDGAlgCat.tensorRight_tensorDesc, hr]
    rfl

/-- In every slice the points over algebras under a faithfully flat one are the objects receiving
a map from a faithfully flat cover. -/
theorem exists_slice_pointsUnder (η : groundAlgebra k ⟶ S.1) (hη : IsFaithfullyFlatMap η)
    {Y : SSet.{u + 1}} (π : Y ⟶ DGAlgebra k) (x : Y _⦋0⦌) {x' : (DGAlgebra k) _⦋0⦌}
    (hx : SSet.const x ≫ π = (SSet.const x' : Δ[0] ⟶ DGAlgebra k)) :
    ∃ P : Set ((altSlice (SSet.const x' : Δ[0] ⟶ DGAlgebra k)) _⦋0⦌),
      (∀ a, (altSlice.forget (SSet.const x : Δ[0] ⟶ Y)).app _ a ∈
          {y | Nonempty (Edge (algebraVertex S) (π.app _ y))} ↔
        (altSlice.postcomp π hx).app _ a ∈ P) ∧
      Descends (moduleFamilyProj k)
        (altSlice.forget _ ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)))
        (InfinityCat.fullSubcomplex _ P).ι := by
  obtain ⟨R, rfl⟩ : ∃ R, algebraVertex R = x' := ⟨algebraOf x', algebraVertex_algebraOf x'⟩
  let P : (semifreeAlgebras k).Obj := ⟨_, isSemifree_tensor S.2 R.2⟩
  refine ⟨_, fun a => ?_, descends_receiving_of_faithfullyFlat
    (fun R S φ hφ X hX hR => (sections_clauses_of_conerve hX hφ hR).2.2.2.1)
    (S := P) (tensorRight S.1 R.1) (isFaithfullyFlatMap_tensorRight η hη R.2)⟩
  refine Iff.trans ?_ ((nonempty_edge_tensorRight_iff (S := S) _).symm.trans
    (mem_imageVertices_forget_iff _ _).symm)
  rw [forget_app_postcomp]
  rfl

/-- **Sections over a left fibration descend to a set of points with those over algebras under a
faithfully flat one.** -/
theorem descends_of_pointsUnder (η : groundAlgebra k ⟶ S.1) (hη : IsFaithfullyFlatMap η)
    {Y : SSet.{u + 1}} {π : Y ⟶ DGAlgebra k} (hπ : leftFibrations π) {W : Set (Y _⦋0⦌)}
    (hW : ∀ {a b : Y _⦋0⦌}, Edge a b → a ∈ W → b ∈ W)
    (h : ∀ y, Nonempty (Edge (algebraVertex S) (π.app _ y)) → y ∈ W) :
    Descends (moduleFamilyProj k) (π ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)))
      (InfinityCat.fullSubcomplex Y W).ι := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  have hle : InfinityCat.fullSubcomplex Y {y | Nonempty (Edge (algebraVertex S) (π.app _ y))} ≤
      InfinityCat.fullSubcomplex Y W := fun _ _ hx e => h _ (hx e)
  exact (MarkedPair.descends_homOfLE_of_forall_slice_base hq hπ _ hW hle fun x _ _ hx =>
    exists_slice_pointsUnder η hη π x hx).of_comp_right
      (MarkedPair.descends_fullSubcomplex_of_forall_slice_base hq hπ _ _ fun x _ hx =>
        exists_slice_pointsUnder η hη π x hx)

section Field

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- Over a field the resolution of an algebra that is not zero is faithfully flat. -/
theorem isFaithfullyFlatMap_resolvedObj (A : CommAlgCat.{u} k) [Nontrivial A]
    (η : groundAlgebra k ⟶ (resolvedObj k A).1) : IsFaithfullyFlatMap η := by
  have hη : CommDGAlgCat.IsFlatMap η := .of_comp_bijective (isHomologyBijective_resolutionProj
    fun _ hi => eq_bot_iff.2 fun _ hx => eq_zero_of_mem_degreeZeroDeg hi.ne hx)
      (isFlatMap_ofAlgebra_of_scalars (H := A) _)
  refine ⟨RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.2 ⟨hη.1, fun p => ?_⟩, hη.2⟩
  let e : k ≃+* (groundAlgebra k).homologyZero :=
    (RingEquiv.ofBijective _ bijective_algebraMap_zeroHomology_scalars).trans
      (zeroClassEquiv (groundAlgebra k))
  have : Subsingleton (PrimeSpectrum (groundAlgebra k).homologyZero) :=
    (PrimeSpectrum.comapEquiv e).symm.toEquiv.subsingleton
  have : Nontrivial (resolvedObj k A).1.homologyZero :=
    ((zeroClassEquiv (resolvedObj k A).1).symm.trans (resolvedZeroHomologyEquiv A)).nontrivial
  exact ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩

end Field

end DerivedGeometry

end
