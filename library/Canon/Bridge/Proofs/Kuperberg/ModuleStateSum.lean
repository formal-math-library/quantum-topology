/-
The state sums of the representations of an involutory Hopf algebra in the two parts of the library.
-/
import Canon.Bridge.Proofs.Hopf.FDRepModule
import Canon.Bridge.Proofs.StateSum.Category
import Canon.Bridge.Proofs.StateSum.ManifoldInvariant
import Canon.Bridge.Proofs.StateSum.ManifoldInvariantEuclidean
import Canon.Bridge.Proofs.StateSum.Transfer
import Canon.Bridge.Proofs.TensorCat.Pivotal
import Canon.Hopf.Integral
import Canon.Lemmas.Hopf.FDRepPivotal
import Canon.Other.Proofs.Lemmas.HopfAlgebra.Involutory.Modules
import Canon.Other.Proofs.Lemmas.HopfAlgebra.ModuleScalarEnd
import Canon.Other.Proofs.Lemmas.Category.Split.Rigid

/-!
# The category of representations of an involutory Hopf algebra and its state sums

For an involutory Hopf algebra with nonzero dimension over an algebraically closed field, the
representations with the pivotal element `1` form a finite semisimple spherical category of
dimension the dimension of the algebra, and repackaging them as modules of the other part of the library keeps
the traces, hence the Barrett–Westbury state sums.

## Main results

* `Hopf.FDRep.isAdditiveSpherical_one`, `Hopf.FDRep.isFiniteSemisimpleSpherical_one`,
  `Hopf.FDRep.categoryDim_one`.
* `Hopf.FDRep.exists_stateSum_toModule`: one family of simple objects for both categories, with
  the same state sums.
* `Hopf.FDRep.isManifoldInvariant_iff_eq`, `Hopf.FDRep.isManifoldInvariant_iff_eq_euclidean`: the
  state sum invariant of the representations from the state sums of the modules.
-/

universe u v t

noncomputable section

namespace Hopf.FDRep

open CategoryTheory MonoidalCategory Canon
open Module (finrank)
open scoped Manifold ContDiff

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

/-- The representations of an involutory Hopf algebra with the pivotal element `1` form an
additive spherical category. -/
theorem isAdditiveSpherical_one (h : IsInvolutory k H) :
    letI := pivotalCategory (isPivotalElem_one_iff.2 h)
    CategoryTheory.IsAdditiveSpherical k (FDRep k H) := by
  let := pivotalCategory (isPivotalElem_one_iff.2 h)
  refine { toIsSpherical := isSpherical_of_isInvolutory h, algebraMap_bijective := ⟨?_, ?_⟩,
           finite_hom := fun _ _ => inferInstance }
  · intro c d hcd
    simp only [Algebra.algebraMap_eq_smul_one] at hcd
    exact TensorCat.smul_id_injective k id_unit_ne_zero hcd
  · intro f
    exact ⟨f.1 (1 : k), (Algebra.algebraMap_eq_smul_one _).trans (unit_end_val f).symm⟩

/-- Repackaging keeps the scalars of the traces. -/
theorem endScalar_catTrace_toModule [Canon.IsInvolutoryHopf k H] (h : IsInvolutory k H)
    [HasScalarEnd_o k (𝟙_ (FDRep k H))] [HasScalarEnd_o k (𝟙_ (FinDimModule k H))]
    {X : FDRep k H} (f : X ⟶ X) :
    letI := pivotalCategory (isPivotalElem_one_iff.2 h)
    letI := PivotalCategoryB.toOther (FDRep k H)
    letI := FinDimModule.pivotalCategory
      (InvolutoryHopf.isPivotalElement_one (k := k) (A := H))
    endScalar k (catTrace ((toModule k H).map f)) = endScalar k (catTrace f) := by
  let := pivotalCategory (isPivotalElem_one_iff.2 h)
  let := PivotalCategoryB.toOther (FDRep k H)
  let := FinDimModule.pivotalCategory (InvolutoryHopf.isPivotalElement_one (k := k) (A := H))
  have h1 : endScalar k (catTrace f) = LinearMap.trace k X.V f.1 := by
    refine endScalar_eq_iff.2 ?_
    rw [PivotalCategoryB.other_catTrace_eq_rightTrace fun _ => rfl, rightTrace_eq,
      Hopf.quantumTrace_one_left]
  rw [h1]
  refine endScalar_eq_iff.2 (FinDimModule.hom_ext (FGModuleCat.hom_ext (LinearMap.ext_ring ?_)))
  exact (InvolutoryHopf.catTrace_apply_one _ _).trans (mul_one _).symm

variable [FiniteDimensional k H] [IsAlgClosed k]

/-- The representations of an involutory Hopf algebra of nonzero dimension form a finite
semisimple spherical category, with a family of simple objects whose images are one for the
modules, and with the same state sums. -/
theorem exists_stateSum_toModule [Canon.IsInvolutoryHopf k H] [NeZero (finrank k H : k)]
    (h : IsInvolutory k H) :
    letI := pivotalCategory (isPivotalElem_one_iff.2 h)
    letI := PivotalCategoryB.toOther (FDRep k H)
    letI := FinDimModule.pivotalCategory
      (InvolutoryHopf.isPivotalElement_one (k := k) (A := H))
    ∃ (_ : Canon.IsFiniteSemisimpleSpherical k (FDRep k H))
      (_ : Canon.IsFiniteSemisimpleSpherical k (FinDimModule k H))
      (n : ℕ) (S : Fin n → FDRep k H) (hS : IsCompleteSimpleFamily k S)
      (hS' : IsCompleteSimpleFamily k fun a => (toModule k H).obj (S a)),
      StateSum.categoryDimension k S hS = (finrank k H : k) ∧
        ∀ {V : Type t} [DecidableEq V] [Fintype V] (T : OrientedSingularManifold V),
          StateSum.stateSum k T S hS =
            StateSum.stateSum k T (fun a => (toModule k H).obj (S a)) hS' := by
  let := pivotalCategory (isPivotalElem_one_iff.2 h)
  let := PivotalCategoryB.toOther (FDRep k H)
  let := FinDimModule.pivotalCategory (InvolutoryHopf.isPivotalElement_one (k := k) (A := H))
  have hEnd : ∀ X : FinDimModule k H, Simple X → HasScalarEnd_o k X :=
    fun X hX => InvolutoryHopf.hasScalarEnd_of_simple X hX
  have hD := InvolutoryHopf.isFiniteSemisimpleSpherical (k := k) (A := H) hEnd
  have hA : CategoryTheory.IsAdditiveSpherical k (FDRep k H) := isAdditiveSpherical_one h
  have hA' : Canon.IsAdditiveSpherical k (FDRep k H) :=
    CategoryTheory.IsAdditiveSpherical.toOther fun _ => rfl
  have htr : ∀ (X : FDRep k H) (f : X ⟶ X),
      endScalar k (catTrace ((toModule k H).map f)) = endScalar k (catTrace f) :=
    fun X f => endScalar_catTrace_toModule h f
  obtain ⟨n, J, hJ⟩ := InvolutoryHopf.exists_isSplittingFamily hEnd
  let G := (toModule k H).asEquivalence.inverse
  have : (toModule k H).asEquivalence.functor.Additive :=
    inferInstanceAs (toModule k H).Additive
  have : (toModule k H).asEquivalence.functor.Linear k :=
    inferInstanceAs ((toModule k H).Linear k)
  have hGa : G.Additive := (toModule k H).asEquivalence.inverse_additive
  have hG : G.Linear k := (toModule k H).asEquivalence.inverseLinear k
  have hs := hJ.map_of_isEquivalence G
  have hS : IsCompleteSimpleFamily k fun a => G.obj (J a) := hs.isCompleteSimpleFamily k
  have hS' : IsCompleteSimpleFamily k fun a => (toModule k H).obj (G.obj (J a)) :=
    (hs.map_of_isEquivalence (toModule k H)).isCompleteSimpleFamily k
  have hC : Canon.IsFiniteSemisimpleSpherical k (FDRep k H) :=
    { toIsAdditiveSpherical := hA'
      nondegenerate := fun X Y f hf => (toModule k H).map_injective <| by
        rw [(toModule k H).map_zero]
        refine hD.nondegenerate _ fun g => ?_
        obtain ⟨g, rfl⟩ := (toModule k H).map_surjective g
        rw [← Functor.map_comp]
        have h0 := htr _ (g ≫ f)
        rw [hf g, endScalar_eq_iff.2 (zero_smul k (𝟙 (𝟙_ (FDRep k H)))).symm,
          endScalar_eq_iff, zero_smul] at h0
        exact h0
      exists_completeSimpleFamily := ⟨n, _, hS⟩ }
  refine ⟨hC, hD, n, _, hS, hS', ?_, fun T =>
    (StateSum.stateSum_map (toModule k H) htr T hS hS').symm⟩
  refine Eq.trans ?_ (InvolutoryHopf.categoryDimension_eq hEnd hS')
  unfold StateSum.categoryDimension StateSum.familyDimension
  exact Finset.sum_congr rfl fun a _ => by rw [StateSum.qdim_map _ htr]

/-- The category of representations is finite semisimple spherical in this library. -/
theorem isFiniteSemisimpleSpherical_one (h : IsInvolutory k H) (hd : (finrank k H : k) ≠ 0) :
    letI := pivotalCategory (isPivotalElem_one_iff.2 h)
    haveI := isAdditiveSpherical_one h
    CategoryTheory.IsFiniteSemisimpleSpherical k (FDRep k H) := by
  let := pivotalCategory (isPivotalElem_one_iff.2 h)
  have := isAdditiveSpherical_one h
  let := PivotalCategoryB.toOther (FDRep k H)
  have : Canon.IsInvolutoryHopf k H := ⟨h⟩
  have : NeZero (finrank k H : k) := ⟨hd⟩
  obtain ⟨hC, -⟩ := exists_stateSum_toModule.{u, v, 0} h
  exact CategoryTheory.IsFiniteSemisimpleSpherical.of_other fun _ => rfl

/-- The dimension of the category of representations is the dimension of the algebra. -/
theorem categoryDim_one (h : IsInvolutory k H) (hd : (finrank k H : k) ≠ 0) :
    letI := pivotalCategory (isPivotalElem_one_iff.2 h)
    haveI := isAdditiveSpherical_one h
    CategoryTheory.IsAdditiveSpherical.categoryDim k (FDRep k H) = (finrank k H : k) := by
  let := pivotalCategory (isPivotalElem_one_iff.2 h)
  have := isAdditiveSpherical_one h
  let := PivotalCategoryB.toOther (FDRep k H)
  have : Canon.IsInvolutoryHopf k H := ⟨h⟩
  have : NeZero (finrank k H : k) := ⟨hd⟩
  obtain ⟨hC, -, n, S, hS, -, hdim, -⟩ := exists_stateSum_toModule.{u, v, 0} h
  rw [CategoryTheory.IsAdditiveSpherical.categoryDim_eq_other (fun _ => rfl) hS]
  exact hdim

/-- If the state sums of the modules have one value on all oriented triangulations of a closed
oriented manifold, that value is the only state sum invariant of the representations. -/
theorem isManifoldInvariant_iff_eq (h : IsInvolutory k H) [Canon.IsInvolutoryHopf k H]
    [NeZero (finrank k H : k)] {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [BoundarylessManifold (𝓡∂ 3) M]
    (o : Manifold.Orientation (𝓡∂ 3) M) {x : k}
    (hx :
      letI := FinDimModule.pivotalCategory (InvolutoryHopf.isPivotalElement_one (k := k) (A := H))
      ∀ [Canon.IsFiniteSemisimpleSpherical k (FinDimModule k H)] {m : ℕ}
        (J : Fin m → FinDimModule k H) (hJ : IsCompleteSimpleFamily k J) (n : ℕ)
        (T : OrientedSingularManifold (Fin n))
        (e : geometricRealization T.toAbstractSimplicialComplex ≃ₜ Manifold.OverEuclidean 3 M),
        T.IsOrientedTriangulation e (Manifold.OverEuclidean.orientation 3 o).toOther →
          StateSum.stateSum k T J hJ = x)
    (z : k) :
    letI := pivotalCategory (isPivotalElem_one_iff.2 h)
    _root_.StateSum.IsManifoldInvariant k (FDRep k H) M o z ↔ z = x := by
  let := pivotalCategory (isPivotalElem_one_iff.2 h)
  let := PivotalCategoryB.toOther (FDRep k H)
  let := FinDimModule.pivotalCategory (InvolutoryHopf.isPivotalElement_one (k := k) (A := H))
  have := isAdditiveSpherical_one h
  obtain ⟨hC, hD, m, S, hS, hS', -, hT⟩ := exists_stateSum_toModule.{u, v, 0} h
  have hd : (finrank k H : k) ≠ 0 := NeZero.ne _
  exact _root_.StateSum.isManifoldInvariant_iff_eq_of_forall_other_stateSum (fun _ => rfl)
    hS
    (isFiniteSemisimpleSpherical_one h hd) (categoryDim_one h hd ▸ hd) o
    (fun n T e he => (hT T).trans (hx _ hS' n T e he)) z

/-- If the state sums of the modules have one value on all oriented triangulations of a closed
oriented manifold, that value is the only state sum invariant of the representations. -/
theorem isManifoldInvariant_iff_eq_euclidean (h : IsInvolutory k H) [Canon.IsInvolutoryHopf k H]
    [NeZero (finrank k H : k)] {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {x : k}
    (hx :
      letI := FinDimModule.pivotalCategory (InvolutoryHopf.isPivotalElement_one (k := k) (A := H))
      ∀ [Canon.IsFiniteSemisimpleSpherical k (FinDimModule k H)] {m : ℕ}
        (J : Fin m → FinDimModule k H) (hJ : IsCompleteSimpleFamily k J) (n : ℕ)
        (T : OrientedSingularManifold (Fin n))
        (e : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M),
        T.IsOrientedTriangulation e o.toOther →
          StateSum.stateSum k T J hJ = x)
    (z : k) :
    letI := pivotalCategory (isPivotalElem_one_iff.2 h)
    _root_.StateSum.IsManifoldInvariant k (FDRep k H) M o z ↔ z = x := by
  let := pivotalCategory (isPivotalElem_one_iff.2 h)
  let := PivotalCategoryB.toOther (FDRep k H)
  let := FinDimModule.pivotalCategory (InvolutoryHopf.isPivotalElement_one (k := k) (A := H))
  have := isAdditiveSpherical_one h
  obtain ⟨hC, hD, m, S, hS, hS', -, hT⟩ := exists_stateSum_toModule.{u, v, 0} h
  have hd : (finrank k H : k) ≠ 0 := NeZero.ne _
  exact _root_.StateSum.isManifoldInvariant_iff_eq_of_forall_other_stateSum_euclidean (fun _ => rfl)
    hS
    (isFiniteSemisimpleSpherical_one h hd) (categoryDim_one h hd ▸ hd) o
    (fun n T e he => (hT T).trans (hx _ hS' n T e he)) z

end Hopf.FDRep

end
