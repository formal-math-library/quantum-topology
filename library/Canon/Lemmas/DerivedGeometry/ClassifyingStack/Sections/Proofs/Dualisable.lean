import Canon.DerivedGeometry.Representation.CohomologyConditions
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.FiniteCohomology
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.Localisation
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.MatrixRepresentative
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.FiniteObjects
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.DualPair
import Canon.Lemmas.DerivedGeometry.VectRigid.Proofs.Rigid
import Canon.Lemmas.InfinityCat.NerveToHomotopy
import Canon.Lemmas.InfinityCat.Operators.Functor

/-!
# Representations of finite total cohomology are dualisable

In the derived category of representations of an affine group an object of finite total cohomology
is presented by a complex of matrix data, whose dual complex gives a dual, as the passage from
complexes is a symmetric monoidal functor.

## Main results

* `DerivedGeometry.isDualisable_of_mem_finiteCohomologyRepresentations`.
-/

universe u

open CategoryTheory Limits SSet Simplicial InfinityCat InfinityCat.Operators Opposite

noncomputable section

namespace DerivedGeometry

attribute [local instance] HasDerivedCategory.standard

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}} {l : nerve (ComoduleTuple k H) ⟶ L}

/-- Dual pairs of complexes give dual pairs in the homotopy category of a symmetric monoidal
target of the complexes. -/
theorem isDualPair_of_comoduleTuple (hp : IsSymmetricMonoidal p)
    (hl : IsSymMonFunctor (ComoduleTuple.proj k H) p l) {X Y : ComoduleTuple k H}
    (hXY : IsDualPair (ComoduleTuple.toFinPtd k H) X Y) :
    IsDualPair (homotopyIndex p) (Truncated.HomotopyCategory.mk (l.app _ (nerveEquiv.symm X)))
      (Truncated.HomotopyCategory.mk (l.app _ (nerveEquiv.symm Y))) := by
  let C : SymmetricMonoidalInfinityCategory := ⟨L, p, hp⟩
  have : Quasicategory L := quasicategory_total C
  let π : nerve (ComoduleTuple k H) ⟶ nerve FinPtd.{u + 1} := ComoduleTuple.proj k H
  let Ψ : ComoduleTuple k H ⥤ ((truncation 2).obj L).HomotopyCategory :=
    nerveToHo ⋙ Truncated.mapHomotopyCategory ((truncation 2).map l)
  have hπ : ∀ (n : SimplexCategoryᵒᵖ) (F : (nerve (ComoduleTuple k H)).obj n),
      (π.app n F : ComposableArrows FinPtd.{u + 1} n.unop.len) =
        F ⋙ ComoduleTuple.toFinPtd k H := fun _ _ => rfl
  have hind : Ψ ⋙ homotopyIndex p = ComoduleTuple.toFinPtd k H :=
    (Functor.assoc _ _ _).trans ((congrArg (nerveToHo ⋙ ·)
      ((mapHomotopyCategory_comp_indexFunctor (projNerve C) l).trans
        (congrArg (fun g => indexFunctor (D := FinPtd.{u + 1}) g) hl.1))).trans
      (nerveToHo_comp_indexFunctor hπ))
  refine isDualPair_map Ψ ?_ (hind.symm ▸ hXY)
  intro R S f a b φ hφ
  rw [hind] at hφ
  exact isStronglyCocartesian_map_nerveToHo (p := projNerve C) hπ l hl.1 hl.2 f φ hφ

/-- An object of finite total cohomology is dualisable. -/
theorem isDualisable_of_mem_finiteCohomologyRepresentations (hp : IsSymmetricMonoidal p)
    (hl : IsSymMonFunctor (ComoduleTuple.proj k H) p l)
    (h : IsDerivedRepresentationCategory k H p l) {y : (underlying p : SSet.{u + 1}) _⦋0⦌}
    (hy : y ∈ finiteCohomologyRepresentations p l) : IsDualisable p y := by
  obtain ⟨M, ⟨-, z, hz, ⟨eyz⟩⟩, hM⟩ := hy
  obtain ⟨l₀, h₀, -⟩ := id h
  obtain ⟨G, E, hG, ⟨γ⟩⟩ := h.exists_equivalence_derivedCategory l₀ h₀
  obtain ⟨h₁, h₂⟩ := M.hasFiniteTotalCohomology_iff.1 hM
  let Q := DerivedCategory.Q.{u + 1} (C := Comod.{u, u, u} k H)
  let eH := fun i => (DerivedCategory.homologyFunctorFactors (Comod.{u, u, u} k H) i).app M.toCochain
  obtain ⟨K, a, b, hzero, hfin, ⟨eK⟩⟩ := Comod.exists_finite_representative (Q.obj M.toCochain)
    (h₁.subset fun i hi hz => hi (hz.of_iso (eH i))) fun i => by
      have : Module.Finite k ((Comod.forget k H).obj
          ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) i).obj M.toCochain)) := h₂ i
      exact Module.Finite.equiv ((Comod.forget k H).mapIso (eH i).symm).toLinearEquiv
  obtain ⟨d, e, c, D, hd, ⟨iK⟩⟩ := ComoduleComplex.exists_matrixData_iso K hzero hfin
  have hX : ∀ N : ComoduleComplex k H, G.obj (ComoduleTuple.point N) =
      Truncated.HomotopyCategory.mk (l₀.app _ (ComoduleTuple.objectVertex N)) := fun N =>
    congrArg (fun a => a.left) (hG (𝟙 (ComoduleTuple.point N)))
  let i : G.obj (ComoduleTuple.point (ComoduleComplex.ofMatrixData hd)) ≅
      G.obj (ComoduleTuple.point M) :=
    E.functor.preimageIso (γ.app (ComoduleTuple.point (ComoduleComplex.ofMatrixData hd)) ≪≫
      Q.mapIso iK ≪≫ eK ≪≫ (γ.app (ComoduleTuple.point M)).symm)
  have hz' : z = l₀.app _ (ComoduleTuple.objectVertex M) := Subtype.ext (hz.trans
    (congrArg (fun φ : (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) ⟶ L =>
      φ.app (op ⦋0⦌) (ComoduleTuple.objectVertex M)) h₀).symm)
  have hv : ∀ N : ComoduleComplex k H, (l₀.app _ (ComoduleTuple.objectVertex N)).1 =
      l.app (op ⦋0⦌) (nerveEquiv.symm (ComoduleTuple.single N)) := fun N =>
    congrArg (fun φ : (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) ⟶ L =>
      φ.app (op ⦋0⦌) (ComoduleTuple.objectVertex N)) h₀
  refine isDualisable_of_iso (C := ⟨L, p, hp⟩) (b := l₀.app _
      (ComoduleTuple.objectVertex (ComoduleComplex.ofMatrixData hd)))
    (eyz ≪≫ eqToIso (congrArg SSet.hoObj hz') ≪≫ eqToIso (hX M).symm ≪≫ i.symm ≪≫
      eqToIso (hX _)) ?_
  refine ⟨l₀.app _ (ComoduleTuple.objectVertex (ComoduleComplex.ofMatrixData hd.dual)), ?_⟩
  rw [hv, hv]
  exact isDualPair_of_comoduleTuple hp hl hd.isDualPair

end DerivedGeometry
