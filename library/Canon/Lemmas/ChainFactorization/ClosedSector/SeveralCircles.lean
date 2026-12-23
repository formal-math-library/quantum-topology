/-
The closed sector at several circles.
-/
import Canon.ChainFactorization.TCFT
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.HomPresentation
import Canon.Lemmas.ChainFactorization.ClosedSector.EmptyValue
import Canon.Lemmas.ChainFactorization.ClosedSector.HochschildHomology
import Canon.Lemmas.ChainFactorization.ClosedSector.PushforwardValue
import Canon.Lemmas.ChainFactorization.ClosedSector.SeveralObjects
import Canon.Lemmas.ChainFactorization.DerivedExtension.OpenExtension

/-!
# The closed sector at several circles

Circles are joined by disjoint union up to identifications of boundaries, so the value of the
derived extension of an open theory at `C` circles is the tensor power of that at one.  At one
circle it is computed on the theory itself, the morphisms into a circle being freely presented.

* `ClosedSector.value_iso_hochschild`: a quasi-isomorphism from the cyclic bar complex of the
  values of an extended Calabi–Yau category gives the closed sector in all numbers of circles.
-/

universe u

noncomputable section

namespace ChainFactorization.ClosedSector

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory DerivedExtension OpenClosed

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- An identification of boundaries is a closed isomorphism. -/
theorem closedIso_of_boundaryIso {X Y : OpenClosed K d L}
    (e : BoundaryIso X.boundary Y.boundary) : ClosedIso (K := K) X Y :=
  ⟨(relabelIso e).hom, (relabelIso e).inv, ⟨surfaceRelabel_mem e, boundaryChain_surfaceRelabel e⟩,
    ⟨surfaceRelabel_mem e.symm, boundaryChain_surfaceRelabel e.symm⟩, (relabelIso e).hom_inv_id,
    (relabelIso e).inv_hom_id⟩

/-- One circle beside `C` circles is `C + 1` circles. -/
theorem closedIso_tensorObj_closedCircles (C : ℕ) :
    ClosedIso (K := K) (tensorObj (closedCircles K d L 1) (closedCircles K d L C))
      (closedCircles K d L (C + 1)) :=
  closedIso_of_boundaryIso
    { closed := finCongr (Nat.add_comm 1 C)
      intervals := finCongr (Nat.add_zero 0)
      src_eq := fun o => (finCongr (Nat.add_zero 0) o).elim0
      tgt_eq := fun o => (finCongr (Nat.add_zero 0) o).elim0 }

variable [CharZero K]

/-- **The closed sector.**  If the cyclic bar complex of the values of `Ψ` maps by a
quasi-isomorphism of the right degrees to the push-forward of `Φ` at one circle, the derived
push-forward of `Φ` at `C` circles is the `C`th tensor power of the Hochschild chains of `Ψ`; for
no circles the value of `Φ` at the empty boundary type must not be acyclic. -/
theorem value_iso_hochschild (Φ : OpenTCFT K d L) {P : LeftModule.{u, u, u, u} K (Open K d L)}
    {p : P ⟶ Φ.obj} {E : LeftModule.{u, u, u, u} K (OpenClosed K d L)}
    {η : P ⟶ (restrict (openInclusion K d L)).obj E}
    (h : IsDerivedPushforward (openInclusion K d L) p E η)
    (Ψ : UnitalExtendedCalabiYau.{u, u, u} K L d)
    (g : Ψ.WordValues →ₗ[K] (inducedModule (openSplitting K d L)
      (RelMorphisms.top K (Open K d L)) Φ.obj).obj (closedCircles K d L 1))
    (hg : ∀ (W : ClosedWord L) {q : ℤ} {x : Ψ.obj (arcs W.1)}, x ∈ Ψ.deg (arcs W.1) q →
      g (Ψ.wordIncl W x) ∈ (inducedModule (openSplitting K d L)
        (RelMorphisms.top K (Open K d L)) Φ.obj).deg (closedCircles K d L 1) (q + W.size - 1))
    (hq : IsHomologyIso Ψ.wordCyclicBar.boundary ((inducedModule (openSplitting K d L)
      (RelMorphisms.top K (Open K d L)) Φ.obj).d (closedCircles K d L 1)) g) (C : ℕ)
    (hC : C = 0 → ¬ (valueComplex Φ.obj (emptyOpen K d L)).ExactAt 0) :
    (∀ n : ℤ, Nonempty ((valueComplex E (closedCircles K d L C)).homology n ≅
      (chainTensorPower (homologyComplex (hochschildChainComplex Ψ.toAInfinityCategory)) C).X n)) ∧
    Nonempty ((HomologicalComplex.quasiIso (ModuleCat.{u} K) (ComplexShape.down ℤ)).Q.obj
        (valueComplex E (closedCircles K d L C)) ≅
      (HomologicalComplex.quasiIso (ModuleCat.{u} K) (ComplexShape.down ℤ)).Q.obj
        (chainTensorPower (hochschildChainComplex Ψ.toAInfinityCategory) C)) := by
  obtain ⟨-, hE, hp, hη, -⟩ := (exists_isHomotopyInitial_openInclusion Φ).2 P p E η h
  have hu : C = 0 → HasUnitHomology E (closedCircles K d L 0) := fun h₀ =>
    hasUnitHomology_of_quasiIso' hη (hasUnitHomology_of_quasiIso hp
      (exists_generator_of_not_exactAt Φ.property (braiding_emptyOpen K d L) (hC h₀)))
  exact value_iso_chainTensorPower hE (c := closedCircles K d L)
    (closedIso_of_boundaryIso (BoundaryIso.refl _)) closedIso_tensorObj_closedCircles
    (hasHomology_derivedPushforward (openSplitting K d L) h (homPresentation _)
      (Ψ.hasHomology_hochschild g hg hq)) C hu

end ChainFactorization.ClosedSector
