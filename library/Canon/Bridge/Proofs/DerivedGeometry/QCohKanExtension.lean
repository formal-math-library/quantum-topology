import Canon.Bridge.Proofs.DerivedGeometry.AffineDensity
import Canon.Bridge.Proofs.DerivedGeometry.QCohLimits
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Smallness
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.PreservesLimitsOp
import Canon.Lemmas.Links2.Proofs.KanExtension.FullPart
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Quasi-coherent sheaves as a right Kan extension

Every prestack is the colimit of the affine prestacks over it, and `QCoh` carries colimits of
prestacks to limits of DG categories.  So the DG category of sheaves on a prestack is the limit of
the DG categories of sheaves on the affine prestacks over it: `QCoh` is the right Kan extension of
its restriction to affine prestacks.  A functor between opposites is a right Kan extension when its
opposite is a left one.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, Chapter 3, 1.1.3.

## Main results

* `DerivedGeometry.Prestack.isColimitCocone_comp_qcohOp`: colimits of prestacks.
* `DerivedGeometry.Prestack.isPointwiseLeftKanExtension_qcohOp`: the Kan extension.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable (k : Type u) [CommRing k]

/-- The affine prestacks, as a full part of all prestacks. -/
abbrev affines : (prestacks k).Subcomplex :=
  (prestacks k).fullSubcomplex_o fun v => ∃ A, CoherentNerve.vertexOf (Spec A) = v

variable [Algebra ℚ k]

/-- The functor `QCoh` from prestacks to the opposite of DG categories. -/
abbrev qcohOp : prestacks k ⟶ (DGCatCont k).op :=
  opFunctorCompOpFunctorIso.inv.app (prestacks k) ≫ opFunctor.map (qcohFunctor (k := k))

variable {k}

/-- **`QCoh` carries small colimits of prestacks to limits of DG categories.** -/
theorem isColimitCocone_comp_qcohOp {K : SSet.{u + 2}} (hK : ∀ n, Small.{u + 1} (K.obj n))
    {c : K ⊗ Δ[1] ⟶ prestacks k} {Z : (prestacks k) _⦋0⦌}
    (hc : InfinityCat.IsColimitCocone c Z) :
    InfinityCat.IsColimitCocone (c ≫ qcohOp k) ((qcohOp k).app _ Z) := by
  obtain ⟨_, hlim⟩ := exists_preservesSmallLimits_qcohFunctor.{u + 1}
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
  have : ∀ Y Z : Prestack k, KanComplex (SimplicialCategory.sHom Y Z) := fun Y Z =>
    SSet.kanComplex_overSHom Y.obj Z.obj Z.property
  have : Quasicategory (prestacks k) := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory (DGCatCont k) := CoherentNerve.quasicategory_simplicialNerve
    (C := (CocompleteDGCategory.subcategory k).Obj)
  have : Quasicategory (prestacks k).op := JoyalHorn.quasicategory_op
  have : Quasicategory (opFunctor.obj (prestacks k).op) :=
    JoyalHorn.quasicategory_op (S := (prestacks k).op)
  have : Quasicategory (opFunctor.obj (DGCatCont k)) :=
    JoyalHorn.quasicategory_op (S := DGCatCont k)
  have h := (preservesSmallColimits_iff _).1 (preservesSmallColimits_opFunctor_map hlim) K hK _ _
    (hc.comp_iso (opFunctorCompOpFunctorIso.symm.app (prestacks k)))
  simpa using h

/-- **`QCoh` is the right Kan extension of its restriction to affine prestacks**: the DG category
of sheaves on a prestack is the limit of those on the affine prestacks over it. -/
theorem isPointwiseLeftKanExtension_qcohOp [Quasicategory (prestacks k)]
    [Quasicategory (DGCatCont k).op] :
    InfinityFoundations.IsPointwiseLeftKanExtension (affines k).ι ((affines k).ι ≫ qcohOp k)
      (qcohOp k) (fst _ _ ≫ (affines k).ι ≫ qcohOp k) := by
  refine (Published2.Links.KanExtension.forall_isExtendedAt_iff _ _).1 fun Z => ?_
  have : Small.{u + 1} {v : (prestacks k) _⦋0⦌ // ∃ A, CoherentNerve.vertexOf (Spec A) = v} :=
    small_of_surjective (f := fun A : (animatedAlgebras k) _⦋0⦌ => (⟨_, A, rfl⟩ :
      {v : (prestacks k) _⦋0⦌ // ∃ A, CoherentNerve.vertexOf (Spec A) = v}))
        fun ⟨_, A, hA⟩ => ⟨A, Subtype.ext hA⟩
  have hc := isColimitCocone_comp_qcohOp
    ((hasSmallSimplices_simplicialNerve (Prestack k)).small_slice _ Z)
    (isColimitCocone_iff_isColimitCylinder.2 (isExtendedAt_spec Z))
  rw [Category.comp_id] at hc
  exact isColimitCocone_iff_isColimitCylinder.1 hc

end DerivedGeometry.Prestack

end
