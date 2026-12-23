import Canon.Bridge.Proofs.InfinityCat.SectionKan.Evaluation
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.SectionKan.AlgebraSections

/-!
# The forgetful maps of algebras as evaluation of sections

A left adjoint of evaluation at the corolla of the sections that send inert arrows to coCartesian
edges gives one of the forgetful map of commutative algebras, and of that of associative
algebras.

## Main results

* `InfinityCat.SectionKan.exists_adjunction_commutativeAlgebraForget_of`
* `InfinityCat.SectionKan.exists_adjunction_associativeAlgebraForget_of`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat.SectionKan

/-- Left adjoints are transported along an equality of subcomplexes. -/
theorem exists_adjunction_of_subcomplex_eq {Y Z : SSet.{u}} {A A' : Y.Subcomplex}
    {Z' : Z.Subcomplex} (h : A = A') (g : Y ⟶ Z) {f : (A : SSet.{u}) ⟶ Z'}
    {f' : (A' : SSet.{u}) ⟶ Z'} (hf : f ≫ Z'.ι = A.ι ≫ g) (hf' : f' ≫ Z'.ι = A'.ι ≫ g)
    (hadj : ∃ (hC : Quasicategory (Z' : SSet.{u})) (hA : Quasicategory (A' : SSet.{u}))
      (F : (⟨_, hC⟩ : QCat.{u}) ⟶ ⟨_, hA⟩),
      Nonempty (InfinityCat.Adjunction F (ObjectProperty.homMk f'))) :
    ∃ (hA : Quasicategory (A : SSet.{u})) (hC : Quasicategory (Z' : SSet.{u}))
      (F : (⟨_, hC⟩ : QCat.{u}) ⟶ ⟨_, hA⟩),
      Nonempty (InfinityCat.Adjunction F (ObjectProperty.homMk f)) := by
  subst h
  obtain rfl : f = f' := (cancel_mono Z'.ι).1 (hf.trans hf'.symm)
  obtain ⟨hC, hA, F, hF⟩ := hadj
  exact ⟨hA, hC, F, hF⟩

/-- A left adjoint of evaluation gives free commutative algebras. -/
theorem exists_adjunction_commutativeAlgebraForget_of {X : SSet.{u}}
    (q : X ⟶ nerve FinPtd.{u})
    (h : ∃ (hA : Quasicategory (fibre q (nerveEquiv.symm (FinPtd.of 1)) : SSet.{u}))
      (hB : Quasicategory (fullSections q (𝟙 (nerve FinPtd.{u}))
        (cartesianCondition q (𝟙 (nerve FinPtd.{u})) FinPtd.inertMaps) : SSet.{u}))
      (F : (⟨_, hA⟩ : QCat.{u}) ⟶ ⟨_, hB⟩),
      Nonempty (InfinityCat.Adjunction F (ObjectProperty.homMk
        (evalSection q (𝟙 (nerve FinPtd.{u}))
          (cartesianCondition q (𝟙 (nerve FinPtd.{u})) FinPtd.inertMaps)
          (nerveEquiv.symm (FinPtd.of 1)))))) :
    ∃ (hX : Quasicategory (commutativeAlgebras (q : X ⟶ NFin.{u})))
      (hC : Quasicategory (underlying (q : X ⟶ NFin.{u}) : SSet.{u}))
      (F : (⟨_, hC⟩ : QCat.{u}) ⟶ ⟨_, hX⟩),
      Nonempty (InfinityCat.Adjunction F
        (ObjectProperty.homMk (commutativeAlgebraForget (q : X ⟶ NFin.{u})))) :=
  exists_adjunction_of_subcomplex_eq (commutativeAlgebras_eq q)
    (evalVertex X (NFin.pt.{u} 1)) (Subcomplex.lift_ι _ _) (evalSection_ι _ _ _ _) h

/-- A left adjoint of evaluation gives free associative algebras. -/
theorem exists_adjunction_associativeAlgebraForget_of {V : SSet.{u}} (q : V ⟶ NFin.{u})
    (h : ∃ (hA : Quasicategory (fibre (associativeMonoidal q : _ ⟶ nerve (DeltaN.{u} 1)ᵒᵖ)
        (nerveEquiv.symm (op (DeltaN.corolla 1))) : SSet.{u}))
      (hB : Quasicategory (fullSections (associativeMonoidal q : _ ⟶ nerve (DeltaN.{u} 1)ᵒᵖ)
        (𝟙 (nerve (DeltaN.{u} 1)ᵒᵖ)) (cartesianCondition (associativeMonoidal q)
          (𝟙 (nerve (DeltaN.{u} 1)ᵒᵖ)) Cuts.inertMaps) : SSet.{u}))
      (F : (⟨_, hA⟩ : QCat.{u}) ⟶ ⟨_, hB⟩),
      Nonempty (InfinityCat.Adjunction F (ObjectProperty.homMk
        (evalSection (associativeMonoidal q : _ ⟶ nerve (DeltaN.{u} 1)ᵒᵖ)
          (𝟙 (nerve (DeltaN.{u} 1)ᵒᵖ)) (cartesianCondition (associativeMonoidal q)
            (𝟙 (nerve (DeltaN.{u} 1)ᵒᵖ)) Cuts.inertMaps)
          (nerveEquiv.symm (op (DeltaN.corolla 1))))))) :
    ∃ (hX : Quasicategory (algebraObjects (associativeMonoidal q)))
      (hC : Quasicategory (underlying q : SSet.{u}))
      (F : (⟨_, hC⟩ : QCat.{u}) ⟶ ⟨_, hX⟩),
      Nonempty (InfinityCat.Adjunction F (ObjectProperty.homMk (associativeAlgebraForget q))) := by
  obtain ⟨hX, hD, F, ⟨adj⟩⟩ : ∃ (hX : Quasicategory (algebraObjects (associativeMonoidal q)))
      (hD : Quasicategory (deltaUnderlying 1 (associativeMonoidal q) : SSet.{u}))
      (F : (⟨_, hD⟩ : QCat.{u}) ⟶ ⟨_, hX⟩),
      Nonempty (InfinityCat.Adjunction F
        (ObjectProperty.homMk (algebraForget (associativeMonoidal q)))) :=
    exists_adjunction_of_subcomplex_eq (algebraObjects_eq (associativeMonoidal q))
      (evalVertex _ (NDelta.corolla.{u} 1)) (Subcomplex.lift_ι _ _) (evalSection_ι _ _ _ _) h
  have := isIso_associativeUnderlying q
  have hC : Quasicategory (underlying q : SSet.{u}) :=
    quasicategory_of_iso (asIso (associativeUnderlying q))
  let eF : (⟨_, hC⟩ : QCat.{u}) ⟶ ⟨_, hD⟩ := ObjectProperty.homMk (inv (associativeUnderlying q))
  let eG : (⟨_, hD⟩ : QCat.{u}) ⟶ ⟨_, hC⟩ := ObjectProperty.homMk (associativeUnderlying q)
  obtain ⟨adj'⟩ := Adjunction.nonempty_comp
    (Adjunction.ofIso eF eG (IsIso.inv_hom_id (associativeUnderlying q))
      (IsIso.hom_inv_id (associativeUnderlying q))) adj
  exact ⟨hX, hC, eF ≫ F, ⟨cast (congrArg (InfinityCat.Adjunction (eF ≫ F))
    (ObjectProperty.hom_ext _ rfl)) adj'⟩⟩

end InfinityCat.SectionKan
