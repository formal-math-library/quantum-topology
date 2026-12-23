/-
One-member families with structure over one-member families.
-/
import Canon.Lemmas.StratifiedFactorization.MemberTransformation
import Canon.Lemmas.StratifiedFactorization.MembersExtension
import Canon.Other.Proofs.HigherCategory.Quasicategory.Sifted
import Canon.InfinityCat.Cofinal

/-!
# One-member families with structure over one-member families

A simplex over `⟨1⟩` has one marking only.  So a map `f : E ⟶ snglrNerve` which is a right
fibration gives a right fibration from the families of objects of `E` over `⟨1⟩` to those of
singular manifolds.

## Main results

* `Topology.fibreMark`: the marking of a one-member family.
* `BManifold.fibreBase_isRightFibration`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat Topology.SnglrFam

noncomputable section

namespace Topology

/-- The marking of the simplices over `⟨1⟩`. -/
def fibreMark :
    (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}) ⟶ snglrMarkedNerve where
  app d := TypeCat.ofHom fun x => markAt (σ := x.1) (isOverPt_of_mem x.2) 0
  naturality d k θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (map_markAt θ (isOverPt_of_mem x.2)
      (isOverPt_of_mem ((fibre snglrTensorNerve.proj (NFin.pt.{1} 1)).map θ x.2)) 0).symm

/-- The marking lies over the simplex. -/
theorem forget_fibreMark {d : SimplexCategoryᵒᵖ}
    (x : (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}).obj d) :
    snglrMarkedNerve.forget.app d (fibreMark.app d x) = x.1 :=
  forget_markAt (isOverPt_of_mem x.2) 0

/-- The marking is the only one. -/
theorem eq_fibreMark {d : SimplexCategoryᵒᵖ}
    (x : (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}).obj d)
    (a : snglrMarkedNerve.obj d) (ha : snglrMarkedNerve.forget.app d a = x.1) :
    a = fibreMark.app d x := by
  obtain ⟨i, hi, -⟩ := existsUnique_markAt (isOverPt_of_mem x.2) a ha
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact hi.symm

end Topology

namespace BManifold

variable {E : SSet.{1}} {f : E ⟶ snglrNerve}

variable (f) in
/-- When `f` is a right fibration so is forgetting the structure of one-member families. -/
theorem fibreBase_isRightFibration (hf : InfinityCat.IsRightFibration f) :
    SSet.IsRightFibration_o (fibreBase f 1) := by
  intro n i hi
  refine ⟨fun {σ₀ τ} sq => ?_⟩
  let W₀ : (Δ[n + 1] : SSet.{1}).Subcomplex := Λ[n + 1, i]
  let τ' := τ ≫ (fibre snglrTensorNerve.proj (NFin.pt.{1} 1)).ι
  let x₀ := σ₀ ≫ (fibre (familyProj f) (NFin.pt.{1} 1)).ι
  have h : x₀ ≫ alongMembers.toBase snglrMarkedNerve.forget snglrMarkedNerve.member f =
      W₀.ι ≫ τ' :=
    (congrArg (· ≫ (fibre snglrTensorNerve.proj (NFin.pt.{1} 1)).ι) sq.w :)
  let j : (W₀ : SSet.{1}) ⟶
      ((markedOver snglrMarkedNerve.forget τ' ⊓ W₀.preimage (fst _ snglrMarkedNerve) :
        (Δ[n + 1] ⊗ snglrMarkedNerve).Subcomplex) : SSet.{1}) :=
    Subcomplex.lift (lift W₀.ι (W₀.ι ≫ τ ≫ fibreMark)) (by
      rintro m _ ⟨x, rfl⟩
      exact ⟨forget_fibreMark (τ.app m x.1), x.2⟩)
  obtain ⟨G, hG₀, hG⟩ := hf n i hi
    (j ≫ memberValue snglrMarkedNerve.forget snglrMarkedNerve.member f τ' W₀ x₀ h)
    (τ ≫ fibreMark ≫ snglrMarkedNerve.member) (by
      refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_
      exact ConcreteCategory.congr_hom (congr_app
        (memberValue_over snglrMarkedNerve.forget snglrMarkedNerve.member f τ' W₀ x₀ h) m)
        (j.app m z))
  obtain ⟨x, hx, hx₀⟩ := exists_extension_of_memberValue snglrMarkedNerve.forget
    snglrMarkedNerve.member f τ' W₀ x₀ h (Subcomplex.ι _ ≫ fst _ _ ≫ G) (by
      refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_
      refine (ConcreteCategory.congr_hom (congr_app hG m) z.1.1).trans ?_
      exact congrArg (snglrMarkedNerve.member.app m) (eq_fibreMark _ _ z.2).symm) (by
      refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_
      refine (ConcreteCategory.congr_hom (congr_app hG₀ m) ⟨z.1.1, z.2.2⟩).trans ?_
      refine congrArg ((memberValue _ _ f τ' W₀ x₀ h).app m) (Subtype.ext (Prod.ext rfl ?_))
      exact (eq_fibreMark _ _ z.2.1).symm)
  have hx' : ∀ (m : SimplexCategoryᵒᵖ) (w : (Δ[n + 1] : SSet.{1}).obj m),
      Members.base (x.app m w) = (τ.app m w).1 := fun m w =>
    (ConcreteCategory.congr_hom (congr_app hx m) w :)
  refine ⟨⟨⟨Subcomplex.lift x (by
    rintro m _ ⟨w, rfl⟩
    have h₁ := (τ.app m w).2
    show snglrTensorNerve.proj.app m (Members.base (x.app m w)) ∈
      (SSet.Subcomplex.ofSimplex (NFin.pt.{1} 1)).obj m
    rw [hx' m w]
    exact h₁), ?_, ?_⟩⟩⟩
  · refine (cancel_mono (fibre (familyProj f) (NFin.pt.{1} 1)).ι).1 ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans hx₀)
  · exact SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun w => Subtype.ext (hx' m w)

end BManifold

end
