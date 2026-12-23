/-
Families with structure over families of the same index set.
-/
import Canon.Bridge.Proofs.StratifiedFactorization.MemberRightFibration
import Canon.Lemmas.Topology.Conical.FamilySegal

/-!
# Families with structure over families of the same index set

Over `⟨m⟩` both families of objects over singular manifolds and families of singular manifolds
are the products of their members.  So forgetting the structures is a right fibration there when
it is one for objects.

## Main results

* `BManifold.fibreBase_comp_memberFunctor`
* `BManifold.isRightFibration_fibreBase`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat Topology.SnglrFam Limits

noncomputable section

namespace BManifold

variable {E : SSet.{1}} {f : E ⟶ snglrNerve}

variable (f) in
/-- The family under a member is the member of the underlying family. -/
theorem fibreBase_familyMember_app (m : ℕ) (i : Fin m) {d : SimplexCategoryᵒᵖ}
    (w : (fibre (familyProj f) (NFin.pt m) : SSet.{1}).obj d) :
    (fibreBase f 1).app d ((familyMember f m i).app d w) =
      (SnglrFam.memberFunctor m i).app d ((fibreBase f m).app d w) :=
  Subtype.ext rfl

variable (f) in
/-- The families under the members are the members of the underlying families. -/
theorem fibreBase_comp_memberFunctor (m : ℕ) (i : Fin m) :
    fibreBase f m ≫ SnglrFam.memberFunctor m i = familyMember f m i ≫ fibreBase f 1 :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun w =>
    (fibreBase_familyMember_app f m i w).symm

/-- When `f` is a right fibration so is forgetting the structures of the families over `⟨m⟩`. -/
theorem isRightFibration_fibreBase (hf : InfinityCat.IsRightFibration f) (m : ℕ) :
    SSet.IsRightFibration_o (fibreBase f m) := by
  intro n k hk
  refine ⟨fun {σ₀ τ} sq => ?_⟩
  have := fibreBase_isRightFibration f hf n k hk
  have sq' : ∀ i, CommSq (σ₀ ≫ familyMember f m i) Λ[n + 1, k].ι (fibreBase f 1)
      (τ ≫ SnglrFam.memberFunctor m i) := fun i =>
    ⟨by rw [Category.assoc, ← fibreBase_comp_memberFunctor, sq.w_assoc]⟩
  have : IsIso (Pi.lift fun i : Fin m => familyMember f m i) := isIso_pi_lift_familyMember f m
  let x := Pi.lift (fun i => (sq' i).lift) ≫ inv (Pi.lift fun i : Fin m => familyMember f m i)
  have hx : ∀ i, x ≫ familyMember f m i = (sq' i).lift := fun i => by
    refine Eq.trans (congrArg (x ≫ ·) (Pi.lift_π (fun i => familyMember f m i) i).symm) ?_
    simp only [x, Category.assoc, IsIso.inv_hom_id_assoc]
    exact Pi.lift_π _ i
  refine ⟨⟨⟨x, ?_, ?_⟩⟩⟩
  · refine (cancel_mono (Pi.lift fun i : Fin m => familyMember f m i)).1
      (Pi.hom_ext _ _ fun i => ?_)
    simp [hx, (sq' i).fac_left]
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun w => Subtype.ext ?_
    refine SnglrFam.eq_of_memberSimplex_eq (isOverPt_of_mem ((x ≫ fibreBase f m).app d w).2)
      (isOverPt_of_mem (τ.app d w).2) fun i => ?_
    have h : (x ≫ fibreBase f m) ≫ SnglrFam.memberFunctor m i =
        τ ≫ SnglrFam.memberFunctor m i := by
      rw [Category.assoc, fibreBase_comp_memberFunctor, reassoc_of% hx i, (sq' i).fac_right]
    exact congrArg Subtype.val (ConcreteCategory.congr_hom (congr_app h d) w)

end BManifold
