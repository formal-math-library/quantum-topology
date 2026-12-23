/-
Classes of arrows out of one object.
-/
import Canon.Lemmas.InfinityCat.RestrictionInvertibleLift
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.ArrowsDeformation
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SliceQuasicategory

/-!
# Classes of arrows out of one object

The arrows out of an object of a quasicategory in a class of edges form a full part of the fibre
of evaluation at the source, a quasicategory.

## Main definitions and results

* `SSet.arrowClass`: the arrows out of a vertex in a class.
* `SSet.quasicategory_arrowClass`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite

universe u

noncomputable section

namespace SSet

variable {X : SSet.{u}} (a : X _⦋0⦌) (P : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌ → Prop)

/-- The arrows out of a vertex in a class of edges. -/
def arrowClass : ((ihom (Δ[1] : SSet.{u})).obj X).Subcomplex where
  obj m := {x | (Canon.evalVertex (intervalVertex 0) X).app m x =
      X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op a ∧
    x ∈ (((ihom (Δ[1] : SSet.{u})).obj X).fullSubcomplex_o P).obj m}
  map g x hx := ⟨by
    rw [NatTrans.naturality_apply, hx.1, ← Functor.map_comp_apply]
    rfl, (((ihom (Δ[1] : SSet.{u})).obj X).fullSubcomplex_o P).map g hx.2⟩

/-- The arrows of the class start at the vertex. -/
theorem arrowClass_ι_evalVertex :
    (arrowClass a P).ι ≫ Canon.evalVertex (intervalVertex 0) X = SSet.const a :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ x.2.1

/-- A simplex of arrows out of the vertex whose vertices are in the class is in it. -/
theorem isClosedClass_arrowClass {L : SSet.{u}} (H : L.Subcomplex) (π : L ⟶ X)
    (hH : H.ι ≫ π = SSet.const a) : IsCollapse.IsClosedClass H π (arrowClass a P) :=
  fun {m} x z hx hv ↦ ⟨hx.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hH m) z),
    fun i ↦ by
      have h := (hv i).2 (0 : Fin 1)
      rwa [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply] at h⟩

/-- The fibre of an inner fibration over a vertex is a quasicategory. -/
theorem quasicategory_of_mem_iff_app_eq {E B : SSet.{u}} (p : E ⟶ B) [InnerFibration p]
    (b : B _⦋0⦌) (F : E.Subcomplex)
    (hF : ∀ {m : SimplexCategoryᵒᵖ} (x : E.obj m),
      x ∈ F.obj m ↔ p.app m x = B.map (SimplexCategory.const m.unop ⦋0⦌ 0).op b) :
    Quasicategory (F : SSet.{u}) := ⟨fun n i σ₀ h₀ h₁ ↦ by
  have := mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions h₀ h₁)
  have sq : CommSq (σ₀ ≫ F.ι) Λ[n + 2, i].ι p (SSet.const b) := ⟨by
    rw [comp_const]
    exact SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (hF _).1 (σ₀.app k x).2⟩
  refine ⟨Subcomplex.lift sq.lift ?_, ?_⟩
  · rintro m - ⟨x, rfl⟩
    exact (hF _).2 (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right m) x)
  · exact (cancel_mono F.ι).1 (sq.fac_left.symm.trans rfl)⟩

/-- Evaluation at the source of an arrow is an inner fibration. -/
theorem innerFibration_evalVertex_zero [Quasicategory X] :
    InnerFibration (Canon.evalVertex (intervalVertex 0) X) := by
  have : Mono (SSet.const (intervalVertex.{u} 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    stdSimplex.isTerminalObj₀.mono_from _
  let c : X ⟶ (ihom (Δ[0] : SSet.{u})).obj X := curry (CartesianMonoidalCategory.snd _ _)
  let e := Canon.evalVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) X
  have hc : c ≫ e = 𝟙 X := Canon.constantFamilyMaps_evalVertex _ X
  have hinj : e ≫ c = 𝟙 _ := by
    refine uncurry_injective (SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    rw [uncurry_natural_left, uncurry_curry]
    refine congrArg (fun z ↦ ((ihom.ev (Δ[0] : SSet.{u})).app X).app k (z, x.2)) ?_
    exact eq_of_stdSimplex_zero _ _
  have : IsIso e := ⟨c, hinj, hc⟩
  have hr : (MonoidalClosed.pre (SSet.const (intervalVertex.{u} 0) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X ≫ e = Canon.evalVertex (intervalVertex 0) X :=
    Canon.pre_evalVertex _ _ X
  rw [← hr]
  exact ⟨(innerFibrations.cancel_right_of_respectsIso _ e).2 (mem_innerFibrations _)⟩

/-- The arrows out of a vertex in a class form a quasicategory. -/
theorem quasicategory_arrowClass [Quasicategory X] :
    Quasicategory (arrowClass a P : SSet.{u}) := by
  have := innerFibration_evalVertex_zero (X := X)
  let F : ((ihom (Δ[1] : SSet.{u})).obj X).Subcomplex :=
    { obj := fun m ↦ {x | (Canon.evalVertex (intervalVertex 0) X).app m x =
        X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op a}
      map := fun g x hx ↦ by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
        rw [NatTrans.naturality_apply, hx, ← Functor.map_comp_apply]
        rfl }
  have : Quasicategory (F : SSet.{u}) :=
    quasicategory_of_mem_iff_app_eq _ a F fun _ ↦ Iff.rfl
  let P' : (F : SSet.{u}) _⦋0⦌ → Prop := fun z ↦ P z.1
  have := quasicategory_fullSubcomplex (X := (F : SSet.{u})) P'
  let e : (arrowClass a P : SSet.{u}) ≅ ((F : SSet.{u}).fullSubcomplex_o P' : SSet.{u}) :=
    NatIso.ofComponents (fun m ↦ Equiv.toIso
      { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        invFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }) fun _ ↦ rfl
  exact InfinityCat.quasicategory_of_iso e.symm

end SSet
