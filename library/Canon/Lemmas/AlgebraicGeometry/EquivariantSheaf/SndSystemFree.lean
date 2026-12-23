/-
The systems of pushforwards at free covers.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.FreeCover
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackSndRestrict

/-!
# The systems of pushforwards at free covers

Over a field the functions on an open `U` of the first factor are free, so at an open and at
every set the values of the system of a free cover on a product are flat over the functions of
the second factor.  The values of the systems preserve coproducts.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.free_tot_resAt`
* `AlgebraicGeometry.GradedRingDiagram.flat_tot_sndObj_freeCover`
* `AlgebraicGeometry.GradedRingDiagram.preservesCoproducts_sndSystem_eval`
-/

open CategoryTheory CategoryTheory.Linear Limits DirectSum TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

open CategoryTheory.Linear.RightModule PullbackExternal

variable {P Q : Type} [Preorder P] [Preorder Q] (X : GradedRingDiagram P)
  {Y : GradedRingDiagram Q}

/-- A free module on a product stays free over the second factor on every open of the first. -/
theorem free_tot_resAt (M : (X.prod Y).Modules) (U : P) (V : Q)
    [Module.Free ((X.prod Y).ring (U, V)) (Tot M (U, V))] :
    Module.Free (Y.ring V) (Tot ((resAt X Y U).obj M) V) := by
  let bF := Module.Free.chooseBasis ((X.prod Y).ring (U, V)) (Tot M (U, V))
  let bX := Module.Free.chooseBasis ℂ (X.ring U)
  let e := TensorProduct.equivFinsuppOfBasisLeft bX (N := Y.ring V)
  have he (b : Y.ring V) (u : X.ring U ⊗[ℂ] Y.ring V) :
      e (((1 : X.ring U) ⊗ₜ[ℂ] b) * u) = b • e u := by
    induction u using TensorProduct.induction_on with
    | zero => rw [mul_zero, map_zero, smul_zero]
    | add u u' hu hu' => rw [mul_add, map_add, map_add, smul_add, hu, hu']
    | tmul a c =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      refine Finsupp.ext fun i => ?_
      simp only [e, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Finsupp.smul_apply,
        smul_eq_mul, mul_smul_comm]
  let E₀ : Tot M (U, V) ≃+ (_ →₀ _ →₀ Y.ring V) :=
    bF.repr.toAddEquiv.trans (Finsupp.mapRange.addEquiv e.toAddEquiv)
  let σ : Tot ((resAt X Y U).obj M) V ≃+ Tot M (U, V) := AddEquiv.refl _
  have hσ (b : Y.ring V) (z : Tot ((resAt X Y U).obj M) V) :
      σ (b • z) = tmulFn (U := (U, V)) (1 : X.ring U) b • σ z :=
    (sndTot_smul X U M V b (σ z)).symm
  refine Module.Free.of_equiv ((σ.trans E₀).toLinearEquiv fun b z => ?_).symm
  refine (congrArg E₀ (hσ b z)).trans (Finsupp.ext fun i => ?_)
  show e (bF.repr (tmulFn (U := (U, V)) (1 : X.ring U) b • σ z) i) = b • e (bF.repr (σ z) i)
  rw [map_smul]
  exact he b (bF.repr (σ z) i)

variable {ι : Type} (pos : Finset ι → P)
  (hpos : ∀ {S T : Finset ι}, S.Nonempty → S ⊆ T → pos S ≤ pos T)

include hpos in
/-- At every set the system of a free cover is flat over the functions of the second factor. -/
theorem flat_tot_sndObj_freeCover (M : (X.prod Y).Modules) (S : Finset ι) (V : Q) :
    Module.Flat (Y.ring V)
      ((totFunctor V).obj (sndObj pos ((freeCover ℂ (X.prod Y).Site).obj M) S)) := by
  by_cases hS : S.Nonempty
  · have := free_tot_freeCover M ((pos S, V) : P × Q)
    have := free_tot_resAt X ((freeCover ℂ (X.prod Y).Site).obj M) (pos S) V
    have : Module.Free (Y.ring V)
        ((totFunctor V).obj ((resAt X Y (pos S)).obj ((freeCover ℂ (X.prod Y).Site).obj M))) :=
      this
    exact Module.Flat.of_linearEquiv ((totFunctor V).mapIso
      ((sndSystemEvalIso X Y pos hpos hS).app _)).toLinearEquiv
  · have (A : Y.Site) :
        Subsingleton ((sndObj pos ((freeCover ℂ (X.prod Y).Site).obj M) S).obj.obj A) :=
      ⟨fun _ _ => sndAt_ext fun h => absurd h hS⟩
    have : Subsingleton (Tot (sndObj pos ((freeCover ℂ (X.prod Y).Site).obj M) S) V) :=
      ⟨fun _ _ => DFinsupp.ext fun _ => Subsingleton.elim _ _⟩
    have : Module.Free (Y.ring V)
        ((totFunctor V).obj (sndObj pos ((freeCover ℂ (X.prod Y).Site).obj M) S)) :=
      Module.Free.of_subsingleton (Y.ring V)
        (Tot (sndObj pos ((freeCover ℂ (X.prod Y).Site).obj M) S) V)
    infer_instance

/-- The values of the system preserve coproducts. -/
instance preservesCoproducts_sndSystem_eval (S : Finset ι) (J : Type) :
    PreservesColimitsOfShape (Discrete J)
      (sndSystem (X := X) (Y := Y) pos hpos ⋙ (evaluation (Finset ι) Y.Modules).obj S) := by
  by_cases hS : S.Nonempty
  · exact preservesColimitsOfShape_of_natIso (sndSystemEvalIso X Y pos hpos hS).symm
  · have h0 (M : (X.prod Y).Modules) : IsZero ((sndSystem (X := X) (Y := Y) pos hpos ⋙
        (evaluation (Finset ι) Y.Modules).obj S).obj M) :=
      (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun A =>
        ModuleCat.hom_ext (LinearMap.ext fun x => sndAt_ext fun h => absurd h hS))))
    refine ⟨fun {K} => ⟨fun {c} _ => ⟨?_⟩⟩⟩
    exact
      { desc := fun s => 0
        fac := fun s j => (h0 _).eq_of_src _ _
        uniq := fun s m _ => (h0 _).eq_of_src _ _ }

end AlgebraicGeometry.GradedRingDiagram

end
