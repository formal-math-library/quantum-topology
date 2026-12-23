import Canon.InfinityCat.AlgebraUnit.Sanity
import Canon.InfinityCat.PresentableOperations
import Canon.InfinityCat.PrLTensor.Sanity
import Canon.Lemmas.InfinityCat.PrLTensor.ConjunctionAlgebra
import Canon.Lemmas.InfinityCat.ZeroStableCategory
import Canon.Lemmas.Quasicategory.InitialVertex

/-!
# Tests for objects and unit maps in the operad of presentable infinity-categories
-/

namespace InfinityCat.PresentableOperationsSanity

open CategoryTheory SSet Simplicial Opposite SimplicialCategory

universe w u

variable {C D T : SSet.{u}}

/-- The presentable infinity-category is recovered from its object. -/
theorem eq_of_underlyingObject_eq [C.Quasicategory] [D.Quasicategory] (hC : IsPresentable.{w} C)
    (hD : IsPresentable.{w} D)
    (h : PrLTensor.underlyingObject hC = PrLTensor.underlyingObject hD) : C = D := by
  have h₁ := CoherentNerve.ofNerve_app_injective PresentableFamily.subcategory.{w, u}.Obj _
    (congrArg Subtype.val h)
  have h₂ := nerveEquiv.symm.injective h₁
  have h₃ := eq_of_heq (Sigma.mk.inj_iff.1 h₂).2
  exact congrArg Subtype.val (congrFun h₃ (0 : Fin 1))

/-- Every object of `Pr^L` is the object of a presentable infinity-category, the family that it
gives having exactly one member. -/
theorem exists_underlyingObject_eq (x : (underlying PrLTensor.proj.{w, u} : SSet.{u + 1}) _⦋0⦌) :
    ∃ (C : PresentableObj.{w, u}), PrLTensor.underlyingObject C.isPresentable = x := by
  obtain ⟨v, hv⟩ := x
  obtain ⟨m, n, C, D, α, f, hf, he⟩ := PrLTensorSanity.exists_eq_edge (PrLTensor.{w, u}.σ 0 v)
  have hvC : v = PrLTensor.object C := by
    refine ((congrArg (PrLTensor.{w, u}.δ 1) he.symm).trans ?_).symm.trans
      (PrLTensorSanity.δ_edge C D α f hf).1
    exact SSet.δ_comp_σ_succ_apply (S := PrLTensor.{w, u}) (i := (0 : Fin 1)) v
  subst hvC
  obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hv
  rw [Subsingleton.elim g (𝟙 _), op_id, CategoryTheory.Functor.map_id_apply,
    (PrLTensorSanity.inclusion_object C).2] at hg
  obtain rfl : m = 1 := congrArg ULift.down (nerveEquiv.symm.injective hg).symm
  refine ⟨C 0, Subtype.ext (congrArg PrLTensor.object ?_)⟩
  funext i
  rw [Subsingleton.elim i 0]
  exact Subtype.ext rfl

/-- The object reads back: in the Cartesian operad of infinity-categories it is the one-term
sequence whose term is `C`. -/
theorem inclusion_underlyingObject [C.Quasicategory] (hC : IsPresentable.{w} C) :
    PrLTensor.inclusion.app _ (PrLTensor.underlyingObject hC).1 =
      CartesianOperadSanity.vertex ⟨1, fun _ => (⟨C, inferInstance⟩ : SSet.QCat.{u})⟩ :=
  (PrLTensorSanity.inclusion_object fun _ : Fin 1 => PrLTensor.member hC).1

/-- A chain of one map determines the map. -/
theorem mk₁_injective {P : Type*} [Category P] {X Y : P} {f g : X ⟶ Y}
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) : f = g :=
  eq_of_heq (congr_arg_heq (fun F : ComposableArrows P 1 => F.hom) h)

/-- The object is recovered from its operation: the operation on the empty product takes the
value `x`. -/
theorem objectOperation_injective [T.Quasicategory] (hT : IsPresentable.{w} T) :
    Function.Injective (PrLTensor.objectOperation hT) := by
  intro x y h
  have h₁ := CoherentNerve.ofNerve_app_injective PresentableFamily.subcategory.{w, u}.Obj _
    (SSet.yonedaEquiv.symm.injective ((homVertexEquiv _ _).injective (congrArg Subtype.val h)))
  have h₂ := mk₁_injective h₁
  have h₃ := congrArg (fun f => (CatFamily.operation (Subtype.val f) (0 : Fin 1)).app (op ⦋0⦌)
    (fun i => i.1.elim0)) h₂
  have e : ∀ z : T _⦋0⦌, (CatFamily.operation (CatFamily.homMk
      (PresentableFamily.toCatFamily ⟨0, (Fin.elim0 : Fin 0 → PresentableObj.{w, u})⟩)
      (PresentableFamily.toCatFamily ⟨1, fun _ => PrLTensor.member hT⟩) (FinPtd.fold.{u} 0)
      fun _ => SSet.const z) (0 : Fin 1)).app (op ⦋0⦌) (fun i => i.1.elim0) = z := fun z => by
    refine (ConcreteCategory.congr_hom (congr_app ((homEquiv' _ _).symm_apply_apply _) (op ⦋0⦌))
      _).trans ?_
    exact InitialVertex.const_app_zero _ _
  exact (e x).symm.trans (h₃.trans (e y))

/-- The operation of an object runs to the category that the object lives in. -/
theorem target_objectOperation [T.Quasicategory] (hT : IsPresentable.{w} T) (x : T _⦋0⦌) :
    ((homVertexEquiv Δ[1] PrLTensor.{w, u}).symm (PrLTensor.objectOperation hT x).1).app _
      (stdSimplex.obj₀Equiv.symm 1) = (PrLTensor.underlyingObject hT).1 := by
  change ((homVertexEquiv Δ[1] PrLTensor.{w, u}).symm (homVertexEquiv _ _
    (SSet.yonedaEquiv.symm (PrLTensor.objectEdge hT x)))).app _ _ = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- **Example.**  Truth and falsity give different operations without inputs with target the
truth values. -/
theorem objectOperation_true_ne_false :
    PrLTensor.objectOperation Conjunction.isPresentable_nerve.{w, u}
        (nerveEquiv.symm (ULift.up true)) ≠
      PrLTensor.objectOperation Conjunction.isPresentable_nerve.{w, u}
        (nerveEquiv.symm (ULift.up false)) := fun h =>
  absurd (congrArg ULift.down
    (nerveEquiv.symm.injective (objectOperation_injective Conjunction.isPresentable_nerve h)))
    (by decide)

/-- **Example.**  Truth, as an operation without inputs, is the unit of the truth values with
conjunction; the empty conjunction is true. -/
theorem algebraUnit_conjunction :
    (algebraUnit PrLTensor.proj.{w, u}).app _ Conjunction.algebra.{w, u} =
      PrLTensor.objectOperation Conjunction.isPresentable_nerve.{w, u}
        (nerveEquiv.symm (ULift.up true)) :=
  AlgebraUnitSanity.algebraUnit_conjunction

/-- **Example.**  The truth values are not the zero object of `Pr^L`. -/
theorem underlyingObject_truth_ne_zero :
    PrLTensor.underlyingObject Conjunction.isPresentable_nerve.{w, u} ≠
      PrLTensor.underlyingObject ZeroCategory.isPresentable.{w, u} := fun h => by
  have e := eq_of_underlyingObject_eq Conjunction.isPresentable_nerve ZeroCategory.isPresentable h
  have hs : Subsingleton ((nerve PUnit.{u + 1}) _⦋0⦌) := nerveEquiv.subsingleton
  rw [← e] at hs
  exact absurd (congrArg ULift.down (nerveEquiv.symm.injective
    (hs.elim (nerveEquiv.symm (ULift.up true)) (nerveEquiv.symm (ULift.up false))))) (by decide)

end InfinityCat.PresentableOperationsSanity
