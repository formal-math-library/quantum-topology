/-
The representations of the integers in degree `0`, and their internal endomorphisms.
-/
import Canon.FactorizationHomology.MarkedPointModule.Proofs.GradedShift.Characters
import Canon.FactorizationHomology.MarkedPointModule.Proofs.GradedShift.Module
import Canon.FactorizationHomology.MarkedPointModule.Proofs.GradedShift.Translation

/-!
# Representations of the integers in degree `0`

A vector space with an automorphism, in degree `0`, is a graded vector space with an automorphism.
Its internal endomorphisms are the endomorphisms of the representation of the integers that it is,
in degree `0`, and its quantum moment map has the translations as values.

* `GradedShift.inZero`: a representation of the integers, in degree `0`.
* `GradedShift.operator`: an internal endomorphism as an endomorphism of the representation.
* `GradedShift.operator_injective`, `GradedShift.operator_surjective`: these are the same.
* `GradedShift.operator_momentMap`: the values of the quantum moment map.
-/

open CategoryTheory Limits MonoidalCategory MonoidalRightAction QuantumGroup TensorProduct
  FurtherNotions.ModuliAlgebra
open scoped MonObj

noncomputable section

namespace FactorizationHomology.GradedShift

attribute [local instance] gradedBraided loopsAction

section InternalEnd

universe v u u'

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {M : Type u'} [Category.{v} M]
  [MonoidalRightAction A M] (N : M) [(actionLeft A N).IsLeftAdjoint]

/-- The map to the internal endomorphisms that a map `N ⊙ a ⟶ N` corresponds to. -/
def toInternalEnd {a : A} (f : N ⊙ᵣ a ⟶ N) : a ⟶ (internalEnd N).X :=
  (Adjunction.ofIsLeftAdjoint (actionLeft A N)).homEquiv a N f

theorem toInternalEnd_evaluation {a : A} (f : N ⊙ᵣ a ⟶ N) :
    N ⊴ᵣ toInternalEnd N f ≫ internalHomEv N N = f :=
  ((Adjunction.ofIsLeftAdjoint (actionLeft A N)).homEquiv_counit _ _ _).symm.trans
    (((Adjunction.ofIsLeftAdjoint (actionLeft A N)).homEquiv _ _).symm_apply_apply f)

theorem hom_ext_evaluation {a : A} {f g : a ⟶ (internalEnd N).X}
    (h : N ⊴ᵣ f ≫ internalHomEv N N = N ⊴ᵣ g ≫ internalHomEv N N) : f = g :=
  ((Adjunction.ofIsLeftAdjoint (actionLeft A N)).homEquiv a N).symm.injective
    (((Adjunction.ofIsLeftAdjoint (actionLeft A N)).homEquiv_counit _ _ _).trans
      (h.trans ((Adjunction.ofIsLeftAdjoint (actionLeft A N)).homEquiv_counit _ _ _).symm))

theorem mul_evaluation : N ⊴ᵣ μ[(internalEnd (A := A) N).X] ≫ internalHomEv N N =
    (αᵣ N (internalEnd N).X (internalEnd N).X).hom ≫
      internalHomEv N N ⊵ᵣ (internalEnd N).X ≫ internalHomEv N N :=
  toInternalEnd_evaluation N _

theorem one_evaluation : N ⊴ᵣ η[(internalEnd (A := A) N).X] ≫ internalHomEv N N = (ρᵣ N).hom :=
  toInternalEnd_evaluation N _

end InternalEnd

/-- A representation of the integers, in degree `0`. -/
def inZero : Reps ⥤ Loops ⥤ Graded where
  obj X :=
    { obj := fun _ => inDegree 0 X.V
      map := fun f => outOfDegree (X.ρ f.unop) fun _ => mem_weight_inDegree _
      map_id := fun _ => lin_ext X.ρ.map_one
      map_comp := fun _ _ => lin_ext ((congrArg X.ρ (mul_comm (G := Multiplicative ℤ) _ _)).trans
        (X.ρ.map_mul _ _)) }
  map f :=
    { app := fun _ => outOfDegree f.hom.toLinearMap fun _ => mem_weight_inDegree _
      naturality := fun _ _ g => lin_ext (f.hom.isIntertwining' g.unop) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The object of `Loops`. -/
abbrev base : Loops :=
  Opposite.op (SingleObj.star _)

section Operators

variable {X : Reps} [(actionLeft Graded (inZero.obj X)).IsLeftAdjoint]

/-- An internal endomorphism as a linear map. -/
def value : (internalEnd (A := Graded) (inZero.obj X)).X.obj.V →ₗ[ℂ] X.V →ₗ[ℂ] X.V :=
  (TensorProduct.curry (lin ((internalHomEv (A := Graded) (inZero.obj X) (inZero.obj X)).app base) :
    X.V ⊗[ℂ] (internalEnd (A := Graded) (inZero.obj X)).X.obj.V →ₗ[ℂ] X.V)).flip

/-- An internal endomorphism as an endomorphism. -/
def operator : (internalEnd (A := Graded) (inZero.obj X)).X.obj.V →ₗ[ℂ] (X ⟶ X) where
  toFun c := Rep.ofHom ⟨value c, fun g => LinearMap.ext fun w => LinearMap.congr_fun (congrArg lin
    ((internalHomEv (A := Graded) (inZero.obj X) (inZero.obj X)).naturality
      (Quiver.Hom.op g : base ⟶ base)))
        (w ⊗ₜ[ℂ] c : X.V ⊗[ℂ] (internalEnd (A := Graded) (inZero.obj X)).X.obj.V)⟩
  map_add' c d := Rep.hom_ext (Representation.IntertwiningMap.ext (map_add value c d))
  map_smul' z c := Rep.hom_ext (Representation.IntertwiningMap.ext (map_smul value z c))

theorem hom_ext_operator {a : Graded} {f g : a ⟶ (internalEnd (inZero.obj X)).X}
    (h : ∀ x, operator (lin f x) = operator (lin g x)) : f = g :=
  hom_ext_evaluation (inZero.obj X) (NatTrans.ext (funext fun _ => lin_ext (TensorProduct.ext'
    fun w x => congrArg (fun T => T.hom w) (h x))))

/-- An endomorphism is an internal endomorphism. -/
theorem operator_surjective :
    Function.Surjective
      (operator : (internalEnd (A := Graded) (inZero.obj X)).X.obj.V →ₗ[ℂ] (X ⟶ X)) := fun T => by
  let f : inZero.obj X ⊙ᵣ 𝟙_ Graded ⟶ inZero.obj X := (ρᵣ _).hom ≫ inZero.map T
  refine ⟨lin (toInternalEnd (inZero.obj X) f) (1 : ℂ), ?_⟩
  ext w
  refine (LinearMap.congr_fun (congrArg (fun g => lin (NatTrans.app g base))
    (toInternalEnd_evaluation (inZero.obj X) f)) (w ⊗ₜ[ℂ] (1 : ℂ) : X.V ⊗[ℂ] ℂ)).trans ?_
  exact congrArg T.hom (one_smul ℂ w)

theorem operator_eq_zero {n : ℤ} (hn : n ≠ 0)
    {c : (internalEnd (A := Graded) (inZero.obj X)).X.obj.V}
    (hc : c ∈ (internalEnd (A := Graded) (inZero.obj X)).X.obj.weight n) : operator c = 0 := by
  ext w
  refine eq_zero_of_mem_weight_inDegree (M := X.V) hn
    (((internalHomEv (A := Graded) (inZero.obj X) (inZero.obj X)).app base).hom.2.2 n _ ?_)
  have := Submodule.tmul_mem_tensorGrading (mem_weight_inDegree (n := 0) w) hc
  rwa [zero_add] at this

/-- The internal endomorphisms are in degree `0`. -/
theorem weight_internalEnd : (internalEnd (A := Graded) (inZero.obj X)).X.obj.weight 0 = ⊤ := by
  let C := (internalEnd (A := Graded) (inZero.obj X)).X
  let p : C ⟶ C := ofDegree (C.obj.proj 0) fun n v hv => by
    obtain rfl | h := eq_or_ne n 0
    · exact C.obj.proj_mem 0 v
    · rw [C.obj.proj_of_mem_of_ne hv h]
      exact Submodule.zero_mem _
  have hp : 𝟙 C = p := hom_ext_operator fun c => by
    refine LinearMap.congr_fun (f := operator) (g := operator ∘ₗ C.obj.proj 0)
      (C.obj.linearMap_ext fun n v hv => ?_) c
    obtain rfl | h := eq_or_ne n 0
    · exact congrArg operator (C.obj.proj_of_mem hv).symm
    · exact (operator_eq_zero h hv).trans ((congrArg operator (C.obj.proj_of_mem_of_ne hv h)).trans
        (map_zero _)).symm
  refine eq_top_iff.2 fun c _ => ?_
  have hc : c = C.obj.proj 0 c := LinearMap.congr_fun (congrArg lin hp) c
  exact hc ▸ C.obj.proj_mem 0 c

theorem operator_injective : Function.Injective
    (operator : (internalEnd (A := Graded) (inZero.obj X)).X.obj.V →ₗ[ℂ] (X ⟶ X)) := fun c d h => by
  have hw (c : (internalEnd (A := Graded) (inZero.obj X)).X.obj.V) :=
    weight_internalEnd.ge (Submodule.mem_top (x := c))
  have h1 := hom_ext_operator (f := ofUnit (hw c)) (g := ofUnit (hw d)) fun (z : ℂ) =>
    (map_smul operator z c).trans ((congrArg (z • ·) h).trans (map_smul operator z d).symm)
  exact (one_smul ℂ c).symm.trans
    ((LinearMap.congr_fun (congrArg lin h1) (1 : ℂ)).trans (one_smul ℂ d))

theorem operator_one :
    operator (lin η[(internalEnd (A := Graded) (inZero.obj X)).X] (1 : ℂ)) = 𝟙 X := by
  ext w
  exact (LinearMap.congr_fun (congrArg (fun g => lin (NatTrans.app g base))
    (one_evaluation (A := Graded) (inZero.obj X))) (w ⊗ₜ[ℂ] (1 : ℂ) : X.V ⊗[ℂ] ℂ)).trans
      (one_smul ℂ w)

theorem operator_mul (c d : (internalEnd (A := Graded) (inZero.obj X)).X.obj.V) :
    operator (lin μ[(internalEnd (A := Graded) (inZero.obj X)).X] (c ⊗ₜ[ℂ] d)) =
      operator c ≫ operator d := by
  ext w
  exact LinearMap.congr_fun (congrArg (fun g => lin (NatTrans.app g base))
    (mul_evaluation (A := Graded) (inZero.obj X))) (w ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d) : X.V ⊗[ℂ]
      ((internalEnd (A := Graded) (inZero.obj X)).X.obj.V ⊗[ℂ]
        (internalEnd (A := Graded) (inZero.obj X)).X.obj.V))

/-- The quantum moment map sends the matrix unit of the line in degree `n` to the translation by
`-n`. -/
theorem operator_momentMap {F : BraidedCategory.CoendAlgebra Graded}
    {ρ : F.toMon ⟶ Mon.braidedOpposite (internalEnd (A := Graded) (inZero.obj X))}
    (hρ : IsMomentMap F (inZero.obj X) monodromy.aut ρ.hom) (n : ℤ) :
    operator (lin ρ.hom (matrixUnit F n)) = translation X (-n) := by
  ext w
  refine (LinearMap.congr_fun (congrArg (fun g => lin (NatTrans.app g base)) (hρ.2 (line n)))
    (w ⊗ₜ[ℂ] (lineForm n ⊗ₜ[ℂ] lineVector n) : X.V ⊗[ℂ]
      (((line n)ᘁ : Graded).obj.V ⊗[ℂ] (line n).obj.V))).trans ?_
  let G := lin ((α_ ((inZero.obj X).obj base) ((line n)ᘁ : Graded) (line n)).hom ≫
    (inZero.obj X).obj base ◁ ε_ (line n) ((line n)ᘁ) ≫ (ρ_ ((inZero.obj X).obj base)).hom)
  refine (congrArg (fun z => G (z ⊗ₜ[ℂ] lineVector n))
    (lin_loopIso (inZero.obj X) ((line n)ᘁ) base w (lineForm_mem_weight n))).trans ?_
  exact one_smul ℂ ((translation X (-n)).hom w)

end Operators

end FactorizationHomology.GradedShift
