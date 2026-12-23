/-
The compact representations of the integers in degree `0`.
-/
import Canon.FactorizationHomology.MarkedPointModule.Proofs.GradedShift.Presentable
import Canon.FactorizationHomology.MarkedPointModule.Proofs.GradedShift.Shift

/-!
# Compact objects among the graded vector spaces with an automorphism

A map from the group algebra of the integers, in degree `0`, to a graded vector space with an
automorphism is a vector of degree `0`.  So the group algebra is a compact object, and so are its
quotient by the differences and the sum of the two.

* `GradedShift.isFinitelyPresentable_character`, `GradedShift.isFinitelyPresentable_total`
-/

open CategoryTheory Limits MonoidalCategory QuantumGroup FurtherNotions.ModuliAlgebra Opposite
open scoped MonoidAlgebra

noncomputable section

namespace FactorizationHomology.GradedShift

instance : inZero.Additive where
  map_add := rfl

instance : inZero.Linear ℂ where
  map_smul _ _ := rfl

/-- Colimits are computed on the vector spaces. -/
instance : PreservesColimitsOfSize.{0, 0} inZero :=
  ⟨fun {_ _} => ⟨fun {_} => ⟨fun {_} hs => ⟨evaluationJointlyReflectsColimits _ fun _ =>
    isColimitOfUnderlying _ (isColimitOfPreserves (forget₂ Reps (ModuleCat ℂ)) hs)⟩⟩⟩⟩

section Regular

variable (Z : Loops ⥤ Graded)

/-- The vector space of a graded vector space with an automorphism, as a representation. -/
abbrev toRep : Reps :=
  Rep.of (X := (Z.obj base).obj.V) (ρ :=
    { toFun := fun g => lin (Z.map (Quiver.Hom.op g : base ⟶ base))
      map_one' := congrArg lin (Z.map_id base)
      map_mul' := fun g h => (congrArg (fun g : Multiplicative ℤ =>
        lin (Z.map (Quiver.Hom.op g : base ⟶ base))) (mul_comm g h)).trans (congrArg lin
          (Z.map_comp (Quiver.Hom.op h : base ⟶ base) (Quiver.Hom.op g : base ⟶ base))) })

/-- The map out of the group algebra that a vector of degree `0` determines. -/
def ofRegular {v : (Z.obj base).obj.V} (hv : v ∈ (Z.obj base).obj.weight 0) :
    inZero.obj regular ⟶ Z where
  app _ := outOfDegree (Rep.leftRegularHom (toRep Z) v).hom.toLinearMap fun w => by
    refine MonoidAlgebra.induction_linear
      (motive := fun w => (Rep.leftRegularHom (toRep Z) v).hom w ∈ (Z.obj base).obj.weight 0)
      w ?_ (fun x y hx hy => ?_) fun g a => ?_
    · rw [map_zero]
      exact Submodule.zero_mem _
    · rw [map_add]
      exact Submodule.add_mem _ hx hy
    · rw [Rep.leftRegularHom_hom_single]
      exact Submodule.smul_mem _ _ ((Z.map (Quiver.Hom.op g : base ⟶ base)).hom.2.2 0 v hv)
  naturality _ _ g := lin_ext ((Rep.leftRegularHom (toRep Z) v).hom.isIntertwining' g.unop)

end Regular

/-- The maps out of the group algebra are the vectors of degree `0`. -/
def coyonedaRegularIso : coyoneda.obj (op (inZero.obj regular)) ≅
    (evaluation Loops Graded).obj base ⋙ coyoneda.obj (op (𝟙_ Graded)) :=
  NatIso.ofComponents
    (fun Z => Equiv.toIso
      { toFun := fun f => ofUnit (mem_weight_inDegree (M := regular.V) (1 : ℂ[Multiplicative ℤ])) ≫
          f.app base
        invFun := fun f => ofRegular Z (f.hom.2.2 0 (1 : ℂ)
          ((singleDegree_self ℂ ℂ (0 : ℤ)).ge Submodule.mem_top))
        left_inv := fun f => by
          let f' : regular ⟶ toRep Z := Rep.ofHom ⟨lin (f.app base), fun g =>
            congrArg lin (f.naturality (Quiver.Hom.op g : base ⟶ base))⟩
          refine NatTrans.ext (funext fun _ => lin_ext ?_)
          refine (congrArg (fun v => (Rep.leftRegularHom (toRep Z) v).hom.toLinearMap)
            (congrArg f'.hom (one_smul ℂ (1 : ℂ[Multiplicative ℤ])))).trans ?_
          exact congrArg (fun f => f.hom.toLinearMap)
            ((Rep.leftRegularHomEquiv (toRep Z)).symm_apply_apply f')
        right_inv := fun f => lin_ext (LinearMap.ext_ring
          ((congrArg (Rep.leftRegularHom (toRep Z) (lin f (1 : ℂ))).hom (one_smul ℂ _)).trans
            (leftRegularHom_one (X := toRep Z) (lin f (1 : ℂ))))) })
    fun _ => rfl

instance isFinitelyPresentable_regular : IsFinitelyPresentable.{0} (inZero.obj regular) := by
  have : IsFinitelyPresentable.{0} (𝟙_ Graded) :=
    (isFinitelyPresentable_iff_finite _).2 (inferInstanceAs (Module.Finite ℂ ℂ))
  exact isFinitelyPresentable_iff_preservesFilteredColimits.2
    ⟨fun _ => preservesColimitsOfShape_of_natIso coyonedaRegularIso.symm⟩

/-- A finite colimit of representations that are compact in degree `0` is compact in degree `0`. -/
theorem isFinitelyPresentable_of_isColimit {J : Type} [SmallCategory J] [FinCategory J]
    {K : J ⥤ Reps} {c : Cocone K} (hc : IsColimit c)
    [∀ j, IsFinitelyPresentable.{0} (inZero.obj (K.obj j))] :
    IsFinitelyPresentable.{0} (inZero.obj c.pt) :=
  have := Cardinal.fact_isRegular_aleph0
  have : ∀ j, IsFinitelyPresentable.{0} ((K ⋙ inZero).obj j) := fun j =>
    inferInstanceAs (IsFinitelyPresentable.{0} (inZero.obj (K.obj j)))
  isCardinalPresentable_of_isColimit _ (isColimitOfPreserves inZero hc) _
    ((hasCardinalLT_aleph0_iff _).2 inferInstance)

variable (χ : Multiplicative ℤ →* ℂ)

instance isFinitelyPresentable_character : IsFinitelyPresentable.{0} (inZero.obj (character χ)) :=
  have : ∀ j, IsFinitelyPresentable.{0}
      (inZero.obj ((parallelPair (difference χ regular) 0).obj j)) := by
    rintro (_ | _) <;> exact isFinitelyPresentable_regular
  isFinitelyPresentable_of_isColimit (exact_toCharacter χ).gIsCokernel

instance isFinitelyPresentable_total : IsFinitelyPresentable.{0} (inZero.obj (total χ)) :=
  have : ∀ j, IsFinitelyPresentable.{0}
      (inZero.obj ((pair (character χ) regular).obj j)) := by
    rintro ⟨_ | _⟩
    · exact isFinitelyPresentable_character χ
    · exact isFinitelyPresentable_regular
  isFinitelyPresentable_of_isColimit (BinaryBiproduct.isColimit (character χ) regular)

end FactorizationHomology.GradedShift
