import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.FreeRelativeTensor
import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.ActionPair
import Mathlib.CategoryTheory.Monoidal.Transport

noncomputable section

universe v₁ u₁ u

open CategoryTheory MonoidalCategory CategoryTheory.MonObj CategoryTheory.Limits
  CategoryTheory.SeparableSplit CategoryTheory.Separable
attribute [local instance] Rep.regularAlgebraMonObj

namespace CategoryTheory

section Generic

variable {C : Type u₁} [Category.{v₁} C]

variable [MonoidalCategory C] (A : C) [MonObj A] [IsIso η[A]]

/-- If `η` is invertible, `μ = η⁻¹ ▷ A ≫ λ`. -/
theorem mul_eq_of_isIso_one : μ[A] = inv η[A] ▷ A ≫ (λ_ A).hom := by
  rw [← MonObj.one_mul A, ← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight,
    Category.id_comp]

/-- If `η` is invertible, so is `μ`. -/
instance isIso_mul_of_isIso_one : IsIso μ[A] := by
  rw [mul_eq_of_isIso_one A]
  infer_instance

/-- If `μ` is invertible, `μ⁻¹` is a separability morphism (the `G = 1` case of Prop. 2.53). -/
theorem isSeparability_inv_mul : IsSeparability A (inv μ[A]) := by
  refine ⟨IsIso.inv_hom_id _, ?_, ?_⟩
  · rw [IsIso.hom_inv_id, ← cancel_mono μ[A], Category.id_comp, Category.assoc, Category.assoc,
      MonObj.mul_assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      IsIso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · have h : (α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A] = μ[A] ▷ A ≫ μ[A] := (MonObj.mul_assoc A).symm
    rw [IsIso.hom_inv_id, ← cancel_mono μ[A], Category.id_comp, Category.assoc, Category.assoc, h,
      ← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- If `η` is invertible, a unital right action and a unital left action give equal maps
`(M₁ ⊗ A) ⊗ M₂ ⟶ M₁ ⊗ M₂`. -/
theorem whiskerRight_eq_of_isIso_one {M₁ M₂ : C} (r : M₁ ⊗ A ⟶ M₁)
    (hr1 : M₁ ◁ η[A] ≫ r = (ρ_ M₁).hom) (a : A ⊗ M₂ ⟶ M₂) (ha1 : η[A] ▷ M₂ ≫ a = (λ_ M₂).hom) :
    r ▷ M₂ = (α_ M₁ A M₂).hom ≫ M₁ ◁ a := by
  have hr : r = M₁ ◁ inv η[A] ≫ (ρ_ M₁).hom := by
    rw [← hr1, ← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have ha : a = inv η[A] ▷ M₂ ≫ (λ_ M₂).hom := by
    rw [← ha1, ← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight, Category.id_comp]
  rw [hr, ha]
  monoidal

/-- If `η` is invertible, every object is an `A`-module by `η⁻¹ ▷ U ≫ λ`. -/
abbrev trivialModObj (U : C) : ModObj A U where
  smul := inv η[A] ▷ U ≫ (λ_ U).hom
  one_smul := by
    change η[A] ▷ U ≫ inv η[A] ▷ U ≫ (λ_ U).hom = (λ_ U).hom
    rw [← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight, Category.id_comp]
  mul_smul := by
    change μ[A] ▷ U ≫ inv η[A] ▷ U ≫ (λ_ U).hom = (α_ A A U).hom ≫
      A ◁ (inv η[A] ▷ U ≫ (λ_ U).hom) ≫ inv η[A] ▷ U ≫ (λ_ U).hom
    rw [mul_eq_of_isIso_one A]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [whisker_exchange_assoc, whisker_exchange_assoc]
    monoidal

/-- If `η` is invertible, the action of an `A`-module is `η⁻¹ ▷ M ≫ λ`. -/
theorem smul_eq_of_isIso_one (M : Mod C A) :
    ModObj.smul (M := A) (X := M.X) = inv η[A] ▷ M.X ≫ (λ_ M.X).hom := by
  have h1 : η[A] ▷ M.X ≫ ModObj.smul (M := A) (X := M.X) = (λ_ M.X).hom :=
    ModObj.one_smul (M := A) M.X
  rw [← h1, ← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- If `η` is invertible, every morphism of underlying objects is `A`-linear. -/
instance full_forget_of_isIso_one : (Mod.forget (D := C) A).Full where
  map_surjective {M N} (f : M.X ⟶ N.X) := ⟨Mod.Hom.mk' f (by
    change ModObj.smul (M := A) (X := M.X) ≫ f = A ◁ f ≫ ModObj.smul (M := A) (X := N.X)
    rw [smul_eq_of_isIso_one A M, smul_eq_of_isIso_one A N, Category.assoc,
      whisker_exchange_assoc, leftUnitor_naturality]), rfl⟩

/-- The forgetful functor of modules is faithful. -/
instance faithful_forget_mod : (Mod.forget (D := C) A).Faithful where
  map_injective h := Mod.hom_ext _ _ h

/-- If `η` is invertible, every object underlies an `A`-module. -/
instance essSurj_forget_of_isIso_one : (Mod.forget (D := C) A).EssSurj where
  mem_essImage U := letI := trivialModObj A U; ⟨⟨U⟩, ⟨Iso.refl _⟩⟩

/-- If `η` is invertible, `Mod C A ≌ C` by forgetting. -/
def modEquivOfIsIsoOne : Mod C A ≌ C :=
  haveI : (Mod.forget (D := C) A).IsEquivalence := { }
  (Mod.forget (D := C) A).asEquivalence

end Generic

/-- `η : k ⟶ Fun(PUnit)` is invertible in `Rep k PUnit`. -/
theorem Rep.isIso_one_funAlgebra_punit (k : Type u) [Field k] :
    IsIso η[(Rep.regularAlgebra k PUnit.{u + 1}).X] := by
  have : IsIso ((forget (Rep k PUnit.{u + 1})).map η[(Rep.regularAlgebra k PUnit.{u + 1}).X]) := by
    rw [isIso_iff_bijective]
    exact ⟨fun x y h => congrFun h PUnit.unit, fun f => ⟨f PUnit.unit, funext fun _ => rfl⟩⟩
  exact isIso_of_reflects_iso _ (forget (Rep k PUnit.{u + 1}))

/-- `η : k ⟶ Fun(PUnit)` is invertible in `Rep.FinDim k PUnit`. -/
theorem Rep.FinDim.isIso_one_funAlgebra_punit (k : Type u) [Field k] :
    IsIso η[Rep.FinDim.funAlgebra k PUnit.{u + 1}] := by
  have := Rep.isIso_one_funAlgebra_punit k
  have h : (Rep.finiteDimensional k PUnit.{u + 1}).ι.map η[Rep.FinDim.funAlgebra k PUnit.{u + 1}] =
      η[(Rep.regularAlgebra k PUnit.{u + 1}).X] := rfl
  have : IsIso ((Rep.finiteDimensional k PUnit.{u + 1}).ι.map
      η[Rep.FinDim.funAlgebra k PUnit.{u + 1}]) := by
    rw [h]
    infer_instance
  exact isIso_of_fully_faithful (Rep.finiteDimensional k PUnit.{u + 1}).ι _

namespace CentralFunctor

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]

section TargetOf

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  (T : CentralFunctor (Rep.FinDim k G) D)

/-- The sizing's `Target`, with the instance `hasCoequalizer_pair T M₁ M₂` abstracted to any
coequalizer instance of the printed pair: the tensor object is (68), the unit is `A`. -/
def TargetOf (m : MonoidalCategory T.DeEquivariantization) : Prop :=
  (∀ (M₁ M₂ : T.DeEquivariantization) [HasCoequalizer (T.pairL M₁ M₂) (T.pairR M₁ M₂)],
    Nonempty ((m.tensorObj M₁ M₂).X ≅ T.relativeTensor M₁ M₂)) ∧
  Nonempty (m.tensorUnit.X ≅ T.algebra)

end TargetOf

variable {k : Type u} [Field k] (T : CentralFunctor (Rep.FinDim k PUnit.{u + 1}) D)

/-- For `G` trivial, the unit `η : 𝟙 ⟶ A` is invertible. -/
instance isIso_one_algebra_punit : IsIso η[T.algebra] := by
  have := Rep.FinDim.isIso_one_funAlgebra_punit k
  change IsIso (Functor.LaxMonoidal.ε (T.toFunctor ⋙ Center.forget D) ≫
    (T.toFunctor ⋙ Center.forget D).map η[Rep.FinDim.funAlgebra k PUnit.{u + 1}])
  infer_instance

/-- `sep_D` at `G = 1`: `μ⁻¹` is a separability morphism of `A`. -/
theorem trivial_sep : ∃ s, IsSeparability T.algebra s :=
  ⟨inv μ[T.algebra], isSeparability_inv_mul T.algebra⟩

/-- `sepSection_condition` at `G = 1`, with the separability morphism `μ⁻¹` of `trivial_sep`. -/
theorem trivial_sepSection_condition (M₁ M₂ : T.DeEquivariantization) :
    T.pairL M₁ M₂ ≫ T.sepSection (inv μ[T.algebra]) M₁ M₂ ≫ T.pairL M₁ M₂ =
      T.pairR M₁ M₂ ≫ T.sepSection (inv μ[T.algebra]) M₁ M₂ ≫ T.pairL M₁ M₂ :=
  T.sepSection_condition _ (isSeparability_inv_mul T.algebra) M₁ M₂

/-- For `G` trivial the two maps of the printed pair are equal. -/
theorem trivial_pair_eq (M₁ M₂ : T.DeEquivariantization) : T.pairL M₁ M₂ = T.pairR M₁ M₂ :=
  whiskerRight_eq_of_isIso_one T.algebra (T.rightAction M₁) (T.rightAction_one M₁)
    (ModObj.smul (M := T.algebra) (X := M₂.X)) (ModObj.one_smul (M := T.algebra) M₂.X)

/-- For `G` trivial the printed pair is split-coequalized by the identity of `M₁ ⊗ M₂`. -/
def trivialIsSplitCoequalizer (M₁ M₂ : T.DeEquivariantization) :
    IsSplitCoequalizer (T.pairL M₁ M₂) (T.pairR M₁ M₂) (𝟙 (M₁.X ⊗ M₂.X)) :=
  haveI : IsIso (T.pairR M₁ M₂) := by
    change IsIso ((α_ M₁.X T.algebra M₂.X).hom ≫ M₁.X ◁ ModObj.smul (M := T.algebra) (X := M₂.X))
    rw [smul_eq_of_isIso_one T.algebra M₂]
    infer_instance
  isSplitCoequalizerOfEq (T.trivial_pair_eq M₁ M₂) (inv _) (IsIso.inv_hom_id _)

/-- For `G` trivial the printed pair has a coequalizer, with no hypothesis on `D`. -/
theorem trivial_hasCoequalizer_pair (M₁ M₂ : T.DeEquivariantization) :
    HasCoequalizer (T.pairL M₁ M₂) (T.pairR M₁ M₂) :=
  haveI : HasSplitCoequalizer (T.pairL M₁ M₂) (T.pairR M₁ M₂) :=
    ⟨_, _, ⟨T.trivialIsSplitCoequalizer M₁ M₂⟩⟩
  inferInstance

/-- `trivial_relativeTensor`: for `G` trivial, (68) is `M₁ ⊗ M₂`, under any coequalizer
instance of the printed pair. -/
theorem trivial_relativeTensor (M₁ M₂ : T.DeEquivariantization)
    [HasCoequalizer (T.pairL M₁ M₂) (T.pairR M₁ M₂)] :
    Nonempty (T.relativeTensor M₁ M₂ ≅ M₁.X ⊗ M₂.X) :=
  ⟨IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
    (T.trivialIsSplitCoequalizer M₁ M₂).isCoequalizer⟩

/-- For `G` trivial, `Mod D A ≌ D` by forgetting. -/
abbrev trivialEquiv : T.DeEquivariantization ≌ D := modEquivOfIsIsoOne T.algebra

/-- For `G` trivial, the monoidal structure of `D` transported to `Mod D A`. -/
abbrev trivialMonoidal : MonoidalCategory T.DeEquivariantization :=
  Monoidal.transport T.trivialEquiv.symm

/-- `trivial_monoidal_equiv`: for `G` trivial there is a monoidal structure on `Mod D A` whose
tensor object is (68) and whose unit is `A`, with `Mod D A ≌ D` monoidal. -/
theorem trivial_monoidal_equiv :
    ∃ m, T.TargetOf m ∧ ∃ e : T.DeEquivariantization ≌ D, letI := m; Nonempty e.functor.Monoidal :=
  ⟨T.trivialMonoidal,
    ⟨fun M₁ M₂ _ => (T.trivial_relativeTensor M₁ M₂).elim fun i =>
      ⟨(T.trivialEquiv.counitIso.app (M₁.X ⊗ M₂.X)) ≪≫ i.symm⟩,
      ⟨(T.trivialEquiv.counitIso.app (𝟙_ D)) ≪≫ (asIso η[T.algebra])⟩⟩,
    T.trivialEquiv,
    ⟨inferInstanceAs (Monoidal.equivalenceTransported T.trivialEquiv.symm).inverse.Monoidal⟩⟩

end CentralFunctor

end CategoryTheory
