/-
Vector spaces graded by an additive monoid, as a tensor category in the presentable setting.
-/
import Canon.Lemmas.PrTensor.CompactProjective
import Canon.Lemmas.PrTensor.GradedVect
import Canon.PrTensor.Cells
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Presheaf

/-!
# Vector spaces graded by a monoid

For an additive monoid `W`, possibly not commutative, Mathlib's
`GradedObject W (ModuleCat k)` with `(X ⊗ Y)ₙ = ⨁_{i + j = n} Xᵢ ⊗ Yⱼ` is a tensor category in
the presentable setting, `BraidedDualizability.FreeTest.gradedTens k W`: tensoring with a fixed
object on either side has a right adjoint. The lines `gradedUnitAt k W w` corepresent evaluation
in degree `w`.
-/

namespace BraidedDualizability.FreeTest

open CategoryTheory CategoryTheory.Limits MonoidalCategory GradedObject PrTensor PrTensorLemmas

universe u

variable (k : Type u) [Field k]

/-- Tensoring on the left with a vector space preserves small colimits. -/
theorem preservesColimits_curriedTensor_left (V : ModuleCat.{u} k) :
    PreservesColimitsOfSize.{u, u} ((curriedTensor (ModuleCat.{u} k)).obj V) :=
  inferInstanceAs (PreservesColimitsOfSize.{u, u} (tensorLeft V))

/-- Tensoring on the right with a vector space preserves small colimits. -/
theorem preservesColimits_curriedTensor_right (V : ModuleCat.{u} k) :
    PreservesColimitsOfSize.{u, u} ((curriedTensor (ModuleCat.{u} k)).flip.obj V) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight V)

attribute [local instance] preservesColimits_curriedTensor_left
  preservesColimits_curriedTensor_right gradedObjectPreadditive gradedObjectLinear

variable (W : Type u) [AddMonoid W] [DecidableEq W]

/-- The category of `W`-graded vector spaces. -/
abbrev Graded : Type (u + 1) := GradedObject W (ModuleCat.{u} k)

/-- Graded vector spaces form a monoidal category. -/
noncomputable abbrev gradedMonoidal : MonoidalCategory (Graded k W) :=
  GradedObject.monoidalCategory

attribute [local instance] gradedMonoidal

variable {k W}

/-- A morphism out of a tensor product, restricted to a summand. -/
noncomputable abbrev ιT (X Y : Graded k W) (i j n : W) (h : i + j = n) :
    X i ⊗ Y j ⟶ (X ⊗ Y : Graded k W) n :=
  GradedObject.Monoidal.ιTensorObj X Y i j n h

/-- Summands of a tensor product are natural in both factors. -/
theorem ιT_tensorHom {X X' Y Y' : Graded k W} (f : X ⟶ X') (g : Y ⟶ Y') (i j n : W)
    (h : i + j = n) :
    ιT X Y i j n h ≫ (f ⊗ₘ g : X ⊗ Y ⟶ X' ⊗ Y') n = (f i ⊗ₘ g j) ≫ ιT X' Y' i j n h :=
  GradedObject.Monoidal.ι_tensorHom f g i j n h

/-- Summands of a tensor product, whiskered on the left. -/
theorem ιT_whiskerLeft (X : Graded k W) {Y Y' : Graded k W} (g : Y ⟶ Y') (i j n : W)
    (h : i + j = n) :
    ιT X Y i j n h ≫ (X ◁ g : X ⊗ Y ⟶ X ⊗ Y') n = (X i ◁ g j) ≫ ιT X Y' i j n h :=
  (GradedObject.Monoidal.ι_tensorHom (𝟙 X) g i j n h).trans (by
    change (𝟙 (X i) ⊗ₘ g j) ≫ _ = _
    rw [id_tensorHom])

/-- Summands of a tensor product, whiskered on the right. -/
theorem ιT_whiskerRight {X X' : Graded k W} (f : X ⟶ X') (Y : Graded k W) (i j n : W)
    (h : i + j = n) :
    ιT X Y i j n h ≫ (f ▷ Y : X ⊗ Y ⟶ X' ⊗ Y) n = (f i ▷ Y j) ≫ ιT X' Y i j n h :=
  (GradedObject.Monoidal.ι_tensorHom f (𝟙 Y) i j n h).trans (by
    change (f i ⊗ₘ 𝟙 (Y j)) ≫ _ = _
    rw [tensorHom_id])

/-- Morphisms out of a tensor product are determined on the summands. -/
theorem tensor_hom_ext {X Y Z : Graded k W} {f g : X ⊗ Y ⟶ Z}
    (h : ∀ i j, ιT X Y i j (i + j) rfl ≫ f (i + j) = ιT X Y i j (i + j) rfl ≫ g (i + j)) :
    f = g := by
  have key : ∀ (n i j : W) (hn : i + j = n),
      ιT X Y i j n hn ≫ f n = ιT X Y i j n hn ≫ g n := by
    rintro _ i j rfl
    exact h i j
  funext n
  exact GradedObject.Monoidal.tensorObj_ext (f n) (g n) (key n)

/-- The morphism out of a tensor product given on the summands. -/
noncomputable def tensorDesc {X Y Z : Graded k W} (f : ∀ i j, X i ⊗ Y j ⟶ Z (i + j)) :
    X ⊗ Y ⟶ Z := fun _ =>
  GradedObject.Monoidal.tensorObjDesc fun i j h => f i j ≫ eqToHom (congrArg Z h)

/-- The morphism given on the summands restricts to them. -/
theorem ιT_tensorDesc {X Y Z : Graded k W} (f : ∀ i j, X i ⊗ Y j ⟶ Z (i + j)) (i j : W) :
    ιT X Y i j (i + j) rfl ≫ tensorDesc f (i + j) = f i j :=
  (GradedObject.Monoidal.ι_tensorObjDesc
    (fun i j h => f i j ≫ eqToHom (congrArg Z h)) i j rfl).trans (Category.comp_id _)

/-- Composition with the components of `g`, on families out of the degrees of `X`. -/
def postcompLeft (X : Graded k W) {Y Y' : Graded k W} (g : Y ⟶ Y') (j : W) :
    (∀ i, X i ⟶ Y (i + j)) →ₗ[k] ∀ i, X i ⟶ Y' (i + j) :=
  LinearMap.pi fun i => (Linear.rightComp k (X i) (g (i + j))).comp (LinearMap.proj i)

/-- Composition with the components of `g`, on families out of the degrees of `X`. -/
def postcompRight (X : Graded k W) {Y Y' : Graded k W} (g : Y ⟶ Y') (i : W) :
    (∀ j, X j ⟶ Y (i + j)) →ₗ[k] ∀ j, X j ⟶ Y' (i + j) :=
  LinearMap.pi fun j => (Linear.rightComp k (X j) (g (i + j))).comp (LinearMap.proj j)

/-- The right adjoint of tensoring on the left with `X`. -/
noncomputable def innerHomLeft (X : Graded k W) : Graded k W ⥤ Graded k W where
  obj Y j := ModuleCat.of k (∀ i, X i ⟶ Y (i + j))
  map g j := ModuleCat.ofHom (postcompLeft X g j)
  map_id Y := by
    funext j
    refine ModuleCat.hom_ext (LinearMap.ext fun F => funext fun i => ?_)
    exact Category.comp_id (F i)
  map_comp g g' := by
    funext j
    refine ModuleCat.hom_ext (LinearMap.ext fun F => funext fun i => ?_)
    exact (Category.assoc (F i) _ _).symm

/-- The right adjoint of tensoring on the right with `X`. -/
noncomputable def innerHomRight (X : Graded k W) : Graded k W ⥤ Graded k W where
  obj Y i := ModuleCat.of k (∀ j, X j ⟶ Y (i + j))
  map g i := ModuleCat.ofHom (postcompRight X g i)
  map_id Y := by
    funext i
    refine ModuleCat.hom_ext (LinearMap.ext fun F => funext fun j => ?_)
    exact Category.comp_id (F j)
  map_comp g g' := by
    funext i
    refine ModuleCat.hom_ext (LinearMap.ext fun F => funext fun j => ?_)
    exact (Category.assoc (F j) _ _).symm

/-- A morphism out of `X ⊗ A`, as families out of the degrees of `X`. -/
noncomputable def curryLeft {X A Y : Graded k W} (f : X ⊗ A ⟶ Y) (j : W) :
    A j →ₗ[k] ∀ i, X i ⟶ Y (i + j) :=
  LinearMap.pi fun i =>
    (Linear.rightComp k (ModuleCat.of k (X i)) (ιT X A i j (i + j) rfl ≫ f (i + j))).comp
      ((ModuleCat.homLinearEquiv (S := k)).symm.toLinearMap.comp
        (TensorProduct.mk k (X i) (A j)).flip)

/-- A morphism out of `A ⊗ X`, as families out of the degrees of `X`. -/
noncomputable def curryRight {X A Y : Graded k W} (f : A ⊗ X ⟶ Y) (i : W) :
    A i →ₗ[k] ∀ j, X j ⟶ Y (i + j) :=
  LinearMap.pi fun j =>
    (Linear.rightComp k (ModuleCat.of k (X j)) (ιT A X i j (i + j) rfl ≫ f (i + j))).comp
      ((ModuleCat.homLinearEquiv (S := k)).symm.toLinearMap.comp
        (TensorProduct.mk k (A i) (X j)))

/-- Families out of the degrees of `X`, as bilinear maps on `X i` and `A j`. -/
noncomputable def uncurryLeft {X A Y : Graded k W}
    (g : ∀ j, A j →ₗ[k] ∀ i, X i ⟶ Y (i + j)) (i j : W) : X i ⊗ A j ⟶ Y (i + j) :=
  ModuleCat.ofHom (TensorProduct.lift ((ModuleCat.homLinearEquiv (S := k)).toLinearMap.comp
    ((LinearMap.proj i).comp (g j))).flip)

/-- Families out of the degrees of `X`, as bilinear maps on `A i` and `X j`. -/
noncomputable def uncurryRight {X A Y : Graded k W}
    (g : ∀ i, A i →ₗ[k] ∀ j, X j ⟶ Y (i + j)) (i j : W) : A i ⊗ X j ⟶ Y (i + j) :=
  ModuleCat.ofHom (TensorProduct.lift ((ModuleCat.homLinearEquiv (S := k)).toLinearMap.comp
    ((LinearMap.proj j).comp (g i))))

/-- Tensoring on the left with `X` is left adjoint to `innerHomLeft X`. -/
noncomputable def tensorLeftAdjunction (X : Graded k W) : tensorLeft X ⊣ innerHomLeft X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A Y =>
        { toFun := fun f j => ModuleCat.ofHom (curryLeft f j)
          invFun := fun g => tensorDesc (uncurryLeft fun j => (g j).hom)
          left_inv := fun f => by
            apply tensor_hom_ext
            intro i j
            refine (ιT_tensorDesc _ i j).trans ?_
            apply ModuleCat.MonoidalCategory.tensor_ext
            intro x a
            rfl
          right_inv := fun g => by
            funext j
            refine ModuleCat.hom_ext (LinearMap.ext fun a => funext fun i => ?_)
            refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
            exact congrArg (fun φ : X i ⊗ A j ⟶ Y (i + j) => φ (x ⊗ₜ a))
              (ιT_tensorDesc (uncurryLeft fun j => (g j).hom) i j) }
      homEquiv_naturality_left_symm := fun {A' A Y} φ g => by
        apply tensor_hom_ext
        intro i j
        refine (ιT_tensorDesc _ i j).trans ?_
        change _ = ιT X A' i j (i + j) rfl ≫ (X ◁ φ : X ⊗ A' ⟶ X ⊗ A) (i + j) ≫ _
        rw [← Category.assoc, ιT_whiskerLeft, Category.assoc]
        refine Eq.trans ?_ (congrArg ((X i ◁ φ j) ≫ ·) (ιT_tensorDesc _ i j).symm)
        apply ModuleCat.MonoidalCategory.tensor_ext
        intro x a
        rfl
      homEquiv_naturality_right := fun {A Y Y'} f g => by
        funext j
        exact ModuleCat.hom_ext (LinearMap.ext fun a => funext fun i => rfl) }

/-- Tensoring on the right with `X` is left adjoint to `innerHomRight X`. -/
noncomputable def tensorRightAdjunction (X : Graded k W) : tensorRight X ⊣ innerHomRight X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A Y =>
        { toFun := fun f i => ModuleCat.ofHom (curryRight f i)
          invFun := fun g => tensorDesc (uncurryRight fun i => (g i).hom)
          left_inv := fun f => by
            apply tensor_hom_ext
            intro i j
            refine (ιT_tensorDesc _ i j).trans ?_
            apply ModuleCat.MonoidalCategory.tensor_ext
            intro a x
            rfl
          right_inv := fun g => by
            funext i
            refine ModuleCat.hom_ext (LinearMap.ext fun a => funext fun j => ?_)
            refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
            exact congrArg (fun φ : A i ⊗ X j ⟶ Y (i + j) => φ (a ⊗ₜ x))
              (ιT_tensorDesc (uncurryRight fun i => (g i).hom) i j) }
      homEquiv_naturality_left_symm := fun {A' A Y} φ g => by
        apply tensor_hom_ext
        intro i j
        refine (ιT_tensorDesc _ i j).trans ?_
        change _ = ιT A' X i j (i + j) rfl ≫ (φ ▷ X : A' ⊗ X ⟶ A ⊗ X) (i + j) ≫ _
        rw [← Category.assoc, ιT_whiskerRight, Category.assoc]
        refine Eq.trans ?_ (congrArg ((φ i ▷ X j) ≫ ·) (ιT_tensorDesc _ i j).symm)
        apply ModuleCat.MonoidalCategory.tensor_ext
        intro a x
        rfl
      homEquiv_naturality_right := fun {A Y Y'} f g => by
        funext i
        exact ModuleCat.hom_ext (LinearMap.ext fun a => funext fun j => rfl) }

variable (k W)

omit [AddMonoid W] [DecidableEq W] in
/-- Graded vector spaces form a locally presentable category. -/
theorem isLocallyPresentable_graded : IsLocallyPresentable.{u} (Graded k W) := by
  have := isLocallyPresentable_moduleCat.{u} k
  exact ((Discrete.opposite W).congrLeft.trans
    (piEquivalenceFunctorDiscrete W (ModuleCat.{u} k)).symm).isLocallyPresentable

/-- The tensor product of graded vector spaces is additive in each variable. -/
theorem graded_monoidalPreadditive : MonoidalPreadditive (Graded k W) where
  whiskerLeft_zero := fun {X Y Z} => by
    apply tensor_hom_ext
    intro i j
    rw [ιT_whiskerLeft]
    exact (by simp : (X i ◁ (0 : Y j ⟶ Z j)) ≫ ιT X Z i j (i + j) rfl = _ ≫ 0)
  zero_whiskerRight := fun {X Y Z} => by
    apply tensor_hom_ext
    intro i j
    rw [ιT_whiskerRight]
    exact (by simp : ((0 : Y i ⟶ Z i) ▷ X j) ≫ ιT Z X i j (i + j) rfl = _ ≫ 0)
  whiskerLeft_add := fun {X Y Z} f g => by
    apply tensor_hom_ext
    intro i j
    rw [ιT_whiskerLeft]
    refine Eq.trans ?_ (Preadditive.comp_add _ _ _ _ _ _).symm
    rw [ιT_whiskerLeft, ιT_whiskerLeft, ← Preadditive.add_comp,
      ← MonoidalPreadditive.whiskerLeft_add]
    rfl
  add_whiskerRight := fun {X Y Z} f g => by
    apply tensor_hom_ext
    intro i j
    rw [ιT_whiskerRight]
    refine Eq.trans ?_ (Preadditive.comp_add _ _ _ _ _ _).symm
    rw [ιT_whiskerRight, ιT_whiskerRight, ← Preadditive.add_comp,
      ← MonoidalPreadditive.add_whiskerRight]
    rfl

attribute [local instance] graded_monoidalPreadditive

/-- The tensor product of graded vector spaces is linear in each variable. -/
theorem graded_monoidalLinear : MonoidalLinear k (Graded k W) where
  whiskerLeft_smul := fun X {Y Z} r f => by
    apply tensor_hom_ext
    intro i j
    rw [ιT_whiskerLeft]
    change _ = ιT X Y i j (i + j) rfl ≫ (r • (X ◁ f : X ⊗ Y ⟶ X ⊗ Z) (i + j))
    rw [Linear.comp_smul, ιT_whiskerLeft, ← Linear.smul_comp, ← MonoidalLinear.whiskerLeft_smul]
    rfl
  smul_whiskerRight := fun r {Y Z} f X => by
    apply tensor_hom_ext
    intro i j
    rw [ιT_whiskerRight]
    change _ = ιT Y X i j (i + j) rfl ≫ (r • (f ▷ X : Y ⊗ X ⟶ Z ⊗ X) (i + j))
    rw [Linear.comp_smul, ιT_whiskerRight, ← Linear.smul_comp, ← MonoidalLinear.smul_whiskerRight]
    rfl

/-- Graded vector spaces form a tensor category in the presentable setting. -/
theorem isPrTensor_graded : IsPrTensor k (Graded k W) where
  locallyPresentable := isLocallyPresentable_graded k W
  monoidalPreadditiveB := graded_monoidalPreadditive k W
  monoidalLinear := graded_monoidalLinear k W
  preservesColimits_tensorLeft X := (tensorLeftAdjunction X).leftAdjoint_preservesColimits
  preservesColimits_tensorRight X := (tensorRightAdjunction X).leftAdjoint_preservesColimits

/-- `W`-graded vector spaces as an object of `Tens`. -/
noncomputable def gradedTens : TensCat k where
  carrier := Graded k W
  isPrTensor := isPrTensor_graded k W

omit [AddMonoid W] in
/-- The line in degree `w`. -/
noncomputable abbrev gradedUnitAt (w : W) : Graded k W :=
  (GradedObject.single w).obj (ModuleCat.of k k)

/-- The generator of the line in degree `w`. -/
noncomputable def gradedUnitGen (w : W) : gradedUnitAt k W w w :=
  (singleObjApplyIso w (ModuleCat.of k k)).inv (1 : k)

variable {k W}

/-- The morphism out of a line given by a vector in its degree. -/
noncomputable def gradedUnitDesc {w : W} {Y : Graded k W} (y : Y w) : gradedUnitAt k W w ⟶ Y :=
  fun i =>
    if h : i = w then
      (singleObjApplyIsoOfEq w (ModuleCat.of k k) i h).hom ≫
        ModuleCat.ofHom (LinearMap.toSpanSingleton k (Y w) y) ≫ eqToHom (congrArg Y h.symm)
    else (isInitialSingleObjApply w (ModuleCat.of k k) i h).to _

omit [AddMonoid W] in
/-- The morphism out of a line sends the generator to the given vector. -/
theorem gradedUnitDesc_gen {w : W} {Y : Graded k W} (y : Y w) :
    gradedUnitDesc y w (gradedUnitGen k W w) = y := by
  simp only [gradedUnitDesc, ↓reduceDIte, eqToHom_refl, Category.comp_id, gradedUnitGen]
  rw [ModuleCat.comp_apply, ← ModuleCat.comp_apply
    (singleObjApplyIso w (ModuleCat.of k k)).inv, Iso.inv_hom_id]
  exact one_smul k y

omit [AddMonoid W] in
/-- Morphisms out of a line are determined by the image of the generator. -/
theorem gradedUnit_hom_ext {w : W} {Y : Graded k W} {f g : gradedUnitAt k W w ⟶ Y}
    (h : f w (gradedUnitGen k W w) = g w (gradedUnitGen k W w)) : f = g := by
  funext i
  by_cases hi : i = w
  · subst hi
    refine (cancel_epi (f := (singleObjApplyIso i (ModuleCat.of k k)).inv)).1 ?_
    ext
    exact h
  · exact (isInitialSingleObjApply w (ModuleCat.of k k) i hi).hom_ext _ _

/-- The lines at the vectors of bases of the degrees of `V` have `V` as coproduct. -/
noncomputable def isColimitBasisCofan (V : Graded k W) :
    IsColimit (Cofan.mk V fun p : Σ w, Module.Basis.ofVectorSpaceIndex k (V w) =>
      gradedUnitDesc (Module.Basis.ofVectorSpace k (V p.1) p.2)) :=
  Cofan.IsColimit.mk _
    (fun s w => ModuleCat.ofHom ((Module.Basis.ofVectorSpace k (V w)).constr k fun b =>
      s.inj ⟨w, b⟩ w (gradedUnitGen k W w)))
    (fun s p => by
      apply gradedUnit_hom_ext
      change ((Module.Basis.ofVectorSpace k (V p.1)).constr k fun b =>
          s.inj ⟨p.1, b⟩ p.1 (gradedUnitGen k W p.1))
        (gradedUnitDesc (Module.Basis.ofVectorSpace k (V p.1) p.2) p.1
          (gradedUnitGen k W p.1)) = _
      rw [gradedUnitDesc_gen, Module.Basis.constr_basis])
    (fun s m hm => by
      funext w
      apply ModuleCat.hom_ext
      apply (Module.Basis.ofVectorSpace k (V w)).ext
      intro b
      change (m w).hom _ = ((Module.Basis.ofVectorSpace k (V w)).constr k fun b =>
        s.inj ⟨w, b⟩ w (gradedUnitGen k W w)) _
      rw [Module.Basis.constr_basis]
      refine Eq.trans ?_ (congrArg (fun φ : gradedUnitAt k W w ⟶ s.pt =>
        φ w (gradedUnitGen k W w)) (hm ⟨w, b⟩))
      exact congrArg (m w).hom (gradedUnitDesc_gen _).symm)

end BraidedDualizability.FreeTest
