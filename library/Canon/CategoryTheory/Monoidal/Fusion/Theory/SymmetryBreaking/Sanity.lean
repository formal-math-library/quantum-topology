import Canon.CategoryTheory.Monoidal.Fusion.Theory.SymmetryBreaking
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section

universe w v u

namespace CategoryTheory.FusionTheorySymmetryBreakingSanity

open CategoryTheory MonoidalCategory

section Table

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] [DaggerCategory C]

/-- qt-con-four-level-classification-of-symmetry-breaking, degenerate: for the trivial symmetry
group the dimension-1 datum `ω₁` is trivial. -/
theorem sectorAction_trivial (d : SymmetryBreakingData C Unit) : d.sectorAction = 1 := by
  ext u
  cases u
  exact congrArg Units.val (map_one d.sectorAction)

/-- qt-con-four-level-classification-of-symmetry-breaking, characterisation: the dimension-0 order
parameter space `G ⧸ H` is a point exactly when nothing is broken, `H = G`. -/
theorem orderParameter_point_iff {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (d : SymmetryBreakingData C G) :
    Subsingleton (G ⧸ d.unbroken) ↔ d.unbroken = ⊤ := by
  constructor
  · intro _
    refine eq_top_iff.mpr fun g _ => ?_
    simpa only [inv_one, one_mul] using
      QuotientGroup.eq.mp (Subsingleton.elim ((1 : G) : G ⧸ d.unbroken) g)
  · intro h
    rw [h]
    exact QuotientGroup.subsingleton_quotient_top

/-- qt-con-four-level-classification-of-symmetry-breaking, oracle: the unit of `Γ₁` is the class
of the identity functor (the unit of `Aut(C)`), not an arbitrary element. -/
theorem symmetryGammaOne_one :
    ((1 : SymmetryGammaOne C) : Skeleton
      (LaxMonoidalFunctor.isUnitaryBraidedAutoequivalence C).FullSubcategory) =
      toSkeleton (𝟙_ (LaxMonoidalFunctor.isUnitaryBraidedAutoequivalence C).FullSubcategory) :=
  rfl

/-- qt-con-four-level-classification-of-symmetry-breaking, characterisation: composition of
automorphisms of the identity functor is commutative. -/
theorem symmetryGammaTwo_hom_comm (a b : SymmetryGammaTwo C) :
    a.hom ≫ b.hom = b.hom ≫ a.hom :=
  MonoidalCategory.unitEndo_comm a.hom b.hom

/-- qt-con-four-level-classification-of-symmetry-breaking, the `U(1)` row: the circle group with
its topology is a symmetry group of the table; its level-4 group is `H⁴(BU(1), ℤ)` of the
classifying space of the topological group, not the cohomology of `U(1)` as a discrete group. -/
theorem circle_symmetryBreakingData :
    ∃ d : SymmetryBreakingData C Circle, d.unbroken = ⊤ ∧ d.sectorAction = 1 :=
  ⟨⟨⊤, 1, 0, 0⟩, rfl, rfl⟩

variable (C) in
/-- A `U(1)` symmetry broken in dimension 0 to the trivial subgroup (order parameter in `U(1)`),
with nothing broken in dimensions 1, 2 and 4. -/
def circleBroken : SymmetryBreakingData C Circle := ⟨⊥, 1, 0, 0⟩

/-- qt-con-four-level-classification-of-symmetry-breaking: the order-parameter space of
`circleBroken` is not a point. -/
theorem circleBroken_orderParameter_not_point :
    ¬ Subsingleton (Circle ⧸ (circleBroken C).unbroken) := by
  intro h
  have hb := (orderParameter_point_iff (circleBroken C)).mp h
  have hm : Circle.exp Real.pi ∈ (circleBroken C).unbroken := hb ▸ Subgroup.mem_top _
  have h1 := congrArg (fun z : Circle => (z : ℂ)) (Subgroup.mem_bot.mp hm)
  simp only [Circle.coe_exp, Circle.coe_one] at h1
  rw [Complex.exp_pi_mul_I] at h1
  norm_num at h1

end Table

section Model

/-- The one-object category with one morphism, the model of the statements below. -/
abbrev PtCat : Type := Discrete PUnit.{1}

/-- Each hom-set of `PtCat` is a point. -/
scoped instance ptCat_homUnique (X Y : PtCat) : Unique (X ⟶ Y) where
  default := eqToHom (Subsingleton.elim X Y)
  uniq _ := Subsingleton.elim _ _

/-- `PtCat` is preadditive, each hom-group the trivial group. -/
scoped instance ptCat_preadditive : Preadditive PtCat where
  homGroup X Y := (Equiv.ofUnique (X ⟶ Y) PUnit.{1}).addCommGroup
  add_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  comp_add _ _ _ _ _ _ := Subsingleton.elim _ _

/-- `PtCat` is `ℂ`-linear, each hom-space the zero space. -/
scoped instance ptCat_linear : Linear ℂ PtCat where
  homModule X Y := (Equiv.ofUnique (X ⟶ Y) PUnit.{1}).module ℂ
  smul_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  comp_smul _ _ _ _ _ _ := Subsingleton.elim _ _

/-- `PtCat` is a dagger category, the dagger of the unique morphism being the unique morphism. -/
scoped instance ptCat_dagger : DaggerCategory PtCat where
  dagger _ := default
  dagger_id _ := Subsingleton.elim _ _
  dagger_comp _ _ := Subsingleton.elim _ _
  dagger_dagger _ := Subsingleton.elim _ _

/-- In `PtCat` all unitary braided autoequivalences are isomorphic. -/
theorem ptCat_skeleton_subsingleton :
    Subsingleton
      (Skeleton (LaxMonoidalFunctor.isUnitaryBraidedAutoequivalence PtCat).FullSubcategory) := by
  constructor
  intro a b
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  apply _root_.Quotient.sound
  exact ⟨ObjectProperty.isoMk _ (LaxMonoidalFunctor.isoOfComponents
    (fun _ => ⟨default, default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩)
    (fun _ => Subsingleton.elim _ _) (Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _))⟩

end Model

/-- qt-con-four-level-classification-of-symmetry-breaking, characterisation: `Γ₁` is read off the
category: there is a unitary braided category whose `Γ₁` is trivial. -/
theorem exists_symmetryGammaOne_subsingleton :
    ∃ (C : Type) (_ : Category.{0} C) (_ : MonoidalCategory C) (_ : BraidedCategory C)
      (_ : Preadditive C) (_ : Linear ℂ C) (_ : DaggerCategory C),
      Subsingleton (SymmetryGammaOne C) :=
  ⟨PtCat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨fun _ _ => Units.ext (ptCat_skeleton_subsingleton.elim _ _)⟩⟩

/-- qt-con-four-level-classification-of-symmetry-breaking, characterisation: `Γ₂` is read off the
category: there is a unitary braided category whose `Γ₂` is trivial. -/
theorem exists_symmetryGammaTwo_subsingleton :
    ∃ (C : Type) (_ : Category.{0} C) (_ : MonoidalCategory C) (_ : BraidedCategory C)
      (_ : Preadditive C) (_ : Linear ℂ C) (_ : DaggerCategory C),
      Subsingleton (SymmetryGammaTwo C) :=
  ⟨PtCat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨fun _ _ => Iso.ext (ObjectProperty.hom_ext _
      (LaxMonoidalFunctor.hom_ext (NatTrans.ext (funext fun _ => Subsingleton.elim _ _))))⟩⟩

/-- qt-con-four-level-classification-of-symmetry-breaking, characterisation: `ω₁` lands in the
`Γ₁` of `C`: there is a unitary braided category over which every datum for the translations
`G = ℤ` has `ω₁ = 1` (a free `Γ₁ = S₄` admits the honeycomb datum `ω₁ = (e m) ≠ 1`). -/
theorem exists_sectorAction_forced_trivial :
    ∃ (C : Type) (_ : Category.{0} C) (_ : MonoidalCategory C) (_ : BraidedCategory C)
      (_ : Preadditive C) (_ : Linear ℂ C) (_ : DaggerCategory C),
      ∀ d : SymmetryBreakingData C (Multiplicative ℤ), d.sectorAction = 1 :=
  ⟨PtCat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun _ => MonoidHom.ext fun _ =>
      Units.ext (ptCat_skeleton_subsingleton.elim _ _)⟩

section SwapModel

/-- The one object of the swap model. -/
structure SwapObj : Type

/-- One object with endomorphism algebra `ℂ × ℂ`, composition the product. -/
instance swapObj_category : Category SwapObj where
  Hom _ _ := ℂ × ℂ
  id _ := (1 : ℂ × ℂ)
  comp f g := @HMul.hMul (ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ) instHMul f g
  id_comp f := one_mul (f : ℂ × ℂ)
  comp_id f := mul_one (f : ℂ × ℂ)
  assoc f g h := mul_assoc (f : ℂ × ℂ) g h

/-- Composition in `SwapObj` is the product of `ℂ × ℂ`. -/
theorem swapObj_comp_def {X Y Z : SwapObj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = @HMul.hMul (ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ) instHMul f g := rfl

/-- The identity of `SwapObj` is the unit of `ℂ × ℂ`. -/
theorem swapObj_id_def (X : SwapObj) : 𝟙 X = (1 : ℂ × ℂ) := rfl

/-- The strict monoidal structure: the tensor of morphisms is the product. -/
instance swapObj_monoidal : MonoidalCategory SwapObj where
  tensorObj _ _ := ⟨⟩
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom f g := @HMul.hMul (ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ) instHMul f g
  tensorUnit := ⟨⟩
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def f g := rfl
  id_tensorHom_id _ _ := mul_one (1 : ℂ × ℂ)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    simp only [swapObj_comp_def]
    ring
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := by
    simp only [swapObj_comp_def, Iso.refl_hom, swapObj_id_def]
    ring
  leftUnitor_naturality f := by
    simp only [swapObj_comp_def, Iso.refl_hom, swapObj_id_def]
    ring
  rightUnitor_naturality f := by
    simp only [swapObj_comp_def, Iso.refl_hom, swapObj_id_def]
    ring
  pentagon _ _ _ _ := by
    simp only [swapObj_comp_def, Iso.refl_hom, swapObj_id_def]
    ring
  triangle _ _ := by
    simp only [swapObj_comp_def, Iso.refl_hom, swapObj_id_def]
    ring

/-- The tensor of morphisms of `SwapObj` is the product of `ℂ × ℂ`. -/
theorem swapObj_tensorHom_def {X Y X' Y' : SwapObj} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (f ⊗ₘ g) = @HMul.hMul (ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ) instHMul f g := rfl

/-- The associator of `SwapObj` is the identity. -/
theorem swapObj_associator_hom (X Y Z : SwapObj) : (α_ X Y Z).hom = (1 : ℂ × ℂ) := rfl

/-- The inverse associator of `SwapObj` is the identity. -/
theorem swapObj_associator_inv (X Y Z : SwapObj) : (α_ X Y Z).inv = (1 : ℂ × ℂ) := rfl

/-- The left unitor of `SwapObj` is the identity. -/
theorem swapObj_leftUnitor_hom (X : SwapObj) : (λ_ X).hom = (1 : ℂ × ℂ) := rfl

/-- The right unitor of `SwapObj` is the identity. -/
theorem swapObj_rightUnitor_hom (X : SwapObj) : (ρ_ X).hom = (1 : ℂ × ℂ) := rfl

/-- Left whiskering in `SwapObj` does nothing. -/
theorem swapObj_whiskerLeft_def (X : SwapObj) {Y Y' : SwapObj} (f : Y ⟶ Y') :
    X ◁ f = f := rfl

/-- Right whiskering in `SwapObj` does nothing. -/
theorem swapObj_whiskerRight_def {X X' : SwapObj} (f : X ⟶ X') (Y : SwapObj) :
    f ▷ Y = f := rfl

/-- The trivial (symmetric) braiding. -/
instance swapObj_braided : BraidedCategory SwapObj where
  braiding _ _ := Iso.refl _
  braiding_naturality_right _ _ _ f := by
    simp only [swapObj_comp_def, Iso.refl_hom, swapObj_id_def, swapObj_whiskerLeft_def,
      swapObj_whiskerRight_def]
    ring
  braiding_naturality_left f _ := by
    simp only [swapObj_comp_def, Iso.refl_hom, swapObj_id_def, swapObj_whiskerLeft_def,
      swapObj_whiskerRight_def]
    ring
  hexagon_forward _ _ _ := by
    simp only [swapObj_comp_def, Iso.refl_hom, swapObj_id_def, swapObj_whiskerLeft_def,
      swapObj_whiskerRight_def, swapObj_associator_hom]
  hexagon_reverse _ _ _ := by
    simp only [swapObj_comp_def, Iso.refl_hom, swapObj_id_def, swapObj_whiskerLeft_def,
      swapObj_whiskerRight_def, swapObj_associator_inv]

/-- The hom-groups are the additive group of `ℂ × ℂ`. -/
instance swapObj_preadditive : Preadditive SwapObj where
  homGroup _ _ := inferInstanceAs (AddCommGroup (ℂ × ℂ))
  add_comp _ _ _ f f' g := add_mul (R := ℂ × ℂ) f f' g
  comp_add _ _ _ f g g' := mul_add (R := ℂ × ℂ) f g g'

/-- The hom-spaces are the `ℂ`-vector space `ℂ × ℂ`. -/
instance swapObj_linear : Linear ℂ SwapObj where
  homModule _ _ := inferInstanceAs (Module ℂ (ℂ × ℂ))
  smul_comp _ _ _ c f g := smul_mul_assoc (β := ℂ × ℂ) c f g
  comp_smul _ _ _ f c g := mul_smul_comm (β := ℂ × ℂ) c f g

/-- The dagger is complex conjugation in each factor. -/
instance swapObj_dagger : DaggerCategory SwapObj where
  dagger f := @Star.star (ℂ × ℂ) _ f
  dagger_id _ := star_one (ℂ × ℂ)
  dagger_comp f g := by
    exact star_mul (R := ℂ × ℂ) f g
  dagger_dagger f := @star_star (ℂ × ℂ) _ f

/-- The functor exchanging the two factors of `ℂ × ℂ`. -/
def swapFunctor : SwapObj ⥤ SwapObj where
  obj X := X
  map f := @_root_.Prod.swap ℂ ℂ f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `swapFunctor` exchanges the two factors. -/
theorem swapFunctor_map {X Y : SwapObj} (f : X ⟶ Y) :
    swapFunctor.map f = @_root_.Prod.swap ℂ ℂ f :=
  rfl

/-- `swapFunctor` is strict monoidal. -/
instance swapFunctor_monoidal : swapFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f _ => by
        simp only [swapObj_comp_def, Iso.refl_hom, swapObj_id_def,
          swapObj_whiskerRight_def, swapFunctor_map]
        ring
      μIso_hom_natural_right := fun _ f => by
        simp only [swapObj_comp_def, Iso.refl_hom, swapObj_id_def, swapObj_whiskerLeft_def,
          swapFunctor_map]
        ring
      associativity := fun _ _ _ => by
        simp only [swapObj_comp_def, Iso.refl_hom, swapObj_id_def, swapObj_whiskerLeft_def,
          swapObj_whiskerRight_def, swapObj_associator_hom, swapFunctor_map, Prod.swap_one]
      left_unitality := fun _ => by
        simp only [swapObj_comp_def, Iso.refl_hom, swapObj_id_def,
          swapObj_whiskerRight_def, swapObj_leftUnitor_hom, swapFunctor_map, Prod.swap_one]
        ring
      right_unitality := fun _ => by
        simp only [swapObj_comp_def, Iso.refl_hom, swapObj_id_def, swapObj_whiskerLeft_def,
          swapObj_rightUnitor_hom, swapFunctor_map, Prod.swap_one]
        ring }

/-- `swapFunctor` as a lax monoidal endofunctor. -/
def swapLax : LaxMonoidalFunctor SwapObj SwapObj := LaxMonoidalFunctor.of swapFunctor

/-- Identities of `SwapObj` are unitary. -/
theorem swapObj_isUnitary_id (X : SwapObj) : IsUnitary (𝟙 X) :=
  ⟨by rw [DaggerCategory.dagger_id, Category.id_comp],
    by rw [DaggerCategory.dagger_id, Category.id_comp]⟩

/-- The unit morphism of `swapLax` is the identity. -/
theorem swapLax_ε : Functor.LaxMonoidal.ε swapLax.toFunctor = 𝟙 (𝟙_ SwapObj) := rfl

/-- The tensor morphisms of `swapLax` are identities. -/
theorem swapLax_μ (X Y : SwapObj) : Functor.LaxMonoidal.μ swapLax.toFunctor X Y = 𝟙 _ := rfl

/-- `swapLax` is strong, `ℂ`-linear, braided and unitary. -/
theorem swapLax_prop :
    (LaxMonoidalFunctor.isStrong SwapObj ⊓ LaxMonoidalFunctor.isLinear ℂ SwapObj ⊓
      LaxMonoidalFunctor.isBraided SwapObj ⊓ LaxMonoidalFunctor.isUnitary SwapObj) swapLax := by
  refine ⟨⟨⟨⟨?_, fun X Y => ?_⟩, ⟨⟨fun {_ _ _ _} => rfl⟩, ⟨fun _ _ => rfl⟩⟩⟩, fun _ _ => ?_⟩,
    ⟨⟨fun _ => rfl⟩, ?_, fun X Y => ?_⟩⟩
  · rw [swapLax_ε]
    infer_instance
  · rw [swapLax_μ]
    infer_instance
  · rw [swapLax_μ, Category.id_comp, Category.comp_id]
    rfl
  · rw [swapLax_ε]
    exact swapObj_isUnitary_id _
  · rw [swapLax_μ]
    exact swapObj_isUnitary_id _

/-- `swapLax ∘ swapLax` is the identity functor, with identity components. -/
def swapLaxSquareIso : swapLax ⊗ swapLax ≅ 𝟙_ (LaxMonoidalFunctor SwapObj SwapObj) :=
  LaxMonoidalFunctor.isoOfComponents (fun _ => Iso.refl _)
    (fun _ => by
      rw [Iso.refl_hom, Category.comp_id, Category.id_comp]
      rfl)
    (by
      rw [Iso.refl_hom, Category.comp_id]
      change 𝟙 _ ≫ swapFunctor.map (𝟙 _) = 𝟙 _
      rw [Functor.map_id, Category.comp_id])
    (fun _ _ => by
      simp only [Iso.refl_hom, Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
      change 𝟙 _ ≫ swapFunctor.map (𝟙 _) = 𝟙 _
      rw [Functor.map_id, Category.comp_id])

/-- The class of `swapLax` among unitary braided tensor functors is its own inverse. -/
theorem swapLax_sq_skeleton :
    toSkeleton (⟨swapLax, swapLax_prop⟩ : (LaxMonoidalFunctor.isStrong SwapObj ⊓
      LaxMonoidalFunctor.isLinear ℂ SwapObj ⊓ LaxMonoidalFunctor.isBraided SwapObj ⊓
      LaxMonoidalFunctor.isUnitary SwapObj).FullSubcategory) *
      toSkeleton ⟨swapLax, swapLax_prop⟩ = 1 := by
  rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
  exact congr_toSkeleton_of_iso (ObjectProperty.isoMk _ swapLaxSquareIso)

/-- `swapLax` as a 1-morphism of `Aut(C)`: its class is its own inverse. -/
def swapAut : (LaxMonoidalFunctor.isUnitaryBraidedAutoequivalence SwapObj).FullSubcategory :=
  ⟨swapLax, swapLax_prop, ⟨⟨_, _, swapLax_sq_skeleton, swapLax_sq_skeleton⟩, rfl⟩⟩

/-- The class of `swapAut` is its own inverse. -/
theorem swapAut_sq_skeleton : toSkeleton swapAut * toSkeleton swapAut = 1 := by
  rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
  exact congr_toSkeleton_of_iso (ObjectProperty.isoMk _ swapLaxSquareIso)

/-- The class of `swapLax` in `Γ₁`. -/
def swapClass : SymmetryGammaOne SwapObj :=
  ⟨toSkeleton swapAut, toSkeleton swapAut, swapAut_sq_skeleton, swapAut_sq_skeleton⟩

/-- A unit `η` of `ℂ × ℂ` with `swap (1, 0) * η = η * (1, 0)` does not exist. -/
theorem swapObj_no_iso (η η' : ℂ × ℂ)
    (hn : _root_.Prod.swap ((1, 0) : ℂ × ℂ) * η = η * (1, 0)) (hi : η * η' = 1) : False := by
  have h1 := congrArg _root_.Prod.fst hn
  have h2 := congrArg _root_.Prod.fst hi
  simp only [Prod.swap_prod_mk, Prod.fst_mul, zero_mul, mul_one, Prod.fst_one] at h1 h2
  rw [← h1, zero_mul] at h2
  exact zero_ne_one h2

/-- The class of the swap is not the unit of `Γ₁`: no natural isomorphism joins the swap of
`ℂ × ℂ` to the identity. -/
theorem swapClass_ne_one : swapClass ≠ 1 := by
  intro h
  have e : swapAut ≅ 𝟙_ _ := Skeleton.isoOfEq (congrArg Units.val h)
  exact swapObj_no_iso _ _ (e.hom.hom.hom.naturality (X := SwapObj.mk) (Y := SwapObj.mk)
    ((1, 0) : ℂ × ℂ)) (congrArg (fun t => t.hom.hom.app SwapObj.mk) e.hom_inv_id)

/-- The translations `G = ℤ` acting on the swap model by the swap: nothing broken in dimension 0,
`ω₁` sends the generator to the class of the swap, `ω₂ = 0`, level 4 zero. -/
def swapBreaking : SymmetryBreakingData SwapObj (Multiplicative ℤ) :=
  { unbroken := ⊤
    sectorAction := zpowersHom _ swapClass
    fractionalization := 0
    topologicalAction := 0 }

/-- qt-con-four-level-classification-of-symmetry-breaking: the dimension-1 datum of
`swapBreaking` is not trivial. -/
theorem swapBreaking_sectorAction_ne_one : swapBreaking.sectorAction ≠ 1 := by
  intro h
  apply swapClass_ne_one
  have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ℤ))
  rw [MonoidHom.one_apply] at h1
  change zpowersHom _ swapClass (Multiplicative.ofAdd 1) = 1 at h1
  rwa [zpowersHom_apply, toAdd_ofAdd, zpow_one] at h1

end SwapModel

end CategoryTheory.FusionTheorySymmetryBreakingSanity
