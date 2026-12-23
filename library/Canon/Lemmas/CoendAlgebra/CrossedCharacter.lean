/-
Characters of the coend algebra of crossed sets and twisted regular modules.
-/
import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendAlgebra
import Canon.Lemmas.CoendAlgebra.Closed
import Canon.CategoryTheory.Monoidal.Module.InternalEnd
import Canon.TensorCat.BraidedModule
import Canon.Lemmas.CoendAlgebra.CrossedValues
import Canon.Lemmas.Pivotal.FullTwist
import Canon.Lemmas.TensorCat.BraidLineAction

/-!
# Characters of the coend algebra of crossed sets

The regular braided module category twisted by a monoidal automorphism of the identity functor,
and the characters of the coend algebra of the crossed sets of an abelian group: examples for
quantum moment maps, with the coend algebra of the crossed sets of `S₃` and the twist
`v ↦ v²` of the braided line.
-/

universe v u u'

open CategoryTheory MonoidalCategory MonoidalRightAction BraidedCategory

noncomputable section

namespace MomentMapModels

section Unit

variable (A : Type u) [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

omit [BraidedCategory A] in
theorem isLeftAdjoint_actionLeft_unit : (actionLeft A (𝟙_ A)).IsLeftAdjoint :=
  (((Adjunction.id (C := A)).ofNatIsoLeft
    (NatIso.ofComponents (fun a => (λ_ a).symm) fun f => leftUnitor_inv_naturality f :
      𝟭 A ≅ actionLeft A (𝟙_ A)))).isLeftAdjoint

attribute [local instance] isLeftAdjoint_actionLeft_unit

variable {A}

/-- The map into the internal endomorphisms of the unit object given by a map to the unit. -/
def unitLift {X : A} (g : X ⟶ 𝟙_ A) : X ⟶ (actionLeft A (𝟙_ A)).rightAdjoint.obj (𝟙_ A) :=
  (Adjunction.ofIsLeftAdjoint (actionLeft A (𝟙_ A))).homEquiv _ _ ((λ_ X).hom ≫ g)

omit [BraidedCategory A] in
theorem unitLift_ev {X : A} (g : X ⟶ 𝟙_ A) :
    𝟙_ A ⊴ᵣ unitLift g ≫ internalHomEv (𝟙_ A) (𝟙_ A) = (λ_ X).hom ≫ g := by
  have h := ((Adjunction.ofIsLeftAdjoint (actionLeft A (𝟙_ A))).homEquiv X (𝟙_ A)).symm_apply_apply
    ((λ_ X).hom ≫ g)
  simp only [Adjunction.homEquiv_counit] at h
  exact h

theorem comp_unitLift_ev {X Y : A} (f : Y ⟶ X) (g : X ⟶ 𝟙_ A) :
    𝟙_ A ⊴ᵣ (f ≫ unitLift g) ≫ internalHomEv (𝟙_ A) (𝟙_ A) = (λ_ Y).hom ≫ f ≫ g := by
  rw [actionHomRight_comp, Category.assoc, unitLift_ev]
  exact leftUnitor_naturality_assoc f g

omit [BraidedCategory A] in
/-- Maps into the internal endomorphisms of the unit agree if their adjuncts do. -/
theorem ext_ev {X : A} {f g : X ⟶ (actionLeft A (𝟙_ A)).rightAdjoint.obj (𝟙_ A)}
    (h : 𝟙_ A ⊴ᵣ f ≫ internalHomEv (𝟙_ A) (𝟙_ A) = 𝟙_ A ⊴ᵣ g ≫ internalHomEv (𝟙_ A) (𝟙_ A)) :
    f = g := by
  apply ((Adjunction.ofIsLeftAdjoint (actionLeft A (𝟙_ A))).homEquiv X (𝟙_ A)).symm.injective
  simp only [Adjunction.homEquiv_counit, internalHomEv] at h ⊢
  exact h

/-- The lift of a character of the coend algebra preserves the unit. -/
theorem one_unitLift (F : BraidedCategory.CoendAlgebra A) (g : F.X ⟶ 𝟙_ A) (h : F.one ≫ g = 𝟙 _) :
    F.one ≫ unitLift g = MonObj.one (X := (actionLeft A (𝟙_ A)).rightAdjoint.obj (𝟙_ A)) := by
  refine ext_ev ?_
  have h1 := ((Adjunction.ofIsLeftAdjoint (actionLeft A (𝟙_ A))).homEquiv
    (𝟙_ A) (𝟙_ A)).symm_apply_apply (ρᵣ (𝟙_ A)).hom
  simp only [Adjunction.homEquiv_counit] at h1
  rw [actionHomRight_comp, Category.assoc, unitLift_ev]
  refine Eq.trans ?_ h1.symm
  change 𝟙_ A ◁ F.one ≫ (λ_ F.X).hom ≫ g = (ρ_ (𝟙_ A)).hom
  rw [leftUnitor_naturality_assoc, h, Category.comp_id, unitors_equal]

/-- The lift of a character of the coend algebra preserves the product. -/
theorem mul_unitLift (F : BraidedCategory.CoendAlgebra A) (g : F.X ⟶ 𝟙_ A)
    (h : F.mul ≫ g = (g ⊗ₘ g) ≫ (λ_ (𝟙_ A)).hom) :
    F.mul ≫ unitLift g = (unitLift g ⊗ₘ unitLift g) ≫ MonObj.mul (X := (actionLeft A (𝟙_ A)).rightAdjoint.obj (𝟙_ A)) := by
  refine ext_ev ?_
  have h1 := ((Adjunction.ofIsLeftAdjoint (actionLeft A (𝟙_ A))).homEquiv
      ((actionLeft A (𝟙_ A)).rightAdjoint.obj (𝟙_ A) ⊗
        (actionLeft A (𝟙_ A)).rightAdjoint.obj (𝟙_ A)) (𝟙_ A)).symm_apply_apply
    ((αᵣ (𝟙_ A) _ _).hom ≫ internalHomEv (𝟙_ A) (𝟙_ A) ⊵ᵣ _ ≫ internalHomEv (𝟙_ A) (𝟙_ A))
  simp only [Adjunction.homEquiv_counit] at h1
  rw [actionHomRight_comp, Category.assoc, unitLift_ev, actionHomRight_comp, Category.assoc]
  refine Eq.trans ?_ (congrArg (fun q => 𝟙_ A ⊴ᵣ (unitLift g ⊗ₘ unitLift g) ≫ q) h1).symm
  have h2 := unitLift_ev g
  change 𝟙_ A ◁ unitLift g ≫ internalHomEv (A := A) (𝟙_ A) (𝟙_ A) = _ at h2
  change 𝟙_ A ◁ F.mul ≫ (λ_ F.X).hom ≫ g = 𝟙_ A ◁ (unitLift g ⊗ₘ unitLift g) ≫
    (α_ (𝟙_ A) _ _).inv ≫ internalHomEv (A := A) (𝟙_ A) (𝟙_ A) ▷ _ ≫
      internalHomEv (A := A) (𝟙_ A) (𝟙_ A)
  rw [leftUnitor_naturality_assoc, h, MonoidalCategory.tensorHom_def (unitLift g),
    whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, h2, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, h2, MonoidalCategory.tensorHom_def g]
  monoidal

variable (A) in
/-- The regular module category, with the inverse double braidings. -/
def regular : TensorCat.BraidedModuleCategory A A where
  aut m x := (β_ m x ≪≫ β_ x m).symm
  aut_naturality f g := by simp
  aut_action m x y := by simp
  aut_tensor m x y := by
    have key : Pivotal.monodromy m (x ⊗ y) ≫ m ◁ Pivotal.monodromy x y ≫ (α_ m x y).inv =
        (α_ m x y).inv ≫ Pivotal.monodromy (m ⊗ x) y ≫ Pivotal.monodromy m x ▷ y := by
      rw [← Pivotal.monodromy_tensor_assoc, Iso.inv_hom_id_assoc]
    have comm : Pivotal.monodromy m x ▷ y ≫ (β_ (m ⊗ x) y ≪≫ β_ y (m ⊗ x)).inv =
        (β_ (m ⊗ x) y ≪≫ β_ y (m ⊗ x)).inv ≫ Pivotal.monodromy m x ▷ y := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (Pivotal.monodromy_naturality_left (Pivotal.monodromy m x) y).symm
    refine Iso.inv_ext ?_
    calc (β_ m (x ⊗ y) ≪≫ β_ (x ⊗ y) m).hom ≫ m ⊴ᵣ (β_ x y).hom ≫ m ⊴ᵣ (β_ y x).hom ≫
            (αᵣ m x y).hom ≫ ((β_ (m ⊙ᵣ x) y ≪≫ β_ y (m ⊙ᵣ x)).symm).hom ≫
              ((β_ m x ≪≫ β_ x m).symm).hom ⊵ᵣ y ≫ (αᵣ m x y).inv
        = (Pivotal.monodromy m (x ⊗ y) ≫ m ◁ Pivotal.monodromy x y ≫ (α_ m x y).inv) ≫
            (β_ (m ⊗ x) y ≪≫ β_ y (m ⊗ x)).inv ≫ (β_ m x ≪≫ β_ x m).inv ▷ y ≫
              (α_ m x y).hom := by
          simp [Pivotal.monodromy]
      _ = 𝟙 _ := by
          rw [key]
          simp only [Category.assoc]
          rw [reassoc_of% comm]
          simp [Pivotal.monodromy]

variable (u : 𝟭 A ≅ 𝟭 A)
  (hu : ∀ x y : A, u.hom.app (x ⊗ y) = u.hom.app x ⊗ₘ u.hom.app y)

/-- A braided module category with its monodromy followed by a monoidal automorphism `u` of
the identity functor of `A`. -/
def twist {M : Type u'} [Category.{v} M] [MonoidalRightAction A M]
    (E : TensorCat.BraidedModuleCategory A M) : TensorCat.BraidedModuleCategory A M where
  aut m x := E.aut m x ≪≫ (actionLeft A m).mapIso (u.app x)
  aut_naturality {m m' x x'} f g := by
    have hn : g ≫ u.hom.app x' = u.hom.app x ≫ g := u.hom.naturality g
    change (f ⊙ᵣₘ g) ≫ (E.aut m' x').hom ≫ m' ⊴ᵣ u.hom.app x' =
      ((E.aut m x).hom ≫ m ⊴ᵣ u.hom.app x) ≫ (f ⊙ᵣₘ g)
    rw [reassoc_of% (E.aut_naturality f g), Category.assoc]
    simp only [actionHom_def, Category.assoc, ← actionHomRight_comp, hn]
    rw [actionHomRight_comp, ← action_exchange_assoc]
  aut_action m x y := by
    change (E.aut (m ⊙ᵣ x) y).hom ≫ (m ⊙ᵣ x) ⊴ᵣ u.hom.app y =
      (αᵣ m x y).inv ≫ m ⊴ᵣ (β_ y x).inv ≫ (αᵣ m y x).hom ≫
        ((E.aut m y).hom ≫ m ⊴ᵣ u.hom.app y) ⊵ᵣ x ≫
          (αᵣ m y x).inv ≫ m ⊴ᵣ (β_ x y).inv ≫ (αᵣ m x y).hom
    have hR : (m ⊴ᵣ u.hom.app y) ⊵ᵣ x ≫ (αᵣ m y x).inv =
        (αᵣ m y x).inv ≫ m ⊴ᵣ (u.hom.app y ▷ x) := by simp
    rw [E.aut_action, comp_actionHomLeft]
    simp only [Category.assoc, reassoc_of% hR, action_actionHomRight, Iso.hom_inv_id_assoc]
    rw [← actionHomRight_comp_assoc m (β_ x y).inv, ← actionHomRight_comp_assoc m (u.hom.app y ▷ x),
      show u.hom.app y ▷ x ≫ (β_ x y).inv = (β_ x y).inv ≫ x ◁ u.hom.app y by
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
        exact (BraidedCategory.braiding_naturality_right x (u.hom.app y)).symm]
    rfl
  aut_tensor m x y := by
    change (E.aut m (x ⊗ y)).hom ≫ m ⊴ᵣ u.hom.app (x ⊗ y) =
      m ⊴ᵣ (β_ x y).hom ≫ m ⊴ᵣ (β_ y x).hom ≫ (αᵣ m x y).hom ≫
        ((E.aut (m ⊙ᵣ x) y).hom ≫ (m ⊙ᵣ x) ⊴ᵣ u.hom.app y) ≫
          ((E.aut m x).hom ≫ m ⊴ᵣ u.hom.app x) ⊵ᵣ y ≫ (αᵣ m x y).inv
    rw [E.aut_tensor, hu, tensorHom_def', comp_actionHomLeft]
    simp only [Category.assoc, actionHomRight_comp, Functor.id_obj]
    rw [action_exchange_assoc]
    simp

include hu in
theorem twist_regular_aut_unit_inv (x : A) :
    ((twist u hu (regular A)).aut (𝟙_ A) x).inv = 𝟙_ A ◁ u.inv.app x := by
  change 𝟙_ A ◁ u.inv.app x ≫ (β_ (𝟙_ A) x).hom ≫ (β_ x (𝟙_ A)).hom = _
  simp

end Unit

section Crossed

open CrossedRel

/-- The coend algebra of the crossed sets. -/
def crossedCoend (G : Type) [Group G] : CoendAlgebra (CrossedRel G) where
  X := coend G
  ι V _ := coendι V
  universal _ g hg := ⟨coendDesc g hg, fun V _ => coendι_coendDesc g hg V,
    fun h' hh => coendDesc_unique g hg h' hh⟩
  dinatural V W _ _ f := coendι_dinatural V W f
  mul := coendMul
  tensor_ext h := tensor_ext_of_universal (fun V _ => coendι V)
    (fun _ g hg => ⟨coendDesc g hg, fun V _ => coendι_coendDesc g hg V,
      fun h' hh => coendDesc_unique g hg h' hh⟩) (fun V W _ _ f => coendι_dinatural V W f) h
  mul_ι V W _ _ := coendι_mul V W
  one := coendOne
  one_eq := coendOne_eq
  one_mul := coendOne_mul
  mul_one := coendMul_one
  mul_assoc := coendMul_assoc

variable {G : Type} [CommGroup G]

attribute [local instance] isLeftAdjoint_actionLeft_unit

/-- The action of an element of an abelian group on crossed sets. -/
def translate (z : G) : 𝟭 (CrossedRel G) ≅ 𝟭 (CrossedRel G) :=
  NatIso.ofComponents
    (fun X => isoOfEquiv (MulAction.toPerm z)
      (fun g x => by
        simp only [MulAction.toPerm_apply, smul_smul, mul_comm])
      fun x => by simp [X.deg_smul, mul_comm z])
    fun {X Y} f => hom_ext fun x y => by
      constructor
      · rintro ⟨y', h, rfl⟩
        exact ⟨z • x, rfl, smul_rel f z h⟩
      · rintro ⟨_, rfl, h⟩
        exact ⟨z⁻¹ • y, (rel_smul_left f z).1 h, smul_inv_smul z y⟩

theorem translate_tensor (z : G) (X Y : CrossedRel G) :
    (translate z).hom.app (X ⊗ Y) = (translate z).hom.app X ⊗ₘ (translate z).hom.app Y :=
  hom_ext fun _ _ => Prod.ext_iff

/-- The character of the coend algebra of crossed sets that picks the pairs moved by `z`. -/
def character (z : G) : coend G ⟶ 𝟙_ (CrossedRel G) :=
  (⟨fun p _ => p.move = z, fun {p _} _ => by
      change p.base⁻¹ * p.move * p.base * p.move⁻¹ = 1
      rw [mul_right_comm p.base⁻¹, inv_mul_cancel, _root_.one_mul, mul_inv_cancel],
    fun g {p _} h => by
      change g * p.move * g⁻¹ = z
      rw [mul_comm g, h, mul_inv_cancel_right]⟩ : Hom (coend G) (𝟙_ (CrossedRel G)))

theorem one_character (z : G) : coendOne ≫ character z = 𝟙 _ :=
  hom_ext fun _ _ => ⟨fun _ => rfl, fun _ => ⟨⟨1, z⟩, rfl, rfl⟩⟩

theorem twist_eq_one (p : CoendPt G) : p.twist = 1 := by
  change p.base⁻¹ * p.move * p.base * p.move⁻¹ = 1
  rw [mul_right_comm p.base⁻¹, inv_mul_cancel, _root_.one_mul, mul_inv_cancel]

theorem mul_character (z : G) :
    coendMul ≫ character z = (character z ⊗ₘ character z) ≫ (λ_ (𝟙_ _)).hom := by
  refine hom_ext fun p m => ⟨?_, ?_⟩
  · rintro ⟨q, ⟨h, rfl⟩, hq⟩
    refine ⟨(PUnit.unit, PUnit.unit), ⟨hq, ?_⟩, rfl⟩
    change p.2.move = z
    rw [h, twist_eq_one, _root_.mul_one]
    exact hq
  · rintro ⟨q, ⟨h₁, h₂⟩, -⟩
    refine ⟨_, ⟨?_, rfl⟩, h₁⟩
    rw [twist_eq_one, _root_.mul_one]
    exact (Eq.trans h₂ (Eq.symm h₁) :)

theorem ι_character (z : G) (V : CrossedRel G) [HasRightDual V] :
    coendι V ≫ character z = (Vᘁ : CrossedRel G) ◁ (translate z).inv.app V ≫ ε_ V Vᘁ := by
  refine hom_ext fun p m => ⟨?_, ?_⟩
  · rintro ⟨q, ⟨v, hv, -, hm⟩, hq⟩
    obtain rfl : q.move = z := hq
    exact ⟨(p.1, v), ⟨rfl, by
      change (MulAction.toPerm q.move).symm p.2 = v
      rw [hm]
      exact inv_smul_smul _ _⟩, hv⟩
  · rintro ⟨⟨d, v⟩, ⟨hd, hv⟩, h⟩
    obtain rfl : p.1 = d := hd
    refine ⟨⟨V.deg v, z⟩, ⟨v, h, rfl, ?_⟩, rfl⟩
    change p.2 = z • v
    rw [← (show (MulAction.toPerm z).symm p.2 = v from hv)]
    exact (smul_inv_smul _ _).symm

end Crossed

open CrossedRel in
/-- The coend algebra of the crossed sets of `S₃` as an algebra. -/
def permCoend : Mon (CrossedRel (Equiv.Perm (Fin 3))) where
  X := coend (Equiv.Perm (Fin 3))
  mon :=
    { one := coendOne
      mul := coendMul
      one_mul := coendOne_mul
      mul_one := coendMul_one
      mul_assoc := coendMul_assoc }

open CategoryTheory.EnrichedSanity BraidLine in
/-- The automorphisms of the objects of the braided line labelled by the squares. -/
def squareTwist : 𝟭 BraidLine ≅ 𝟭 BraidLine :=
  NatIso.ofComponents (fun a => autOfLabel a (a.val * a.val)) fun {a b} f => BraidLine.hom_ext (by
    change lab (f ≫ (autOfLabel b _).hom) = lab ((autOfLabel a _).hom ≫ f)
    rw [lab_comp, lab_comp]
    split_ifs with h
    · obtain rfl : b = a := BraidLine.ext h.symm
      simp only [lab_autOfLabel_hom, add_comm]
    · rfl)

end MomentMapModels

end
