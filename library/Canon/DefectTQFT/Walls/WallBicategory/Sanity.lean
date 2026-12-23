/-
Tests for the bicategory of domain-wall labels.
-/
import Canon.DefectTQFT.Walls.WallBicategory
import Canon.Lemmas.DefectTQFT.AlgebraOver.Central
import Canon.Lemmas.DefectTQFT.BimodStructure
import Canon.Lemmas.DefectTQFT.Walls.CharacterLabels
import Canon.Lemmas.DefectTQFT.Walls.LabelConstructions
import Canon.Lemmas.DefectTQFT.Walls.ToricLabels
import Canon.Lemmas.TensorCat.DomainWallModels
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.SurfaceDefects.AlgebraOver.Sanity
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Tests for the bicategory of domain-wall labels

* The identity line of a label is its algebra, lines compose by the tensor product over the
  algebra between them, with the whiskerings, unitors and associators of that quotient, and every
  morphism of bimodules is a morphism of lines, none twice.
* An equivalence of labels is given by inverse bimodules over the pair, so equal actions are
  needed.
* A commutative Δ-separable symmetric algebra labels a wall between two copies of itself.
* In a ribbon category the opposite of a label labels the wall with the phases exchanged, and
  `A ⊗ B` with `A` over `B` labels a wall from `A` to `B`.  In the toric code the charge and flux
  algebras do not centralize each other, and there `A ⊗ B` with the other crossing labels no
  such wall.
* The two coordinates of the rational pairs label two walls, both to the trivial phase, that are
  not isomorphic: the field is no line between them and every line between them is zero.
* The field labels four walls between two phases of the pairs, through a coordinate on each side,
  and is a line between two of them only if both coordinates agree.
* The zero algebra is a label; the field with counit doubled, which is not Δ-separable, and the
  matrices with a twisted trace, which are not symmetric, label no wall.
-/

namespace DefectTQFT.WallBicategorySanity

open CategoryTheory MonoidalCategory Limits MonObj ComonObj TensorCat AlgebraOverModels
  AlgebraOverSanity DomainWallModels

universe v u

section General

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E] [PivotalCategoryB E] {A B : E} [MonObj A] [MonObj B]
  [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {F G H : WallLabel A B}

/-- The identity line is the algebra acting on itself by multiplication. -/
theorem id_values (F : WallLabel A B) :
    (𝟙 F : F ⟶ F).obj.X = F.algebra.obj ∧ (𝟙 F : F ⟶ F).obj.actLeft = μ[F.algebra.obj] ∧
      (𝟙 F : F ⟶ F).obj.actRight = μ[F.algebra.obj] :=
  ⟨rfl, rfl, rfl⟩

/-- A composite of lines is their tensor product over the algebra between. -/
theorem comp_isTensorOver (M : F ⟶ G) (N : G ⟶ H) :
    (BimodStructure.of M.obj).IsTensorOver (BimodStructure.of N.obj)
      (BimodStructure.of (M ≫ N).obj) (Bimod.tensorπ M.obj N.obj) :=
  BimodStructure.isTensorOver M.obj N.obj

/-- Lines are bimodules over the pair. -/
theorem line_isBimoduleOver (M : F ⟶ G) :
    F.algebra.IsBimoduleOver G.algebra (BimodStructure.of M.obj) :=
  M.property

/-- Every morphism of bimodules is a morphism of lines, none twice. -/
theorem all_morphisms (M N : F ⟶ G) : Function.Bijective fun f : M ⟶ N => f.hom :=
  ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩

/-- The unit laws are the actions. -/
theorem unitor_values (M : F ⟶ G) :
    Bimod.tensorπ (Bimod.regular F.mon) M.obj ≫ (Bicategory.leftUnitor M).hom.hom.hom =
        M.obj.actLeft ∧
      Bimod.tensorπ M.obj (Bimod.regular G.mon) ≫ (Bicategory.rightUnitor M).hom.hom.hom =
        M.obj.actRight :=
  ⟨Bimod.tensorπ_leftUnitor_hom M.obj, Bimod.tensorπ_rightUnitor_hom M.obj⟩

/-- Whiskering a morphism of lines is tensoring with it. -/
theorem whisker_values {M M' : F ⟶ G} {N N' : G ⟶ H} (f : M ⟶ M') (g : N ⟶ N') :
    Bimod.tensorπ M.obj N.obj ≫ (Bicategory.whiskerLeft M g).hom.hom =
        M.obj.X ◁ g.hom.hom ≫ Bimod.tensorπ M.obj N'.obj ∧
      Bimod.tensorπ M.obj N.obj ≫ (Bicategory.whiskerRight f N).hom.hom =
        f.hom.hom ▷ N.obj.X ≫ Bimod.tensorπ M'.obj N.obj :=
  ⟨Bimod.tensorπ_whiskerLeft_hom M.obj g.hom, Bimod.tensorπ_whiskerRight_hom f.hom N.obj⟩

/-- The associator of three lines is the one of their underlying objects. -/
theorem associator_values {K : WallLabel A B} (M : F ⟶ G) (N : G ⟶ H) (L : H ⟶ K) :
    Bimod.tensorπ M.obj N.obj ▷ L.obj.X ≫ Bimod.tensorπ (M ≫ N).obj L.obj ≫
        (Bicategory.associator M N L).hom.hom.hom =
      (α_ M.obj.X N.obj.X L.obj.X).hom ≫ M.obj.X ◁ Bimod.tensorπ N.obj L.obj ≫
        Bimod.tensorπ M.obj (N ≫ L).obj :=
  Bimod.tensorπ_tensorπ_associator_hom M.obj N.obj L.obj

/-- An equivalence of labels is given by bimodules over the pair that are inverse to each other
over the two algebras. -/
theorem equivalence_inverse_bimodules (e : Bicategory.Equivalence F G) :
    ∃ (X Y : E) (P : BimoduleStructure F.algebra.obj G.algebra.obj X)
      (Q : BimoduleStructure G.algebra.obj F.algebra.obj Y),
      F.algebra.IsBimoduleOver G.algebra P ∧ G.algebra.IsBimoduleOver F.algebra Q ∧
        (∃ π : X ⊗ Y ⟶ F.algebra.obj,
          P.IsTensorOver Q (BimoduleStructure.self F.algebra.obj) π) ∧
        ∃ π : Y ⊗ X ⟶ G.algebra.obj,
          Q.IsTensorOver P (BimoduleStructure.self G.algebra.obj) π :=
  ⟨_, _, BimodStructure.of e.hom.obj, BimodStructure.of e.inv.obj, e.hom.property, e.inv.property,
    ⟨_, BimodStructure.isTensorOver_self _ _ ((ObjectProperty.ι _).mapIso e.unit.symm)⟩,
    ⟨_, BimodStructure.isTensorOver_self _ _ ((ObjectProperty.ι _).mapIso e.counit)⟩⟩

omit [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- A commutative Δ-separable symmetric algebra labels the trivial wall of its phase. -/
theorem exists_self_label (A : E) [FrobeniusObj A] [IsCommMonObj A]
    (hA : IsDeltaSeparableSymmetric A) : ∃ F : WallLabel A A, F.algebra = selfOver A :=
  ⟨⟨selfOver A, hA⟩, rfl⟩

end General

section Ribbon

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E] {θ : 𝟭 E ≅ 𝟭 E}

/-- The opposite of a label labels the wall with the two phases exchanged: `F ↦ F^op` sends
labels over `(A, B)` to labels over `(B, A)`. -/
theorem exists_opposite_label (hθ : IsRibbon θ) {A B : E} [MonObj A] [MonObj B] [IsCommMonObj A]
    [IsCommMonObj B] :
    letI := twistPivotal θ hθ.1
    ∀ F : WallLabel A B, ∃ G : WallLabel B A, G.algebra = Walls.oppositeOver F.algebra := by
  let _ := twistPivotal θ hθ.1
  intro F
  exact ⟨⟨Walls.oppositeOver F.algebra,
    Walls.isDeltaSeparableSymmetric_opposite hθ F.algebra.obj F.isDeltaSeparableSymmetric⟩, rfl⟩

/-- The product `A ⊗ B` with `A` over `B`, multiplied from outside, labels a wall from `A` to
`B`. -/
theorem exists_pair_label (hθ : IsRibbon θ) (A B : E) [FrobeniusObj A] [FrobeniusObj B]
    [IsCommMonObj A] [IsCommMonObj B]
    (hA : letI := twistPivotal θ hθ.1; IsDeltaSeparableSymmetric A)
    (hB : letI := twistPivotal θ hθ.1; IsDeltaSeparableSymmetric B) :
    letI := twistPivotal θ hθ.1
    ∃ (F : WallLabel A B) (_ : F.algebra.obj = A ⊗ B),
      HEq F.algebra.frobenius (pairFrobenius A B) ∧
        HEq F.algebra.bimodule.actLeft ((α_ A A B).inv ≫ μ[A] ▷ B) ∧
        HEq F.algebra.bimodule.actRight ((α_ A B B).hom ≫ A ◁ μ[B]) := by
  let _ := twistPivotal θ hθ.1
  obtain ⟨⟨X, P, h₁, h₂, h₃, h₄⟩, h, hF, hl, hr⟩ := exists_tensor A B
  subst h
  cases eq_of_heq hF
  exact ⟨⟨@FrobeniusAlgebraOver.mk _ _ _ _ A B _ _ _ (pairFrobenius A B) P h₁ h₂ h₃ h₄,
    Walls.isDeltaSeparableSymmetric_pair hθ A B hA hB⟩, rfl, HEq.rfl, hl, hr⟩

end Ribbon

section Toric

open groupCohomology Walls

/-- The pivotal structure of the twist of the toric code. -/
noncomputable local instance : PivotalCategoryB ToricVec :=
  twistPivotal (VecG.twist (VecG.toricCocycle ℂ)) (VecG.isTwist_twist (VecG.toricCocycle ℂ))

/-- In the toric code, which is not symmetric, some `A` and `B` that do not centralize each other
have `A ⊗ B` with `A` over `B` as a label from `A` to `B`, and its opposite as one from `B` to
`A`; with the other crossing `A ⊗ B` is no label from `A` to `B`. -/
theorem toric_labels :
    ∃ (A B : ToricVec) (_ : FrobeniusObj A) (_ : FrobeniusObj B) (_ : IsCommMonObj A)
      (_ : IsCommMonObj B),
      (β_ A B).hom ≫ (β_ B A).hom ≠ 𝟙 (A ⊗ B) ∧
      (∃ (F : WallLabel A B) (_ : F.algebra.obj = A ⊗ B),
        HEq F.algebra.frobenius (pairFrobenius A B) ∧
          HEq F.algebra.bimodule.actLeft ((α_ A A B).inv ≫ μ[A] ▷ B) ∧
          ∃ G : WallLabel B A, G.algebra = oppositeOver F.algebra) ∧
      ¬ ∃ (F : WallLabel A B) (_ : F.algebra.obj = A ⊗ B),
        HEq F.algebra.frobenius (tensorFrobenius A B) ∧
          HEq F.algebra.bimodule.actLeft ((α_ A A B).inv ≫ μ[A] ▷ B) := by
  have hθ : IsRibbon (VecG.twist (VecG.toricCocycle ℂ)) := VecG.isRibbon_twist _
  obtain ⟨A, B, fA, fB, cA, cB, ⟨hA, hB⟩, hne⟩ := exists_charge_flux
  obtain ⟨F, h, hF, hl, -⟩ := exists_pair_label hθ A B hA hB
  obtain ⟨G, hG⟩ := exists_opposite_label hθ F
  refine ⟨A, B, fA, fB, cA, cB, hne, ⟨F, h, hF, hl, G, hG⟩, ?_⟩
  rintro ⟨F', h', hF', hl'⟩
  exact hne (double_braiding_of_other_tensor_over A B ⟨F'.algebra, h', hF', hl'⟩)

end Toric

section UnitLine

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- If the unit is a line between the lines of two characters, the characters are equal. -/
theorem eq_of_unit_line {A : C} (f g : A ⟶ 𝟙_ C) (l : 𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C)
    (r : 𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C) (hl : 𝟙 (𝟙_ C) ▷ 𝟙_ C ≫ l = (λ_ (𝟙_ C)).hom)
    (hr : 𝟙_ C ◁ 𝟙 (𝟙_ C) ≫ r = (ρ_ (𝟙_ C)).hom)
    (h : ((ρ_ A).inv ≫ A ◁ 𝟙 (𝟙_ C) ≫ f ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ▷ 𝟙_ C ≫ l =
      (β_ A (𝟙_ C)).hom ≫
        𝟙_ C ◁ ((ρ_ A).inv ≫ A ◁ 𝟙 (𝟙_ C) ≫ g ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ≫ r) : f = g := by
  simp only [id_whiskerRight, Category.id_comp] at hl
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at hr
  subst hl hr
  simpa [unitors_equal, unitors_inv_equal, braiding_tensorUnit_right] using h

attribute [local instance] FrobeniusObj.instTensorUnit

variable [RightRigidCategory C] [PivotalCategoryB C] {A B : C} [MonObj A] [MonObj B]

/-- If the unit is a Δ-separable symmetric algebra, it labels a wall through any two characters. -/
theorem exists_unit_label (h : IsDeltaSeparableSymmetric (𝟙_ C)) (f : A ⟶ 𝟙_ C) (g : B ⟶ 𝟙_ C)
    [IsMonHom f] [IsMonHom g] :
    ∃ (F : WallLabel A B) (h₁ : _) (h₂ : _) (h₃ : _) (h₄ : _),
      F.algebra = .mk (𝟙_ C) (centralBimodule f g) h₁ h₂ h₃ h₄ :=
  ⟨⟨.mk (𝟙_ C) (centralBimodule f g) (centralLeft_mul f)
      (centralLeft_mul_braiding f (by simp [MonObj.mul_def, unitors_equal, unitors_inv_equal]))
      (centralRight_mul g)
      (centralRight_mul_braiding g (by simp [MonObj.mul_def, unitors_equal, unitors_inv_equal])),
    h⟩, _, _, _, _, rfl⟩

/-- Let two walls be labelled by the unit through two characters each.  The unit is a line between
them exactly when the characters agree on both sides. -/
theorem unit_line_iff [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {F G : WallLabel A B}
    {f f' : A ⟶ 𝟙_ C} {g g' : B ⟶ 𝟙_ C} [IsMonHom f] [IsMonHom f'] [IsMonHom g] [IsMonHom g']
    (hF : ∃ h₁ h₂ h₃ h₄, F.algebra = .mk (𝟙_ C) (centralBimodule f g) h₁ h₂ h₃ h₄)
    (hG : ∃ h₁ h₂ h₃ h₄, G.algebra = .mk (𝟙_ C) (centralBimodule f' g') h₁ h₂ h₃ h₄) :
    (∃ P : F ⟶ G, P.obj.X = 𝟙_ C) ↔ f = f' ∧ g = g' := by
  obtain ⟨_, _⟩ := F
  obtain ⟨_, _⟩ := G
  obtain ⟨_, _, _, _, h⟩ := hF
  cases h
  obtain ⟨_, _, _, _, h⟩ := hG
  cases h
  constructor
  · rintro ⟨⟨⟨X, l, hl, _, r, hr, _, _⟩, hP⟩, h⟩
    cases h
    have hl' : l = (λ_ (𝟙_ C)).hom :=
      (Category.id_comp l).symm.trans ((congrArg (· ≫ l) (id_whiskerRight _ _).symm).trans hl)
    have hr' : r = (ρ_ (𝟙_ C)).hom :=
      (Category.id_comp r).symm.trans
        ((congrArg (· ≫ r) (MonoidalCategory.whiskerLeft_id _ _).symm).trans hr)
    subst hl' hr'
    have hP' : ((ρ_ A).inv ≫ A ◁ η[𝟙_ C] ≫ f ▷ 𝟙_ C ≫ μ[𝟙_ C]) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom =
          (β_ A (𝟙_ C)).hom ≫ 𝟙_ C ◁ ((ρ_ A).inv ≫ A ◁ η[𝟙_ C] ≫ f' ▷ 𝟙_ C ≫ μ[𝟙_ C]) ≫
            (ρ_ (𝟙_ C)).hom ∧
        𝟙_ C ◁ ((λ_ B).inv ≫ η[𝟙_ C] ▷ B ≫ 𝟙_ C ◁ g' ≫ μ[𝟙_ C]) ≫ (ρ_ (𝟙_ C)).hom =
          (β_ (𝟙_ C) B).hom ≫ ((λ_ B).inv ≫ η[𝟙_ C] ▷ B ≫ 𝟙_ C ◁ g ≫ μ[𝟙_ C]) ▷ 𝟙_ C ≫
            (λ_ (𝟙_ C)).hom := hP
    rw [centralLeft_one, centralLeft_one, centralRight_one, centralRight_one] at hP'
    simpa [unitors_equal, unitors_inv_equal, eq_comm] using hP'
  · rintro ⟨rfl, rfl⟩
    exact ⟨𝟙 _, rfl⟩

end UnitLine

section Pairs

attribute [local instance] pairsMon

/-- The pivotal structure of the rational vector spaces. -/
noncomputable local instance : PivotalCategoryB (FGModuleCat.{0} ℚ) := vecTwistPivotal

/-- The unit through a character of the pairs labels a wall. -/
theorem exists_coordinate_label (i : Fin 2) :
    ∃ F : WallLabel pairsObj (𝟙_ (FGModuleCat.{0} ℚ)),
      F.algebra = CharacterLabels.over (coordinate i) := by
  exact ⟨⟨CharacterLabels.over (coordinate i),
    CharacterLabels.isDeltaSeparableSymmetric_over _⟩, rfl⟩

/-- Tensoring on the right with a space preserves colimits. -/
local instance preservesColimits_tensorRight (X : FGModuleCat.{0} ℚ) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  (tensorRightAdjunction X (Xᘁ)).leftAdjoint_preservesColimits

/-- Tensoring on the left with a space preserves colimits. -/
local instance preservesColimits_tensorLeft (X : FGModuleCat.{0} ℚ) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X).symm

variable {F G : WallLabel pairsObj (𝟙_ (FGModuleCat.{0} ℚ))}

/-- The two coordinates give walls that are not isomorphic. -/
theorem coordinates_not_equivalent (hF : F.algebra = CharacterLabels.over (coordinate 0))
    (hG : G.algebra = CharacterLabels.over (coordinate 1)) : IsEmpty (Bicategory.Equivalence F G) :=
  ⟨fun e => by
    have h := equivalence_inverse_bimodules e
    obtain ⟨_, _⟩ := F
    obtain ⟨_, _⟩ := G
    cases hF
    cases hG
    obtain ⟨X, Y, P, Q, hP, -, ⟨π, hπ⟩, -⟩ := h
    exact coordinate_ne (eq_of_inverse_bimodules (coordinate 0) (coordinate 1) P Q hP π hπ)⟩

/-- So there are two labels between the phase of the pairs and the trivial one that are not
isomorphic in the bicategory. -/
theorem exists_two_walls :
    ∃ F G : WallLabel pairsObj (𝟙_ (FGModuleCat.{0} ℚ)),
      IsEmpty (Bicategory.Equivalence F G) := by
  obtain ⟨F, hF⟩ := exists_coordinate_label 0
  obtain ⟨G, hG⟩ := exists_coordinate_label 1
  exact ⟨F, G, coordinates_not_equivalent hF hG⟩

/-- The field is no line between the two coordinates. -/
theorem field_not_line (hF : F.algebra = CharacterLabels.over (coordinate 0))
    (hG : G.algebra = CharacterLabels.over (coordinate 1)) (P : Bimod F.mon G.mon)
    (hP : P.X = 𝟙_ (FGModuleCat.{0} ℚ)) : ¬ WallLabel.isBimoduleOver F G P := by
  obtain ⟨_, _⟩ := F
  obtain ⟨_, _⟩ := G
  cases hF
  cases hG
  obtain ⟨X, l, hl1, _, r, hr1, _, _⟩ := P
  cases hP
  intro h
  exact coordinate_ne (eq_of_unit_line _ _ l r hl1 hr1 h.1)

section

attribute [local instance] FrobeniusObj.instTensorUnit

/-- The field labels a wall between two phases of the pairs, through a coordinate on each side. -/
theorem exists_field_label (i j : Fin 2) :
    ∃ (F : WallLabel pairsObj pairsObj) (h₁ : _) (h₂ : _) (h₃ : _) (h₄ : _), F.algebra =
      .mk (𝟙_ _) (centralBimodule (coordinate i) (coordinate j)) h₁ h₂ h₃ h₄ :=
  exists_unit_label (CharacterLabels.isDeltaSeparableSymmetric_over (coordinate i)) _ _

/-- The field is a line between two of these walls exactly when the coordinates agree on both
sides. -/
theorem field_line_iff {F G : WallLabel pairsObj pairsObj} {i j k l : Fin 2}
    (hF : ∃ h₁ h₂ h₃ h₄, F.algebra =
      .mk (𝟙_ _) (centralBimodule (coordinate i) (coordinate j)) h₁ h₂ h₃ h₄)
    (hG : ∃ h₁ h₂ h₃ h₄, G.algebra =
      .mk (𝟙_ _) (centralBimodule (coordinate k) (coordinate l)) h₁ h₂ h₃ h₄) :
    (∃ P : F ⟶ G, P.obj.X = 𝟙_ (FGModuleCat.{0} ℚ)) ↔ i = k ∧ j = l := by
  have hc : Function.Injective coordinate := by
    simp [Function.Injective, Fin.forall_fin_two, coordinate_ne, coordinate_ne.symm]
  rw [unit_line_iff hF hG, hc.eq_iff, hc.eq_iff]

end

/-- The zero algebra is a label between any two phases. -/
theorem exists_zero_label {A B : FGModuleCat.{0} ℚ} [MonObj A] [MonObj B] :
    ∃ F : WallLabel A B, IsZero F.algebra.obj := by
  have hz := isZero_zeroSpace
  let _ := FGModuleCat.weightedFrobenius ℚ fun _ : Fin 0 => (1 : ℚˣ)
  let U : FrobeniusAlgebraOver A B :=
    { obj := zeroSpace
      frobenius := inferInstance
      bimodule :=
        { actLeft := 0
          actRight := 0
          one_actLeft := hz.eq_of_tgt _ _
          mul_actLeft := hz.eq_of_tgt _ _
          actRight_one := hz.eq_of_tgt _ _
          actRight_mul := hz.eq_of_tgt _ _
          actLeft_actRight := hz.eq_of_tgt _ _ }
      actLeft_mul := hz.eq_of_tgt _ _
      actLeft_mul_braiding := hz.eq_of_tgt _ _
      actRight_mul := hz.eq_of_tgt _ _
      actRight_mul_braiding := hz.eq_of_tgt _ _ }
  exact ⟨⟨U, ⟨hz.eq_of_src _ _, hz.eq_of_src _ _⟩⟩, hz⟩

/-- The field with counit doubled labels no wall. -/
theorem doubled_not_label {A B : FGModuleCat.{0} ℚ} [MonObj A] [MonObj B] :
    ¬ ∃ F : WallLabel A B, F.algebra.obj = FGModuleCat.of ℚ (Fin 1 → ℚ) ∧
      HEq F.algebra.frobenius (line (Units.mk0 2 (by norm_num))) := by
  rintro ⟨⟨⟨X, _, _, _, _, _⟩, h⟩, rfl, hF⟩
  subst hF
  let _ := line (Units.mk0 (2 : ℚ) (by norm_num))
  exact line_two_not_comul_mul h.comul_mul

/-- The matrices with a trace twisted by a diagonal matrix, which are Δ-separable and not
symmetric, label no wall. -/
theorem twistedMatrices_not_label {A B : FGModuleCat.{0} ℚ} [MonObj A] [MonObj B] :
    ¬ ∃ F : WallLabel A B, F.algebra.obj = FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ) ∧
      HEq F.algebra.frobenius SymmetricFrobeniusModels.twistedMatrices := by
  rintro ⟨⟨⟨X, _, _, _, _, _⟩, h⟩, rfl, hF⟩
  subst hF
  let _ := SymmetricFrobeniusModels.twistedMatrices
  exact SymmetricFrobeniusModels.twistedMatrices_not_symmetric
    ((CharacterLabels.isDeltaSeparableSymmetric_iff isRibbon_refl_of_symmetric _).1 h).2

end Pairs

end DefectTQFT.WallBicategorySanity
