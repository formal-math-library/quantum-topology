/-
The two identity 2-cells on morphisms.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalMaps
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.ExpandedTwist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.RightExpandedTwist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Twisting

/-!
# The left and right identity sectors on morphisms

An identity sector of a defect is the standard space of the defect, read through the isomorphism
of a collapse of the gap. The collapse isomorphisms are natural, so for identifications chosen once
for all defects an isomorphism of defects induces exactly one morphism of identity sectors, by the
canonical unitary. So both identity 2-cells are functors from defects to sectors, whose upper
defect is the composite with an identity and whose lower defect is the defect itself, and both
have inverse families, being families of twisted standard spaces.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.leftPairFunctor`,
  `FieldTheoryResults.ConformalNets.Operations.rightPairFunctor`: composition with identity defects.
* `FieldTheoryResults.ConformalNets.Operations.IsLeftTwist`,
  `FieldTheoryResults.ConformalNets.Operations.IsRightTwist`: identifications for one collapse.
* `FieldTheoryResults.ConformalNets.Operations.leftTwisting`,
  `FieldTheoryResults.ConformalNets.Operations.rightTwisting`: the two families of twisted standard spaces.
* `FieldTheoryResults.ConformalNets.Operations.leftUnitFunctor`,
  `FieldTheoryResults.ConformalNets.Operations.rightUnitFunctor`: the two identity 2-cells.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.exists_isLeftTwist`,
  `FieldTheoryResults.ConformalNets.Operations.exists_isRightTwist`: every collapse has identifications.
* `FieldTheoryResults.ConformalNets.Operations.leftUnitFunctor_upper`,
  `FieldTheoryResults.ConformalNets.Operations.leftUnitFunctor_lower`,
  `FieldTheoryResults.ConformalNets.Operations.rightUnitFunctor_upper`,
  `FieldTheoryResults.ConformalNets.Operations.rightUnitFunctor_lower`: their two defects.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard)

/-- A morphism between the same objects commutes with their equalities. -/
theorem comp_eqToHom_refl {A B : FiniteNet} (φ : A ⟶ B) :
    φ ≫ eqToHom rfl = eqToHom rfl ≫ φ := by
  simp

namespace Operations

variable (O : Operations) {X Y : DefectObj}

/-- The composite of a defect with the identity of its white net, as a functor. -/
def leftPairFunctor : DefectObj ⥤ DefectObj where
  obj X := O.compObj (identityFunctor.obj X.src) X rfl
  map {X Y} f := O.compMap (X := identityFunctor.obj X.src) (X' := identityFunctor.obj Y.src)
    rfl rfl (identityFunctor.map f.src) f (comp_eqToHom_refl _)
  map_id X := O.compMap_id (X := identityFunctor.obj X.src) (Y := X) rfl _
  map_comp {X Y Z} f g := O.compMap_comp (X := identityFunctor.obj X.src)
    (X' := identityFunctor.obj Y.src) (X'' := identityFunctor.obj Z.src) rfl rfl rfl
    (identityFunctor.map f.src) f (identityFunctor.map g.src) g _ _ _

/-- The composite of a defect with the identity of its black net, as a functor. -/
def rightPairFunctor : DefectObj ⥤ DefectObj where
  obj X := O.compObj X (identityFunctor.obj X.tgt) rfl
  map {X Y} f := O.compMap (Y := identityFunctor.obj X.tgt) (Y' := identityFunctor.obj Y.tgt)
    rfl rfl f (identityFunctor.map f.tgt) (comp_eqToHom_refl _)
  map_id X := O.compMap_id (X := X) (Y := identityFunctor.obj X.tgt) rfl _
  map_comp {X Y Z} f g := O.compMap_comp (Y := identityFunctor.obj X.tgt)
    (Y' := identityFunctor.obj Y.tgt) (Y'' := identityFunctor.obj Z.tgt) rfl rfl rfl
    f (identityFunctor.map f.tgt) g (identityFunctor.map g.tgt) _ _ _

/-- The left identity sector as an object of the category of sectors. -/
abbrev leftUnitObj (X : DefectObj) : SectorObj :=
  ⟨X.src, X.tgt, (O.leftPairFunctor.obj X).defect, X.defect, O.leftUnit X.defect⟩

/-- The right identity sector as an object of the category of sectors. -/
abbrev rightUnitObj (X : DefectObj) : SectorObj :=
  ⟨X.src, X.tgt, (O.rightPairFunctor.obj X).defect, X.defect, O.rightUnit X.defect⟩

variable {c : ℝ → ℝ} {hc : IsGapCollapse c}

/-- Identifications of the left identity sectors with standard spaces through one collapse. -/
def IsLeftTwist (hc : IsGapCollapse c)
    (u : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space) : Prop :=
  ∀ {A B : FiniteNet} (D : Defect A B),
    ∃ α, IsCollapseHom (O.fusion (Defect.identity A) D) hc α ∧
      (∀ x w, u D ((O.standard D).rep (α x) w) =
        (O.leftUnit D).sector.toBimodule.left x (u D w)) ∧
      ∀ y w, u D (((O.standard D).right y).unop w) =
        ((O.leftUnit D).sector.toBimodule.right y).unop (u D w)

/-- Identifications of the right identity sectors with standard spaces through one collapse. -/
def IsRightTwist (hc : IsGapCollapse c)
    (u : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space) : Prop :=
  ∀ {A B : FiniteNet} (D : Defect A B),
    ∃ α, IsMirroredCollapseHom (O.fusion D (Defect.identity B)) hc α ∧
      (∀ x w, u D ((O.standard D).rep (α x) w) =
        (O.rightUnit D).sector.toBimodule.left x (u D w)) ∧
      ∀ y w, u D (((O.standard D).right y).unop w) =
        ((O.rightUnit D).sector.toBimodule.right y).unop (u D w)

/-- **Every collapse has identifications of the left identity sectors.** -/
theorem exists_isLeftTwist (hc : IsGapCollapse c) :
    ∃ u : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space, O.IsLeftTwist hc u := by
  have h : ∀ {A B : FiniteNet} (D : Defect A B),
      ∃ u : (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space,
        ∃ α, IsCollapseHom (O.fusion (Defect.identity A) D) hc α ∧
          (∀ x w, u ((O.standard D).rep (α x) w) =
            (O.leftUnit D).sector.toBimodule.left x (u w)) ∧
          ∀ y w, u (((O.standard D).right y).unop w) =
            ((O.leftUnit D).sector.toBimodule.right y).unop (u w) := fun {A B} D => by
    have hA := A.isConformal
    obtain ⟨α, hα⟩ := exists_isCollapseHom hA D.isDefect (exists_isVacuum D)
      (O.fusion (Defect.identity A) D) hc
    obtain ⟨u, hu, hu'⟩ := isTwistedStandard_of_collapse
      (hasInnerCollapses_of hA D.isDefect.locality_white D.isDefect.additivity_white)
      (O.isLeftIdentity_leftUnit D) hc hα (O.standard D)
    exact ⟨u, α, hα, hu, hu'⟩
  choose u hu using @h
  exact ⟨fun {A B} D => u D, fun {A B} D => hu D⟩

/-- **Every collapse has identifications of the right identity sectors.** -/
theorem exists_isRightTwist (hc : IsGapCollapse c) :
    ∃ u : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space, O.IsRightTwist hc u := by
  have h : ∀ {A B : FiniteNet} (D : Defect A B),
      ∃ u : (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space,
        ∃ α, IsMirroredCollapseHom (O.fusion D (Defect.identity B)) hc α ∧
          (∀ x w, u ((O.standard D).rep (α x) w) =
            (O.rightUnit D).sector.toBimodule.left x (u w)) ∧
          ∀ y w, u (((O.standard D).right y).unop w) =
            ((O.rightUnit D).sector.toBimodule.right y).unop (u w) := fun {A B} D => by
    have hB := B.isConformal
    obtain ⟨α, hα⟩ := exists_isMirroredCollapseHom hB D.isDefect (exists_isVacuum D)
      (O.fusion D (Defect.identity B)) hc
    obtain ⟨u, hu, hu'⟩ := isTwistedStandard_of_mirroredCollapse
      (hasInnerCollapses_exchanged hB D.isDefect)
      (O.isRightIdentity_rightUnit D) hc hα (O.standard D)
    exact ⟨u, α, hα, hu, hu'⟩
  choose u hu using @h
  exact ⟨fun {A B} D => u D, fun {A B} D => hu D⟩

variable {u : ∀ {A B : FiniteNet} (D : Defect A B),
    (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
  {v : ∀ {A B : FiniteNet} (D : Defect A B),
    (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}

/-- The left identity sectors as a family of standard spaces twisted above. -/
def leftTwisting (hu : O.IsLeftTwist hc u) : O.Twisting where
  pair {A _} D := O.comp (Defect.identity A) D
  pairMap f := (O.leftPairFunctor.map f).iso
  pairMap_id X I x :=
    (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) (O.leftPairFunctor.map_id X) :)
  pairMap_comp f g I x :=
    (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) (O.leftPairFunctor.map_comp f g) :)
  collapse D := (hu D).choose
  collapse_bijective D := (hu D).choose_spec.1.1
  collapse_natural {X Y} f x := (hu X.defect).choose_spec.1.natural (hu Y.defect).choose_spec.1
    (fun _ _ => rfl) (O.isFusedIso_compMap (X := identityFunctor.obj X.src)
      (X' := identityFunctor.obj Y.src) rfl rfl (identityFunctor.map f.src) f
      (comp_eqToHom_refl _)) x
  sector D := O.leftUnit D
  twist D := u D
  isUpperTwist D := (hu D).choose_spec.2

/-- The right identity sectors as a family of standard spaces twisted above. -/
def rightTwisting (hv : O.IsRightTwist hc v) : O.Twisting where
  pair {_ B} D := O.comp D (Defect.identity B)
  pairMap f := (O.rightPairFunctor.map f).iso
  pairMap_id X I x :=
    (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) (O.rightPairFunctor.map_id X) :)
  pairMap_comp f g I x :=
    (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) (O.rightPairFunctor.map_comp f g) :)
  collapse D := (hv D).choose
  collapse_bijective D := (hv D).choose_spec.1.1
  collapse_natural {X Y} f x := (hv X.defect).choose_spec.1.natural (hv Y.defect).choose_spec.1
    (fun _ _ => rfl) (O.isFusedIso_compMap (Y := identityFunctor.obj X.tgt)
      (Y' := identityFunctor.obj Y.tgt) rfl rfl f (identityFunctor.map f.tgt)
      (comp_eqToHom_refl _)) x
  sector D := O.rightUnit D
  twist D := v D
  isUpperTwist D := (hv D).choose_spec.2

/-- Composition with the identity is the functor of upper defects of the left identities. -/
theorem leftTwisting_pairFunctor (hu : O.IsLeftTwist hc u) :
    (O.leftTwisting hu).pairFunctor = O.leftPairFunctor :=
  rfl

/-- Composition with the identity is the functor of upper defects of the right identities. -/
theorem rightTwisting_pairFunctor (hv : O.IsRightTwist hc v) :
    (O.rightTwisting hv).pairFunctor = O.rightPairFunctor :=
  rfl

/-- **The left identity 2-cell as a functor.** -/
def leftUnitFunctor (hu : O.IsLeftTwist hc u) : DefectObj ⥤ SectorObj :=
  (O.leftTwisting hu).functor

/-- **The right identity 2-cell as a functor.** -/
def rightUnitFunctor (hv : O.IsRightTwist hc v) : DefectObj ⥤ SectorObj :=
  (O.rightTwisting hv).functor

/-- The upper defect of a left identity is the composite with the identity. -/
theorem leftUnitFunctor_upper (hu : O.IsLeftTwist hc u) :
    O.leftUnitFunctor hu ⋙ SectorObj.upperFunctor = O.leftPairFunctor :=
  (O.leftTwisting hu).functor_upper

/-- The lower defect of a left identity is the defect. -/
theorem leftUnitFunctor_lower (hu : O.IsLeftTwist hc u) :
    O.leftUnitFunctor hu ⋙ SectorObj.lowerFunctor = 𝟭 DefectObj :=
  (O.leftTwisting hu).functor_lower

/-- The upper defect of a right identity is the composite with the identity. -/
theorem rightUnitFunctor_upper (hv : O.IsRightTwist hc v) :
    O.rightUnitFunctor hv ⋙ SectorObj.upperFunctor = O.rightPairFunctor :=
  (O.rightTwisting hv).functor_upper

/-- The lower defect of a right identity is the defect. -/
theorem rightUnitFunctor_lower (hv : O.IsRightTwist hc v) :
    O.rightUnitFunctor hv ⋙ SectorObj.lowerFunctor = 𝟭 DefectObj :=
  (O.rightTwisting hv).functor_lower

end Operations

end FieldTheoryResults.ConformalNets
