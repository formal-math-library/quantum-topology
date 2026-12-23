/-
Twisted standard sectors as braided monoidal functors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TensorTwist

/-!
# Twisted standard sectors as braided monoidal functors

Let the upper defects of a family of twisted standard spaces form a braided monoidal functor whose
comparisons lie over identities of nets and carry the isomorphisms of algebras of two defects to
that of their tensor product. Then the sectors form a braided monoidal functor, and so do the
inverse sectors. Their comparisons lie over that of the upper defects and over identities, and
are canonical unitaries in the twisted coordinates, so the laws of such functors follow from
those of the upper defects.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.Twisting.IsTensorCompatible`: the hypothesis.
* `FieldTheoryResults.ConformalNets.Operations.Twisting.functorBraided`,
  `FieldTheoryResults.ConformalNets.Operations.Twisting.inverseFunctorBraided`: the two structures.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.Twisting.isTwistHom_comparison`,
  `FieldTheoryResults.ConformalNets.Operations.Twisting.isTwistHom_inverseComparison`: the comparisons.
-/

open CategoryTheory MonoidalCategory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory SectorObj.monoidalCategory SectorObj.symmetricCategory instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

/-- A morphism over identities of nets is given by an isomorphism of defects over them. -/
theorem DefectObj.exists_isoOver {A B : FiniteNet} {D D' : Defect A B}
    (φ : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A, B, D'⟩) (hs : φ.src = NetIso.id _)
    (ht : φ.tgt = NetIso.id _) :
    ∃ κ : DefectIsoOver (NetIso.id A.net) (NetIso.id B.net) D.net D'.net,
      (⟨NetIso.id _, NetIso.id _, κ⟩ : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A, B, D'⟩) = φ := by
  obtain ⟨s, t, κ⟩ := φ
  subst hs ht
  exact ⟨κ, rfl⟩

/-- Products of identities drop out of both sides of a reassociation. -/
theorem DefectObj.reassociation_of_id (X Y Z : DefectObj) :
    tensorMap (𝟙 (tensor X Y)) (𝟙 Z) ≫ 𝟙 (tensor (tensor X Y) Z) ≫ reassociation X Y Z =
      reassociation X Y Z ≫ tensorMap (𝟙 X) (𝟙 (tensor Y Z)) ≫ 𝟙 (tensor X (tensor Y Z)) := by
  rw [tensorMap_id, tensorMap_id]
  simp

/-- Products of identities drop out of a removal. -/
theorem DefectObj.removal_of_id (X : DefectObj) :
    tensorMap (𝟙 X) (𝟙 unit) ≫ 𝟙 (tensor X unit) ≫ removal X = removal X := by
  rw [tensorMap_id]
  simp

namespace Operations

variable {O : Operations}

/-- A map of twisted standard spaces is an isomorphism of sectors. -/
theorem IsTwistHom.isIso {X X' : DefectObj} {H H' : SectorObj}
    {p : SectorObj.upperFunctor.obj H ⟶ SectorObj.upperFunctor.obj H'}
    {q : SectorObj.lowerFunctor.obj H ⟶ SectorObj.lowerFunctor.obj H'} {f : X ⟶ X'}
    {u : (O.standard X.defect).space ≃ₗᵢ[ℂ] H.sector.sector.space}
    {u' : (O.standard X'.defect).space ≃ₗᵢ[ℂ] H'.sector.sector.space} {k : H ⟶ H'}
    (h : IsTwistHom p q f u u' k) : IsIso k := by
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary (O.standard X.defect) (O.standard X'.defect) _
    (f.iso.bijective BiInterval.standard)
  refine SectorObj.isIso_of_bijective k ?_
  rw [show (SectorHom.toCLM k : _ → _) = (u.symm.trans W).trans u' from funext fun z => by
    obtain ⟨v, rfl⟩ := u.surjective z
    exact (h.2.2 hW v).trans (congrArg (fun t => u' (W t)) (u.symm_apply_apply v)).symm]
  exact LinearIsometryEquiv.bijective _

namespace Twisting

variable (T : O.Twisting) [T.pairFunctor.Braided] {X X' Y Y' : DefectObj}

open Functor.LaxMonoidal (μ ε)

/-- The comparisons of the upper defects lie over identities of nets and carry the isomorphisms
of algebras of two defects to that of their tensor product. -/
structure IsTensorCompatible : Prop where
  /-- Comparisons lie over identities of white nets. -/
  src_comparison (X Y : DefectObj) : DefectHom.src (μ T.pairFunctor X Y) = NetIso.id _
  /-- Comparisons lie over identities of black nets. -/
  tgt_comparison (X Y : DefectObj) : DefectHom.tgt (μ T.pairFunctor X Y) = NetIso.id _
  /-- The comparison of units lies over the identity of the white net. -/
  src_unit : DefectHom.src (ε T.pairFunctor) = NetIso.id _
  /-- The comparison of units lies over the identity of the black net. -/
  tgt_unit : DefectHom.tgt (ε T.pairFunctor) = NetIso.id _
  /-- The isomorphism of a tensor product is the tensor product of the isomorphisms. -/
  collapse_tensor (X Y : DefectObj) : IsTensorMap
    ((DefectObj.tensorProduct (T.pairFunctor.obj X) (T.pairFunctor.obj Y)).iso
      BiInterval.standard)
    ((DefectObj.tensorProduct X Y).iso BiInterval.standard) (T.collapse X.defect)
    (T.collapse Y.defect) ((T.collapse (DefectObj.tensor X Y).defect).comp
      (DefectHom.iso (μ T.pairFunctor X Y) |>.hom BiInterval.standard))

omit [T.pairFunctor.Braided] in
/-- A value of the functor is the map of twisted standard spaces of its morphism. -/
theorem isTwistHom_map (f : X ⟶ Y) :
    IsTwistHom (H := T.functor.obj X) (H' := T.functor.obj Y) (T.pairFunctor.map f) f f
      (T.twist X.defect) (T.twist Y.defect) (T.functor.map f) :=
  T.functor_map_spec f

omit [T.pairFunctor.Braided] in
/-- A value of the inverse functor is the map of twisted standard spaces of its morphism. -/
theorem isTwistHom_inverseMap (f : X ⟶ Y) :
    IsTwistHom (H := T.inverseFunctor.obj X) (H' := T.inverseFunctor.obj Y) f
      (T.pairFunctor.map f) f (T.inverseTwist X.defect) (T.inverseTwist Y.defect)
      (T.inverseFunctor.map f) :=
  T.inverseFunctor_map_spec f

variable {T} (hT : T.IsTensorCompatible)
include hT

/-- The tensor product of two of the sectors maps to that of the tensor product. -/
theorem exists_comparison (X Y : DefectObj) :
    ∃ k : SectorObj.tensor (T.functor.obj X) (T.functor.obj Y) ⟶ T.functor.obj (DefectObj.tensor X Y),
      IsTwistHom (H := SectorObj.tensor (T.functor.obj X) (T.functor.obj Y))
        (H' := T.functor.obj (DefectObj.tensor X Y)) (μ T.pairFunctor X Y) (𝟙 (DefectObj.tensor X Y))
        (𝟙 (DefectObj.tensor X Y)) (tensorTwist (T.twist X.defect) (T.twist Y.defect))
        (T.twist (DefectObj.tensor X Y).defect) k := by
  obtain ⟨κ, hκ⟩ := DefectObj.exists_isoOver _ (hT.src_comparison X Y) (hT.tgt_comparison X Y)
  have hγ := hT.collapse_tensor X Y
  rw [← hκ] at hγ ⊢
  exact ((T.isUpperTwist X.defect).tensor (T.isUpperTwist Y.defect) hγ).exists_map
    (𝟙 (DefectObj.tensor X Y)) κ (T.isUpperTwist (DefectObj.tensor X Y).defect) fun _ => rfl

/-- The comparison of the sectors with tensor products. -/
def comparison (X Y : DefectObj) :
    SectorObj.tensor (T.functor.obj X) (T.functor.obj Y) ⟶ T.functor.obj (DefectObj.tensor X Y) :=
  (exists_comparison hT X Y).choose

/-- It lies over the comparison of the upper defects and is a canonical unitary. -/
theorem isTwistHom_comparison (X Y : DefectObj) :
    IsTwistHom (H := SectorObj.tensor (T.functor.obj X) (T.functor.obj Y))
      (H' := T.functor.obj (DefectObj.tensor X Y)) (μ T.pairFunctor X Y) (𝟙 (DefectObj.tensor X Y))
      (𝟙 (DefectObj.tensor X Y)) (tensorTwist (T.twist X.defect) (T.twist Y.defect))
      (T.twist (DefectObj.tensor X Y).defect) (comparison hT X Y) :=
  (exists_comparison hT X Y).choose_spec

/-- The line maps to the sector of the unit. -/
theorem exists_unitComparison :
    ∃ k : SectorObj.unit ⟶ T.functor.obj DefectObj.unit,
      IsTwistHom (H := SectorObj.unit) (H' := T.functor.obj DefectObj.unit) (ε T.pairFunctor)
        (𝟙 DefectObj.unit) (𝟙 DefectObj.unit) O.unitTwist (T.twist DefectObj.unit.defect) k := by
  obtain ⟨κ, hκ⟩ := DefectObj.exists_isoOver _ hT.src_unit hT.tgt_unit
  rw [← hκ]
  exact (isUpperTwist_unitTwist
    ((T.collapse DefectObj.unit.defect).comp (κ.hom BiInterval.standard))).exists_map
    (𝟙 DefectObj.unit) κ (T.isUpperTwist DefectObj.unit.defect) fun _ => rfl

/-- The comparison of the sectors with units. -/
def unitComparison : SectorObj.unit ⟶ T.functor.obj DefectObj.unit :=
  (exists_unitComparison hT).choose

/-- It lies over the comparison of the upper defects and is a canonical unitary. -/
theorem isTwistHom_unitComparison :
    IsTwistHom (H := SectorObj.unit) (H' := T.functor.obj DefectObj.unit) (ε T.pairFunctor)
      (𝟙 DefectObj.unit) (𝟙 DefectObj.unit) O.unitTwist (T.twist DefectObj.unit.defect)
      (unitComparison hT) :=
  (exists_unitComparison hT).choose_spec

/-- The comparison is natural. -/
theorem comparison_natural (f : X ⟶ X') (g : Y ⟶ Y') :
    SectorObj.tensorMap (T.functor.map f) (T.functor.map g) ≫ comparison hT X' Y' =
      comparison hT X Y ≫ T.functor.map (DefectObj.tensorMap f g) :=
  (((T.isTwistHom_map f).tensor (T.isTwistHom_map g)).comp
    (isTwistHom_comparison hT X' Y')).eq
    ((isTwistHom_comparison hT X Y).comp (T.isTwistHom_map (DefectObj.tensorMap f g)))
    (Functor.LaxMonoidal.μ_natural T.pairFunctor f g)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The comparison respects the reassociation. -/
theorem comparison_reassociation (X Y Z : DefectObj) :
    SectorObj.tensorMap (comparison hT X Y) (𝟙 (T.functor.obj Z)) ≫
        comparison hT (DefectObj.tensor X Y) Z ≫
          T.functor.map (DefectObj.reassociation X Y Z) =
      SectorObj.reassociation (T.functor.obj X) (T.functor.obj Y) (T.functor.obj Z) ≫
        SectorObj.tensorMap (𝟙 (T.functor.obj X)) (comparison hT Y Z) ≫
          comparison hT X (DefectObj.tensor Y Z) := by
  have h₁ := ((isTwistHom_comparison hT X Y).tensor
      (isTwistHom_id (H := T.functor.obj Z) (T.twist Z.defect))).comp
    ((isTwistHom_comparison hT (DefectObj.tensor X Y) Z).comp
      (T.isTwistHom_map (DefectObj.reassociation X Y Z)))
  have h₂ := (isTwistHom_reassociation (H := T.functor.obj X) (H' := T.functor.obj Y)
      (K := T.functor.obj Z) (T.twist X.defect) (T.twist Y.defect) (T.twist Z.defect)).comp
    (((isTwistHom_id (H := T.functor.obj X) (T.twist X.defect)).tensor
      (isTwistHom_comparison hT Y Z)).comp (isTwistHom_comparison hT X (DefectObj.tensor Y Z)))
  exact h₁.eq h₂ (Functor.LaxMonoidal.associativity T.pairFunctor X Y Z)
    (DefectObj.reassociation_of_id X Y Z) (DefectObj.reassociation_of_id X Y Z)

/-- The comparison respects the exchange. -/
theorem comparison_exchange (X Y : DefectObj) :
    comparison hT X Y ≫ T.functor.map (DefectObj.exchange X Y) =
      SectorObj.exchange (T.functor.obj X) (T.functor.obj Y) ≫ comparison hT Y X := by
  have h₁ := (isTwistHom_comparison hT X Y).comp (T.isTwistHom_map (DefectObj.exchange X Y))
  have h₂ := (isTwistHom_exchange (H := T.functor.obj X) (K := T.functor.obj Y)
      (T.twist X.defect) (T.twist Y.defect)).comp (isTwistHom_comparison hT Y X)
  have e₁ : μ T.pairFunctor X Y ≫ T.pairFunctor.map (DefectObj.exchange X Y) =
      DefectObj.exchange (T.pairFunctor.obj X) (T.pairFunctor.obj Y) ≫ μ T.pairFunctor Y X :=
    Functor.LaxBraided.braided (F := T.pairFunctor) X Y
  exact h₁.eq h₂ e₁ ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The comparisons respect the removal of the unit. -/
theorem comparison_removal (X : DefectObj) :
    SectorObj.tensorMap (𝟙 (T.functor.obj X)) (unitComparison hT) ≫ comparison hT X DefectObj.unit ≫
        T.functor.map (DefectObj.removal X) = SectorObj.removal (T.functor.obj X) := by
  have h₁ := ((isTwistHom_id (H := T.functor.obj X) (T.twist X.defect)).tensor
      (isTwistHom_unitComparison hT)).comp
    ((isTwistHom_comparison hT X DefectObj.unit).comp (T.isTwistHom_map (DefectObj.removal X)))
  exact h₁.eq (isTwistHom_removal (H := T.functor.obj X) (T.twist X.defect))
    (Functor.LaxMonoidal.right_unitality T.pairFunctor X).symm
    (DefectObj.removal_of_id X) (DefectObj.removal_of_id X)

/-- **The sectors form a braided monoidal functor.** -/
abbrev functorBraided : T.functor.Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := @asIso _ _ _ _ (unitComparison hT) (isTwistHom_unitComparison hT).isIso
      μIso := fun X Y =>
        @asIso _ _ _ _ (comparison hT X Y) (isTwistHom_comparison hT X Y).isIso
      μIso_hom_natural_left := fun f Y =>
        (congrArg (SectorObj.tensorMap (T.functor.map f) · ≫ _)
          (T.functor.map_id Y).symm).trans (comparison_natural hT f (𝟙 Y))
      μIso_hom_natural_right := fun X f =>
        (congrArg (SectorObj.tensorMap · (T.functor.map f) ≫ _)
          (T.functor.map_id X).symm).trans (comparison_natural hT (𝟙 X) f)
      associativity := comparison_reassociation hT
      left_unitality := fun X => by
        show SectorObj.exchange _ _ ≫ SectorObj.removal _ =
          SectorObj.tensorMap (unitComparison hT) (𝟙 _) ≫ comparison hT DefectObj.unit X ≫
            T.functor.map (DefectObj.exchange DefectObj.unit X ≫ DefectObj.removal X)
        rw [Functor.map_comp, ← Category.assoc (comparison hT _ _), comparison_exchange,
          Category.assoc, ← Category.assoc, SectorObj.exchange_natural, Category.assoc]
        exact congrArg (SectorObj.exchange _ _ ≫ ·) (comparison_removal hT X).symm
      right_unitality := fun X => (comparison_removal hT X).symm }
  braided X Y := comparison_exchange hT X Y

/-- The tensor product of two inverse sectors maps to that of the tensor product. -/
theorem exists_inverseComparison (X Y : DefectObj) :
    ∃ k : SectorObj.tensor (T.inverseFunctor.obj X) (T.inverseFunctor.obj Y) ⟶
        T.inverseFunctor.obj (DefectObj.tensor X Y),
      IsTwistHom (H := SectorObj.tensor (T.inverseFunctor.obj X) (T.inverseFunctor.obj Y))
        (H' := T.inverseFunctor.obj (DefectObj.tensor X Y)) (𝟙 (DefectObj.tensor X Y))
        (μ T.pairFunctor X Y) (𝟙 (DefectObj.tensor X Y))
        (tensorTwist (T.inverseTwist X.defect) (T.inverseTwist Y.defect))
        (T.inverseTwist (DefectObj.tensor X Y).defect) k := by
  obtain ⟨κ, hκ⟩ := DefectObj.exists_isoOver _ (hT.src_comparison X Y) (hT.tgt_comparison X Y)
  have hγ := hT.collapse_tensor X Y
  rw [← hκ] at hγ ⊢
  exact ((T.isLowerTwist X.defect).tensor (T.isLowerTwist Y.defect) hγ).exists_map
    (𝟙 (DefectObj.tensor X Y)) κ (T.isLowerTwist (DefectObj.tensor X Y).defect) fun _ => rfl

/-- The comparison of the inverse sectors with tensor products. -/
def inverseComparison (X Y : DefectObj) :
    SectorObj.tensor (T.inverseFunctor.obj X) (T.inverseFunctor.obj Y) ⟶ T.inverseFunctor.obj (DefectObj.tensor X Y) :=
  (exists_inverseComparison hT X Y).choose

/-- It lies over identities and the comparison of the lower defects. -/
theorem isTwistHom_inverseComparison (X Y : DefectObj) :
    IsTwistHom (H := SectorObj.tensor (T.inverseFunctor.obj X) (T.inverseFunctor.obj Y))
      (H' := T.inverseFunctor.obj (DefectObj.tensor X Y)) (𝟙 (DefectObj.tensor X Y))
      (μ T.pairFunctor X Y) (𝟙 (DefectObj.tensor X Y))
      (tensorTwist (T.inverseTwist X.defect) (T.inverseTwist Y.defect))
      (T.inverseTwist (DefectObj.tensor X Y).defect) (inverseComparison hT X Y) :=
  (exists_inverseComparison hT X Y).choose_spec

/-- The line maps to the inverse sector of the unit. -/
theorem exists_inverseUnitComparison :
    ∃ k : SectorObj.unit ⟶ T.inverseFunctor.obj DefectObj.unit,
      IsTwistHom (H := SectorObj.unit) (H' := T.inverseFunctor.obj DefectObj.unit) (𝟙 DefectObj.unit)
        (ε T.pairFunctor) (𝟙 DefectObj.unit) O.unitTwist (T.inverseTwist DefectObj.unit.defect)
        k := by
  obtain ⟨κ, hκ⟩ := DefectObj.exists_isoOver _ hT.src_unit hT.tgt_unit
  rw [← hκ]
  exact (isLowerTwist_unitTwist
    ((T.collapse DefectObj.unit.defect).comp (κ.hom BiInterval.standard))).exists_map
    (𝟙 DefectObj.unit) κ (T.isLowerTwist DefectObj.unit.defect) fun _ => rfl

/-- The comparison of the inverse sectors with units. -/
def inverseUnitComparison : SectorObj.unit ⟶ T.inverseFunctor.obj DefectObj.unit :=
  (exists_inverseUnitComparison hT).choose

/-- It lies over identities and the comparison of the lower defects. -/
theorem isTwistHom_inverseUnitComparison :
    IsTwistHom (H := SectorObj.unit) (H' := T.inverseFunctor.obj DefectObj.unit) (𝟙 DefectObj.unit)
      (ε T.pairFunctor) (𝟙 DefectObj.unit) O.unitTwist (T.inverseTwist DefectObj.unit.defect)
      (inverseUnitComparison hT) :=
  (exists_inverseUnitComparison hT).choose_spec

/-- The comparison of inverse sectors is natural. -/
theorem inverseComparison_natural (f : X ⟶ X') (g : Y ⟶ Y') :
    SectorObj.tensorMap (T.inverseFunctor.map f) (T.inverseFunctor.map g) ≫
        inverseComparison hT X' Y' =
      inverseComparison hT X Y ≫ T.inverseFunctor.map (DefectObj.tensorMap f g) :=
  (((T.isTwistHom_inverseMap f).tensor (T.isTwistHom_inverseMap g)).comp
    (isTwistHom_inverseComparison hT X' Y')).eq
    ((isTwistHom_inverseComparison hT X Y).comp
      (T.isTwistHom_inverseMap (DefectObj.tensorMap f g)))
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Functor.LaxMonoidal.μ_natural T.pairFunctor f g)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The comparison of inverse sectors respects the reassociation. -/
theorem inverseComparison_reassociation (X Y Z : DefectObj) :
    SectorObj.tensorMap (inverseComparison hT X Y) (𝟙 (T.inverseFunctor.obj Z)) ≫
        inverseComparison hT (DefectObj.tensor X Y) Z ≫
          T.inverseFunctor.map (DefectObj.reassociation X Y Z) =
      SectorObj.reassociation (T.inverseFunctor.obj X) (T.inverseFunctor.obj Y) (T.inverseFunctor.obj Z) ≫
        SectorObj.tensorMap (𝟙 (T.inverseFunctor.obj X)) (inverseComparison hT Y Z) ≫
          inverseComparison hT X (DefectObj.tensor Y Z) := by
  have h₁ := ((isTwistHom_inverseComparison hT X Y).tensor
      (isTwistHom_id (H := T.inverseFunctor.obj Z) (T.inverseTwist Z.defect))).comp
    ((isTwistHom_inverseComparison hT (DefectObj.tensor X Y) Z).comp
      (T.isTwistHom_inverseMap (DefectObj.reassociation X Y Z)))
  have h₂ := (isTwistHom_reassociation (H := T.inverseFunctor.obj X)
      (H' := T.inverseFunctor.obj Y) (K := T.inverseFunctor.obj Z) (T.inverseTwist X.defect)
      (T.inverseTwist Y.defect) (T.inverseTwist Z.defect)).comp
    (((isTwistHom_id (H := T.inverseFunctor.obj X) (T.inverseTwist X.defect)).tensor
      (isTwistHom_inverseComparison hT Y Z)).comp
        (isTwistHom_inverseComparison hT X (DefectObj.tensor Y Z)))
  exact h₁.eq h₂ (DefectObj.reassociation_of_id X Y Z)
    (Functor.LaxMonoidal.associativity T.pairFunctor X Y Z) (DefectObj.reassociation_of_id X Y Z)

/-- The comparison of inverse sectors respects the exchange. -/
theorem inverseComparison_exchange (X Y : DefectObj) :
    inverseComparison hT X Y ≫ T.inverseFunctor.map (DefectObj.exchange X Y) =
      SectorObj.exchange (T.inverseFunctor.obj X) (T.inverseFunctor.obj Y) ≫ inverseComparison hT Y X := by
  have h₁ := (isTwistHom_inverseComparison hT X Y).comp
    (T.isTwistHom_inverseMap (DefectObj.exchange X Y))
  have h₂ := (isTwistHom_exchange (H := T.inverseFunctor.obj X) (K := T.inverseFunctor.obj Y)
      (T.inverseTwist X.defect) (T.inverseTwist Y.defect)).comp
    (isTwistHom_inverseComparison hT Y X)
  have e : μ T.pairFunctor X Y ≫ T.pairFunctor.map (DefectObj.exchange X Y) =
      DefectObj.exchange (T.pairFunctor.obj X) (T.pairFunctor.obj Y) ≫ μ T.pairFunctor Y X :=
    Functor.LaxBraided.braided (F := T.pairFunctor) X Y
  exact h₁.eq h₂ ((Category.id_comp _).trans (Category.comp_id _).symm) e
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The comparisons of inverse sectors respect the removal of the unit. -/
theorem inverseComparison_removal (X : DefectObj) :
    SectorObj.tensorMap (𝟙 (T.inverseFunctor.obj X)) (inverseUnitComparison hT) ≫
        inverseComparison hT X DefectObj.unit ≫ T.inverseFunctor.map (DefectObj.removal X) =
      SectorObj.removal (T.inverseFunctor.obj X) := by
  have h₁ := ((isTwistHom_id (H := T.inverseFunctor.obj X) (T.inverseTwist X.defect)).tensor
      (isTwistHom_inverseUnitComparison hT)).comp
    ((isTwistHom_inverseComparison hT X DefectObj.unit).comp
      (T.isTwistHom_inverseMap (DefectObj.removal X)))
  exact h₁.eq (isTwistHom_removal (H := T.inverseFunctor.obj X) (T.inverseTwist X.defect))
    (DefectObj.removal_of_id X) (Functor.LaxMonoidal.right_unitality T.pairFunctor X).symm
    (DefectObj.removal_of_id X)

/-- **The inverse sectors form a braided monoidal functor.** -/
abbrev inverseFunctorBraided : T.inverseFunctor.Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := @asIso _ _ _ _ (inverseUnitComparison hT)
        (isTwistHom_inverseUnitComparison hT).isIso
      μIso := fun X Y =>
        @asIso _ _ _ _ (inverseComparison hT X Y) (isTwistHom_inverseComparison hT X Y).isIso
      μIso_hom_natural_left := fun f Y =>
        (congrArg (SectorObj.tensorMap (T.inverseFunctor.map f) · ≫ _)
          (T.inverseFunctor.map_id Y).symm).trans (inverseComparison_natural hT f (𝟙 Y))
      μIso_hom_natural_right := fun X f =>
        (congrArg (SectorObj.tensorMap · (T.inverseFunctor.map f) ≫ _)
          (T.inverseFunctor.map_id X).symm).trans (inverseComparison_natural hT (𝟙 X) f)
      associativity := inverseComparison_reassociation hT
      left_unitality := fun X => by
        show SectorObj.exchange _ _ ≫ SectorObj.removal _ =
          SectorObj.tensorMap (inverseUnitComparison hT) (𝟙 _) ≫
            inverseComparison hT DefectObj.unit X ≫
            T.inverseFunctor.map (DefectObj.exchange DefectObj.unit X ≫ DefectObj.removal X)
        rw [Functor.map_comp, ← Category.assoc (inverseComparison hT _ _),
          inverseComparison_exchange, Category.assoc, ← Category.assoc,
          SectorObj.exchange_natural, Category.assoc]
        exact congrArg (SectorObj.exchange _ _ ≫ ·) (inverseComparison_removal hT X).symm
      right_unitality := fun X => (inverseComparison_removal hT X).symm }
  braided X Y := inverseComparison_exchange hT X Y

end Twisting

end Operations

end FieldTheoryResults.ConformalNets

end
