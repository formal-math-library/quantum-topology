/-
Operations applied to an isomorphism of cells and an identity.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Associators
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.AssociatorAxioms

/-!
# Cells whiskered with identities

The composite of an isomorphism of defects and an identity is the fusion of the isomorphism with
the identity, and the whisker of a morphism of sectors and an identity is the horizontal value of
the morphism and the identity of a vacuum sector.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.isFusedFirst_compMap_id`,
  `FieldTheoryResults.ConformalNets.Operations.isFusedSecond_id_compMap`: composites with identities.
* `FieldTheoryResults.ConformalNets.Operations.IsFusedFirst.eq_id`,
  `FieldTheoryResults.ConformalNets.Operations.IsFusedSecond.eq_id`: identities fused with identities.
* `FieldTheoryResults.ConformalNets.Operations.whiskerRightMap_id_spec`,
  `FieldTheoryResults.ConformalNets.Operations.whiskerLeftMap_id_spec`,
  `FieldTheoryResults.ConformalNets.Operations.whiskerRightMap_id_left_spec`,
  `FieldTheoryResults.ConformalNets.Operations.whiskerLeftMap_id_right_spec`: whiskers with identities.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable (O : Operations) {A B C : FiniteNet}

/-- A composite with an identity on the right is the fusion with that identity. -/
theorem isFusedFirst_compMap_id {D D' : Defect A B}
    {φ : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A, B, D'⟩} (hs : φ.src = NetIso.id A.net) (E : Defect B C)
    (w : φ.tgt ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫ DefectHom.src (𝟙 (⟨B, C, E⟩ : DefectObj))) :
    IsFusedFirst O φ E (O.compMap (X := ⟨A, B, D⟩) (X' := ⟨A, B, D'⟩) (Y := ⟨B, C, E⟩)
      (Y' := ⟨B, C, E⟩) rfl rfl φ (𝟙 _) w) :=
  ⟨hs, rfl, fun I => O.isFusedIso_compMap (X := ⟨A, B, D⟩) (X' := ⟨A, B, D'⟩) (Y := ⟨B, C, E⟩)
    (Y' := ⟨B, C, E⟩) rfl rfl φ (𝟙 _) w I⟩

/-- A composite with an identity on the left is the fusion with that identity. -/
theorem isFusedSecond_id_compMap (D : Defect A B) {E E' : Defect B C}
    {φ : (⟨B, C, E⟩ : DefectObj) ⟶ ⟨B, C, E'⟩} (ht : φ.tgt = NetIso.id C.net)
    (w : DefectHom.tgt (𝟙 (⟨A, B, D⟩ : DefectObj)) ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫ φ.src) :
    IsFusedSecond O D φ (O.compMap (X := ⟨A, B, D⟩) (X' := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩)
      (Y' := ⟨B, C, E'⟩) rfl rfl (𝟙 _) φ w) :=
  ⟨rfl, ht, fun I => O.isFusedIso_compMap (X := ⟨A, B, D⟩) (X' := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩)
    (Y' := ⟨B, C, E'⟩) rfl rfl (𝟙 _) φ w I⟩

variable {O}

/-- The only fusion of the identity with an identity on the right is the identity. -/
theorem IsFusedFirst.eq_id {D : Defect A B} {E : Defect B C}
    {g : (⟨A, C, O.comp D E⟩ : DefectObj) ⟶ ⟨A, C, O.comp D E⟩}
    (h : IsFusedFirst O (𝟙 (⟨A, B, D⟩ : DefectObj)) E g) : g = 𝟙 _ := by
  obtain ⟨s, t, κ⟩ := g
  obtain ⟨rfl, rfl, hκ⟩ := h
  have e : κ = DefectIsoOver.id _ :=
    (existsUnique_fusedIso B.isConformal (O.fusion D E) (O.fusion D E) (DefectIsoOver.id D.net)
      (DefectIsoOver.id E.net)).unique hκ (isFusedIso_id _)
  subst e
  rfl

/-- The only fusion of an identity on the left with the identity is the identity. -/
theorem IsFusedSecond.eq_id {D : Defect A B} {E : Defect B C}
    {g : (⟨A, C, O.comp D E⟩ : DefectObj) ⟶ ⟨A, C, O.comp D E⟩}
    (h : IsFusedSecond O D (𝟙 (⟨B, C, E⟩ : DefectObj)) g) : g = 𝟙 _ := by
  obtain ⟨s, t, κ⟩ := g
  obtain ⟨rfl, rfl, hκ⟩ := h
  have e : κ = DefectIsoOver.id _ :=
    (existsUnique_fusedIso B.isConformal (O.fusion D E) (O.fusion D E) (DefectIsoOver.id D.net)
      (DefectIsoOver.id E.net)).unique hκ (isFusedIso_id _)
  subst e
  rfl

variable (O)

/-- A morphism of sectors over the identities whiskered on the right with an identity. -/
theorem whiskerRightMap_id_spec {D D₂ D' D₂' : Defect A B} {H : DefectSector D D₂}
    {H' : DefectSector D' D₂'}
    (f : (⟨A, B, D, D₂, H⟩ : SectorObj) ⟶ ⟨A, B, D', D₂', H'⟩) (E : Defect B C)
    {φ : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A, B, D'⟩}
    {φ₂ : (⟨A, B, D₂⟩ : DefectObj) ⟶ ⟨A, B, D₂'⟩} (hu : upperFunctor.map f = φ)
    (hl : lowerFunctor.map f = φ₂) (hs : φ.src = NetIso.id A.net)
    (w : f.tgt ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫ DefectHom.src (𝟙 (⟨B, C, E⟩ : DefectObj))) :
    let k := O.whiskerRightMap (H := ⟨A, B, D, D₂, H⟩) (H' := ⟨A, B, D', D₂', H'⟩)
      (Y := ⟨B, C, E⟩) (Y' := ⟨B, C, E⟩) rfl rfl f (𝟙 _) w
    IsFusedFirst O φ E (upperFunctor.map k) ∧ IsFusedFirst O φ₂ E (lowerFunctor.map k) ∧
      IsHorizontalValue (O.rightFusion H E) (O.rightFusion H' E) f
        (SectorHom.id ⟨B, C, E, E, O.vacuum E⟩) k.toCLM := by
  subst hu hl
  intro k
  refine ⟨?_, ?_, ?_⟩
  · have h := O.upper_whiskerRightMap (H := ⟨A, B, D, D₂, H⟩) (H' := ⟨A, B, D', D₂', H'⟩)
      (Y := ⟨B, C, E⟩) (Y' := ⟨B, C, E⟩) rfl rfl f (𝟙 _) w
    exact h.symm ▸ O.isFusedFirst_compMap_id hs E w
  · have h := O.lower_whiskerRightMap (H := ⟨A, B, D, D₂, H⟩) (H' := ⟨A, B, D', D₂', H'⟩)
      (Y := ⟨B, C, E⟩) (Y' := ⟨B, C, E⟩) rfl rfl f (𝟙 _) w
    exact h.symm ▸ O.isFusedFirst_compMap_id (D := D₂) (D' := D₂') hs E w
  · have h := O.isRightWhiskerValue_whiskerRightMap (H := ⟨A, B, D, D₂, H⟩)
      (H' := ⟨A, B, D', D₂', H'⟩) (Y := ⟨B, C, E⟩) (Y' := ⟨B, C, E⟩) rfl rfl f (𝟙 _) w
    unfold IsRightWhiskerValue at h
    erw [castHom_eq_self, CategoryTheory.Functor.map_id] at h
    exact h

/-- A morphism of sectors over the identities whiskered on the left with an identity. -/
theorem whiskerLeftMap_id_spec (D : Defect A B) {E E₂ E' E₂' : Defect B C}
    {K : DefectSector E E₂} {K' : DefectSector E' E₂'}
    (f : (⟨B, C, E, E₂, K⟩ : SectorObj) ⟶ ⟨B, C, E', E₂', K'⟩)
    {φ : (⟨B, C, E⟩ : DefectObj) ⟶ ⟨B, C, E'⟩}
    {φ₂ : (⟨B, C, E₂⟩ : DefectObj) ⟶ ⟨B, C, E₂'⟩} (hu : upperFunctor.map f = φ)
    (hl : lowerFunctor.map f = φ₂) (ht : φ.tgt = NetIso.id C.net)
    (w : DefectHom.tgt (𝟙 (⟨A, B, D⟩ : DefectObj)) ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫ f.src) :
    let k := O.whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D⟩) (H := ⟨B, C, E, E₂, K⟩)
      (H' := ⟨B, C, E', E₂', K'⟩) rfl rfl (𝟙 _) f w
    IsFusedSecond O D φ (upperFunctor.map k) ∧ IsFusedSecond O D φ₂ (lowerFunctor.map k) ∧
      IsHorizontalValue (O.leftFusion D K) (O.leftFusion D K')
        (SectorHom.id ⟨A, B, D, D, O.vacuum D⟩) f k.toCLM := by
  subst hu hl
  intro k
  refine ⟨?_, ?_, ?_⟩
  · have h := O.upper_whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D⟩)
      (H := ⟨B, C, E, E₂, K⟩) (H' := ⟨B, C, E', E₂', K'⟩) rfl rfl (𝟙 _) f w
    exact h.symm ▸ O.isFusedSecond_id_compMap D ht w
  · have h := O.lower_whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D⟩)
      (H := ⟨B, C, E, E₂, K⟩) (H' := ⟨B, C, E', E₂', K'⟩) rfl rfl (𝟙 _) f w
    exact h.symm ▸ O.isFusedSecond_id_compMap D (E := E₂) (E' := E₂') ht w
  · have h := O.isLeftWhiskerValue_whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D⟩)
      (H := ⟨B, C, E, E₂, K⟩) (H' := ⟨B, C, E', E₂', K'⟩) rfl rfl (𝟙 _) f w
    unfold IsLeftWhiskerValue at h
    erw [castSectorHom_eq_self, CategoryTheory.Functor.map_id] at h
    exact h

/-- An identity of a sector whiskered on the right with an isomorphism of defects. -/
theorem whiskerRightMap_id_left_spec {D D₂ : Defect A B} (H : DefectSector D D₂) {E E' : Defect B C}
    (φ : (⟨B, C, E⟩ : DefectObj) ⟶ ⟨B, C, E'⟩) (ht : φ.tgt = NetIso.id C.net)
    (w : SectorHom.tgt (𝟙 (⟨A, B, D, D₂, H⟩ : SectorObj)) ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫ φ.src) :
    let k := O.whiskerRightMap (H := ⟨A, B, D, D₂, H⟩) (H' := ⟨A, B, D, D₂, H⟩)
      (Y := ⟨B, C, E⟩) (Y' := ⟨B, C, E'⟩) rfl rfl (𝟙 _) φ w
    IsFusedSecond O D φ (upperFunctor.map k) ∧ IsFusedSecond O D₂ φ (lowerFunctor.map k) ∧
      IsHorizontalValue (O.rightFusion H E) (O.rightFusion H E')
        (SectorHom.id ⟨A, B, D, D₂, H⟩)
        (O.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B, C, E'⟩) φ) k.toCLM := by
  intro k
  refine ⟨?_, ?_, ?_⟩
  · have h := O.upper_whiskerRightMap (H := ⟨A, B, D, D₂, H⟩) (H' := ⟨A, B, D, D₂, H⟩)
      (Y := ⟨B, C, E⟩) (Y' := ⟨B, C, E'⟩) rfl rfl (𝟙 _) φ w
    exact h.symm ▸ O.isFusedSecond_id_compMap D ht w
  · have h := O.lower_whiskerRightMap (H := ⟨A, B, D, D₂, H⟩) (H' := ⟨A, B, D, D₂, H⟩)
      (Y := ⟨B, C, E⟩) (Y' := ⟨B, C, E'⟩) rfl rfl (𝟙 _) φ w
    exact h.symm ▸ O.isFusedSecond_id_compMap D₂ ht w
  · have h := O.isRightWhiskerValue_whiskerRightMap (H := ⟨A, B, D, D₂, H⟩)
      (H' := ⟨A, B, D, D₂, H⟩) (Y := ⟨B, C, E⟩) (Y' := ⟨B, C, E'⟩) rfl rfl (𝟙 _) φ w
    unfold IsRightWhiskerValue at h
    erw [castHom_eq_self] at h
    exact h

/-- An isomorphism of defects whiskered on the left of an identity of a sector. -/
theorem whiskerLeftMap_id_right_spec {D D' : Defect A B}
    (φ : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A, B, D'⟩) (hs : φ.src = NetIso.id A.net) {E E₂ : Defect B C}
    (K : DefectSector E E₂)
    (w : φ.tgt ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫ SectorHom.src (𝟙 (⟨B, C, E, E₂, K⟩ : SectorObj))) :
    let k := O.whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D'⟩) (H := ⟨B, C, E, E₂, K⟩)
      (H' := ⟨B, C, E, E₂, K⟩) rfl rfl φ (𝟙 _) w
    IsFusedFirst O φ E (upperFunctor.map k) ∧ IsFusedFirst O φ E₂ (lowerFunctor.map k) ∧
      IsHorizontalValue (O.leftFusion D K) (O.leftFusion D' K)
        (O.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A, B, D'⟩) φ)
        (SectorHom.id ⟨B, C, E, E₂, K⟩) k.toCLM := by
  intro k
  refine ⟨?_, ?_, ?_⟩
  · have h := O.upper_whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D'⟩)
      (H := ⟨B, C, E, E₂, K⟩) (H' := ⟨B, C, E, E₂, K⟩) rfl rfl φ (𝟙 _) w
    exact h.symm ▸ O.isFusedFirst_compMap_id hs E w
  · have h := O.lower_whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D'⟩)
      (H := ⟨B, C, E, E₂, K⟩) (H' := ⟨B, C, E, E₂, K⟩) rfl rfl φ (𝟙 _) w
    exact h.symm ▸ O.isFusedFirst_compMap_id hs E₂ w
  · have h := O.isLeftWhiskerValue_whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D'⟩)
      (H := ⟨B, C, E, E₂, K⟩) (H' := ⟨B, C, E, E₂, K⟩) rfl rfl φ (𝟙 _) w
    unfold IsLeftWhiskerValue at h
    erw [castSectorHom_eq_self] at h
    exact h

end Operations

end FieldTheoryResults.ConformalNets

end
