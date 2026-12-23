/-
The kernel of a model of a symmetric monoidal presentation: the classes of the unitor symbols
are adjoint equivalences.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.Kernel

/-!
# The unitors of the kernel of a model

For a model `φ` of a symmetric monoidal presentation, the classes of the symbols `ℓ` and `r`
under the kernel of `φ`, with their formal inverses, units, counits and naturality cells, are
adjoint equivalences: each law holds among the values, where it is a law of the left unitor of
the target, respectively of the reverse of its right unitor.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section

variable {M : Type*} [Bicategory M] (T : M × M ⥤ᵖ M) (u : M)

/-- The comparison cell of `u ⊗ -` at an identity is that of `⊗` at the pair of identities. -/
theorem sectR_comp_mapId (a : M) :
    ((Prod.sectR u M).toPseudofunctor.comp T).mapId a = T.mapId (u, a) := by
  have h : ((Prod.sectR u M).mapId a).hom = 𝟙 _ :=
    congrArg Iso.hom (((Prod.sectR u M).mapId_eq_eqToIso a).trans (eqToIso_refl _))
  refine Iso.ext ?_
  change T.map₂ ((Prod.sectR u M).mapId a).hom ≫ _ = _
  rw [h]
  erw [PrelaxFunctor.map₂_id, Category.id_comp]
  rfl

/-- The comparison cell of `- ⊗ u` at an identity is that of `⊗` at the pair of identities. -/
theorem sectL_comp_mapId (a : M) :
    ((Prod.sectL M u).toPseudofunctor.comp T).mapId a = T.mapId (a, u) := by
  have h : ((Prod.sectL M u).mapId a).hom = 𝟙 _ :=
    congrArg Iso.hom (((Prod.sectL M u).mapId_eq_eqToIso a).trans (eqToIso_refl _))
  refine Iso.ext ?_
  change T.map₂ ((Prod.sectL M u).mapId a).hom ≫ _ = _
  rw [h]
  erw [PrelaxFunctor.map₂_id, Category.id_comp]
  rfl

end

namespace SymmetricMonoidalPresentation

namespace Model

open SymmetricMonoidalComputad

attribute [local implicit_reducible] Carrier

variable {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w, v, u₁}} {φ : P.Model N}
  {h₁ : Laws₁ φ.ker} {h₂ : Laws₂ h₁}

section Functors

variable {a b c : Carrier φ.ker h₁}

/-- The value of `1 ⊗ f`. -/
@[simp]
theorem sentence_sectR_comp_map (f : a ⟶ b) :
    φ.sentence (((Prod.sectR (B := Carrier φ.ker h₁) FreeMonoidalCategory.unit
      (Carrier φ.ker h₁)).toPseudofunctor.comp (tensor h₂)).map f) =
      ((Prod.sectR N.monoidal.tensorUnit.unit N.carrier).toPseudofunctor.comp
        N.monoidal.tensor).map (φ.sentence f) :=
  rfl

/-- The value of `f ⊗ 1`. -/
@[simp]
theorem sentence_sectL_comp_map (f : a ⟶ b) :
    φ.sentence (((Prod.sectL (Carrier φ.ker h₁) (C := Carrier φ.ker h₁)
      FreeMonoidalCategory.unit).toPseudofunctor.comp (tensor h₂)).map f) =
      ((Prod.sectL N.carrier N.monoidal.tensorUnit.unit).toPseudofunctor.comp
        N.monoidal.tensor).map (φ.sentence f) :=
  rfl

/-- The value of `1 ⊗ η`. -/
@[simp]
theorem kerVal_sectR_comp_map₂ {f g : a ⟶ b} (η : f ⟶ g) :
    φ.kerVal (((Prod.sectR (B := Carrier φ.ker h₁) FreeMonoidalCategory.unit
      (Carrier φ.ker h₁)).toPseudofunctor.comp (tensor h₂)).map₂ η) =
      ((Prod.sectR N.monoidal.tensorUnit.unit N.carrier).toPseudofunctor.comp
        N.monoidal.tensor).map₂ (φ.kerVal η) := by
  obtain ⟨p⟩ := η
  rfl

/-- The value of `η ⊗ 1`. -/
@[simp]
theorem kerVal_sectL_comp_map₂ {f g : a ⟶ b} (η : f ⟶ g) :
    φ.kerVal (((Prod.sectL (Carrier φ.ker h₁) (C := Carrier φ.ker h₁)
      FreeMonoidalCategory.unit).toPseudofunctor.comp (tensor h₂)).map₂ η) =
      ((Prod.sectL N.carrier N.monoidal.tensorUnit.unit).toPseudofunctor.comp
        N.monoidal.tensor).map₂ (φ.kerVal η) := by
  obtain ⟨p⟩ := η
  rfl

/-- The value of the comparison cell of `1 ⊗ -` at an identity. -/
@[simp]
theorem kerValIso_sectR_comp_mapId (a : Carrier φ.ker h₁) :
    φ.kerValIso (((Prod.sectR (B := Carrier φ.ker h₁) FreeMonoidalCategory.unit
      (Carrier φ.ker h₁)).toPseudofunctor.comp (tensor h₂)).mapId a) =
      ((Prod.sectR N.monoidal.tensorUnit.unit N.carrier).toPseudofunctor.comp
        N.monoidal.tensor).mapId (φ.word a) := by
  rw [sectR_comp_mapId, sectR_comp_mapId]
  rfl

/-- The value of the comparison cell of `- ⊗ 1` at an identity. -/
@[simp]
theorem kerValIso_sectL_comp_mapId (a : Carrier φ.ker h₁) :
    φ.kerValIso (((Prod.sectL (Carrier φ.ker h₁) (C := Carrier φ.ker h₁)
      FreeMonoidalCategory.unit).toPseudofunctor.comp (tensor h₂)).mapId a) =
      ((Prod.sectL N.carrier N.monoidal.tensorUnit.unit).toPseudofunctor.comp
        N.monoidal.tensor).mapId (φ.word a) := by
  rw [sectL_comp_mapId, sectL_comp_mapId]
  rfl

/-- The value of the comparison cell of `1 ⊗ -` at a composite. -/
@[simp]
theorem kerValIso_sectR_comp_mapComp (f : a ⟶ b) (g : b ⟶ c) :
    φ.kerValIso (((Prod.sectR (B := Carrier φ.ker h₁) FreeMonoidalCategory.unit
      (Carrier φ.ker h₁)).toPseudofunctor.comp (tensor h₂)).mapComp f g) =
      ((Prod.sectR N.monoidal.tensorUnit.unit N.carrier).toPseudofunctor.comp
        N.monoidal.tensor).mapComp (φ.sentence f) (φ.sentence g) :=
  Iso.ext rfl

/-- The value of the comparison cell of `- ⊗ 1` at a composite. -/
@[simp]
theorem kerValIso_sectL_comp_mapComp (f : a ⟶ b) (g : b ⟶ c) :
    φ.kerValIso (((Prod.sectL (Carrier φ.ker h₁) (C := Carrier φ.ker h₁)
      FreeMonoidalCategory.unit).toPseudofunctor.comp (tensor h₂)).mapComp f g) =
      ((Prod.sectL N.carrier N.monoidal.tensorUnit.unit).toPseudofunctor.comp
        N.monoidal.tensor).mapComp (φ.sentence f) (φ.sentence g) :=
  Iso.ext rfl

/-- The value of a 2-cell under the identity homomorphism. -/
@[simp]
theorem kerVal_id_map₂ {f g : a ⟶ b} (η : f ⟶ g) :
    φ.kerVal ((Pseudofunctor.id (Carrier φ.ker h₁)).map₂ η) =
      (Pseudofunctor.id N.carrier).map₂ (φ.kerVal η) :=
  rfl

/-- The value of the comparison cell of the identity homomorphism at an identity. -/
@[simp]
theorem kerValIso_id_mapId (a : Carrier φ.ker h₁) :
    φ.kerValIso ((Pseudofunctor.id (Carrier φ.ker h₁)).mapId a) =
      (Pseudofunctor.id N.carrier).mapId (φ.word a) :=
  rfl

/-- The value of the comparison cell of the identity homomorphism at a composite. -/
@[simp]
theorem kerValIso_id_mapComp (f : a ⟶ b) (g : b ⟶ c) :
    φ.kerValIso ((Pseudofunctor.id (Carrier φ.ker h₁)).mapComp f g) =
      (Pseudofunctor.id N.carrier).mapComp (φ.sentence f) (φ.sentence g) :=
  rfl

end Functors

section Unitors

variable {a b c : Carrier φ.ker h₁}

set_option maxHeartbeats 1600000 in
/-- The classes of the symbols `ℓ`, with their formal inverses, units, counits and the classes
of the symbols `ℓ_f`, form an adjoint equivalence in the kernel of a model. -/
theorem laws₃_ker_leftUnitor (h₂ : Laws₂ h₁) :
    SymbolEquivLaws
      (F := (Prod.sectR (B := Carrier φ.ker h₁) .unit
        (Carrier φ.ker h₁)).toPseudofunctor.comp (tensor h₂))
      (K := Pseudofunctor.id (Carrier φ.ker h₁)) (fun a => BinaryWord₁.Symbol.leftUnitor a)
      (fun _ _ f => Iso.symm (symIso h₁ (BinaryWord₂.Symbol.leftUnitNat f))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a b f g η
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom,
      kerVal_sectR_comp_map₂, kerVal_id_map₂]
    exact N.monoidal.tensorUnit.leftUnitor.hom.naturality_naturality (φ.kerVal η)
  · intro a
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerVal_inv,
      kerValIso_leftUnitor, kerValIso_rightUnitor, kerValIso_sectR_comp_mapId,
      kerValIso_id_mapId]
    exact N.monoidal.tensorUnit.leftUnitor.hom.naturality_id (φ.word a)
  · intro a b c f g
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerVal_inv,
      kerValIso_associator, kerValIso_sectR_comp_mapComp, kerValIso_id_mapComp]
    exact N.monoidal.tensorUnit.leftUnitor.hom.naturality_comp (φ.sentence f) (φ.sentence g)
  · intro a b f g η
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom,
      kerVal_sectR_comp_map₂, kerVal_id_map₂, kerValIso_mateNat]
    have h := N.monoidal.tensorUnit.leftUnitor.inv.naturality_naturality (φ.kerVal η)
    simp only [Equivalence.inv_naturality_eq_mateNatIso] at h
    exact h
  · intro a
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerVal_inv,
      kerValIso_leftUnitor, kerValIso_rightUnitor, kerValIso_sectR_comp_mapId,
      kerValIso_id_mapId, kerValIso_mateNat]
    have h := N.monoidal.tensorUnit.leftUnitor.inv.naturality_id (φ.word a)
    simp only [Equivalence.inv_naturality_eq_mateNatIso] at h
    exact h
  · intro a b c f g
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerVal_inv,
      kerValIso_associator, kerValIso_sectR_comp_mapComp, kerValIso_id_mapComp,
      kerValIso_mateNat]
    have h := N.monoidal.tensorUnit.leftUnitor.inv.naturality_comp (φ.sentence f) (φ.sentence g)
    simp only [Equivalence.inv_naturality_eq_mateNatIso] at h
    exact h
  · intro a b f
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom,
      kerValIso_pasteNat, kerValIso_idNat, kerValIso_mateNat]
    have h := N.monoidal.tensorUnit.leftUnitor.adjointEquivalenceLaws.2.2.1 (φ.sentence f)
    simp only [Equivalence.inv_naturality_eq_mateNatIso] at h
    exact h
  · intro a b f
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom,
      kerValIso_pasteNat, kerValIso_idNat, kerValIso_mateNat]
    have h := N.monoidal.tensorUnit.leftUnitor.adjointEquivalenceLaws.2.2.2.1 (φ.sentence f)
    simp only [Equivalence.inv_naturality_eq_mateNatIso] at h
    exact h
  · intro a
    apply φ.kerValIso_injective
    simp only [kerValIso_leftZigzagIso, kerValIso_trans, kerValIso_symm, kerValIso_leftUnitor,
      kerValIso_rightUnitor]
    exact N.monoidal.tensorUnit.leftUnitor.adjointEquivalenceLaws.2.2.2.2 (φ.word a)

set_option maxHeartbeats 1600000 in
/-- The classes of the symbols `r`, with their formal inverses, units, counits and the classes
of the symbols `r_f`, form an adjoint equivalence in the kernel of a model. -/
theorem laws₃_ker_rightUnitor (h₂ : Laws₂ h₁) :
    SymbolEquivLaws (F := Pseudofunctor.id (Carrier φ.ker h₁))
      (K := (Prod.sectL (Carrier φ.ker h₁) (C := Carrier φ.ker h₁)
        .unit).toPseudofunctor.comp (tensor h₂))
      (fun a => BinaryWord₁.Symbol.rightUnitor a)
      (fun _ _ f => Iso.symm (symIso h₁ (BinaryWord₂.Symbol.rightUnitNat f))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a b f g η
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom,
      kerVal_sectL_comp_map₂, kerVal_id_map₂]
    exact N.monoidal.tensorUnit.rightUnitor.reverse.hom.naturality_naturality (φ.kerVal η)
  · intro a
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerVal_inv,
      kerValIso_leftUnitor, kerValIso_rightUnitor, kerValIso_sectL_comp_mapId,
      kerValIso_id_mapId]
    exact N.monoidal.tensorUnit.rightUnitor.reverse.hom.naturality_id (φ.word a)
  · intro a b c f g
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerVal_inv,
      kerValIso_associator, kerValIso_sectL_comp_mapComp, kerValIso_id_mapComp]
    exact N.monoidal.tensorUnit.rightUnitor.reverse.hom.naturality_comp (φ.sentence f)
      (φ.sentence g)
  · intro a b f g η
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom,
      kerVal_sectL_comp_map₂, kerVal_id_map₂, kerValIso_mateNat]
    have h := N.monoidal.tensorUnit.rightUnitor.reverse.inv.naturality_naturality (φ.kerVal η)
    simp only [Equivalence.inv_naturality_eq_mateNatIso] at h
    exact h
  · intro a
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerVal_inv,
      kerValIso_leftUnitor, kerValIso_rightUnitor, kerValIso_sectL_comp_mapId,
      kerValIso_id_mapId, kerValIso_mateNat]
    have h := N.monoidal.tensorUnit.rightUnitor.reverse.inv.naturality_id (φ.word a)
    simp only [Equivalence.inv_naturality_eq_mateNatIso] at h
    exact h
  · intro a b c f g
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerVal_inv,
      kerValIso_associator, kerValIso_sectL_comp_mapComp, kerValIso_id_mapComp,
      kerValIso_mateNat]
    have h := N.monoidal.tensorUnit.rightUnitor.reverse.inv.naturality_comp (φ.sentence f)
      (φ.sentence g)
    simp only [Equivalence.inv_naturality_eq_mateNatIso] at h
    exact h
  · intro a b f
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom,
      kerValIso_pasteNat, kerValIso_idNat, kerValIso_mateNat]
    have h := N.monoidal.tensorUnit.rightUnitor.reverse.adjointEquivalenceLaws.2.2.1
      (φ.sentence f)
    simp only [Equivalence.inv_naturality_eq_mateNatIso] at h
    exact h
  · intro a b f
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom,
      kerValIso_pasteNat, kerValIso_idNat, kerValIso_mateNat]
    have h := N.monoidal.tensorUnit.rightUnitor.reverse.adjointEquivalenceLaws.2.2.2.1
      (φ.sentence f)
    simp only [Equivalence.inv_naturality_eq_mateNatIso] at h
    exact h
  · intro a
    apply φ.kerValIso_injective
    simp only [kerValIso_leftZigzagIso, kerValIso_trans, kerValIso_symm, kerValIso_leftUnitor,
      kerValIso_rightUnitor]
    exact N.monoidal.tensorUnit.rightUnitor.reverse.adjointEquivalenceLaws.2.2.2.2 (φ.word a)

end Unitors

end Model

end SymmetricMonoidalPresentation

end CategoryTheory.Bicategory
