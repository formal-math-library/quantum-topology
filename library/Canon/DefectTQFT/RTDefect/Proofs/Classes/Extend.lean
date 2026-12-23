/-
Defect theories supported on the labels of a set.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Classes.Ideal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Defect theories supported on a set of labels

A theory on the defect surfaces and cobordisms with labels in a set extends by zero to a defect
theory: a surface with another label gets the zero space.

## Main definitions and results

* `FieldTheoryResults.RTDefect.TheoryOn k D Q`: theories on the surfaces and cobordisms with labels in `Q`.
* `FieldTheoryResults.RTDefect.TheoryOn.extend`: the extension by zero.
* `FieldTheoryResults.RTDefect.TheoryOn.extendIso`, `FieldTheoryResults.RTDefect.TheoryOn.extendMap_eq`,
  `FieldTheoryResults.RTDefect.TheoryOn.extendMap_eq_zero`: it is the given theory there and zero elsewhere.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect
open DefectTQFT.RTDefect.DefectSurface

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable (k : Type v) [Field k] (D : DefectData.{u} 3) (Q : (Σ i, D.Label i) → Prop)

/-- A defect theory on the surfaces and cobordisms whose labels lie in `Q`. -/
structure TheoryOn where
  /-- The space of a surface with labels in `Q`. -/
  obj : ∀ S : DefectSurface D, UsesOnly Q S.shape.complex → ModuleCat.{v} k
  /-- The map of a cobordism with labels in `Q`. -/
  map : ∀ {S T : DefectSurface D} (hS : UsesOnly Q S.shape.complex)
    (hT : UsesOnly Q T.shape.complex) (M : DefectCobordism S T),
    UsesOnly Q M.shape.complex → (obj S hS ⟶ obj T hT)
  /-- The isomorphism of a disjoint union. -/
  μ : ∀ {S T U : DefectSurface D}, IsSum S T U → ∀ (hS : UsesOnly Q S.shape.complex)
    (hT : UsesOnly Q T.shape.complex) (hU : UsesOnly Q U.shape.complex),
      obj S hS ⊗ obj T hT ≅ obj U hU
  /-- The isomorphism of an empty surface. -/
  ε : ∀ {U : DefectSurface D}, IsEmptySurface U → ∀ hU : UsesOnly Q U.shape.complex,
    𝟙_ (ModuleCat.{v} k) ≅ obj U hU
  map_comp : ∀ {S T U : DefectSurface D} (hS : UsesOnly Q S.shape.complex)
    (hT : UsesOnly Q T.shape.complex) (hU : UsesOnly Q U.shape.complex)
    (M : DefectCobordism S T) (M' : DefectCobordism T U) (X : DefectCobordism S U)
    (hM : UsesOnly Q M.shape.complex) (hM' : UsesOnly Q M'.shape.complex)
    (hX : UsesOnly Q X.shape.complex), DefectCobordism.IsGluing M M' X →
      map hS hU X hX = map hS hT M hM ≫ map hT hU M' hM'
  map_congr : ∀ {S T : DefectSurface D} (hS : UsesOnly Q S.shape.complex)
    (hT : UsesOnly Q T.shape.complex) (M M' : DefectCobordism S T)
    (hM : UsesOnly Q M.shape.complex) (hM' : UsesOnly Q M'.shape.complex),
    M.IsEquivalent M' → map hS hT M hM = map hS hT M' hM'
  map_id : ∀ (S : DefectSurface D) (hS : UsesOnly Q S.shape.complex) (I : DefectCobordism S S)
    (hI : UsesOnly Q I.shape.complex), I.IsRenaming id → map hS hS I hI = 𝟙 (obj S hS)
  μ_natural : ∀ {S S' T T' U U' : DefectSurface D} (hU : IsSum S T U) (hU' : IsSum S' T' U')
    (qS : UsesOnly Q S.shape.complex) (qS' : UsesOnly Q S'.shape.complex)
    (qT : UsesOnly Q T.shape.complex) (qT' : UsesOnly Q T'.shape.complex)
    (qU : UsesOnly Q U.shape.complex) (qU' : UsesOnly Q U'.shape.complex)
    (M : DefectCobordism S S') (M' : DefectCobordism T T') (X : DefectCobordism U U')
    (hM : UsesOnly Q M.shape.complex) (hM' : UsesOnly Q M'.shape.complex)
    (hX : UsesOnly Q X.shape.complex), DefectCobordism.IsUnion M M' X →
      (map qS qS' M hM ⊗ₘ map qT qT' M' hM') ≫ (μ hU' qS' qT' qU').hom =
        (μ hU qS qT qU).hom ≫ map qU qU' X hX
  associativity : ∀ {R S T RS ST L L' : DefectSurface D} (hRS : IsSum R S RS) (hL : IsSum RS T L)
    (hST : IsSum S T ST) (hL' : IsSum R ST L') (qR : UsesOnly Q R.shape.complex)
    (qS : UsesOnly Q S.shape.complex) (qT : UsesOnly Q T.shape.complex)
    (qRS : UsesOnly Q RS.shape.complex) (qST : UsesOnly Q ST.shape.complex)
    (qL : UsesOnly Q L.shape.complex) (qL' : UsesOnly Q L'.shape.complex)
    (A : DefectCobordism L L') (hA : UsesOnly Q A.shape.complex), A.IsRenaming assocRename →
      (μ hRS qR qS qRS).hom ▷ obj T qT ≫ (μ hL qRS qT qL).hom ≫ map qL qL' A hA =
        (α_ (obj R qR) (obj S qS) (obj T qT)).hom ≫ obj R qR ◁ (μ hST qS qT qST).hom ≫
          (μ hL' qR qST qL').hom
  left_unitality : ∀ {E S U : DefectSurface D} (hE : IsEmptySurface E) (hU : IsSum E S U)
    (qE : UsesOnly Q E.shape.complex) (qS : UsesOnly Q S.shape.complex)
    (qU : UsesOnly Q U.shape.complex) (A : DefectCobordism U S)
    (hA : UsesOnly Q A.shape.complex), A.IsRenaming (fun v => v / 2) →
      (λ_ (obj S qS)).hom = (ε hE qE).hom ▷ obj S qS ≫ (μ hU qE qS qU).hom ≫ map qU qS A hA
  right_unitality : ∀ {E S U : DefectSurface D} (hE : IsEmptySurface E) (hU : IsSum S E U)
    (qE : UsesOnly Q E.shape.complex) (qS : UsesOnly Q S.shape.complex)
    (qU : UsesOnly Q U.shape.complex) (A : DefectCobordism U S)
    (hA : UsesOnly Q A.shape.complex), A.IsRenaming (fun v => v / 2) →
      (ρ_ (obj S qS)).hom = obj S qS ◁ (ε hE qE).hom ≫ (μ hU qS qE qU).hom ≫ map qU qS A hA
  braided : ∀ {S T U U' : DefectSurface D} (hU : IsSum S T U) (hU' : IsSum T S U')
    (qS : UsesOnly Q S.shape.complex) (qT : UsesOnly Q T.shape.complex)
    (qU : UsesOnly Q U.shape.complex) (qU' : UsesOnly Q U'.shape.complex)
    (B : DefectCobordism U U') (hB : UsesOnly Q B.shape.complex), B.IsRenaming swapRename →
      (μ hU qS qT qU).hom ≫ map qU qU' B hB =
        (β_ (obj S qS) (obj T qT)).hom ≫ (μ hU' qT qS qU').hom
  finite : ∀ S hS, Module.Finite k (obj S hS)

section Cancel

variable {V : Type*} [Category V] [MonoidalCategory V]

/-- An isomorphism and its inverse cancel after a whiskering on the right. -/
@[reassoc]
theorem whiskerRight_tensor_inv {A B C C' X Y : V} (f : A ⟶ B) (g : B ⟶ C) (i : C' ≅ C)
    (e : X ⟶ Y) : (f ≫ g ≫ i.inv) ▷ X ≫ (i.hom ⊗ₘ e) = (f ⊗ₘ e) ≫ g ▷ Y := by
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  simp

/-- An isomorphism and its inverse cancel after a whiskering on the left. -/
@[reassoc]
theorem whiskerLeft_tensor_inv {A B C C' X Y : V} (f : A ⟶ B) (g : B ⟶ C) (i : C' ≅ C)
    (e : X ⟶ Y) : X ◁ (f ≫ g ≫ i.inv) ≫ (e ⊗ₘ i.hom) = (e ⊗ₘ f) ≫ Y ◁ g := by
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  simp

end Cancel

namespace TheoryOn

variable {k D Q} (Z : TheoryOn k D Q)

/-- The space of the extension: the families over the proofs that the labels lie in `Q`, so the
given space or zero. -/
def extendObj (S : DefectSurface D) : ModuleCat.{v} k :=
  ModuleCat.of k ((h : PLift (UsesOnly Q S.shape.complex)) → Z.obj S h.down)

/-- On a surface with labels in `Q` the extension is the given space. -/
def extendIso {S : DefectSurface D} (h : UsesOnly Q S.shape.complex) :
    Z.extendObj S ≅ Z.obj S h :=
  haveI : Unique (PLift (UsesOnly Q S.shape.complex)) := ⟨⟨⟨h⟩⟩, fun _ => rfl⟩
  (LinearEquiv.piUnique k
    fun h' : PLift (UsesOnly Q S.shape.complex) => Z.obj S h'.down).toModuleIso

/-- Elsewhere it is zero. -/
theorem isZero_extendObj {S : DefectSurface D} (h : ¬ UsesOnly Q S.shape.complex) :
    Limits.IsZero (Z.extendObj S) :=
  @ModuleCat.isZero_of_subsingleton _ _ (Z.extendObj S)
    ⟨fun _ _ => funext fun h' => absurd h'.down h⟩

open Classical in
/-- The map of the extension. -/
def extendMap {S T : DefectSurface D} (M : DefectCobordism S T) :
    Z.extendObj S ⟶ Z.extendObj T :=
  if h : UsesOnly Q M.shape.complex then
    (Z.extendIso (usesOnly_ends M.shape.hasEnds h).1).hom ≫
      Z.map (usesOnly_ends M.shape.hasEnds h).1 (usesOnly_ends M.shape.hasEnds h).2 M h ≫
        (Z.extendIso (usesOnly_ends M.shape.hasEnds h).2).inv
  else 0

/-- On a cobordism with labels in `Q` the extension is the given map. -/
theorem extendMap_eq {S T : DefectSurface D} {M : DefectCobordism S T}
    (h : UsesOnly Q M.shape.complex) (hS : UsesOnly Q S.shape.complex)
    (hT : UsesOnly Q T.shape.complex) :
    Z.extendMap M = (Z.extendIso hS).hom ≫ Z.map hS hT M h ≫ (Z.extendIso hT).inv :=
  dif_pos h

/-- Elsewhere the map is zero. -/
theorem extendMap_eq_zero {S T : DefectSurface D} {M : DefectCobordism S T}
    (h : ¬ UsesOnly Q M.shape.complex) : Z.extendMap M = 0 :=
  dif_neg h

/-- A tensor product with a zero space is zero. -/
theorem isZero_tensor {X Y : ModuleCat.{v} k} (h : Limits.IsZero X ∨ Limits.IsZero Y) :
    Limits.IsZero (X ⊗ Y) := by
  rw [Limits.IsZero.iff_id_eq_zero, ← MonoidalCategory.id_tensorHom_id]
  rcases h with h | h
  · rw [h.eq_of_src (𝟙 X) 0, MonoidalPreadditive.zero_tensor]
  · rw [h.eq_of_src (𝟙 Y) 0, MonoidalPreadditive.tensor_zero]

open Classical in
/-- The isomorphism of a disjoint union in the extension. -/
def extendμ {S T U : DefectSurface D} (h : IsSum S T U) :
    Z.extendObj S ⊗ Z.extendObj T ≅ Z.extendObj U :=
  if hU : UsesOnly Q U.shape.complex then
    ((Z.extendIso ((usesOnly_isSum_iff h).1 hU).1) ⊗ᵢ
      (Z.extendIso ((usesOnly_isSum_iff h).1 hU).2)) ≪≫
        Z.μ h ((usesOnly_isSum_iff h).1 hU).1 ((usesOnly_isSum_iff h).1 hU).2 hU ≪≫
          (Z.extendIso hU).symm
  else (isZero_tensor (((not_and_or).1 fun hh => hU ((usesOnly_isSum_iff h).2 hh)).imp
    Z.isZero_extendObj Z.isZero_extendObj)).iso (Z.isZero_extendObj hU)

/-- On labels in `Q` the extended isomorphism of a union is the given one. -/
theorem extendμ_hom {S T U : DefectSurface D} (h : IsSum S T U)
    (hS : UsesOnly Q S.shape.complex) (hT : UsesOnly Q T.shape.complex)
    (hU : UsesOnly Q U.shape.complex) :
    (Z.extendμ h).hom = ((Z.extendIso hS).hom ⊗ₘ (Z.extendIso hT).hom) ≫ (Z.μ h hS hT hU).hom ≫
      (Z.extendIso hU).inv := by
  rw [extendμ, dif_pos hU]
  rfl

/-- The isomorphism of an empty surface in the extension. -/
def extendε {U : DefectSurface D} (h : IsEmptySurface U) :
    𝟙_ (ModuleCat.{v} k) ≅ Z.extendObj U :=
  Z.ε h (usesOnly_isEmptySurface h) ≪≫ (Z.extendIso (usesOnly_isEmptySurface h)).symm

/-- **The extension by zero** of a theory on a set of labels. -/
def extend : DefectTheory k D where
  obj := Z.extendObj
  map := Z.extendMap
  μ := Z.extendμ
  ε := Z.extendε
  map_comp {S T U} M M' X h := by
    by_cases hX : UsesOnly Q X.shape.complex
    · obtain ⟨hM, hM'⟩ := (usesOnly_isGluing_iff h).1 hX
      obtain ⟨hS, hT⟩ := usesOnly_ends M.shape.hasEnds hM
      have hU := (usesOnly_ends M'.shape.hasEnds hM').2
      rw [Z.extendMap_eq hX hS hU, Z.extendMap_eq hM hS hT, Z.extendMap_eq hM' hT hU,
        Z.map_comp hS hT hU M M' X hM hM' hX h]
      simp
    · rw [Z.extendMap_eq_zero hX]
      rcases not_and_or.1 fun hh => hX ((usesOnly_isGluing_iff h).2 hh) with h' | h'
      · rw [Z.extendMap_eq_zero h', Limits.zero_comp]
      · rw [Z.extendMap_eq_zero h', Limits.comp_zero]
  map_congr {S T} M M' h := by
    by_cases hM : UsesOnly Q M.shape.complex
    · obtain ⟨hS, hT⟩ := usesOnly_ends M.shape.hasEnds hM
      have hM' := (usesOnly_of_isEquivalent h).1 hM
      rw [Z.extendMap_eq hM hS hT, Z.extendMap_eq hM' hS hT, Z.map_congr hS hT M M' hM hM' h]
    · rw [Z.extendMap_eq_zero hM,
        Z.extendMap_eq_zero fun h' => hM ((usesOnly_of_isEquivalent h).2 h')]
  map_id S I h := by
    by_cases hS : UsesOnly Q S.shape.complex
    · have hI := usesOnly_isRenaming h hS hS
      rw [Z.extendMap_eq hI hS hS, Z.map_id S hS I hI h]
      simp
    · exact (Z.isZero_extendObj hS).eq_of_src _ _
  μ_natural {S S' T T' U U'} hU hU' M M' X h := by
    by_cases hX : UsesOnly Q X.shape.complex
    · obtain ⟨qU, qU'⟩ := usesOnly_ends X.shape.hasEnds hX
      obtain ⟨hM, hM'⟩ := (usesOnly_isUnion_iff hU hU' h).1 hX
      obtain ⟨qS, qS'⟩ := usesOnly_ends M.shape.hasEnds hM
      obtain ⟨qT, qT'⟩ := usesOnly_ends M'.shape.hasEnds hM'
      rw [Z.extendμ_hom hU qS qT qU, Z.extendμ_hom hU' qS' qT' qU', Z.extendMap_eq hX qU qU',
        Z.extendMap_eq hM qS qS', Z.extendMap_eq hM' qT qT']
      simp only [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.inv_hom_id,
        Iso.inv_hom_id_assoc, Category.comp_id]
      rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc,
        reassoc_of% Z.μ_natural hU hU' qS qS' qT qT' qU qU' M M' X hM hM' hX h]
    · rw [Z.extendMap_eq_zero hX, Limits.comp_zero]
      rcases not_and_or.1 fun hh => hX ((usesOnly_isUnion_iff hU hU' h).2 hh) with h' | h'
      · rw [Z.extendMap_eq_zero h', MonoidalPreadditive.zero_tensor, Limits.zero_comp]
      · rw [Z.extendMap_eq_zero h', MonoidalPreadditive.tensor_zero, Limits.zero_comp]
  associativity {R S T RS ST L L'} hRS hL hST hL' A h := by
    by_cases hh : UsesOnly Q R.shape.complex ∧ UsesOnly Q S.shape.complex ∧
        UsesOnly Q T.shape.complex
    · obtain ⟨qR, qS, qT⟩ := hh
      have qRS := (usesOnly_isSum_iff hRS).2 ⟨qR, qS⟩
      have qST := (usesOnly_isSum_iff hST).2 ⟨qS, qT⟩
      have qL := (usesOnly_isSum_iff hL).2 ⟨qRS, qT⟩
      have qL' := (usesOnly_isSum_iff hL').2 ⟨qR, qST⟩
      have hA := usesOnly_isRenaming h qL qL'
      rw [Z.extendμ_hom hRS qR qS qRS, Z.extendμ_hom hL qRS qT qL, Z.extendμ_hom hST qS qT qST,
        Z.extendμ_hom hL' qR qST qL', Z.extendMap_eq hA qL qL']
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [whiskerRight_tensor_inv_assoc, whiskerLeft_tensor_inv_assoc,
        ← MonoidalCategory.associator_naturality_assoc,
        reassoc_of% Z.associativity hRS hL hST hL' qR qS qT qRS qST qL qL' A hA h]
    · refine (isZero_tensor ?_).eq_of_src _ _
      rcases not_and_or.1 hh with h' | h'
      · exact Or.inl (isZero_tensor (Or.inl (Z.isZero_extendObj h')))
      rcases not_and_or.1 h' with h' | h'
      · exact Or.inl (isZero_tensor (Or.inr (Z.isZero_extendObj h')))
      · exact Or.inr (Z.isZero_extendObj h')
  left_unitality {E S U} hE hU A h := by
    by_cases qS : UsesOnly Q S.shape.complex
    · have qE := usesOnly_isEmptySurface (Q := Q) hE
      have qU := (usesOnly_isSum_iff hU).2 ⟨qE, qS⟩
      have hA := usesOnly_isRenaming h qU qS
      rw [Z.extendμ_hom hU qE qS qU, Z.extendMap_eq hA qU qS, extendε, Iso.trans_hom, Iso.symm_hom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
        Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp,
        MonoidalCategory.tensorHom_def', Category.assoc,
        ← reassoc_of% Z.left_unitality hE hU qE qS qU A hA h]
      simp
    · exact (isZero_tensor (Or.inr (Z.isZero_extendObj qS))).eq_of_src _ _
  right_unitality {E S U} hE hU A h := by
    by_cases qS : UsesOnly Q S.shape.complex
    · have qE := usesOnly_isEmptySurface (Q := Q) hE
      have qU := (usesOnly_isSum_iff hU).2 ⟨qS, qE⟩
      have hA := usesOnly_isRenaming h qU qS
      rw [Z.extendμ_hom hU qS qE qU, Z.extendMap_eq hA qU qS, extendε, Iso.trans_hom, Iso.symm_hom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
        Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp,
        MonoidalCategory.tensorHom_def, Category.assoc,
        ← reassoc_of% Z.right_unitality hE hU qE qS qU A hA h]
      simp
    · exact (isZero_tensor (Or.inl (Z.isZero_extendObj qS))).eq_of_src _ _
  braided {S T U U'} hU hU' B h := by
    by_cases hh : UsesOnly Q S.shape.complex ∧ UsesOnly Q T.shape.complex
    · obtain ⟨qS, qT⟩ := hh
      have qU := (usesOnly_isSum_iff hU).2 ⟨qS, qT⟩
      have qU' := (usesOnly_isSum_iff hU').2 ⟨qT, qS⟩
      have hB := usesOnly_isRenaming h qU qU'
      rw [Z.extendμ_hom hU qS qT qU, Z.extendμ_hom hU' qT qS qU', Z.extendMap_eq hB qU qU']
      simp [reassoc_of% Z.braided hU hU' qS qT qU qU' B hB h]
    · refine (isZero_tensor ?_).eq_of_src _ _
      exact (not_and_or.1 hh).imp Z.isZero_extendObj Z.isZero_extendObj
  finite S := by
    by_cases hS : UsesOnly Q S.shape.complex
    · have := Z.finite S hS
      exact Module.Finite.equiv (Z.extendIso hS).toLinearEquiv.symm
    · have := ModuleCat.subsingleton_of_isZero (Z.isZero_extendObj hS)
      infer_instance

end TheoryOn

end FieldTheoryResults.RTDefect

end
