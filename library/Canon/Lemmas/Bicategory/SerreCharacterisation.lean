/-
The Serre automorphism is characterised by the right adjoint of the evaluation, and inverse to
the endomorphism characterised in the same way by the left adjoint.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FullyDualizableObject
import Canon.CategoryTheory.Bicategory.Monoidal.SerreAutomorphism
import Canon.Lemmas.Bicategory.HomotopyCategoryMonoidal
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The characterisation of the Serre automorphism

Let `(X, X^∨, ev, coev)` be a dual pair in a symmetric monoidal bicategory and write
`coev_X : 1 → X ⊗ X^∨` for the coevaluation followed by the braiding.  In the homotopy category,
`f ↦ (f ⊗ X^∨) ∘ coev_X` is a bijection from the endomorphisms of `X` to the morphisms
`1 → X ⊗ X^∨`, and the composite that defines the Serre automorphism, formed with `g` in place
of `ev^R`, is the preimage of `g`.

When `coev` has a right adjoint, the adjoints of the two cusp composites make `(X^∨, X)` a dual
pair with coevaluation `ev^R`; so the Serre automorphism is then an equivalence, and as the
composite formed with a left adjoint of `ev` is left adjoint to it, the two are mutually inverse.

## Main results

* `SymmetricCategory.coev_braiding_comp_whiskerRight`: the composite is the preimage.
* `AdjointDualPair.nonempty_coev_comp_serre_tensor_iso`: `(S ⊗ X^∨) ∘ coev_X ≅ ev^R`.
* `AdjointDualPair.nonempty_iso_serre`: this determines `S` up to an invertible 2-cell.
* `AdjointDualPair.isEquivalence_serre`: `S` is an equivalence.
* `AdjointDualPair.exists_inverse_of_leftAdjoint`: it has the inverse `T` with
  `(T ⊗ X^∨) ∘ coev_X ≅ ev^L`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory

section

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {L R : C} [ExactPairing R L]

/-- The composite that creates a pair `L ⊗ R` by `g`, interchanges the two copies of `L` and
evaluates is sent to `g` by `f ↦ (f ⊗ R) ∘ β ∘ η`. -/
theorem SymmetricCategory.coev_braiding_comp_whiskerRight (g : 𝟙_ C ⟶ L ⊗ R) :
    (η_ R L ≫ (β_ R L).hom) ≫
      ((ρ_ L).inv ≫ L ◁ g ≫ (α_ L L R).inv ≫ (β_ L L).hom ▷ R ≫ (α_ L L R).hom ≫
        L ◁ ε_ R L ≫ (ρ_ L).hom) ▷ R = g := by
  let _ : ExactPairing L R := BraidedCategory.exactPairing_swap R L
  have hS : (ρ_ L).inv ≫ L ◁ g ≫ (α_ L L R).inv ≫ (β_ L L).hom ▷ R ≫ (α_ L L R).hom ≫
      L ◁ ε_ R L ≫ (ρ_ L).hom =
      (λ_ L).inv ≫ (tensorRightHomEquiv (𝟙_ C) L R L).symm g := by
    show _ = (λ_ L).inv ≫ g ▷ L ≫ (α_ L R L).hom ≫ L ◁ ((β_ R L).hom ≫ ε_ R L) ≫ (ρ_ L).hom
    have h : (β_ L L).hom ▷ R ≫ (α_ L L R).hom =
        (α_ L L R).hom ≫ (β_ L (L ⊗ R)).hom ≫ (α_ L R L).hom ≫ L ◁ (β_ R L).hom := by
      rw [BraidedCategory.braiding_tensor_right_hom]
      simp [← MonoidalCategory.whiskerLeft_comp]
    rw [reassoc_of% h, Iso.inv_hom_id_assoc, BraidedCategory.braiding_naturality_right_assoc,
      braiding_tensorUnit_right_assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
  rw [hS]
  have key := (tensorRightHomEquiv (𝟙_ C) L R L).apply_symm_apply g
  generalize (tensorRightHomEquiv (𝟙_ C) L R L).symm g = f at key ⊢
  rw [← key]
  show _ = (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (η_ R L ≫ (β_ L R).inv) ≫ (α_ (𝟙_ C) L R).inv ≫ f ▷ R
  simp [← SymmetricCategory.braiding_swap_eq_inv_braiding L R,
    ← MonoidalCategory.unitors_inv_equal]

/-- `f ↦ (f ⊗ R) ∘ β ∘ η` is injective on the endomorphisms of `L`. -/
theorem SymmetricCategory.eq_of_coev_braiding_comp_whiskerRight_eq {f f' : L ⟶ L}
    (h : (η_ R L ≫ (β_ R L).hom) ≫ f ▷ R = (η_ R L ≫ (β_ R L).hom) ≫ f' ▷ R) : f = f' := by
  let _ : ExactPairing L R := BraidedCategory.exactPairing_swap R L
  have e : ∀ f : L ⟶ L, tensorRightHomEquiv (𝟙_ C) L R L ((λ_ L).hom ≫ f) =
      (η_ R L ≫ (β_ R L).hom) ≫ f ▷ R := by
    intro f
    show (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (η_ R L ≫ (β_ L R).inv) ≫ (α_ (𝟙_ C) L R).inv ≫
      ((λ_ L).hom ≫ f) ▷ R = _
    simp [← SymmetricCategory.braiding_swap_eq_inv_braiding L R,
      ← MonoidalCategory.unitors_inv_equal]
  exact (cancel_epi (λ_ L).hom).1 ((tensorRightHomEquiv (𝟙_ C) L R L).injective
    ((e f).trans (h.trans (e f').symm)))

/-- If `g : 1 → L ⊗ R` is the coevaluation of a second pairing, the preimage of `g` under
`f ↦ (f ⊗ R) ∘ β ∘ η` is an isomorphism. -/
theorem SymmetricCategory.isIso_of_coev_braiding_comp_eq {S : L ⟶ L} (P : ExactPairing L R)
    (h : (η_ R L ≫ (β_ R L).hom) ≫ S ▷ R = P.coevaluation') : IsIso S := by
  let _ := P
  have h' : (η_ R L ≫ (β_ R L).hom) ≫ S ▷ R = η_ L R := h
  let f := (tensorRightHomEquiv (𝟙_ C) L R L).symm (η_ R L ≫ (β_ R L).hom)
  have hU : η_ L R ≫ ((λ_ L).inv ≫ f) ▷ R = η_ R L ≫ (β_ R L).hom := by
    rw [← (tensorRightHomEquiv (𝟙_ C) L R L).apply_symm_apply (η_ R L ≫ (β_ R L).hom)]
    show _ = (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η_ L R ≫ (α_ (𝟙_ C) L R).inv ≫ f ▷ R
    simp [← MonoidalCategory.unitors_inv_equal]
  refine ⟨(λ_ L).inv ≫ f, ?_, ?_⟩
  · apply SymmetricCategory.eq_of_coev_braiding_comp_whiskerRight_eq (R := R)
    rw [MonoidalCategory.comp_whiskerRight, ← Category.assoc, h', MonoidalCategory.id_whiskerRight, Category.comp_id]
    exact hU
  · have e : η_ L R ≫ (((λ_ L).inv ≫ f) ≫ S) ▷ R = η_ L R := by
      rw [MonoidalCategory.comp_whiskerRight, reassoc_of% hU]
      simpa using h'
    have e' : ∀ a : L ⟶ L, η_ L R ≫ a ▷ R =
        tensorRightHomEquiv (𝟙_ C) L R L ((λ_ L).hom ≫ a) := by
      intro a
      show _ = (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η_ L R ≫ (α_ (𝟙_ C) L R).inv ≫ ((λ_ L).hom ≫ a) ▷ R
      simp [← MonoidalCategory.unitors_inv_equal]
    have e'' : η_ L R ≫ (𝟙 L) ▷ R = η_ L R := by simp
    exact (cancel_epi (λ_ L).hom).1 ((tensorRightHomEquiv (𝟙_ C) L R L).injective
      (((e' _).symm.trans (e.trans e''.symm)).trans (e' _)))

end

namespace Bicategory

/-- An equivalence with a chosen inverse has the inverse as a right adjoint. -/
theorem nonempty_adjunction_of_iso {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b}
    {g : b ⟶ a} (i : f ≫ g ≅ 𝟙 a) (j : g ≫ f ≅ 𝟙 b) : Nonempty (f ⊣ g) :=
  ⟨⟨(Equivalence.mkOfAdjointifyCounit i.symm j).unit.hom,
    (Equivalence.mkOfAdjointifyCounit i.symm j).counit.hom,
    (Equivalence.mkOfAdjointifyCounit i.symm j).left_triangle_hom,
    (Equivalence.mkOfAdjointifyCounit i.symm j).right_triangle_hom⟩⟩

namespace SymMonBicat.AdjointDualPair

open MonoidalBicategory

variable {C : SymMonBicat.{w, v, u}} (D : C.AdjointDualPair)

/-- The Serre automorphism satisfies its characterising condition: the coevaluation
`1 → X ⊗ X^∨` followed by `S ⊗ X^∨` is isomorphic to the right adjoint of the evaluation. -/
theorem nonempty_coev_comp_serre_tensor_iso :
    Nonempty ((D.pair.coev ≫ C.symmetric.braiding.bApp D.pair.right D.pair.left) ≫
      C.monoidal.tensorHom D.serre (𝟙 D.pair.right) ≅ D.evR) := by
  let := Ho.monoidalCategory C.monoidal
  let := Ho.symmetricCategory C
  let := Ho.exactPairing D.pair
  exact Ho.nonempty_iso_of_homMk_eq
    (SymmetricCategory.coev_braiding_comp_whiskerRight (R := ⟨D.pair.right⟩)
      (L := ⟨D.pair.left⟩) (Ho.homMk D.evR))

/-- The condition determines the Serre automorphism up to an invertible 2-cell. -/
theorem nonempty_iso_serre {f : D.pair.left ⟶ D.pair.left}
    (h : (D.pair.coev ≫ C.symmetric.braiding.bApp D.pair.right D.pair.left) ≫
      C.monoidal.tensorHom f (𝟙 D.pair.right) ≅ D.evR) : Nonempty (f ≅ D.serre) := by
  let := Ho.monoidalCategory C.monoidal
  let := Ho.symmetricCategory C
  let := Ho.exactPairing D.pair
  obtain ⟨i⟩ := D.nonempty_coev_comp_serre_tensor_iso
  exact Ho.nonempty_iso_of_homMk_eq
    (SymmetricCategory.eq_of_coev_braiding_comp_whiskerRight_eq (R := ⟨D.pair.right⟩)
      (L := (⟨D.pair.left⟩ : Ho C.carrier)) (f := Ho.homMk f) (f' := Ho.homMk D.serre)
      (Ho.homMk_congr (h ≪≫ i.symm)))

/-- When the coevaluation has a right adjoint, the Serre automorphism is an equivalence. -/
theorem isEquivalence_serre {coevR : C.monoidal.tensorObj D.pair.right D.pair.left ⟶
      C.monoidal.tensorUnit.unit} (hc : D.pair.coev ⊣ coevR) :
    Bicategory.IsEquivalence D.serre := by
  let M := C.monoidal
  let L := D.pair.left
  let R := D.pair.right
  have lr : ∀ X : C.carrier, Nonempty (M.tensorUnit.lApp X ⊣ M.tensorUnit.leftUnitor.inv.app X) ∧
      Nonempty (M.tensorUnit.leftUnitor.inv.app X ⊣ M.tensorUnit.lApp X) ∧
      Nonempty (M.tensorUnit.rApp X ⊣ M.tensorUnit.rInvApp X) ∧
      Nonempty (M.tensorUnit.rInvApp X ⊣ M.tensorUnit.rApp X) := fun X =>
    let u := M.unitorCells X X (𝟙 X)
    ⟨nonempty_adjunction_of_iso u.1.symm u.2.1, nonempty_adjunction_of_iso u.2.1 u.1.symm,
      nonempty_adjunction_of_iso u.2.2.1.symm u.2.2.2.1,
      nonempty_adjunction_of_iso u.2.2.2.1 u.2.2.1.symm⟩
  obtain ⟨⟨al⟩, -, -, ⟨ar⟩⟩ := lr L
  obtain ⟨-, ⟨al'⟩, ⟨ar'⟩, -⟩ := lr R
  let α : 𝟙 L ≅ _ := conjugateIsoEquiv (Adjunction.id L)
    (ar.comp ((M.tensorAdjunction (Adjunction.id L) hc).comp
      ((M.assocInvAdjunction L R L).comp ((M.tensorAdjunction D.adj (Adjunction.id L)).comp al))))
    D.pair.cuspLeft
  let β : 𝟙 R ≅ _ := conjugateIsoEquiv (Adjunction.id R)
    (al'.comp ((M.tensorAdjunction hc (Adjunction.id R)).comp
      ((M.assocAdjunction R L R).comp ((M.tensorAdjunction (Adjunction.id R) D.adj).comp ar'))))
    D.pair.cuspRight
  let P' : M.DualPair := ⟨R, L, coevR, D.evR, (β ≪≫ α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ α_ _ _ _).symm,
    (α ≪≫ α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ α_ _ _ _).symm⟩
  let := Ho.monoidalCategory C.monoidal
  let := Ho.symmetricCategory C
  let := Ho.exactPairing D.pair
  have hS : IsIso (Ho.homMk D.serre) :=
    SymmetricCategory.isIso_of_coev_braiding_comp_eq (Ho.exactPairing P')
      (Ho.homMk_congr D.nonempty_coev_comp_serre_tensor_iso.some)
  obtain ⟨g, hg⟩ := Ho.exists_homMk_eq (inv (Ho.homMk D.serre))
  refine ⟨g, ?_, ?_⟩
  · refine (Ho.nonempty_iso_of_homMk_eq (f := D.serre ≫ g) (g := 𝟙 _) ?_).map Iso.symm
    rw [Ho.homMk_comp, hg, IsIso.hom_inv_id, Ho.homMk_id]
  · refine Ho.nonempty_iso_of_homMk_eq ?_
    rw [Ho.homMk_comp, hg, IsIso.inv_hom_id, Ho.homMk_id]

/-- For a dual pair whose evaluation has both adjoints and whose coevaluation has a right
adjoint, the endomorphism `T` which is characterised by the left adjoint `ev^L` as `S` is by
`ev^R` is inverse to `S`. -/
theorem exists_inverse_of_leftAdjoint {coevR : C.monoidal.tensorObj D.pair.right D.pair.left ⟶
      C.monoidal.tensorUnit.unit} (hc : D.pair.coev ⊣ coevR)
    {evL : C.monoidal.tensorUnit.unit ⟶ C.monoidal.tensorObj D.pair.left D.pair.right}
    (hL : evL ⊣ D.pair.ev) :
    ∃ T : D.pair.left ⟶ D.pair.left,
      Nonempty ((D.pair.coev ≫ C.symmetric.braiding.bApp D.pair.right D.pair.left) ≫
        C.monoidal.tensorHom T (𝟙 D.pair.right) ≅ evL) ∧
      Nonempty (D.serre ≫ T ≅ 𝟙 _) ∧ Nonempty (T ≫ D.serre ≅ 𝟙 _) := by
  let M := C.monoidal
  let L := D.pair.left
  let R := D.pair.right
  let b := C.symmetric.braiding
  let σ := C.symmetric.syllepsis
  let u := M.unitorCells L L (𝟙 L)
  obtain ⟨ar⟩ := nonempty_adjunction_of_iso u.2.2.1.symm u.2.2.2.1
  obtain ⟨ar'⟩ := nonempty_adjunction_of_iso u.2.2.2.1 u.2.2.1.symm
  obtain ⟨ab⟩ := nonempty_adjunction_of_iso (σ.fullTwistIso L L) (σ.fullTwistIso L L)
  obtain ⟨g, ⟨i⟩, ⟨j⟩⟩ := D.isEquivalence_serre hc
  obtain ⟨ag⟩ := nonempty_adjunction_of_iso j i.symm
  let T : L ⟶ L := M.tensorUnit.rInvApp L ≫ M.tensorHom (𝟙 L) evL ≫ M.assocInvApp L L R ≫
    M.tensorHom (b.bApp L L) (𝟙 R) ≫ M.assocApp L L R ≫ M.tensorHom (𝟙 L) D.pair.ev ≫
    M.tensorUnit.rApp L
  let aT := ar'.comp ((M.tensorAdjunction (Adjunction.id L) hL).comp
    ((M.assocInvAdjunction L L R).comp ((M.tensorAdjunction ab (Adjunction.id R)).comp
      ((M.assocAdjunction L L R).comp ((M.tensorAdjunction (Adjunction.id L) D.adj).comp ar)))))
  let e : T ≅ g :=
    (conjugateIsoEquiv ag aT).symm
    (α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ α_ _ _ _).symm
  refine ⟨T, ?_, ⟨whiskerLeftIso _ e ≪≫ i.symm⟩, ⟨whiskerRightIso e _ ≪≫ j⟩⟩
  let := Ho.monoidalCategory C.monoidal
  let := Ho.symmetricCategory C
  let := Ho.exactPairing D.pair
  exact Ho.nonempty_iso_of_homMk_eq
    (SymmetricCategory.coev_braiding_comp_whiskerRight (R := ⟨D.pair.right⟩)
      (L := ⟨D.pair.left⟩) (Ho.homMk evL))

end SymMonBicat.AdjointDualPair

end Bicategory

end CategoryTheory
