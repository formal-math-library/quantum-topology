/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.DrawnColours
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.TensorCat.Gauging.EquivariantBraiding
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Drawings are multilinear in the morphisms of their coupons

Every coupon stands once on the page, so the level of the coupons and with it the invariant of the
drawing are linear in each of the morphisms of the coupons.

## Main results

* `ShortProofs.SurgeryHQFT.couponBraidTrace_eq_sum_hom`: combinations at all coupons.
* `ShortProofs.SurgeryHQFT.drawnTrace_eq_sum_hom`: the same for a presentation.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.SurgeryHQFT HQFT
open FieldTheoryResults.SurgeryHQFT CategoryTheory.PivotalCategoryB

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C) {ι : Type}
  (V : ι → C) {m : ℕ} (inputs outputs : Fin m → List (G × ι)) (shift : Fin m → G)

/-- The level of coupons does not see coupons that are not on it. -/
theorem layerHom_congr {f f' : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c)} :
    ∀ segs : List (Fin m ⊕ (G × ι)), (∀ c ∈ segs.filterMap Sum.getLeft?, f c = f' c) →
      layerHom S V inputs outputs shift f segs = layerHom S V inputs outputs shift f' segs
  | [], _ => rfl
  | .inl c :: r, h => by
    rw [layerHom, layerHom, h c (by simp), layerHom_congr r fun d hd => h d (by simp [hd])]
  | .inr a :: r, h => by
    rw [layerHom, layerHom, layerHom_congr r fun d hd => h d (by simpa using hd)]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Tensoring with a fixed morphism on the right is linear. -/
def tensorRight {A B A' B' : C} (g : A' ⟶ B') : (A ⟶ B) →ₗ[k] (A ⊗ A' ⟶ B ⊗ B') where
  toFun f := f ⊗ₘ g
  map_add' f f' := MonoidalPreadditive.add_tensor f f' g
  map_smul' a f := by simp [MonoidalCategory.tensorHom_def]

/-- Tensoring with a fixed morphism on the left is linear. -/
def tensorLeft {A B A' B' : C} (f : A ⟶ B) : (A' ⟶ B') →ₗ[k] (A ⊗ A' ⟶ B ⊗ B') where
  toFun g := f ⊗ₘ g
  map_add' g g' := MonoidalPreadditive.tensor_add f g g'
  map_smul' a g := by simp [MonoidalCategory.tensorHom_def]

/-- Composites with fixed morphisms on both sides are linear. -/
def conjugate {A A' B B' : C} (i : A ⟶ A') (j : B' ⟶ B) : (A' ⟶ B') →ₗ[k] (A ⟶ B) :=
  (Linear.leftComp k B i).comp (Linear.rightComp k A' j)

/-- The level of coupons is linear in the morphism of a coupon that stands once on it. -/
theorem exists_linearMap_layerHom (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c))
    (c : Fin m) : ∀ segs : List (Fin m ⊕ (G × ι)), (segs.filterMap Sum.getLeft?).Nodup →
      c ∈ segs.filterMap Sum.getLeft? → ∃ L : (rowObj S V (inputs c) ⟶ rowObj S V (outputs c))
        →ₗ[k] (rowObj S V (layerTop inputs shift segs) ⟶
          rowObj S V (layerBottom outputs shift segs)),
        ∀ y, layerHom S V inputs outputs shift (Function.update f c y) segs = L y
  | [], _, h => by simp at h
  | .inl d :: r, hn, hc => by
    have hn' : d ∉ r.filterMap Sum.getLeft? ∧ (r.filterMap Sum.getLeft?).Nodup := by
      simpa using hn
    let out : _ →ₗ[k] (rowObj S V (layerTop inputs shift (.inl d :: r)) ⟶
        rowObj S V (layerBottom outputs shift (.inl d :: r))) :=
      conjugate (rowAppendIso S V ((inputs d).map (moveLabel (shift d))) _).hom
        (rowAppendIso S V ((outputs d).map (moveLabel (shift d))) _).inv
    by_cases hd : d = c
    · subst hd
      refine ⟨out.comp ((tensorRight (layerHom S V inputs outputs shift f r)).comp
        ((conjugate (rowMoveIso S V (shift d) (inputs d)).hom
          (rowMoveIso S V (shift d) (outputs d)).inv).comp
          ((S.action.F (shift d)).mapLinearMap k))), fun y => ?_⟩
      rw [layerHom, Function.update_self, layerHom_congr S V inputs outputs shift r
        (f' := f) fun e he => Function.update_of_ne (fun h : e = d => hn'.1 (h ▸ he)) _ _]
      rfl
    · obtain ⟨L, hL⟩ := exists_linearMap_layerHom f c r hn'.2 (by simpa [Ne.symm hd] using hc)
      refine ⟨out.comp ((tensorLeft ((rowMoveIso S V (shift d) (inputs d)).hom ≫
        (S.action.F (shift d)).map (f d) ≫
          (rowMoveIso S V (shift d) (outputs d)).inv)).comp L), fun y => ?_⟩
      rw [layerHom, Function.update_of_ne hd, hL]
      rfl
  | .inr a :: r, hn, hc => by
    obtain ⟨L, hL⟩ := exists_linearMap_layerHom f c r
      (by simpa [List.filterMap_cons] using hn) (by simpa [List.filterMap_cons] using hc)
    refine ⟨(conjugate (rowAppendIso S V [a] _).hom (rowAppendIso S V [a] _).inv).comp
      ((tensorLeft (𝟙 _)).comp L), fun y => ?_⟩
    rw [layerHom, hL]
    rfl

variable [RightRigidCategory C] [PivotalCategoryB C] (d : ι → G)
  (hV : ∀ c, S.grading.component (d c) (V c))

/-- **Combinations at all coupons of a drawing**: the invariant of a drawing whose coupons carry
combinations of morphisms is the combination of the invariants. -/
theorem couponBraidTrace_eq_sum_hom (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) (segs : List (Fin m ⊕ (G × ι)))
    (h : wordRow d w (layerBottom outputs shift segs) = layerTop inputs shift segs)
    (hperm : (segs.filterMap Sum.getLeft?).Perm (List.finRange m))
    {J : Fin m → Type} [∀ c, DecidableEq (J c)] (s : ∀ c, Finset (J c)) (r : ∀ c, J c → k)
    (y : ∀ c, J c → (rowObj S V (inputs c) ⟶ rowObj S V (outputs c)))
    (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c))
    (hf : ∀ c, f c = ∑ i ∈ s c, r c i • y c i) :
    couponBraidTrace S V inputs outputs shift f d hV w segs h =
      ∑ l ∈ Fintype.piFinset s, (∏ c, r c (l c)) *
        couponBraidTrace S V inputs outputs shift (fun c => y c (l c)) d hV w segs h := by
  classical
  let τ : (∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c)) → k := fun f =>
    couponBraidTrace S V inputs outputs shift f d hV w segs h
  have hlin : ∀ (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c)) (c : Fin m),
      ∃ L : (rowObj S V (inputs c) ⟶ rowObj S V (outputs c)) →ₗ[k] k,
        ∀ z, τ (Function.update f c z) = L z := by
    intro f c
    obtain ⟨L, hL⟩ := exists_linearMap_layerHom S V inputs outputs shift f c segs
      (hperm.nodup_iff.2 (List.nodup_finRange m)) (hperm.mem_iff.2 (List.mem_finRange c))
    let tr : (rowObj S V (layerBottom outputs shift segs) ⟶
        rowObj S V (layerBottom outputs shift segs)) →ₗ[k] k :=
      { toFun := fun e => scalarTrace k e
        map_add' := fun a b => scalarTrace_add k hunit a b
        map_smul' := fun a b => scalarTrace_smul k hunit a b }
    refine ⟨tr.comp ((Linear.leftComp k _
      (wordHom S d V hV w (layerBottom outputs shift segs))).comp ((Linear.leftComp k _
        (eqToHom (congrArg (rowObj S V) h))).comp L)), fun z => ?_⟩
    show couponBraidTrace S V inputs outputs shift (Function.update f c z) d hV w segs h = _
    rw [couponBraidTrace, hL]
    rfl
  let T : MultilinearMap k (fun c => rowObj S V (inputs c) ⟶ rowObj S V (outputs c)) k :=
    { toFun := τ
      map_update_add' := fun {inst} f c a b => by
        obtain rfl : inst = instDecidableEqFin m := Subsingleton.elim _ _
        obtain ⟨L, hL⟩ := hlin f c
        simp only [hL, map_add]
      map_update_smul' := fun {inst} f c a b => by
        obtain rfl : inst = instDecidableEqFin m := Subsingleton.elim _ _
        obtain ⟨L, hL⟩ := hlin f c
        simp only [hL, map_smul] }
  show T f = _
  rw [show f = fun c => ∑ i ∈ s c, r c i • y c i from funext hf, T.map_sum_finset]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact (T.map_smul_univ (fun c => r c (l c)) fun c => y c (l c)).trans rfl

variable {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}


/-- **Combinations at all coupons of a presented filling.** -/
theorem drawnTrace_eq_sum_hom {S : BraidedGCrossed k G C} {P : Filling S φ}
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) (Q : SurgeryPresentation P)
    {A : P.graph.Arc → C} (hA : ∀ a, S.grading.component (P.colouring.degree a) (A a))
    {B : Fin Q.components → C} (hB : ∀ c, S.grading.component (Q.linkDegree c) (B c))
    {J : Fin P.graph.coupons → Type} [∀ c, DecidableEq (J c)] (s : ∀ c, Finset (J c))
    (r : ∀ c, J c → k)
    (y : ∀ c, J c → (rowObj S A (P.colouring.inputs c) ⟶ rowObj S A (P.colouring.outputs c)))
    (f : ∀ c, rowObj S A (P.colouring.inputs c) ⟶ rowObj S A (P.colouring.outputs c))
    (hf : ∀ c, f c = ∑ i ∈ s c, r c i • y c i) :
    Q.drawnTrace hA hB f =
      ∑ l ∈ Fintype.piFinset s, (∏ c, r c (l c)) * Q.drawnTrace hA hB fun c => y c (l c) :=
  couponBraidTrace_eq_sum_hom S _ _ _ _ _ _ hunit Q.word Q.segments Q.row_eq Q.segments_perm s r
    (fun c i => eqToHom (rowObj_map S (Sum.elim A B) Sum.inl (P.colouring.inputs c)) ≫ y c i ≫
      eqToHom (rowObj_map S (Sum.elim A B) Sum.inl (P.colouring.outputs c)).symm) _ fun c => by
      simp [SurgeryPresentation.arcHom, hf c, Preadditive.sum_comp, Preadditive.comp_sum]

end ShortProofs.SurgeryHQFT

end
