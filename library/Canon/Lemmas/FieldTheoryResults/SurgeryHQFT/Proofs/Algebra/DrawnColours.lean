/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.PresentationChains

/-!
# The invariant of a drawing with colours on arcs and link

The colours of a drawing are given on the arcs and on the components of the link, the morphisms of
the coupons between the colours of the arcs.  The invariant is additive in splittings of the
colours of the arcs by partial isometries and of the link by sections and retractions.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.SurgeryPresentation.drawnTrace`: the invariant of the drawing.

## Main results

* `FieldTheoryResults.SurgeryHQFT.SurgeryPresentation.drawnTrace_eq_sum`: the split colours.
* `FieldTheoryResults.SurgeryHQFT.SurgeryPresentation.value_eq_sum_drawnTrace`: the value of a presentation.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.SurgeryHQFT HQFT

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

section Rename

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C) {ι ι' : Type}
  {V V' : ι → C}

/-- Morphisms of the colours along a renamed row. -/
@[reassoc]
theorem rowMap_map (e : ι' → ι) : ∀ (r : List (G × ι')) (φ : ℕ → ∀ a, V a ⟶ V' a),
    rowMap S (r.map (Prod.map id e)) φ ≫ eqToHom (rowObj_map S V' e r) =
      eqToHom (rowObj_map S V e r) ≫ rowMap S r fun p a => φ p (e a)
  | [], φ => rfl
  | a :: r, φ => by
    have key : ∀ {A B Y Y' Z Z' : C} (h : Y = Y') (h' : Z = Z') (x : A ⟶ B) (y : Y ⟶ Z)
        (y' : Y' ⟶ Z'), y ≫ eqToHom h' = eqToHom h ≫ y' →
        (x ⊗ₘ y) ≫ eqToHom (congrArg (B ⊗ ·) h') =
          eqToHom (congrArg (A ⊗ ·) h) ≫ (x ⊗ₘ y') := by
      rintro A B Y _ Z _ rfl rfl x y y' hy
      simp_all
    exact key (rowObj_map S V e r) (rowObj_map S V' e r) _ _ _
      (rowMap_map e r fun p => φ (p + 1))

/-- Morphisms of the colours around a morphism between renamed rows. -/
theorem rowMap_map_conj (e : ι' → ι) (r r' : List (G × ι'))
    (f : rowObj S (fun a => V (e a)) r ⟶ rowObj S (fun a => V (e a)) r') (q : ∀ a, V' a ⟶ V a)
    (p : ∀ a, V a ⟶ V' a) :
    rowMap S (r.map (Prod.map id e)) (fun _ => q) ≫
        (eqToHom (rowObj_map S V e r) ≫ f ≫ eqToHom (rowObj_map S V e r').symm) ≫
        rowMap S (r'.map (Prod.map id e)) (fun _ => p) =
      eqToHom (rowObj_map S V' e r) ≫
        (rowMap S r (fun _ a => q (e a)) ≫ f ≫ rowMap S r' fun _ a => p (e a)) ≫
        eqToHom (rowObj_map S V' e r').symm := by
  rw [← cancel_mono (eqToHom (rowObj_map S V' e r'))]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [rowMap_map_assoc, rowMap_map]
  simp

end Rename

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

namespace SurgeryPresentation

variable (Q : SurgeryPresentation P)

/-- The morphisms `f` between the colours `A` of the arcs at the coupons, in a drawing. -/
def arcHom {A : P.graph.Arc → C} (B : Fin Q.components → C)
    (f : ∀ c, rowObj S A (P.colouring.inputs c) ⟶ rowObj S A (P.colouring.outputs c))
    (c : Fin P.graph.coupons) :
    rowObj S (Sum.elim A B) (P.drawnInputs c) ⟶ rowObj S (Sum.elim A B) (P.drawnOutputs c) :=
  eqToHom (rowObj_map S (Sum.elim A B) Sum.inl (P.colouring.inputs c)) ≫ f c ≫
    eqToHom (rowObj_map S (Sum.elim A B) Sum.inl (P.colouring.outputs c)).symm

/-- The invariant of the drawing with colours `A` on the arcs and `B` on the link and the
morphisms `f` at the coupons. -/
def drawnTrace {A : P.graph.Arc → C}
    (hA : ∀ a, S.grading.component (P.colouring.degree a) (A a)) {B : Fin Q.components → C}
    (hB : ∀ c, S.grading.component (Q.linkDegree c) (B c))
    (f : ∀ c, rowObj S A (P.colouring.inputs c) ⟶ rowObj S A (P.colouring.outputs c)) : k :=
  couponBraidTrace S (Sum.elim A B) P.drawnInputs P.drawnOutputs Q.shift (Q.arcHom B f)
    (Sum.elim P.colouring.degree Q.linkDegree) (Sum.rec hA hB) Q.word Q.segments Q.row_eq

/-- **The value of a presentation** in terms of the invariants of its drawings. -/
theorem value_eq_sum_drawnTrace (D : k) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
    (hR : ∀ a i, S.grading.component a (R a i)) :
    Q.value D N R hR = D ^ (-(Q.components : ℤ) - 1) * ∑ l : ∀ c, Fin (N (Q.linkDegree c)),
      (∏ c, PivotalCategoryB.scalarDim k (R _ (l c))) *
        Q.drawnTrace P.colouring.colour_mem (fun c => hR _ (l c)) P.colouring.hom :=
  rfl

variable [MonoidalPreadditive C]

/-- **The split colours of a drawing**: the colours of the arcs are split by partial isometries,
those of the link by sections and retractions. -/
theorem drawnTrace_eq_sum (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {A : P.graph.Arc → C} (hA : ∀ a, S.grading.component (P.colouring.degree a) (A a))
    {B : Fin Q.components → C} (hB : ∀ c, S.grading.component (Q.linkDegree c) (B c))
    (f : ∀ c, rowObj S A (P.colouring.inputs c) ⟶ rowObj S A (P.colouring.outputs c))
    {M : P.graph.Arc → Type} [∀ a, Fintype (M a)] {U : ∀ a, M a → C}
    (hU : ∀ a l, S.grading.component (P.colouring.degree a) (U a l))
    (p : ∀ a l, A a ⟶ U a l) (q : ∀ a l, U a l ⟶ A a)
    (hsum : ∀ a, ∑ l, p a l ≫ q a l = 𝟙 (A a))
    (hp : ∀ a l, p a l ≫ q a l ≫ p a l = p a l) (hq : ∀ a l, q a l ≫ p a l ≫ q a l = q a l)
    {M' : Fin Q.components → Type} [∀ c, Fintype (M' c)] {W : ∀ c, M' c → C}
    (hW : ∀ c l, S.grading.component (Q.linkDegree c) (W c l))
    (p' : ∀ c l, B c ⟶ W c l) (q' : ∀ c l, W c l ⟶ B c)
    (hsum' : ∀ c, ∑ l, p' c l ≫ q' c l = 𝟙 (B c)) (hqp : ∀ c l, q' c l ≫ p' c l = 𝟙 _) :
    Q.drawnTrace hA hB f = ∑ κ : ∀ a, M a, ∑ l : ∀ c, M' c,
      Q.drawnTrace (fun a => hU a (κ a)) (fun c => hW c (l c))
        fun c => rowMap S (P.colouring.inputs c) (fun _ a => q a (κ a)) ≫ f c ≫
          rowMap S (P.colouring.outputs c) (fun _ a => p a (κ a)) := by
  classical
  have hlen : ∀ c, (P.drawnInputs (l := Q.components) c).length =
      (P.drawnOutputs (l := Q.components) c).length := fun c => by
    rw [P.length_drawnInputs, P.length_drawnOutputs]
  let MM : P.graph.Arc ⊕ Fin Q.components → Type := Sum.elim M M'
  let iM : ∀ a, Fintype (M a) := inferInstance
  let iM' : ∀ c, Fintype (M' c) := inferInstance
  let _ : ∀ a, Fintype (MM a) := Sum.rec iM iM'
  let UU : ∀ a, MM a → C := Sum.rec U W
  let pp : ∀ a l, Sum.elim A B a ⟶ UU a l := Sum.rec p p'
  let qq : ∀ a l, UU a l ⟶ Sum.elim A B a := Sum.rec q q'
  have h := couponBraidTrace_eq_sum P.drawnInputs S P.drawnOutputs Q.shift hunit hlen
    (Sum.rec hA hB) (Q.arcHom B f) Q.word Q.segments Q.row_eq Q.length_eq (U := UU)
    (fun a l => by
      rcases a with a | c
      exacts [hU a l, hW c l]) pp qq
    (fun a => by
      rcases a with a | c
      exacts [hsum a, hsum' c])
    (fun a l => by
      rcases a with a | c
      exacts [hp a l, (congrArg (p' c l ≫ ·) (hqp c l)).trans (Category.comp_id _)])
    (fun a l => by
      rcases a with a | c
      exacts [hq a l, ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q' c l) (hqp c l))).trans
        (Category.id_comp _)])
    (fun a => by
      obtain ⟨b, hb, hpass, hreach⟩ := Q.exists_chain a
      refine ⟨b, hb, fun hb' l => ?_, hreach⟩
      obtain ⟨c, rfl⟩ := hpass hb'
      exact hqp c l)
  refine h.trans ?_
  rw [← Fintype.sum_prod_type', ← (Equiv.sumPiEquivProdPi MM).symm.sum_comp]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have key : ∀ (V : P.graph.Arc ⊕ Fin Q.components → C)
      (hV : ∀ a, S.grading.component (Sum.elim P.colouring.degree Q.linkDegree a) (V a))
      (g : ∀ c, rowObj S V (P.drawnInputs c) ⟶ rowObj S V (P.drawnOutputs c))
      (e : V = Sum.elim (fun a => U a (κ.1 a)) (fun c => W c (κ.2 c)))
      (_ : ∀ c, g c ≫ eqToHom (congrArg (rowObj S · (P.drawnOutputs c)) e) =
        eqToHom (congrArg (rowObj S · (P.drawnInputs c)) e) ≫
          Q.arcHom (fun c => W c (κ.2 c)) (fun c =>
            rowMap S (P.colouring.inputs c) (fun _ a => q a (κ.1 a)) ≫ f c ≫
              rowMap S (P.colouring.outputs c) (fun _ a => p a (κ.1 a))) c),
      couponBraidTrace S V P.drawnInputs P.drawnOutputs Q.shift g
          (Sum.elim P.colouring.degree Q.linkDegree) hV Q.word Q.segments Q.row_eq =
        Q.drawnTrace (fun a => hU a (κ.1 a)) (fun c => hW c (κ.2 c))
          (fun c => rowMap S (P.colouring.inputs c) (fun _ a => q a (κ.1 a)) ≫ f c ≫
            rowMap S (P.colouring.outputs c) (fun _ a => p a (κ.1 a))) := by
    rintro _ hV g rfl hg
    obtain rfl : g = _ := funext fun c => by simpa using hg c
    rfl
  refine key _ _ _ (funext (Sum.rec (fun _ => rfl) fun _ => rfl)) fun c => ?_
  have h := rowMap_map_conj S (V := Sum.elim A B)
    (V' := fun a => UU a ((Equiv.sumPiEquivProdPi MM).symm κ a)) Sum.inl
    (P.colouring.inputs c) (P.colouring.outputs c) (f c)
    (fun a => qq a ((Equiv.sumPiEquivProdPi MM).symm κ a))
    (fun a => pp a ((Equiv.sumPiEquivProdPi MM).symm κ a))
  dsimp only [Filling.drawnInputs, Filling.drawnOutputs, arcHom]
  refine (congrArg (· ≫ _) h).trans ?_
  have key : ∀ {A A' B B' E E' : C} (h : A = B) (h' : A = A') (h'' : A' = B) (m : B ⟶ B')
      (e : B' = E) (e' : E = E') (e'' : B' = E'), (eqToHom h ≫ m ≫ eqToHom e) ≫ eqToHom e' =
        eqToHom h' ≫ eqToHom h'' ≫ m ≫ eqToHom e'' := by
    rintro A _ B _ _ _ h rfl rfl m rfl rfl e''
    simp
  exact key _ _ _ _ _ _ _

end SurgeryPresentation

end FieldTheoryResults.SurgeryHQFT

end
