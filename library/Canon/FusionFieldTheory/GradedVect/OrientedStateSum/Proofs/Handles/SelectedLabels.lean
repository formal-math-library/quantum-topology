/-
The selected label of a circle read at the regular bimodule category.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.CircleLabels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutLabels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LabelTransport
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.Halves
import Canon.Lemmas.FusionFieldTheory.Boundary.HomTransposeCounit

/-!
# The selected label at the regular bimodule category

Transposition along the counit of the evaluation carries a selection by loops of the halves of a
circle to a label `t` into the regular bimodule category of vector spaces with the properties that
the equations of the handles need: a split map into the label of the circle that spans all maps
from `t`, is fixed by the loops and is universal for it, and no map from `t` to the labels of the
other holonomies. So at any label isomorphic to `t`, with a left adjoint, the equations of the
handles hold.

## Main results

* `FusionFieldTheory.Handles.exists_regular_selected_label`: **the hypotheses at a cut circle.**
* `FusionFieldTheory.Handles.exists_circle_equations`: **the equations at a cut circle.**
-/

open CategoryTheory MonoidalOpposite TensorCat TensorCat.FinBimodCat TensorCat.VecG
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

open Boundary
open TensorCat.FinTensorCat (vect)

universe w₁ v₁ u₁

variable {k : Type} [Field k] [CharZero k] {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {R : Dualizable.TCReading k B} {c : FinBimodCat k (vect k) E}
  {adj : R.one c ⊣ R.one P.evaluation} {X : R.pt (vect k) ⟶ R.pt E} {φ : R.one c ⟶ X}
  {ε : X ≫ R.one P.evaluation ⟶ 𝟙 (R.pt (vect k))} {h : CircleHalves P R adj φ ε}
  {A : G → (h.left ≫ h.right ⟶ h.left ≫ h.right)}

/-- **The hypotheses at a cut circle.** Transposition into the regular bimodule category carries a
selection by loops to a split map which spans, is fixed and is universal, and leaves no map to a
circle with another holonomy. -/
theorem exists_regular_selected_label (S : LoopSelection h A) {Q : FinBimodCat k (vect k) (vect k)}
    (cQ : Composite c P.evaluation Q) :
    ∃ T : (c ⟶ c) ≌ (Q ⟶ regular (vect k)), T.functor.Additive ∧ T.functor.Linear k ∧
      (∀ Y, R.two Y ▷ R.one P.evaluation ≫ h.adj'.counit =
        (R.comp cQ).hom ≫ R.two (T.functor.obj Y) ≫ (R.unit (vect k)).hom) ∧
      (∀ {s : Q ⟶ regular (vect k)}, (T.functor.obj S.label ≅ s) →
        ∃ (σ : s ⟶ T.functor.obj (h.left ≫ h.right))
          (r : T.functor.obj (h.left ≫ h.right) ⟶ s),
        σ ≠ 0 ∧ σ ≫ r = 𝟙 _ ∧ (∀ x, ∃ a : k, x = a • σ) ∧ (∀ x, ∃ a : k, x = a • r) ∧
        (∀ g, σ ≫ T.functor.map (A g) = σ) ∧
        (∀ g g', T.functor.map (A g) ≫ T.functor.map (A g') = T.functor.map (A (g * g'))) ∧
        ∀ τ : T.functor.obj (h.left ≫ h.right) ⟶ T.functor.obj (h.left ≫ h.right),
          (∀ g, τ ≫ T.functor.map (A g) = τ) → ∃ ρ, ρ ≫ σ = τ) ∧
      ∀ (g : G) (t : vectRegular E ⟶ vectRegular E),
        Nonempty (t.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
          P.functor.obj (single k ω g, mop (single k ω 1))) → g ≠ 1 →
        ∀ {s : Q ⟶ regular (vect k)}, (T.functor.obj S.label ≅ s) →
          ∀ x : s ⟶ T.functor.obj (h.left ≫ t ≫ h.right), x = 0 := by
  have hV := Dualizable.isSplitSeparable_finTensorCat_vecG (k := k) ω
  have : IsSemisimple (VecG.finTensorCat k ω).carrier := hV.separable.2.1.toIsSemisimple
  have hE : IsSeparable k E.carrier :=
    Separable.isSeparable_product P hV.separable (FinTensorCat.isSeparable_mop _ hV.separable)
  have hs := Dualizable.exists_eq_smul_id_product P hV.scalar
    (Dualizable.exists_eq_smul_id_mop hV.scalar)
  have := (exists_generator_of_adjunction P R hE hs hV.scalar adj).1
  have : IsSemisimple P.evaluation.carrier := ‹IsSemisimple (VecG.finTensorCat k ω).carrier›
  have := h.simple_unitClass
  obtain ⟨T, hT, hTk, hTR⟩ := exists_counitTransposeEquivalence R FinTensorCat.isSeparable_vect hE
    h.adj' cQ cQ
  obtain ⟨hfac, ⟨r, hr, hline⟩, hzero⟩ := exists_circle_label_hom P R h.composite hE hs hV.scalar
    adj h.adj' h.unit_left h.counit_right h.line h.finrank_line h.finrank_ne
    S.label_comp_inv S.inv_comp_label S.σ_ne_zero
  exact ⟨T, hT, hTk, hTR, fun e => exists_selected_map T.functor e S.σ_ne_zero hfac hr hline
      S.σ_loop S.loop_mul fun τ hτ => S.exists_factor _ τ hτ,
    fun g t ht hg _ e => hom_eq_zero_of_map T.functor e (hzero g t ht hg).1⟩

/-- **The equations at a cut circle.** At a label isomorphic to the transpose of the selected one,
with a left adjoint, a 1-handle gives a multiple of the sum of the loops, a 2-handle takes every
loop to one multiple of a non-zero cell of the cut, the cell of two non-zero halves is not zero and
a circle with another holonomy has no cell into its cut. -/
theorem exists_circle_equations [Fintype G] (S : LoopSelection h A)
    {Q : FinBimodCat k (vect k) (vect k)} (cQ : Composite c P.evaluation Q) :
    ∃ T : (c ⟶ c) ≌ (Q ⟶ regular (vect k)), T.functor.Additive ∧ T.functor.Linear k ∧
      (∀ Y, R.two Y ▷ R.one P.evaluation ≫ h.adj'.counit =
        (R.comp cQ).hom ≫ R.two (T.functor.obj Y) ≫ (R.unit (vect k)).hom) ∧
      ∀ {t : Q ⟶ regular (vect k)} {s : regular (vect k) ⟶ Q},
        (T.functor.obj S.label ≅ t) → Bicategory.Adjunction s t →
        (∀ (η : t ≫ s ⟶ 𝟙 Q) (γ : T.functor.obj (h.left ≫ h.right) ⟶
            (t ≫ s) ≫ T.functor.obj (h.left ≫ h.right)), ∃ a : k,
          γ ≫ η ▷ T.functor.obj (h.left ≫ h.right) ≫ (λ_ _).hom =
            a • ∑ g, T.functor.map (A g)) ∧
        (∀ (η : 𝟙 Q ⟶ t ≫ s) {γ : T.functor.obj (h.left ≫ h.right) ⟶
            (t ≫ s) ≫ T.functor.obj (h.left ≫ h.right)}, γ ≠ 0 → ∃ a : k, ∀ g,
          T.functor.map (A g) ≫ (λ_ _).inv ≫ η ▷ T.functor.obj (h.left ≫ h.right) = a • γ) ∧
        (∀ {γ : T.functor.obj (h.left ≫ h.right) ⟶ t}, γ ≠ 0 →
          ∀ {δ : 𝟙 (regular (vect k)) ⟶ s ≫ T.functor.obj (h.left ≫ h.right)}, δ ≠ 0 →
            γ ≫ (ρ_ t).inv ≫ t ◁ δ ≫ (α_ t s _).inv ≠ 0) ∧
        ∀ (g : G) (u : vectRegular E ⟶ vectRegular E),
          Nonempty (u.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
            P.functor.obj (single k ω g, mop (single k ω 1))) → g ≠ 1 →
          ∀ {b' : Q ⟶ regular (vect k)}
            (f : b' ⟶ (t ≫ s) ≫ T.functor.obj (h.left ≫ u ≫ h.right)), f = 0 := by
  obtain ⟨T, hT, hTk, hTR, hsel, hzero⟩ := exists_regular_selected_label S cQ
  refine ⟨T, hT, hTk, hTR, fun {t s} e adj => ?_⟩
  obtain ⟨σ, r, hσ, hr, hspan, hline, hfix, hmul, huniq⟩ := hsel e
  exact ⟨fun η γ => exists_oneHandle_eq_smul_sum adj σ hr hσ hspan hfix hline hmul huniq
      (Nat.cast_ne_zero.2 Fintype.card_ne_zero) η γ,
    fun η _ hγ => exists_twoHandle_eq_smul adj σ hr hσ hspan hfix hline η hγ,
    fun hγ _ hδ => cut_cell_ne_zero adj σ hr hspan hγ hδ,
    fun g u hu hg _ f => cut_hom_eq_zero adj (hzero g u hu hg e) f⟩

end FusionFieldTheory.Handles
