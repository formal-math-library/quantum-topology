/-
The numbers of books with operators on their regions as the numbers at their leaves.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.LeafTrace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.BookTrace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.BookVertices
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.BindingWeights

/-!
# Books with operators on regions

The weights of the binding of a book at the chosen edges are the binding weights of one slot in
every component.  So when operators on the rows of a book pass the closed row to windows of pipes,
and the letters pass it to the crossings and absorb its closing, the surgery sum of the book
with these operators is the number at the leaves.

## Main results

* `FieldTheoryResults.Orbifold.regionsSum_eq_leafNumber`: **the numbers agree**.
-/

open Set CategoryTheory MonoidalCategory BraidedCategory Autonomous TensorCat
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips)
open ReshetikhinTuraev (surgeryFactor anomalyFactor Component)
open Braid (strandPerm)
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] [TensorCat.IsFusion k C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

/-- The chosen slot of a component. -/
abbrev classSlot {n : ℕ} (w : List (Fin (n - 1) × Bool)) (c : Component w) : Fin n :=
  Quotient.out c

theorem mk_classSlot {n : ℕ} (w : List (Fin (n - 1) × Bool)) (c : Component w) :
    Component.mk w (classSlot w c) = c :=
  Quotient.out_eq c

omit [IsAlgClosed k] [IsIdempotentComplete C] [TensorCat.IsFusion k C] in
/-- **The weights of a book on the binding** are lines behind the book of the pages. -/
theorem bookOp_classEdge {n : ℕ} (hn : 2 ≤ n) {w : List (Fin (n - 1) × Bool)} (sl : Fin n → C)
    (h : ∀ i, sl (strandPerm w i) = sl i) :
    bookOp θ D.T sl h (fun l => datumCoupon D (bookFlips w)[l.1].positive
        (bookExponent w (bindingExponent w (classEdge w)) l)) =
      bookOp θ D.T sl h (pageFlips D w) ≫
        rowLines (bindingWeight w D (rowChoice w (classSlot w))) sl := by
  rw [bookOp_rowLines θ hn]
  exact congrArg (bookOp θ D.T _ _) (funext fun j => datumCoupon_bookExponent D w _ j)

/-- **The surgery sum of a book with operators on its regions is the number at the leaves.** -/
theorem regionsSum_eq_leafNumber (hC : IsModular k θ) (hD : D.IsSimple) {ρ : k}
    (hg : gaussSum k (orbifoldTwist D) (-1) *
      (((D.phi ^ 4 : kˣ) : k) *
        endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom))) =
      gaussSum k θ (-1))
    [Fintype (TensorCat.SimpleClass C)] [Fintype (TensorCat.SimpleClass D.CrossingObject)]
    (e : ∀ a : TensorCat.SimpleClass C, a.out ≅ ((SimpleClass.dual k a).outᘁ : C))
    {T : TensorCat.SimpleClass C → TensorCat.SimpleClass D.CrossingObject → Type*}
    [∀ a x, Fintype (T a x)]
    (ι : ∀ a x, T a x → ((x.outᘁ : D.CrossingObject) ⟶ pipeObject D a.out))
    (p : ∀ a x, T a x → (pipeObject D a.out ⟶ (x.outᘁ : D.CrossingObject)))
    (htot : ∀ a, ∑ x, ∑ i, p a x i ≫ ι a x i = 𝟙 (pipeObject D a.out))
    {r : ℕ} (a b g m m' : Fin r → ℕ) (hab : ∀ i, a i = 1 + b i) {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ i, m i + g i + a i = n) (h' : ∀ i, m' i + (g i + 2) + b i = n)
    (hsep : ∀ i i', i < i' → b i + (g i + 2) ≤ b i' ∨ b i' + (g i' + 2) ≤ b i)
    (K' : ∀ i (col : Fin (g i + 2) → TensorCat.SimpleClass C),
      slotsObj (fun j => pipeObject D ((col j).outᘁ : C)) ⟶
        slotsObj fun j => pipeObject D ((col j).outᘁ : C))
    (band : Fin r → k)
    (F : ∀ i (x : Fin (g i) → TensorCat.SimpleClass D.CrossingObject),
      slotsObj (fun j => ((x j).outᘁ : D.CrossingObject)) ⟶
        slotsObj fun j => ((x j).outᘁ : D.CrossingObject))
    (hF : ∀ i (x : Fin (g i + 2) → TensorCat.SimpleClass D.CrossingObject),
      compressedFamily (C := D.CrossingObject)
          (fun a : TensorCat.SimpleClass C => pipeObject D a.out)
          (fun a : TensorCat.SimpleClass C => weightEndo (pipeHomEquiv D a.out))
          (fun a : TensorCat.SimpleClass C => ribbonScalarDim k θ a.out)
          (fun x => (x.outᘁ : D.CrossingObject)) ι p
          (fun x => endScalar k (ribbonTrace θ
              (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) *
            ribbonScalarDim k (orbifoldTwist D) (x.outᘁ : D.CrossingObject))
          (fun col => slotsMap (fun j => (pipeMapIso D (e (col j))).hom) ≫
            (band i • K' i fun j => SimpleClass.dual k (col j)) ≫
              slotsMap fun j => (pipeMapIso D (e (col j))).inv) x =
        windowOp 1 (g i) 1 (by omega) (fun s => ((x s).outᘁ : D.CrossingObject))
          (F i fun j => x ⟨j + 1, by omega⟩))
    (w : List (Fin (n - 1) × Bool)) {M : ℕ} (ec : Fin M ≃ Component w)
    (hinj : Function.Injective fun z : Σ i, Fin (g i + 2) =>
      Component.mk w ⟨z.2 + b z.1, by have := h' z.1; omega⟩)
    {sys : k} (hsys : sys = ((D.phi ^ 4 : kˣ) : k) ^ (M + 3) * ∏ i, band i)
    (V : ∀ col : Fin M → TensorCat.SimpleClass C,
      listObj signedObj (rowWord D.T fun s => (col (ec.symm (Component.mk w s))).out) ⟶
        listObj signedObj (rowWord D.T fun s => (col (ec.symm (Component.mk w s))).out))
    (hV : ∀ col : Fin M → TensorCat.SimpleClass C,
      V col ≫ rowClose D (fun s => (col (ec.symm (Component.mk w s))).out) =
        rowClose D _ ≫ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁
          (windowsOp b (fun i => g i + 2) m' h'
            (fun s => pipeObject D ((col (ec.symm (Component.mk w s))).outᘁ : C)) fun i =>
            K' i fun j => col (ec.symm (Component.mk w
              ⟨j + b i, by have := h' i; omega⟩))).1 ▷ (D.T ⊗ (D.T ⊗ 𝟙_ C)))
    (hθA : TensorCat.IsRibbon (orbifoldTwist D))
    (hletter : ∀ (a : Fin (n - 1) × Bool) (sl : Fin n → C),
      letterOp θ D.T a sl (windowCoupons D a.2) ≫ rowClose D sl =
        rowClose D (sl ∘ Braid.BraidGroup.adjSwap n a.1) ≫ endsInside D (slotCross a.1 a.2
          (a := fun i => pipeObject D ((sl i)ᘁ : C))
          (b := fun i => pipeObject D ((sl (Braid.BraidGroup.adjSwap n a.1 i))ᘁ : C))
          fun _ => rfl))
    (habs : ∀ (sl : Fin n → C) (hj : (Stages.excursion (Stages.allLetters n)).length ≤
        (Stages.bookWord w).length),
      rowClose D (stageSlots w sl (Stages.excursion (Stages.allLetters n)).length) ≫
          rowOpen D _ ≫ lettersOp θ D.T sl (pageFlips D w) _ hj =
        lettersOp θ D.T sl (pageFlips D w) _ hj)
    (wt κ : ℤ) :
    sys * (anomalyFactor k θ ρ wt * (surgeryFactor k θ ρ κ M *
      ∑ col : Fin M → TensorCat.SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
        endScalar k (ribbonTrace θ
          (bookOp θ D.T (fun s => (col (ec.symm (Component.mk w s))).out)
              (fun s => congrArg (fun c => (col (ec.symm c)).out) (Component.mk_strandPerm w s))
              (fun l => datumCoupon D (bookFlips w)[l.1].positive
                (bookExponent w (bindingExponent w (classEdge w)) l)) ≫ V col)))) =
      anomalyFactor k (orbifoldTwist D) (D.sqrtDim ρ) wt *
        (surgeryFactor k (orbifoldTwist D) (D.sqrtDim ρ) κ M *
          ∑ col : Fin M → TensorCat.SimpleClass D.CrossingObject,
            (∏ s, ribbonScalarDim k (orbifoldTwist D) (col s).out) *
              endScalar k (ribbonTrace (orbifoldTwist D)
                (eqToHom (congrArg slotsObj
                    (slotColours_symm ec fun s => (col s).out)).symm ≫
                  slotBraid w (slotColours ec fun s => (col s).out) ≫
                  windowsOp a g m h (slotColours ec fun s => (col s).out)
                    fun i => F i fun j => col (ec.symm (Component.mk w
                      ⟨j + a i, by have := h i; omega⟩))))) := by
  refine bookSum_eq_leafNumber hC hD hg e ι p htot a b g m m' hab h h' hsep _ K' band
    (fun i col => ?_) F hF w ec (fun j => strandPerm w (classSlot w (ec j))) (fun s => ?_)
    hinj hsys _
    (fun col => ?_) wt κ
  · rw [Category.assoc, Category.assoc, slotsMap_comp]
    simp only [Iso.inv_hom_id, slotsMap_id, Category.comp_id]
  · exact (Quotient.exact ((Component.mk_strandPerm w _).trans
      ((mk_classSlot w _).trans (ec.apply_symm_apply _))))
  · have hbook := bookOp_classEdge (D := D) hn (fun s => (col (ec.symm (Component.mk w s))).out)
      fun s => congrArg (fun c => (col (ec.symm c)).out) (Component.mk_strandPerm w s)
    have hch : (fun c => (strandPerm w).symm (strandPerm w (classSlot w (ec (ec.symm c))))) =
        classSlot w := funext fun c => by rw [Equiv.symm_apply_apply, ec.apply_symm_apply]
    have key := endScalar_bookOp D TensorCat.IsFusion.unit_end hθA hn ec
      (fun j => strandPerm w (classSlot w (ec j)))
      (fun s => Quotient.exact ((Component.mk_strandPerm w _).trans
        ((mk_classSlot w _).trans (ec.apply_symm_apply _))))
      (fun j => (col j).out) hletter habs (V col) _ (hV col)
    rw [hch] at key
    rw [hbook, Category.assoc]
    exact key

end FieldTheoryResults.Orbifold

end
