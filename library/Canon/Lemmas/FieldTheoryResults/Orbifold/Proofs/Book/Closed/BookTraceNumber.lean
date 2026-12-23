/-
The relation of the Gauss sums from the trace of the book on pipes.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.BookTrace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.BookVertices
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.DualPipes
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.GaussRelation
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.LetterRow
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.NegativeRow

/-!
# The Gauss sums from the trace of a book

Every letter carries the closed row to the crossing of its slots, so a book that absorbs the
closing of its row has as trace `φ⁻⁸` times that of the braid on pipes of the duals.  With one
slot chosen on each component this is a weighting of the system of the book, whose vertices weigh
`φ⁴` to the number of components plus three, and the sum over the colours runs over their duals.
So the Gauss sums are related.

## Main results

* `FieldTheoryResults.Orbifold.letterOp_rowClose_crossing`: the letters on the closed row.
* `FieldTheoryResults.Orbifold.gaussSum_relation_of_bookTrace`: the relation of the Gauss sums.
-/

open Set CategoryTheory MonoidalCategory TensorCat
open Braid.BraidGroup (adjSwap)
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookWord excursion allLetters)
open ReshetikhinTuraev (Component)
open scoped Manifold

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

section Letters

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C]
  {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- **Every letter carries the closed row to the crossing of its slots.** -/
theorem letterOp_rowClose_crossing {n : ℕ} (a : Fin (n - 1) × Bool) (sl : Fin n → C) :
    letterOp θ D.T a sl (windowCoupons D a.2) ≫ rowClose D sl =
      rowClose D (sl ∘ adjSwap n a.1) ≫ endsInside D (slotCross a.1 a.2
        (a := fun s => pipeObject D ((sl s)ᘁ : C))
        (b := fun s => pipeObject D (((sl ∘ adjSwap n a.1) s)ᘁ : C)) fun _ => rfl) :=
  match a with
  | (i, true) => letterOp_rowClose D i sl
  | (i, false) => letterOpBelow_rowClose D i sl

end Letters

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

/-- **The relation of the Gauss sums from the trace of the book on pipes**: when the excursions
of books absorb the closing of the row. -/
theorem gaussSum_relation_of_bookTrace (hC : IsModular k θ) {r : k}
    (hr : r ^ 2 = premodularDim k θ) (hD : D.IsSimple) [Fintype (TensorCat.SimpleClass C)]
    (habs : ∀ {n : ℕ} (w : List (Fin (n - 1) × Bool)) (sl : Fin n → C)
      (hj : (excursion (allLetters n)).length ≤ (bookWord w).length),
      rowClose D (stageSlots w sl (excursion (allLetters n)).length) ≫ rowOpen D _ ≫
          lettersOp θ D.T sl (pageFlips D w) _ hj =
        lettersOp θ D.T sl (pageFlips D w) _ hj) :
    gaussSum k (orbifoldTwist D) (-1) *
        (((D.phi ^ 4 : kˣ) : k) *
          endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom))) =
      gaussSum k θ (-1) := by
  have := hC.1.1
  refine gaussSum_relation_of_bookOp hC hr hD fun W _ hB n w P hn Cs h hh ec hec => ?_
  let s : Component w → Fin n := fun c => (Braid.strandPerm w).symm (P.base (ec.symm c))
  have hs : ∀ c, Component.mk w (s c) = c := fun c => (mk_strandPerm_symm w _).trans
    ((componentEquiv_eq hec (ec.symm c)).symm.trans (ec.apply_symm_apply c))
  let x := bindingExponent w (rowChoice w s)
  refine ⟨bookExponent w x, fun p hp => ?_, ?_⟩
  · have he : Homeomorph.refl W.carrier '' ((𝓡∂ (2 + 1)).boundary W.carrier) =
        (𝓡∂ (2 + 1)).boundary W.carrier := Set.image_id _
    refine (centreShare_map (P.system hh hB) _ he _ p).symm.trans ?_
    refine isCentreWeighting_bookExponent P hh hB (boundClass_rowChoice hs) hB
      (Homeomorph.refl W.carrier) he p ?_
    obtain ⟨t, a, b, hab, rfl⟩ := (P.system hh hB).mem_edgeCentres.1 hp
    exact ((P.system hh hB).map _ he).mem_edgeCentres.2 ⟨t, a, b, hab, rfl⟩
  have hbij := TensorCat.IsFusion.unit_end (k := k) (C := C)
  let pipes (col : Fin P.m → TensorCat.SimpleClass C) : k :=
    endScalar k (ribbonTrace θ ((slotsMap (slotBeads (Braid.strandPerm w).symm
          (fun i => ec.symm (Component.mk w i)) P.base
          (fun i => congrArg ec.symm (mk_strandPerm_symm w i))
          fun j => ⟨pipeObject D ((col j).outᘁ : C),
            weightEndo (pipeHomEquiv D ((col j).outᘁ : C))⟩) ≫
        slotBraid w (fun i => pipeObject D ((col (ec.symm (Component.mk w i))).outᘁ : C)) ≫
          𝟙 _).1 ≫
      (slotsObj fun i => pipeObject D ((col (ec.symm (Component.mk w i))).outᘁ : C)).weightSq))
  have hcol : ∀ col : Fin P.m → TensorCat.SimpleClass C,
      ((D.phi ^ 4 : kˣ) : k) ^ 2 * endScalar k (ribbonTrace θ (bookOp θ D.T
        (fun i => (col (ec.symm (Component.mk w i))).out)
        (fun i => congrArg (fun a => (col (ec.symm a)).out) (Component.mk_strandPerm w i))
        fun j => datumCoupon D ((P.system hh hB).positive j) (bookExponent w x j))) = pipes col :=
    fun col => by
    let sl : Fin n → C := fun i => (col (ec.symm (Component.mk w i))).out
    have hsl : ∀ i, sl (Braid.strandPerm w i) = sl i := fun i =>
      congrArg (fun a => (col (ec.symm a)).out) (Component.mk_strandPerm w i)
    have hf : bookOp θ D.T sl hsl
          (fun j => datumCoupon D ((P.system hh hB).positive j) (bookExponent w x j)) =
        bookOp θ D.T sl hsl (pageFlips D w) ≫
          rowLines (bindingWeight w D (rowChoice w s)) sl ≫ 𝟙 _ := by
      rw [Category.comp_id, bookOp_rowLines θ hn]
      exact congrArg (bookOp θ D.T _ _) (funext fun j => datumCoupon_bookExponent D w x j)
    refine (congrArg (fun f => _ * endScalar k (ribbonTrace θ f)) hf).trans ?_
    refine endScalar_bookOp D hbij (isRibbon_orbifoldTwist D hD) hn ec P.base hec
      (fun j => (col j).out) (letterOp_rowClose_crossing D) (habs w) (𝟙 _) (𝟙 _) ?_
    rw [Category.id_comp, endsInside_id, Category.comp_id]
  have e : ∀ a : TensorCat.SimpleClass C, a.out ≅ ((SimpleClass.dual k a).outᘁ : C) := fun a =>
    eqToIso (congrArg (fun b : TensorCat.SimpleClass C => b.out)
      (SimpleClass.dual_involutive k a).symm) ≪≫
      (SimpleClass.nonempty_dual_out_iso k (SimpleClass.dual k a)
        ((SimpleClass.dual k a).outᘁ : C)).some
  have hdual := sum_dualPipes (D := D) hC.1.2 e w (fun i => ec.symm (Component.mk w i)) P.base
    (fun i => congrArg ec.symm (mk_strandPerm_symm w i)) (r := 0) Fin.elim0 Fin.elim0 Fin.elim0
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) fun i => i.elim0
  refine Eq.trans ?_ (congrArg (((D.phi ^ 4 : kˣ) : k) ^ (P.m + 1) * ·) hdual.symm)
  rw [systemFactor_system P hh hB D ec, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun col _ => ?_
  change _ = _ * (_ * pipes col)
  rw [← hcol]
  ring

end FieldTheoryResults.Orbifold

end
