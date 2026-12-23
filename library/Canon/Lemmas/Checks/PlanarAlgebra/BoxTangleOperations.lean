import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.AnnularWord
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Extension
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Product
import Canon.PlanarAlgebra.Trace

/-!
# Operations on labelled tangles in the standard box

Labelled tangles are given by lists of slices, and they are the isotopy classes of the labelled
planar tangles in the standard box. Here the operations on lists of slices are compared with the
operations that Jones draws: tangles are put above each other, a string is added on the right, a
tangle is put into a box of another one, and a tangle is surrounded with an annular tangle.

## Main results

* `Checks.BoxTangle.exists_equiv_operations`: the operations on labelled tangles are those on
  tangles in the standard box.

## See more

* V. F. R. Jones, *Planar algebras, I*, Definitions 1.8 to 1.11 and Theorem 4.2.1.
-/

open PlanarAlgebra PlanarAlgebraB

noncomputable section

namespace Checks.BoxTangle

universe u

variable {L : ℕ → Type u}

/-- **The operations on labelled tangles are those that Jones draws.** The bijection `e` sends the
isotopy class of a drawing of a list of slices to the labelled tangle of this list.

* A product is drawn with the first tangle above the second.
* `addStrand` adds the line on the right of a tangle.
* For `closeRight` a tangle is put into the box of a picture in which the last string of the box is
  closed on the right: below a cap with `k` strings on its left the box takes all strings but the
  last one, and a cup with `k` strings on its left follows.
* For `capLeft` the first string of the box is closed on the left, and one more string stands on the
  left of everything.
* Tangles are surrounded with annular tangles.

There are no boxes of size `0`, as in the source, whose sets of labels are `L 1`, `L 2`, ... -/
theorem exists_equiv_operations [IsEmpty (L 0)] :
    ∃ e : ∀ k, LabelledBoxTangleClasses L k ≃ TangleB L false k k,
      (∀ k T w hw, IsDrawnAs T w → e k ⟦T⟧ = TangleB.ofWord w hw) ∧
      (∀ (k : ℕ) (T₁ T₂ T : LabelledBoxTangle L k), T₁.IsProduct T₂ T →
        e k ⟦T⟧ = e k ⟦T₁⟧ * e k ⟦T₂⟧) ∧
      (∀ (k : ℕ) (T : LabelledBoxTangle L k) (T' : LabelledBoxTangle L (k + 1)), T.IsExtension T' →
        e (k + 1) ⟦T'⟧ = (e k ⟦T⟧).addStrand) ∧
      (∀ (k : ℕ) (G : LabelledBoxTangle (Holed L) k) (h : G.Boxes) (c : ℂ ≃ₜ ℂ)
        (T : LabelledBoxTangle L (k + 1)) (T' : LabelledBoxTangle L k), G.IsInsertion h c T T' →
          IsDrawnAs G [.cap k, .box 0 (none : Holed L (k + 1)), .cup k] →
            e k ⟦T'⟧ = (e (k + 1) ⟦T⟧).closeRight) ∧
      (∀ (k : ℕ) (G : LabelledBoxTangle (Holed L) (k + 1)) (h : G.Boxes) (c : ℂ ≃ₜ ℂ)
        (T T' : LabelledBoxTangle L (k + 1)), G.IsInsertion h c T T' →
          IsDrawnAs G [.cap 1, .box 2 (none : Holed L (k + 1)), .cup 1] →
            e (k + 1) ⟦T'⟧ = (e (k + 1) ⟦T⟧).capLeft) ∧
      ∀ (j k : ℕ) (A : LabelledAnnulusTangle L j k), ∃ a : AnnularTangle L j k,
        ∀ T T', A.IsSurrounded T T' → e k ⟦T'⟧ = a.act (e j ⟦T⟧) := by
  choose e he using fun k => exists_equiv_labelledBoxTangleClasses (L := L) k
  have hT : ∀ {k : ℕ} (T : LabelledBoxTangle L k), ∃ w, Valid false k w k ∧ HasWord T w := fun T =>
    let ⟨w, T', h1, h2⟩ := exists_isDrawnAs_isotopic T
    ⟨w, h1, T', h2⟩
  have hE : ∀ {k T w} hw, HasWord T w → (e k).symm ⟦T⟧ = TangleB.ofWord w hw := fun {k T w} hw h =>
    (e k).symm_apply_eq.2 ((he k w hw T).2 h).symm
  refine ⟨fun k => (e k).symm, fun k T w hw h => hE hw ⟨T, .refl T, h⟩, fun k T₁ T₂ T h => ?_,
    fun k T T' h => ?_, fun k G h c T T' h' hG => ?_, fun k G h c T T' h' hG => ?_, fun j k A => ?_⟩
  · obtain ⟨w₁, hw₁, h₁⟩ := hT T₁
    obtain ⟨w₂, hw₂, h₂⟩ := hT T₂
    rw [hE hw₁ h₁, hE hw₂ h₂]
    exact hE (hw₁.append hw₂) (h₁.product h₂ hw₁ hw₂ h)
  · obtain ⟨w, hw, h₁⟩ := hT T
    rw [hE hw h₁]
    exact hE (hw.add_right 1) (h₁.extension hw h)
  · obtain ⟨t, ht, h₁⟩ := hT T
    rw [hE ht h₁]
    have h₂ : fill t [.cap k, .box 0 (none : Holed L (k + 1)), .cup k] =
        .cap k :: (t ++ [.cup k]) := by
      rw [fill_cons, fill_cons]
      exact congrArg (fun u => Slice.cap k :: (u ++ [Slice.cup k]))
        ((List.map_congr_left fun g _ => Slice.shift_zero g).trans (List.map_id' t))
    refine hE _ (h₂ ▸
      HasWord.insertion ⟨G, .refl G, hG⟩ h₁ ⟨Nat.le_refl k, ⟨?_, rfl⟩, ?_, ?_⟩ ht rfl h')
    · change 0 + (k + 1) ≤ k - 0 + 2
      omega
    · change k + 2 ≤ k - 0 + 2 - (k + 1) + (k + 1)
      omega
    · change k - 0 + 2 - (k + 1) + (k + 1) - 2 + 0 = k
      omega
  · obtain ⟨t, ht, h₁⟩ := hT T
    rw [hE ht h₁]
    refine hE _ (HasWord.insertion ⟨G, .refl G, hG⟩ h₁ ⟨?_, ⟨?_, rfl⟩, ?_, ?_⟩ ht rfl h')
    · exact Nat.le_add_left 1 k
    · change 2 + (k + 1) ≤ k + 1 - 0 + 2
      omega
    · change 1 + 2 ≤ k + 1 - 0 + 2 - (k + 1) + (k + 1)
      omega
    · change k + 1 - 0 + 2 - (k + 1) + (k + 1) - 2 + 0 = k + 1
      omega
  · obtain ⟨w, hw, hj, hA⟩ := exists_annularWord A
    refine ⟨.ofWord w ⟨hw, hj⟩, fun T T' h => ?_⟩
    obtain ⟨t, ht, h₁⟩ := hT T
    rw [hE ht h₁]
    exact hE _ (hA ht h₁ h)

end Checks.BoxTangle

end
