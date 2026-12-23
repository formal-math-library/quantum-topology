import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.GlueModules

/-!
# Small cells of the walking adjunction

The strings of alternating adjoints up to four segments, the unit and counit whiskered by either
adjoint, and the two triangle composites, as cells of the walking adjunction.

## Main definitions

* `HigherFusion.FreeAdjunctionCell.shifted`: a cell whose maps of words are shifts, cut at the last
  letter.
* `HigherFusion.AdjunctionCells.letters`, `unitLeft`, `counitLeft`, `unitRight`, `counitRight`,
  `triangleLeft`, `triangleRight`.

## Main results

* `HigherFusion.FreeAdjunctionCell.ext_of_forall`
-/

open CategoryTheory Simplicial Opposite

namespace HigherFusion

namespace FreeAdjunctionCell

variable {a b : ℕ}

/-- The value of a shift, cut at the last letter. -/
abbrev shiftVal (len : Fin (b + 1) → Fin (a + 1) → Fin (a + 1) → ℕ)
    (sh : Fin (b + 1) → Fin (b + 1) → Fin (a + 1) → Fin (a + 1) → ℕ) (r s : Fin (b + 1))
    (i j : Fin (a + 1)) (x : ℕ) : ℕ :=
  min (x + sh r s i j) (len s i j - 1)

variable (obj : Fin (a + 1) → Fin 3) (len : Fin (b + 1) → Fin (a + 1) → Fin (a + 1) → ℕ)
  (sh : Fin (b + 1) → Fin (b + 1) → Fin (a + 1) → Fin (a + 1) → ℕ)

/-- A cell of the walking adjunction whose maps of words are shifts, cut at the last letter. -/
def shifted (hobj : ∀ i, obj i ≠ 0)
    (hpos : ∀ r s i j, r ≤ s → i ≤ j → 0 < len r i j → 0 < len s i j)
    (hself : ∀ r i, len r i i = if obj i = 2 then 1 else 0)
    (hadd : ∀ r i j k, i ≤ j → j ≤ k →
      len r i j + len r j k = len r i k + if obj j = 2 then 1 else 0)
    (hrefl : ∀ r i j, i ≤ j → ∀ x : Fin (len r i j), shiftVal len sh r r i j x = x)
    (htrans : ∀ r s t, r ≤ s → s ≤ t → ∀ i j, i ≤ j → ∀ x : Fin (len r i j),
      shiftVal len sh r t i j x = shiftVal len sh s t i j (shiftVal len sh r s i j x))
    (hfst : ∀ r s, r ≤ s → ∀ i j k, i ≤ j → j ≤ k → ∀ x : Fin (len r i j),
      (x : ℕ) < len r i k → shiftVal len sh r s i j x = shiftVal len sh r s i k x)
    (hsnd : ∀ r s, r ≤ s → ∀ i j k, i ≤ j → j ≤ k → ∀ (x : Fin (len r j k)) (y : Fin (len r i k)),
      (y : ℕ) + (if obj j = 2 then 1 else 0) = len r i j + x →
      shiftVal len sh r s i k y + (if obj j = 2 then 1 else 0) =
        len s i j + shiftVal len sh r s j k x)
    (hfirstPos : ∀ r i j, i ≤ j → obj i ≠ 1 → 0 < len r i j)
    (hlastPos : ∀ r i j, i ≤ j → obj j ≠ 1 → 0 < len r i j)
    (hfirst : ∀ r s, r ≤ s → ∀ i j, i ≤ j → obj i ≠ 1 → shiftVal len sh r s i j 0 = 0)
    (hlast : ∀ r s, r ≤ s → ∀ i j, i ≤ j → obj j ≠ 1 → ∀ x : Fin (len r i j),
      (x : ℕ) + 1 = len r i j → shiftVal len sh r s i j x + 1 = len s i j) :
    FreeAdjunctionCell a b :=
  FreeAdjunctionCell.mk
    (obj := obj)
    (obj_ne_zero := hobj)
    (len := fun r i j _ => len r i j)
    (map := fun r s h i j h' =>
      ⟨fun x => ⟨shiftVal len sh r s i j x, by
        have := hpos r s i j h h' (lt_of_le_of_lt (Nat.zero_le _) x.isLt)
        unfold shiftVal
        omega⟩, fun x y hxy => by
          have : (x : ℕ) ≤ y := hxy
          simp only [Fin.mk_le_mk, shiftVal]
          omega⟩)
    (len_self := hself)
    (len_add := fun r i j k h h' => hadd r i j k h h')
    (map_refl := fun r i j h x => Fin.ext (hrefl r i j h x))
    (map_trans := fun r s t h h' i j hij x => Fin.ext (htrans r s t h h' i j hij x))
    (map_fst := fun r s h i j k hij hjk x y e => by
      change shiftVal len sh r s i j x = shiftVal len sh r s i k y
      rw [← e]
      exact hfst r s h i j k hij hjk x (e ▸ y.isLt))
    (map_snd := fun r s h i j k hij hjk x y e => by
      exact hsnd r s h i j k hij hjk x y e)
    (first_pos := fun r i j h hi => hfirstPos r i j h (by rw [hi]; decide))
    (map_first := fun r s h i j hij x hi hx => by
      change shiftVal len sh r s i j x = 0
      rw [hx]
      exact hfirst r s h i j hij (by rw [hi]; decide))
    (last_pos := fun r i j h hj => hlastPos r i j h (by rw [hj]; decide))
    (map_last := fun r s h i j hij x hj hx => hlast r s h i j hij (by rw [hj]; decide) x hx)

/-- Cells with the same objects, lengths and values of maps agree. -/
theorem ext_of_forall {w w' : FreeAdjunctionCell a b} (ho : ∀ i, w.obj i = w'.obj i)
    (hl : ∀ r i j h, w.len r i j h = w'.len r i j h)
    (hm : ∀ r s h i j h' (x : Fin (w.len r i j h')) (y : Fin (w'.len r i j h')),
      (x : ℕ) = y → (w.map r s h i j h' x : ℕ) = w'.map r s h i j h' y) : w = w' :=
  ext_of_val (funext ho) (funext fun r => funext fun i => funext fun j => funext (hl r i j)) hm

end FreeAdjunctionCell

namespace AdjunctionCells

/-- Four segments of alternating adjoints, from `1`. -/
def letters : FreeAdjunctionCell 4 0 :=
  FreeAdjunctionCell.shifted ![1, 2, 1, 2, 1]
    (fun _ => ![![0, 1, 1, 2, 2], ![0, 1, 1, 2, 2], ![0, 0, 0, 1, 1], ![0, 0, 0, 1, 1],
      ![0, 0, 0, 0, 0]])
    (fun _ _ _ _ => 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The unit, followed by the left adjoint. -/
def unitLeft : FreeAdjunctionCell 2 1 :=
  FreeAdjunctionCell.shifted ![1, 1, 2]
    ![![![0, 0, 1], ![0, 0, 1], ![0, 0, 1]], ![![0, 1, 2], ![0, 0, 1], ![0, 0, 1]]]
    (fun r s i _ => if r < s ∧ i = 0 then 1 else 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The left adjoint, followed by the counit. -/
def counitLeft : FreeAdjunctionCell 2 1 :=
  FreeAdjunctionCell.shifted ![1, 2, 2]
    ![![![0, 1, 2], ![0, 1, 2], ![0, 0, 1]], ![![0, 1, 1], ![0, 1, 1], ![0, 0, 1]]]
    (fun _ _ _ _ => 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The right adjoint, followed by the unit. -/
def unitRight : FreeAdjunctionCell 2 1 :=
  FreeAdjunctionCell.shifted ![2, 1, 1]
    ![![![1, 1, 1], ![0, 0, 0], ![0, 0, 0]], ![![1, 1, 2], ![0, 0, 1], ![0, 0, 0]]]
    (fun _ _ _ _ => 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The counit, followed by the right adjoint. -/
def counitRight : FreeAdjunctionCell 2 1 :=
  FreeAdjunctionCell.shifted ![2, 2, 1]
    ![![![1, 2, 2], ![0, 1, 1], ![0, 0, 0]], ![![1, 1, 1], ![0, 1, 1], ![0, 0, 0]]]
    (fun _ _ _ _ => 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The triangle composite at the left adjoint. -/
def triangleLeft : FreeAdjunctionCell 1 2 :=
  FreeAdjunctionCell.shifted ![1, 2] ![![![0, 1], ![0, 1]], ![![0, 2], ![0, 1]],
    ![![0, 1], ![0, 1]]]
    (fun r s i j => if r = 0 ∧ s = 1 ∧ i < j then 1 else 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The triangle composite at the right adjoint. -/
def triangleRight : FreeAdjunctionCell 1 2 :=
  FreeAdjunctionCell.shifted ![2, 1] ![![![1, 1], ![0, 0]], ![![1, 2], ![0, 0]],
    ![![1, 1], ![0, 0]]]
    (fun _ _ _ _ => 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end AdjunctionCells

end HigherFusion
