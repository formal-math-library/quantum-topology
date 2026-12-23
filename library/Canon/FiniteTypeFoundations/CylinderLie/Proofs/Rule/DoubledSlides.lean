/-
The braids of frames under a split of a leaf.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.FrameUnits

/-!
# The braids of frames under a split of a leaf

A free leaf of a frame is split.  The letters of the other leaves are renamed, so the frame and a
frame with two leaves at the place of that one are joined by moves to one list of twists, before
and after the split, if the twists inserted for the new leaves have the classes of the differences.

## Main results

* `FiniteTypeFoundations.CylinderLie.exists_doubledTwists`: one list of twists for both frames.
* `FiniteTypeFoundations.CylinderLie.prod_siteClass_of_doubled`: places where one leaf is doubled.
-/

open Braid Braid.PureBraidGroup
open FiniteTypeFoundations FiniteTypeFoundations.PureBraid

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

variable {g n : ℕ}

/-- The letters of a place of a leaf: of a pair, at the first of its leaves. -/
def siteLetters (a : Fin n) : LeafSite g n → List (LeafLetter (g + g) n)
  | .bottom i σ => [(a, Sum.inl (i.castAdd g), σ)]
  | .top i σ => [(a, Sum.inl (i.natAdd g), σ)]
  | .pair b σ => if a < b then [(a, Sum.inr b, σ)] else []
  | .free _ => []

/-- The letters of a place have its class. -/
theorem siteClass_eq_prod (a : Fin n) (x : LeafSite g n) :
    siteClass a x = (((siteLetters a x).map letterTwist).map
      (twistClass (2 * (g + g)) (consecutivePairs (g + g)))).prod := by
  cases x with
  | pair b σ =>
    by_cases h : a < b <;> simp [siteClass, siteLetters, h]
  | _ => simp [siteClass, siteLetters]

/-- A renumbering of the leaves in their order renames the letters. -/
theorem siteLetters_move {m : ℕ} {e : Fin n → Fin m} (he : StrictMono e) (a : Fin n)
    (x : LeafSite g n) :
    siteLetters (e a) (x.move e) = (siteLetters a x).map (mapLetter e) := by
  cases x with
  | pair b σ =>
    by_cases h : a < b
    · simp [LeafSite.move, siteLetters, he.lt_iff_lt, h, mapLetter]
    · simp [LeafSite.move, siteLetters, he.lt_iff_lt, h]
  | _ => simp [LeafSite.move, siteLetters, mapLetter]

/-- The letters of a place go round its leaf. -/
theorem fst_of_mem_siteLetters {a : Fin n} {x : LeafSite g n} {z : LeafLetter (g + g) n}
    (h : z ∈ siteLetters a x) : z.1 = a := by
  cases x with
  | pair b σ =>
    simp only [siteLetters] at h
    split_ifs at h with hab <;> simp at h
    rw [h]
  | bottom j σ => simp [siteLetters] at h; rw [h]
  | top j σ => simp [siteLetters] at h; rw [h]
  | free t => simp [siteLetters] at h

/-- The twists of bands stay when a leaf is split. -/
theorem map_splitPlace_bandTwists {h : ℕ} (i : Fin n)
    (B : List (Fin (2 * h) × Fin (2 * h) × Bool)) :
    ((bandTwists n B).map fun z => (splitPlace (2 * h) i z.1, splitPlace (2 * h) i z.2.1, z.2.2)) =
      bandTwists (n + 1) B := by
  simp only [bandTwists, List.map_map]
  refine List.map_congr_left fun z _ => ?_
  have := z.1.isLt
  have := z.2.1.isLt
  simp only [Function.comp_apply, Prod.ext_iff, Fin.ext_iff, splitPlace, Fin.val_castAdd,
    and_true]
  split_ifs <;> omega

/-- **One list of twists for a frame and a frame with a leaf doubled.**  The braids `d` and `d'`,
which die when the legs are forgotten, account for the twists `l₁` inserted for the new
leaves. -/
theorem exists_doubledTwists {col : Fin n → LeafSite g n} (hcol : IsFramePlaces col) {i : Fin n}
    {T : ℤ} (hi : col i = .free T) {col' : Fin (n + 1) → LeafSite g (n + 1)}
    (hcol' : IsFramePlaces col') {d : ↥(PureBraidGroup (2 * (g + g) + 2 * n))}
    {d' : ↥(PureBraidGroup (2 * (g + g) + 2 * (n + 1)))}
    {l₁ : List (Fin (2 * (g + g) + 2 * n) × Fin (2 * (g + g) + 2 * n) × Bool)}
    (hd : ∀ r : ↥(PureBraidGroup (2 * (g + g) + 2 * n)) →*
        ↥(PureBraidGroup (2 * (g + g) + 2 * n)),
      (∀ a b : Fin _, ∀ z : ↥(PureBraidGroup (2 * (g + g) + 2 * n)),
        (z : BraidGroup (2 * (g + g) + 2 * n)) = A a b →
        r z = if 2 * (g + g) ≤ a.val ∨ 2 * (g + g) ≤ b.val then 1 else z) → r d = 1)
    (hd' : ∀ r : ↥(PureBraidGroup (2 * (g + g) + 2 * (n + 1))) →*
        ↥(PureBraidGroup (2 * (g + g) + 2 * (n + 1))),
      (∀ a b : Fin _, ∀ z : ↥(PureBraidGroup (2 * (g + g) + 2 * (n + 1))),
        (z : BraidGroup (2 * (g + g) + 2 * (n + 1))) = A a b →
        r z = if 2 * (g + g) ≤ a.val ∨ 2 * (g + g) ≤ b.val then 1 else z) → r d' = 1)
    (hlegs : ∀ z ∈ l₁, 2 * (g + g) ≤ z.1.val)
    (hc : slideClass (2 * (g + g)) (consecutivePairs (g + g)) d =
      (l₁.map (twistClass (2 * (g + g)) (consecutivePairs (g + g)))).prod)
    (hc' : slideClass (2 * (g + g)) (consecutivePairs (g + g)) d' * ∏ a, siteClass a (col' a) =
      (∏ a, siteClass (i.succ.succAbove a) ((col a).move i.succ.succAbove)) *
        ((l₁.map fun z => (splitPlace (2 * (g + g)) i z.1, splitPlace (2 * (g + g)) i z.2.1,
          z.2.2)).map (twistClass (2 * (g + g)) (consecutivePairs (g + g)))).prod)
    (t : Fin n → ℤ) (t' : Fin (n + 1) → ℤ) :
    ∃ l : List (Fin (2 * (g + g) + 2 * n) × Fin (2 * (g + g) + 2 * n) × Bool),
      LeafMoves (2 * (g + g)) (consecutivePairs (g + g))
          (d * (two_mul_frame g n ▸ frameLegsBraid col)) t (twists l) t (MonoidHom.id _) id ∧
        LeafMoves (2 * (g + g)) (consecutivePairs (g + g))
          (twists (l.map fun z => (splitPlace (2 * (g + g)) i z.1, splitPlace (2 * (g + g)) i z.2.1,
            z.2.2))) t' (d' * (two_mul_frame g (n + 1) ▸ frameLegsBraid col')) t'
          (MonoidHom.id _) id := by
  set F := fun z : Fin (2 * (g + g) + 2 * n) × Fin (2 * (g + g) + 2 * n) × Bool =>
    (splitPlace (2 * (g + g)) i z.1, splitPlace (2 * (g + g)) i z.2.1, z.2.2) with hF
  set L := (List.finRange n).flatMap fun a => siteLetters a (col a) with hL
  -- the letters avoid the split leaf
  have hLi : ∀ z ∈ L, z.1 ≠ i := by
    intro z hz
    obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 hz
    intro e
    obtain rfl : z.1 = a := fst_of_mem_siteLetters ha
    simp [e, hi, siteLetters] at ha
  have hLF : (L.map letterTwist).map F = (L.map (mapLetter i.succ.succAbove)).map letterTwist := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun z hz => splitPlace_letterTwist i z fun e => absurd e (hLi z hz)
  have hmove : L.map (mapLetter i.succ.succAbove) = (List.finRange n).flatMap fun a =>
      siteLetters (i.succ.succAbove a) ((col a).move i.succ.succAbove) := by
    rw [hL, List.map_flatMap]
    exact List.flatMap_congr fun a _ => (siteLetters_move (Fin.strictMono_succAbove _) a _).symm
  have hprod : ∀ {m : ℕ} (f : Fin n → List (LeafLetter (g + g) m)),
      ((((List.finRange n).flatMap f).map letterTwist).map
        (twistClass (2 * (g + g)) (consecutivePairs (g + g)))).prod =
      ∏ a, (((f a).map letterTwist).map (twistClass (2 * (g + g)) (consecutivePairs (g + g)))).prod :=
    fun f => by
      rw [Fin.prod_univ_def]
      induction List.finRange n with
      | nil => simp
      | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
          List.prod_cons, ih]
  have hlegsF : ∀ z ∈ l₁.map F, 2 * (g + g) ≤ z.1.val := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    have := hlegs y hy
    simp only [hF, splitPlace]
    split_ifs <;> omega
  have hlegsL : ∀ {m : ℕ} (M : List (LeafLetter (g + g) m)),
      ∀ z ∈ M.map letterTwist, 2 * (g + g) ≤ z.1.val ∨ 2 * (g + g) ≤ z.2.1.val := fun M z hz => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
    exact Or.inl (le_letterTwist y)
  refine ⟨bandTwists n (productTwists g) ++ (L.map letterTwist ++ l₁), ?_, ?_⟩
  · refine LeafMoves.of_slideClass t (fun r hr => ?_) ?_
    · simp only [twists_append, map_mul, forget_twists_eq_one hr (hlegsL L),
        forget_twists_eq_one hr fun z hz => Or.inl (hlegs z hz), mul_one, hd r hr, one_mul,
        forget_frameLegsBraid col _ r hr]
    · rw [map_mul, slideClass_frameLegsBraid hcol, twists_append, map_mul, twists_append, map_mul,
        slideClass_twists (L.map letterTwist), slideClass_twists l₁, ← hc, hL, hprod]
      simp only [← siteClass_eq_prod]
      rw [mul_comm (slideClass _ _ d) _, mul_assoc (slideClass _ _ _) _ _]
  · rw [List.map_append, List.map_append, hLF,
      show (bandTwists n (productTwists g)).map F = bandTwists (n + 1) (productTwists g) from
        map_splitPlace_bandTwists i _]
    refine LeafMoves.of_slideClass t' (fun r hr => ?_) ?_
    · simp only [twists_append, map_mul, forget_twists_eq_one hr (hlegsL _),
        forget_twists_eq_one hr fun z hz => Or.inl (hlegsF z hz), mul_one, hd' r hr, one_mul,
        forget_frameLegsBraid col' _ r hr]
    · rw [map_mul (slideClass _ _) d', slideClass_frameLegsBraid hcol', twists_append, map_mul,
        twists_append, map_mul, slideClass_twists (List.map letterTwist _), slideClass_twists (l₁.map F), hmove,
        hprod, mul_left_comm (slideClass _ _ d'), hc']
      simp only [← siteClass_eq_prod]

/-- The letters of places where one leaf is doubled: those of the others and of the two
pieces. -/
theorem prod_siteClass_of_doubled {col : Fin n → LeafSite g n} {i : Fin n} {T : ℤ}
    (hi : col i = .free T) {col' : Fin (n + 1) → LeafSite g (n + 1)}
    (hrest : ∀ a, a ≠ i → col' (i.succ.succAbove a) = (col a).move i.succ.succAbove) :
    ∏ a, siteClass a (col' a) =
      (∏ a, siteClass (i.succ.succAbove a) ((col a).move i.succ.succAbove)) *
        (siteClass i.castSucc (col' i.castSucc) * siteClass i.succ (col' i.succ)) := by
  have e : i.succ.succAbove i = i.castSucc := Fin.succAbove_succ_self i
  have hf : ∀ a, siteClass (i.succ.succAbove a) (col' (i.succ.succAbove a)) =
      (if a = i then siteClass i.castSucc (col' i.castSucc) else 1) *
        siteClass (i.succ.succAbove a) ((col a).move i.succ.succAbove) := fun a => by
    rcases eq_or_ne a i with rfl | ha
    · simp [e, hi, LeafSite.move, siteClass]
    · rw [if_neg ha, one_mul, hrest a ha]
  rw [Fin.prod_univ_succAbove _ i.succ, Finset.prod_congr rfl fun a _ => hf a,
    Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ i)]
  simp only [← e]
  ac_rfl

end FiniteTypeFoundations.CylinderLie

end
