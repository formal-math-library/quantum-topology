/-
The frame without leaves is the identity.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.ClaspPass
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.HookIdentity
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.WordFields
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.IdentityTensor

/-!
# The word of the identity

In the plat of the frame without leaves the strands that run over other arcs pass them, so its word
has the morphism of hooks side by side, which present the identity.

## Main definitions

* `FiniteTypeFoundations.hookRow`: the word of a row of hooks as a plat.

## Main results

* `FiniteTypeFoundations.wordEq_hookRow_succ`: one more hook.
* `FiniteTypeFoundations.CylinderLie.isFrame_nil_idClass`: the frame without leaves.
-/

open TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath Gen)
open Kontsevich.Plat (WordEq)

noncomputable section

namespace FiniteTypeFoundations

/-- The clasps of a plat of `g` hooks, the last the lowest. -/
def rowClasps (g : ℕ) : List (ℕ × Bool) :=
  (List.range g).reverse.flatMap fun i => claspAt (2 * i + 1) (2 * (g + i))

/-- Caps that close `g` pairs from the left. -/
def leftCapSlabs (g : ℕ) : List (Slab RibbonCat.sig) :=
  (List.range g).map fun i => ⟨[], .cap false, pairSigns (g - (i + 1))⟩

/-- The plat of `g` hooks. -/
def hookRow (g : ℕ) : List (Slab RibbonCat.sig) :=
  (cupSlabs g).map (Slab.addLeft (pairSigns g)) ++
    crossingSlabs (rowClasps g) (pairSigns (g + g)) ++
    (leftCapSlabs g).map (Slab.addRight (pairSigns g))

/-- The caps of one more pair. -/
theorem leftCapSlabs_succ (g : ℕ) :
    leftCapSlabs (g + 1) =
      (leftCapSlabs g).map (Slab.addRight (pairSigns 1)) ++ leftCapSlabs 1 := by
  simp only [leftCapSlabs, List.range_succ, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    simp [Slab.addRight, ← pairSigns_add, show g - i = g - (i + 1) + 1 by omega]
  · simp

/-- The caps go from pairs to nothing. -/
theorem isPath_leftCapSlabs : ∀ g, IsPath (pairSigns g) (leftCapSlabs g) []
  | 0 => rfl
  | g + 1 => by
    rw [leftCapSlabs_succ, pairSigns_add]
    exact ((isPath_leftCapSlabs g).addRight (S := RibbonCat.sig) (pairSigns 1)).append
      (show IsPath (pairSigns 1) (leftCapSlabs 1) [] from ⟨rfl, rfl⟩)

/-- Slabs between further passive strands on the left. -/
private theorem map_addLeft_addLeft (A B : List Bool) (W : List (Slab RibbonCat.sig)) :
    (W.map (Slab.addLeft B)).map (Slab.addLeft A) = W.map (Slab.addLeft (A ++ B)) := by
  simp [List.map_map, Function.comp_def, Slab.addLeft, List.append_assoc]

/-- Slabs between further passive strands on the right. -/
private theorem map_addRight_addRight (A B : List Bool) (W : List (Slab RibbonCat.sig)) :
    (W.map (Slab.addRight B)).map (Slab.addRight A) = W.map (Slab.addRight (B ++ A)) := by
  simp [List.map_map, Function.comp_def, Slab.addRight, List.append_assoc]

/-- Passive strands on the two sides come in either order. -/
private theorem map_addRight_addLeft (A B : List Bool) (W : List (Slab RibbonCat.sig)) :
    (W.map (Slab.addLeft A)).map (Slab.addRight B) =
      (W.map (Slab.addRight B)).map (Slab.addLeft A) := by
  simp [List.map_map, Function.comp_def, Slab.addLeft, Slab.addRight]

/-- No passive strands on the left. -/
private theorem map_addLeft_nil (W : List (Slab RibbonCat.sig)) :
    W.map (Slab.addLeft ([] : List Bool)) = W :=
  List.map_id'' (fun _ => rfl) W

/-- No passive strands on the right. -/
private theorem map_addRight_nil (W : List (Slab RibbonCat.sig)) :
    W.map (Slab.addRight ([] : List Bool)) = W :=
  List.map_id'' (fun s => by simp [Slab.addRight]) W

/-- The caps of one pair. -/
private theorem leftCapSlabs_one : leftCapSlabs 1 = [⟨[], .cap false, []⟩] := rfl

/-- Crossings which permute nothing in succession. -/
theorem crossingSlabs_flatMap {ι : Type*} (f : ι → List (ℕ × Bool)) (M : List Bool) :
    ∀ l : List ι, (∀ i ∈ l, permuteBy (f i) M = M) →
      crossingSlabs (l.flatMap f) M = l.flatMap fun i => crossingSlabs (f i) M
  | [], _ => rfl
  | i :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, crossingSlabs_append, h i List.mem_cons_self,
      crossingSlabs_flatMap f M l fun j hj => h j (List.mem_cons_of_mem _ hj)]

/-- The two halves of the signs of pairs about the legs of a clasp. -/
theorem pairSigns_split (i k r : ℕ) :
    pairSigns (i + (1 + (k + (1 + r)))) =
      (pairSigns i ++ [true]) ++ (false :: (pairSigns k ++ [true]) ++ (false :: pairSigns r)) := by
  simp [pairSigns_add, show pairSigns 1 = [true, false] from rfl]

/-- A clasp of two arcs permutes nothing. -/
theorem permuteBy_claspAt_pairSigns {g i : ℕ} (hi : i < g) :
    permuteBy (claspAt (2 * i + 1) (2 * (g + i))) (pairSigns (g + g)) = pairSigns (g + g) := by
  rw [show g + g = i + (1 + ((g - 1) + (1 + (g - i - 1)))) by omega, pairSigns_split]
  exact permuteBy_claspAt _ _ _ false true (by simp [length_pairSigns])
    (by simp [length_pairSigns]; omega)

/-- The crossings of a clasp of two arcs are on their strands. -/
theorem lt_of_mem_claspAt_pairs {g i : ℕ} (hi : i < g) {x : ℕ × Bool}
    (hx : x ∈ claspAt (2 * i + 1) (2 * (g + i))) : x.1 + 1 < (pairSigns (g + g)).length := by
  rw [show 2 * (g + i) = 2 * i + 1 + (2 * (g - 1)) + 1 by omega, claspAt_add] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have := lt_of_mem_claspAt _ y hy
  simp [length_pairSigns]
  omega

/-- The slabs of a row of clasps go from the pairs to themselves. -/
theorem isPath_rowClasps {g : ℕ} : ∀ l : List ℕ, (∀ i ∈ l, i < g) →
    IsPath (pairSigns (g + g))
      (l.flatMap fun i => crossingSlabs (claspAt (2 * i + 1) (2 * (g + i))) (pairSigns (g + g)))
      (pairSigns (g + g))
  | [], _ => rfl
  | i :: l, h => by
    have hi := h i List.mem_cons_self
    have hp := isPath_crossingSlabs (claspAt (2 * i + 1) (2 * (g + i)))
      (M := pairSigns (g + g)) fun x hx => lt_of_mem_claspAt_pairs hi hx
    rw [permuteBy_claspAt_pairSigns hi] at hp
    exact hp.append (isPath_rowClasps l fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- The cap of the last bottom pair. -/
private abbrev midCap (g : ℕ) : Slab RibbonCat.sig :=
  ⟨pairSigns g, .cap false, pairSigns (g + 1)⟩

/-- The cap of the last bottom pair passes the clasps of the others. -/
private theorem wordEq_clasps_midCap {g : ℕ} : ∀ l : List ℕ, (∀ i ∈ l, i < g) →
    WordEq (pairSigns (g + 1 + (g + 1))) (pairSigns (g + g) ++ pairSigns 1)
      ((l.flatMap fun i => crossingSlabs (claspAt (2 * i + 1) (2 * (g + 1 + i)))
        (pairSigns (g + 1 + (g + 1)))) ++ [midCap g])
      (midCap g :: (l.flatMap fun i =>
        crossingSlabs (claspAt (2 * i + 1) (2 * (g + i))) (pairSigns (g + g))).map
          (Slab.addRight (pairSigns 1)))
  | [], _ => by
    refine .refl (show IsPath _ [midCap g] _ from ⟨?_, ?_⟩)
    · simp [Slab.src, Gen.dom, pairSigns_add, show pairSigns 1 = [true, false] from rfl]
    · show Slab.tgt _ = _
      simp [Slab.tgt, Gen.cod, pairSigns_add]
  | i :: l, h => by
    have hi := h i List.mem_cons_self
    have ih := wordEq_clasps_midCap l fun j hj => h j (List.mem_cons_of_mem _ hj)
    obtain ⟨k, rfl⟩ : ∃ k, g = i + (1 + k) := ⟨g - i - 1, by omega⟩
    have hrest : IsPath (pairSigns (i + (1 + k) + (i + (1 + k))) ++ pairSigns 1)
        ((l.flatMap fun j => crossingSlabs (claspAt (2 * j + 1) (2 * (i + (1 + k) + j)))
          (pairSigns (i + (1 + k) + (i + (1 + k))))).map (Slab.addRight (pairSigns 1)))
        (pairSigns (i + (1 + k) + (i + (1 + k))) ++ pairSigns 1) :=
      (isPath_rowClasps l fun j hj => h j (List.mem_cons_of_mem _ hj)).addRight
        (S := RibbonCat.sig) _
    have hW : IsPath (pairSigns k ++ pairSigns 1 ++ pairSigns i)
        ([⟨pairSigns k, .cap false, pairSigns i⟩] : List (Slab RibbonCat.sig))
        (pairSigns k ++ pairSigns i) :=
      ⟨by simp [Slab.src, Gen.dom, show pairSigns 1 = [true, false] from rfl],
        show Slab.tgt _ = _ by simp [Slab.tgt, Gen.cod]⟩
    have e := wordEq_claspAt_pass false true hW (pairSigns i ++ [true]) (false :: pairSigns (k + 1))
      (p := 2 * i + 1) (q := 2 * (i + (1 + k) + 1 + i)) (q' := 2 * (i + (1 + k) + i))
      (by simp [length_pairSigns]) (by simp [length_pairSigns]; omega)
      (by simp [length_pairSigns]; omega)
    have hM : pairSigns (i + (1 + k) + 1 + (i + (1 + k) + 1)) = pairSigns i ++ [true] ++
        (false :: (pairSigns k ++ pairSigns 1 ++ pairSigns i ++ [true]) ++
          (false :: pairSigns (k + 1))) := by
      rw [show i + (1 + k) + 1 + (i + (1 + k) + 1) = i + (1 + ((k + 1 + i) + (1 + (k + 1)))) by
        omega, pairSigns_split, pairSigns_add (k + 1), pairSigns_add k 1]
    have hM' : pairSigns (i + (1 + k) + (i + (1 + k))) ++ pairSigns 1 = pairSigns i ++ [true] ++
        (false :: (pairSigns k ++ pairSigns i ++ [true]) ++ (false :: pairSigns (k + 1))) := by
      rw [← pairSigns_add, show i + (1 + k) + (i + (1 + k)) + 1 =
        i + (1 + ((k + i) + (1 + (k + 1)))) by omega, pairSigns_split, pairSigns_add k i]
    have hcap : (([⟨pairSigns k, .cap false, pairSigns i⟩] : List (Slab RibbonCat.sig)).map
        (Slab.addRight ([true] ++ false :: pairSigns (k + 1)))).map
          (Slab.addLeft (pairSigns i ++ [true] ++ [false])) = [midCap (i + (1 + k))] := by
      simp [midCap, Slab.addLeft, Slab.addRight, pairSigns_add,
        show pairSigns 1 = [true, false] from rfl]
    rw [hcap, ← hM, ← hM', (crossingSlabs_append_right (pairSigns 1) _ _
      fun x hx => lt_of_mem_claspAt_pairs hi hx).1] at e
    have hKi := isPath_crossingSlabs (claspAt (2 * i + 1) (2 * (i + (1 + k) + 1 + i)))
      (M := pairSigns (i + (1 + k) + 1 + (i + (1 + k) + 1))) fun x hx => by
        exact lt_of_mem_claspAt_pairs (g := i + (1 + k) + 1) (by omega) hx
    rw [permuteBy_claspAt_pairSigns (show i < i + (1 + k) + 1 by omega)] at hKi
    have s := (WordEq.append_left hKi ih).trans (by
      simpa [List.append_assoc] using e.append_right hrest)
    simpa [List.append_assoc, List.map_append] using s

/-- **One more hook.** -/
theorem wordEq_hookRow_succ (g : ℕ) :
    WordEq (pairSigns (g + 1)) (pairSigns (g + 1)) (hookRow (g + 1))
      (hookPlat.map (Slab.addLeft (pairSigns g)) ++
        (hookRow g).map (Slab.addRight (pairSigns 1))) := by
  have hM : pairSigns (g + 1 + (g + 1)) =
      (pairSigns g ++ [true]) ++ (false :: (pairSigns g ++ [true]) ++ [false]) := by
    rw [show g + 1 + (g + 1) = g + (1 + (g + (1 + 0))) by omega, pairSigns_split]
    rfl
  have hP : pairSigns 1 = [true, false] := rfl
  have hlast : ∀ l : List ℕ, (∀ i ∈ l, i < g + 1) →
      crossingSlabs (l.flatMap fun i => claspAt (2 * i + 1) (2 * (g + 1 + i)))
        (pairSigns (g + 1 + (g + 1))) =
        l.flatMap fun i => crossingSlabs (claspAt (2 * i + 1) (2 * (g + 1 + i)))
          (pairSigns (g + 1 + (g + 1))) := fun l hl =>
    crossingSlabs_flatMap _ _ l fun i hi => permuteBy_claspAt_pairSigns (hl i hi)
  have hrow : crossingSlabs (rowClasps g) (pairSigns (g + g)) =
      (List.range g).reverse.flatMap fun i =>
        crossingSlabs (claspAt (2 * i + 1) (2 * (g + i))) (pairSigns (g + g)) :=
    crossingSlabs_flatMap _ _ _ fun i hi => permuteBy_claspAt_pairSigns
      (List.mem_range.1 (List.mem_reverse.1 hi))
  let Kg := crossingSlabs (claspAt (2 * g + 1) (2 * (g + 1 + g))) (pairSigns (g + 1 + (g + 1)))
  let K₀ := crossingSlabs (claspAt (2 * g + 1) (2 * g + 2)) (pairSigns (g + 1) ++ pairSigns 1)
  let Cl := (List.range g).reverse.flatMap fun i =>
    crossingSlabs (claspAt (2 * i + 1) (2 * (g + 1 + i))) (pairSigns (g + 1 + (g + 1)))
  let cupsMid := ((cupSlabs g).map (Slab.addRight (pairSigns 1))).map
    (Slab.addLeft (pairSigns (g + 1)))
  let cupLast := (cupSlabs 1).map (Slab.addLeft (pairSigns (g + 1)))
  have hdec : hookRow (g + 1) =
      ((cupSlabs g).map (Slab.addLeft (pairSigns (g + 1))) ++
        ((cupSlabs 1).map (Slab.addLeft (pairSigns g))).map (Slab.addLeft (pairSigns (g + 1)))) ++
      (Kg ++ Cl) ++ ((leftCapSlabs g).map (Slab.addRight (pairSigns 1)) ++ leftCapSlabs 1).map
        (Slab.addRight (pairSigns (g + 1))) := by
    rw [hookRow, cupSlabs_add g 1, leftCapSlabs_succ g, List.map_append]
    simp only [rowClasps, Kg, Cl]
    rw [hlast _ fun i hi => List.mem_range.1 (List.mem_reverse.1 hi), List.range_succ,
      List.reverse_append, List.reverse_singleton, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  -- the last cup comes first
  have pc := isPath_cupSlabs g
  have e1 : WordEq (pairSigns (g + 1)) (pairSigns (g + 1 + (g + 1)))
      ((cupSlabs g).map (Slab.addLeft (pairSigns (g + 1))) ++
        ((cupSlabs 1).map (Slab.addLeft (pairSigns g))).map (Slab.addLeft (pairSigns (g + 1))))
      (cupLast ++ cupsMid) := by
    have h := (WordEq.exchange pc (isPath_cupSlabs 1)).addLeft (pairSigns (g + 1))
    simpa [cupLast, cupsMid, map_addLeft_addLeft, map_addRight_addRight, map_addLeft_nil,
      map_addRight_nil, -List.map_map, map_addRight_addLeft,
      pairSigns_add, List.append_assoc] using h
  -- the cups in between pass the last clasp
  have e2 : WordEq (pairSigns (g + 1) ++ pairSigns 1) (pairSigns (g + 1 + (g + 1)))
      (cupsMid ++ Kg) (K₀ ++ cupsMid) := by
    have h := wordEq_claspAt_pass false true pc (pairSigns g ++ [true]) [false] (p := 2 * g + 1)
      (q := 2 * g + 2) (q' := 2 * (g + 1 + g)) (by simp [length_pairSigns])
      (by simp [length_pairSigns]) (by simp [length_pairSigns]; omega)
    rw [← hM] at h
    simpa [cupsMid, K₀, Kg, hP, pairSigns_add, Slab.addLeft, Slab.addRight, Function.comp_def]
      using h.symm
  -- the cap in the middle comes first
  have e3 : WordEq (pairSigns (g + 1 + (g + 1))) (pairSigns (g + 1))
      (((leftCapSlabs g).map (Slab.addRight (pairSigns 1)) ++ leftCapSlabs 1).map
        (Slab.addRight (pairSigns (g + 1))))
      ([midCap g] ++ (leftCapSlabs g).map (Slab.addRight (pairSigns (g + 1)))) := by
    have h := (WordEq.exchange (isPath_leftCapSlabs g)
      (isPath_leftCapSlabs 1)).addRight (pairSigns (g + 1))
    simpa [leftCapSlabs_one, midCap, map_addLeft_addLeft, map_addRight_addRight, map_addLeft_nil,
      map_addRight_nil, -List.map_map, map_addRight_addLeft, Slab.addLeft, Slab.addRight,
      pairSigns_add, List.append_assoc] using h
  have e4 := wordEq_clasps_midCap (g := g) (List.range g).reverse
    fun i hi => List.mem_range.1 (List.mem_reverse.1 hi)
  -- the cap passes the cups in between
  have e5 : WordEq (pairSigns (g + 1) ++ pairSigns 1) (pairSigns (g + g) ++ pairSigns 1)
      (cupsMid ++ [midCap g])
      ([⟨pairSigns g, .cap false, pairSigns 1⟩] ++
        ((cupSlabs g).map (Slab.addLeft (pairSigns g))).map (Slab.addRight (pairSigns 1))) := by
    have h := ((WordEq.exchange (isPath_leftCapSlabs 1) pc).addRight (pairSigns 1)).addLeft
      (pairSigns g)
    simpa [cupsMid, leftCapSlabs_one, midCap, map_addLeft_addLeft, map_addRight_addRight,
      map_addLeft_nil, map_addRight_nil, -List.map_map, map_addRight_addLeft, Slab.addLeft,
      Slab.addRight, pairSigns_add, List.append_assoc] using h.symm
  have pCupLast : IsPath (pairSigns (g + 1)) cupLast (pairSigns (g + 1) ++ pairSigns 1) := by
    simpa using (isPath_cupSlabs 1).addLeft (S := RibbonCat.sig) (pairSigns (g + 1))
  have pMid : IsPath (pairSigns (g + 1) ++ pairSigns 1) cupsMid (pairSigns (g + 1 + (g + 1))) :=
    by
      simpa [cupsMid, pairSigns_add, List.append_assoc] using
        (pc.addRight (S := RibbonCat.sig) (pairSigns 1)).addLeft
          (S := RibbonCat.sig) (pairSigns (g + 1))
  have hCl : IsPath (pairSigns (g + 1 + (g + 1))) Cl (pairSigns (g + 1 + (g + 1))) :=
    isPath_rowClasps _ fun i hi => by
      have := List.mem_range.1 (List.mem_reverse.1 hi); omega
  have hcaps : IsPath (pairSigns (g + g) ++ pairSigns 1)
      ((leftCapSlabs g).map (Slab.addRight (pairSigns (g + 1)))) (pairSigns (g + 1)) := by
    simpa [pairSigns_add, List.append_assoc] using
      (isPath_leftCapSlabs g).addRight (S := RibbonCat.sig) (pairSigns (g + 1))
  have hKg : IsPath (pairSigns (g + 1 + (g + 1))) Kg (pairSigns (g + 1 + (g + 1))) := by
    have h := isPath_crossingSlabs (claspAt (2 * g + 1) (2 * (g + 1 + g)))
      (M := pairSigns (g + 1 + (g + 1))) fun x hx => lt_of_mem_claspAt_pairs (by omega) hx
    rwa [permuteBy_claspAt_pairSigns (show g < g + 1 by omega)] at h
  have hK₀ : IsPath (pairSigns (g + 1) ++ pairSigns 1) K₀ (pairSigns (g + 1) ++ pairSigns 1) := by
    obtain ⟨-, h, -⟩ := e2
    obtain ⟨a, h₁, h₂⟩ := Autonomous.WordCat.isPath_append_iff.1 h
    obtain rfl := RibbonCat.isPath_src_unique pMid h₂
    exact h₁
  have t1 := e1.append (e3.append_left (hKg.append hCl))
  have t2 := WordEq.append_left ((pCupLast.append pMid).append hKg) (e4.append_right hcaps)
  have hrestg : IsPath (pairSigns (g + g) ++ pairSigns 1)
      ((crossingSlabs (rowClasps g) (pairSigns (g + g))).map (Slab.addRight (pairSigns 1)))
      (pairSigns (g + g) ++ pairSigns 1) := by
    rw [hrow]
    exact (isPath_rowClasps _ fun i hi => List.mem_range.1 (List.mem_reverse.1 hi)).addRight
      (S := RibbonCat.sig) _
  rw [← hrow] at t2
  obtain ⟨hmid, -, -⟩ := e4
  have t3 := WordEq.append_left pCupLast (e2.append_right
    ((show IsPath (pairSigns (g + 1 + (g + 1))) [midCap g] (pairSigns (g + g) ++ pairSigns 1) from
      ⟨by simp [Slab.src, Gen.dom, pairSigns_add, hP],
        show Slab.tgt _ = _ by simp [Slab.tgt, Gen.cod, pairSigns_add]⟩).append
          (hrestg.append hcaps)))
  have t4 := WordEq.append_left (pCupLast.append hK₀) (e5.append_right (hrestg.append hcaps))
  rw [hdec]
  have hh : hookPlat.map (Slab.addLeft (pairSigns g)) ++
      (hookRow g).map (Slab.addRight (pairSigns 1)) =
      cupLast ++ K₀ ++ ([⟨pairSigns g, .cap false, pairSigns 1⟩] ++
        ((cupSlabs g).map (Slab.addLeft (pairSigns g))).map (Slab.addRight (pairSigns 1)) ++
          ((crossingSlabs (rowClasps g) (pairSigns (g + g))).map (Slab.addRight (pairSigns 1)) ++
            (leftCapSlabs g).map (Slab.addRight (pairSigns (g + 1))))) := by
    have hk : K₀ = (crossingSlabs (claspAt 1 2) [true, false, true, false]).map
        (Slab.addLeft (pairSigns g)) := by
      rw [← crossingSlabs_append_left _ _ _ fun x hx => by
        simp [claspAt, undoCrossings] at hx; rcases hx with rfl; simp]
      simp [K₀, claspAt, shiftBy, undoCrossings, length_pairSigns, pairSigns_add, hP, add_comm]
    simp [hookRow, hk, cupLast, platSlabs, cupSlabs, twistSlabs, hP, pairSigns_add,
      List.finRange_succ, show pairSigns 0 = [] from rfl,
      show pairSigns 2 = [true, false, true, false] from rfl,
      List.map_append, List.map_map, Function.comp_def, Slab.addLeft, Slab.addRight]
  rw [hh]
  simp only [List.append_assoc, List.cons_append, List.nil_append] at t1 t2 t3 t4 ⊢
  exact t1.trans (t2.trans (t3.trans t4))

/-- A row of hooks presents the identity. -/
theorem presentsWord_hookRow : ∀ g, PresentsWord (pairSigns g) (pairSigns g) (hookRow g)
    (idClass g).1
  | 0 => presentsWord_nil
  | g + 1 => by
    have ih := presentsWord_hookRow g
    have h := ih.tensor presentsWord_hook
    have e : (LagrangianClass.tensor (idClass g) (idClass 1)).1 = (idClass (g + 1)).1 :=
      CobordismClass.tensor_mk (Cobordism.isTensor_identity g 1)
    obtain ⟨h₁, h₂, he⟩ := wordEq_hookRow_succ g
    exact e ▸ h.congr h₁ fun _ => he.symm

namespace CylinderLie

/-- **The frame without leaves is the identity.** -/
theorem isFrame_nil_idClass {g : ℕ} :
    IsFrame (g := g) (m := 0) Fin.elim0 (idClass g : LagrangianClass g (g + 0)) := by
  refine ⟨fun a => a.elim0, ?_⟩
  have ht : ∀ a : Fin (g + 0), frameTwists (g := g) (Fin.elim0 : Fin 0 → LeafSite g 0) a = 0 :=
    fun a => by
      refine Fin.addCases (fun i => ?_) (fun i => i.elim0) a
      exact Fin.addCases_left i
  have hc : frameCrossings (Fin.elim0 : Fin 0 → LeafSite g 0) = rowClasps g := by
    have h : (List.finRange g).map Fin.val = List.range g :=
      List.ext_getElem (by simp) (by simp)
    simp only [frameCrossings, List.finRange_zero, List.flatMap_nil, List.nil_append,
      List.append_nil, rowClasps, ← h, ← List.map_reverse, List.flatMap_map]
    rfl
  have e : platSlabs g (g + 0) (frameTwists (Fin.elim0 : Fin 0 → LeafSite g 0))
      (frameCrossings (Fin.elim0 : Fin 0 → LeafSite g 0)) = hookRow g := by
    rw [platSlabs, hc]
    simp [ht, twistSlabs, hookRow, cupSlabs, leftCapSlabs, List.map_map, Function.comp_def,
      Slab.addLeft, Slab.addRight, ← pairSigns_add]
    rw [List.flatMap_eq_nil_iff.2 fun _ _ => rfl, List.nil_append]
    refine congrArg _ (congrArg _ (List.map_congr_left fun a ha => ?_))
    rw [List.mem_range] at ha
    congr 2
    omega
  show PresentsWord _ _ _ _
  rw [e]
  exact presentsWord_hookRow g

end CylinderLie

end FiniteTypeFoundations

end
