import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Basic
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.CutTarget
import Canon.Lemmas.Kontsevich.Combinatorial.OfShapes
import Canon.Lemmas.Skein.Biangle.RibbonModel

/-!
# Levels with a given picture

A word of signs is its bracketing with its signs. So a slab with the picture of a level, between
two lists of directions, is the picture of a level of the same shape with these directions.

## Main results

* `FiniteTypeFoundations.word_ext`: a word of signs is its bracketing with its signs.
* `FiniteTypeFoundations.orientedRow_slabRow`: a slab fits the directions between which it leads.
* `FiniteTypeFoundations.exists_level_of_picture`: the level of a slab.
-/

namespace FiniteTypeFoundations

open Kontsevich
open Kontsevich.CutWalk (slabRow piece)
open Autonomous.WordCat (Slab Gen IsPath)
open TangleB (RibbonCat)
open Skein.Biangle (ofGen ofSlab ofSlabs)
open Diagram (Elementary)

/-- A word of signs is determined by its bracketing and its signs. -/
theorem word_ext {w w' : NonAssocWord Bool} (hu : Level.unsigned w = Level.unsigned w')
    (hs : Level.signList w = Level.signList w') : w = w' := by
  have hmap : ∀ m : FreeMagma Bool,
      Level.unsigned ((m : WithOne (FreeMagma Bool)) : NonAssocWord Bool) =
        ((FreeMagma.map (fun _ => ()) m : FreeMagma Unit) : WithOne (FreeMagma Unit)) :=
    fun _ => rfl
  have hlen : ∀ m : FreeMagma Bool, (Level.signList (m : WithOne (FreeMagma Bool))).length =
      (FreeMagma.map (fun _ => ()) m : FreeMagma Unit).length := by
    intro m
    induction m using FreeMagma.recOnMul with
    | ih1 x => rfl
    | ih2 u v hu hv =>
      rw [WithOne.coe_mul, Level.signList_mul, List.length_append, hu, hv, map_mul]
      rfl
  have key : ∀ m m' : FreeMagma Bool,
      FreeMagma.map (fun _ => ()) m = FreeMagma.map (fun _ => ()) m' →
      Level.signList (m : WithOne (FreeMagma Bool)) =
        Level.signList (m' : WithOne (FreeMagma Bool)) → m = m' := by
    intro m
    induction m using FreeMagma.recOnMul with
    | ih1 x =>
      intro m' hu' hs'
      cases m' with
      | of y => exact congrArg FreeMagma.of (List.singleton_injective hs')
      | mul u v => exact absurd hu' (by intro h; cases h)
    | ih2 u v ihu ihv =>
      intro m' hu' hs'
      cases m' with
      | of y => exact absurd hu' (by intro h; cases h)
      | mul u' v' =>
        obtain ⟨h1, h2⟩ : FreeMagma.map (fun _ => ()) u = FreeMagma.map (fun _ => ()) u' ∧
            FreeMagma.map (fun _ => ()) v = FreeMagma.map (fun _ => ()) v' := by
          rw [show FreeMagma.mul u' v' = u' * v' from rfl, map_mul, map_mul] at hu'
          injection hu' with h1 h2
          exact ⟨h1, h2⟩
        change Level.signList ((u * v : FreeMagma Bool) : WithOne (FreeMagma Bool)) =
          Level.signList ((u' * v' : FreeMagma Bool) : WithOne (FreeMagma Bool)) at hs'
        rw [WithOne.coe_mul, WithOne.coe_mul, Level.signList_mul, Level.signList_mul] at hs'
        obtain ⟨e1, e2⟩ := List.append_inj hs' (by rw [hlen, hlen, h1])
        rw [ihu u' h1 e1, ihv v' h2 e2]
        rfl
  revert hu hs
  refine WithOne.cases_on w ?_ fun m => ?_ <;> refine WithOne.cases_on w' ?_ fun m' => ?_
  · exact fun _ _ => rfl
  · exact fun hu _ => absurd hu (by rw [hmap]; exact WithOne.one_ne_coe)
  · exact fun hu _ => absurd hu (by rw [hmap]; exact WithOne.coe_ne_one)
  · intro hu hs
    rw [hmap, hmap, WithOne.coe_inj] at hu
    rw [key m m' hu hs]

/-- Vertical strands fit equal directions on both sides. -/
theorem orientedRow_replicate_id_append (A : List Bool) (s : List Elementary) (t b : List Bool) :
    Diagram.Sliced.orientedRow (List.replicate A.length Elementary.id ++ s) (A ++ t) (A ++ b) =
      Diagram.Sliced.orientedRow s t b := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    simp [List.replicate_succ, Diagram.Sliced.orientedRow, ih]

/-- A slab fits the directions between which it leads. -/
theorem orientedRow_slabRow {s : Slab RibbonCat.sig} {t b : List Bool}
    (h : IsPath (b.map not) [s] (t.map not)) :
    Diagram.Sliced.orientedRow (slabRow s) t b = true := by
  obtain ⟨hb, ht⟩ : b.map not = s.src ∧ s.tgt = t.map not := by
    simpa [IsPath] using h
  have hnot : ∀ l : List Bool, (l.map not).map not = l := fun l => by
    simp [List.map_map, Function.comp_def]
  rw [← hnot t, ← hnot b, hb, ← ht]
  obtain ⟨L, g, R⟩ := s
  simp only [slabRow, Slab.src, Slab.tgt, List.map_append, List.append_assoc]
  rw [← List.length_map (f := not) (as := L), orientedRow_replicate_id_append,
    ← List.length_map (f := not) (as := R)]
  have hR : Diagram.Sliced.orientedRow (List.replicate (R.map not).length Elementary.id)
      (R.map not) (R.map not) = true := by
    simpa [Diagram.Sliced.orientedRow] using
      orientedRow_replicate_id_append (R.map not) [] [] []
  rcases g with ⟨p, u, v⟩ | u | u
  · cases p <;> simpa [piece, Gen.dom, Gen.cod, Diagram.Sliced.orientedRow] using hR
  · simpa [piece, Gen.dom, Gen.cod, Diagram.Sliced.orientedRow] using hR
  · simpa [piece, Gen.dom, Gen.cod, Diagram.Sliced.orientedRow] using hR

/-- Slabs with one picture between the same signs are equal. -/
theorem slab_eq_of_picture {s s' : Slab RibbonCat.sig} {u v : List Bool}
    (h : IsPath u [s] v) (h' : IsPath u [s'] v) (hp : ∀ b, ofSlab b s = ofSlab b s') : s = s' := by
  obtain ⟨hu, hv⟩ : u = s.src ∧ s.tgt = v := by simpa [IsPath] using h
  obtain ⟨hu', hv'⟩ : u = s'.src ∧ s'.tgt = v := by simpa [IsPath] using h'
  have hsrc : s.src = s'.src := hu.symm.trans hu'
  have htgt : s.tgt = s'.tgt := hv.trans hv'.symm
  obtain ⟨L, g, R⟩ := s
  obtain ⟨L', g', R'⟩ := s'
  have hT := hp true
  simp only [ofSlab, Skein.Biangle.Slice.mk.injEq] at hT
  simp only [Slab.src, Slab.tgt] at hsrc htgt
  obtain ⟨rfl, hsrc⟩ := List.append_inj hsrc hT.1
  have htgt := List.append_cancel_left htgt
  rcases g with ⟨p, x, y⟩ | x | x <;> rcases g' with ⟨p', x', y'⟩ | x' | x' <;>
    (try cases p) <;> (try cases p') <;>
    simp [ofGen, Gen.dom, Gen.cod] at hT hsrc htgt <;> simp_all

/-- The picture of a level depends only on its shape. -/
theorem ofSlabs_levelSlab_eq {l l' : Level} (h : l.shape = l'.shape) (b : Bool) :
    ofSlabs b (levelSlab l).toList = ofSlabs b (levelSlab l').toList := by
  have hlen : ∀ w : NonAssocWord Bool,
      (Level.signList w).length = (Level.unsigned w).length := fun w => by
    rw [QTangleDecomposition.length_signList]
  have hT : (Level.signList l.top).length = (Level.signList l'.top).length := by
    rw [hlen, hlen, l.unsigned_top, l'.unsigned_top, h]
  have hB : (Level.signList l.bottom).length = (Level.signList l'.bottom).length := by
    rw [hlen, hlen, l.unsigned_bottom, l'.unsigned_bottom, h]
  obtain ⟨sh, t₁, b₁, ht₁, hb₁, ho₁⟩ := l
  obtain ⟨sh', t₂, b₂, ht₂, hb₂, ho₂⟩ := l'
  dsimp only at h hT hB
  subst h
  cases sh <;> simp [levelSlab, ofSlab, ofGen, hT, hB]

/-- **The level of a slab.** Over a shape, a word of slabs with the picture of a level of this
shape that leads from one word of signs to another one is the picture of the level of this shape
between the two words. -/
theorem exists_level_of_picture (l : Level) {wt wb : NonAssocWord Bool}
    (ht : Level.unsigned wt = l.shape.above) (hb : Level.unsigned wb = l.shape.below)
    {W : List (Slab RibbonCat.sig)} (hW : IsPath (boundarySigns wb) W (boundarySigns wt))
    (hp : ∀ b, ofSlabs b W = ofSlabs b (levelSlab l).toList) :
    ∃ l' : Level, l'.shape = l.shape ∧ l'.top = wt ∧ l'.bottom = wb ∧
      (levelSlab l').toList = W := by
  obtain ⟨hs, hn⟩ := DrawnTangle.row_eq_of_levelSlab l
  cases hl : levelSlab l with
  | none =>
    rw [hl] at hp
    obtain rfl : W = [] := by simpa [ofSlabs] using hp true
    have he : Level.signList wt = Level.signList wb := by
      have h : boundarySigns wb = boundarySigns wt := hW
      exact (List.map_injective_iff.2 Bool.not_injective) h.symm
    have hlen : (Level.signList l.top).length = (Level.signList wt).length := by
      rw [QTangleDecomposition.length_signList, QTangleDecomposition.length_signList, l.unsigned_top, ht]
    refine ⟨⟨l.shape, wt, wb, ht, hb, ?_⟩, rfl, rfl, rfl, ?_⟩
    · rw [hn hl, hlen, he]
      simpa [Diagram.Sliced.orientedRow] using
        orientedRow_replicate_id_append (Level.signList wb) [] [] []
    · generalize hl' : (⟨l.shape, wt, wb, ht, hb, _⟩ : Level) = l'
      have e := ofSlabs_levelSlab_eq (l := l') (l' := l) (by rw [← hl']) true
      rw [hl] at e
      simpa [ofSlabs] using e
  | some s =>
    rw [hl] at hp
    match W, hW, hp with
    | [], _, hp => simp [ofSlabs] at hp
    | _ :: _ :: _, _, hp => simp [ofSlabs] at hp
    | [s'], hW, hp =>
      have hpic : ∀ b, ofSlab b s' = ofSlab b s := fun b => by simpa [ofSlabs] using hp b
      have hright : s'.right.length = s.right.length := by
        have hB : (boundarySigns wb).length = (boundarySigns l.bottom).length := by
          simp only [boundarySigns, List.length_map]
          rw [QTangleDecomposition.length_signList, QTangleDecomposition.length_signList, hb,
            l.unsigned_bottom]
        have h1 : boundarySigns wb = s'.src := (by simpa [IsPath] using hW : _ ∧ _).1
        have h2 : boundarySigns l.bottom = s.src := by
          have := isPath_levelSlab l
          rw [hl] at this
          exact (by simpa [IsPath] using this : _ ∧ _).1
        have hT := congrArg Skein.Biangle.Piece.source
          (Skein.Biangle.Slice.mk.inj (hpic true)).2
        rw [Skein.Biangle.source_ofGen, Skein.Biangle.source_ofGen] at hT
        rw [h1, h2] at hB
        simp only [Slab.src, List.length_append, hT,
          (Skein.Biangle.Slice.mk.inj (hpic true)).1] at hB
        omega
      have hrow : slabRow s' = slabRow s := by
        have h1 := Skein.Biangle.Slice.mk.inj (hpic true)
        have hpiece : piece s'.gen = piece s.gen := by
          rcases hg : s'.gen with ⟨p, x, y⟩ | x | x <;>
            rcases hg' : s.gen with ⟨p', x', y'⟩ | x' | x' <;>
            (try cases p) <;> (try cases p') <;>
            simp [hg, hg', ofGen, piece] at h1 ⊢
        rw [slabRow, slabRow, hright, hpiece, h1.1]
      refine ⟨⟨l.shape, wt, wb, ht, hb, ?_⟩, rfl, rfl, rfl, ?_⟩
      · rw [hs s hl, ← hrow]
        exact orientedRow_slabRow hW
      · generalize hl' : (⟨l.shape, wt, wb, ht, hb, _⟩ : Level) = l'
        have e : ∀ b, ofSlabs b (levelSlab l').toList = ofSlabs b [s'] := fun b => by
          rw [ofSlabs_levelSlab_eq (l := l') (l' := l) (by rw [← hl']) b, hl]
          exact (hp b).symm
        cases hs' : levelSlab l' with
        | none => simpa [hs', ofSlabs] using e true
        | some s'' =>
          have hpath := isPath_levelSlab l'
          rw [hs'] at hpath e
          rw [← hl'] at hpath
          rw [Option.toList_some]
          exact congrArg (fun x => [x])
            (slab_eq_of_picture hpath hW fun b => by simpa [ofSlabs] using e b)

end FiniteTypeFoundations
