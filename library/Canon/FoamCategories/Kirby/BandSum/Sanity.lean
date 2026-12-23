/-
Tests of framed band sums.
-/
import Canon.FoamCategories.Kirby.BandSum
import Canon.FoamCategories.Kirby.Framing.Sanity
import Canon.FoamCategories.Kirby.TangleWord.Sanity
import Canon.Lemmas.FoamCategories.Kirby.CableTyping
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# Tests of band sums

* A push-off lies on the chosen side and runs along or against its component; doubled crossings
  keep the strand that is above.
* The two components of a Hopf link have band sums on either side; there the framing `0` of the
  slid circle becomes `-2`.
* Two closed components cross evenly often, so the halved sum is a whole linking number.  In a
  framed band sum the slid component gains the framing of `i` and twice their linking number with
  the sign of the band; all other framings, that of `i` among them, stay.  The linking matrix
  changes by the row and column operation of the slide.
* Framed band sums are those of the isotopy classes of the two diagrams.
* A band between strands running side by side has negative sign: the circle gets framing `2`.
* Slid over a circle of framing one beside it, a circle gets that framing and links it once.
* An arc is slid over a circle beside it; the circle keeps its framing.
* The clasped circles, which have band sums, are none of themselves; a circle alone has nothing
  to slide over.
-/

namespace FoamCat.BandSumTest

open Diagram.Layered FoamCat.TangleWordTest FoamCat.FramingTest

variable {r : ℕ} {u v : List Bool}

/-- The parallels of a strand of `i`: left or right of its direction, along it or against it. -/
theorem pushOffStrands_values (i : Fin r) (c : Option (Fin r)) :
    pushOffStrands i c true false (some i, true) = [(c, true), (some i, true)] ∧
      pushOffStrands i c true false (some i, false) = [(some i, false), (c, false)] ∧
      pushOffStrands i c false true (some i, true) = [(some i, true), (c, false)] ∧
      pushOffStrands i c true false (none, true) = [(none, true)] := by
  simp [pushOffStrands]

/-- The double of a circle is two nested circles. -/
theorem pushOffLayers_circle : pushOffLayers (0 : Fin 1) none true false circleLayers =
    [([], .cup (none, true), []), ([(none, true)], .cup (some 0, true), [(none, false)]),
      ([(none, true)], .cap (some 0, false), [(none, false)]), ([], .cap (none, false), [])] := rfl

/-- The sum of the signs of the crossings of the strands `A` with the strands `B`. -/
def blockSign (P : Option (Fin r) → Option (Fin r) → Prop) [DecidableRel P]
    (A B : List (TangleStrand r)) (ov : Bool) : ℤ :=
  (A.map fun x => (B.map fun y => if P x.1 y.1 then crossingSign x y ov else 0).sum).sum

/-- A cabled layer has as signed crossings those of the two blocks of a crossing. -/
theorem total_cableLayer (P : Option (Fin r) → Option (Fin r) → Prop) [DecidableRel P]
    (e : ℕ → List (TangleStrand r)) (l : TangleLayer r) :
    RegularIsotopySanity.total (pairSign P) (cableLayer e l) =
      match l.2.1 with
      | .inr (.inr (.inr (_, _, ov))) => blockSign P (e l.1.length) (e (l.1.length + 1)) ov
      | _ => 0 := by
  obtain ⟨p, piece, q⟩ := l
  rcases piece with f | x | x | ⟨x, y, ov⟩
  · exact f.elim
  all_goals simp only [cableLayer]
  · refine List.sum_eq_zero fun n hn => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hn
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 hl
    rfl
  · refine List.sum_eq_zero fun n hn => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hn
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 hl
    rfl
  · generalize e (p.length + 1) = B
    suffices key : ∀ (A : List (TangleStrand r)) (g : ℕ → List (TangleStrand r) × List (TangleStrand r)),
        RegularIsotopySanity.total (pairSign P) (A.mapIdx fun j z =>
          (Layer.pass z ov [] B).map (Layer.whisker (g j).1 (g j).2)).reverse.flatten =
            blockSign P A B ov from key _ fun j => (_, _)
    intro A
    induction A with
    | nil => intro g; rfl
    | cons z A ih =>
      intro g
      rw [List.mapIdx_cons, List.reverse_cons, List.flatten_append,
        RegularIsotopySanity.total_append, ih fun j => g (j + 1)]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
        RegularIsotopySanity.total_map_whisker, RegularIsotopySanity.total_pass]
      simp [blockSign, pairSign, Piece.cross, add_comm]

/-- A doubled layer has as signed crossings those of the doubles of the two strands. -/
theorem total_pushOff_layer (P : Option (Fin r) → Option (Fin r) → Prop) [DecidableRel P]
    (i : Fin r) (c : Option (Fin r)) (side flip : Bool) (l : TangleLayer r) :
    RegularIsotopySanity.total (pairSign P) (cableLayer
      (fun s => ((layerSegments l 0)[s]?).elim [] fun σ => pushOffStrands i c side flip σ.strand) l) =
      match l.2.1 with
      | .inr (.inr (.inr (x, y, ov))) =>
        blockSign P (pushOffStrands i c side flip x) (pushOffStrands i c side flip y) ov
      | _ => 0 := by
  rw [total_cableLayer]
  obtain ⟨p, piece, q⟩ := l
  rcases piece with f | x | x | ⟨x, y, ov⟩
  · exact f.elim
  · rfl
  · rfl
  · have h := map_strand_layerSegments ((p, Sum.inr (Sum.inr (Sum.inr (x, y, ov))), q) :
      TangleLayer r) 0
    have key : ∀ s, (((layerSegments (p, Sum.inr (Sum.inr (Sum.inr (x, y, ov))), q) 0)[s]?).elim []
        fun σ : Segment r => pushOffStrands i c side flip σ.strand) =
        (((p ++ [x, y] ++ q)[s]?).elim [] (pushOffStrands i c side flip)) := fun s => by
      rw [← h, List.getElem?_map]
      cases (layerSegments (p, Sum.inr (Sum.inr (Sum.inr (x, y, ov))), q) 0)[s]? <;> rfl
    simp only [key]
    simp

/-- The two strands of a double in a sum over them, in either order. -/
theorem sum_pushOffStrands (i : Fin r) (c : Option (Fin r)) (side flip : Bool)
    (f : TangleStrand r → ℤ) (x : TangleStrand r) :
    ((pushOffStrands i c side flip x).map f).sum =
      f x + if x.1 = some i then f (c, x.2 != flip) else 0 := by
  unfold pushOffStrands
  split_ifs <;> simp [add_comm]

/-- A parallel run against its strand crosses with the opposite sign. -/
theorem crossingSign_flip (c : Option (Fin r)) (x y : TangleStrand r) (flip ov : Bool) :
    crossingSign (c, x.2 != flip) y ov = (if flip then -1 else 1) * crossingSign x y ov ∧
      crossingSign x (c, y.2 != flip) ov = (if flip then -1 else 1) * crossingSign x y ov ∧
      crossingSign (c, x.2 != flip) (c, y.2 != flip) ov = crossingSign x y ov := by
  obtain ⟨a, da⟩ := x
  obtain ⟨b, db⟩ := y
  cases da <;> cases db <;> cases flip <;> cases ov <;> simp [crossingSign]

/-- The layers of a short band sum: the two halves doubled alike, with a cap and a cup between. -/
theorem isShortBandSum_layers {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
    (h : IsShortBandSum T T' i J) : ∃ (side flip : Bool)
      (A B : List (TangleLayer r)) (l₁ l₂ : TangleLayer r), J ≠ some i ∧ T.layers = A ++ B ∧
      T'.layers = pushOffLayers i J side flip A ++ [l₁, l₂] ++ pushOffLayers i J side flip B ∧
      ∀ P : Option (Fin r) → Option (Fin r) → Prop, ∀ [DecidableRel P],
        crossingSum P [l₁, l₂] = 0 := by
  obtain ⟨j, p, q, z, w, -, hz, rfl, ⟨-, e⟩ | ⟨-, e⟩⟩ := h
  all_goals
    exact ⟨_, _, _, _, _, _, hz, (List.take_append_drop j _).symm, e,
      fun P _ => by simp [crossingSum, Piece.cap, Piece.cup]⟩

/-- The number of pairs, modulo two, of a strand of `i` before a strand of `j`. -/
def pairParity (i j : Fin r) : List (TangleStrand r) → ZMod 2
  | [] => 0
  | x :: w => (if x.1 = some i then ((w.countP fun y => y.1 == some j : ℕ) : ZMod 2) else 0) +
      pairParity i j w

/-- The parity of the pairs in two blocks and between them. -/
theorem pairParity_append (i j : Fin r) : ∀ A B : List (TangleStrand r),
    pairParity i j (A ++ B) = pairParity i j A + pairParity i j B +
      ((A.countP fun y => y.1 == some i : ℕ) : ZMod 2) * (B.countP fun y => y.1 == some j : ℕ)
  | [], B => by simp [pairParity]
  | x :: A, B => by
    simp only [List.cons_append, pairParity, pairParity_append i j A B, List.countP_append,
      List.countP_cons]
    by_cases hx : x.1 = some i <;> simp [hx]
    ring

/-- **Two different closed components cross evenly often**, counted with signs. -/
theorem even_crossingSum_mixed (i j : Fin r) (hij : i ≠ j) : ∀ (a b : List (TangleStrand r))
    (ls : List (TangleLayer r)), IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim a ls b →
    ((crossingSum (fun a b => a = some i ∧ b = some j ∨ a = some j ∧ b = some i) ls : ℤ) : ZMod 2) =
      pairParity i j a + pairParity i j b
  | a, b, [], h => by
    obtain rfl : a = b := h
    simp [crossingSum, CharTwo.add_self_eq_zero]
  | a, b, (p, g, q) :: ls, h => by
    obtain ⟨rfl, h⟩ := h
    rw [crossingSum_eq_total, RegularIsotopySanity.total_cons, Int.cast_add,
      ← crossingSum_eq_total, even_crossingSum_mixed i j hij _ _ ls h]
    have hji : ¬ j = i := fun h => hij h.symm
    suffices key : ((pairSign (fun a b => a = some i ∧ b = some j ∨ a = some j ∧ b = some i) g : ℤ) :
        ZMod 2) + pairParity i j (Layer.cod TangleStrand.reverse PEmpty.elim (p, g, q)) =
          pairParity i j (Layer.dom TangleStrand.reverse PEmpty.elim (p, g, q)) by
      rw [← add_assoc, key]
    rcases g with f | ⟨c, d⟩ | ⟨c, d⟩ | ⟨⟨c, d⟩, ⟨c', d'⟩, ov⟩
    · exact f.elim
    · simp only [pairSign, Layer.cod, Layer.dom, Piece.cod, Piece.dom, pairParity_append]
      by_cases h1 : c = some i <;> by_cases h2 : c = some j <;>
        simp_all [pairParity, TangleStrand.reverse] <;> ring_nf <;>
        simp [CharTwo.two_eq_zero]
    · simp only [pairSign, Layer.cod, Layer.dom, Piece.cod, Piece.dom, pairParity_append]
      by_cases h1 : c = some i <;> by_cases h2 : c = some j <;>
        simp_all [pairParity, TangleStrand.reverse] <;> ring_nf <;>
        simp [CharTwo.two_eq_zero]
    · simp only [pairSign, Layer.cod, Layer.dom, Piece.cod, Piece.dom, pairParity_append]
      by_cases h1 : c = some i <;> by_cases h2 : c = some j <;>
        by_cases h3 : c' = some i <;> by_cases h4 : c' = some j <;>
        cases ov <;> by_cases h5 : d = d' <;>
        simp_all [pairParity, crossingSign] <;> ring_nf <;>
        simp [CharTwo.two_eq_zero]

/-- The halved mixed sum of crossings is whole: twice the linking number is the sum. -/
theorem two_mul_linkingNumber (T : FramedTangle r u v) {i j : Fin r} (h : i ≠ j) :
    2 * T.linkingNumber i j =
      crossingSum (fun a b => a = some i ∧ b = some j ∨ a = some j ∧ b = some i) T.layers := by
  rw [FramedTangle.linkingNumber, if_neg h]
  have hu : ∀ w : List Bool, pairParity i j (w.map fun b => ((none : Option (Fin r)), b)) = 0 := by
    intro w
    induction w with
    | nil => rfl
    | cons b w ih => simp [pairParity, ih]
  have e := even_crossingSum_mixed i j h _ _ T.layers T.isPath
  rw [hu, hu, add_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at e
  exact Int.mul_ediv_cancel' e

/-- The signed crossings of the components `a` and `b`, the self-crossings counted twice. -/
def crossings (a b : Fin r) (ls : List (TangleLayer r)) : ℤ :=
  (if a = b then 2 else 1) *
    crossingSum (fun x y => x = some a ∧ y = some b ∨ x = some b ∧ y = some a) ls

/-- They are twice the linking number of `a` and `b`, or twice the framing of `a = b`. -/
theorem crossings_eq (T : FramedTangle r u v) (a b : Fin r) :
    crossings a b T.layers = 2 * T.linkingNumber a b := by
  by_cases h : a = b
  · subst h
    simp [crossings, FramedTangle.linkingNumber, FramedTangle.framing]
  · rw [crossings, if_neg h, one_mul, two_mul_linkingNumber T h]

/-- The crossings of two closed components in a doubled diagram. -/
theorem crossings_pushOff (i : Fin r) (c : Option (Fin r)) (hc : c ≠ some i) (side flip : Bool)
    (a b : Fin r) (ls : List (TangleLayer r)) :
    crossings a b (pushOffLayers i c side flip ls) = crossings a b ls +
      (if flip then -1 else 1) * ((if some a = c then crossings i b ls else 0) +
        if some b = c then crossings a i ls else 0) +
      if some a = c ∧ some b = c then crossings i i ls else 0 := by
  induction ls with
  | nil => simp [pushOffLayers, crossings, crossingSum]
  | cons l ls ih =>
    simp only [crossings, crossingSum_eq_total, pushOffLayers, List.flatMap_cons,
      RegularIsotopySanity.total_append, RegularIsotopySanity.total_cons, mul_add] at ih ⊢
    rw [ih, total_pushOff_layer]
    rcases l.2.1 with f | x | x | ⟨⟨x, dx⟩, ⟨y, dy⟩, ov⟩
    · exact f.elim
    · simp [pairSign]
    · simp [pairSign]
    · obtain ⟨e₁, e₂, e₃⟩ := crossingSign_flip c (x, dx) (y, dy) flip ov
      simp only [blockSign, sum_pushOffStrands, pairSign] at e₁ e₂ e₃ ⊢
      rw [e₁, e₂, e₃]
      clear ih e₁ e₂ e₃
      generalize crossingSign (x, dx) (y, dy) ov = s
      generalize (if flip = true then (-1 : ℤ) else 1) = e
      grind (splits := 20)

/-- **The linking matrix of a framed band sum**, with the framings on its diagonal: the row of `i`
times the sign of the band is added to the row of the slid component, and likewise the columns. -/
theorem isFramedBandSum_linkingNumber {T T' : FramedTangle r u v} {i : Fin r}
    {J : Option (Fin r)} (h : IsFramedBandSum T T' i J) : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      ∀ a b : Fin r, T'.linkingNumber a b = T.linkingNumber a b +
        e * ((if some a = J then T.linkingNumber i b else 0) +
          if some b = J then T.linkingNumber a i else 0) +
        if some a = J ∧ some b = J then T.linkingNumber i i else 0 := by
  obtain ⟨-, T₀, T₁, h₀, hs, h₁⟩ := h
  obtain ⟨side, flip, A, B, l₁, l₂, hc, eT, eT', hl⟩ := isShortBandSum_layers hs
  have split (a b : Fin r) (X Y : List (TangleLayer r)) :
      crossings a b (X ++ Y) = crossings a b X + crossings a b Y := by
    simp [crossings, crossingSum, mul_add]
  refine ⟨if flip then -1 else 1, by cases flip <;> simp, fun a b => ?_⟩
  simp only [linkingNumber_eq_of_isotopic h₀, ← linkingNumber_eq_of_isotopic h₁]
  have h₂ := crossings_eq T₁ a b
  have h₃ (a b : Fin r) := crossings_eq T₀ a b
  rw [eT', split, split, crossings_pushOff i _ hc, crossings_pushOff i _ hc,
    show crossings a b [l₁, l₂] = 0 by rw [crossings, hl, mul_zero]] at h₂
  simp only [eT, split] at h₃
  generalize (if flip = true then (-1 : ℤ) else 1) = e at h₂ ⊢
  split_ifs at h₂ ⊢ <;> grind

/-- So the slid component gains the framing of `i` and twice their linking number with the sign of
the band, and no other framing changes. -/
theorem isFramedBandSum_framing {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
    (h : IsFramedBandSum T T' i J) : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ c : Fin r, T'.framing c =
      if some c = J then T.framing c + T.framing i + 2 * e * T.linkingNumber c i
      else T.framing c := by
  have hT (T : FramedTangle r u v) (k : Fin r) : T.linkingNumber k k = T.framing k := if_pos rfl
  obtain ⟨e, he, hl⟩ := isFramedBandSum_linkingNumber h
  refine ⟨e, he, fun c => ?_⟩
  rw [← hT, ← hT, ← hT, hl, linkingNumber_comm T i c]
  split_ifs <;> grind

/-- So a framed band sum keeps the framing of the component that is slid over. -/
theorem framing_eq_of_isFramedBandSum {T T' : FramedTangle r u v} {i : Fin r}
    {J : Option (Fin r)} (h : IsFramedBandSum T T' i J) : T'.framing i = T.framing i := by
  obtain ⟨e, -, hf⟩ := isFramedBandSum_framing h
  obtain ⟨-, T₀, T₁, -, ⟨j, p, q, z, w, -, hz, rfl, -⟩, -⟩ := h
  simpa [Ne.symm hz] using hf i

/-- Being a framed band sum depends on the framed isotopy classes of the two diagrams alone. -/
theorem isFramedBandSum_congr {S T T' S' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
    (hS : S.IsFramedIsotopic T) (h : IsFramedBandSum T T' i J) (hS' : T'.IsFramedIsotopic S') :
    IsFramedBandSum S S' i J := by
  obtain ⟨hJ, T₀, T₁, h₀, hs, h₁⟩ := h
  exact ⟨hJ, T₀, T₁, Relation.EqvGen.trans _ _ _ hS h₀, hs, Relation.EqvGen.trans _ _ _ h₁ hS'⟩

/-- A Hopf link is no band sum of itself, though it has band sums: the slid circle would keep the
framing `0`, which has to become `±2`. -/
theorem not_isFramedBandSum_clasp : ∀ (T T' : FramedTangle 2 [] []),
    T.layers = clasp false → T'.layers = clasp false → ¬ IsFramedBandSum T T' 1 (some 0) := by
  intro T T' h h' hb
  obtain ⟨e, he, hf⟩ := isFramedBandSum_framing hb
  have := hf 0
  rw [if_pos rfl, framing_clasp false T' 0 h', framing_clasp false T 0 h, framing_clasp false T 1 h,
    linkingNumber_clasp false T h] at this
  rcases he with rfl | rfl <;> simp at this

/-- Two circles side by side. -/
def apart : List (TangleLayer 2) :=
  [([], .cup strandA, []), ([], .cap strandA.reverse, []), ([], .cup strandB, []),
    ([], .cap strandB.reverse, [])]

/-- Two circles side by side are a framed link. -/
theorem exists_apart : ∃ T : FramedTangle 2 [] [], T.layers = apart := by
  refine ⟨⟨apart, by simp [apart, strandA, strandB, IsPath, Layer.dom, Layer.cod, Piece.dom,
    Piece.cod, Piece.cup, Piece.cap, TangleStrand.reverse], fun i => ?_,
    not_isCycle_none_of_checks 4 (by decide) (by decide) (by decide)⟩, rfl⟩
  match i with
  | 0 => exact ⟨[(0, 0), (1, 0)], isCircuit_of_checks 4 (by decide) (by decide) 0 _
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  | 1 => exact ⟨[(2, 0), (3, 0)], isCircuit_of_checks 4 (by decide) (by decide) 1 _
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Right framings are not enough: a Hopf link is no band sum of two circles apart, though all
four framings are `0`, since a band sum of those leaves the circles unlinked. -/
theorem not_isFramedBandSum_apart : ∃ T T' : FramedTangle 2 [] [],
    (∀ c, T.framing c = 0 ∧ T'.framing c = 0) ∧ ¬ IsFramedBandSum T T' 1 (some 0) := by
  obtain ⟨T, hT⟩ := exists_apart
  obtain ⟨T', hT'⟩ := exists_clasp false
  refine ⟨T, T', fun c => ⟨?_, framing_clasp false T' c hT'⟩, fun h => ?_⟩
  · rw [FramedTangle.framing, hT]
    fin_cases c <;> rfl
  · obtain ⟨e, -, hl⟩ := isFramedBandSum_linkingNumber h
    have h0 : T.linkingNumber 0 1 = 0 := by
      rw [FramedTangle.linkingNumber, if_neg (by decide), hT]; rfl
    have h1 : T.linkingNumber 1 1 = 0 := by
      change T.framing 1 = 0
      rw [FramedTangle.framing, hT]; rfl
    have := hl 0 1
    simp [linkingNumber_clasp false T' hT', h0, h1] at this

/-- A circle alone has no component beside it to slide over it. -/
theorem not_isShortBandSum_circle : ∀ (T T' : FramedTangle 1 [] []) (J : Option (Fin 1)),
    T.layers = circleLayers → ¬ IsShortBandSum T T' 0 J := by
  rintro T T' J hT ⟨j, p, q, z, w, hw, hz, -, h⟩
  rw [hT] at h
  have key : ∀ x ∈ levelWord [] circleLayers j, x.1 = some 0 := by
    rcases j with _ | _ | _ | j <;>
      simp [levelWord, circleLayers, Layer.cod, Piece.cod, Piece.cup, Piece.cap,
        TangleStrand.reverse]
  rcases h with ⟨e, -⟩ | ⟨e, -⟩
  all_goals exact hz (key z (by rw [e]; simp))

/-- The clasped circles with the first slid over the second along a band. -/
def slidLeft : List (TangleLayer 2) :=
  let a := strandA; let a' := strandA.reverse; let b := strandB; let b' := strandB.reverse
  [([], .cup a, []), ([a, a'], .cup a, []), ([a, a', a], .cup b, [a']),
    ([a], .cap a, [b, b', a']), ([a], .cup a', [b, b', a']),
    ([a], .cross a' a true, [b, b', a']), ([a, a], .cross a' b true, [b', a']),
    ([a, a], .cross b a' true, [b', a']), ([a], .cross a a' true, [b, b', a']),
    ([], .cap a', [a, b, b', a']), ([a], .cap b', [a']), ([], .cap a', [])]

/-- The clasped circles with the second slid over the first along a band. -/
def slidRight : List (TangleLayer 2) :=
  let a := strandA; let a' := strandA.reverse; let b := strandB; let b' := strandB.reverse
  [([], .cup b, []), ([b], .cup a, [b']), ([b, a, a', b'], .cup b, []),
    ([b, a, a'], .cap b, [b']), ([b, a, a'], .cup b', [b']),
    ([b, a, a'], .cross b' b true, [b']), ([b, a], .cross a' b true, [b', b']),
    ([b, a], .cross b a' true, [b', b']), ([b, a, a'], .cross b b' true, [b']),
    ([b], .cap a', [b', b, b']), ([], .cap b', [b, b']), ([], .cap b', [])]

/-- The slid clasp on the left is a framed link. -/
theorem exists_slidLeft : ∃ T : FramedTangle 2 [] [], T.layers = slidLeft := by
  refine ⟨⟨slidLeft, by simp [slidLeft, strandA, strandB, IsPath, Layer.dom, Layer.cod,
      Piece.dom, Piece.cod, Piece.cup, Piece.cap, Piece.cross, TangleStrand.reverse],
    fun i => ?_, not_isCycle_none_of_checks 12 (by decide) (by decide) (by decide)⟩, rfl⟩
  match i with
  | 0 =>
    exact ⟨[(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0),
      (8, 2), (7, 3), (6, 2), (5, 1), (4, 1), (5, 2), (6, 1), (7, 1), (8, 1), (9, 1), (10, 0),
      (11, 0), (10, 2), (9, 4), (8, 5), (7, 5), (6, 5), (5, 5), (4, 4), (3, 4), (2, 4), (1, 2),
      (2, 2), (3, 1), (2, 1), (1, 1)],
      isCircuit_of_checks 12 (by decide) (by decide) 0 _ (by decide) (by decide) (by decide)
        (by decide) (by decide)⟩
  | 1 =>
    exact ⟨[(2, 3), (3, 2), (4, 2), (5, 3), (6, 3), (7, 2), (8, 3), (9, 2), (10, 1), (9, 3),
      (8, 4), (7, 4), (6, 4), (5, 4), (4, 3), (3, 3)],
      isCircuit_of_checks 12 (by decide) (by decide) 1 _ (by decide) (by decide) (by decide)
        (by decide) (by decide)⟩

/-- The slid clasp on the right is a framed link. -/
theorem exists_slidRight : ∃ T : FramedTangle 2 [] [], T.layers = slidRight := by
  refine ⟨⟨slidRight, by simp [slidRight, strandA, strandB, IsPath, Layer.dom, Layer.cod,
      Piece.dom, Piece.cod, Piece.cup, Piece.cap, Piece.cross, TangleStrand.reverse],
    fun i => ?_, not_isCycle_none_of_checks 12 (by decide) (by decide) (by decide)⟩, rfl⟩
  match i with
  | 0 =>
    exact ⟨[(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (8, 2),
      (7, 3), (6, 2), (5, 2), (4, 2), (3, 2), (2, 2)],
      isCircuit_of_checks 12 (by decide) (by decide) 0 _ (by decide) (by decide) (by decide)
        (by decide) (by decide)⟩
  | 1 =>
    exact ⟨[(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0),
      (10, 0), (9, 2), (8, 4), (7, 4), (6, 4), (5, 3), (4, 3), (5, 4), (6, 3), (7, 2), (8, 3),
      (9, 3), (10, 1), (11, 0), (10, 2), (9, 4), (8, 5), (7, 5), (6, 5), (5, 5), (4, 4), (3, 4),
      (2, 4), (3, 3), (2, 3), (1, 2)],
      isCircuit_of_checks 12 (by decide) (by decide) 1 _ (by decide) (by decide) (by decide)
        (by decide) (by decide)⟩

/-- **Sliding either circle of a Hopf link over the other.** -/
theorem isShortBandSum_hopf : ∀ T T₁ T₂ : FramedTangle 2 [] [], T.layers = clasp false →
    T₁.layers = slidLeft → T₂.layers = slidRight →
    IsShortBandSum T T₁ 1 (some 0) ∧ IsShortBandSum T T₂ 0 (some 1) := fun T T₁ T₂ hT h₁ h₂ =>
  ⟨⟨2, [strandA], [strandB.reverse], strandA.reverse, strandB, rfl, by decide, rfl,
      Or.inl ⟨by rw [hT]; decide, by rw [h₁, hT]; rfl⟩⟩,
    ⟨2, [strandA], [strandB.reverse], strandB, strandA.reverse, rfl, by decide, rfl,
      Or.inr ⟨by rw [hT]; decide, by rw [h₂, hT]; rfl⟩⟩⟩

/-- So a Hopf link has framed band sums, and the slid circle then has framing `-2`. -/
theorem exists_isFramedBandSum : ∃ T T₁ T₂ : FramedTangle 2 [] [],
    IsFramedBandSum T T₁ 1 (some 0) ∧ T₁.framing 0 = -2 ∧ T₁.framing 1 = 0 ∧
      IsFramedBandSum T T₂ 0 (some 1) ∧ T₂.framing 1 = -2 ∧ T.linkingNumber 0 1 = -1 := by
  obtain ⟨T, hT⟩ := exists_clasp false
  obtain ⟨T₁, h₁⟩ := exists_slidLeft
  obtain ⟨T₂, h₂⟩ := exists_slidRight
  obtain ⟨b₁, b₂⟩ := isShortBandSum_hopf T T₁ T₂ hT h₁ h₂
  refine ⟨T, T₁, T₂, ⟨by decide, T, T₁, .refl _, b₁, .refl _⟩, ?_, ?_, ⟨by decide, T, T₂, .refl _, b₂, .refl _⟩, ?_,
    linkingNumber_clasp false T hT⟩
  all_goals (rw [FramedTangle.framing]; (first | rw [h₁] | rw [h₂]); rfl)

/-- The clasped circles with the first slid over the second at a level where they run side by
side: the push-off runs against the second circle. -/
def slidAgainst : List (TangleLayer 2) :=
  let a := strandA; let a' := strandA.reverse; let b := strandB; let b' := strandB.reverse
  [([], .cup a, []), ([a, a'], .cup a', []), ([a, a', a'], .cup b, [a]),
    ([a], .cross a' a' true, [b, b', a]), ([a, a'], .cross a' b true, [b', a]),
    ([], .cap a', [b, a', b', a]), ([], .cup a, [b, a', b', a]),
    ([a, a'], .cross b a' true, [b', a]), ([a], .cross a' a' true, [b, b', a]),
    ([], .cap a', [a', b, b', a]), ([a'], .cap b', [a]), ([], .cap a, [])]

/-- The clasp slid against the direction of its second circle is a framed link. -/
theorem exists_slidAgainst : ∃ T : FramedTangle 2 [] [], T.layers = slidAgainst := by
  refine ⟨⟨slidAgainst, by simp [slidAgainst, strandA, strandB, IsPath, Layer.dom, Layer.cod,
      Piece.dom, Piece.cod, Piece.cup, Piece.cap, Piece.cross, TangleStrand.reverse],
    fun i => ?_, not_isCycle_none_of_checks 12 (by decide) (by decide) (by decide)⟩, rfl⟩
  match i with
  | 0 =>
    exact ⟨[(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (4, 1), (3, 2), (2, 2), (1, 2),
      (2, 4), (3, 5), (4, 5), (5, 4), (6, 4), (7, 5), (8, 5), (9, 4), (10, 2), (11, 0), (10, 0),
      (9, 1), (8, 1), (7, 1), (6, 0), (7, 0), (8, 0), (9, 0), (8, 2), (7, 3), (6, 2), (5, 2),
      (4, 2), (3, 1), (2, 1), (1, 1)],
      isCircuit_of_checks 12 (by decide) (by decide) 0 _ (by decide) (by decide) (by decide)
        (by decide) (by decide)⟩
  | 1 =>
    exact ⟨[(2, 3), (3, 3), (4, 3), (5, 1), (6, 1), (7, 2), (8, 3), (9, 2), (10, 1), (9, 3),
      (8, 4), (7, 4), (6, 3), (5, 3), (4, 4), (3, 4)],
      isCircuit_of_checks 12 (by decide) (by decide) 1 _ (by decide) (by decide) (by decide)
        (by decide) (by decide)⟩

/-- The band between the two strands that run side by side. -/
theorem isShortBandSum_against : ∀ T T' : FramedTangle 2 [] [], T.layers = clasp false →
    T'.layers = slidAgainst → IsShortBandSum T T' 1 (some 0) := fun T T' hT h' =>
  ⟨3, [], [strandA.reverse, strandB.reverse], strandA, strandB, rfl, by decide, rfl,
    Or.inl ⟨by rw [hT]; decide, by rw [h', hT]; rfl⟩⟩

/-- **A band of negative sign**: where the two circles of a Hopf link run side by side the slid
circle gets the framing `0 + 0 - 2 lk = 2`, the linking number `-1` staying. -/
theorem exists_isFramedBandSum_against : ∃ T T' : FramedTangle 2 [] [],
    IsFramedBandSum T T' 1 (some 0) ∧ T.linkingNumber 0 1 = -1 ∧ T'.linkingNumber 0 1 = -1 ∧
      T'.framing 0 = 2 ∧ T'.framing 1 = 0 := by
  obtain ⟨T, hT⟩ := exists_clasp false
  obtain ⟨T', h'⟩ := exists_slidAgainst
  refine ⟨T, T', ⟨by decide, T, T', .refl _, isShortBandSum_against T T' hT h', .refl _⟩,
    linkingNumber_clasp false T hT, ?_, ?_, ?_⟩
  · rw [FramedTangle.linkingNumber, if_neg (by decide), h']; rfl
  all_goals (rw [FramedTangle.framing, h']; rfl)

/-- A round circle beside one with a positive kink. -/
def besideKink : List (TangleLayer 2) :=
  let a := strandA; let a' := strandA.reverse; let b := strandB; let b' := strandB.reverse
  [([], .cup a, []), ([a, a'], .cup b, []), ([a, a', b], .cup b, [b']),
    ([a, a'], .cross b b true, [b', b']), ([a, a', b], .cap b', [b']), ([a, a'], .cap b', []),
    ([], .cap a', [])]

/-- The round circle slid over the kinked one beside it. -/
def slidKink : List (TangleLayer 2) :=
  let a := strandA; let a' := strandA.reverse; let b := strandB; let b' := strandB.reverse
  [([], .cup a, []), ([a, a'], .cup a, []), ([a, a', a], .cup b, [a']),
    ([a], .cap a, [b, b', a']), ([a], .cup a', [b, b', a']), ([a, a', a, b], .cup a, [b', a']),
    ([a, a', a, b, a], .cup b, [a', b', a']),
    ([a, a', a], .cross b a true, [b, b', a', b', a']),
    ([a, a', a, a], .cross b b true, [b', a', b', a']),
    ([a, a'], .cross a a true, [b, b, b', a', b', a']),
    ([a, a', a], .cross a b true, [b, b', a', b', a']),
    ([a, a', a, b, a], .cap b', [a', b', a']), ([a, a', a, b], .cap a', [b', a']),
    ([a, a', a], .cap b', [a']), ([a, a'], .cap a', []), ([], .cap a', [])]

set_option maxRecDepth 20000 in
/-- **A circle slid over a circle of framing one beside it**: it gets that framing and links the
other circle once. -/
theorem exists_isFramedBandSum_kink : ∃ T T' : FramedTangle 2 [] [],
    IsFramedBandSum T T' 1 (some 0) ∧ T.linkingNumber 0 1 = 0 ∧ T.framing 0 = 0 ∧
      T.framing 1 = 1 ∧ T'.framing 0 = 1 ∧ T'.framing 1 = 1 ∧ T'.linkingNumber 0 1 = 1 := by
  have hT : ∃ T : FramedTangle 2 [] [], T.layers = besideKink := by
    refine ⟨⟨besideKink, by simp [besideKink, strandA, strandB, IsPath, Layer.dom, Layer.cod,
        Piece.dom, Piece.cod, Piece.cup, Piece.cap, Piece.cross, TangleStrand.reverse],
      fun i => ?_, not_isCycle_none_of_checks 7 (by decide) (by decide) (by decide)⟩, rfl⟩
    match i with
    | 0 =>
      exact ⟨[(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (5, 1), (4, 1), (3, 1),
        (2, 1), (1, 1)],
        isCircuit_of_checks 7 (by decide) (by decide) 0 _ (by decide) (by decide) (by decide)
          (by decide) (by decide)⟩
    | 1 =>
      exact ⟨[(1, 2), (2, 2), (3, 2), (4, 3), (3, 4), (2, 3), (3, 3), (4, 2), (5, 2), (4, 4), (3, 5),
        (2, 4)],
        isCircuit_of_checks 7 (by decide) (by decide) 1 _ (by decide) (by decide) (by decide)
          (by decide) (by decide)⟩
  have hT' : ∃ T : FramedTangle 2 [] [], T.layers = slidKink := by
    refine ⟨⟨slidKink, by simp [slidKink, strandA, strandB, IsPath, Layer.dom, Layer.cod,
        Piece.dom, Piece.cod, Piece.cup, Piece.cap, Piece.cross, TangleStrand.reverse],
      fun i => ?_, not_isCycle_none_of_checks 16 (by decide) (by decide) (by decide)⟩, rfl⟩
    match i with
    | 0 =>
      exact ⟨[(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0),
        (10, 0), (11, 0), (12, 0), (13, 0), (14, 0), (15, 0), (14, 1), (13, 1), (12, 1), (11, 1),
        (10, 1), (9, 1), (8, 1), (7, 1), (6, 1), (5, 1), (4, 1), (5, 2), (6, 2), (7, 2), (8, 2),
        (9, 2), (10, 3), (11, 4), (12, 4), (11, 6), (10, 7), (9, 7), (8, 7), (7, 7), (6, 6),
        (5, 4), (6, 4), (7, 4), (8, 3), (9, 3), (10, 2), (11, 2), (12, 2), (13, 2), (14, 2),
        (13, 4), (12, 6), (11, 8), (10, 9), (9, 9), (8, 9), (7, 9), (6, 8), (5, 6), (4, 4),
        (3, 4), (2, 4), (1, 2), (2, 2), (3, 1), (2, 1), (1, 1)],
        isCircuit_of_checks 16 (by decide) (by decide) 0 _ (by decide) (by decide) (by decide)
          (by decide) (by decide)⟩
    | 1 =>
      exact ⟨[(2, 3), (3, 2), (4, 2), (5, 3), (6, 3), (7, 3), (8, 4), (9, 5), (10, 5), (11, 5),
        (10, 6), (9, 6), (8, 6), (7, 6), (6, 5), (7, 5), (8, 5), (9, 4), (10, 4), (11, 3),
        (12, 3), (13, 3), (12, 5), (11, 7), (10, 8), (9, 8), (8, 8), (7, 8), (6, 7), (5, 5),
        (4, 3), (3, 3)],
        isCircuit_of_checks 16 (by decide) (by decide) 1 _ (by decide) (by decide) (by decide)
          (by decide) (by decide)⟩
  obtain ⟨T, h⟩ := hT
  obtain ⟨T', h'⟩ := hT'
  refine ⟨T, T', ⟨by decide, T, T', .refl _, ⟨2, [strandA], [strandB.reverse], strandA.reverse,
    strandB, rfl, by decide, rfl, Or.inl ⟨by rw [h]; decide, by rw [h', h]; rfl⟩⟩, .refl _⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
      | (rw [FramedTangle.linkingNumber, if_neg (by decide)]; (first | rw [h'] | rw [h]); rfl)
      | (rw [FramedTangle.framing]; (first | rw [h'] | rw [h]); rfl)

/-- An arc with a circle on its right. -/
def besideArc : List (TangleLayer 1) :=
  let a : TangleStrand 1 := (none, true); let b : TangleStrand 1 := (some 0, true)
  [([a], .cup b, []), ([a], .cap b.reverse, [])]

/-- The arc slid over the circle beside it. -/
def slidArc : List (TangleLayer 1) :=
  let a : TangleStrand 1 := (none, true); let b : TangleStrand 1 := (some 0, true)
  let a' := a.reverse; let b' := b.reverse
  [([a], .cup a', []), ([a, a'], .cup b, [a]), ([], .cap a', [b, b', a]),
    ([], .cup a, [b, b', a]), ([a, a'], .cap b', [a]), ([a], .cap a, [])]

/-- Segments of arcs that follow one another with a growing rank make up no closed curve. -/
theorem not_isCycle_none_of_rank (ls : List (TangleLayer r)) (rank : ℕ × ℕ → ℕ)
    (h : ∀ s t, Follows ls s t → (segmentAt ls s).map (fun σ => σ.strand.1) = some none →
      rank s < rank t) (path : List (ℕ × ℕ)) : ¬ IsCycle ls none path := by
  rintro ⟨hne, -, hcol, hch⟩
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hall : ∀ s ∈ (a :: l) ++ (a :: l).take 1,
      (segmentAt ls s).map (fun σ => σ.strand.1) = some none := by
    intro s hs
    have hs' : s ∈ a :: l := by
      rcases List.mem_append.1 hs with hs | hs
      exacts [hs, List.mem_of_mem_take hs]
    obtain ⟨σ, e, hσ⟩ := hcol s hs'
    simp [e, hσ]
  have : IsTrans (ℕ × ℕ) fun s t => rank s < rank t := ⟨fun _ _ _ => lt_trans⟩
  have hp := (hch.imp_of_mem_imp fun s t hs _ hst => h s t hst (hall s hs)).pairwise
  simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.pairwise_cons] at hp
  exact lt_irrefl _ (hp.1 a (by simp))

/-- The rank of a segment of the slid arc along it. -/
def slidRank (s : ℕ × ℕ) : ℕ :=
  ([(0, 0), (1, 0), (2, 0), (1, 1), (0, 1), (1, 3), (2, 3), (3, 3), (4, 3), (5, 1), (4, 1), (3, 0),
    (4, 0), (5, 0)] : List (ℕ × ℕ)).idxOf s

/-- **An arc slid over a circle beside it.** -/
theorem exists_isFramedBandSum_arc : ∃ T T' : FramedTangle 1 [true] [true],
    T.layers = besideArc ∧ T'.layers = slidArc ∧ IsFramedBandSum T T' 0 none ∧
      T'.framing 0 = 0 := by
  have hT : ∃ T : FramedTangle 1 [true] [true], T.layers = besideArc := by
    refine ⟨⟨besideArc, by simp [besideArc, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
        Piece.cup, Piece.cap, TangleStrand.reverse], fun i => ?_,
      not_isCycle_none_of_rank _ (fun s => s.1) (forall_follows 2 (le_refl 2) (by decide) _
        (by decide))⟩, rfl⟩
    match i with
    | 0 =>
      exact ⟨[(0, 1), (1, 1)], isCircuit_of_checks 2 (by decide) (by decide) 0 _ (by decide)
        (by decide) (by decide) (by decide) (by decide)⟩
  have hT' : ∃ T : FramedTangle 1 [true] [true], T.layers = slidArc := by
    refine ⟨⟨slidArc, by simp [slidArc, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
        Piece.cup, Piece.cap, TangleStrand.reverse], fun i => ?_,
      not_isCycle_none_of_rank _ slidRank (forall_follows 6 (le_refl 6) (by decide) _
        (by decide))⟩, rfl⟩
    match i with
    | 0 =>
      exact ⟨[(1, 2), (2, 1), (3, 1), (4, 2), (3, 2), (2, 2)],
        isCircuit_of_checks 6 (by decide) (by decide) 0 _ (by decide)
          (by decide) (by decide) (by decide) (by decide)⟩
  obtain ⟨T, h⟩ := hT
  obtain ⟨T', h'⟩ := hT'
  refine ⟨T, T', h, h', ⟨by decide, T, T', .refl _, ⟨1, [], [((some 0 : Option (Fin 1)), false)],
    ((none : Option (Fin 1)), true), ((some 0 : Option (Fin 1)), true), rfl, by decide, rfl,
    Or.inl ⟨by rw [h]; decide, by rw [h', h]; rfl⟩⟩, .refl _⟩, ?_⟩
  rw [FramedTangle.framing, h']
  rfl

end FoamCat.BandSumTest
