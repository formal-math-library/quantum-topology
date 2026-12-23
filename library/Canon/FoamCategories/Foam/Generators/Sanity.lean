/-
Tests of the generating sl_n foams.
-/
import Canon.FoamCategories.Foam.Generators
import Canon.FoamCategories.Sl2.Foam
import Canon.Lemmas.FurtherTheory.Foam.SchurSheets
import Canon.Lemmas.FoamCategories.Comparison.DigonSum
import Canon.Lemmas.FoamCategories.Foam.Homogeneous
import Canon.Lemmas.FoamCategories.Foam.Layers
import Canon.Lemmas.FoamCategories.FoamCalculus.Blister
import Canon.Lemmas.FoamCategories.FoamCalculus.Decorations
import Canon.Lemmas.FoamCategories.FoamCalculus.LocalPieces
import Canon.Lemmas.FoamCategories.FoamCalculus.Seams

/-!
# Tests for `Canon.FoamCategories.Foam.Generators`

* the two webs of a generator join the same two sequences, at explicit labels, and a piece with a
  label above `n` does not;
* at level `n`, a piece between non-zero webs has all its labels in `{1, …, n}`;
* the degrees of the generators, those of the weighted Euler characteristic of Queffelec and
  Rose, and of identities and composites;
* the elementary `sl_2` foams between ladders are pieces at the labels `1` and `2`, of the same
  degree;
* glueing multiplies: the decoration of a facet by a product is the vertical composite of the
  decorations modulo the relations;
* identity sheets on either side leave the local webs of a piece alone;
* between any sheets and at all labels there are the digon, saddle and seam-crossing foams, one
  dot for each `e_i` of a facet and the exchanges of two vertices with any edges between them,
  each with its reverse;
* a generator is determined by its place, its two webs and its degree, and its two webs end at
  the same labels;
* the foams between merges come from the generators: the seam crossings of merges and the foams
  between the two squares are composites of pieces;
* modulo the relations seam crossings are invertible, the identity of a digon is cut into a cap and
  a cup with a dot, and the digon with the edges `r`, `1` is a sum of `r + 1` shifted edges;
* Schur functions with more rows than the label of their facet vanish, and in `nFoam•` those with a
  part above `n - a` on an `a`-facet.
-/

namespace FoamCat.GeneratorsTest

universe u

open PresentedBicategory

variable (k : Type u) [CommRing k]

/-- The two webs of a generator join the same sequences. -/
theorem pieces_join :
    (∀ π ∈ [FoamPiece.cup 1 2, .cap 1 2, .zip 2 1, .unzip 2 1, .assoc 1 2 1, .coassoc 1 2 1,
        .interchange (.merge 1 2) [3] (.split 1 1), .interchangeInv (.split 2 1) [] (.merge 2 2)],
      let g : FoamGen := ⟨[4], π, [1]⟩
      wordAct (webAct 4) g.dom g.reg = wordAct (webAct 4) g.cod g.reg ∧
        wordAct (webAct 4) g.dom g.reg ≠ none) := by
  decide

/-- Which webs: the cup opens a digon, the cap closes it, the zip makes a merge and a split. -/
theorem pieces_webs :
    (⟨[5, 1], .cup 1 2, []⟩ : FoamGen).dom = [] ∧
      (⟨[5, 1], .cup 1 2, []⟩ : FoamGen).cod = [.merge 2, .split 2 1] ∧
      (⟨[5, 1], .cap 1 2, []⟩ : FoamGen).dom = [.merge 2, .split 2 1] ∧
      (⟨[5, 1], .cap 1 2, []⟩ : FoamGen).cod = [] ∧
      (⟨[], .zip 1 2, [4]⟩ : FoamGen).dom = [] ∧
      (⟨[], .zip 1 2, [4]⟩ : FoamGen).cod = [.split 0 1, .merge 0] ∧
      (⟨[], .zip 1 2, [4]⟩ : FoamGen).reg = some [1, 2, 4] ∧
      (⟨[], .unzip 1 2, [4]⟩ : FoamGen).cod = [] ∧
      (⟨[], .assoc 1 2 3, []⟩ : FoamGen).dom = [.split 0 1, .split 0 3] ∧
      (⟨[], .assoc 1 2 3, []⟩ : FoamGen).cod = [.split 1 2, .split 0 1] := by
  decide

/-- A facet with a label above `n` cannot occur. -/
theorem zip_out_of_range :
    wordAct (webAct 2) (⟨[], .zip 1 2, []⟩ : FoamGen).cod (some [1, 2]) = none := by
  decide

/-- At level `n`, a piece between two non-zero webs on a sequence with labels in `{1, …, n}` has
all its labels there. -/
theorem labels_of_webs {n : ℕ} (π : FoamPiece) (h : ∀ x ∈ π.source, 0 < x ∧ x ≤ n)
    (hb : wordAct (webAct n) π.bottom (some π.source) ≠ none)
    (ht : wordAct (webAct n) π.top (some π.source) ≠ none) :
    ∀ x ∈ π.labels, 0 < x ∧ x ≤ n := by
  have fits : ∀ (v : Vertex), v.Fits n → (∀ x ∈ v.input, 0 < x ∧ x ≤ n) →
      ∀ x ∈ v.labels, 0 < x ∧ x ≤ n := by
    intro v hv hi x hx
    cases v <;> simp_all [Vertex.Fits, Vertex.labels, Vertex.input] <;> omega
  cases π with
  | interchange u M v =>
    simp only [FoamPiece.labels, FoamPiece.source, FoamPiece.bottom, FoamPiece.top] at *
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hb
    obtain ⟨t, htt⟩ := Option.ne_none_iff_exists'.1 ht
    rw [← List.length_append] at hr
    rw [show u.input ++ M ++ v.input = (u.input ++ M) ++ v.input ++ [] by simp] at hr
    rw [show u.input ++ M ++ v.input = [] ++ u.input ++ (M ++ v.input) by simp,
      show u.step 0 = u.step ([] : List ℕ).length from rfl] at htt
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact fits u (Vertex.fits_of_acts htt).1 (fun y hy => h y (by simp [hy])) x hx
    · exact fits v (Vertex.fits_of_acts hr).1 (fun y hy => h y (by simp [hy])) x hx
  | interchangeInv u M v =>
    simp only [FoamPiece.labels, FoamPiece.source, FoamPiece.bottom, FoamPiece.top] at *
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 ht
    obtain ⟨t, htt⟩ := Option.ne_none_iff_exists'.1 hb
    rw [← List.length_append] at hr
    rw [show u.input ++ M ++ v.input = (u.input ++ M) ++ v.input ++ [] by simp] at hr
    rw [show u.input ++ M ++ v.input = [] ++ u.input ++ (M ++ v.input) by simp,
      show u.step 0 = u.step ([] : List ℕ).length from rfl] at htt
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact fits u (Vertex.fits_of_acts htt).1 (fun y hy => h y (by simp [hy])) x hx
    · exact fits v (Vertex.fits_of_acts hr).1 (fun y hy => h y (by simp [hy])) x hx
  | _ =>
    simp [FoamPiece.labels, FoamPiece.source, FoamPiece.bottom, FoamPiece.top, webAct,
      WebStep.apply, WebStep.mergeLabels, WebStep.splitLabels] at *
    grind

theorem degree_values :
    (⟨[1], .dot 3 1, []⟩ : FoamGen).degree = 4 ∧ (⟨[], .dot 1 0, [2]⟩ : FoamGen).degree = 2 ∧
      (⟨[], .cup 2 3, []⟩ : FoamGen).degree = -6 ∧ (⟨[], .cap 1 4, []⟩ : FoamGen).degree = -4 ∧
      (⟨[2], .zip 2 3, []⟩ : FoamGen).degree = 6 ∧ (⟨[], .unzip 1 1, []⟩ : FoamGen).degree = 1 ∧
      (⟨[], .assoc 1 2 3, [1]⟩ : FoamGen).degree = 0 ∧
      (⟨[], .coassoc 1 2 3, [1]⟩ : FoamGen).degree = 0 ∧
      (⟨[], .interchange (.merge 1 1) [] (.split 1 1), []⟩ : FoamGen).degree = 0 := by
  decide

/-- The degrees of cups, caps, zips and unzips are those of the weighted Euler characteristic:
twice the degree of a foam is `-2 χ(F) + χ(top) + χ(bottom)`, where a cell on a `c`-facet or
`c`-edge counts `γ c = c (n - c)`, one on the seam or vertex of `a`, `b` and `a + b` counts
`γ (a + b) + a b`, and signs alternate with the dimension. -/
theorem degree_euler (n : ℤ) (a b : ℕ) (L R : List ℕ) :
    let γ : ℤ → ℤ := fun c => c * (n - c)
    let c : ℤ := a + b
    let σ : ℤ := γ c + a * b
    let edge := 2 * γ c - γ c
    let parallel := 2 * γ a + 2 * γ b - (γ a + γ b)
    let digon := 2 * γ c + 2 * σ - (2 * γ c + γ a + γ b)
    let mergeSplit := 2 * γ a + 2 * γ b + 2 * σ - (2 * γ a + 2 * γ b + γ c)
    let halfBlister := 4 * γ c + 2 * σ - (5 * γ c + σ + γ a + γ b) + (γ c + γ a + γ b)
    let saddle := 4 * (γ a + γ b) + 2 * σ - (5 * (γ a + γ b) + γ c + σ) + (γ a + γ b + γ c)
    2 * (⟨L, .cup a b, R⟩ : FoamGen).degree = -2 * halfBlister + digon + edge ∧
      2 * (⟨L, .cap a b, R⟩ : FoamGen).degree = -2 * halfBlister + edge + digon ∧
      2 * (⟨L, .zip a b, R⟩ : FoamGen).degree = -2 * saddle + mergeSplit + parallel ∧
      2 * (⟨L, .unzip a b, R⟩ : FoamGen).degree = -2 * saddle + parallel + mergeSplit := by
  intro γ c σ edge parallel digon mergeSplit halfBlister saddle
  simp only [γ, c, σ, edge, parallel, digon, mergeSplit, halfBlister, saddle, FoamGen.degree]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The elementary `sl_2` foams between ladders are pieces at the labels `1` and `2`, of the same
degree: dots on uprights and rungs are dots on `1`-facets, a rung labelled `2` opens by a cup and
closes by a cap, and between uprights labelled `1` a rung followed by the opposite one is created by
a zip and annihilated by an unzip. -/
theorem degree_ladder {m : ℕ} (j : Fin m) (a : Sl2.Step m) (ℓ : Sl2.Labels m) (L R : List ℕ) :
    (Sl2.Piece.dot j).degree ℓ = (⟨L, .dot 1 0, R⟩ : FoamGen).degree ∧
      (Sl2.Piece.rungDot a).degree ℓ = (⟨L, .dot 1 0, R⟩ : FoamGen).degree ∧
      (Sl2.Piece.split a).degree ℓ = (⟨L, .cup 1 1, R⟩ : FoamGen).degree ∧
      (Sl2.Piece.merge a).degree ℓ = (⟨L, .cap 1 1, R⟩ : FoamGen).degree ∧
      (ℓ a.left = 1 → ℓ a.right = 1 →
        (Sl2.Piece.create a).degree ℓ = (⟨L, .zip 1 1, R⟩ : FoamGen).degree ∧
          (Sl2.Piece.annihilate a).degree ℓ = (⟨L, .unzip 1 1, R⟩ : FoamGen).degree) := by
  refine ⟨?_, ?_, ?_, ?_, fun h h' => ?_⟩ <;>
    simp [Sl2.Piece.degree, FoamGen.degree, Sl2.Step.gap, *]

/-- The identity foam has degree `0` and degrees add: a digon with `d` dots has degree
`2 d - 2 a b`. -/
theorem degree_additive (d a b : ℕ) :
    (1 : FoamCell k) ∈ PreCell.homogeneousPart k FoamGen.degree 0 ∧
      pieceCell k [] (.cup (a + 1) (b + 1)) [] *
          whisk k [] (mergeWord [] (a + 1) (b + 1) ++ splitWord [] (a + 1) (b + 1))
            (pieceCell k [] (.dot (a + 1) 0) [b + 1] ^ d) *
          pieceCell k [] (.cap (a + 1) (b + 1)) [] ∈
        PreCell.homogeneousPart k FoamGen.degree (2 * d - 2 * ((a + 1) * (b + 1))) := by
  refine ⟨FoamHomogeneous.isDeg_one.mem, (FoamHomogeneous.of_eq
    (FoamHomogeneous.isDeg_mul (FoamHomogeneous.isDeg_mul (FoamHomogeneous.isDeg_pieceCell _ _ _)
      (FoamHomogeneous.isDeg_whisk _ _ (FoamHomogeneous.isDeg_pow
        (FoamHomogeneous.isDeg_pieceCell _ _ _) d))) (FoamHomogeneous.isDeg_pieceCell _ _ _))
    ?_).mem⟩
  simp [FoamGen.degree]
  ring

/-- Glueing multiplies the symmetric functions of a facet with any label: the two sides differ by
a consequence of the relations. -/
theorem decor_mul (n : ℕ) (L : List ℕ) (a : ℕ) (R : List ℕ) (P Q : MvPolynomial (Fin a) k) :
    facetDecor k L a R (P * Q) - facetDecor k L a R P * facetDecor k L a R Q ∈
      ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (foamRel k n)
        (some (eraseZeros (L ++ [a] ++ R))) [] [] :=
  facetDecor_mul L a R P Q

/-- The sheets beside a piece: where the webs of the piece lead from its labels, those of the
generator lead with the left labels before and the right labels after. -/
theorem webs_beside_sheets {n : ℕ} (g : FoamGen) (t t' : List ℕ)
    (hb : wordAct (webAct n) g.piece.bottom (some g.piece.source) = some t)
    (ht : wordAct (webAct n) g.piece.top (some g.piece.source) = some t') :
    wordAct (webAct n) g.dom g.reg = some (g.left ++ t ++ g.right) ∧
      wordAct (webAct n) g.cod g.reg = some (g.left ++ t' ++ g.right) :=
  ⟨wordAct_map_shift hb g.left g.right, wordAct_map_shift ht g.left g.right⟩

/-- A zip between sheets with different labels: the front sheet stays in front. -/
theorem zip_between_sheets :
    wordAct (webAct 6) (⟨[5, 3], .zip 1 2, [4]⟩ : FoamGen).cod
        (⟨[5, 3], .zip 1 2, [4]⟩ : FoamGen).reg = some [5, 3, 1, 2, 4] ∧
      wordAct (webAct 6) (⟨[5, 3], .cap 1 2, [4]⟩ : FoamGen).dom
        (⟨[5, 3], .cap 1 2, [4]⟩ : FoamGen).reg = some [5, 3, 3, 4] := by
  decide

/-- A `1`-facet carries one kind of dot. -/
theorem one_dot :
    ∀ π π' : FoamPiece, π.labels = [1] → π'.labels = [1] → π = π' := by
  have key : ∀ π : FoamPiece, π.labels = [1] → π = .dot 1 0 := by
    intro π h
    cases π with
    | dot a j =>
      obtain rfl : a = 1 := by simpa [FoamPiece.labels] using h
      rw [Subsingleton.elim j 0]
    | interchange u M v => cases u <;> simp [FoamPiece.labels, Vertex.labels] at h
    | interchangeInv u M v => cases u <;> simp [FoamPiece.labels, Vertex.labels] at h
    | _ => simp [FoamPiece.labels] at h
  exact fun π π' h h' => (key π h).trans (key π' h').symm

/-- On an `a`-facet there are dots of the degrees `2, 4, …, 2a`, those of `e_1, …, e_a`, and of
no other degree. -/
theorem dots_of_facet (a : ℕ) (d : ℤ) :
    (∃ g : FoamGen, g.reg = some [a] ∧ g.dom = [] ∧ g.cod = [] ∧ g.degree = d) ↔
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ a ∧ d = 2 * i := by
  constructor
  · rintro ⟨⟨L, π, R⟩, hr, hd, hc, rfl⟩
    cases π with
    | dot b j =>
      obtain rfl : b = a := by
        cases L <;> simp_all [FoamGen.reg, FoamPiece.source]
      exact ⟨j + 1, by omega, j.isLt, by simp [FoamGen.degree]⟩
    | _ => simp [FoamGen.dom, FoamGen.cod, FoamPiece.bottom, FoamPiece.top] at hd hc
  · rintro ⟨i, h, h', rfl⟩
    refine ⟨⟨[], .dot a ⟨i - 1, by omega⟩, []⟩, rfl, rfl, rfl, ?_⟩
    simp only [FoamGen.degree]
    omega

/-- Between any sheets and at all labels the cup opens a digon and the cap closes it. -/
theorem digon_foams (L R : List ℕ) (a b : ℕ) :
    (∃ g : FoamGen, g.reg = some (L ++ [a + b] ++ R) ∧ g.dom = [] ∧
      g.cod = [.merge L.length, .split L.length a]) ∧
    ∃ g : FoamGen, g.reg = some (L ++ [a + b] ++ R) ∧
      g.dom = [.merge L.length, .split L.length a] ∧ g.cod = [] := by
  constructor
  · exact ⟨⟨L, .cup a b, R⟩, rfl, rfl,
      by simp [FoamGen.cod, FoamPiece.top, WebStep.shift]⟩
  · exact ⟨⟨L, .cap a b, R⟩, rfl,
      by simp [FoamGen.dom, FoamPiece.bottom, WebStep.shift], rfl⟩

/-- Between any sheets and at all labels two parallel edges are zipped to their merge and split,
and unzipped from it. -/
theorem saddle_foams (L R : List ℕ) (a b : ℕ) :
    (∃ g : FoamGen, g.reg = some (L ++ [a, b] ++ R) ∧ g.dom = [] ∧
      g.cod = [.split L.length a, .merge L.length]) ∧
    ∃ g : FoamGen, g.reg = some (L ++ [a, b] ++ R) ∧
      g.dom = [.split L.length a, .merge L.length] ∧ g.cod = [] := by
  constructor
  · exact ⟨⟨L, .zip a b, R⟩, rfl, rfl,
      by simp [FoamGen.cod, FoamPiece.top, WebStep.shift]⟩
  · exact ⟨⟨L, .unzip a b, R⟩, rfl,
      by simp [FoamGen.dom, FoamPiece.bottom, WebStep.shift], rfl⟩

/-- Between any sheets and at all labels the two ways of splitting an edge into three are joined
by seam crossings in both directions. -/
theorem seam_crossings (L R : List ℕ) (a b c : ℕ) :
    (∃ g : FoamGen, g.reg = some (L ++ [a + b + c] ++ R) ∧
      g.dom = [.split L.length a, .split L.length (a + b)] ∧
      g.cod = [.split (L.length + 1) b, .split L.length a]) ∧
    ∃ g : FoamGen, g.reg = some (L ++ [a + b + c] ++ R) ∧
      g.dom = [.split (L.length + 1) b, .split L.length a] ∧
      g.cod = [.split L.length a, .split L.length (a + b)] :=
  ⟨⟨⟨L, .assoc a b c, R⟩, rfl, by simp [FoamGen.dom, FoamPiece.bottom, WebStep.shift],
      by simp [FoamGen.cod, FoamPiece.top, WebStep.shift]⟩,
    ⟨⟨L, .coassoc a b c, R⟩, rfl, by simp [FoamGen.dom, FoamPiece.bottom, WebStep.shift],
      by simp [FoamGen.cod, FoamPiece.top, WebStep.shift]⟩⟩

/-- The heights of two vertices with any number of edges between them can be exchanged: two
merges, two splits, a split to the left of a merge and a merge to the left of a split. -/
theorem exchanges (L M R : List ℕ) (a b c d : ℕ) :
    (∃ g : FoamGen, g.reg = some (L ++ [a, b] ++ M ++ [c, d] ++ R) ∧
      g.dom = [.merge L.length, .merge (L.length + 2 + M.length)] ∧
      g.cod = [.merge (L.length + 1 + M.length), .merge L.length]) ∧
    (∃ g : FoamGen, g.reg = some (L ++ [a + b] ++ M ++ [c + d] ++ R) ∧
      g.dom = [.split L.length a, .split (L.length + 1 + M.length) c] ∧
      g.cod = [.split (L.length + 2 + M.length) c, .split L.length a]) ∧
    (∃ g : FoamGen, g.reg = some (L ++ [a + b] ++ M ++ [c, d] ++ R) ∧
      g.dom = [.split L.length a, .merge (L.length + 1 + M.length)] ∧
      g.cod = [.merge (L.length + 2 + M.length), .split L.length a]) ∧
    ∃ g : FoamGen, g.reg = some (L ++ [a, b] ++ M ++ [c + d] ++ R) ∧
      g.dom = [.merge L.length, .split (L.length + 2 + M.length) c] ∧
      g.cod = [.split (L.length + 1 + M.length) c, .merge L.length] := by
  refine ⟨⟨⟨L, .interchange (.merge a b) M (.merge c d), R⟩, ?_, ?_, ?_⟩,
    ⟨⟨L, .interchange (.split a b) M (.split c d), R⟩, ?_, ?_, ?_⟩,
    ⟨⟨L, .interchange (.split a b) M (.merge c d), R⟩, ?_, ?_, ?_⟩,
    ⟨⟨L, .interchange (.merge a b) M (.split c d), R⟩, ?_, ?_, ?_⟩⟩ <;>
    simp [FoamGen.reg, FoamGen.dom, FoamGen.cod, FoamPiece.source, FoamPiece.bottom,
      FoamPiece.top, Vertex.input, Vertex.output, Vertex.step, WebStep.shift] <;> omega

/-- Every generator turned upside down is a generator of the same degree. -/
theorem generators_reverse (g : FoamGen) :
    ∃ g' : FoamGen,
      g'.reg = g.reg ∧ g'.dom = g.cod ∧ g'.cod = g.dom ∧ g'.degree = g.degree := by
  obtain ⟨L, π, R⟩ := g
  cases π with
  | dot a j => exact ⟨⟨L, .dot a j, R⟩, rfl, rfl, rfl, rfl⟩
  | cup a b => exact ⟨⟨L, .cap a b, R⟩, rfl, rfl, rfl, rfl⟩
  | cap a b => exact ⟨⟨L, .cup a b, R⟩, rfl, rfl, rfl, rfl⟩
  | zip a b => exact ⟨⟨L, .unzip a b, R⟩, rfl, rfl, rfl, rfl⟩
  | unzip a b => exact ⟨⟨L, .zip a b, R⟩, rfl, rfl, rfl, rfl⟩
  | assoc a b c => exact ⟨⟨L, .coassoc a b c, R⟩, rfl, rfl, rfl, rfl⟩
  | coassoc a b c => exact ⟨⟨L, .assoc a b c, R⟩, rfl, rfl, rfl, rfl⟩
  | interchange u M v => exact ⟨⟨L, .interchangeInv u M v, R⟩, rfl, rfl, rfl, rfl⟩
  | interchangeInv u M v => exact ⟨⟨L, .interchange u M v, R⟩, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
/-- A generator is determined by the number of sheets on its left, its source, its two webs and
its degree: it carries no further datum. -/
theorem generator_determined (g g' : FoamGen) (hl : g.left.length = g'.left.length)
    (hr : g.reg = g'.reg) (hb : g.dom = g'.dom) (ht : g.cod = g'.cod)
    (hd : g.degree = g'.degree) : g = g' := by
  have same : ∀ {u u' : Vertex} {p q : ℕ} {X Y : List ℕ}, u.step p = u'.step q →
      u.input ++ X = u'.input ++ Y → u = u' ∧ p = q ∧ X = Y := by
    clear hl hr hb ht hd g g'
    rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨a', b'⟩ | ⟨a', b'⟩) p q X Y h e <;>
      simp_all [Vertex.step, Vertex.input]
  have at_pos : ∀ {u u' : Vertex} {p q : ℕ}, u.step p = u'.step q → p = q := by
    clear same hl hr hb ht hd g g'
    rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨a', b'⟩ | ⟨a', b'⟩) p q h <;> simp_all [Vertex.step]
  have len : ∀ u : Vertex, 0 < u.input.length ∧ 0 < u.output.length := by
    rintro (⟨a, b⟩ | ⟨a, b⟩) <;> simp [Vertex.input, Vertex.output]
  have split_at : ∀ {u : Vertex} {p q a : ℕ}, u.step p = WebStep.split q a →
      p = q ∧ u.output.length = 2 := by
    clear same at_pos len hl hr hb ht hd g g'
    rintro (⟨x, y⟩ | ⟨x, y⟩) p q a h <;> simp_all [Vertex.step, Vertex.output]
  obtain ⟨L, π, R⟩ := g
  obtain ⟨L', π', R'⟩ := g'
  simp only [FoamGen.reg, Option.some.injEq, List.append_assoc] at hr
  obtain ⟨rfl, hs⟩ := List.append_inj hr hl
  have shift_inj : Function.Injective (WebStep.shift L.length) := by
    rintro (p | ⟨p, a⟩) (q | ⟨q, b⟩) h <;> simp_all [WebStep.shift]
  replace hb : π.bottom = π'.bottom := List.map_injective_iff.2 shift_inj hb
  replace ht : π.top = π'.top := List.map_injective_iff.2 shift_inj ht
  simp only [FoamGen.degree] at hd
  cases π <;> cases π' <;>
    simp [FoamPiece.bottom, FoamPiece.top, FoamPiece.source] at hb ht hs hd ⊢
  case interchange.interchange u M v u' M' v' =>
    obtain ⟨rfl, -, hX⟩ := same hb.1 hs
    obtain ⟨rfl, hY⟩ := List.append_inj hX (by have := at_pos hb.2; omega)
    obtain ⟨rfl, -, rfl⟩ := same hb.2 hY
    simp
  case interchangeInv.interchangeInv u M v u' M' v' =>
    obtain ⟨rfl, -, hX⟩ := same hb.2 hs
    obtain ⟨rfl, hY⟩ := List.append_inj hX (by have := at_pos hb.1; omega)
    obtain ⟨rfl, -, rfl⟩ := same hb.1 hY
    simp
  case interchange.interchangeInv u M v u' M' v' =>
    have := at_pos hb.1
    have := len u'
    omega
  case interchangeInv.interchange u M v u' M' v' =>
    have := at_pos hb.1
    have := len u
    omega
  case assoc.interchange u M v =>
    have := split_at hb.2.symm
    have := len u
    omega
  case assoc.interchangeInv u M v =>
    have := split_at hb.1.symm
    have := len u
    omega
  case coassoc.interchange u M v =>
    have := split_at hb.1.symm
    omega
  case coassoc.interchangeInv u M v =>
    have := split_at hb.1.symm
    have := split_at hb.2.symm
    omega
  case interchange.assoc u M v _ _ _ =>
    have := split_at hb.2
    have := len u
    omega
  case interchangeInv.assoc u M v _ _ _ =>
    have := split_at hb.1
    have := len u
    omega
  case interchange.coassoc u M v _ _ _ =>
    have := split_at hb.1
    omega
  case interchangeInv.coassoc u M v _ _ _ =>
    have := split_at hb.1
    have := split_at hb.2
    omega
  case dot.dot =>
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨⟨rfl, heq_of_eq (Fin.ext (by omega))⟩, rfl⟩
  case cup.cup => exact ⟨⟨ht, by omega⟩, hs.2⟩
  case cap.cap => exact ⟨⟨hb, by omega⟩, hs.2⟩
  case zip.zip => exact ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩
  case unzip.unzip => exact ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩
  case assoc.assoc => exact ⟨⟨hb.1, ht.1, by omega⟩, hs.2⟩
  case coassoc.coassoc => exact ⟨⟨hb.2, hb.1, by omega⟩, hs.2⟩

/-- The two webs of a generator, where neither is zero, lead to the same labels. -/
theorem parallel_webs {n : ℕ} (π : FoamPiece) {t t' : List ℕ}
    (hb : wordAct (webAct n) π.bottom (some π.source) = some t)
    (ht : wordAct (webAct n) π.top (some π.source) = some t') : t = t' := by
  cases π with
  | interchange u M v =>
    simp only [FoamPiece.bottom, FoamPiece.top, FoamPiece.source] at hb ht
    rw [← List.length_append, show u.input ++ M ++ v.input = (u.input ++ M) ++ v.input ++ [] by
      simp] at hb
    rw [show u.input ++ M ++ v.input = [] ++ u.input ++ (M ++ v.input) by simp,
      show u.step 0 = u.step ([] : List ℕ).length from rfl] at ht
    obtain ⟨-, hb⟩ := Vertex.fits_of_acts hb
    obtain ⟨-, ht⟩ := Vertex.fits_of_acts ht
    simp only [List.append_nil, List.append_assoc] at hb
    rw [show u.input ++ (M ++ v.output) = [] ++ u.input ++ (M ++ v.output) by simp] at hb
    obtain ⟨-, rfl⟩ := u.fits_of_act (A := []) hb
    rw [← List.length_append, show [] ++ u.output ++ (M ++ v.input) =
      (u.output ++ M) ++ v.input ++ [] by simp] at ht
    obtain ⟨-, rfl⟩ := v.fits_of_act ht
    simp
  | interchangeInv u M v =>
    simp only [FoamPiece.bottom, FoamPiece.top, FoamPiece.source] at hb ht
    rw [← List.length_append, show u.input ++ M ++ v.input = (u.input ++ M) ++ v.input ++ [] by
      simp] at ht
    rw [show u.input ++ M ++ v.input = [] ++ u.input ++ (M ++ v.input) by simp,
      show u.step 0 = u.step ([] : List ℕ).length from rfl] at hb
    obtain ⟨-, hb⟩ := Vertex.fits_of_acts hb
    obtain ⟨-, ht⟩ := Vertex.fits_of_acts ht
    simp only [List.append_nil, List.append_assoc] at ht
    rw [show u.input ++ (M ++ v.output) = [] ++ u.input ++ (M ++ v.output) by simp] at ht
    obtain ⟨-, rfl⟩ := u.fits_of_act (A := []) ht
    rw [← List.length_append, show [] ++ u.output ++ (M ++ v.input) =
      (u.output ++ M) ++ v.input ++ [] by simp] at hb
    obtain ⟨-, rfl⟩ := v.fits_of_act hb
    simp
  | _ =>
    simp [FoamPiece.source, FoamPiece.bottom, FoamPiece.top, webAct, WebStep.apply,
      WebStep.mergeLabels, WebStep.splitLabels] at *
    try split_ifs at hb ht
    all_goals simp_all [WebStep.apply, WebStep.mergeLabels, WebStep.splitLabels]
    all_goals grind

/-- The cap, the unzip, the reverse seam crossing and the reverse exchange are the cup, the zip,
the seam crossing and the exchange with the same labels, upside down. -/
theorem pieces_upside_down (a b c : ℕ) (u : Vertex) (M : List ℕ) (v : Vertex) :
    ∀ p ∈ [(FoamPiece.cup a b, FoamPiece.cap a b), (.zip a b, .unzip a b),
        (.assoc a b c, .coassoc a b c), (.interchange u M v, .interchangeInv u M v)],
      p.1.source = p.2.source ∧ p.1.bottom = p.2.top ∧ p.1.top = p.2.bottom := by
  simp [FoamPiece.source, FoamPiece.bottom, FoamPiece.top]

/-- An exchange of heights is no identity foam: its two webs differ. -/
theorem exchange_proper (L : List ℕ) (u : Vertex) (M : List ℕ) (v : Vertex) (R : List ℕ) :
    (⟨L, .interchange u M v, R⟩ : FoamGen).dom ≠ (⟨L, .interchange u M v, R⟩ : FoamGen).cod := by
  cases u <;> cases v <;>
    simp [FoamGen.dom, FoamGen.cod, FoamPiece.bottom, FoamPiece.top, Vertex.step, Vertex.input,
      Vertex.output, WebStep.shift]

/-- The seam crossings of merges come from the pieces: between the two ways of merging three edges
there are composites of generators of degree `0` in both directions, inverse to each other modulo
the relations. -/
theorem merge_seam_crossings {n : ℕ} (L R : List ℕ) (a b c : ℕ) (h : a + b + c ≤ n) :
    let o := some (eraseZeros (L ++ [a, b, c] ++ R))
    ∃ F ∈ foamCells k n o (mergeRight L a b c) (mergeLeft L a b c),
      ∃ G ∈ foamCells k n o (mergeLeft L a b c) (mergeRight L a b c),
        F ∈ PreCell.homogeneousPart k FoamGen.degree 0 ∧
        G ∈ PreCell.homogeneousPart k FoamGen.degree 0 ∧
        FoamEq k n o (mergeRight L a b c) (mergeRight L a b c) (F * G) 1 ∧
        FoamEq k n o (mergeLeft L a b c) (mergeLeft L a b c) (G * F) 1 :=
  ⟨mergeAssoc k L a b c R, mergeAssoc_mem L a b c R h, mergeCoassoc k L a b c R,
    mergeCoassoc_mem L a b c R h, (FoamHomogeneous.isDeg_mergeAssoc L a b c R).mem,
    (FoamHomogeneous.isDeg_mergeCoassoc L a b c R).mem, mergeAssoc_mul_mergeCoassoc L a b c R h,
    mergeCoassoc_mul_mergeAssoc L a b c R h⟩

/-- The foams between the two squares on edges `2`, `1` come from the pieces as well: they have
degree `1`, and one way and back is the dot on the incoming `1`-edge minus that on the outgoing
one. -/
theorem square_foams {n : ℕ} (h : 3 ≤ n) (L R : List ℕ) :
    let o := some (eraseZeros (L ++ [2, 1] ++ R))
    let I := squareI L 1 1 1
    ∃ F ∈ foamCells k n o I (squareN L 1 1 1), ∃ G ∈ foamCells k n o (squareN L 1 1 1) I,
      F ∈ PreCell.homogeneousPart k FoamGen.degree 1 ∧
      G ∈ PreCell.homogeneousPart k FoamGen.degree 1 ∧
      FoamEq k n o I I (F * G) (whisk k I [] (pieceCell k (L ++ [2]) (.dot 1 0) R) -
        whisk k [] I (pieceCell k L (.dot 1 0) (2 :: R))) := by
  intro o I
  have hF := squareToN_mem (k := k) (n := n) L 1 1 1 R h
  have hG := squareToI_mem (k := k) (n := n) L 1 1 1 R h
  have hI : wordAct (webAct n) I o = some (eraseZeros (L ++ [1, 2] ++ R)) := by
    simp only [I, o, squareI]
    rw [wordAct_append, wordAct_mergeWord' L 2 1 R rfl (by omega),
      wordAct_splitWord' L 1 2 R rfl]
  refine ⟨_, hF, _, hG, by simpa using (FoamHomogeneous.isDeg_squareToN L 1 1 1 R).mem,
    by simpa using (FoamHomogeneous.isDeg_squareToI L 1 1 1 R).mem, FoamEq.of_rel_sub ?_
      (mul_mem_cells hF hG) (sub_mem ?_ ?_)⟩
  · refine .inl (.inr ⟨by rw [hI]; simp, .inl ⟨L, 1, 1, 1, R, one_pos, one_pos, rfl, rfl, rfl, ?_⟩⟩)
    simp [I, squareSum, boxSum_one, facetDecor_X_zero, facetDecor_one]
  · exact whisk_mem _ _ (o' := some (eraseZeros ((L ++ [2]) ++ [1] ++ R)))
      (pieceCell_dot_mem (L ++ [2]) 1 0 R) (by simp [o]) (by simp) (by simp)
  · exact whisk_mem _ _ (o' := some (eraseZeros (L ++ [1] ++ (2 :: R))))
      (pieceCell_dot_mem L 1 0 (2 :: R)) (hI.trans (by simp)) (by simp) (by simp)

/-- The two seam crossings of splits are inverse to each other modulo the relations. -/
theorem split_seam_crossings {n : ℕ} (L R : List ℕ) (a b c : ℕ) (h : a + b + c ≤ n) :
    let o := some (eraseZeros (L ++ [a + b + c] ++ R))
    FoamEq k n o (splitLeft L a b c) (splitLeft L a b c)
        (pieceCell k L (.assoc a b c) R * pieceCell k L (.coassoc a b c) R) 1 ∧
      FoamEq k n o (splitRight L a b c) (splitRight L a b c)
        (pieceCell k L (.coassoc a b c) R * pieceCell k L (.assoc a b c) R) 1 :=
  ⟨assoc_mul_coassoc L a b c R h, coassoc_mul_assoc L a b c R h⟩

/-- The identity of a digon of two `1`-edges is cut: it is the foam that closes and reopens the
digon with a dot in front below, minus that with a dot at the back above. -/
theorem digon_cut {n : ℕ} (h : 2 ≤ n) (L R : List ℕ) :
    let W := mergeWord L 1 1 ++ splitWord L 1 1
    let front := whisk k (mergeWord L 1 1) (splitWord L 1 1) (pieceCell k (L ++ [1]) (.dot 1 0) R)
    let back := whisk k (mergeWord L 1 1) (splitWord L 1 1) (pieceCell k L (.dot 1 0) (1 :: R))
    let cap := pieceCell k L (.cap 1 1) R
    let cup := pieceCell k L (.cup 1 1) R
    FoamEq k n (some (eraseZeros (L ++ [2] ++ R))) W W 1 (front * cap * cup - cap * cup * back) :=
  digon_eq L R h

/-- The digon with the edges `r` and `1` is the sum of `r + 1` shifted copies of the edge `r + 1`:
there are foams `p l` from the digon to the edge and `i l` back, `l = 0, …, r`, of the degrees
`2 l - r` and `r - 2 l`, inverse to each other as a column and a row modulo the relations. -/
theorem digon_decomposition {n r : ℕ} (h : r + 1 ≤ n) :
    let o := some (eraseZeros [r + 1])
    let W := mergeWord [] r 1 ++ splitWord [] r 1
    ∃ p i : Fin (r + 1) → FoamCell k,
      (∀ l, p l ∈ foamCells k n o W [] ∧ i l ∈ foamCells k n o [] W) ∧
      (∀ l : Fin (r + 1), p l ∈ PreCell.homogeneousPart k FoamGen.degree (2 * (l : ℕ) - r) ∧
        i l ∈ PreCell.homogeneousPart k FoamGen.degree (r - 2 * (l : ℕ))) ∧
      FoamEq k n o W W (∑ l, p l * i l) 1 ∧
      ∀ l m, FoamEq k n o [] [] (i l * p m) (if m = l then 1 else 0) := by
  refine ⟨fun l => dottedDigonCap r l, fun l => dualDigonCup r l,
    fun l => digonCupCap_mem h l,
    fun l => ⟨(isDeg_digonCupCap (Nat.le_of_lt_succ l.2)).1.mem,
      (isDeg_digonCupCap (Nat.le_of_lt_succ l.2)).2.mem⟩, ?_, fun l m => ?_⟩
  · rw [Fin.sum_univ_eq_sum_range fun l => dottedDigonCap r l * dualDigonCup r l]
    exact sum_digonCap_mul_dualCup h
  · simpa [Fin.ext_iff] using dualCup_mul_digonCap (k := k) h l.2 m.2

/-- An `a`-facet with the Schur function of a partition with more than `a` rows is zero, and in the
2-category `nFoam•` so is one with a part above `n - a`. -/
theorem schur_vanishing (L R : List ℕ) :
    (∀ (a : ℕ) {r : ℕ} (c : Fin (r + 1) → ℕ), a < c 0 →
      facetDecor k L a R (columnSchur k a c) = 0) ∧
    ∀ {n b : ℕ} (α : Fin (b + 1) → ℕ), b + 1 ≤ n → Antitone α → n - (b + 1) < α 0 →
      facetDecor k L (b + 1) R (columnSchur k (b + 1) (colLengths α (α 0))) ∈
        ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel k n)
          (some (eraseZeros (L ++ [b + 1] ++ R))) [] [] := by
  refine ⟨fun a r c hc => ?_, fun α hb hα hpart =>
    FurtherTheory.schurSheet_mem_bulletIdeal hb L R α hα hpart⟩
  have h : columnSchur k a c = 0 := Matrix.det_eq_zero_of_row_eq_zero 0 fun j => by
    simp only [Matrix.of_apply, elemSymm]
    rw [if_neg (by simp; omega), dif_neg (by simp; omega)]
  rw [h]
  simp [facetDecor]

end FoamCat.GeneratorsTest
