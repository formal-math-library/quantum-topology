/-
Tests for the complexes of layers and diagrams.
-/
import Canon.FoamCategories.ComplexComposite.Sanity
import Canon.FoamCategories.LadderComplex
import Canon.FoamCategories.RickardComplex.Sanity
import Canon.Lemmas.FurtherTheory.FoamCategories.CurlValue
import Canon.Lemmas.FurtherTheory.FoamCategories.LayerWebs
import Canon.Lemmas.FurtherTheory.FoamCategories.TurnedCrossings
import Canon.Lemmas.FurtherTheory.Foamation.Graded
import Canon.Lemmas.FoamCategories.Bending.BentRelations
import Canon.Lemmas.FoamCategories.Comparison.ModelComparison
import Canon.Lemmas.FoamCategories.Comparison.StepNonzero
import Canon.Lemmas.FoamCategories.Foamation.ImageOfDiagram
import Canon.Lemmas.FoamCategories.Foamation.Uniqueness
import Canon.Lemmas.FoamCategories.Invariance.Braid
import Canon.Lemmas.FoamCategories.Invariance.BraidMove
import Canon.Lemmas.FoamCategories.Invariance.ComposedWebs
import Canon.Lemmas.FoamCategories.Invariance.CrossingDegrees
import Canon.Lemmas.FoamCategories.Invariance.InverseMove
import Canon.Lemmas.FoamCategories.Invariance.KilledLayers
import Canon.Lemmas.FoamCategories.Invariance.TurnSlideBlocks
import Canon.Lemmas.FoamCategories.Invariance.TurnSlides
import Canon.Lemmas.FoamCategories.Invariance.ZigZagMoves
import Canon.Lemmas.FoamCategories.Link.StageWeight
import Canon.Lemmas.FoamCategories.Rickard.GlTwoDifferential
import Canon.Lemmas.KhovanovStudies.TopWebs

/-!
# Tests for the complexes of layers and diagrams

* The weights of words at small stages; in general they read the labels from the top, whole at a
  fitting stage, padded by `n`s and then zeros, and lie in `0, …, n`; a stage more adds `n` to the
  sum, and a sequence with an `n` between other labels is the weight of no word.
* In the 2-category of `gl_m`: the words, shifts and differentials of the crossings of thin, thick
  and opposite strands, with their places between other strands, and the words of cups and caps; at
  two forward strands the complex of a crossing is the shifted Rickard complex.
* Layers as foams: beside any strands a cup is the one web that carries the label `n` to its place
  and splits it, and a cap the mirror; these passages are the images of the unshifted Rickard
  complexes; a crossing of two forward strands is the image of the shifted Rickard complex.
* Diagrams as foams: straight strands, the circle, and the two crossings of strands of colour `1`
  with their differential; cutting a diagram; the second and third moves and the zig-zags.  A curl
  on a strand of colour `a` moves the complex to the degree `-a` or `a` and shifts it, so the
  complex sees the framing.
* A crossing with a strand to the right is built from one left-directed crossing of the same sign;
  on whichever side it is turned, the complex is the same, a shifted Rickard complex.
* The 2-functor to foams is `Φ_n`: one exists over every commutative ring, and all give a layer and
  a diagram equivalent complexes.
* The completed 2-functor extends the 2-functor, and each term of the complex of a layer is a
  retract of its value on a word.
-/

noncomputable section

namespace FoamCat.LadderComplexSanity

open CategoryTheory CategoryTheory.Bicategory Diagram.Layered.Piece

universe u

/-- A forward strand of colour `1` for `sl_2`. -/
abbrev one : Strand 2 := ⟨1, Nat.one_pos, Nat.one_lt_two, true⟩

/-- A forward strand of colour `2` for `sl_3`. -/
def two : Strand 3 := ⟨2, Nat.two_pos, by omega, true⟩

/-- A forward strand of colour `1` for `sl_3`. -/
def oneThree : Strand 3 := ⟨1, Nat.one_pos, by omega, true⟩

/-- The weights of words at small stages. -/
theorem stageWeight_values :
    stageWeight 1 ([] : List (Strand 2)) = ![2, 0] ∧ stageWeight 1 [one, one] = ![1, 1] ∧
      stageWeight 2 [two, two.reverse] = ![2, 1, 3, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl

/-- For a word of even length at most `2 * s` nothing is cut or added: the coordinates of the
weight, from the first to the last, are all the labels of the sequence of the stage. -/
theorem stageWeight_whole {n s : ℕ} (u : List (Strand n)) (he : Even u.length)
    (hu : u.length ≤ 2 * s) :
    List.ofFn (stageWeight s u) = (stageObject s u).map (Nat.cast : ℕ → ℤ) := by
  refine List.ext_getElem (by simp [length_stageObject he hu]) fun i h₁ h₂ => ?_
  simp at h₂
  simp [stageWeight, List.getD_eq_getElem?_getD, h₂]

/-- The first coordinates are the labels of the strands, from the top. -/
theorem stageWeight_labels {n s : ℕ} (u : List (Strand n)) (i : Fin (2 * s))
    (hi : (i : ℕ) < u.length) : stageWeight s u i = (u[(i : ℕ)].label : ℤ) := by
  simp [stageWeight, stageObject, List.getD_eq_getElem?_getD, List.getElem?_append, hi]

/-- Every weight of a word is bounded by `n`: its coordinates lie in `0, …, n`. -/
theorem stageWeight_bounded {n s : ℕ} (u : List (Strand n)) (i : Fin (2 * s)) :
    0 ≤ stageWeight s u i ∧ stageWeight s u i ≤ n := by
  refine ⟨Int.natCast_nonneg _, Int.ofNat_le.2 ?_⟩
  rw [List.getD_eq_getElem?_getD]
  rcases h : (stageObject s u)[(i : ℕ)]? with _ | a
  · exact Nat.zero_le _
  · have ha := List.mem_of_getElem? h
    simp [stageObject] at ha
    rcases ha with ⟨x, -, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · have := x.colour_lt
      cases hx : x.forward <;> simp [Strand.label, hx]
      omega
    · exact le_rfl
    · exact Nat.zero_le _

/-- Padding: after the labels of the word come the labels `n`, up to the coordinate
`s + u.length / 2`, and then the zeros. -/
theorem stageWeight_padding {n s : ℕ} (u : List (Strand n)) (he : Even u.length)
    (hu : u.length ≤ 2 * s) (i : Fin (2 * s)) :
    (u.length ≤ (i : ℕ) → (i : ℕ) < s + u.length / 2 → stageWeight s u i = n) ∧
      (s + u.length / 2 ≤ (i : ℕ) → stageWeight s u i = 0) := by
  obtain ⟨t, ht⟩ := he
  refine ⟨fun h₁ h₂ => ?_, fun h₁ => ?_⟩ <;>
    simp only [stageWeight, stageObject, List.getD_eq_getElem?_getD, List.getElem?_append,
      List.getElem?_replicate, List.length_append, List.length_map, List.length_replicate] <;>
    split_ifs <;> simp <;> omega

/-- One stage more adds a label `n` and a label `0`: the sum, which is the source's `N`, grows by
`n`. -/
theorem stageWeight_succ {n s : ℕ} (u : List (Strand n)) (he : Even u.length)
    (hu : u.length ≤ 2 * s) :
    ∑ i, stageWeight (s + 1) u i = ∑ i, stageWeight s u i + n := by
  rw [← List.sum_ofFn, ← List.sum_ofFn, stageWeight_whole u he hu,
    stageWeight_whole u he (by omega)]
  obtain ⟨t, ht⟩ := he
  simp [stageObject, List.sum_append, show (t + t) / 2 = t by omega, ht,
    show s + 1 - t = s - t + 1 by omega]
  ring

/-- The source's non-example: a sequence with an `n` between two other labels, as a cup placed
beside strands gives naively, is not canonical and is the weight of no word. -/
theorem stageWeight_ne_noncanonical (u : List (Strand 3)) : stageWeight 2 u ≠ ![1, 3, 2, 0] := by
  intro h
  have h1 := congrFun h ⟨1, by decide⟩
  have h2 := congrFun h ⟨2, by decide⟩
  have lt : ∀ x : Strand 3, x.label < 3 := fun x => by
    have := x.colour_lt; have := x.colour_pos
    unfold Strand.label; split <;> omega
  match u, h1, h2 with
  | [], _, h2 => simp [stageWeight, stageObject] at h2
  | [_], h1, h2 => simp [stageWeight, stageObject] at h2
  | _ :: y :: _, h1, _ =>
    have := lt y
    simp [stageWeight, stageObject] at h1
    omega

/-- The positive crossing of two forward strands of colour `1`: in degree `-1` one summand, the
empty word with the shift `1`, that is `q⁻¹`. -/
theorem positive_degree_neg_one :
    let P := ((shiftedRickard (k := ℚ) (0 : Fin (2 - 1)) ![1, 1] false).X (-1)).X
    Nonempty P.ι ∧ ∀ x, (P.X x).2 = 1 ∧ (P.X x).1.1 = [] := by
  refine ⟨⟨PUnit.unit⟩, fun x => ⟨rfl, rfl⟩⟩

/-- The positive crossing of two forward strands of colour `1`: in degree `0` the word `F E`
without shift, and nothing in degree `-2`. -/
theorem positive_degree_zero :
    (let P := ((shiftedRickard (k := ℚ) (0 : Fin (2 - 1)) ![1, 1] false).X 0).X;
      Nonempty P.ι ∧ ∀ x, (P.X x).2 = 0 ∧ (P.X x).1.1 = [(-1, 0), (1, 0)]) ∧
      IsEmpty ((shiftedRickard (k := ℚ) (0 : Fin (2 - 1)) ![1, 1] false).X (-2)).X.ι := by
  refine ⟨⟨⟨PUnit.unit⟩, fun x => ⟨rfl, rfl⟩⟩, ⟨fun x => PEmpty.elim x⟩⟩

/-- The negative crossing of two forward strands of colour `1`: the word `F E` in degree `0`, the
empty word shifted by `-1`, that is `q`, in degree `1`, and nothing in degree `2`. -/
theorem negative_degrees :
    (let P := ((shiftedRickard (k := ℚ) (0 : Fin (2 - 1)) ![1, 1] true).X 1).X;
      Nonempty P.ι ∧ ∀ x, (P.X x).2 = -1 ∧ (P.X x).1.1 = []) ∧
    (let P := ((shiftedRickard (k := ℚ) (0 : Fin (2 - 1)) ![1, 1] true).X 0).X;
      Nonempty P.ι ∧ ∀ x, (P.X x).2 = 0 ∧ (P.X x).1.1 = [(-1, 0), (1, 0)]) ∧
      IsEmpty ((shiftedRickard (k := ℚ) (0 : Fin (2 - 1)) ![1, 1] true).X 2).X.ι := by
  refine ⟨⟨⟨PUnit.unit⟩, fun x => ⟨rfl, rfl⟩⟩, ⟨⟨PUnit.unit⟩, fun x => ⟨rfl, rfl⟩⟩,
    ⟨fun x => PEmpty.elim x⟩⟩

/-- What holds for the Rickard complex with the shift of a crossing holds for the complex of the
crossing between a weight and its reflection. -/
theorem glCrossing_transfer {n m : ℕ} (x y : Strand n) (over : Bool) (i : Fin (m - 1))
    (lam mu : Fin m → ℤ) (h : glReflect i lam = mu)
    (P : ∀ nu, CochainComplex (GlCompletedHom (k := ℚ) lam nu) ℤ → Prop)
    (hP : P _ (rickardShifted i lam over (crossingShift x y over))) :
    P mu (glCrossingComplex x y over i lam mu) := by
  subst h
  rw [glCrossingComplex, dif_pos rfl]
  exact hP

/-- The positive crossing of forward strands of the colours `2`, `1` for `sl_3` starts in degree
`-1`, with the one letter `F` shifted by `1`. -/
theorem unequal_degree_neg_one :
    let P := ((shiftedRickard (k := ℚ) (0 : Fin (2 - 1)) ![2, 1] false).X (-1)).X
    Nonempty P.ι ∧ ∀ x, (P.X x).2 = 1 ∧ (P.X x).1.1 = [(-1, 0)] := by
  refine ⟨⟨PUnit.unit⟩, fun x => ⟨rfl, rfl⟩⟩

/-- With the smaller label on the left the complex starts in degree `-1` as well, with the one
letter `E` shifted by `1`. -/
theorem reversed_degree_neg_one :
    let P := ((shiftedRickard (k := ℚ) (0 : Fin (2 - 1)) ![1, 2] false).X (-1)).X
    Nonempty P.ι ∧ ∀ x, (P.X x).2 = 1 ∧ (P.X x).1.1 = [(1, 0)] := by
  refine ⟨⟨PUnit.unit⟩, fun x => ⟨rfl, rfl⟩⟩

/-- The differential of a shifted Rickard complex is that of the Rickard complex, shifted in
quantum degree and with the sign of the homological shift. -/
theorem rickardShifted_d {m : ℕ} (i : Fin (m - 1)) (lam : Fin m → ℤ) (inverse : Bool)
    (t p q : ℤ) :
    let f : (glShift (k := ℚ) lam (glReflect i lam) t).obj ((glRickard i lam inverse).X (p + t)) ⟶
        (glShift lam (glReflect i lam) t).obj ((glRickard i lam inverse).X (q + t)) :=
      (glShift lam (glReflect i lam) t).map ((glRickard i lam inverse).d (p + t) (q + t))
    (rickardShifted (k := ℚ) i lam inverse t).d p q = (t.negOnePow • f :) :=
  rfl

/-- The differential of the shifted Rickard complex at the weight `(1, 1)`, from degree `-1` to
degree `0`, is not zero. -/
theorem shiftedRickard_d_ne_zero :
    (shiftedRickard (k := ℚ) (0 : Fin (2 - 1)) ![1, 1] false).d (-1) 0 ≠ 0 := by
  intro h0
  refine GlTwo.rickardComplex_d_ne_zero ?_
  rw [shiftedRickard, rickardShifted_d (0 : Fin (2 - 1)) ![1, 1] false _ (-1) 0] at h0
  have h1 := (smul_eq_zero_iff_eq _).1 h0
  apply Idempotents.Karoubi.Hom.ext
  funext x y
  refine Subtype.ext ?_
  exact congrArg (fun g => (g.f x y).1) h1

/-- **The source's crossings.**  At the labels of two forward strands the complex of a crossing is
the shifted Rickard complex, or the shifted inverse one when the first strand is in front. -/
theorem crossing_forward {n m : ℕ} (x y : Strand n) (hx : x.forward = true)
    (hy : y.forward = true) (over : Bool) (i : Fin (m - 1)) (lam : Fin m → ℤ)
    (ha : lam (leftUpright i) = x.colour) (hb : lam (rightUpright i) = y.colour) :
    glCrossingComplex (k := ℚ) x y over i lam (glReflect i lam) =
      shiftedRickard i lam over := by
  rw [glCrossingComplex, dif_pos rfl, shiftedRickard, ha, hb]
  cases over <;> simp [crossingShift, strandCrossingSign, hx, hy]

/-- At a fitting stage the crossing of two forward strands is the shifted Rickard complex at its
node, whose two labels are the colours of the strands. -/
theorem piece_cross_forward {n s : ℕ} (p : List (Strand n)) (x y : Strand n) (over : Bool)
    (q : List (Strand n)) (hx : x.forward = true) (hy : y.forward = true)
    (hp : p.length < 2 * s - 1) :
    HEq (glLayerComplex (k := ℚ) s ((p, cross x y over, q) : LinkLayer n))
      (shiftedRickard (k := ℚ) ⟨p.length, hp⟩ (stageWeight s (p ++ [x, y] ++ q)) over) := by
  refine HEq.trans (heq_of_eq (dif_pos hp)) ?_
  have hw := stageWeight_cross p x y q hp
  have h2 : ∀ (mu : Fin (2 * s) → ℤ) (lam : Fin (2 * s) → ℤ),
      lam = stageWeight s (p ++ [x, y] ++ q) → glReflect ⟨p.length, hp⟩ lam = mu →
      HEq (glCrossingComplex (k := ℚ) x y over ⟨p.length, hp⟩ lam mu)
        (shiftedRickard (k := ℚ) ⟨p.length, hp⟩ (stageWeight s (p ++ [x, y] ++ q)) over) := by
    rintro mu lam rfl rfl
    refine heq_of_eq (crossing_forward x y hx hy over _ _ ?_ ?_) <;>
      simp [stageWeight, stageObject, leftUpright, rightUpright, Strand.label, hx, hy,
        List.getD]
  exact h2 _ _ (congrArg (stageWeight s) rfl) hw

/-- In the degree `d` the complex is one summand of the word `w` with the shift `t`. -/
def HasTerm {m : ℕ} {lam mu : Fin m → ℤ} (K : CochainComplex (GlCompletedHom (k := ℚ) lam mu) ℤ)
    (d : ℤ) (w : List (ℤˣ × Fin (m - 1))) (t : ℤ) : Prop :=
  Nonempty (K.X d).X.ι ∧ Subsingleton (K.X d).X.ι ∧
    ∀ x, ((K.X d).X.X x).2 = t ∧ ((K.X d).X.X x).1.1 = w

/-- The complex of the crossing of two strands with no others, at the stage `1`. -/
abbrev crossingTerms {n : ℕ} (x y : Strand n) (over : Bool) :=
  glLayerComplex (k := ℚ) 1 (([], cross x y over, []) : LinkLayer n)

/-- The terms of the crossing of two strands are those of the shifted Rickard complex. -/
theorem crossingTerms_transfer {n : ℕ} (x y : Strand n) (over : Bool)
    (P : ∀ nu, CochainComplex (GlCompletedHom (k := ℚ) (stageWeight 1 [x, y]) nu) ℤ → Prop)
    (hP : P _ (rickardShifted ⟨0, Nat.one_pos⟩ _ over (crossingShift x y over))) :
    P _ (crossingTerms x y over) :=
  glCrossing_transfer x y over ⟨0, Nat.one_pos⟩ _ _
    (stageWeight_cross (s := 1) [] x y [] Nat.one_pos)
    P hP

/-- The source's complex of the positive crossing of two left-directed strands of colour `1`:
nothing below degree `-1`; there the two strands with the shift `1` of `q⁻¹`; in degree `0` the word
`F E`, unshifted. -/
theorem crossingTerms_positive :
    (∀ d < -1, IsEmpty ((crossingTerms one one false).X d).X.ι) ∧
      HasTerm (crossingTerms one one false) (-1) [] 1 ∧
      HasTerm (crossingTerms one one false) 0 [(-1, 0), (1, 0)] 0 := by
  refine crossingTerms_transfer one one false (fun _ K => (∀ d < -1, IsEmpty (K.X d).X.ι) ∧
      HasTerm K (-1) [] 1 ∧ HasTerm K 0 [(-1, 0), (1, 0)] 0)
    ⟨fun d hd => ?_, ⟨⟨PUnit.unit⟩, ⟨fun _ _ => rfl⟩, fun _ => ⟨rfl, rfl⟩⟩,
      ⟨PUnit.unit⟩, ⟨fun _ _ => rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, d = Int.negSucc (r + 1) := ⟨(-d - 2).toNat, by omega⟩
  exact ⟨fun x => PEmpty.elim x⟩

/-- The differential between these two terms is not zero. -/
theorem crossingTerms_positive_d_ne_zero : (crossingTerms one one false).d (-1) 0 ≠ 0 := by
  refine crossingTerms_transfer one one false (fun _ K => K.d (-1) 0 ≠ 0) fun h0 => ?_
  refine shiftedRickard_d_ne_zero ?_
  have e : stageWeight 1 [one, one] = ![1, 1] := by funext i; fin_cases i <;> rfl
  exact e ▸ h0

/-- The source's complex of the negative crossing of two left-directed strands of colour `1`: in
degree `0` the word `F E`, unshifted; in degree `1` the two strands with the shift `-1` of `q`, and
nothing above. -/
theorem crossingTerms_negative :
    HasTerm (crossingTerms one one true) 0 [(-1, 0), (1, 0)] 0 ∧
      HasTerm (crossingTerms one one true) 1 [] (-1) ∧
      ∀ d > 1, IsEmpty ((crossingTerms one one true).X d).X.ι := by
  refine crossingTerms_transfer one one true (fun _ K => HasTerm K 0 [(-1, 0), (1, 0)] 0 ∧
      HasTerm K 1 [] (-1) ∧ ∀ d > 1, IsEmpty (K.X d).X.ι)
    ⟨⟨⟨PUnit.unit⟩, ⟨fun _ _ => rfl⟩, fun _ => ⟨rfl, rfl⟩⟩,
      ⟨⟨PUnit.unit⟩, ⟨fun _ _ => rfl⟩, fun _ => ⟨rfl, rfl⟩⟩, fun d hd => ?_⟩
  change IsEmpty (((glRickard (k := ℚ) (0 : Fin (2 - 1)) (stageWeight 1 [one, one]) true).X
    (d + -1)).X.ι)
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, d = r + 2 := ⟨(d - 2).toNat, by omega⟩
  rw [show (r : ℤ) + 2 + -1 = Int.ofNat (r + 1) by simp; omega]
  exact ⟨fun x => PEmpty.elim x⟩

/-- Strands of the colours `2` and `1` for `sl_3`, in both orders: the positive crossing starts in
degree `-1` with the one rung that exchanges the labels, shifted by `1`. -/
theorem crossingTerms_thick :
    HasTerm (crossingTerms two oneThree false) (-1) [(-1, 0)] 1 ∧
      HasTerm (crossingTerms oneThree two false) (-1) [(1, 0)] 1 :=
  ⟨crossingTerms_transfer two oneThree false (fun _ K => HasTerm K (-1) [(-1, 0)] 1)
      ⟨⟨PUnit.unit⟩, ⟨fun _ _ => rfl⟩, fun _ => ⟨rfl, rfl⟩⟩,
    crossingTerms_transfer oneThree two false (fun _ K => HasTerm K (-1) [(1, 0)] 1)
      ⟨⟨PUnit.unit⟩, ⟨fun _ _ => rfl⟩, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- Opposite strands: for colour `1` and `sl_2` the complex is not shifted, and for colour `2` and
`sl_3` the negative crossing starts in degree `1`, shifted by `-1`. -/
theorem crossingTerms_opposite :
    HasTerm (crossingTerms one one.reverse false) 0 [] 0 ∧
      HasTerm (crossingTerms two two.reverse false) 1 [(-1, 0)] (-1) :=
  ⟨crossingTerms_transfer one one.reverse false (fun _ K => HasTerm K 0 [] 0)
      ⟨⟨PUnit.unit⟩, ⟨fun _ _ => rfl⟩, fun _ => ⟨rfl, rfl⟩⟩,
    crossingTerms_transfer two two.reverse false (fun _ K => HasTerm K 1 [(-1, 0)] (-1))
      ⟨⟨PUnit.unit⟩, ⟨fun _ _ => rfl⟩, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- A crossing after one strand sits at the node `1`. -/
theorem piece_node :
    HasTerm (glLayerComplex 2 (([one], cross one one false, [one.reverse]) : LinkLayer 2)) 0
      [(-1, 1), (1, 1)] 0 :=
  glCrossing_transfer one one false ⟨1, by decide⟩ _ _
    (stageWeight_cross (s := 2) [one] one one [one.reverse] (by decide))
    (fun _ K => HasTerm K 0 [(-1, 1), (1, 1)] 0)
    ⟨⟨PUnit.unit⟩, ⟨fun _ _ => rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- A cup and a cap with no other strands, for `sl_3` at the stage `1`: the label `3` splits into
`2` above `1` by one letter `F`, and `1` above `2` merge into it by two letters `E`, which carry the
divided power `E^(2)`. -/
theorem piece_cup_split :
    HasTerm (glLayerComplex 1 (([], cup two, []) : LinkLayer 3)) 0 [(-1, 0)] 0 ∧
      HasTerm (glLayerComplex 1 (([], cap two, []) : LinkLayer 3)) 0 [(1, 0), (1, 0)] (-1) :=
  ⟨⟨⟨PUnit.unit⟩, ⟨fun _ _ => rfl⟩, fun _ => ⟨rfl, rfl⟩⟩,
    ⟨⟨PUnit.unit⟩, ⟨fun _ _ => rfl⟩, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- A cup before two strands is the word `F₀ F₁ F₂ E₀ E₁`, and a cap before them is
`F₁ F₀ E₂ E₁ E₀`, the last letter acting first. -/
theorem piece_cup_word :
    HasTerm (glLayerComplex 2 (([], cup one, [one, one.reverse]) : LinkLayer 2)) 0
        [(-1, 0), (-1, 1), (-1, 2), (1, 0), (1, 1)] 0 ∧
      HasTerm (glLayerComplex 2 (([], cap one, [one, one.reverse]) : LinkLayer 2)) 0
        [(-1, 1), (-1, 0), (1, 2), (1, 1), (1, 0)] 0 :=
  ⟨⟨⟨PUnit.unit⟩, ⟨fun _ _ => rfl⟩, fun _ => ⟨rfl, rfl⟩⟩,
    ⟨⟨PUnit.unit⟩, ⟨fun _ _ => rfl⟩, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- Between the weights that a word joins its complex is the product of divided powers in degree
`0`, with no summands elsewhere up to isomorphism. -/
theorem glWord_terms {m : ℕ} (w : List (ℤˣ × Fin (m - 1) × ℕ)) (lam mu : Fin m → ℤ)
    (hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) w = mu) :
    Nonempty ((glWordComplex (k := ℚ) w lam mu).X 0 ≅ glDividedPower w lam mu hw) ∧
      ∀ d : ℤ, d ≠ 0 → Limits.IsZero ((glWordComplex (k := ℚ) w lam mu).X d) := by
  refine ⟨?_, fun d hd => HomologicalComplex.isZero_single_obj_X _ 0 _ d hd⟩
  simp only [glWordComplex, dif_pos hw]
  exact ⟨HomologicalComplex.singleObjXSelf _ 0 _⟩

/-- At a fitting stage a cup is the product of divided powers of its word in degree `0`. -/
theorem piece_cup {n s : ℕ} (p : List (Strand n)) (x : Strand n) (q : List (Strand n))
    (he : Even (p.length + q.length)) (hs : p.length + q.length + 2 ≤ 2 * s) :
    Nonempty ((glLayerComplex (k := ℚ) s ((p, cup x, q) : LinkLayer n)).X 0 ≅
      glDividedPower (nodeWord (2 * s) (cupWord s p x q)) _ _
        (by simpa [Diagram.Layered.Layer.dom, Diagram.Layered.Layer.cod, cup,
          Diagram.Layered.Piece.dom, Diagram.Layered.Piece.cod] using
            stageWeight_cup p x q he hs)) :=
  (glWord_terms _ _ _ _).1

/-- At a fitting stage a cap is the product of divided powers of its word in degree `0`. -/
theorem piece_cap {n s : ℕ} (p : List (Strand n)) (x : Strand n) (q : List (Strand n))
    (he : Even (p.length + q.length)) (hs : p.length + q.length + 2 ≤ 2 * s) :
    Nonempty ((glLayerComplex (k := ℚ) s ((p, cap x, q) : LinkLayer n)).X 0 ≅
      glDividedPower (nodeWord (2 * s) (capWord s p x q)) _ _
        (by simpa [Diagram.Layered.Layer.dom, Diagram.Layered.Layer.cod, cap,
          Diagram.Layered.Piece.dom, Diagram.Layered.Piece.cod] using
            stageWeight_cap p x q he hs)) :=
  (glWord_terms _ _ _ _).1

/-- At a fitting stage a crossing is the shifted Rickard complex at its node, from the weight
before it to the reflected weight. -/
theorem piece_cross {n s : ℕ} (p : List (Strand n)) (x y : Strand n) (over : Bool)
    (q : List (Strand n)) (hp : p.length < 2 * s - 1) :
    stageWeight s (p ++ [y, x] ++ q) = glReflect ⟨p.length, hp⟩ (stageWeight s (p ++ [x, y] ++ q)) ∧
      HEq (glLayerComplex (k := ℚ) s ((p, cross x y over, q) : LinkLayer n))
        (rickardShifted (k := ℚ) ⟨p.length, hp⟩ (stageWeight s (p ++ [x, y] ++ q)) over
          (crossingShift x y over)) := by
  refine ⟨(stageWeight_cross p x y q hp).symm, ?_⟩
  have key : ∀ mu, glReflect ⟨p.length, hp⟩ (stageWeight s (p ++ [x, y] ++ q)) = mu →
      HEq (glCrossingComplex (k := ℚ) x y over ⟨p.length, hp⟩ (stageWeight s (p ++ [x, y] ++ q)) mu)
        (rickardShifted (k := ℚ) ⟨p.length, hp⟩ (stageWeight s (p ++ [x, y] ++ q)) over
          (crossingShift x y over)) := by
    intro mu h
    subst h
    unfold glCrossingComplex
    rw [dif_pos rfl]
  refine HEq.trans (heq_of_eq ?_) (key _ (stageWeight_cross p x y q hp))
  exact dif_pos hp

variable {k : Type} [CommRing k] {C : Type} [Bicategory.{0, 1} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Limits.HasFiniteBiproducts (a ⟶ b)]
  [LocallyPreadditive C] {n s : ℕ}

omit [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Limits.HasFiniteBiproducts (a ⟶ b)]
  [LocallyPreadditive C] in
/-- The completion is harmless: on a 1-morphism of `U` itself the completed 2-functor has the
value of the 2-functor. -/
theorem completedFunctor_toKaroubi {m : ℕ} (Φ : Pseudofunctor (CategorifiedGl k m) C)
    (lam mu : Fin m → ℤ) (W : glWeight k lam ⟶ glWeight k mu) :
    Nonempty ((completedFunctor Φ lam mu).obj ((Idempotents.toKaroubi _).obj W) ≅
      (Idempotents.toKaroubi _).obj ((Φ.mapFunctor (glWeight k lam) (glWeight k mu)).obj W)) :=
  ⟨((Idempotents.functorExtension₂CompWhiskeringLeftToKaroubiIso _ _).app
    (Φ.mapFunctor (glWeight k lam) (glWeight k mu))).app W⟩

/-- The complex of a layer in `U` only carries that of the target: each term of the latter is the
image of an idempotent on the value of the 2-functor at the word beneath the term of the former. -/
theorem layerComplex_retract (Φ : Pseudofunctor (CategorifiedGl k (2 * s)) C)
    (hΦ : ∀ a b : CategorifiedGl k (2 * s), (Φ.mapFunctor a b).Additive)
    (hbd : RickardBounded Φ) (l : LinkLayer n) (p : ℤ) :
    Nonempty (Retract ((layerComplex Φ hΦ hbd l).1.X p)
      ((Idempotents.toKaroubi _).obj ((Φ.mapFunctor _ _).obj
        ((glLayerComplex (k := k) s l).X p).X))) :=
  let P := (layerComplex Φ hΦ hbd l).1.X p
  ⟨{ i := Idempotents.Karoubi.decompId_i P, r := Idempotents.Karoubi.decompId_p P,
     retract := (Idempotents.Karoubi.decompId P).symm }⟩

section Webs

open KacMoody PresentedBicategory FurtherTheory.ThickWebs

variable {k : Type} [CommRing k] {n s : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- Straight strands, any number of them, have the identity of their object in degree `0`: the
identity web of their labels completed by labels `n` and `0`. -/
theorem ladderComplex_straight (hΦ : IsFoamation n Φ) (u : List (Strand n)) :
    ladderComplex hΦ ([] : List (LinkLayer n)) (rfl : IsTanglePath u [] u) =
      identityComplex (completedObj Φ (stageWeight s u)) :=
  rfl

/-- Composites of images of 1-morphisms are images of their composites. -/
theorem nonempty_iso_comp {B : Type*} [Bicategory B] {a b c : LocalIdempotentCompletion B}
    {W : a.as ⟶ b.as} {V : b.as ⟶ c.as} {P : a ⟶ b} {Q : b ⟶ c}
    (e : ((Idempotents.toKaroubi (a.as ⟶ b.as)).obj W : a ⟶ b) ≅ P)
    (f : ((Idempotents.toKaroubi (b.as ⟶ c.as)).obj V : b ⟶ c) ≅ Q) :
    Nonempty (((Idempotents.toKaroubi (a.as ⟶ c.as)).obj (W ≫ V) : a ⟶ c) ≅ P ≫ Q) := by
  have h : (Idempotents.toKaroubi (a.as ⟶ c.as)).obj (W ≫ V) =
      karoubiHComp ((Idempotents.toKaroubi (a.as ⟶ b.as)).obj W)
        ((Idempotents.toKaroubi (b.as ⟶ c.as)).obj V) :=
    Idempotents.Karoubi.ext rfl ((Category.comp_id _).trans
      ((show 𝟙 (W ≫ V) = hcomp₂ (𝟙 W) (𝟙 V) by simp [hcomp₂]).trans (Category.id_comp _).symm))
  exact ⟨eqToIso h ≪≫ (whiskerRightIso e _ ≪≫ whiskerLeftIso P f :)⟩



/-- The complex has in the degree `d` the web of the word `w` with the shift `t`. -/
def HasWeb {a b : NFoam k n} (K : CochainComplex (Idempotents.Karoubi (a ⟶ b)) ℤ) (d : ℤ)
    (w : List WebStep) (t : ℤ) : Prop :=
  LeadsTo a b w ∧ Nonempty (K.X d ≅ (Idempotents.toKaroubi (a ⟶ b)).obj (webSum a b w t))

/-- The complex is the web of the word `w` with the shift `t` in the degree `d`, and zero in all
other degrees. -/
def IsWeb {a b : NFoam k n} (K : CochainComplex (Idempotents.Karoubi (a ⟶ b)) ℤ) (d : ℤ)
    (w : List WebStep) (t : ℤ) : Prop :=
  HasWeb K d w t ∧ ∀ i, i ≠ d → Limits.IsZero (K.X i)

/-- The complex is one web up to homotopy. -/
def IsWebUpToHomotopy {a b : NFoam k n} (K : CochainComplex (Idempotents.Karoubi (a ⟶ b)) ℤ) (d : ℤ)
    (w : List WebStep) (t : ℤ) : Prop :=
  ∃ L, Nonempty (HomotopyEquiv K L) ∧ IsWeb L d w t

/-- A web is not zero over a field of characteristic `0`. -/
theorem HasWeb.not_isZero {k : Type} [Field k] [CharZero k] {a b : NFoam k n}
    {K : CochainComplex (Idempotents.Karoubi (a ⟶ b)) ℤ}
    {d : ℤ} {w : List WebStep} {t : ℤ} (h : HasWeb K d w t) : ¬ Limits.IsZero (K.X d) :=
  fun hz => KhovanovStudies.TopWebs.not_isZero_web h.1 t (hz.of_iso h.2.some.symm)

section Composites

variable {a b c : NFoam k n}
  {K : BoundedHomComplex (LocalIdempotentCompletion.of a) (LocalIdempotentCompletion.of b)}
  {L : BoundedHomComplex (LocalIdempotentCompletion.of b) (LocalIdempotentCompletion.of c)}
  {i j : ℤ} {w v : List WebStep} {s t : ℤ}

/-- Where only one pair of terms contributes, webs compose. -/
theorem HasWeb.hcomp (hK : HasWeb K.1 i w s) (hL : HasWeb L.1 j v t)
    (h : (∀ p, p ≠ i → Limits.IsZero (K.1.X p)) ∨ ∀ p, p ≠ j → Limits.IsZero (L.1.X p)) :
    HasWeb (hcompComplex K L).1 (i + j) (v ++ w) (s + t) := by
  obtain ⟨hw, ⟨e⟩⟩ := hK
  obtain ⟨hv, ⟨f⟩⟩ := hL
  obtain ⟨g⟩ := nonempty_webSum_comp hw hv s t
  obtain ⟨c⟩ := nonempty_iso_comp e.symm f.symm
  obtain ⟨r⟩ := ComplexCompositeSanity.hcompComplex_term K L i j fun p q hpq hp =>
    h.imp (fun h => h p hp) fun h => h q (by omega)
  exact ⟨hw.comp hv, ⟨r.symm ≪≫ c.symm ≪≫ (Idempotents.toKaroubi _).mapIso g.symm⟩⟩

/-- Webs in one degree compose. -/
theorem IsWeb.hcomp (hK : IsWeb K.1 i w s) (hL : IsWeb L.1 j v t) :
    IsWeb (hcompComplex K L).1 (i + j) (v ++ w) (s + t) :=
  ⟨hK.1.hcomp hL.1 (.inl hK.2), fun p hp => isZero_hcompComplex_X _ _ p fun q r hqr => by
    by_cases hq : q = i
    · exact .inr (hL.2 r (by omega))
    · exact .inl (hK.2 q hq)⟩

/-- The composite with an identity is the same web. -/
theorem IsWeb.rightUnit (hK : IsWeb K.1 i w s) :
    IsWeb (hcompComplex K (identityComplex (LocalIdempotentCompletion.of b))).1 i w s := by
  let u (i : ℤ) := (HomologicalComplex.eval _ _ i).mapIso (hcompComplexRightUnitor K)
  obtain ⟨⟨hw, ⟨e⟩⟩, hz⟩ := hK
  exact ⟨⟨hw, ⟨u i ≪≫ e⟩⟩, fun i hi => (hz i hi).of_iso (u i)⟩

/-- A transported web is a web. -/
theorem IsWeb.cast {a' : NFoam k n} (h : a = a') (hK : IsWeb K.1 i w s) :
    IsWeb (castHomComplex (congrArg LocalIdempotentCompletion.of h) rfl K).1 i w s := by
  subst h
  exact hK

end Composites

/-- The image of a complex with one product of divided powers is that product's image in degree
`0` alone. -/
theorem image_word (hΦ : IsFoamation n Φ) (w : List (ℤˣ × Fin (2 * s - 1) × ℕ))
    (lam mu : Fin (2 * s) → ℤ) (hw : lam + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) w = mu) :
    Nonempty ((completedFunctor Φ lam mu).obj ((glWordComplex (k := k) w lam mu).X 0) ≅
        (completedFunctor Φ lam mu).obj (glDividedPower w lam mu hw)) ∧
      ∀ d : ℤ, d ≠ 0 → Limits.IsZero
        ((completedFunctor Φ lam mu).obj ((glWordComplex (k := k) w lam mu).X d)) := by
  have := completedFunctor_additive Φ hΦ.additive lam mu
  unfold glWordComplex
  rw [dif_pos hw]
  exact ⟨⟨(completedFunctor Φ lam mu).mapIso (HomologicalComplex.singleObjXSelf _ 0 _)⟩,
    fun d hd => Functor.map_isZero _ (HomologicalComplex.isZero_single_obj_X _ 0 _ d hd)⟩

/-- **The source's cups, beside any strands.**  A cup is one unshifted web: the label `n` is carried
to its place past each strand `z` behind, by merging it with the rest of `z` and splitting again,
and there it splits into the labels of `x` and `x.reverse`. -/
theorem layerUdotComplex_cup_web (hΦ : IsFoamation n Φ) (p : List (Strand n)) (x : Strand n)
    (q : List (Strand n)) (he : Even (p.length + q.length))
    (hs : p.length + q.length + 2 ≤ 2 * s) :
    IsWeb (layerUdotComplex hΦ ((p, cup x, q) : LinkLayer n)).1 0
      (.split p.length x.label :: (q.zipIdx p.length).flatMap fun z =>
        [.merge z.2, .split (z.2 + 1) z.1.reverse.label]) 0 := by
  have hw : stageWeight s (p ++ [] ++ q) + QuantumGroup.Udot.wtDiv (glRoot (2 * s))
      (nodeWord (2 * s) (cupWord s p x q)) = stageWeight s (p ++ [x, x.reverse] ++ q) := by
    simpa using stageWeight_cup p x q he hs
  obtain ⟨hl, ⟨e⟩⟩ := nonempty_cup_iso hΦ p x q he hs (by simp) hw
  obtain ⟨⟨i⟩, hz⟩ := image_word hΦ _ _ _ hw
  exact ⟨⟨hl, ⟨i ≪≫ e⟩⟩, hz⟩

/-- **The source's caps, beside any strands.**  A cap is one unshifted web: the labels of
`x.reverse` and `x` merge to `n`, which is carried back past the strands behind. -/
theorem layerUdotComplex_cap_web (hΦ : IsFoamation n Φ) (p : List (Strand n)) (x : Strand n)
    (q : List (Strand n)) (he : Even (p.length + q.length))
    (hs : p.length + q.length + 2 ≤ 2 * s) :
    IsWeb (layerUdotComplex hΦ ((p, cap x, q) : LinkLayer n)).1 0
      (((q.zipIdx p.length).reverse.flatMap fun z => [.merge (z.2 + 1), .split z.2 z.1.label]) ++
        [.merge p.length]) 0 := by
  have hw : stageWeight s (p ++ [x.reverse, x] ++ q) + QuantumGroup.Udot.wtDiv (glRoot (2 * s))
      (nodeWord (2 * s) (capWord s p x q)) = stageWeight s (p ++ [] ++ q) := by
    simpa using stageWeight_cap p x q he hs
  obtain ⟨hl, ⟨e⟩⟩ := nonempty_cap_iso hΦ p x q he hs rfl hw
  obtain ⟨⟨i⟩, hz⟩ := image_word hΦ _ _ _ hw
  exact ⟨⟨hl, ⟨i ≪≫ e⟩⟩, hz⟩

/-- **The circle** of any colour `a`: a cup followed by a cap is the closed web in which a label `n`
splits into `a` and `n - a` and merges again, not shifted, in degree `0`. -/
theorem ladderComplex_circle (hΦ : IsFoamation n Φ) (x : Strand n) (hs : 1 ≤ s)
    (h : IsTanglePath [] [(([], cup x, []) : LinkLayer n), ([], cap x.reverse, [])] []) :
    IsWeb (ladderComplex hΦ _ h).1 0 [.merge 0, .split 0 x.label] 0 :=
  (layerUdotComplex_cup_web hΦ [] x [] (by simp) (by simp; omega)).hcomp
    ((layerUdotComplex_cap_web hΦ [] x.reverse [] (by simp) (by simp; omega)).cast
      (congrArg (fun u => Φ.obj (glWeight k (stageWeight s u))) h.2.1.symm)).rightUnit

end Webs

section Crossings

open KacMoody PresentedBicategory FurtherTheory.Foamation

/-- At a fitting stage the crossing of two forward strands has the image of the shifted Rickard
complex at its node, inverse when the first strand is in front. -/
theorem layerUdotComplex_forward {K : Type} [Field K] {n s : ℕ}
    {Φ : Pseudofunctor (CategorifiedGl K (2 * s)) (NFoam K n)} (hΦ : IsFoamation n Φ)
    (p : List (Strand n)) (x y : Strand n) (over : Bool) (q : List (Strand n))
    (hx : x.forward = true) (hy : y.forward = true) (hp : p.length < 2 * s - 1) :
    let lam := stageWeight s (p ++ [x, y] ++ q)
    haveI := completedFunctor_additive Φ hΦ.additive lam (glReflect ⟨p.length, hp⟩ lam)
    HEq (layerUdotComplex hΦ ((p, cross x y over, q) : LinkLayer n)).1
      (((completedFunctor Φ lam (glReflect ⟨p.length, hp⟩ lam)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (shiftedRickard ⟨p.length, hp⟩ lam over)) := by
  intro lam
  have key : ∀ (lam' mu' : Fin (2 * s) → ℤ), lam' = lam → glReflect ⟨p.length, hp⟩ lam = mu' →
      haveI := completedFunctor_additive Φ hΦ.additive lam' mu'
      haveI := completedFunctor_additive Φ hΦ.additive lam (glReflect ⟨p.length, hp⟩ lam)
      HEq (((completedFunctor Φ lam' mu').mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (glCrossingComplex x y over ⟨p.length, hp⟩ lam' mu'))
        (((completedFunctor Φ lam (glReflect ⟨p.length, hp⟩ lam)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (shiftedRickard ⟨p.length, hp⟩ lam over)) := by
    rintro _ _ rfl rfl
    rw [glCrossingComplex, dif_pos rfl, shiftedRickard]
    cases over <;> simp [lam, stageWeight, stageObject, crossingShift, strandCrossingSign,
      leftUpright, rightUpright, Strand.label, hx, hy, List.getD]
  refine HEq.trans (heq_of_eq ?_) (key _ _ ?_ (stageWeight_cross p x y q hp))
  · have := completedFunctor_additive Φ hΦ.additive
      (stageWeight s (Diagram.Layered.Layer.dom Strand.reverse PEmpty.elim
        ((p, cross x y over, q) : LinkLayer n)))
      (stageWeight s (Diagram.Layered.Layer.cod Strand.reverse PEmpty.elim
        ((p, cross x y over, q) : LinkLayer n)))
    refine (congrArg Subtype.val (if_pos (by rw [hx, hy]; rfl))).trans ?_
    change ((completedFunctor Φ _ _).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (glLayerComplex s (p, cross x y over, q)) = _
    exact congrArg _ (dif_pos hp)
  · rfl

variable {K : Type} [CommRing K]

/-- The node of `gl_2`. -/
abbrev node : Fin (2 * 1 - 1) := 0

/-- The weight of two forward strands of colour `1`. -/
abbrev oneOne : Fin (2 * 1) → ℤ := stageWeight 1 [one, one]

theorem positive_diagram
    (f₀ : wordAct (act (glRoot (2 * 1))) [] oneOne = glReflect node oneOne)
    (f₁ : wordAct (act (glRoot (2 * 1))) [(-1, node), (1, node)] oneOne =
      glReflect node oneOne) :
    ((rickardShifted (k := K) node oneOne false (crossingShift one one false)).d (-1) 0).f =
      -sourceGenerator K (Gen.unit node oneOne) _ f₀ f₁ 1 0 := by
  let γ : GlCell K (2 * 1) := sourceDiagram K (Gen.unit node oneOne)
  have hγ : γ = cupDiagram K (glRoot (2 * 1)) oneOne (-1) node 0 0 := one_smul _ _
  have hc : γ ∈ glCells K oneOne [] [(-1, node), (1, node)] :=
    hγ ▸ cupDiagram_mem_cells (k := K) (α := glRoot (2 * 1)) oneOne (-1) node 0 0
  have hd : γ ∈ PreCell.homogeneousPart K (glDegree (2 * 1)) ((1 : ℤ) - 0) :=
    hγ ▸ cupDiagram_mem_homogeneousPart (h := (QuantumGroup.ReductiveDatum.gl (2 * 1)).coroot)
      (QuantumGroup.glCartan (2 * 1))
      (fun i j => (QuantumGroup.ReductiveDatum.gl (2 * 1)).coroot_root i j) oneOne (-1) node 0 0
      (by decide)
  have key : ((glShift (k := K) oneOne (glReflect node oneOne) 1).map
        ((glRickard node oneOne false).d 0 1)).f =
      glMatrix γ (glWord K [] _ _ f₀ 1) (glWord K [(-1, node), (1, node)] _ _ f₁ 0) := by
    refine Mat_.hom_ext _ _ fun p q => Subtype.ext ?_
    refine Eq.trans (RickardComplexSanity.rickardComplex_d K (glRoot (2 * 1))
      (QuantumGroup.ReductiveDatum.gl (2 * 1)).coroot (glQ K (2 * 1)) (glBubble K (2 * 1))
      (QuantumGroup.glCartan (2 * 1)) _ _ _ node oneOne 0 ⟨⟩ ⟨⟩) ?_
    refine Eq.trans ?_ (glMatrix_glWord_apply (s := 1) (s' := 0) f₀ f₁ hc hd p q).symm
    unfold blocksCup
    have h0 : (QuantumGroup.ReductiveDatum.gl (2 * 1)).coroot node oneOne = 0 := by decide
    refine (divIdem_comp_cell_comp_divIdem (D := fun _ => _) _ _ ?_ ?_).trans (cell_congr ?_)
    · simp only [h0]
      simpa [sandwichFamily, rickardSign, twoBlock, seqIdem, blockIdem, KacMoody.longCross,
        stairDots, cupScale, plainWord, hγ] using hc
    · simp only [h0]
      simp [sandwichFamily, rickardSign, twoBlock, seqIdem, blockIdem, KacMoody.longCross,
        stairDots, cupScale, hγ]
  have hs : (rickardShifted (k := K) node oneOne false (crossingShift one one false)).d (-1) 0 =
      (1 : ℤ).negOnePow • ((glShift (k := K) oneOne (glReflect node oneOne) 1).map
        ((glRickard node oneOne false).d 0 1) :) := rfl
  refine (congrArg Idempotents.Karoubi.Hom.f hs).trans ?_
  simp
  exact congrArg Neg.neg key

theorem negative_diagram
    (f₀ : wordAct (act (glRoot (2 * 1))) [] oneOne = glReflect node oneOne)
    (f₁ : wordAct (act (glRoot (2 * 1))) [(-1, node), (1, node)] oneOne =
      glReflect node oneOne) :
    ((rickardShifted (k := K) node oneOne true (crossingShift one one true)).d 0 1).f =
      -sourceGenerator K (Gen.lcounit node oneOne) _ f₁ f₀ 0 (-1) := by
  let γ : GlCell K (2 * 1) := sourceDiagram K (Gen.lcounit node oneOne)
  have hγ : γ = (glBubble K (2 * 1) oneOne node : K) •
      capDiagram K (glRoot (2 * 1)) oneOne (-1) node 0 0 := by
    simp [γ, sourceDiagram, sourceScalar, Gen.lcounit, Gen.extra, capDiagram, signedLong,
      KacMoody.longCross, stairDots, capGen, gen]
  have hc : γ ∈ glCells K oneOne [(-1, node), (1, node)] [] :=
    hγ ▸ Submodule.smul_mem _ _
      (capDiagram_mem_cells (k := K) (α := glRoot (2 * 1)) oneOne (-1) node 0 0)
  have hd : γ ∈ PreCell.homogeneousPart K (glDegree (2 * 1)) ((0 : ℤ) - -1) :=
    hγ ▸ Submodule.smul_mem _ _ (capDiagram_mem_homogeneousPart
      (h := (QuantumGroup.ReductiveDatum.gl (2 * 1)).coroot)
      (QuantumGroup.glCartan (2 * 1))
      (fun i j => (QuantumGroup.ReductiveDatum.gl (2 * 1)).coroot_root i j) oneOne (-1) node 0 0
      (by decide))
  have key : ((glShift (k := K) oneOne (glReflect node oneOne) (-1)).map
        ((glRickard node oneOne true).d (-1) 0)).f =
      glMatrix γ (glWord K [(-1, node), (1, node)] _ _ f₁ 0) (glWord K [] _ _ f₀ (-1)) := by
    refine Mat_.hom_ext _ _ fun p q => Subtype.ext ?_
    refine Eq.trans (RickardComplexSanity.rickardComplexInv_d K (glRoot (2 * 1))
      (QuantumGroup.ReductiveDatum.gl (2 * 1)).coroot (glQ K (2 * 1)) (glBubble K (2 * 1))
      (QuantumGroup.glCartan (2 * 1)) _ _ _ node oneOne ⟨⟩ ⟨⟩) ?_
    refine Eq.trans ?_ (glMatrix_glWord_apply (s := 0) (s' := -1) f₁ f₀ hc hd p q).symm
    unfold blocksCap
    have h0 : (QuantumGroup.ReductiveDatum.gl (2 * 1)).coroot node oneOne = 0 := by decide
    refine (divIdem_comp_cell_comp_divIdem (D := fun _ => _) _ _ ?_ ?_).trans (cell_congr ?_)
    · simp only [h0]
      simpa [sandwichFamily, rickardInvSign, twoBlock, seqIdem, blockIdem, KacMoody.longCross,
        stairDots, capScale, plainWord, hγ] using hc
    · simp only [h0]
      simp [sandwichFamily, rickardInvSign, twoBlock, seqIdem, blockIdem, KacMoody.longCross,
        stairDots, capScale, hγ]
  have hs : (rickardShifted (k := K) node oneOne true (crossingShift one one true)).d 0 1 =
      (-1 : ℤ).negOnePow • ((glShift (k := K) oneOne (glReflect node oneOne) (-1)).map
        ((glRickard node oneOne true).d (-1) 0) :) := rfl
  refine (congrArg Idempotents.Karoubi.Hom.f hs).trans ?_
  simp
  exact congrArg Neg.neg key

/-- An image of an identity is isomorphic to what its object is isomorphic to, by that map. -/
def karoubiIso {C : Type*} [Category C] (P : Idempotents.Karoubi C) (hp : P.p = 𝟙 P.X) {W : C}
    (e : P.X ≅ W) : P ≅ (Idempotents.toKaroubi C).obj W where
  hom := ⟨e.hom, by simp [hp]⟩
  inv := ⟨e.inv, by simp [hp]⟩
  hom_inv_id := Idempotents.Karoubi.hom_ext _ _ (by simp [hp])
  inv_hom_id := Idempotents.Karoubi.hom_ext _ _ (by simp)

/-- The terms of the crossings of two strands of colour `1` have no idempotent cut. -/
theorem rickardShifted_p (mu : Fin (2 * 1) → ℤ) (h : glReflect node oneOne = mu) (over : Bool)
    (w : List (Letter (Fin (2 * 1 - 1)))) (hw : wordAct (act (glRoot (2 * 1))) w oneOne = mu)
    (t d : ℤ) (hd : (bif over then (d = 0 ∧ w = [(-1, node), (1, node)] ∧ t = 0) ∨
        (d = 1 ∧ w = [] ∧ t = -1)
      else (d = -1 ∧ w = [] ∧ t = 1) ∨ (d = 0 ∧ w = [(-1, node), (1, node)] ∧ t = 0))) :
    ((rickardShifted (k := K) node oneOne over (crossingShift one one over)).X d).p = 𝟙 _ := by
  subst h
  have h0 : ((QuantumGroup.ReductiveDatum.gl (2 * 1)).coroot node) oneOne = 0 := by decide
  cases over <;> rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    refine Eq.trans ?_ (glMatrix_one (k := K) hw)
    refine Mat_.hom_ext _ _ fun p q => Subtype.ext (Eq.trans ?_
      (glMatrix_glWord_apply hw hw (one_mem_cells _ _)
        (by rw [sub_self]; exact one_mem_homogeneousPart) p q).symm)
    exact cell_congr (by simp [twoBlock, seqIdem, blockIdem, KacMoody.longCross,
      stairDots, plainWord, h0])

/-- The image of the complex of a crossing of two forward strands of colour `1` before the two
strands are put in a diagram. -/
abbrev crossingImage {Φ : Pseudofunctor (CategorifiedGl K (2 * 1)) (NFoam K 2)}
    (hΦ : IsFoamation 2 Φ) (over : Bool) (mu : Fin (2 * 1) → ℤ) :
    CochainComplex (completedObj Φ oneOne ⟶ completedObj Φ mu) ℤ :=
  haveI := completedFunctor_additive Φ hΦ.additive oneOne mu
  ((completedFunctor Φ oneOne mu).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (glCrossingComplex one one over node oneOne mu)

/-- If the differential between two uncut words is minus a generator then, through a foamation,
it is minus the image of the generator between their webs. -/
theorem exists_image_generator {Φ : Pseudofunctor (CategorifiedGl K (2 * 1)) (NFoam K 2)}
    (hΦ : IsFoamation 2 Φ)
    (g : Gen (Fin (2 * 1 - 1)) (Fin (2 * 1) → ℤ) (LeftGen (Fin (2 * 1 - 1)) (Fin (2 * 1) → ℤ)))
    (mu : Fin (2 * 1) → ℤ)
    (hd : wordAct (act (glRoot (2 * 1))) (g.dom leftDom) (g.reg leftReg) = mu)
    (hc : wordAct (act (glRoot (2 * 1))) (g.cod leftCod) (g.reg leftReg) = mu) (s t : ℤ)
    {P Q : GlCompletedHom (k := K) (g.reg leftReg) mu} (η : P ⟶ Q)
    (hPX : P.X = glWord K _ _ mu hd s) (hQX : Q.X = glWord K _ _ mu hc t)
    (hP : P.p = 𝟙 P.X) (hQ : Q.p = 𝟙 Q.X)
    (hη : HEq η.f (-sourceGenerator K g mu hd hc s t)) :
    let a := Φ.obj (glWeight K (g.reg leftReg))
    let b := Φ.obj (glWeight K mu)
    ∃ (e₀ : (completedFunctor Φ (g.reg leftReg) mu).obj P ≅
        (Idempotents.toKaroubi (a ⟶ b)).obj
          (webSum a b (rungWord 2 (g.dom leftDom) (g.reg leftReg)) s))
      (e₁ : (completedFunctor Φ (g.reg leftReg) mu).obj Q ≅
        (Idempotents.toKaroubi (a ⟶ b)).obj
          (webSum a b (rungWord 2 (g.cod leftCod) (g.reg leftReg)) t)),
      (e₀.inv ≫ (completedFunctor Φ (g.reg leftReg) mu).map η ≫ e₁.hom).f =
        -sourceImage a b g s t := by
  intro a b
  obtain ⟨X, p, hp⟩ := P
  obtain ⟨Y, q, hq⟩ := Q
  subst hPX hQX
  obtain ⟨ι, -, -, hι⟩ := hΦ.images
  have := hΦ.additive (glWeight K (g.reg leftReg)) (glWeight K mu)
  refine ⟨karoubiIso _ ((congrArg Φ.map₂ hP).trans (Φ.map₂_id _)) (ι _ _ _ hd s),
    karoubiIso _ ((congrArg Φ.map₂ hQ).trans (Φ.map₂_id _)) (ι _ _ _ hc t), ?_⟩
  refine Eq.trans (congrArg (fun η => (ι _ _ _ hd s).inv ≫ (Φ.mapFunctor _ _).map η ≫
    (ι _ _ _ hc t).hom) (eq_of_heq hη)) ?_
  simp only [Functor.map_neg]
  refine ((congrArg (_ ≫ ·) (Preadditive.neg_comp _ _)).trans (Preadditive.comp_neg _ _)).trans ?_
  exact congrArg Neg.neg (hι g mu hd hc s t)

/-- The image of the positive crossing: `q⁻¹` times the two strands, the web `F E`, and between
them minus the foam of the unit. -/
theorem positive_image {Φ : Pseudofunctor (CategorifiedGl K (2 * 1)) (NFoam K 2)}
    (hΦ : IsFoamation 2 Φ) (mu : Fin (2 * 1) → ℤ) (h : glReflect node oneOne = mu) :
    let a := Φ.obj (glWeight K oneOne)
    let b := Φ.obj (glWeight K mu)
    ∃ (e₀ : (crossingImage hΦ false mu).X (-1) ≅
        (Idempotents.toKaroubi (a ⟶ b)).obj (webSum a b [] 1))
      (e₁ : (crossingImage hΦ false mu).X 0 ≅ (Idempotents.toKaroubi (a ⟶ b)).obj
        (webSum a b (rungWord 2 [(-1, node), (1, node)] oneOne) 0)),
      (e₀.inv ≫ (crossingImage hΦ false mu).d (-1) 0 ≫ e₁.hom).f =
        -sourceImage a b (Gen.unit node oneOne) 1 0 := by
  subst h
  intro a b
  have f₀ : wordAct (act (glRoot (2 * 1))) [] oneOne = glReflect node oneOne := by decide
  have f₁ : wordAct (act (glRoot (2 * 1))) [(-1, node), (1, node)] oneOne =
      glReflect node oneOne := by decide
  have hg : glCrossingComplex (k := K) one one false node oneOne (glReflect node oneOne) =
      rickardShifted node oneOne false (crossingShift one one false) := dif_pos rfl
  have := completedFunctor_additive Φ hΦ.additive oneOne (glReflect node oneOne)
  unfold crossingImage
  rw [hg]
  exact exists_image_generator hΦ (Gen.unit node oneOne) _ f₀ f₁ 1 0
    ((rickardShifted (k := K) node oneOne false (crossingShift one one false)).d (-1) 0) rfl rfl
    (rickardShifted_p (K := K) _ rfl false [] f₀ 1 (-1) (.inl ⟨rfl, rfl, rfl⟩))
    (rickardShifted_p (K := K) _ rfl false _ f₁ 0 0 (.inr ⟨rfl, rfl, rfl⟩))
    (heq_of_eq (positive_diagram (K := K) f₀ f₁))

/-- The image of the negative crossing: the web `F E`, `q` times the two strands, and between
them minus the foam of the counit. -/
theorem negative_image {Φ : Pseudofunctor (CategorifiedGl K (2 * 1)) (NFoam K 2)}
    (hΦ : IsFoamation 2 Φ) (mu : Fin (2 * 1) → ℤ) (h : glReflect node oneOne = mu) :
    let a := Φ.obj (glWeight K oneOne)
    let b := Φ.obj (glWeight K mu)
    ∃ (e₀ : (crossingImage hΦ true mu).X 0 ≅ (Idempotents.toKaroubi (a ⟶ b)).obj
        (webSum a b (rungWord 2 [(-1, node), (1, node)] oneOne) 0))
      (e₁ : (crossingImage hΦ true mu).X 1 ≅
        (Idempotents.toKaroubi (a ⟶ b)).obj (webSum a b [] (-1))),
      (e₀.inv ≫ (crossingImage hΦ true mu).d 0 1 ≫ e₁.hom).f =
        -sourceImage a b (Gen.lcounit node oneOne) 0 (-1) := by
  subst h
  intro a b
  have f₀ : wordAct (act (glRoot (2 * 1))) [] oneOne = glReflect node oneOne := by decide
  have f₁ : wordAct (act (glRoot (2 * 1))) [(-1, node), (1, node)] oneOne =
      glReflect node oneOne := by decide
  have hg : glCrossingComplex (k := K) one one true node oneOne (glReflect node oneOne) =
      rickardShifted node oneOne true (crossingShift one one true) := dif_pos rfl
  have := completedFunctor_additive Φ hΦ.additive oneOne (glReflect node oneOne)
  unfold crossingImage
  rw [hg]
  exact exists_image_generator hΦ (Gen.lcounit node oneOne) _ f₁ f₀ 0 (-1)
    ((rickardShifted (k := K) node oneOne true (crossingShift one one true)).d 0 1) rfl rfl
    (rickardShifted_p (K := K) _ rfl true _ f₁ 0 0 (.inl ⟨rfl, rfl, rfl⟩))
    (rickardShifted_p (K := K) _ rfl true [] f₀ (-1) 1 (.inr ⟨rfl, rfl, rfl⟩))
    (heq_of_eq (negative_diagram (K := K) f₀ f₁))

/-- A tangle of one layer has the complex of its layer. -/
theorem nonempty_iso_oneLayer {s : ℕ} {n : ℕ}
    {Φ : Pseudofunctor (CategorifiedGl K (2 * s)) (NFoam K n)}
    (hΦ : IsFoamation n Φ) (l : LinkLayer n) :
    Nonempty ((ladderComplex hΦ [l]
        (⟨rfl, rfl⟩ : IsTanglePath (l.dom Strand.reverse PEmpty.elim) [l]
          (l.cod Strand.reverse PEmpty.elim))).1 ≅
      (layerUdotComplex hΦ l).1) :=
  ⟨hcompComplexRightUnitor (layerUdotComplex hΦ l)⟩

/-- The one-crossing tangle of two forward strands of colour `1` is a tangle diagram. -/
theorem crossingPath (over : Bool) :
    IsTanglePath [one, one] [([], cross one one over, [])] [one, one] :=
  ⟨rfl, rfl⟩

/-- The complex is the web `V` in the degree `i`, the web `W` in the degree `i + 1` and nothing
else, with the matrix `f` of foams between them. -/
def IsTwoTerm {n : ℕ} {a b : NFoam K n}
    (C : CochainComplex (LocalIdempotentCompletion.of a ⟶ LocalIdempotentCompletion.of b) ℤ)
    (i : ℤ) {V W : a ⟶ b} (f : V ⟶ W) : Prop :=
  (∀ j : ℤ, j < i ∨ i + 1 < j → Limits.IsZero (C.X j)) ∧
    ∃ (e₀ : C.X i ≅ (Idempotents.toKaroubi (a ⟶ b)).obj V)
      (e₁ : C.X (i + 1) ≅ (Idempotents.toKaroubi (a ⟶ b)).obj W),
      (e₀.inv ≫ C.d i (i + 1) ≫ e₁.hom).f = f

/-- An isomorphic complex has the same two terms. -/
theorem IsTwoTerm.of_iso {n : ℕ} {a b : NFoam K n}
    {C D : CochainComplex (LocalIdempotentCompletion.of a ⟶ LocalIdempotentCompletion.of b) ℤ}
    (e : D ≅ C) {i : ℤ} {V W : a ⟶ b} {f : V ⟶ W} (h : IsTwoTerm C i f) : IsTwoTerm D i f := by
  obtain ⟨hz, e₀, e₁, rfl⟩ := h
  let v (j : ℤ) : D.X j ≅ C.X j := (HomologicalComplex.eval _ _ j).mapIso e
  refine ⟨fun j hj => (hz j hj).of_iso (v j), v i ≪≫ e₀, v (i + 1) ≪≫ e₁, ?_⟩
  have hv : (v i).inv ≫ D.d i (i + 1) ≫ (v (i + 1)).hom = C.d i (i + 1) :=
    (congrArg ((v i).inv ≫ ·) (e.hom.comm i (i + 1)).symm).trans ((v i).inv_hom_id_assoc _)
  refine congrArg Idempotents.Karoubi.Hom.f (Eq.trans (Category.assoc _ _ _)
    (congrArg (e₀.inv ≫ ·) ?_))
  exact ((congrArg (· ≫ e₁.hom) hv.symm).trans ((Category.assoc _ _ _).trans
    (congrArg ((v i).inv ≫ ·) (Category.assoc _ _ _)))).symm

variable {Φ : Pseudofunctor (CategorifiedGl K (2 * 1)) (NFoam K 2)}

/-- **The source's positive crossing** of two left-directed strands of colour `1` for `sl_2`: the
two strands with the shift `1` of `q⁻¹` in degree `-1`, the merge followed by the split in degree
`0`, and between them, up to the sign of the homological shift, the foam that zips the strands. -/
theorem ladderComplex_positive_crossing (hΦ : IsFoamation 2 Φ) :
    IsTwoTerm (ladderComplex hΦ _ (crossingPath false)).1 (-1)
      (-foamMatrix (cupFEFoam K [] 1 0 []) (webSum _ _ [] 1)
        (webSum _ _ [.split 0 1, .merge 0] 0)) := by
  have h : glReflect node oneOne = oneOne := by decide
  have hr : rungWord 2 [(-1, node), (1, node)] oneOne = [.split 0 1, .merge 0] := by decide +kernel
  obtain ⟨u⟩ := nonempty_iso_oneLayer hΦ (([], cross one one false, []) : LinkLayer 2)
  obtain ⟨e₀, e₁, he⟩ := positive_image hΦ oneOne h
  have hf : sourceImage (Φ.obj (glWeight K oneOne)) (Φ.obj (glWeight K oneOne))
      (Gen.unit node oneOne) 1 0 = foamMatrix (cupFEFoam K [] 1 0 []) _ _ := by
    show foamMatrix _ _ _ = _
    congr 1
    simp [sourceFoam, Gen.unit, node, oneOne, labels, stageWeight, stageObject, one,
      Strand.label, rightUpright, leftUpright]
  have key : ∀ w, rungWord 2 [(-1, node), (1, node)] oneOne = w →
      IsTwoTerm (crossingImage hΦ false oneOne) (-1)
        (-foamMatrix (cupFEFoam K [] 1 0 []) (webSum _ _ [] 1) (webSum _ _ w 0)) := by
    rintro _ rfl
    exact ⟨fun i hi => glCrossing_degrees hΦ false node oneOne oneOne rfl h (by simpa using hi),
      e₀, e₁, he.trans (congrArg Neg.neg hf)⟩
  exact (key _ hr).of_iso u

/-- **The source's negative crossing**: the merge followed by the split in degree `0`, the two
strands with the shift `-1` of `q` in degree `1`, and between them, up to sign, the foam that unzips
the strands. -/
theorem ladderComplex_negative_crossing (hΦ : IsFoamation 2 Φ) :
    IsTwoTerm (ladderComplex hΦ _ (crossingPath true)).1 0
      (-foamMatrix (capFEFoam K [] 1 0 []) (webSum _ _ [.split 0 1, .merge 0] 0)
        (webSum _ _ [] (-1))) := by
  have h : glReflect node oneOne = oneOne := by decide
  have hr : rungWord 2 [(-1, node), (1, node)] oneOne = [.split 0 1, .merge 0] := by decide +kernel
  obtain ⟨u⟩ := nonempty_iso_oneLayer hΦ (([], cross one one true, []) : LinkLayer 2)
  obtain ⟨e₀, e₁, he⟩ := negative_image hΦ oneOne h
  have hf : sourceImage (Φ.obj (glWeight K oneOne)) (Φ.obj (glWeight K oneOne))
      (Gen.lcounit node oneOne) 0 (-1) = foamMatrix (capFEFoam K [] 1 0 []) _ _ := by
    show foamMatrix _ _ _ = _
    congr 1
  have key : ∀ w, rungWord 2 [(-1, node), (1, node)] oneOne = w →
      IsTwoTerm (crossingImage hΦ true oneOne) 0
        (-foamMatrix (capFEFoam K [] 1 0 []) (webSum _ _ w 0) (webSum _ _ [] (-1))) := by
    rintro _ rfl
    exact ⟨fun i hi => glCrossing_degrees hΦ true node oneOne oneOne rfl h (by simpa using hi),
      e₀, e₁, he.trans (congrArg Neg.neg hf)⟩
  exact (key _ hr).of_iso u

/-- The layers of these crossings have the same complexes. -/
theorem layerUdotComplex_crossings (hΦ : IsFoamation 2 Φ) :
    IsTwoTerm (layerUdotComplex hΦ (([], cross one one false, []) : LinkLayer 2)).1 (-1)
        (-foamMatrix (cupFEFoam K [] 1 0 []) (webSum _ _ [] 1)
          (webSum _ _ [.split 0 1, .merge 0] 0)) ∧
      IsTwoTerm (layerUdotComplex hΦ (([], cross one one true, []) : LinkLayer 2)).1 0
        (-foamMatrix (capFEFoam K [] 1 0 []) (webSum _ _ [.split 0 1, .merge 0] 0)
          (webSum _ _ [] (-1))) := by
  obtain ⟨e⟩ := nonempty_iso_oneLayer hΦ (([], cross one one false, []) : LinkLayer 2)
  obtain ⟨e'⟩ := nonempty_iso_oneLayer hΦ (([], cross one one true, []) : LinkLayer 2)
  exact ⟨(ladderComplex_positive_crossing hΦ).of_iso e.symm,
    (ladderComplex_negative_crossing hΦ).of_iso e'.symm⟩

/-- A tangle with open ends: the positive crossing alone starts, as a diagram from two strands
to two strands, with the two parallel strands shifted by `1` in degree `-1`. -/
theorem ladderComplex_crossing_tangle (hΦ : IsFoamation 2 Φ)
    (h : IsTanglePath [one, one] [([], cross one one false, [])] [one, one]) :
    let a := Φ.obj (glWeight K (stageWeight 1 [one, one]))
    Nonempty ((ladderComplex hΦ _ h).1.X (-1) ≅
      (Idempotents.toKaroubi (a ⟶ a)).obj (webSum a a [] 1)) :=
  let ⟨_, e, _⟩ := ladderComplex_positive_crossing hΦ
  ⟨e⟩

section Differential

open Limits PresentedBicategory KacMoody SymModel Diagram.Layered.Piece

variable {K : Type} [Field K] {n m : ℕ} {Φ : Pseudofunctor (CategorifiedGl K m) (NFoam K n)}
  {lam mu nu tau : Fin m → ℤ} {u v x y : List (Letter (Fin (m - 1)))} {γ : GlCell K m}

/-- A diagram whose image vanishes between the images of two words has, with the words written
at its sides, a foam that the colouring model does not see. -/
theorem modelOp_eq_zero_of_whiskered (hΦ : IsFoamation n Φ) {z : Fin n → K}
    (hz : Function.Injective z) (hv : wordAct (act (glRoot m)) v lam = mu)
    (hx : wordAct (act (glRoot m)) x mu = nu) (hy : wordAct (act (glRoot m)) y mu = nu)
    (hu : wordAct (act (glRoot m)) u nu = tau) {s s' : ℤ} (hγ : γ ∈ glCells K mu x y)
    (hd : γ ∈ PreCell.homogeneousPart K (glDegree m) (s - s'))
    (hbd : WordBounded n (u ++ x ++ v) lam) (hbd' : WordBounded n (u ++ y ++ v) lam)
    (h : Φ.map (glWord K v lam mu hv 0) ◁
      (Φ.map₂ (glMatrix γ (glWord K x mu nu hx s) (glWord K y mu nu hy s')) ▷
        Φ.map (glWord K u nu tau hu 0)) = 0)
    {t : List (List (Finset (Fin n)))}
    (ht : t ∈ disjointStates (weightLabels n lam) (rungWord n (u ++ x ++ v) lam)) :
    modelOp z (diagramFoam n K lam (whisk K u v γ)) (Finsupp.single t 1) = 0 := by
  obtain ⟨ι, hι⟩ := hΦ.exists_isCoherent
  have hR := glMatrix_one_comp_whiskerRight (s := s) (s' := s') (t := 0) hx hy hu hγ hd
  have hL := glMatrix_one_comp_whiskerLeft (t := s + 0) (t' := s' + 0) (s := 0)
    (wordAct_append_of_eq hx hu) (wordAct_append_of_eq hy hu) hv
    (γ := whisk K u [] γ) (whisk_left_mem_cells u hγ) (by
      rw [show s + 0 - (s' + 0) = s - s' by ring]
      exact whisk_mem_homogeneousPart _ _ hd)
  obtain ⟨C, hC⟩ := (⟨_, rfl⟩ : ∃ C, C = Φ.map₂ (glWord K v lam mu hv 0 ◁
    (glMatrix γ (glWord K x mu nu hx s) (glWord K y mu nu hy s') ▷ glWord K u nu tau hu 0)))
  have hC0 : C = 0 := by
    rw [hC, Φ.map₂_whisker_left, Φ.map₂_whisker_right]
    simp only [whiskerLeft_comp, h, zero_comp, comp_zero]
  have := exists_inv_glMatrix_one (k := K) hx hu s 0
  have := exists_inv_glMatrix_one (k := K) hy hu s' 0
  have := exists_inv_glMatrix_one (k := K) hv (wordAct_append_of_eq hy hu) 0 (s' + 0)
  have hR' := (IsIso.eq_comp_inv _).2 hR.symm
  have e := congrArg Φ.map₂ hL
  rw [hR'] at e
  simp only [whiskerLeft_comp, Φ.map₂_comp, ← hC, hC0, zero_comp, comp_zero] at e
  replace e := (cancel_mono _).1 (e.symm.trans zero_comp.symm)
  have hw : whisk K [] v (whisk K u [] γ) = whisk K u v γ := by simp [whisk_whisk]
  rw [hw] at e
  obtain ⟨-, hρd, hi⟩ := isImage_diagramFoam hι
    (wordAct_append_of_eq hv (wordAct_append_of_eq hx hu))
    (wordAct_append_of_eq hv (wordAct_append_of_eq hy hu))
    (hw ▸ whisk_right_mem_cells v hv (whisk_left_mem_cells u hγ))
    (hw ▸ whisk_mem_homogeneousPart _ _ (whisk_mem_homogeneousPart _ _
      (by rwa [show 0 + (s + 0) - (0 + (s' + 0)) = s - s' by ring])))
  rw [e, zero_comp, comp_zero] at hi
  have hlead : ∀ w, WordBounded n w lam → wordAct (act (glRoot m)) w lam = tau →
      LeadsTo (Φ.obj (glWeight K lam)) (Φ.obj (glWeight K tau)) (rungWord n w lam) :=
    fun w hw hwt => by
      refine ⟨?_, ?_⟩ <;> rw [hι.eraseObject_obj, ← hwt]
      · rw [hι.eraseObject_obj, wordAct_rungWord_of_bounded hw]
      · rw [weightLabels, if_pos hw.target]
        simp
  have h₁ := hlead _ hbd (wordAct_append_of_eq hv (wordAct_append_of_eq hx hu))
  have h₂ := hlead _ hbd' (wordAct_append_of_eq hv (wordAct_append_of_eq hy hu))
  rw [webSum_of_leadsTo _ h₁, webSum_of_leadsTo _ h₂] at hi
  have h0 := congrArg Subtype.val (congrFun (congrFun hi.symm PUnit.unit) PUnit.unit)
  rw [foamMatrix_oneSum_apply hρd] at h0
  have hm := diagramFoam_mem (n := n)
    (show whisk K u v γ ∈ glCells K lam (u ++ x ++ v) (u ++ y ++ v) from
      hw ▸ whisk_right_mem_cells v hv (whisk_left_mem_cells u hγ))
  have hm' : diagramFoam n K lam (whisk K u v γ) ∈ FoamTwoCategory.cellsBetween
      (FoamTwoCategory.web (rungWord n (u ++ x ++ v) lam) h₁.1)
      (FoamTwoCategory.web (rungWord n (u ++ y ++ v) lam) h₂.1) := by
    have hm' := (hι.eraseObject_obj (lam := lam)).symm ▸ hm
    simpa only [FoamTwoCategory.cellsBetween, FoamTwoCategory.word_web] using hm'
  have hI := (FoamTwoCategory.foam_eq_foam_iff hm' (Submodule.zero_mem _)).1
    (h0.trans (FoamTwoCategory.foam_zero _ _).symm)
  simp only [FoamTwoCategory.word_web, sub_zero] at hI
  replace hI := (hι.eraseObject_obj (lam := lam)) ▸ hI
  exact modelOp_eq_zero_of_mem_ideal
    (ideal_le_of_rel_subset (foamRel_subset_invisibleRel hz) _ _ _ hI)
    (Finsupp.single_mem_supported K _ ht)

end Differential

section CharZero

variable {K : Type} [Field K] [CharZero K]

/-- The differential of the positive crossing is a foam that is not zero. -/
theorem ladderComplex_positive_d_ne_zero
    {Φ : Pseudofunctor (CategorifiedGl K (2 * 1)) (NFoam K 2)} (hΦ : IsFoamation 2 Φ) :
    ((ladderComplex hΦ _ (crossingPath false)).1).d (-1) 0 ≠ 0 := by
  intro hz
  have h : glReflect node oneOne = oneOne := by decide
  obtain ⟨u⟩ := nonempty_iso_oneLayer hΦ (([], cross one one false, []) : LinkLayer 2)
  obtain ⟨e₀, e₁, he⟩ := positive_image hΦ oneOne h
  have hd : (crossingImage hΦ false oneOne).d (-1) 0 = 0 := by
    exact (cancel_epi (u.hom.f (-1))).1 ((u.hom.comm (-1) 0).trans
      (((congrArg (· ≫ u.hom.f 0) hz).trans Limits.zero_comp).trans Limits.comp_zero.symm))
  have hI : sourceImage (Φ.obj (glWeight K oneOne)) (Φ.obj (glWeight K oneOne))
      (Gen.unit node oneOne) 1 0 = 0 :=
    neg_eq_zero.1 (he.symm.trans (congrArg Idempotents.Karoubi.Hom.f
      ((congrArg (e₀.inv ≫ · ≫ e₁.hom) hd).trans
        ((congrArg (e₀.inv ≫ ·) Limits.zero_comp).trans Limits.comp_zero))))
  obtain ⟨ι, -, -, hι⟩ := hΦ.images
  have f₀ : wordAct (act (glRoot (2 * 1))) [] oneOne = oneOne := by decide
  have f₁ : wordAct (act (glRoot (2 * 1))) [(-1, node), (1, node)] oneOne = oneOne := by decide
  have himg := (hι (Gen.unit node oneOne) oneOne f₀ f₁ 1 0).trans hI
  let A := ι [] oneOne oneOne f₀ 1
  let B := ι [(-1, node), (1, node)] oneOne oneOne f₁ 0
  have hs : sourceDiagram K (Gen.unit node oneOne) =
      FreeAlgebra.ι K ([], Gen.unit node oneOne, []) := one_smul _ _
  replace himg : A.inv ≫ Φ.map₂ (glMatrix (sourceDiagram K (Gen.unit node oneOne))
      (glWord K [] oneOne oneOne f₀ 1)
      (glWord K [(-1, node), (1, node)] oneOne oneOne f₁ 0)) ≫ B.hom = 0 := himg
  rw [hs] at himg
  have hmap : Φ.map₂ (glMatrix (FreeAlgebra.ι K ([], Gen.unit node oneOne, []))
      (glWord K [] oneOne oneOne f₀ 1) (glWord K [(-1, node), (1, node)] oneOne oneOne f₁ 0)) = 0 :=
    (cancel_mono B.hom).1 ((cancel_epi A.inv).1
      (himg.trans ((congrArg (A.inv ≫ ·) Limits.zero_comp).trans Limits.comp_zero).symm))
  have hzi : Function.Injective (fun j : Fin 2 => ((j : ℕ) : K)) := fun a b hab =>
    Fin.ext (Nat.cast_injective hab)
  have hb : WordBounded 2 ([] ++ [(-1, node), (1, node)] ++ []) oneOne := by
    simp only [WordBounded, Translation.Good, List.nil_append, List.append_nil, IsBounded]
    decide +kernel
  have hb₀ : WordBounded 2 ([] ++ [] ++ [] : List (Letter (Fin (2 * 1 - 1)))) oneOne := by
    simp only [WordBounded, Translation.Good, List.append_nil, IsBounded]
    decide +kernel
  obtain ⟨t, ht, hne⟩ := exists_modelOp_cupGen_ne_zero (k := K) (u := []) (v := []) hzi
    (by decide) (-1) node hb
  refine hne ?_
  have hγ : FreeAlgebra.ι K ([], Gen.unit node oneOne, []) ∈
      glCells K oneOne [] [(-1, node), (1, node)] :=
    cupDiagram_mem_cells (k := K) (α := glRoot (2 * 1)) oneOne (-1) node 0 0
  have hd₁ : FreeAlgebra.ι K ([], Gen.unit node oneOne, []) ∈
      PreCell.homogeneousPart K (glDegree (2 * 1)) ((1 : ℤ) - 0) :=
    cupDiagram_mem_homogeneousPart (h := (QuantumGroup.ReductiveDatum.gl (2 * 1)).coroot)
      (QuantumGroup.glCartan (2 * 1))
      (fun i j => (QuantumGroup.ReductiveDatum.gl (2 * 1)).coroot_root i j) oneOne (-1) node 0 0
      (by decide)
  have hg := modelOp_eq_zero_of_whiskered hΦ hzi (u := []) (v := []) (tau := oneOne) f₀ f₀ f₁ f₀
    hγ hd₁ hb₀ hb (by
      refine (congrArg (fun q => Φ.map (glWord K [] oneOne oneOne f₀ 0) ◁
        (q ▷ Φ.map (glWord K [] oneOne oneOne f₀ 0))) hmap).trans ?_
      simp only [zero_whiskerRight, whiskerLeft_zero]) ht
  rwa [whisk_nil] at hg

/-- The complex of a crossing keeps its differential: for two left-directed strands of colour `1` it
is not zero from degree `-1` to degree `0`, over a field of characteristic `0`. -/
theorem layerUdotComplex_d_ne_zero {K : Type} [Field K] [CharZero K]
    {Φ : Pseudofunctor (CategorifiedGl K (2 * 1)) (NFoam K 2)} (hΦ : IsFoamation 2 Φ) :
    (layerUdotComplex hΦ (([], cross one one false, []) : LinkLayer 2)).1.d (-1) 0 ≠ 0 := by
  intro h0
  obtain ⟨u⟩ := nonempty_iso_oneLayer hΦ
    (([], cross one one false, []) : LinkLayer 2)
  refine ladderComplex_positive_d_ne_zero hΦ ?_
  exact (cancel_mono (u.hom.f 0)).1 ((u.hom.comm (-1) 0).symm.trans
    (((congrArg (u.hom.f (-1) ≫ ·) h0).trans Limits.comp_zero).trans Limits.zero_comp.symm))

end CharZero

end Crossings

/-- A word of odd length is treated alike: at the stage `2` a cup after one strand of colour `1`
for `sl_2` leads between the weights of its two words, whose sums are `ns` plus that strand's
label. -/
theorem stageWeight_odd :
    stageWeight 2 [one] = ![1, 2, 2, 0] ∧ stageWeight 2 [one, one, one.reverse] = ![1, 1, 1, 2] ∧
      stageWeight 2 [one] +
          QuantumGroup.Udot.wtDiv (glRoot (2 * 2)) (nodeWord (2 * 2) (cupWord 2 [one] one [])) =
        stageWeight 2 [one, one, one.reverse] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl

section Extremal

open Idempotents HomologicalComplex PresentedBicategory KacMoody FurtherTheory.ThickWebs

/-- The rearrangements at a cup or a cap: where two labels `c`, `d` of which one is `0` or `n` are
transposed, the unshifted Rickard complex and its inverse go under a foamation to a complex
homotopy equivalent to the image of the one divided power `F^(c-d)` or `E^(d-c)` in degree `0`. -/
theorem rickard_image_transpose {k : Type} [Field k] {n m : ℕ}
    {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)} (hΦ : IsFoamation n Φ)
    (A B : List ℕ) (c d : ℕ) (i : Fin (m - 1)) (hi : A.length = i)
    (hlen : (A ++ c :: d :: B).length = m) (hle : ∀ e ∈ A ++ c :: d :: B, e ≤ n)
    (hext : c = 0 ∨ c = n ∨ d = 0 ∨ d = n) {lam : Fin m → ℤ}
    (hlam : labelsWeight m (A ++ c :: d :: B) = lam) (inverse : Bool)
    (hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) (nodeWord m [transposeLetter A.length c d]) =
      glReflect i lam) :
    haveI := completedFunctor_additive Φ hΦ.additive lam (glReflect i lam)
    Nonempty (HomotopyEquiv
      (((completedFunctor Φ lam (glReflect i lam)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (glRickard i lam inverse))
      (((completedFunctor Φ lam (glReflect i lam)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (glWordComplex (nodeWord m [transposeLetter A.length c d]) lam (glReflect i lam)))) := by
  have := completedFunctor_additive Φ hΦ.additive lam (glReflect i lam)
  have := hΦ.killedHomFunctor_additive lam (glReflect i lam)
  have : Limits.HasZeroObject (completedObj Φ lam ⟶ completedObj Φ (glReflect i lam)) :=
    Limits.hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨e⟩ := nonempty_killedRickard_transpose (k := k) (n := n) A B c d i hi hlen hle hext hlam
    rfl inverse hw
  obtain ⟨f⟩ := hΦ.nonempty_killedImage_singleComplex
    (killedDividedPower k n (nodeWord m [transposeLetter A.length c d]) lam (glReflect i lam) hw)
  refine ⟨HomotopyEquiv.trans ((hΦ.killedImageHomotopyEquiv e).trans (.ofIso f)) ?_⟩
  unfold glWordComplex
  rw [dif_pos hw]
  exact .ofIso ((singleMapHomologicalComplex (completedFunctor Φ lam (glReflect i lam))
    (ComplexShape.up ℤ) 0).app _).symm

variable {k : Type} [Field k] {n s : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- The image under `Φ_n` of the unshifted Rickard complex at the node `i`, or of its inverse. -/
def rickardImage (hΦ : IsFoamation n Φ) (i : Fin (2 * s - 1)) (lam : Fin (2 * s) → ℤ)
    (inverse : Bool) : CochainComplex (completedObj Φ lam ⟶ completedObj Φ (glReflect i lam)) ℤ :=
  haveI := completedFunctor_additive Φ hΦ.additive lam (glReflect i lam)
  ((completedFunctor Φ lam (glReflect i lam)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (glRickard i lam inverse)

/-- Where two labels are exchanged of which one is `0` or `n`, the unshifted Rickard complex and its
inverse are one web, that of the divided power that exchanges them. -/
theorem rickardImage_isWeb (hΦ : IsFoamation n Φ) (A B : List ℕ) (c d : ℕ)
    (i : Fin (2 * s - 1)) (hi : A.length = i) (hlen : (A ++ c :: d :: B).length = 2 * s)
    (hle : ∀ e ∈ A ++ c :: d :: B, e ≤ n) (hext : c = 0 ∨ c = n ∨ d = 0 ∨ d = n)
    {lam : Fin (2 * s) → ℤ} (hlam : labelsWeight (2 * s) (A ++ c :: d :: B) = lam)
    (inverse : Bool) {W : List WebStep}
    (hW : thickWord (nodeWord (2 * s) [transposeLetter A.length c d]) lam = W) :
    IsWebUpToHomotopy (rickardImage hΦ i lam inverse) 0 W 0 := by
  have hc : c ≤ n ∧ d ≤ n := ⟨hle c (by simp), hle d (by simp)⟩
  have hword : wordLabels n [transposeLetter A.length c d] (A ++ c :: d :: B) =
      some (A ++ d :: c :: B) := by
    rw [wordLabels_cons, wordLabels_nil, Option.bind_some,
      rungLabels_transposeLetter A B c d hc.1 hc.2]
  have hw : lam + QuantumGroup.Udot.wtDiv (glRoot (2 * s))
      (nodeWord (2 * s) [transposeLetter A.length c d]) = glReflect i lam := by
    rw [← hlam, glReflect_labelsWeight A B c d hi]
    exact (weight_of_wordLabels hlen hword).1.symm
  obtain ⟨hl, ⟨e⟩⟩ := leadsTo_and_nonempty_iso hΦ hlen hle hword hlam hw
  rw [hW] at hl e
  obtain ⟨⟨j⟩, hz⟩ := image_word hΦ _ _ _ hw
  exact ⟨_, rickard_image_transpose hΦ A B c d i hi hlen hle hext hlam inverse hw,
    ⟨hl, ⟨j ≪≫ e⟩⟩, hz⟩

/-- **The source's equivalences with canonical sequences**, `Φ_n(T^±1 1_[a,n])` and `Φ_n(T^±1
1_[n,a])`.  Where the last strand `z` of a word stands before the first label `n` of its sequence,
the unshifted Rickard complex and its inverse are one web in degree `0`, a merge and a split that
exchange the two labels.  The same holds for the way back.  These are the webs by which the label
`n` of a cup or a cap passes a strand. -/
theorem rickardImage_pass (hΦ : IsFoamation n Φ) (p : List (Strand n)) (z : Strand n)
    (he : Even (p.length + 1)) (hs : p.length + 3 ≤ 2 * s) (inverse : Bool) :
    let i : Fin (2 * s - 1) := ⟨p.length, by omega⟩
    let lam := stageWeight s (p ++ [z])
    IsWebUpToHomotopy (rickardImage hΦ i lam inverse) 0
        [.merge p.length, .split (p.length + 1) z.reverse.label] 0 ∧
      IsWebUpToHomotopy (rickardImage hΦ i (glReflect i lam) inverse) 0
        [.merge (p.length + 1), .split p.length z.label] 0 := by
  intro i lam
  have hn : 0 < n := by have := z.colour_lt; omega
  obtain ⟨j, hj⟩ : ∃ j, p.length + 1 + 2 * (j + 1) = 2 * s := by
    obtain ⟨t, ht⟩ := he
    exact ⟨s - t - 1, by omega⟩
  obtain ⟨B, hB⟩ : ∃ B, stageObject s (p ++ [z]) = p.map Strand.label ++ z.label :: n :: B :=
    ⟨List.replicate j n ++ List.replicate (j + 1) 0, by
      rw [stageObject_eq_of_length (t := j + 1) _ (by simp; omega)]
      simp [List.replicate_succ]⟩
  have hlam : labelsWeight (2 * s) (p.map Strand.label ++ z.label :: n :: B) = lam :=
    congrArg (labelsWeight (2 * s)) hB.symm
  have hlen : (p.map Strand.label ++ z.label :: n :: B).length = 2 * s :=
    hB ▸ length_stageObject (by simpa using he) (by simp; omega)
  have hle : ∀ e ∈ p.map Strand.label ++ z.label :: n :: B, e ≤ n :=
    hB ▸ fun c => le_of_mem_stageObject _
  have hp : (p.map Strand.label).length = i := by simp [i]
  have hmu : labelsWeight (2 * s) (p.map Strand.label ++ n :: z.label :: B) = glReflect i lam := by
    rw [← hlam, glReflect_labelsWeight _ _ _ _ hp]
  have h₁ := thickWord_transpose_left (m := 2 * s) hn (p.map some) z B
    (by simp [tokenLabel, Function.comp_def] at hlen ⊢; omega)
  have h₂ := thickWord_transpose_right (m := 2 * s) hn (p.map some) z B
    (by simp [tokenLabel, Function.comp_def] at hlen ⊢; omega)
  simp only [List.map_map, Function.comp_def, tokenLabel, List.length_map] at h₁ h₂
  refine ⟨rickardImage_isWeb hΦ _ B _ n i hp hlen hle (.inr (.inr (.inr rfl))) hlam inverse ?_,
    rickardImage_isWeb hΦ _ B n _ i hp (by simp at hlen ⊢; omega)
      (by simp only [List.mem_append, List.mem_cons] at hle ⊢; grind) (.inr (.inl rfl)) hmu
      inverse ?_⟩
  · rw [← hlam, List.length_map]
    exact h₁
  · rw [← hmu, List.length_map]
    exact h₂

end Extremal

section Moves

open Diagram.Layered (Piece Layer IsPath)

variable {k : Type} [Field k] {n s : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- The diagrams `ls` and `ls'` lead from the word `w` to the word `w'` and have homotopy equivalent
complexes. -/
def SameComplex (hΦ : IsFoamation n Φ) (w w' : List (Strand n)) (ls ls' : List (LinkLayer n)) :
    Prop :=
  ∃ (h : IsTanglePath w ls w') (h' : IsTanglePath w ls' w'),
    Nonempty (HomotopyEquiv (ladderComplex hΦ ls h).1 (ladderComplex hΦ ls' h').1)

/-- The complex of a diagram may be compared without turning its crossings, at the stages with room
to turn them. -/
theorem SameComplex.of_direct {hΦ : IsFoamation n Φ} {w w' : List (Strand n)}
    {ls ls' : List (LinkLayer n)} (h : IsTanglePath w ls w') (h' : IsTanglePath w ls' w')
    (he : Even w.length) (hs : FitsStage (s - 3) (ls ++ ls'))
    (e : Nonempty (HomotopyEquiv (directComplex hΦ ls h).1 (directComplex hΦ ls' h').1)) :
    SameComplex hΦ w w' ls ls' := by
  obtain ⟨e⟩ := e
  obtain ⟨f⟩ := FurtherTheory.TurnedCrossings.nonempty_ladderComplex_directComplex (hΦ := hΦ) h he
    fun l hl => hs l (List.mem_append_left _ hl)
  obtain ⟨f'⟩ := FurtherTheory.TurnedCrossings.nonempty_ladderComplex_directComplex (hΦ := hΦ) h' he
    fun l hl => hs l (List.mem_append_right _ hl)
  exact ⟨h, h', ⟨(f.trans e).trans f'.symm⟩⟩

/-- **The second move**, for all colours and directions and beside any strands, at a stage with
room to turn the crossings. -/
theorem ladderComplex_second_move (hΦ : IsFoamation n Φ) (x y : Strand n) (over : Bool)
    (p q : List (Strand n)) (he : Even (p.length + q.length))
    (hs : p.length + q.length + 8 ≤ 2 * s) :
    SameComplex hΦ (p ++ [x, y] ++ q) (p ++ [x, y] ++ q)
      [(p, cross x y over, q), (p, cross y x (!over), q)] [] :=
  .of_direct (h := ⟨rfl, rfl, rfl⟩) (h' := rfl)
    (by simpa [add_assoc, add_comm, add_left_comm, Nat.even_add] using he)
    (by simp [FitsStage, Layer.dom, Layer.cod, cross, Piece.dom, Piece.cod]; omega)
    (nonempty_pathComplex_opposite_crossings hΦ x y over p q _ (by omega)
      (by simpa [add_assoc, add_comm, add_left_comm, Nat.even_add] using he))

/-- **The third move**, for all colours and directions and beside any strands. -/
theorem ladderComplex_third_move (hΦ : IsFoamation n Φ) (x y z : Strand n) (over : Bool)
    (p q : List (Strand n)) (he : Even (p.length + q.length + 1))
    (hs : p.length + q.length + 9 ≤ 2 * s) :
    SameComplex hΦ (p ++ [x, y, z] ++ q) (p ++ [z, y, x] ++ q)
      [(p, cross x y over, z :: q), (p ++ [y], cross x z over, q), (p, cross y z over, x :: q)]
      [(p ++ [x], cross y z over, q), (p, cross x z over, y :: q),
        (p ++ [z], cross x y over, q)] := by
  have h : IsTanglePath (p ++ [x, y, z] ++ q) [((p, cross x y over, z :: q) : LinkLayer n),
      (p ++ [y], cross x z over, q), (p, cross y z over, x :: q)] (p ++ [z, y, x] ++ q) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Layer.dom, Layer.cod, cross, Piece.dom, Piece.cod, IsPath]
  have h' : IsTanglePath (p ++ [x, y, z] ++ q) [((p ++ [x], cross y z over, q) : LinkLayer n),
      (p, cross x z over, y :: q), (p ++ [z], cross x y over, q)] (p ++ [z, y, x] ++ q) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Layer.dom, Layer.cod, cross, Piece.dom, Piece.cod, IsPath]
  refine .of_direct h h' (by simp; grind)
    (by simp [FitsStage, Layer.dom, Layer.cod, cross, Piece.dom, Piece.cod]; omega) ?_
  have e : [(([], cross x y over, [z]) : LinkLayer n), ([y], cross x z over, []),
      ([], cross y z over, [x])].map (Layer.whisker p q) =
        [(p, cross x y over, z :: q), (p ++ [y], cross x z over, q),
          (p, cross y z over, x :: q)] := by simp [Layer.whisker]
  have e' : [(([x], cross y z over, []) : LinkLayer n), ([], cross x z over, [y]),
      ([z], cross x y over, [])].map (Layer.whisker p q) =
        [(p ++ [x], cross y z over, q), (p, cross x z over, y :: q),
          (p ++ [z], cross x y over, q)] := by simp [Layer.whisker]
  revert h h'
  rw [← e, ← e']
  intro h h'
  refine nonempty_pathComplex_braid hΦ x y z over p q _ _ h h' ?_ ?_
    fun a b hab inverse lam l₁ l₂ l₁' l₂' mu h₁ h₂ h₃ h₁' h₂' h₃' _ hr =>
      nonempty_rickard_braid a b hab inverse lam l₁ l₂ l₁' l₂' mu h₁ h₂ h₃ h₁' h₂' h₃' hr
  · simp only [List.length_append, List.length_cons, List.length_nil]
    grind
  · rw [e]
    simp [FitsStage, Layer.dom, Layer.cod, cross, Piece.dom, Piece.cod]
    omega

/-- **Zig-zags** are straight strands. -/
theorem ladderComplex_zigzag (hΦ : IsFoamation n Φ) (x : Strand n)
    (p q : List (Strand n)) (he : Even (p.length + q.length + 1))
    (hs : p.length + q.length + 3 ≤ 2 * s) :
    SameComplex hΦ (p ++ [x] ++ q) (p ++ [x] ++ q)
      [(p, cup x, x :: q), (p ++ [x], cap x, q)] [] := by
  have h : IsTanglePath (p ++ [x] ++ q) [((p, cup x, x :: q) : LinkLayer n),
      (p ++ [x], cap x, q)] (p ++ [x] ++ q) := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [Layer.dom, Layer.cod, cup, cap, Piece.dom, Piece.cod, IsPath]
  refine ⟨h, rfl, ?_⟩
  have e : [(([], cup x, [x]) : LinkLayer n), ([x], cap x, [])].map (Layer.whisker p q) =
      [(p, cup x, x :: q), (p ++ [x], cap x, q)] := by simp [Layer.whisker]
  revert h
  rw [← e]
  intro h
  refine nonempty_pathComplex_zigzag hΦ x p q _ _ h rfl ?_ ?_
  · simp only [List.length_append, List.length_cons, List.length_nil]
    grind
  · rw [e]
    simp [FitsStage, Layer.dom, Layer.cod, cup, cap, Piece.dom, Piece.cod]
    omega

/-- The layers of a curl on the strand `x`: a cup before it, a crossing of its end and `x`, and a
cap. -/
def curlLayers (x : Strand n) (over : Bool) (p q : List (Strand n)) : List (LinkLayer n) :=
  [(p, cup x, x :: q), (p ++ [x], cross x.reverse x over, q), (p ++ [x], cap x.reverse, q)]

/-- **The complex sees the framing.**  A curl on a strand of colour `a` is the straight strands in
the degree `-a` with the shift `a * (n - a + 1)` if its crossing is positive, and in the opposite
degree with the opposite shift if it is negative. -/
theorem ladderComplex_curl (hΦ : IsFoamation n Φ) (x : Strand n) (over : Bool)
    (p q : List (Strand n)) (he : Even (p.length + q.length + 1))
    (hs : p.length + q.length + 9 ≤ 2 * s) :
    ∃ h : IsTanglePath (p ++ [x] ++ q) (curlLayers x over p q) (p ++ [x] ++ q),
      IsWebUpToHomotopy (ladderComplex hΦ _ h).1 ((bif over then -1 else 1) * x.colour) []
        ((bif over then 1 else -1) * (x.colour * (n - x.colour + 1))) := by
  have h : IsTanglePath (p ++ [x] ++ q) (curlLayers x over p q) (p ++ [x] ++ q) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [Layer.dom, Layer.cod, cup, cap, cross, Piece.dom, Piece.cod, IsPath]
  obtain ⟨L, ⟨e⟩, i, hz⟩ := FurtherTheory.FoamCurls.exists_curl_web hΦ x over p q he (by omega) h
  have he' : Even (p ++ [x] ++ q).length := by simpa [add_comm, add_left_comm, add_assoc] using he
  have hl := FurtherTheory.ThickWebs.leadsTo_nil hΦ (s := s) (p ++ [x] ++ q) he' (by simp; omega)
  obtain ⟨f⟩ := FurtherTheory.TurnedCrossings.nonempty_ladderComplex_directComplex (hΦ := hΦ) h he'
    (by simp [FitsStage, curlLayers, Layer.dom, Layer.cod, cup, cap, cross, Piece.dom, Piece.cod]
        omega)
  exact ⟨h, L, ⟨f.trans e⟩, ⟨hl, i⟩, hz⟩

end Moves

section FoamationFunctor

variable {k : Type u} [CommRing k] {n s : ℕ}
  {Φ Ψ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- Isomorphic factors have isomorphic composites. -/
def hcompComplexIso {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B, Limits.HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B] {a b c : B}
    {K K' : BoundedHomComplex a b} {L L' : BoundedHomComplex b c} (e : K.1 ≅ K'.1)
    (e' : L.1 ≅ L'.1) : (hcompComplex K L).1 ≅ (hcompComplex K' L').1 where
  hom := hcompComplexMap e.hom e'.hom
  inv := hcompComplexMap e.inv e'.inv
  hom_inv_id := by
    rw [← hcompComplexMap_comp, e.hom_inv_id, e'.hom_inv_id, hcompComplexMap_id]
  inv_hom_id := by
    rw [← hcompComplexMap_comp, e.inv_hom_id, e'.inv_hom_id, hcompComplexMap_id]

/-- Replacing the complexes of the layers by isomorphic ones gives an isomorphic composite. -/
theorem nonempty_pathComplex_replace {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Limits.HasFiniteBiproducts (a ⟶ b)]
    [LocallyPreadditive B] {o o' : List (Strand n) → B} (ho : ∀ u, o u = o' u)
    (piece : ∀ l : LinkLayer n, BoundedHomComplex (o (l.dom Strand.reverse PEmpty.elim))
      (o (l.cod Strand.reverse PEmpty.elim)))
    (piece' : ∀ l : LinkLayer n, BoundedHomComplex (o' (l.dom Strand.reverse PEmpty.elim))
      (o' (l.cod Strand.reverse PEmpty.elim)))
    (hp : ∀ l, Nonempty ((castHomComplex (ho _) (ho _) (piece l)).1 ≅ (piece' l).1)) :
    ∀ (ls : List (LinkLayer n)) (u v : List (Strand n)) (h : IsTanglePath u ls v),
      Nonempty ((castHomComplex (ho u) (ho v) (pathComplex o piece ls u v h)).1 ≅
        (pathComplex o' piece' ls u v h).1) := by
  obtain rfl : o = o' := funext ho
  intro ls
  induction ls with
  | nil =>
    intro u v h
    obtain rfl : u = v := h
    exact ⟨.refl _⟩
  | cons l ls ih =>
    intro u v h
    obtain ⟨rfl, h₂⟩ := h
    obtain ⟨e⟩ := hp l
    obtain ⟨e'⟩ := ih _ v h₂
    exact ⟨hcompComplexIso e e'⟩

/-- `Φ` enters only as `Φ_n`: two foamations give a layer isomorphic complexes. -/
theorem layerUdotComplex_unique
    (hΦ : IsFoamation n Φ) (hΨ : IsFoamation n Ψ) (l : LinkLayer n) :
    Nonempty ((castHomComplex (hΦ.obj_eq hΨ _) (hΦ.obj_eq hΨ _) (layerUdotComplex hΦ l)).1 ≅
      (layerUdotComplex hΨ l).1) := by
  have h : ∀ l : LinkLayer n, Nonempty ((castHomComplex (hΦ.obj_eq hΨ _) (hΦ.obj_eq hΨ _)
        (layerComplex Φ hΦ.additive hΦ.rickardBounded l)).1 ≅
      (layerComplex Ψ hΨ.additive hΨ.rickardBounded l).1) := fun l =>
    hΦ.nonempty_image_iso hΨ (glLayerComplex s l) _ _ rfl rfl
  obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
  · exact f.elim
  · exact h _
  · exact h _
  · by_cases hxy : (x.forward && y.forward) = true
    · simp only [layerUdotComplex, if_pos hxy]
      exact h _
    · simp only [layerUdotComplex, if_neg hxy]
      exact nonempty_pathComplex_replace (fun u => hΦ.obj_eq hΨ (stageWeight s u)) _ _ h _ _ _ _

/-- Two foamations give a diagram, with ends or without, isomorphic complexes. -/
theorem ladderComplex_unique (hΦ : IsFoamation n Φ) (hΨ : IsFoamation n Ψ)
    {u v : List (Strand n)} (ls : List (LinkLayer n)) (h : IsTanglePath u ls v) :
    Nonempty ((castHomComplex (hΦ.obj_eq hΨ _) (hΦ.obj_eq hΨ _) (ladderComplex hΦ ls h)).1 ≅
      (ladderComplex hΨ ls h).1) :=
  nonempty_pathComplex_replace (fun w => hΦ.obj_eq hΨ (stageWeight s w))
    (layerUdotComplex hΦ) (layerUdotComplex hΨ) (layerUdotComplex_unique hΦ hΨ) ls u v h

variable (k) in
/-- **`Φ_n` exists over every commutative ring**, at every stage, and determines both complexes:
every foamation gives a layer and a diagram complexes isomorphic to those of this one. -/
theorem exists_foamationFunctor (n s : ℕ) :
    ∃ (Φ₀ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)) (h₀ : IsFoamation n Φ₀),
      ∀ (Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)) (hΦ : IsFoamation n Φ),
        (∀ l : LinkLayer n, Nonempty
          ((castHomComplex (hΦ.obj_eq h₀ _) (hΦ.obj_eq h₀ _) (layerUdotComplex hΦ l)).1 ≅
            (layerUdotComplex h₀ l).1)) ∧
        ∀ (u v : List (Strand n)) (ls : List (LinkLayer n)) (h : IsTanglePath u ls v), Nonempty
          ((castHomComplex (hΦ.obj_eq h₀ _) (hΦ.obj_eq h₀ _) (ladderComplex hΦ ls h)).1 ≅
            (ladderComplex h₀ ls h).1) :=
  ⟨_, (FurtherTheory.FoamBaseChange.respectsRelations k).isFoamation, fun _ hΦ =>
    ⟨layerUdotComplex_unique hΦ _, fun _ _ => ladderComplex_unique hΦ _⟩⟩

/-- A diagram cut into two tangles has the composite of their complexes. -/
theorem ladderComplex_append (hΦ : IsFoamation n Φ) {u w v : List (Strand n)}
    (A B : List (LinkLayer n)) (hA : IsTanglePath u A w) (hB : IsTanglePath w B v)
    (h : IsTanglePath u (A ++ B) v) :
    Nonempty (HomotopyEquiv (ladderComplex hΦ (A ++ B) h).1
      (hcompComplex (ladderComplex hΦ A hA) (ladderComplex hΦ B hB)).1) :=
  nonempty_pathComplex_append _ _ A B hA hB h

end FoamationFunctor

section Turns

open Diagram.Layered (Piece Layer)

/-- A crossing is built from one left-directed crossing of the same sign, with cups and caps. -/
theorem turnedCrossing_forward {n : ℕ} (p : List (Strand n)) (x y : Strand n) (over : Bool)
    (q : List (Strand n)) :
    ((turnedCrossing p x y over q).countP fun l => l.2.1 matches .inr (.inr (.inr _))) = 1 ∧
      ∀ l ∈ turnedCrossing p x y over q, ∀ x' y' over', l.2.1 = cross x' y' over' →
        x'.forward = true ∧ y'.forward = true ∧
          strandCrossingSign x' y' over' = strandCrossingSign x y over := by
  cases hx : x.forward <;> cases hy : y.forward <;> cases over <;>
    simp [turnedCrossing, hx, hy, cross, cup, cap, strandCrossingSign]

variable {k : Type} [Field k] {n s : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- The layers by which the source builds the crossing of `x` and `y` from left-directed crossings,
cups and caps: a backward strand is led through a cup and a cap, so that it crosses forwards.  When
both strands are backward, `way` is the side on which they are turned. -/
def builtCrossing (way : Bool) (p : List (Strand n)) (x y : Strand n) (over : Bool)
    (q : List (Strand n)) : List (LinkLayer n) :=
  match x.forward, y.forward, way with
  | true, true, _ => [(p, cross x y over, q)]
  | true, false, _ => [(p, cup y, x :: y :: q), (p ++ [y], cross y.reverse x (!over), y :: q),
      (p ++ [y, x], cap y, q)]
  | false, true, _ => [(p ++ [x, y], cup x.reverse, q),
      (p ++ [x], cross y x.reverse (!over), x :: q), (p, cap x.reverse, y :: x :: q)]
  | false, false, false => [(p, cup y, x :: y :: q), (p ++ [y], cup x, y.reverse :: x :: y :: q),
      (p ++ [y, x], cross x.reverse y.reverse over, x :: y :: q),
      (p ++ [y, x, y.reverse], cap x, y :: q), (p ++ [y, x], cap y, q)]
  | false, false, true => [(p ++ [x, y], cup x.reverse, q),
      (p ++ [x, y, x.reverse], cup y.reverse, x :: q),
      (p ++ [x, y], cross x.reverse y.reverse over, y :: x :: q),
      (p ++ [x], cap y.reverse, x.reverse :: y :: x :: q), (p, cap x.reverse, y :: x :: q)]

/-- A crossing is built from left-directed ones; a cup or a cap stays. -/
def builtLayer (way : Bool) : LinkLayer n → List (LinkLayer n)
  | (p, .inr (.inr (.inr (x, y, over))), q) => builtCrossing way p x y over q
  | l => [l]

/-- The layers of a crossing lead where the crossing leads. -/
theorem isTanglePath_builtLayer (way : Bool) (l : LinkLayer n) :
    IsTanglePath (l.dom Strand.reverse PEmpty.elim) (builtLayer way l)
      (l.cod Strand.reverse PEmpty.elim) := by
  obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
  · exact f.elim
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · simp only [builtLayer, builtCrossing]
    split <;> simp [Diagram.Layered.IsPath, Diagram.Layered.Layer.dom, Diagram.Layered.Layer.cod,
      Diagram.Layered.Piece.dom, Diagram.Layered.Piece.cod, cup, cap, cross]

/-- The crossings that are left are left-directed. -/
theorem builtLayer_forward (way : Bool) (l : LinkLayer n) :
    ∀ l' ∈ builtLayer way l, ∀ x y over, l'.2.1 = cross x y over →
      x.forward = true ∧ y.forward = true := by
  obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
  · exact f.elim
  · simp [builtLayer, cross]
  · simp [builtLayer, cross]
  · simp only [builtLayer, builtCrossing]
    split <;> simp [cross, cup, cap, *] <;> grind [Strand.reverse_forward]

open FurtherTheory.TurnedCrossings (sameComplex_turnLower sameComplex_turnUpper) in
/-- A crossing has the complex of the layers that build it. -/
theorem sameComplex_builtCrossing (hΦ : IsFoamation n Φ) (way : Bool) (p : List (Strand n))
    (x y : Strand n) (over : Bool) (q : List (Strand n)) (he : Even (p.length + q.length))
    (hs : p.length + q.length + 8 ≤ 2 * s) :
    FurtherTheory.TurnedCrossings.SameComplex hΦ (p ++ [x, y] ++ q) [(p, cross x y over, q)]
      (builtCrossing way p x y over q) := by
  unfold builtCrossing
  split
  · exact .refl _ _ _
  · exact sameComplex_turnLower hΦ x y over p q he (by omega)
  · exact sameComplex_turnUpper hΦ x y over p q he (by omega)
  · have h₁ := sameComplex_turnLower hΦ x y over p q he (by omega)
    have h₂ := (sameComplex_turnLower hΦ y.reverse x (!over) (p ++ [y]) (y :: q) (by simp; grind)
      (by simp; omega)).inside [(p, cup y, x :: y :: q)] [(p ++ [y, x], cap y, q)]
      (w := p ++ [x, y] ++ q) (by simp [Diagram.Layered.IsPath, Diagram.Layered.Layer.dom,
        Diagram.Layered.Layer.cod, Diagram.Layered.Piece.dom, Diagram.Layered.Piece.cod, cup])
    simp only [List.nil_append, List.cons_append, List.append_assoc, Bool.not_not] at h₁ h₂ ⊢
    exact h₁.trans h₂
  · have h₁ := sameComplex_turnUpper hΦ x y over p q he (by omega)
    have h₂ := (sameComplex_turnUpper hΦ y x.reverse (!over) (p ++ [x]) (x :: q) (by simp; grind)
      (by simp; omega)).inside [(p ++ [x, y], cup x.reverse, q)] [(p, cap x.reverse, y :: x :: q)]
      (w := p ++ [x, y] ++ q) (by simp [Diagram.Layered.IsPath, Diagram.Layered.Layer.dom,
        Diagram.Layered.Layer.cod, Diagram.Layered.Piece.dom, Diagram.Layered.Piece.cod, cup])
    simp only [List.nil_append, List.cons_append, List.append_assoc, Bool.not_not] at h₁ h₂ ⊢
    exact h₁.trans h₂

/-- **Crossings that are not left-directed**: on whichever side they are turned, the left-directed
crossing between cups and caps has the same complex. -/
theorem ladderComplex_built (hΦ : IsFoamation n Φ) (way : Bool) (p : List (Strand n))
    (x y : Strand n) (over : Bool) (q : List (Strand n)) (he : Even (p.length + q.length))
    (hs : p.length + q.length + 8 ≤ 2 * s) :
    SameComplex hΦ (p ++ [x, y] ++ q) (p ++ [y, x] ++ q) [(p, cross x y over, q)]
      (builtCrossing way p x y over q) := by
  have h := FurtherTheory.TurnedCrossings.isTanglePath_cross x y over p q
  obtain ⟨h', ⟨e⟩⟩ := sameComplex_builtCrossing hΦ way p x y over q he hs _ h
  obtain ⟨f⟩ := FurtherTheory.TurnedCrossings.nonempty_ladderComplex_directComplex (hΦ := hΦ) h
    (by simp; grind) (by simp [FitsStage, Layer.dom, Layer.cod, cross, Piece.dom, Piece.cod]; omega)
  refine ⟨h, h', ⟨(f.trans e).trans (.ofIso (eqToIso ?_))⟩⟩
  exact congrArg Subtype.val (ladderComplex_eq_directComplex hΦ h'
    (builtLayer_forward way ((p, cross x y over, q) : LinkLayer n))).symm

/-- **The shift of every crossing**: where there is room to turn it, a crossing has up to homotopy
the image of the Rickard complex at its node with the shift `crossingShift` in both gradings, also
when a strand runs to the right. -/
theorem layerUdotComplex_shift (hΦ : IsFoamation n Φ) (p : List (Strand n)) (x y : Strand n)
    (over : Bool) (q : List (Strand n)) (he : Even (p.length + q.length))
    (hs : p.length + q.length + 8 ≤ 2 * s) :
    Nonempty (HomotopyEquiv (layerUdotComplex hΦ ((p, cross x y over, q) : LinkLayer n)).1
      (layerComplex Φ hΦ.additive hΦ.rickardBounded ((p, cross x y over, q) : LinkLayer n)).1) := by
  obtain ⟨f⟩ := FurtherTheory.TurnedCrossings.nonempty_ladderComplex_directComplex (hΦ := hΦ)
    (FurtherTheory.TurnedCrossings.isTanglePath_cross x y over p q) (by simp; grind)
    (by simp [FitsStage, Layer.dom, Layer.cod, cross, Piece.dom, Piece.cod]; omega)
  exact ⟨(HomotopyEquiv.ofIso (hcompComplexRightUnitor _).symm).trans
    (f.trans (.ofIso (hcompComplexRightUnitor _)))⟩

end Turns

end FoamCat.LadderComplexSanity

end
