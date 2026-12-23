/-
Tests for the 2-categories of `sl_2` foams.
-/
import Canon.FoamCategories.Sl2.Foam.Sanity
import Canon.FoamCategories.Sl2.FoamTwoCategory
import Canon.Khovanov.Homology.Sanity
import Canon.Lemmas.FurtherTheory.FoamCategories.IdentityMultiples
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.EquivalentObjects
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.FiniteRank
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.OverRing
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.ResolutionComplex
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.WebCircles
import Canon.Lemmas.FoamCategories.PresentedCoarser
import Canon.Lemmas.FoamCategories.Sl2.DigonDots
import Canon.Lemmas.FoamCategories.Sl2.FoamCalculus
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.ParameterZero
import Canon.Lemmas.FoamCategories.Sl2.EndBottom
import Canon.Lemmas.FoamCategories.Sl2.MoveIsos
import Canon.Lemmas.FoamCategories.Sl2.SkewHoweKLR
import Canon.Lemmas.FoamCategories.Sl2.StateSpace
import Canon.Lemmas.FoamCategories.Sl2.TrivialDegrees
import Canon.Lemmas.FoamCategories.Sl2.WebDecompositions
import Canon.Lemmas.FoamCategories.Sl2.WebHom
import Canon.Lemmas.FoamCategories.Sl2.ZeroObject
import Mathlib.Tactic

/-!
# Tests for the 2-categories of `sl_2` foams

* Canonical sequences: in `Foam` a sequence of labels is equivalent to the increasing one.
* Closed webs: one with `n` circles is a sum of `2 ^ n` shifts of the identity web, and the foams
  into it are free on the cups with at most one dot on each circle, in `Foam` times powers of the
  parameter; at parameter zero the identity web has only integers as endomorphisms, in degree zero.
* Between shifts of an identity web the foams of `Foam` are free on the products of a power of the
  parameter and of dots on different uprights labelled `1`.
* No torsion: only at the zero object does a multiple of the identity foam vanish.
* One upright: in `Foam` two dots are the parameter, and in `FoamZero` they vanish.
* Shifts: a dot is a foam of degree zero from `W{2}` to `W{0}`.
* Shifts and sums on one upright labelled `1`, at parameter zero: foams between sums of shifted
  identity webs are matrices of identities and dots, and a dot goes from `1{2}` to `1{0}` only.
* Without uprights the foams of `FoamZero` between sums of shifted empty ladders go both ways or
  not at all; in `Foam` the parameter goes from `1{4}` to `1{0}` and nothing back.
* Foams between sums of shifted ladders are a free `k`-module of finite rank; at parameter zero so
  are the foams of all degrees between two ladders, of the same rank over every `k`.
* The Hopf link: a complex of its four resolutions in `FoamZero`, into which the foams from the
  empty web have the homology of its Khovanov bracket.
* Equality at parameter zero is equality of 2-morphisms of `FoamZeroDiagrams`.
* The additive forms of `FoamDiagrams` and `FoamZeroDiagrams` are the bicategories of `Foam` and
  `FoamZero`: foams of degree zero between sums of shifted ladders.
* Bar-Natan's relations at parameter zero: two dots vanish on uprights, a circle born and dying in
  a sheet `2, 0` is `0` and with one dot `1`, and the neck is cut.
* The relations of sheets labelled `2`: a bubble and a tube between sheets give `-1` when one
  is labelled `2` and `1` otherwise, and the neck of a digon is cut; a torus over `2, 0` is `2`.
* At parameter zero the endomorphisms of the empty ladder on `2, 0` are the integers and the
  foams from it to a circle are free on two cups; no multiple of an empty foam vanishes.
* The objects; `none` is the one zero object, over every ring; ladders keep the sum of the labels.
* The foams over a commutative ring `k` are the extension of scalars of the integral ones, degree by
  degree, and no scalar but `0` kills the empty foam.
* Sequences with different sums are joined only by zero 1-morphisms in `Foam`; the foams of all
  degrees are in one way only sums of foams of degree zero between shifts.
* The local relations hold between 2-morphisms with the parameter free: a circle in a sheet
  `2, 0` is `0`, with one dot the identity, its neck is cut, and in `Foam` a digon is an upright.
* In degree `4` the parameter is the only foam, up to multiples, on at most one upright, and with
  parameter zero and no uprights there is none.
* Closed surfaces in `Foam`: two dots on an upright labelled `1` are the parameter, of which no
  multiple is zero; a sphere with `0`, `1`, `2` and `3` dots is `0`, `1`, `0` and the parameter; a
  handle is twice a dot; a digon that opens and closes is `1`, or `-1` at a facet labelled `2`.
* Nothing collapses: the empty foam of `2, 0` is not zero and not its own negative with parameter
  zero, the parameter and a dot are not zero with the parameter free, and a dot does not have the
  degree `-2`, nor a birth of a circle the degree `1`.
-/


namespace FoamCat.Sl2.FoamTwoCategorySanity

open CategoryTheory PresentedBicategory

noncomputable section

variable {m : ℕ}

/-- The zero cell of equal members: `Equal` is equality of the 2-morphisms. -/
theorem equal_iff {a b : FoamZeroDiagrams m} {f g : a ⟶ b} {ρ ρ' : Cell m}
    (h : ρ ∈ cells ℤ Rung.act Gen.reg Gen.dom Gen.cod a.as f.1 g.1)
    (h' : ρ' ∈ cells ℤ Rung.act Gen.reg Gen.dom Gen.cod a.as f.1 g.1) :
    cell f g ρ h = cell f g ρ' h' ↔ FoamZero.Equal a.as f.1 g.1 ⟨ρ, h⟩ ⟨ρ', h'⟩ :=
  cell_eq_cell_iff

/-- A combination is equal to itself, and equality is symmetric. -/
theorem equal_refl_symm {x : Option (Labels m)} {u v : List (Rung m)}
    {ρ ρ' : foamCells x u v} :
    FoamZero.Equal x u v ρ ρ ∧ (FoamZero.Equal x u v ρ ρ' → FoamZero.Equal x u v ρ' ρ) :=
  ⟨by simp [FoamZero.Equal], fun h => by simpa [FoamZero.Equal] using neg_mem h⟩

/-- Relations at parameter zero hold. -/
theorem mem_ideal_zero {x : Option (Labels m)} {u v : List (Rung m)} {ρ : Cell m}
    (h : ρ ∈ relationsZero x u v) (hc : ρ ∈ foamCells x u v) :
    ρ ∈ ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod relationsZero x u v :=
  PresentedBicategory.mem_ideal_of_mem h hc

/-- The parameter is zero in the quotient. -/
theorem param_zero (x : Option (Labels m)) :
    FoamZero.Equal x [] [] ⟨foamCell x [] .param [], foamCell_mem_cells [] .param []⟩ 0 := by
  simpa [FoamZero.Equal] using mem_ideal_zero (Or.inr ⟨rfl, rfl, rfl⟩)
    (foamCell_mem_cells [] .param [])

/-- Two dots on a facet labelled `1` are zero. -/
theorem two_dots_zero (j : Fin m) (ℓ : Labels m) (h : ℓ j = 1) :
    FoamZero.Equal (some ℓ) [] []
      ⟨foamCell (some ℓ) [] (.dot j) [] * foamCell (some ℓ) [] (.dot j) [],
        mul_mem_cells (foamCell_mem_cells [] (.dot j) []) (foamCell_mem_cells [] (.dot j) [])⟩
      0 := by
  have hd := foamCell_mem_cells (x := some ℓ) [] (Piece.dot j) []
  have h₁ := mem_ideal_zero (x := some ℓ) (Or.inl (Or.inr (Or.inl (.two_dots j ℓ rfl h))))
    (sub_mem (mul_mem_cells hd hd) (foamCell_mem_cells [] .param []))
  have h₂ := mem_ideal_zero (x := some ℓ) (Or.inr ⟨rfl, rfl, rfl⟩)
    (foamCell_mem_cells [] .param [])
  simpa [FoamZero.Equal] using add_mem h₁ h₂

/-- A circle in a sheet `2, 0` without dots is zero, with one dot it is `1`. -/
theorem sphere_values (i : Fin (m - 1)) (ℓ : Labels m)
    (hl : ℓ (Step.left ((1, i) : Step m)) = 2) (hr : ℓ (Step.right ((1, i) : Step m)) = 0) :
    let a : Step m := (1, i)
    FoamZero.Equal (some ℓ) [] []
        ⟨foamCell (some ℓ) [] (.create a) [] * foamCell (some ℓ) [] (.annihilate a) [],
          mul_mem_cells (foamCell_mem_cells [] (.create a) [])
            (foamCell_mem_cells [] (.annihilate a) [])⟩ 0 ∧
      FoamZero.Equal (some ℓ) [] []
        ⟨foamCell (some ℓ) [] (.create a) [] *
          foamCell (some ℓ) [] (.rungDot a) [.single a.reverse] *
          foamCell (some ℓ) [] (.annihilate a) [],
          mul_mem_cells (mul_mem_cells (foamCell_mem_cells [] (.create a) [])
            (foamCell_mem_cells [] (.rungDot a) [.single a.reverse]))
            (foamCell_mem_cells [] (.annihilate a) [])⟩ ⟨1, one_mem_cells _ _⟩ := by
  intro a
  have hsign : digonSign a ℓ = 1 := by simp [a, digonSign, hr]
  have hc := foamCell_mem_cells (x := some ℓ) [] (Piece.create a) []
  have hn := foamCell_mem_cells (x := some ℓ) [] (Piece.annihilate a) []
  have hd := foamCell_mem_cells (x := some ℓ) [] (Piece.rungDot a) [.single a.reverse]
  have h₁ := LocalRelation.bubble_two (x := some ℓ) a ℓ rfl
    (by simpa [a, Step.source] using hr) (by simpa [a, Step.target] using hl)
  have h₂ := LocalRelation.bubble_two_dot (x := some ℓ) a ℓ rfl
    (by simpa [a, Step.source] using hr) (by simpa [a, Step.target] using hl)
  rw [hsign, one_smul] at h₂
  refine ⟨?_, ?_⟩
  · simpa [FoamZero.Equal] using
      mem_ideal_zero (Or.inl (Or.inr (Or.inl h₁))) (mul_mem_cells hc hn)
  · exact mem_ideal_zero (Or.inl (Or.inr (Or.inl h₂)))
      (sub_mem (mul_mem_cells (mul_mem_cells hc hd) hn) (one_mem_cells _ _))

/-- The objects are the sequences of labels and one zero object. -/
theorem objects : Function.Bijective fun x : Option (Labels m) =>
    (PresentedBicategory.mk x : FoamDiagrams m) :=
  ⟨fun _ _ h => congrArg PresentedBicategory.as h, fun a => ⟨a.as, rfl⟩⟩

/-- The objects of `Foam m` and of `FoamZero m` are again the sequences of labels and the zero
object, and `1{2}`, `1{0}` are 1-morphisms. -/
theorem foam_objects :
    (Function.Bijective fun x : Option (Labels m) =>
      ((⟨PresentedBicategory.mk x⟩ : Bicategory.Shifted _) : Foam m)) ∧
    Function.Bijective fun x : Option (Labels m) =>
      ((⟨PresentedBicategory.mk x⟩ : Bicategory.Shifted _) : FoamZero m) :=
  ⟨⟨fun _ _ h => by cases h; rfl, fun a => ⟨(Bicategory.FormalSums.as
      (C := Bicategory.Shifted (FoamDiagrams m)) a).as.as, rfl⟩⟩,
    ⟨fun _ _ h => by cases h; rfl, fun a => ⟨(Bicategory.FormalSums.as
      (C := Bicategory.Shifted (FoamZeroDiagrams m)) a).as.as, rfl⟩⟩⟩

/-- Every object of `Foam m` is a sequence of labels or the zero object. -/
theorem foam_cases (a : Foam m) :
    let x := (Bicategory.FormalSums.as (C := Bicategory.Shifted (FoamDiagrams m)) a).as.as
    x = none ∨ ∃ ℓ : Labels m, x = some ℓ := by
  intro x
  rcases x with _ | ℓ
  · exact Or.inl rfl
  · exact Or.inr ⟨ℓ, rfl⟩

/-- A dot has degree `2`, so between shifted webs it is a foam of degree zero from `{2}` to
`{0}`. -/
theorem dot_shift (ℓ : Labels m) (j : Fin m) :
    cell (𝟙 (PresentedBicategory.mk (some ℓ) : FoamDiagrams m)) (𝟙 _)
        (foamCell (some ℓ) [] (.dot j) []) (foamCell_mem_cells [] (.dot j) []) ∈
      Bicategory.Grading.deg (𝟙 (PresentedBicategory.mk (some ℓ) : FoamDiagrams m)) (𝟙 _)
        ((2 : ℤ) - 0) :=
  mk_mem_grading_deg Gen.degree (fun x u v ρ h _ => relations_homogeneous x u v ρ h) _ dot_mem

/-- The labels `2, 0` of two uprights, those of a closed picture. -/
abbrev closedPair : Labels 2 := ![2, 0]

/-- With parameter zero the empty foam on `2, 0` is not zero, nor its own negative. -/
theorem one_not_equal :
    ¬FoamZero.Equal (some closedPair) [] [] ⟨1, one_mem_cells _ _⟩ 0 ∧
      ¬FoamZero.Equal (some closedPair) [] [] ⟨1, one_mem_cells _ _⟩
        ⟨-1, neg_mem (one_mem_cells _ _)⟩ := by
  have h1 : ∀ j, closedPair j ≠ 1 := by decide
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact Colouring.smul_one_notMem_relationsZero h1 (fun c hc => bottom_of_mem_foamCells hc)
      one_ne_zero (by simpa [FoamZero.Equal] using h)
  · exact Colouring.smul_one_notMem_relationsZero h1 (fun c hc => bottom_of_mem_foamCells hc)
      (show (2 : ℤ) ≠ 0 by norm_num) (by simpa [FoamZero.Equal, two_smul] using h)

/-- A foam that is zero as a 2-morphism lies in the ideal of the relations. -/
theorem mem_of_cell_eq_zero {a b : FoamDiagrams m} {f g : a ⟶ b} {ρ : Cell m}
    {h : ρ ∈ cells ℤ Rung.act Gen.reg Gen.dom Gen.cod a.as f.1 g.1}
    (e : cell f g ρ h = 0) : ρ ∈ foamIdeal a.as f.1 g.1 :=
  cell_eq_zero_iff.1 e

/-- The parameter is zero as a 2-morphism with parameter zero. -/
theorem cell_param_eq_zero {a : FoamZeroDiagrams m}
    {h : foamCell a.as [] .param [] ∈
      cells ℤ Rung.act Gen.reg Gen.dom Gen.cod a.as (𝟙 a : a ⟶ a).1 (𝟙 a : a ⟶ a).1} :
    cell (𝟙 a) (𝟙 a) (foamCell a.as [] .param []) h = 0 :=
  cell_eq_zero_iff.2 (mem_ideal_zero (x := a.as) (u := []) (v := []) (Or.inr ⟨rfl, rfl, rfl⟩)
    (foamCell_mem_cells [] .param []))

/-- With the parameter free it is not zero as a foam, so it is not zero in `Foam`. -/
theorem param_ne_zero :
    cell (𝟙 (PresentedBicategory.mk (some closedPair) : FoamDiagrams 2))
      (𝟙 (PresentedBicategory.mk (some closedPair) : FoamDiagrams 2))
      (foamCell (some closedPair) [] .param [])
      (foamCell_mem_cells [] .param []) ≠ 0 :=
  fun e => by
  have h : foamCell (some closedPair) [] .param [] ∈ foamIdeal (some closedPair) [] [] :=
    mem_of_cell_eq_zero
      (f := 𝟙 (PresentedBicategory.mk (some closedPair) : FoamDiagrams 2)) (g := 𝟙 _) e
  have := (Colouring.aeval_param_mem_foamIdeal_iff (ℓ := closedPair)
    (f := (Polynomial.X : Polynomial ℤ))).1
  rw [Polynomial.aeval_X] at this
  exact Polynomial.X_ne_zero (this h)

/-- In `FoamZero` the parameter vanishes. -/
theorem param_foamZero :
    cell (𝟙 (PresentedBicategory.mk (some closedPair) : FoamZeroDiagrams 2))
      (𝟙 (PresentedBicategory.mk (some closedPair) : FoamZeroDiagrams 2))
      (foamCell (some closedPair) [] .param [])
      (foamCell_mem_cells [] .param []) = 0 :=
  cell_param_eq_zero (a := (PresentedBicategory.mk (some closedPair) : FoamZeroDiagrams 2))

/-- So `Foam` has the parameter as a non-zero foam of degree zero from `1{4}` to `1{0}`. -/
theorem paramFoam_ne_zero :
    ∃ η : Bicategory.Shifted.shift
        (𝟙 (PresentedBicategory.mk (some closedPair) : FoamDiagrams 2)) 4 ⟶
      Bicategory.Shifted.shift (𝟙 (PresentedBicategory.mk (some closedPair) : FoamDiagrams 2)) 0,
      (Mat_.embedding _).map η ≠ 0 :=
  ⟨⟨cell _ _ (foamCell (some closedPair) [] .param []) (foamCell_mem_cells [] .param []),
    mk_mem_grading_deg Gen.degree (fun x u v ρ h _ => relations_homogeneous x u v ρ h)
      _ param_mem⟩,
    fun h => param_ne_zero (congrArg (fun η => (η PUnit.unit PUnit.unit).1) h)⟩

/-- In `FoamZero` every foam of degree zero from `1{4}` to `1{0}` given by the parameter is
zero, and stays zero as a 2-morphism between sums. -/
theorem paramFoamZero_eq_zero
    (η : Bicategory.Shifted.shift
        (𝟙 (PresentedBicategory.mk (some closedPair) : FoamZeroDiagrams 2)) 4 ⟶
      Bicategory.Shifted.shift
        (𝟙 (PresentedBicategory.mk (some closedPair) : FoamZeroDiagrams 2)) 0)
    (h : η.1 = cell (𝟙 (PresentedBicategory.mk (some closedPair) : FoamZeroDiagrams 2))
      (𝟙 (PresentedBicategory.mk (some closedPair) : FoamZeroDiagrams 2))
      (foamCell (some closedPair) [] .param []) (foamCell_mem_cells [] .param [])) :
    (Mat_.embedding _).map η = 0 := by
  have hη : η = 0 := Subtype.ext (h.trans param_foamZero)
  rw [hη]
  rfl

/-- Without uprights there is nothing in degree `4` with parameter zero: the parameter is the
only such foam. -/
theorem degree_four_eq_zero (a : FoamZeroDiagrams 0) (η : 𝟙 a ⟶ 𝟙 a)
    (h : η ∈ Bicategory.Grading.deg (𝟙 a) (𝟙 a) 4) : η = 0 := by
  obtain ⟨ρ, hρ, hd, rfl⟩ := (mem_grading_deg_iff Gen.degree
    (fun x u v ρ h _ => relationsZero_homogeneous x u v ρ h)).1 h
  refine cell_eq_zero_iff.2 ?_
  rcases a with ⟨_ | ℓ⟩
  · have h1 := mem_ideal_zero (m := 0) (x := none) (Or.inl (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))
      (one_mem_cells none [])
    exact mul_one ρ ▸ mul_mem_ideal_of_mem_cells' hρ h1
  · exact mem_zeroIdeal_of_degree_ne (fun j => j.elim0) (by norm_num) hρ hd

/-- With the parameter free there is a foam of degree `4` without uprights, the parameter. -/
theorem exists_degree_four : ∃ (a : FoamDiagrams 0) (η : 𝟙 a ⟶ 𝟙 a),
    η ∈ Bicategory.Grading.deg (𝟙 a) (𝟙 a) 4 ∧ η ≠ 0 := by
  let ℓ : Labels 0 := fun j => j.elim0
  let b : FoamDiagrams 0 := PresentedBicategory.mk (some ℓ)
  refine ⟨b, cell (𝟙 b) (𝟙 b) (foamCell (some ℓ) [] .param []) (foamCell_mem_cells [] .param []),
    mk_mem_grading_deg Gen.degree (fun x u v ρ h _ => relations_homogeneous x u v ρ h) _ param_mem,
    fun e => ?_⟩
  have := (Colouring.aeval_param_mem_foamIdeal_iff (ℓ := ℓ)
    (f := (Polynomial.X : Polynomial ℤ))).1
  rw [Polynomial.aeval_X] at this
  exact Polynomial.X_ne_zero (this (mem_of_cell_eq_zero (f := 𝟙 b) (g := 𝟙 b) e))

/-- On one upright every word of rungs is empty. -/
theorem word_eq_nil_one (w : List (Rung 1)) : w = [] := by
  rcases w with _ | ⟨l, w⟩
  exacts [rfl, l.step.2.elim0]

/-- On one upright a layer is a dot on a facet labelled `1` or the parameter. -/
theorem layer_cases {x : Option (Labels 1)} {u v : List (Rung 1)} {l : Layer (Rung 1) (Gen 1)}
    {d : List (Layer (Rung 1) (Gen 1))}
    (h : IsDiag Rung.act Gen.reg Gen.dom Gen.cod x u v (l :: d)) :
    (l.2.1.degree = 2 ∧ (∃ ℓ : Labels 1, x = some ℓ ∧ ℓ 0 = 1) ∧
      foamCell x [] (.dot 0) [] = FreeAlgebra.ι ℤ l) ∨
      l.2.1.degree = 4 ∧ foamCell x [] .param [] = FreeAlgebra.ι ℤ l := by
  obtain ⟨p, ⟨⟨ℓ, s, t, q⟩, hq⟩, r⟩ := l
  obtain rfl := word_eq_nil_one p
  obtain rfl := word_eq_nil_one r
  obtain rfl : x = some ℓ := h.1.symm
  cases q with
  | param => exact Or.inr ⟨rfl, dif_pos hq⟩
  | dot j =>
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact Or.inl ⟨rfl, ⟨ℓ, rfl, hq.2.2⟩, dif_pos hq⟩
  | rungDot a | create a | annihilate a | split a | merge a => exact a.2.elim0
  | exchange a b => exact a.2.elim0

/-- So every layer of a diagram on one upright adds at least `2` to its degree. -/
theorem two_le_layersDeg {x : Option (Labels 1)} : ∀ {d : List (Layer (Rung 1) (Gen 1))}
    {u v : List (Rung 1)}, IsDiag Rung.act Gen.reg Gen.dom Gen.cod x u v d →
      2 * (d.length : ℤ) ≤ layersDeg Gen.degree d
  | [], _, _, _ => le_rfl
  | l :: d, _, _, h => by
    have h' := two_le_layersDeg h.2.2.2
    rw [layersDeg_cons, List.length_cons]
    push_cast
    rcases layer_cases h with h | h <;> linarith [h.1]

/-- On one upright the foams of degree `4` are the multiples of the parameter, as two dots are. -/
theorem degree_four_multiples (a : FoamDiagrams 1) :
    ∃ θ : 𝟙 a ⟶ 𝟙 a, ∀ η ∈ Bicategory.Grading.deg (𝟙 a) (𝟙 a) 4, ∃ k : ℤ, η = k • θ := by
  have hP := foamCell_mem_cells (x := a.as) [] .param []
  refine ⟨cell (𝟙 a) (𝟙 a) (foamCell a.as [] .param []) hP, fun η h => ?_⟩
  obtain ⟨ρ, hρ, hd, rfl⟩ := (mem_grading_deg_iff Gen.degree
    (fun x u v ρ h _ => relations_homogeneous x u v ρ h)).1 h
  suffices hk : ∃ k : ℤ, PresentedBicategory.proj ℤ Gen.degree 4 ρ -
      k • foamCell a.as [] .param [] ∈ foamIdeal a.as [] [] by
    obtain ⟨k, hk⟩ := hk
    rw [proj_of_mem hd, if_pos rfl] at hk
    refine ⟨k, ?_⟩
    rw [← int_smul_eq_zsmul (inferInstance : Module ℤ (𝟙 a ⟶ 𝟙 a)) k]
    exact cell_eq_cell_iff.2 hk
  clear h hd
  change ρ ∈ cells ℤ Rung.act Gen.reg Gen.dom Gen.cod a.as [] [] at hρ
  induction hρ using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨d, hd, rfl⟩ := hc
    by_cases h4 : layersDeg Gen.degree d = 4
    swap
    · exact ⟨0, by simp [proj_of_mem (prod_mem_homogeneousPart d), Ne.symm h4]⟩
    refine ⟨1, ?_⟩
    rw [proj_of_mem (prod_mem_homogeneousPart d), if_pos h4.symm, one_smul]
    rcases d with _ | ⟨l, _ | ⟨l', d⟩⟩
    · simp [layersDeg] at h4
    · rcases layer_cases hd with ⟨h, -⟩ | ⟨-, e⟩
      · simp [layersDeg, h] at h4
      · simp [e]
    · have h' := two_le_layersDeg hd.2.2.2.2.2.2
      rw [layersDeg_cons, layersDeg_cons] at h4
      rcases layer_cases hd with ⟨h₁, ⟨ℓ, hx, hℓ⟩, e₁⟩ | ⟨h₁, -⟩ <;>
        rcases layer_cases hd.2.2.2 with ⟨h₂, -, e₂⟩ | ⟨h₂, -⟩ <;> try omega
      obtain rfl : d = [] := List.length_eq_zero_iff.1 (by omega)
      have hD := foamCell_mem_cells (x := a.as) [] (.dot 0) []
      simpa [← e₁, ← e₂] using mem_foamIdeal
        (Or.inr (Or.inl (LocalRelation.two_dots 0 ℓ hx hℓ))) (sub_mem (mul_mem_cells hD hD) hP)
  | zero => exact ⟨0, by simp⟩
  | add c c' _ _ h h' =>
    obtain ⟨k, h⟩ := h
    obtain ⟨k', h'⟩ := h'
    exact ⟨k + k', by simpa [add_smul, add_sub_add_comm] using add_mem h h'⟩
  | smul r c _ h =>
    obtain ⟨k, h⟩ := h
    refine ⟨r * k, ?_⟩
    rw [map_smul, mul_smul, ← smul_sub]
    exact Submodule.smul_mem _ r h

/-- Without uprights every word of rungs is empty. -/
theorem word_eq_nil (w : List (Rung 0)) : w = [] := by
  rcases w with _ | ⟨l, w⟩
  · rfl
  · exact l.step.2.elim0

/-- Without uprights a foam with parameter zero that is not zero has degree zero. -/
theorem degree_eq_zero (a : FoamZeroDiagrams 0) {f g : a ⟶ a} {n : ℤ} {η : f ⟶ g}
    (h : η ∈ Bicategory.Grading.deg f g n) (hη : η ≠ 0) : n = 0 := by
  by_contra hn
  obtain ⟨ρ, hρ, hd, rfl⟩ := (mem_grading_deg_iff Gen.degree
    (fun x u v ρ h _ => relationsZero_homogeneous x u v ρ h)).1 h
  refine hη (cell_eq_zero_iff.2 ?_)
  obtain ⟨u, hu⟩ := f
  obtain ⟨v, hv⟩ := g
  obtain rfl := word_eq_nil u
  obtain rfl := word_eq_nil v
  rcases a with ⟨_ | ℓ⟩
  · have h1 := mem_ideal_zero (m := 0) (x := none) (Or.inl (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))
      (one_mem_cells none [])
    exact mul_one ρ ▸ mul_mem_ideal_of_mem_cells' hρ h1
  · exact mem_zeroIdeal_of_degree_ne (fun j => j.elim0) hn hρ hd

/-- Without uprights, where the parameter is the only generating foam, `FoamZero` has foams from
`g` to `f` as soon as it has foams from `f` to `g`. -/
theorem foamZero_symmetric :
    ∀ (a : FoamZero 0) (f g : a ⟶ a) (η : f ⟶ g), η ≠ 0 → ∃ θ : g ⟶ f, θ ≠ 0 := by
  classical
  intro a f g η hη
  obtain ⟨i, j, hij⟩ : ∃ i j, η i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hη (funext fun i => funext fun j => h i j)
  have hs := degree_eq_zero _ (η i j).2 fun e => hij (Subtype.ext e)
  have he : g.X j = f.X i := Bicategory.Shifted.Hom.ext
    (Subtype.ext ((word_eq_nil _).trans (word_eq_nil _).symm)) (sub_eq_zero.1 hs).symm
  refine ⟨fun j' i' => if h : j' = j ∧ i' = i then
    eqToHom (by rw [h.1, h.2]; exact he) else 0, fun e => hij ?_⟩
  have e' := congrFun (congrFun e j) i
  simp only [dif_pos, and_self] at e'
  have e1 : η i j = η i j ≫ eqToHom he ≫ eqToHom he.symm := by simp
  rw [e1, show eqToHom he = 0 from e']
  simp

/-- **The direction of a shift in `Foam`.** Without uprights the parameter is a foam from `1{4}` to
`1{0}`, and nothing goes from `1{0}` to `1{4}`. -/
theorem parameter_direction :
    let o : FoamDiagrams 0 := PresentedBicategory.mk (some fun j => j.elim0)
    let A : Foam 0 := (⟨o⟩ : Bicategory.Shifted _)
    let F (s : ℤ) : A ⟶ A := ⟨PUnit, fun _ => Bicategory.Shifted.shift (𝟙 o) s⟩
    (∃ η : F 4 ⟶ F 0, η ≠ 0) ∧ ∀ η : F 0 ⟶ F 4, η = 0 := by
  let ℓ : Labels 0 := fun j => j.elim0
  let o : FoamDiagrams 0 := PresentedBicategory.mk (some ℓ)
  refine ⟨⟨fun _ _ => ⟨cell (𝟙 o) (𝟙 o) (foamCell (some ℓ) [] .param [])
    (foamCell_mem_cells [] .param []), mk_mem_grading_deg Gen.degree
      (fun x u v ρ h _ => relations_homogeneous x u v ρ h) _ param_mem⟩, fun h => ?_⟩,
    fun θ => funext fun i => funext fun j => Subtype.ext ?_⟩
  · have e : foamCell (some ℓ) [] .param [] ∈ foamIdeal (some ℓ) [] [] :=
      mem_of_cell_eq_zero (f := 𝟙 o) (g := 𝟙 o)
        (congrArg Subtype.val (congrFun (congrFun h PUnit.unit) PUnit.unit))
    have := (Colouring.aeval_param_mem_foamIdeal_iff (ℓ := ℓ)
      (f := (Polynomial.X : Polynomial ℤ))).1
    rw [Polynomial.aeval_X] at this
    exact Polynomial.X_ne_zero (this e)
  · obtain ⟨ρ, hρ, hd, e⟩ := (mem_grading_deg_iff Gen.degree
      (fun x u v ρ h _ => relations_homogeneous x u v ρ h)).1 (θ i j).2
    exact e ▸ cell_eq_zero_iff.2 (mem_foamIdeal_of_degree_neg (by norm_num) hρ hd)

/-- So in `Foam` there can be a foam one way and none back. -/
theorem foam_not_symmetric :
    ∃ (a : Foam 0) (f g : a ⟶ a) (η : f ⟶ g), η ≠ 0 ∧ ∀ θ : g ⟶ f, θ = 0 :=
  let ⟨⟨η, h⟩, h'⟩ := parameter_direction
  ⟨_, _, _, η, h, h'⟩

/-- So is its square, which is not itself one of the relations. -/
theorem param_sq_zero (x : Option (Labels m)) :
    FoamZero.Equal x [] [] ⟨foamCell x [] .param [] * foamCell x [] .param [],
      mul_mem_cells (foamCell_mem_cells [] .param []) (foamCell_mem_cells [] .param [])⟩ 0 := by
  have h := param_zero (m := m) x
  simp only [FoamZero.Equal, ZeroMemClass.coe_zero, sub_zero] at h ⊢
  exact mul_mem_ideal_of_mem_cells h (foamCell_mem_cells [] .param [])

/-- The labels `1, 1` of two uprights. -/
abbrev thinPair : Labels 2 := ![1, 1]

/-- A dot between two uprights labelled `1` is not zero. -/
theorem dot_ne_zero :
    cell (𝟙 (PresentedBicategory.mk (some thinPair) : FoamDiagrams 2)) (𝟙 _)
      (foamCell (some thinPair) [] (.dot 0) []) (foamCell_mem_cells [] (.dot 0) []) ≠ 0 := by
  intro e
  have hmem : foamCell (some thinPair) [] (.dot 0) [] ∈ foamIdeal (some thinPair) [] [] :=
    mem_of_cell_eq_zero
      (f := 𝟙 (PresentedBicategory.mk (some thinPair) : FoamDiagrams 2)) (g := 𝟙 _) e
  obtain ⟨R, hR⟩ := Colouring.exists_fits thinPair
  have hs : IsPath Colouring.fits Colouring.rungMove (some thinPair)
      ([] ++ (Piece.dot 0 : Piece 2 _ _).dom ++ []) [R] := ⟨⟨R, rfl⟩, R, rfl, hR⟩
  refine Colouring.notMem_ideal_of_pathOp_ne_zero Colouring.genericVar_ne
    Colouring.genericVar_add hs ?_ hmem
  have e₂ : labelOp (Colouring.pieceOp Colouring.genericVar) 0 0 (Piece.dot 0)
      (Finsupp.single [R] 1) =
        Colouring.dotValue Colouring.genericVar R 0 • Finsupp.single [R] 1 :=
    Colouring.labelOp_dot_piece (pre := []) (post := []) 0 rfl rfl
  rw [Colouring.pathOp_foamCell _ hs]
  simp only [List.length_nil]
  rw [e₂, Finsupp.smul_single, Ne, Finsupp.single_eq_zero, smul_eq_mul, mul_one]
  have hn : Colouring.number R 0 = 1 := by
    have e := congrFun (Option.some.inj hR) 0
    have := congrArg Fin.val e
    simpa [Colouring.labels_val, thinPair] using this.symm
  simp only [Colouring.dotValue, hn, ↓reduceIte]
  split_ifs <;> simp [Colouring.genericVar, RatFunc.X_ne_zero]

/-- With the parameter free, two dots on a facet labelled `1` are the parameter as a 2-morphism. -/
theorem cell_two_dots :
    cell (𝟙 (PresentedBicategory.mk (some thinPair) : FoamDiagrams 2)) (𝟙 _)
        (foamCell (some thinPair) [] (.dot 0) [] * foamCell (some thinPair) [] (.dot 0) [])
        (mul_mem_cells (foamCell_mem_cells [] (.dot 0) []) (foamCell_mem_cells [] (.dot 0) [])) =
      cell (𝟙 _) (𝟙 _) (foamCell (some thinPair) [] .param []) (foamCell_mem_cells [] .param []) :=
  cell_eq_cell_iff.2 (mem_foamIdeal
    (Or.inr (Or.inl (LocalRelation.two_dots 0 thinPair rfl rfl)))
    (sub_mem (mul_mem_cells (foamCell_mem_cells [] (.dot 0) []) (foamCell_mem_cells [] (.dot 0) []))
      (foamCell_mem_cells [] .param [])))

/-- A dot has degree `2` and not `-2`: it is no foam of degree zero from `W{0}` to `W{2}`. -/
theorem dot_shift_not :
    cell (𝟙 (PresentedBicategory.mk (some thinPair) : FoamDiagrams 2)) (𝟙 _)
        (foamCell (some thinPair) [] (.dot 0) []) (foamCell_mem_cells [] (.dot 0) []) ∉
      Bicategory.Grading.deg
        (𝟙 (PresentedBicategory.mk (some thinPair) : FoamDiagrams 2)) (𝟙 _) ((0 : ℤ) - 2) :=
  fun h =>
  dot_ne_zero (Bicategory.Grading.eq_zero_of_mem_of_mem (m := (2 : ℤ) - 0) (n := (0 : ℤ) - 2)
    (by norm_num) (dot_shift thinPair 0) h)

/-- A foam that is zero as a 2-morphism with parameter zero is equal to zero. -/
theorem equal_of_cell_eq_zero {a b : FoamZeroDiagrams m} {f g : a ⟶ b} {ρ : Cell m}
    {h : ρ ∈ cells ℤ Rung.act Gen.reg Gen.dom Gen.cod a.as f.1 g.1}
    (e : cell f g ρ h = 0) : FoamZero.Equal a.as f.1 g.1 ⟨ρ, h⟩ 0 := by
  simpa [FoamZero.Equal] using cell_eq_zero_iff.1 e

/-- The empty ladder on `2, 0`, with parameter zero. -/
abbrev birthSource :
    (PresentedBicategory.mk (some closedPair) : FoamZeroDiagrams 2) ⟶
      PresentedBicategory.mk (some closedPair) :=
  homMk [] rfl

/-- The two rungs of a circle in the sheet `2, 0`, with parameter zero. -/
abbrev birthTarget :
    (PresentedBicategory.mk (some closedPair) : FoamZeroDiagrams 2) ⟶
      PresentedBicategory.mk (some closedPair) :=
  homMk [.single ((1, 0) : Step 2), .single (-1, 0)] (by decide)

/-- The birth of a circle in the sheet `2, 0` has degree `-1` and not `1`, also with parameter
zero. -/
theorem create_degree_not :
    ∀ (h : foamCell (some closedPair) [] (.create ((1, 0) : Step 2)) [] ∈
        cells ℤ Rung.act Gen.reg Gen.dom Gen.cod (some closedPair) []
          [.single ((1, 0) : Step 2), .single (-1, 0)]),
      cell (f := birthSource) (g := birthTarget)
          (foamCell (some closedPair) [] (.create ((1, 0) : Step 2)) []) h ∉
        Bicategory.Grading.deg birthSource birthTarget (1 : ℤ) := by
  intro h hdeg
  have hmem := mk_mem_grading_deg (R := relationsZero (m := 2)) Gen.degree
    (fun x u v ρ h _ => relationsZero_homogeneous x u v ρ h)
    (f := birthSource) (g := birthTarget) h create_mem
  have hz := Bicategory.Grading.eq_zero_of_mem_of_mem (n := (1 : ℤ)) (by decide) hmem hdeg
  have hc : FoamZero.Equal (some closedPair) [] [.single ((1, 0) : Step 2), .single (-1, 0)]
      ⟨foamCell (some closedPair) [] (.create ((1, 0) : Step 2)) [], h⟩ 0 :=
    equal_of_cell_eq_zero (f := birthSource) (g := birthTarget) hz
  have hs := (sphere_values (m := 2) 0 closedPair rfl rfl).2
  simp only [FoamZero.Equal, ZeroMemClass.coe_zero, sub_zero] at hc hs
  refine one_not_equal.1 ?_
  have hd := foamCell_mem_cells (x := some closedPair) [] (Piece.rungDot ((1, 0) : Step 2))
    [.single (Step.reverse (1, 0))]
  have hn := foamCell_mem_cells (x := some closedPair) [] (Piece.annihilate ((1, 0) : Step 2)) []
  have h1 := mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells hc hd) hn
  simp only [FoamZero.Equal, ZeroMemClass.coe_zero, sub_zero]
  simpa using sub_mem h1 hs

/-- The identity of a word as a combination of foams. -/
abbrev idCell (x : Option (Labels m)) (u : List (Rung m)) : foamCells x u u :=
  ⟨1, one_mem_cells x u⟩

/-- No multiple of an empty foam vanishes, whatever the labels. -/
theorem smul_one_not_equal (ℓ : Labels m) {n : ℤ} (hn : n ≠ 0) :
    ¬FoamZero.Equal (some ℓ) [] [] (n • idCell (some ℓ) []) 0 := by
  intro h
  simp only [FoamZero.Equal, ZeroMemClass.coe_zero, sub_zero, SetLike.val_smul] at h
  obtain ⟨_, ⟨γ, hγ, rfl⟩, i, hi, e⟩ := Submodule.mem_sup.1 (mem_paramMultiples_of_mem_ideal h)
  rw [LinearMap.mulLeft_apply, paramAt, whisk_nil] at e
  have hR : ∀ a u v ρ, ρ ∈ relations (m := m) a u v → ρ ∈ cells ℤ Rung.act Gen.reg Gen.dom Gen.cod
      a u v → ∃ k, ρ ∈ degreePart k := fun a u v ρ hρ _ => relations_homogeneous a u v ρ hρ
  have hP : foamCell (some ℓ) [] .param [] ∈ foamCells (some ℓ) ([] : List (Rung m)) [] :=
    foamCell_mem_of_eq rfl rfl
  have hz : PresentedBicategory.proj ℤ Gen.degree 0 (foamCell (some ℓ) [] .param [] * γ) ∈
      foamIdeal (some ℓ) [] [] := by
    clear e
    induction hγ using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨d, hd, rfl⟩ := ha
      rw [proj_of_mem (mul_mem_homogeneousPart param_mem (prod_mem_homogeneousPart d))]
      split_ifs with hk
      · exact mul_mem_ideal_of_mem_cells' hP (mem_foamIdeal_of_degree_neg (by omega)
          (prod_mem_cells hd) (prod_mem_homogeneousPart d))
      · exact zero_mem _
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add, map_add]; exact add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm, map_smul]; exact Submodule.smul_mem _ r ha
  have hi0 := proj_mem_ideal Gen.degree hR hi 0
  have e0 := congrArg (PresentedBicategory.proj ℤ Gen.degree 0) e
  rw [map_add, proj_of_mem (smul_one_mem n), if_pos rfl] at e0
  obtain ⟨R, hR'⟩ := Colouring.exists_fits ℓ
  have hs : IsPath Colouring.fits Colouring.rungMove (some ℓ) ([] : List (Rung m)) [R] :=
    ⟨⟨R, rfl⟩, R, rfl, hR'⟩
  exact Colouring.smul_one_notMem_relations hs hn (e0 ▸ add_mem hz hi0)

/-- A circle without dots in a sheet is `1` if no facet there is labelled `2`, and `-1` if
one is. -/
theorem bubble_sign (a : Step 2) (ℓ : Labels 2) (h : (ℓ a.target : ℕ) = ℓ a.source + 1) :
    let e : ℤ := if (ℓ a.target : ℕ) = 2 then -1 else 1
    let B : foamCells (some ℓ) [] [] :=
      ⟨foamCell (some ℓ) [] (.create a) [] * foamCell (some ℓ) [] (.annihilate a) [],
        mul_mem_cells (foamCell_mem_cells [] (.create a) [])
          (foamCell_mem_cells [] (.annihilate a) [])⟩
    FoamZero.Equal (some ℓ) [] [] B (e • idCell _ _) ∧
      ¬FoamZero.Equal (some ℓ) [] [] B (-e • idCell _ _) := by
  intro e B
  have he : digonSign a ℓ = e := by
    simp only [e]
    clear B e
    revert a ℓ
    decide
  have hB := mem_ideal_zero (x := some ℓ) (Or.inl (Or.inr (Or.inl
    (LocalRelation.bubble (x := some ℓ) a ℓ rfl h))))
    (sub_mem (mul_mem_cells (foamCell_mem_cells [] (.create a) [])
      (foamCell_mem_cells [] (.annihilate a) [])) (Submodule.smul_mem _ _ (one_mem_cells _ _)))
  rw [he] at hB
  refine ⟨hB, fun h' => smul_one_not_equal ℓ (n := 2 * e) ?_ ?_⟩
  · simp only [e]; split_ifs <;> norm_num
  · simp only [FoamZero.Equal, ZeroMemClass.coe_zero, sub_zero, SetLike.val_smul, B] at h' ⊢
    convert sub_mem h' hB using 1
    rw [neg_smul, two_mul, add_smul]
    abel

/-- The neck between two such sheets is cut with the same sign. -/
theorem tube_sign (a : Step 2) (ℓ : Labels 2) (h : (ℓ a.target : ℕ) = ℓ a.source + 1) :
    let e : ℤ := if (ℓ a.target : ℕ) = 2 then -1 else 1
    FoamZero.Equal (some ℓ) [.single a, .single a.reverse] [.single a, .single a.reverse]
      ⟨foamCell (some ℓ) [] (.annihilate a) [] * foamCell (some ℓ) [] (.create a) [],
        mul_mem_cells (foamCell_mem_cells [] (.annihilate a) [])
          (foamCell_mem_cells [] (.create a) [])⟩ (e • idCell _ _) := by
  intro e
  have he : digonSign a ℓ = e := by
    simp only [e]
    clear e
    revert a ℓ
    decide
  rw [← he]
  exact mem_ideal_zero (x := some ℓ) (Or.inl (Or.inr (Or.inl
    (LocalRelation.tube (x := some ℓ) a ℓ rfl h))))
    (sub_mem (mul_mem_cells (foamCell_mem_cells [] (.annihilate a) [])
      (foamCell_mem_cells [] (.create a) [])) (Submodule.smul_mem _ _ (one_mem_cells _ _)))

/-- A neck in the sheet `2` is the sum of the two caps with a dot on the right. -/
theorem neck_value (a : Step m) (ℓ : Labels m) (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    let N := foamCell (some ℓ) [] (.annihilate a) []
    let C := foamCell (some ℓ) [] (.create a) []
    let D := foamCell (some ℓ) [.single a] (.dot a.right) [.single a.reverse]
    FoamZero.Equal (some ℓ) [.single a, .single a.reverse] [.single a, .single a.reverse]
      (idCell _ _) ⟨N * C * D + D * N * C,
        add_mem (mul_mem_cells (mul_mem_cells (foamCell_mem_cells [] (.annihilate a) [])
            (foamCell_mem_cells [] (.create a) []))
            (foamCell_mem_cells [.single a] (.dot a.right) [.single a.reverse]))
          (mul_mem_cells (mul_mem_cells
              (foamCell_mem_cells [.single a] (.dot a.right) [.single a.reverse])
            (foamCell_mem_cells [] (.annihilate a) []))
            (foamCell_mem_cells [] (.create a) []))⟩ := by
  intro N C D
  have h := neg_mem (foamIdeal_le_zeroIdeal (neck_right hs ht))
  rwa [neg_sub] at h

/-- On the facets of a circle in a sheet `2, 0` a handle is twice a dot. -/
theorem handle_mem :
    let F {s t} (p : Piece 2 s t) := foamCell (some closedPair) [.single (1, 0)] p [.single (-1, 0)]
    F (.create (1, 0)) * F (.annihilate (1, 0)) - (2 : ℤ) • F (.dot 1) ∈
      foamIdeal (some closedPair) [.single (1, 0), .single (-1, 0)]
        [.single (1, 0), .single (-1, 0)] := by
  intro F
  let a : Step 2 := (1, 0)
  have hact : wordAct Rung.act [Rung.single a.reverse] (some closedPair) = some thinPair := by
    decide
  have hd : ∀ j, foamCell (some thinPair) [] (.dot j) [] ∈ foamCells (some thinPair) [] [] :=
    fun j => foamCell_mem_cells [] (.dot j) []
  have h₁ := mem_foamIdeal (Or.inr (Or.inl
    (LocalRelation.saddle (x := some thinPair) a thinPair rfl rfl rfl)))
    (sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
      (sub_mem (hd _) (hd _)))
  have h₂ := mem_foamIdeal (Or.inr (Or.inl
    (LocalRelation.dot_slide_target (x := some thinPair) a thinPair rfl rfl)))
    (add_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
  rw [← hact] at h₁ h₂
  have w₁ := whisk_mem_ideal (R := relations) (a := some closedPair) [Rung.single a]
    [Rung.single a.reverse] h₁
  have w₂ := whisk_mem_ideal (R := relations) (a := some closedPair) []
    [Rung.single a.reverse] h₂
  simp only [map_sub, map_add, map_mul, whisk_foamCell, List.nil_append, List.append_nil] at w₁ w₂
  have w := add_mem (sub_mem w₁ w₂) (rightDot_lower (a := a) (ℓ := closedPair) rfl rfl)
  rw [Units.val_one, one_smul] at w
  let R := foamCell (some closedPair) [] (.rungDot a) [.single a.reverse]
  have e : F (.create a) * F (.annihilate a) - (2 : ℤ) • F (.dot 1) =
      F (.create a) * F (.annihilate a) - (F (.dot 1) - F (.dot 0)) - (R + F (.dot 0)) +
        (R - F (.dot 1)) := by
    rw [two_smul]
    abel
  rw [e]
  exact w

/-- The handle on the facets of a circle is twice a dot: the torus over `2, 0` is `2`. -/
theorem torus_value :
    let a : Step 2 := (1, 0)
    FoamZero.Equal (some closedPair) [] []
      ⟨foamCell (some closedPair) [] (.create a) [] *
        (foamCell (some closedPair) [.single a] (.create a) [.single a.reverse] *
          foamCell (some closedPair) [.single a] (.annihilate a) [.single a.reverse]) *
        foamCell (some closedPair) [] (.annihilate a) [],
        mul_mem_cells (mul_mem_cells (foamCell_mem_cells [] (.create a) [])
          (mul_mem_cells (foamCell_mem_cells [.single a] (.create a) [.single a.reverse])
            (foamCell_mem_cells [.single a] (.annihilate a) [.single a.reverse])))
          (foamCell_mem_cells [] (.annihilate a) [])⟩
      ((2 : ℤ) • idCell _ _) := by
  intro a
  have hc : foamCell (some closedPair) [] (.create a) [] ∈
      foamCells (some closedPair) [] [.single a, .single a.reverse] := foamCell_mem_of_eq rfl rfl
  have hn : foamCell (some closedPair) [] (.annihilate a) [] ∈
      foamCells (some closedPair) [.single a, .single a.reverse] [] := foamCell_mem_of_eq rfl rfl
  let F {s t} (p : Piece 2 s t) := foamCell (some closedPair) [.single a] p [.single a.reverse]
  let C := foamCell (some closedPair) [] (.create a) []
  let N := foamCell (some closedPair) [] (.annihilate a) []
  have e : C * (F (.create a) * F (.annihilate a)) * N - (2 : ℤ) • 1 =
      C * (F (.create a) * F (.annihilate a) - (2 : ℤ) • F (.dot 1)) * N +
        (2 : ℤ) • (C * F (.dot 1) * N - 1) := by
    noncomm_ring
  refine foamIdeal_le_zeroIdeal ?_
  show C * (F (.create a) * F (.annihilate a)) * N - (2 : ℤ) • 1 ∈ foamIdeal (some closedPair) [] []
  rw [e]
  exact add_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hc handle_mem) hn)
    (Submodule.smul_mem _ _ (dottedDigon_right (a := a) (ℓ := closedPair) rfl rfl))

/-- A class is a multiple of the identity when the difference is a relation. -/
theorem cell_eq_smul_id {R : Option (Labels m) → List (Rung m) → List (Rung m) → Set (Cell m)}
    {a : PresentedBicategory ℤ (Rung.act (m := m)) Gen.reg Gen.dom Gen.cod R} {ρ : Cell m}
    (hρ : ρ ∈ cells ℤ Rung.act Gen.reg Gen.dom Gen.cod a.as (𝟙 a : a ⟶ a).1 (𝟙 a : a ⟶ a).1)
    (j : ℤ) :
    cell (𝟙 a) (𝟙 a) ρ hρ = j • 𝟙 (𝟙 a) ↔
      ρ - j • 1 ∈ ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod R a.as [] [] := by
  rw [id_eq_cell, ← int_smul_eq_zsmul (inferInstance : Module ℤ (𝟙 a ⟶ 𝟙 a)) j]
  exact (Iff.of_eq (congrArg (_ = ·) (cell_smul (f := 𝟙 a) (g := 𝟙 a) j
    (one_mem_cells a.as [])).symm)).trans cell_eq_cell_iff

/-- Endomorphisms of the identity of `2, 0` are exactly the integers. -/
theorem end_closed (a : FoamZeroDiagrams 2) (h : a.as = some closedPair) (η : 𝟙 a ⟶ 𝟙 a) :
    ∃! k : ℤ, η = k • 𝟙 (𝟙 a) := by
  obtain ⟨ρ, hρ, rfl⟩ := exists_cell η
  have hρ' : ρ ∈ foamCells a.as [] [] := hρ
  rw [h] at hρ'
  obtain ⟨k, hk⟩ := exists_smul_one (ℓ := closedPair) (by decide) hρ'
  rw [← h] at hk
  have e := cell_eq_smul_id (R := relationsZero) (a := a) hρ
  refine ⟨k, (e k).2 hk, fun j hj => ?_⟩
  by_contra hne
  refine smul_one_not_equal closedPair (sub_ne_zero.2 hne) ?_
  simp only [FoamZero.Equal, ZeroMemClass.coe_zero, sub_zero, SetLike.val_smul]
  rw [sub_smul, ← h]
  have := sub_mem hk ((e j).1 hj)
  rwa [sub_sub_sub_cancel_left] at this

/-- The cup of a circle over `2, 0`. -/
abbrev cup : foamCells (some closedPair) [] [.single ((1, 0) : Step 2), .single (-1, 0)] :=
  ⟨foamCell (some closedPair) [] (.create ((1, 0) : Step 2)) [],
    foamCell_mem_cells [] (.create ((1, 0) : Step 2)) []⟩

/-- The cup with a dot on the right upright. -/
abbrev dottedCup : foamCells (some closedPair) [] [.single ((1, 0) : Step 2), .single (-1, 0)] :=
  ⟨foamCell (some closedPair) [] (.create ((1, 0) : Step 2)) [] *
      foamCell (some closedPair) [.single ((1, 0) : Step 2)] (.dot 1) [.single (-1, 0)],
    mul_mem_cells (foamCell_mem_cells [] (.create ((1, 0) : Step 2)) [])
      (foamCell_mem_cells [.single ((1, 0) : Step 2)] (.dot 1) [.single (-1, 0)])⟩

/-- The foams from nothing to a circle over `2, 0` are freely spanned by the cup and the dotted
cup. -/
theorem circle_hom
    (c : foamCells (some closedPair) [] [.single ((1, 0) : Step 2), .single (-1, 0)]) :
    ∃! k : ℤ × ℤ, FoamZero.Equal _ _ _ c (k.1 • cup + k.2 • dottedCup) := by
  simp only [FoamZero.Equal, Submodule.coe_add, SetLike.val_smul, cup, dottedCup]
  obtain ⟨c, hc⟩ := c
  set a : Step 2 := (1, 0)
  set C := foamCell (some closedPair) [] (.create a) []
  set D := foamCell (some closedPair) [.single a] (.dot 1) [.single (-1, 0)]
  set N := foamCell (some closedPair) [] (.annihilate a) []
  have hC : C ∈ foamCells (some closedPair) [] [.single a, .single (-1, 0)] :=
    foamCell_mem_of_eq rfl rfl
  have hN : N ∈ foamCells (some closedPair) [.single a, .single (-1, 0)] [] :=
    foamCell_mem_of_eq rfl rfl
  have hD : D ∈ foamCells (some closedPair) [.single a, .single (-1, 0)]
      [.single a, .single (-1, 0)] := foamCell_mem_of_eq rfl rfl
  have h02 : ∀ j, closedPair j = 0 ∨ closedPair j = 2 := by decide
  have hsn : N * C * D + D * N * C - 1 ∈
      zeroIdeal (some closedPair) [.single a, .single (-1, 0)] [.single a, .single (-1, 0)] :=
    foamIdeal_le_zeroIdeal (neck_right (a := a) rfl rfl)
  have hdd : C * D * N - 1 ∈ zeroIdeal (some closedPair) [] [] :=
    foamIdeal_le_zeroIdeal (dottedDigon_right (a := a) rfl rfl)
  have hs : C * N ∈ zeroIdeal (some closedPair) [] [] :=
    foamIdeal_le_zeroIdeal (mem_foamIdeal (Or.inr (Or.inl
      (LocalRelation.bubble_two a closedPair rfl rfl rfl))) (mul_mem_cells hC hN))
  obtain ⟨k₁, hk₁⟩ := exists_smul_one h02 (mul_mem_cells (mul_mem_cells hc hD) hN)
  obtain ⟨k₂, hk₂⟩ := exists_smul_one h02 (mul_mem_cells hc hN)
  have hex : c - (k₁ • C + k₂ • (C * D)) ∈
      zeroIdeal (some closedPair) [] [.single a, .single (-1, 0)] := by
    have : _ ∈ zeroIdeal (some closedPair) [] [.single a, .single (-1, 0)] :=
      sub_mem (add_mem (mul_mem_ideal_of_mem_cells hk₁ hC)
      (mul_mem_ideal_of_mem_cells hk₂ (mul_mem_cells hC hD)))
      (mul_mem_ideal_of_mem_cells' hc hsn)
    convert this using 1
    simp only [sub_mul, smul_mul_assoc, one_mul, mul_sub, mul_add, mul_one, ← mul_assoc]
    abel
  refine ⟨(k₁, k₂), hex, fun j hj => ?_⟩
  have hd : (j.1 - k₁) • C + (j.2 - k₂) • (C * D) ∈
      zeroIdeal (some closedPair) [] [.single a, .single (-1, 0)] := by
    convert sub_mem hex hj using 1
    simp only [sub_smul]
    abel
  have z₂ : (j.2 - k₂) • (1 : Cell 2) ∈ zeroIdeal (some closedPair) [] [] := by
    have : _ ∈ zeroIdeal (some closedPair) [] [] :=
      sub_mem (sub_mem (mul_mem_ideal_of_mem_cells hd hN)
        (Submodule.smul_mem _ (j.1 - k₁) hs)) (Submodule.smul_mem _ (j.2 - k₂) hdd)
    convert this using 1
    simp only [add_mul, smul_mul_assoc]
    module
  have e₂ : j.2 = k₂ := by
    by_contra hne
    exact smul_one_not_equal closedPair (sub_ne_zero.2 hne)
      (show (j.2 - k₂) • (1 : Cell 2) - 0 ∈ zeroIdeal (some closedPair) [] [] by rwa [sub_zero])
  have z₁ : (j.1 - k₁) • (1 : Cell 2) ∈ zeroIdeal (some closedPair) [] [] := by
    have hd' : (j.1 - k₁) • C ∈ zeroIdeal (some closedPair) [] [.single a, .single (-1, 0)] := by
      simpa [e₂] using hd
    have : _ ∈ zeroIdeal (some closedPair) [] [] :=
      sub_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells hd' hD) hN)
        (Submodule.smul_mem _ (j.1 - k₁) hdd)
    convert this using 1
    simp only [smul_mul_assoc]
    module
  refine Prod.ext ?_ e₂
  by_contra hne
  exact smul_one_not_equal closedPair (sub_ne_zero.2 hne)
    (show (j.1 - k₁) • (1 : Cell 2) - 0 ∈ zeroIdeal (some closedPair) [] [] by rwa [sub_zero])


/-- Every ladder that leaves the labels `0`, `1`, `2` is a zero 1-morphism. -/
theorem isZero_of_target_none {a b : FoamZeroDiagrams m} (h : b.as = none) (f : a ⟶ b) :
    Limits.IsZero f :=
  isZero_of_act_eq_none (R := relationsZero) (fun _ _ _ _ h => Or.inl h) f h

/-- A rung moves units between two uprights, so it keeps the sum of the labels. -/
theorem sum_act {l : Rung m} {ℓ ℓ' : Labels m} (h : l.act (some ℓ) = some ℓ') :
    ∑ j, (ℓ' j : ℕ) = ∑ j, (ℓ j : ℕ) := by
  simp only [Rung.act] at h
  split_ifs at h with hl
  obtain rfl := Option.some.inj h
  have hne := l.step.source_ne_target
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ l.step.source),
    ← Finset.sum_erase_add _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ l.step.target⟩)]
  conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ l.step.source),
    ← Finset.sum_erase_add _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ l.step.target⟩)]
  rw [Finset.sum_congr rfl (g := fun j => (ℓ j : ℕ)) fun j hj => by
    have h1 := (Finset.mem_erase.1 hj).1
    have h2 := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
    simp [Function.update_of_ne h1, Function.update_of_ne h2]]
  simp [Function.update_of_ne hne, Function.update_self]
  omega

/-- **The source's 2-category for one `N`.**  Ladders join only sequences with the same sum, so the
sequences of sum `N` with the zero object make a full sub-2-category. -/
theorem hom_sum_eq {k : Type} [CommRing k] {a b : FoamDiagrams m k} {ℓ ℓ' : Labels m}
    (ha : a.as = some ℓ) (hb : b.as = some ℓ') (f : a ⟶ b) :
    ∑ j, (ℓ' j : ℕ) = ∑ j, (ℓ j : ℕ) := by
  obtain ⟨w, hw⟩ := f
  rw [ha, hb] at hw
  clear ha hb
  induction w generalizing ℓ' with
  | nil => rw [Option.some.inj hw]
  | cons l w ih =>
    rw [wordAct_cons] at hw
    rcases hμ : wordAct Rung.act w (some ℓ) with _ | μ
    · simp [hμ] at hw
    · rw [hμ] at hw
      exact (sum_act hw).trans (ih hμ)

/-- The zero object is among the objects: some identity 1-morphism has no nonzero foam. -/
theorem exists_zero_object : ∃ a : FoamDiagrams 0, ∀ η : 𝟙 a ⟶ 𝟙 a, η = 0 :=
  ⟨PresentedBicategory.mk none, fun η =>
    (isZero_of_act_eq_none (R := relations) (fun _ _ _ _ h => h) _ rfl).eq_of_src η 0⟩

/-- In the additive category circles and digons go: a circle in a sheet labelled `2` is the sum
of the two shifts of the empty ladder, and a digon on one upright labelled `1` is that upright. -/
theorem circle_and_digon_reduce (t : ℤ) :
    have hu : wordAct Rung.act [.single ((1, 0) : Step 2), .single (-1, 0)] (some ![2, 0]) =
      some ![2, 0] := by decide
    have hv : wordAct Rung.act [.single ((1, 0) : Step 2), .single (-1, 0)] (some ![1, 0]) =
      some ![1, 0] := by decide
    haveI := Limits.hasBinaryBiproducts_of_finite_biproducts
      (FoamZero.obj 2 (some ![2, 0]) ⟶ FoamZero.obj 2 (some ![2, 0]))
    Nonempty (FoamZero.web [.single ((1, 0) : Step 2), .single (-1, 0)] t hu ≅
        FoamZero.web [] (t - 1) rfl ⊞ FoamZero.web [] (t + 1) rfl) ∧
      Nonempty (FoamZero.web [.single ((1, 0) : Step 2), .single (-1, 0)] t hv ≅
        FoamZero.web [] t rfl) :=
  ⟨(splitsTwo_circle rfl rfl).nonempty_webIso t, (ladderIso_tube (by decide)).nonempty_webIso t⟩

section

open FurtherTheory.PresentedBaseChange

/-- The relations of foams are combinations of foams between their two ladders. -/
theorem mem_cells_of_mem_relations {x : Option (Labels m)} {u v : List (Rung m)} {ρ : Cell m}
    (h : ρ ∈ relations x u v) : ρ ∈ foamCells x u v := by
  rcases h with h | h | ⟨rfl, rfl, rfl, rfl⟩
  · exact FoamSanity.isotopyRelation_mem_cells h
  · exact FoamSanity.localRelation_mem_cells h
  · exact one_mem_cells _ _

/-- The relations over `k` are the integral ones. -/
theorem relationsOver_eq (k : Type) [CommRing k] :
    relationsOver k (Rung.act (m := m)) Gen.reg Gen.dom Gen.cod relations = relations := by
  funext x u v
  exact (congrArg (toRing k '' ·) (Set.ext fun ρ =>
    and_iff_left_of_imp mem_cells_of_mem_relations)).trans FurtherTheory.Sl2Foam.image_relations

/-- The relations over `k` are the integral ones. -/
theorem relationsZeroOver_eq (k : Type) [CommRing k] :
    relationsOver k (Rung.act (m := m)) Gen.reg Gen.dom Gen.cod relationsZero = relationsZero := by
  funext x u v
  refine (congrArg (toRing k '' ·) (Set.ext fun ρ =>
    and_iff_left_of_imp ?_)).trans FurtherTheory.Sl2Foam.image_relationsZero
  rintro (h | ⟨rfl, rfl, rfl⟩)
  · exact mem_cells_of_mem_relations h
  · exact foamCell_mem_cells [] .param []

/-- **The coefficient ring.** The foams over a commutative ring `k` between two ladders are the
extension of scalars of the integral foams, and so are the foams of each degree. -/
theorem foams_over_ring (k : Type) [CommRing k] {a b : FoamDiagrams m} (f g : a ⟶ b) :
    let a' : FoamDiagrams m k := PresentedBicategory.mk a.as
    let b' : FoamDiagrams m k := PresentedBicategory.mk b.as
    let f' : a' ⟶ b' := ⟨f.1, f.2⟩
    let g' : a' ⟶ b' := ⟨g.1, g.2⟩
    letI := (FoamDiagrams m k).str.2.2.2.2.1
    ∃ φ : (f ⟶ g) →+ (f' ⟶ g'),
      (∀ (ρ : Cell m) (h : ρ ∈ cells ℤ Rung.act Gen.reg Gen.dom Gen.cod a.as f.1 g.1),
        φ (cell f g ρ h) = cell f' g' (toRing k ρ) (toRing_mem_cells h)) ∧
      IsBaseChange k φ.toIntLinearMap ∧
      ∀ n : ℤ, (Bicategory.Grading.deg f' g' n : Set (f' ⟶ g')) =
        Submodule.span k (φ '' (Bicategory.Grading.deg f g n : Set (f ⟶ g))) := by
  obtain ⟨φ, h₁, h₂, h₃⟩ :=
    exists_isBaseChange (relationsOver_eq (m := m) k) Gen.degree a.as f.1 g.1
  exact ⟨φ, h₁, h₂, fun n => congrArg SetLike.coe (h₃ n)⟩

/-- The same with the parameter equal to zero. -/
theorem foamsZero_over_ring (k : Type) [CommRing k] {a b : FoamZeroDiagrams m} (f g : a ⟶ b) :
    let a' : FoamZeroDiagrams m k := PresentedBicategory.mk a.as
    let b' : FoamZeroDiagrams m k := PresentedBicategory.mk b.as
    let f' : a' ⟶ b' := ⟨f.1, f.2⟩
    let g' : a' ⟶ b' := ⟨g.1, g.2⟩
    letI := (FoamZeroDiagrams m k).str.2.2.2.2.1
    ∃ φ : (f ⟶ g) →+ (f' ⟶ g'),
      (∀ (ρ : Cell m) (h : ρ ∈ cells ℤ Rung.act Gen.reg Gen.dom Gen.cod a.as f.1 g.1),
        φ (cell f g ρ h) = cell f' g' (toRing k ρ) (toRing_mem_cells h)) ∧
      IsBaseChange k φ.toIntLinearMap ∧
      ∀ n : ℤ, (Bicategory.Grading.deg f' g' n : Set (f' ⟶ g')) =
        Submodule.span k (φ '' (Bicategory.Grading.deg f g n : Set (f ⟶ g))) := by
  obtain ⟨φ, h₁, h₂, h₃⟩ :=
    exists_isBaseChange (relationsZeroOver_eq (m := m) k) Gen.degree a.as f.1 g.1
  exact ⟨φ, h₁, h₂, fun n => congrArg SetLike.coe (h₃ n)⟩

/-- At parameter zero the foams over `k` between two ladders are a free module of finite rank, and
the rank is the same over every ring. -/
theorem exists_rank {a b : FoamZeroDiagrams m} (f g : a ⟶ b) : ∃ n : ℕ, ∀ (k : Type) [CommRing k],
    let a' : FoamZeroDiagrams m k := PresentedBicategory.mk a.as
    let b' : FoamZeroDiagrams m k := PresentedBicategory.mk b.as
    let f' : a' ⟶ b' := ⟨f.1, f.2⟩
    let g' : a' ⟶ b' := ⟨g.1, g.2⟩
    letI := (FoamZeroDiagrams m k).str.2.2.2.2.1
    Nonempty ((f' ⟶ g') ≃ₗ[k] (Fin n → k)) := by
  obtain ⟨n, ⟨e⟩⟩ := FurtherTheory.FreeFoam.exists_equiv_zero f g
  refine ⟨n, fun k _ => ?_⟩
  obtain ⟨φ, -, h, -⟩ := foamsZero_over_ring k f g
  exact ⟨(h.basis (Module.Basis.ofEquivFun e.toIntLinearEquiv)).equivFun⟩

/-- Over any ring `k` the 2-morphisms of `Foam m k` between two sums of shifted ladders are a free
`k`-module of finite rank, so over a field a vector space of finite dimension. -/
theorem free_finite_foam (k : Type) [CommRing k] {a b : Foam m k} (F G : a ⟶ b) :
    letI := (Foam m k).str.2.2.2.1
    Module.Free k (F ⟶ G) ∧ Module.Finite k (F ⟶ G) :=
  letI := (FoamDiagrams m k).str.2.2.2.2.1
  Bicategory.Shifted.free_finite_formalSums (B := FoamDiagrams m k)
    (fun r _ hx => Submodule.smul_mem _ r hx)
    (fun {a b} f g n _ hD =>
      let f₀ : (PresentedBicategory.mk a.as : FoamDiagrams m) ⟶ PresentedBicategory.mk b.as :=
        ⟨f.1, f.2⟩
      let g₀ : (PresentedBicategory.mk a.as : FoamDiagrams m) ⟶ PresentedBicategory.mk b.as :=
        ⟨g.1, g.2⟩
      free_finite_degree (relationsOver_eq k) Gen.degree (Bicategory.Grading.isInternal f₀ g₀)
        (fun _ _ => Iff.rfl) (FurtherTheory.FreeFoam.exists_equiv_deg f₀ g₀ n) hD) F G


/-- The same with vanishing parameter. -/
theorem free_finite_foamZero (k : Type) [CommRing k] {a b : FoamZero m k} (F G : a ⟶ b) :
    letI := (FoamZero m k).str.2.2.2.1
    Module.Free k (F ⟶ G) ∧ Module.Finite k (F ⟶ G) :=
  letI := (FoamZeroDiagrams m k).str.2.2.2.2.1
  Bicategory.Shifted.free_finite_formalSums (B := FoamZeroDiagrams m k)
    (fun r _ hx => Submodule.smul_mem _ r hx) (fun {a b} f g n _ hD =>
      let f₀ : (PresentedBicategory.mk a.as : FoamZeroDiagrams m) ⟶
        PresentedBicategory.mk b.as := ⟨f.1, f.2⟩
      let g₀ : (PresentedBicategory.mk a.as : FoamZeroDiagrams m) ⟶
        PresentedBicategory.mk b.as := ⟨g.1, g.2⟩
      free_finite_degree (relationsZeroOver_eq k) Gen.degree
        (Bicategory.Grading.isInternal f₀ g₀) (fun _ _ => Iff.rfl)
        (FurtherTheory.FreeFoam.exists_equiv_zero_deg f₀ g₀ n) hD) F G

/-- No scalar but `0` kills the empty foam on a sequence of labels. -/
theorem scalar_eq_zero (k : Type) [CommRing k] (ℓ : Labels m) (c : k) :
    let o : FoamZeroDiagrams m k := PresentedBicategory.mk (some ℓ)
    letI := (FoamZeroDiagrams m k).str.2.2.2.2.1
    c • 𝟙 (𝟙 o) = 0 → c = 0 := by
  intro o h
  let := (FoamZeroDiagrams m k).str.2.2.2.2.1
  let o₀ : FoamZeroDiagrams m := PresentedBicategory.mk (some ℓ)
  obtain ⟨n, hn⟩ := exists_rank (𝟙 o₀) (𝟙 o₀)
  obtain ⟨e₀⟩ := hn ℤ
  obtain ⟨e⟩ : Nonempty ((𝟙 o ⟶ 𝟙 o) ≃ₗ[k] (Fin n → k)) := hn k
  have i : Fin n := by
    rcases n with _ | n
    · have h1 : 𝟙 (𝟙 o₀) = 0 := e₀.injective (Subsingleton.elim _ _)
      exact (smul_one_not_equal ℓ one_ne_zero (by
        simpa [FoamZero.Equal] using cell_eq_zero_iff.1 h1)).elim
    · exact 0
  have hc : c • e.symm (fun _ => 1) = 0 := by
    rw [← Category.comp_id (e.symm fun _ => 1), ← Linear.comp_smul, h, Limits.comp_zero]
  simpa using congrFun (congrArg e hc) i

/-- The same with the parameter free. -/
theorem scalar_eq_zero_free (k : Type) [CommRing k] (ℓ : Labels m) (c : k) :
    let o : FoamDiagrams m k := PresentedBicategory.mk (some ℓ)
    letI := (FoamDiagrams m k).str.2.2.2.2.1
    c • 𝟙 (𝟙 o) = 0 → c = 0 := by
  intro o h
  refine scalar_eq_zero k ℓ c (cell_eq_zero_iff.2 ?_)
  exact ideal_le_of_rel_subset (fun _ _ _ _ h => Or.inl h) _ _ _ (cell_eq_zero_iff.1 h)

/-- **The zero object.** In `Foam m k` and in `FoamZero m k` an object has only one 1-morphism to
itself, up to a unique isomorphism, exactly if it is `none`. -/
theorem zero_object_iff (k : Type) [CommRing k] [Nontrivial k] (x : Option (Labels m)) :
    let a : Foam m k := (⟨PresentedBicategory.mk x⟩ : Bicategory.Shifted _)
    let b : FoamZero m k := (⟨PresentedBicategory.mk x⟩ : Bicategory.Shifted _)
    (Nonempty ((a ⟶ a) ≌ Discrete PUnit.{1}) ↔ x = none) ∧
      (Nonempty ((b ⟶ b) ≌ Discrete PUnit.{1}) ↔ x = none) := by
  refine ⟨(FurtherTheory.nonempty_formalSums_equiv_iff _).trans ⟨fun h => ?_, ?_⟩,
    (FurtherTheory.nonempty_formalSums_equiv_iff _).trans ⟨fun h => ?_, ?_⟩⟩
  · rcases x with _ | ℓ
    · rfl
    · exact (one_ne_zero (scalar_eq_zero_free k ℓ 1 ((one_smul k _).trans h))).elim
  · rintro rfl
    exact (FurtherTheory.isZero_of_absorbing (z := none) (R := relations) (fun _ => rfl)
      (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩)) (.inr rfl) _).eq_of_src _ _
  · rcases x with _ | ℓ
    · rfl
    · exact (one_ne_zero (scalar_eq_zero k ℓ 1 ((one_smul k _).trans h))).elim
  · rintro rfl
    exact (FurtherTheory.isZero_of_absorbing (z := none) (R := relationsZero) (fun _ => rfl)
      (.inl (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩))) (.inr rfl) _).eq_of_src _ _

end

/-- In `Foam` every 1-morphism between sequences with different sums is zero: the source's
2-category for one sum is a full sub-2-category. -/
theorem isZero_of_sum_ne {k : Type} [CommRing k] {a b : Foam m k} {ℓ ℓ' : Labels m}
    (ha : (Bicategory.FormalSums.as (C := Bicategory.Shifted (FoamDiagrams m k)) a).as.as = some ℓ)
    (hb : (Bicategory.FormalSums.as (C := Bicategory.Shifted (FoamDiagrams m k)) b).as.as =
      some ℓ')
    (h : ∑ j, (ℓ' j : ℕ) ≠ ∑ j, (ℓ j : ℕ)) (F : a ⟶ b) : Limits.IsZero F := by
  rw [Limits.IsZero.iff_id_eq_zero]
  funext i
  exact (h (hom_sum_eq ha hb (F.X i).1)).elim

/-- The foams of all degrees are recovered from `Foam`'s foams of degree zero: every foam is in one
way only a sum of foams from the shifts `f{n}` to `g{0}`. -/
theorem all_degrees {a b : FoamDiagrams m} (f g : a ⟶ b) :
    Function.Bijective (DirectSum.toAddMonoid fun n : ℤ =>
      ((Bicategory.Grading.deg f g (n - 0)).subtype :
        (Bicategory.Shifted.shift f n ⟶ Bicategory.Shifted.shift g 0) →+ (f ⟶ g))) := by
  have h : (fun n : ℤ => Bicategory.Grading.deg f g (n - 0)) = Bicategory.Grading.deg f g :=
    funext fun n => by rw [sub_zero]
  have hi : DirectSum.IsInternal fun n : ℤ => Bicategory.Grading.deg f g (n - 0) := by
    rw [h]
    exact Bicategory.Grading.isInternal f g
  exact hi

/-- The foams of all degrees are recovered from `FoamZero`'s foams of degree zero in the same
way. -/
theorem all_degrees_zero {a b : FoamZeroDiagrams m} (f g : a ⟶ b) :
    Function.Bijective (DirectSum.toAddMonoid fun n : ℤ =>
      ((Bicategory.Grading.deg f g (n - 0)).subtype :
        (Bicategory.Shifted.shift f n ⟶ Bicategory.Shifted.shift g 0) →+ (f ⟶ g))) := by
  have h : (fun n : ℤ => Bicategory.Grading.deg f g (n - 0)) = Bicategory.Grading.deg f g :=
    funext fun n => by rw [sub_zero]
  have hi : DirectSum.IsInternal fun n : ℤ => Bicategory.Grading.deg f g (n - 0) := by
    rw [h]
    exact Bicategory.Grading.isInternal f g
  exact hi

/-- **All degrees.** The 2-morphisms of `FoamDiagrams` between two ladders are the direct sum of the
2-morphisms of `Foam` from the shifts of the first to the second, which the source writes `HOM`. -/
theorem nonempty_hom_equiv {a b : FoamDiagrams m} (f g : a ⟶ b) :
    let A : Foam m := (⟨a⟩ : Bicategory.Shifted _)
    let B : Foam m := (⟨b⟩ : Bicategory.Shifted _)
    let F (h : a ⟶ b) (n : ℤ) : A ⟶ B := ⟨PUnit, fun _ => Bicategory.Shifted.shift h n⟩
    Nonempty ((f ⟶ g) ≃+ DirectSum ℤ fun n => F f n ⟶ F g 0) := by
  intro A B F
  let e (n : ℤ) : (F f n ⟶ F g 0) ≃+ Bicategory.Grading.deg f g (n - 0) :=
    { toFun := fun η => η PUnit.unit PUnit.unit
      invFun := fun θ _ _ => θ
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨((DFinsupp.mapRange.addEquiv e).trans (AddEquiv.ofBijective _ (all_degrees f g))).symm⟩

/-- The same with vanishing parameter. -/
theorem nonempty_hom_equiv_zero {a b : FoamZeroDiagrams m} (f g : a ⟶ b) :
    let A : FoamZero m := (⟨a⟩ : Bicategory.Shifted _)
    let B : FoamZero m := (⟨b⟩ : Bicategory.Shifted _)
    let F (h : a ⟶ b) (n : ℤ) : A ⟶ B := ⟨PUnit, fun _ => Bicategory.Shifted.shift h n⟩
    Nonempty ((f ⟶ g) ≃+ DirectSum ℤ fun n => F f n ⟶ F g 0) := by
  intro A B F
  let e (n : ℤ) : (F f n ⟶ F g 0) ≃+ Bicategory.Grading.deg f g (n - 0) :=
    { toFun := fun η => η PUnit.unit PUnit.unit
      invFun := fun θ _ _ => θ
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨((DFinsupp.mapRange.addEquiv e).trans
    (AddEquiv.ofBijective _ (all_degrees_zero f g))).symm⟩

/-- With the parameter free a circle in a sheet `2, 0` is `0` as a 2-morphism, and with one dot
it is the identity. -/
theorem free_sphere :
    let o : FoamDiagrams 2 := PresentedBicategory.mk (some closedPair)
    let a : Step 2 := (1, 0)
    cell (𝟙 o) (𝟙 o)
        (foamCell (some closedPair) [] (.create a) [] *
          foamCell (some closedPair) [] (.annihilate a) [])
        (mul_mem_cells (foamCell_mem_cells [] (.create a) [])
          (foamCell_mem_cells [] (.annihilate a) [])) = 0 ∧
      cell (𝟙 o) (𝟙 o)
        (foamCell (some closedPair) [] (.create a) [] *
          foamCell (some closedPair) [.single a] (.dot a.right) [.single a.reverse] *
          foamCell (some closedPair) [] (.annihilate a) [])
        (mul_mem_cells (mul_mem_cells (foamCell_mem_cells [] (.create a) [])
          (foamCell_mem_cells [.single a] (.dot a.right) [.single a.reverse]))
          (foamCell_mem_cells [] (.annihilate a) [])) =
      cell (𝟙 o) (𝟙 o) 1 (one_mem_cells _ _) := by
  intro o a
  exact ⟨cell_eq_zero_iff.2 (mem_foamIdeal (Or.inr (Or.inl
      (LocalRelation.bubble_two a closedPair rfl rfl rfl)))
      (mul_mem_cells (foamCell_mem_cells [] (.create a) [])
        (foamCell_mem_cells [] (.annihilate a) []))),
    cell_eq_cell_iff.2 (dottedDigon_right (a := a) (ℓ := closedPair) rfl rfl)⟩

/-- With the parameter free the neck of that circle is cut. -/
theorem free_neck :
    let o : FoamDiagrams 2 := PresentedBicategory.mk (some closedPair)
    let a : Step 2 := (1, 0)
    let f : o ⟶ o := homMk [.single a, .single a.reverse] (by decide)
    let N := foamCell (some closedPair) [] (.annihilate a) []
    let C := foamCell (some closedPair) [] (.create a) []
    let D := foamCell (some closedPair) [.single a] (.dot a.right) [.single a.reverse]
    cell f f (N * C * D + D * N * C)
        (add_mem (mul_mem_cells (mul_mem_cells (foamCell_mem_cells [] (.annihilate a) [])
            (foamCell_mem_cells [] (.create a) []))
            (foamCell_mem_cells [.single a] (.dot a.right) [.single a.reverse]))
          (mul_mem_cells (mul_mem_cells
              (foamCell_mem_cells [.single a] (.dot a.right) [.single a.reverse])
            (foamCell_mem_cells [] (.annihilate a) []))
            (foamCell_mem_cells [] (.create a) []))) =
      cell f f 1 (one_mem_cells _ _) := by
  intro o a f N C D
  exact cell_eq_cell_iff.2 (neck_right (a := a) (ℓ := closedPair) rfl rfl)

/-- With the parameter free two different ladders are isomorphic and not zero: the digon on one
upright labelled `1` and that upright. -/
theorem distinct_iso :
    ∃ (a b : FoamDiagrams 2) (f g : a ⟶ b), f ≠ g ∧ Nonempty (f ≅ g) ∧ ¬Limits.IsZero g := by
  let o : FoamDiagrams 2 := PresentedBicategory.mk (some ![1, 0])
  let f : o ⟶ o := homMk [.single ((1, 0) : Step 2), .single (-1, 0)] (by decide)
  obtain ⟨α, hα, β, hβ, h₁, h₂⟩ := ladderIso_tube (a := ((1, 0) : Step 2)) (ℓ := ![1, 0])
    (by decide)
  refine ⟨o, o, f, 𝟙 o, fun h => List.cons_ne_nil _ _ (congrArg Subtype.val h),
    ⟨⟨cell f (𝟙 o) α hα.1, cell (𝟙 o) f β hβ.1,
      (cell_comp_cell (f := f) (g := 𝟙 o) (h := f) hα.1 hβ.1).trans
        (((cell_eq_cell_iff (f := f) (g := f) (hn := one_mem_cells _ _)).2 h₁).trans
          (id_eq_cell f).symm),
      (cell_comp_cell (f := 𝟙 o) (g := f) (h := 𝟙 o) hβ.1 hα.1).trans
        (((cell_eq_cell_iff (f := 𝟙 o) (g := 𝟙 o) (hn := one_mem_cells _ _)).2 h₂).trans
          (id_eq_cell (𝟙 o)).symm)⟩⟩, fun h => ?_⟩
  have e := mem_of_cell_eq_zero (f := 𝟙 o) (g := 𝟙 o)
    ((id_eq_cell (𝟙 o)).symm.trans ((Limits.IsZero.iff_id_eq_zero _).1 h))
  refine smul_one_not_equal (![1, 0] : Labels 2) one_ne_zero ?_
  simp only [FoamZero.Equal, ZeroMemClass.coe_zero, sub_zero, one_smul]
  exact foamIdeal_le_zeroIdeal e

/-- In `Foam`, with the parameter free, a digon on one upright labelled `1` is that upright. -/
theorem free_digon_iso (t : ℤ) :
    let o : FoamDiagrams 2 := PresentedBicategory.mk (some ![1, 0])
    let A : Foam 2 := (⟨o⟩ : Bicategory.Shifted _)
    Nonempty (Bicategory.Shifted.oneSum (a := A) (b := A) (Bicategory.Shifted.shift
        (homMk [.single ((1, 0) : Step 2), .single (-1, 0)] (by decide) : o ⟶ o) t) ≅
      Bicategory.Shifted.oneSum (a := A) (b := A) (Bicategory.Shifted.shift (𝟙 o) t)) := by
  intro o A
  obtain ⟨α, hα, β, hβ, h₁, h₂⟩ := ladderIso_tube (a := ((1, 0) : Step 2)) (ℓ := ![1, 0])
    (by decide)
  let f : o ⟶ o := homMk [.single ((1, 0) : Step 2), .single (-1, 0)] (by decide)
  have hR := fun x u v ρ (h : ρ ∈ relations (m := 2) x u v) (_ : ρ ∈ foamCells x u v) =>
    relations_homogeneous x u v ρ h
  let α' : Bicategory.Shifted.shift f t ⟶ Bicategory.Shifted.shift (𝟙 o) t :=
    ⟨cell f (𝟙 o) α hα.1, mk_mem_grading_deg Gen.degree hR _
      (mem_homogeneousPart_of_eq hα.2 (sub_self t).symm)⟩
  let β' : Bicategory.Shifted.shift (𝟙 o) t ⟶ Bicategory.Shifted.shift f t :=
    ⟨cell (𝟙 o) f β hβ.1, mk_mem_grading_deg Gen.degree hR _
      (mem_homogeneousPart_of_eq hβ.2 (sub_self t).symm)⟩
  have e₁ : α' ≫ β' = 𝟙 _ :=
    Subtype.ext ((cell_comp_cell (f := f) (g := 𝟙 o) (h := f) hα.1 hβ.1).trans
      (((cell_eq_cell_iff (f := f) (g := f) (hn := one_mem_cells _ _)).2 h₁).trans
        (id_eq_cell f).symm))
  have e₂ : β' ≫ α' = 𝟙 _ :=
    Subtype.ext ((cell_comp_cell (f := 𝟙 o) (g := f) (h := 𝟙 o) hβ.1 hα.1).trans
      (((cell_eq_cell_iff (f := 𝟙 o) (g := 𝟙 o) (hn := one_mem_cells _ _)).2 h₂).trans
        (id_eq_cell (𝟙 o)).symm))
  exact ⟨(Mat_.embedding _).mapIso ⟨α', β', e₁, e₂⟩⟩

/-! ### Values of closed surfaces in `Foam` -/

section Values

variable {x y : Option (Labels m)} {u v w : List (Rung m)} {hu : wordAct Rung.act u x = y}
  {hv : wordAct Rung.act v x = y} {hw : wordAct Rung.act w x = y} {t t' t'' : ℤ}

/-- A combination of foams of degree `t - t'` as a 2-morphism of `Foam` from `u{t}` to `v{t'}`. -/
def foamHom (hu : wordAct Rung.act u x = y) (hv : wordAct Rung.act v x = y) (t t' : ℤ) (ρ : Cell m)
    (h : ρ ∈ foamCells x u v) (hd : ρ ∈ degreePart (t - t')) :
    Foam.web u t hu ⟶ Foam.web v t' hv :=
  (Mat_.embedding _).map ⟨cell (a := (PresentedBicategory.mk x : FoamDiagrams m))
    (b := PresentedBicategory.mk y) (homMk u hu) (homMk v hv) ρ h,
    mk_mem_grading_deg Gen.degree (fun x u v ρ h _ => relations_homogeneous x u v ρ h) _ hd⟩

/-- Composition of these 2-morphisms is the product of the combinations. -/
theorem foamHom_comp {ρ σ : Cell m} {h : ρ ∈ foamCells x u v} {hd : ρ ∈ degreePart (t - t')}
    {k : σ ∈ foamCells x v w} {kd : σ ∈ degreePart (t' - t'')} :
    foamHom hu hv t t' ρ h hd ≫ foamHom hv hw t' t'' σ k kd =
      foamHom hu hw t t'' (ρ * σ) (mul_mem_cells h k)
        (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart hd kd) (sub_add_sub_cancel _ _ _)) := by
  let a : FoamDiagrams m := PresentedBicategory.mk x
  let b : FoamDiagrams m := PresentedBicategory.mk y
  let f : a ⟶ b := homMk u hu
  let g : a ⟶ b := homMk v hv
  let g' : a ⟶ b := homMk w hw
  have e := cell_comp_cell (f := f) (g := g) (h := g') h k
  have hR := fun x u v ρ (h : ρ ∈ relations (m := m) x u v) (_ : ρ ∈ foamCells x u v) =>
    relations_homogeneous x u v ρ h
  let η : Bicategory.Shifted.shift f t ⟶ Bicategory.Shifted.shift g t' :=
    ⟨cell f g ρ h, mk_mem_grading_deg Gen.degree hR _ hd⟩
  let θ : Bicategory.Shifted.shift g t' ⟶ Bicategory.Shifted.shift g' t'' :=
    ⟨cell g g' σ k, mk_mem_grading_deg Gen.degree hR _ kd⟩
  have e' : η ≫ θ = ⟨cell f g' (ρ * σ) (mul_mem_cells h k), mk_mem_grading_deg Gen.degree hR _
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart hd kd) (sub_add_sub_cancel _ _ _))⟩ :=
    Subtype.ext e
  exact ((Mat_.embedding _).map_comp η θ).symm.trans (congrArg (Mat_.embedding _).map e')

/-- Two of them are equal when the difference is in the ideal of the relations. -/
theorem foamHom_eq {ρ σ : Cell m} {h : ρ ∈ foamCells x u v} {hd : ρ ∈ degreePart (t - t')}
    {k : σ ∈ foamCells x u v} {kd : σ ∈ degreePart (t - t')} (e : ρ - σ ∈ foamIdeal x u v) :
    foamHom hu hv t t' ρ h hd = foamHom hu hv t t' σ k kd :=
  congrArg (Mat_.embedding _).map (Subtype.ext (cell_eq_cell_iff.2 e))

/-- It is zero when the combination is in the ideal of the relations. -/
theorem foamHom_eq_zero {ρ : Cell m} {h : ρ ∈ foamCells x u v} {hd : ρ ∈ degreePart (t - t')}
    (e : ρ ∈ foamIdeal x u v) : foamHom hu hv t t' ρ h hd = 0 := by
  let f : (PresentedBicategory.mk x : FoamDiagrams m) ⟶ .mk y := homMk u hu
  let g : (PresentedBicategory.mk x : FoamDiagrams m) ⟶ .mk y := homMk v hv
  let η : Bicategory.Shifted.shift f t ⟶ Bicategory.Shifted.shift g t' :=
    ⟨cell f g ρ h,
      mk_mem_grading_deg Gen.degree (fun x u v ρ h _ => relations_homogeneous x u v ρ h) _ hd⟩
  have hη : η = 0 := Subtype.ext (cell_eq_zero_iff.2 e)
  show (Mat_.embedding _).map η = 0
  rw [hη]
  rfl

/-- The empty foam is the identity. -/
theorem foamHom_one {hd : (1 : Cell m) ∈ degreePart (t - t)} :
    foamHom hu hu t t 1 (one_mem_cells _ _) hd = 𝟙 _ :=
  (congrArg (Mat_.embedding _).map (Subtype.ext (id_eq_cell
    (homMk u hu : (PresentedBicategory.mk x : FoamDiagrams m) ⟶ .mk y)).symm)).trans
      ((Mat_.embedding _).map_id _)

end Values

/-- A circle on the labels `2, 0`. -/
abbrev circle : List (Rung 2) := [.single (1, 0), .single (-1, 0)]

/-- It keeps the labels. -/
theorem circle_act : wordAct Rung.act circle (some closedPair) = some closedPair := by decide

/-- The birth of a circle in a sheet `2, 0`, of degree `-1`, in `Foam`. -/
def birth (t t' : ℤ) (h : t - t' = -1 := by omega) :
    Foam.web [] t (rfl : _ = some closedPair) ⟶ Foam.web circle t' circle_act :=
  foamHom _ _ t t' (foamCell (some closedPair) [] (.create (1, 0)) [])
    (foamCell_mem_cells [] (.create (1, 0)) [])
    (mem_homogeneousPart_of_eq create_mem (by rw [h]; rfl))

/-- Its death. -/
def death (t t' : ℤ) (h : t - t' = -1 := by omega) :
    Foam.web circle t circle_act ⟶ Foam.web [] t' (rfl : _ = some closedPair) :=
  foamHom _ _ t t' (foamCell (some closedPair) [] (.annihilate (1, 0)) [])
    (foamCell_mem_cells [] (.annihilate (1, 0)) [])
    (mem_homogeneousPart_of_eq annihilate_mem (by rw [h]; rfl))

/-- A dot on the right facet of the circle, of degree `2`. -/
def circleDot (t t' : ℤ) (h : t - t' = 2 := by omega) :
    Foam.web circle t circle_act ⟶ Foam.web circle t' circle_act :=
  foamHom _ _ t t' (foamCell (some closedPair) [.single (1, 0)] (.dot 1) [.single (-1, 0)])
    (foamCell_mem_cells [.single (1, 0)] (.dot 1) [.single (-1, 0)])
    (mem_homogeneousPart_of_eq dot_mem h.symm)

/-- The parameter, of degree `4`. -/
def parameter (x : Option (Labels m)) (t t' : ℤ) (h : t - t' = 4 := by omega) :
    Foam.web [] t (rfl : _ = x) ⟶ Foam.web [] t' (rfl : _ = x) :=
  foamHom _ _ t t' (foamCell x [] .param []) (foamCell_mem_cells [] .param [])
    (mem_homogeneousPart_of_eq param_mem h.symm)

/-- Two dots on an upright labelled `1` are the parameter. -/
theorem two_dots_eq_parameter (j : Fin m) (ℓ : Labels m) (h : ℓ j = 1) (t : ℤ) :
    let dot (s s' : ℤ) (hs : s - s' = 2) :
        Foam.web [] s (rfl : _ = some ℓ) ⟶ Foam.web [] s' (rfl : _ = some ℓ) :=
      foamHom _ _ s s' (foamCell (some ℓ) [] (.dot j) []) (foamCell_mem_cells [] (.dot j) [])
        (mem_homogeneousPart_of_eq dot_mem hs.symm)
    dot t (t - 2) (by ring) ≫ dot (t - 2) (t - 4) (by ring) = parameter (some ℓ) t (t - 4) :=
  foamHom_comp.trans (foamHom_eq (dot_sq j rfl h))

/-- Two dots on a circle that is born are the parameter before the birth. -/
theorem birth_dots (t : ℤ) :
    birth t (t + 1) ≫ circleDot (t + 1) (t - 1) ≫ circleDot (t - 1) (t - 3) =
      parameter (some closedPair) t (t - 4) ≫ birth (t - 4) (t - 3) := by
  refine (congrArg (_ ≫ ·) foamHom_comp).trans (foamHom_comp.trans (Eq.trans ?_ foamHom_comp.symm))
  refine foamHom_eq ?_
  let a : Step 2 := (1, 0)
  let P (u v : List (Rung 2)) := foamCell (some closedPair) u .param v
  let C := foamCell (some closedPair) [] (.create a) []
  let D := foamCell (some closedPair) [.single a] (.dot 1) [.single a.reverse]
  have hC : C ∈ foamCells (some closedPair) [] circle := foamCell_mem_cells [] (.create a) []
  have hact : wordAct Rung.act [Rung.single a.reverse] (some closedPair) = some thinPair := by
    decide
  have h₁ := dot_sq (y := some thinPair) 1 rfl (by decide)
  have h₂ := mem_of_isotopy (IsotopyRelation.param_past (x := some thinPair) (.single a) ·)
    (sub_mem (foamCell_mem_cells [.single a] .param []) (foamCell_mem_cells [] .param [.single a]))
  rw [← hact] at h₁ h₂
  have w₁ := whisk_mem_ideal (R := relations) (a := some closedPair) [Rung.single a]
    [Rung.single a.reverse] h₁
  have w₂ := whisk_mem_ideal (R := relations) (a := some closedPair) []
    [Rung.single a.reverse] h₂
  simp only [map_sub, map_mul, whisk_foamCell, List.nil_append, List.append_nil] at w₁ w₂
  have h₃ := param_interchange hC
  have e : C * (D * D) - P [] [] * C = C * (D * D - P [.single a] [.single a.reverse] +
      (P [.single a] [.single a.reverse] - P [] circle)) - (P [] [] * C - C * P [] circle) := by
    noncomm_ring
  show C * (D * D) - P [] [] * C ∈ foamIdeal (some closedPair) [] circle
  rw [e]
  exact sub_mem (mul_mem_ideal_of_mem_cells' hC (add_mem w₁ w₂)) h₃

/-- A circle that is born and dies in a sheet `2, 0` is `0`, `1`, `0` and the parameter with `0`,
`1`, `2` and `3` dots on its right facet. -/
theorem sphere_dots (t : ℤ) :
    birth t (t + 1) ≫ death (t + 1) (t + 2) = 0 ∧
      birth t (t + 1) ≫ circleDot (t + 1) (t - 1) ≫ death (t - 1) t = 𝟙 _ ∧
      birth t (t + 1) ≫ circleDot (t + 1) (t - 1) ≫ circleDot (t - 1) (t - 3) ≫
        death (t - 3) (t - 2) = 0 ∧
      birth t (t + 1) ≫ circleDot (t + 1) (t - 1) ≫ circleDot (t - 1) (t - 3) ≫
        circleDot (t - 3) (t - 5) ≫ death (t - 5) (t - 4) =
          parameter (some closedPair) t (t - 4) := by
  have h₀ : ∀ s s' s'' hs hs', birth s s' hs ≫ death s' s'' hs' = 0 := fun s s' s'' hs hs' =>
    foamHom_comp.trans (foamHom_eq_zero (mem_foamIdeal (Or.inr (Or.inl
      (LocalRelation.bubble_two (1, 0) closedPair rfl rfl rfl)))
      (mul_mem_cells (foamCell_mem_cells [] (.create (1, 0)) [])
        (foamCell_mem_cells [] (.annihilate (1, 0)) []))))
  have h₁ : ∀ s s' s'' hs hs' hs'', birth s s' hs ≫ circleDot s' s'' hs' ≫ death s'' s hs'' = 𝟙 _ :=
    fun s s' s'' hs hs' hs'' => by
    rw [← Category.assoc]
    refine (congrArg (· ≫ death s'' s hs'') foamHom_comp).trans (foamHom_comp.trans
      (Eq.trans (foamHom_eq (k := one_mem_cells _ _)
        (kd := mem_homogeneousPart_of_eq one_mem_homogeneousPart (sub_self s).symm) ?_)
      foamHom_one))
    exact dottedDigon_right (a := ((1, 0) : Step 2)) (ℓ := closedPair) rfl rfl
  have h₂ := birth_dots t
  refine ⟨h₀ _ _ _ _ _, h₁ _ _ _ _ _ _, ?_, ?_⟩
  · have := congrArg (· ≫ death (t - 3) (t - 2)) h₂
    simp only [Category.assoc, h₀, Limits.comp_zero] at this
    exact this
  · have := congrArg (· ≫ circleDot (t - 3) (t - 5) ≫ death (t - 5) (t - 4)) h₂
    simp only [Category.assoc, h₁, Category.comp_id] at this
    exact this

/-- The neck of a circle in a sheet `2, 0` is cut. -/
theorem neck_cut (t : ℤ) :
    death t (t + 1) ≫ birth (t + 1) (t + 2) ≫ circleDot (t + 2) t +
      circleDot t (t - 2) ≫ death (t - 2) (t - 1) ≫ birth (t - 1) t = 𝟙 _ := by
  rw [← foamHom_one (hd := mem_homogeneousPart_of_eq one_mem_homogeneousPart (sub_self t).symm)]
  refine (congrArg₂ (· + ·) ((congrArg (_ ≫ ·) foamHom_comp).trans foamHom_comp)
    ((congrArg (_ ≫ ·) foamHom_comp).trans foamHom_comp)).trans ?_
  let C := foamCell (some closedPair) [] (.create (1, 0)) []
  let N := foamCell (some closedPair) [] (.annihilate (1, 0)) []
  let D := foamCell (some closedPair) [.single (1, 0)] (.dot 1) [.single (-1, 0)]
  have hC : C ∈ foamCells (some closedPair) [] circle := foamCell_mem_cells [] (.create (1, 0)) []
  have hN : N ∈ foamCells (some closedPair) circle [] :=
    foamCell_mem_cells [] (.annihilate (1, 0)) []
  have hD : D ∈ foamCells (some closedPair) circle circle :=
    foamCell_mem_cells [.single (1, 0)] (.dot 1) [.single (-1, 0)]
  have dC : C ∈ degreePart (-1) := mem_homogeneousPart_of_eq create_mem rfl
  have dN : N ∈ degreePart (-1) := mem_homogeneousPart_of_eq annihilate_mem rfl
  have dD : D ∈ degreePart 2 := dot_mem
  have d₁ : N * (C * D) ∈ degreePart (t - t) := mem_homogeneousPart_of_eq
    (mul_mem_homogeneousPart dN (mul_mem_homogeneousPart dC dD)) (by ring)
  have d₂ : D * (N * C) ∈ degreePart (t - t) := mem_homogeneousPart_of_eq
    (mul_mem_homogeneousPart dD (mul_mem_homogeneousPart dN dC)) (by ring)
  have h : N * C * D + D * N * C - 1 ∈ foamIdeal (some closedPair) circle circle :=
    neck_right (a := ((1, 0) : Step 2)) (ℓ := closedPair) rfl rfl
  rw [mul_assoc, mul_assoc] at h
  exact foamHom_eq (h := add_mem (mul_mem_cells hN (mul_mem_cells hC hD))
    (mul_mem_cells hD (mul_mem_cells hN hC))) (hd := add_mem d₁ d₂) h

/-- A handle on the facets of the circle, of degree `2`. -/
def handle (t t' : ℤ) (h : t - t' = 2 := by omega) :
    Foam.web circle t circle_act ⟶ Foam.web circle t' circle_act :=
  foamHom _ _ t t' (foamCell (some closedPair) [.single (1, 0)] (.create (1, 0)) [.single (-1, 0)] *
      foamCell (some closedPair) [.single (1, 0)] (.annihilate (1, 0)) [.single (-1, 0)])
    (mul_mem_cells (foamCell_mem_cells [.single (1, 0)] (.create (1, 0)) [.single (-1, 0)])
      (foamCell_mem_cells [.single (1, 0)] (.annihilate (1, 0)) [.single (-1, 0)]))
    (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart create_mem annihilate_mem) (by rw [h]; rfl))

/-- A handle is twice a dot, so the torus over `2, 0` is `2`. -/
theorem handle_eq (t : ℤ) :
    handle (t + 1) (t - 1) = (2 : ℤ) • circleDot (t + 1) (t - 1) ∧
      birth t (t + 1) ≫ handle (t + 1) (t - 1) ≫ death (t - 1) t = (2 : ℤ) • 𝟙 _ := by
  have h : handle (t + 1) (t - 1) = (2 : ℤ) • circleDot (t + 1) (t - 1) :=
    (foamHom_eq (k := Submodule.smul_mem _ (2 : ℤ)
        (foamCell_mem_cells [.single (1, 0)] (.dot 1) [.single (-1, 0)]))
      (kd := Submodule.smul_mem _ (2 : ℤ) (mem_homogeneousPart_of_eq dot_mem (by ring)))
      handle_mem).trans rfl
  refine ⟨h, ?_⟩
  rw [h, Preadditive.zsmul_comp, Preadditive.comp_zsmul, (sphere_dots t).2.1]

/-- No multiple of the parameter is zero. -/
theorem parameter_ne_zero {n : ℤ} (hn : n ≠ 0) (t : ℤ) :
    n • parameter (some closedPair) t (t - 4) ≠ 0 := by
  intro h
  have e : n • foamCell (some closedPair) [] .param [] ∈ foamIdeal (some closedPair) [] [] :=
    mem_of_cell_eq_zero (f := 𝟙 (PresentedBicategory.mk (some closedPair) : FoamDiagrams 2))
      (g := 𝟙 _) (congrArg (fun η => (η PUnit.unit PUnit.unit).1) h)
  have := (Colouring.aeval_param_mem_foamIdeal_iff (ℓ := closedPair)
    (f := n • (Polynomial.X : Polynomial ℤ))).1
  rw [map_zsmul, Polynomial.aeval_X] at this
  exact smul_ne_zero hn Polynomial.X_ne_zero (this e)

/-- A digon on an upright keeps the labels. -/
theorem digon_act {a : Step 2} {ℓ : Labels 2} (h : (ℓ a.target : ℕ) = ℓ a.source + 1) :
    wordAct Rung.act [.single a, .single a.reverse] (some ℓ) = some ℓ := by
  revert a ℓ
  decide

/-- The foam that opens a digon between two uprights, of degree `0`. -/
def openDigon {a : Step 2} {ℓ : Labels 2} (h : (ℓ a.target : ℕ) = ℓ a.source + 1) (t : ℤ) :
    Foam.web [] t (rfl : _ = some ℓ) ⟶ Foam.web _ t (digon_act h) :=
  foamHom _ _ t t (foamCell (some ℓ) [] (.create a) []) (foamCell_mem_cells [] (.create a) [])
    (foamCell_mem fun μ hμ => by
      obtain rfl := Option.some.inj hμ
      simp [Piece.degree, a.gap_signed, h])

/-- The foam that closes it, of degree `0`. -/
def closeDigon {a : Step 2} {ℓ : Labels 2} (h : (ℓ a.target : ℕ) = ℓ a.source + 1) (t : ℤ) :
    Foam.web _ t (digon_act h) ⟶ Foam.web [] t (rfl : _ = some ℓ) :=
  foamHom _ _ t t (foamCell (some ℓ) [] (.annihilate a) [])
    (foamCell_mem_cells [] (.annihilate a) []) (foamCell_mem fun μ hμ => by
      obtain rfl := Option.some.inj hμ
      simp [Piece.degree, a.gap_signed, h])

/-- **Cutting the neck of a digon.** In `Foam` closing a digon and opening it again is the identity,
up to the sign `-1` if a facet there is labelled `2`, and so is opening and closing it. -/
theorem open_close_digon {a : Step 2} {ℓ : Labels 2} (h : (ℓ a.target : ℕ) = ℓ a.source + 1)
    (t : ℤ) :
    let e : ℤ := if (ℓ a.target : ℕ) = 2 then -1 else 1
    openDigon h t ≫ closeDigon h t = e • 𝟙 _ ∧ closeDigon h t ≫ openDigon h t = e • 𝟙 _ := by
  intro e
  have he : digonSign a ℓ = e := by
    simp only [e]
    clear e
    revert a ℓ
    decide
  have h₁ : ∀ (u : List (Rung 2)) (hu : wordAct Rung.act u (some ℓ) = some ℓ),
      foamHom hu hu t t (e • 1) (Submodule.smul_mem _ _ (one_mem_cells _ _))
        (mem_homogeneousPart_of_eq (smul_one_mem e) (sub_self t).symm) = e • 𝟙 _ := fun u hu => by
    rw [← foamHom_one (hd := mem_homogeneousPart_of_eq one_mem_homogeneousPart (sub_self t).symm)]
    rfl
  refine ⟨foamHom_comp.trans (Eq.trans (foamHom_eq ?_) (h₁ _ rfl)),
    foamHom_comp.trans (Eq.trans (foamHom_eq ?_) (h₁ _ (digon_act h)))⟩
  · have := LocalRelation.bubble (x := some ℓ) a ℓ rfl h
    rw [he] at this
    exact mem_foamIdeal (Or.inr (Or.inl this)) (sub_mem (mul_mem_cells
      (foamCell_mem_cells [] (.create a) []) (foamCell_mem_cells [] (.annihilate a) []))
      (Submodule.smul_mem _ _ (one_mem_cells _ _)))
  · have := LocalRelation.tube (x := some ℓ) a ℓ rfl h
    rw [he] at this
    exact mem_foamIdeal (Or.inr (Or.inl this)) (sub_mem (mul_mem_cells
      (foamCell_mem_cells [] (.annihilate a) []) (foamCell_mem_cells [] (.create a) []))
      (Submodule.smul_mem _ _ (one_mem_cells _ _)))

open FurtherTheory.FreeFoam in
/-- **Shifts and sums.** On one upright labelled `1` the foams between two sums of shifted identity
webs are a free abelian group, with one generator for each pair of summands `1{s}` and `1{t}` with
`s - t = 0`, an identity, or `s - t = 2`, a dot. -/
theorem hom_sums {ι κ : Type} [Fintype ι] [Fintype κ] (s : ι → ℤ) (t : κ → ℤ) :
    let o : FoamZeroDiagrams 1 := PresentedBicategory.mk (some ![1])
    let A : FoamZero 1 := (⟨o⟩ : Bicategory.Shifted _)
    let F : A ⟶ A := ⟨ι, fun i => Bicategory.Shifted.shift (𝟙 o) (s i)⟩
    let G : A ⟶ A := ⟨κ, fun j => Bicategory.Shifted.shift (𝟙 o) (t j)⟩
    Nonempty ((F ⟶ G) ≃+ ({p : ι × κ // s p.1 - t p.2 = 0 ∨ s p.1 - t p.2 = 2} → ℤ)) := by
  classical
  intro o A F G
  let I (n : ℤ) := {S : {S : Finset (Fin 1) // ∀ j ∈ S, (![1] : Labels 1) j = 1} //
    2 * (S.1.card : ℤ) = n}
  have hI : ∀ n, Fintype.card (I n) = if n = 0 ∨ n = 2 then 1 else 0 := fun n => by
    split_ifs with h
    · refine Fintype.card_eq_one_iff.2 ?_
      rcases h with rfl | rfl
      · exact ⟨⟨⟨∅, by simp⟩, by simp⟩, fun S => Subtype.ext (Subtype.ext (by
          simpa using S.2))⟩
      · refine ⟨⟨⟨{0}, by simp⟩, by simp⟩, fun S => Subtype.ext (Subtype.ext ?_)⟩
        have h1 : S.1.1.card = 1 := by have := S.2; omega
        exact (Finset.eq_univ_of_card _ (by simpa using h1)).trans (by rfl)
    · refine Fintype.card_eq_zero_iff.2 ⟨fun S => h ?_⟩
      have h1 := S.2
      have h2 := Finset.card_le_univ S.1.1
      simp only [Fintype.card_fin] at h2
      omega
  let e : (F ⟶ G) ≃+ (∀ i j, I (s i - t j) → ℤ) := AddEquiv.piCongrRight fun i =>
    AddEquiv.piCongrRight fun j =>
      ((isFoamBasis_dotProd ![1]).nonempty_deg_equiv (f := 𝟙 o) (g := 𝟙 o) (s i - t j)).some
  refine ⟨e.trans (LinearEquiv.ofFinrankEq (R := ℤ) _ _ ?_).toAddEquiv⟩
  simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ, hI]
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp

/-- **The direction of a shift.** On one upright labelled `1` a dot is a foam from `1{2}` to
`1{0}`, and nothing goes back. -/
theorem foamZero_not_symmetric :
    ∃ (a : FoamZero 1) (f g : a ⟶ a) (η : f ⟶ g), η ≠ 0 ∧ ∀ θ : g ⟶ f, θ = 0 := by
  let o : FoamZeroDiagrams 1 := PresentedBicategory.mk (some ![1])
  let A : FoamZero 1 := (⟨o⟩ : Bicategory.Shifted _)
  let F (s : ℤ) : A ⟶ A := ⟨PUnit, fun _ => Bicategory.Shifted.shift (𝟙 o) s⟩
  have h (s t : ℤ) : Nonempty ((F s ⟶ F t) ≃+ _) := hom_sums (fun _ => s) fun _ => t
  obtain ⟨e⟩ := h 2 0
  obtain ⟨e'⟩ := h 0 2
  refine ⟨A, F 2, F 0, e.symm 1, fun h => ?_, fun θ => ?_⟩
  · exact one_ne_zero (congrFun (e.symm.map_eq_zero_iff.1 h) ⟨(⟨⟩, ⟨⟩), by norm_num⟩)
  · exact e'.map_eq_zero_iff.1 (funext fun p => absurd p.2 (by norm_num))

/-- **A sum.** The endomorphisms of the sum of two copies of an upright labelled `1` are the
matrices of integers. -/
theorem exists_sum_of_two :
    ∃ (a : FoamZero 1) (f : a ⟶ a), Nonempty ((f ⟶ f) ≃+ Matrix (Fin 2) (Fin 2) ℤ) := by
  let o : FoamZeroDiagrams 1 := PresentedBicategory.mk (some ![1])
  let A : FoamZero 1 := (⟨o⟩ : Bicategory.Shifted _)
  let F : A ⟶ A := ⟨Fin 2, fun _ => Bicategory.Shifted.shift (𝟙 o) 0⟩
  obtain ⟨e⟩ : Nonempty ((F ⟶ F) ≃+ _) := hom_sums (fun _ : Fin 2 => 0) fun _ : Fin 2 => 0
  exact ⟨A, F, ⟨e.trans (LinearEquiv.ofFinrankEq (R := ℤ) _ _
    (by simp [Module.finrank_matrix])).toAddEquiv⟩⟩

/-! ### The additive forms of the 2-categories of diagrams -/

/-- The additive form that `FoamDiagrams` carries is the bicategory of `Foam`. -/
theorem additive_form (k : Type) [CommRing k] :
    (FoamDiagrams m k).str.2.1.2 = Foam.bicategory m k := rfl

/-- The additive form that `FoamZeroDiagrams` carries is the bicategory of `FoamZero`. -/
theorem additive_form_zero (k : Type) [CommRing k] :
    (FoamZeroDiagrams m k).str.2.1.2 = FoamZero.bicategory m k := rfl

/-- **Degree zero in the additive form.** Without uprights there are different foams from `1{4}` to
`1{0}`, the multiples of the parameter, and only one from `1{0}` to `1{4}`. -/
theorem additive_form_parameter :
    let o : FoamDiagrams 0 := PresentedBicategory.mk (some fun j => j.elim0)
    letI := (FoamDiagrams 0).str.2.1.2
    let A : Bicategory.FormalSums _ := (⟨o⟩ : Bicategory.Shifted (FoamDiagrams 0))
    let F (s : ℤ) : A ⟶ A := ⟨PUnit, fun _ => Bicategory.Shifted.Hom.mk (𝟙 o) s⟩
    Nontrivial (F 4 ⟶ F 0) ∧ Subsingleton (F 0 ⟶ F 4) :=
  let ⟨⟨η, h⟩, h'⟩ := parameter_direction
  ⟨⟨η, _, h⟩, ⟨fun θ θ' => (h' θ).trans (h' θ').symm⟩⟩

/-- **Degree zero at parameter zero.** On one upright labelled `1` there are different foams from
`1{2}` to `1{0}`, the multiples of a dot, and only one from `1{0}` to `1{2}`. -/
theorem additive_form_dot :
    let o : FoamZeroDiagrams 1 := PresentedBicategory.mk (some ![1])
    letI := (FoamZeroDiagrams 1).str.2.1.2
    let A : Bicategory.FormalSums _ := (⟨o⟩ : Bicategory.Shifted (FoamZeroDiagrams 1))
    let F (s : ℤ) : A ⟶ A := ⟨PUnit, fun _ => Bicategory.Shifted.Hom.mk (𝟙 o) s⟩
    Nontrivial (F 2 ⟶ F 0) ∧ Subsingleton (F 0 ⟶ F 2) := by
  intro o A F
  have h (s t : ℤ) : Nonempty ((F s ⟶ F t) ≃+ _) := hom_sums (fun _ => s) fun _ => t
  obtain ⟨e⟩ := h 2 0
  obtain ⟨e'⟩ := h 0 2
  have : Nonempty {p : PUnit × PUnit // (2 : ℤ) - 0 = 0 ∨ (2 : ℤ) - 0 = 2} :=
    ⟨(⟨⟩, ⟨⟩), by norm_num⟩
  have : IsEmpty {p : PUnit × PUnit // (0 : ℤ) - 2 = 0 ∨ (0 : ℤ) - 2 = 2} :=
    ⟨fun p => absurd p.2 (by norm_num)⟩
  exact ⟨e.toEquiv.nontrivial, e'.toEquiv.subsingleton⟩

/-! ### Equivalent objects and circles of closed webs -/

section

open FurtherTheory.FreeFoam

/-- **Canonical sequences.** Every sequence of labels is equivalent in `Foam` to the one with the
same labels in increasing order. -/
theorem exists_canonical_sequence (ℓ : Labels m) : ∃ σ : Equiv.Perm (Fin m), Monotone (ℓ ∘ σ) ∧
    Nonempty (Bicategory.Equivalence (Foam.obj m (some ℓ)) (Foam.obj m (some (ℓ ∘ σ)))) :=
  ⟨Tuple.sort ℓ, Tuple.monotone_sort ℓ, nonempty_equivalence_comp_perm ℓ _⟩

/-- **Closed webs.** Let `n` be the number of circles that are left of a web between labels `0` and
`2` when the edges labelled `0` and `2` are erased. In `Foam` the web is the sum of `2 ^ n` shifts
of the identity web, and the foams from a shifted identity web are free on the cups that have at
most one dot on each circle, times the powers of the parameter. -/
theorem closed_web {ℓ : Labels m} (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {w : List (Rung m)}
    (hw : wordAct Rung.act w (some ℓ) = some ℓ) (s t : ℤ) :
    let n := (linkDiagram ℓ (w.map .rung)).loops
    let E (s : ℤ) : Foam.obj m (some ℓ) ⟶ Foam.obj m (some ℓ) := Foam.web [] s rfl
    Nonempty (Foam.web w t hw ≅ ⨁ fun T : Finset (Fin n) => E (t + 2 * T.card - n)) ∧
      Nonempty ((E s ⟶ Foam.web w t hw) ≃+
        ({p : Finset (Fin n) × ℕ // 2 * (p.1.card : ℤ) - n + 4 * p.2 = s - t} → ℤ)) :=
  ⟨nonempty_iso_biproduct_loops h02 hw t, nonempty_equiv_circles h02 hw s t⟩

/-- **Identity webs.** In `Foam` the foams between two shifts of an identity web are free on the
products of a power of the parameter and of dots on different uprights labelled `1`. -/
theorem identity_web (ℓ : Labels m) (s t : ℤ) :
    let E (s : ℤ) : Foam.obj m (some ℓ) ⟶ Foam.obj m (some ℓ) := Foam.web [] s rfl
    Nonempty ((E s ⟶ E t) ≃+ ({p : Finset (Fin m) × ℕ //
      (∀ j ∈ p.1, ℓ j = 1) ∧ 2 * (p.1.card : ℤ) + 4 * p.2 = s - t} → ℤ)) :=
  nonempty_equiv_decorations ℓ s t

/-- **Closed webs with vanishing parameter.** In `FoamZero` the foams from a shifted identity web to
a web with `n` circles are free on the `2 ^ n` cups with at most one dot on each circle, which have
the degrees `-n`, ..., `n`. -/
theorem closed_web_zero {ℓ : Labels m} (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {w : List (Rung m)}
    (hw : wordAct Rung.act w (some ℓ) = some ℓ) (s t : ℤ) :
    let n := (linkDiagram ℓ (w.map .rung)).loops
    let E : FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ) := FoamZero.web [] s rfl
    Nonempty ((E ⟶ FoamZero.web w t hw) ≃+
      ({T : Finset (Fin n) // 2 * (T.card : ℤ) - n = s - t} → ℤ)) :=
  nonempty_equiv_loops h02 hw s t

/-- **Highest weight.** In `FoamZero` the foams of all degrees from the identity web on labels `0`
and `2` to itself are the integers, in degree `0`. -/
theorem end_identity_web {ℓ : Labels m} (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) (s : ℤ) :
    let E (s : ℤ) : FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ) := FoamZero.web [] s rfl
    (∀ η : E s ⟶ E s, ∃! k : ℤ, η = k • 𝟙 (E s)) ∧ ∀ t ≠ s, ∀ η : E s ⟶ E t, η = 0 := by
  intro E
  refine ⟨fun η => ?_, fun t ht η => ?_⟩
  · let N := cellsDeg (some ℓ) [] [] (s - s)
    let F : N →+ (E s ⟶ E s) := ⟨⟨fun c => webHom c.2, webHom_zero⟩, fun c d => webHom_add c.2 d.2⟩
    let one : N := ⟨1, cellsDeg_of_eq (one_mem_cellsDeg _ _) (sub_self s).symm⟩
    have hF : ∀ (c : N) (k : ℤ), F c = k • 𝟙 (E s) ↔ c.1 - k • 1 ∈ zeroIdeal (some ℓ) [] [] :=
      fun c k => by
        rw [show 𝟙 (E s) = F one from webHom_one.symm, ← map_zsmul]
        exact webHom_eq_iff (hc := c.2) (hd := (k • one).2)
    obtain ⟨c, hc, rfl⟩ := exists_webHom η
    obtain ⟨k, hk⟩ := exists_smul_one h02 hc.1
    refine ⟨k, (hF ⟨c, hc⟩ k).2 hk, fun j hj => ?_⟩
    have h := sub_mem hk ((hF ⟨c, hc⟩ j).1 hj)
    by_contra hne
    refine smul_one_not_equal ℓ (sub_ne_zero.2 hne) ?_
    simp only [FoamZero.Equal, ZeroMemClass.coe_zero, sub_zero, SetLike.val_smul]
    rwa [sub_sub_sub_cancel_left, ← sub_smul] at h
  · obtain ⟨c, hc, rfl⟩ := exists_webHom η
    exact (webHom_eq_iff.2 (by
      rw [sub_zero]
      exact mem_zeroIdeal_of_degree_ne h02 (sub_ne_zero.2 ht.symm) hc.1 hc.2)).trans webHom_zero

end

/-! ### Multiples of identity foams -/

section

open FurtherTheory

/-- **No torsion.** In `Foam` the zero object is the only one at which a multiple of the identity
foam vanishes. -/
theorem existsUnique_torsion : ∃! a : Foam m, ∃ n : ℤ, n ≠ 0 ∧ n • 𝟙 (𝟙 a) = 0 := by
  refine ⟨Foam.obj m none, ⟨1, one_ne_zero, (smul_id_eq_zero_iff none 1).2 ?_⟩, ?_⟩
  · rw [one_smul]
    exact mem_foamIdeal (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩)) (one_mem_cells _ _)
  · rintro ⟨⟨_ | ℓ⟩⟩ ⟨n, hn, e⟩
    · rfl
    · refine (smul_one_not_equal ℓ hn ?_).elim
      simp only [FoamZero.Equal, ZeroMemClass.coe_zero, sub_zero, SetLike.val_smul]
      exact foamIdeal_le_zeroIdeal ((smul_id_eq_zero_iff (R := relations) (some ℓ) n).1 e)

/-- In `FoamZero` too no multiple of the identity foam of another object vanishes. -/
theorem existsUnique_torsion_zero : ∃! a : FoamZero m, ∃ n : ℤ, n ≠ 0 ∧ n • 𝟙 (𝟙 a) = 0 := by
  refine ⟨FoamZero.obj m none, ⟨1, one_ne_zero, (smul_id_eq_zero_iff none 1).2 ?_⟩, ?_⟩
  · rw [one_smul]
    exact mem_ideal_zero (.inl (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩))) (one_mem_cells _ _)
  · rintro ⟨⟨_ | ℓ⟩⟩ ⟨n, hn, e⟩
    · rfl
    · refine (smul_one_not_equal ℓ hn ?_).elim
      simp only [FoamZero.Equal, ZeroMemClass.coe_zero, sub_zero, SetLike.val_smul]
      exact (smul_id_eq_zero_iff (some ℓ) n).1 e

end

/-! ### One upright -/

/-- On one upright an identity foam has no vanishing multiple, unless all of them vanish. -/
theorem id_eq_zero_of_smul {a : FoamDiagrams 1} (u v : a ⟶ a) {k : ℤ} (hk : k ≠ 0)
    (h : k • 𝟙 u = 0) : 𝟙 v = 0 := by
  obtain ⟨x, rfl⟩ : ∃ x, a = PresentedBicategory.mk x := ⟨a.as, rfl⟩
  rcases x with _ | ℓ
  · exact (isZero_of_act_eq_none (R := relations) (fun _ _ _ _ h => h) v rfl).eq_of_src _ _
  · obtain ⟨w, hw⟩ := u
    obtain rfl := word_eq_nil_one w
    refine (smul_one_not_equal ℓ hk ?_).elim
    let u : (PresentedBicategory.mk (some ℓ) : FoamDiagrams 1) ⟶ .mk (some ℓ) := ⟨[], hw⟩
    rw [id_eq_cell, ← int_smul_eq_zsmul inferInstance k] at h
    have e : k • (1 : Cell 1) ∈ foamIdeal (some ℓ) [] [] := cell_eq_zero_iff (f := u) (g := u)
      (hm := Submodule.smul_mem _ k (one_mem_cells _ _)) |>.1 h
    simp only [FoamZero.Equal, ZeroMemClass.coe_zero, sub_zero, SetLike.val_smul]
    exact foamIdeal_le_zeroIdeal e

/-- On one upright the foams from one shift of the identity web to another are multiples of one. -/
theorem exists_generator {x : Option (Labels 1)} {u v : List (Rung 1)}
    (hu : wordAct Rung.act u x = x) (hv : wordAct Rung.act v x = x) (s t : ℤ) :
    ∃ θ : Foam.web u s hu ⟶ Foam.web v t hv, ∀ η, ∃ k : ℤ, η = k • θ := by
  obtain rfl := word_eq_nil_one u
  obtain rfl := word_eq_nil_one v
  rcases x with _ | ℓ
  · refine ⟨0, fun η => ⟨0, ?_⟩⟩
    obtain ⟨c, hc, rfl⟩ := FurtherTheory.FreeFoam.exists_homOf η
    rw [smul_zero]
    exact FurtherTheory.FreeFoam.homOf_eq_zero_iff.2 (mul_one c ▸ mul_mem_ideal_of_mem_cells' hc.1
      (mem_foamIdeal (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩)) (one_mem_cells none [])))
  · obtain ⟨e⟩ := FurtherTheory.FreeFoam.nonempty_equiv_decorations ℓ s t
    have : Subsingleton (FurtherTheory.FreeFoam.Decorations ℓ (s - t)) := ⟨fun p q => by
      have hp := p.2.2
      have hq := q.2.2
      have h₁ := Finset.card_le_univ p.1.1
      have h₂ := Finset.card_le_univ q.1.1
      simp only [Fintype.card_fin] at h₁ h₂
      have h : p.1.1.card = q.1.1.card := by omega
      refine Subtype.ext (Prod.ext ?_ (by omega))
      by_cases h0 : q.1.1.card = 0
      · rw [Finset.card_eq_zero.1 (h.trans h0), Finset.card_eq_zero.1 h0]
      · rw [Finset.eq_univ_of_card q.1.1 (by simp; omega),
          Finset.eq_univ_of_card p.1.1 (by simp; omega)]⟩
    refine ⟨e.symm 1, fun η => ?_⟩
    have h : ∃ k : ℤ, e η = k • 1 := by
      rcases isEmpty_or_nonempty (FurtherTheory.FreeFoam.Decorations ℓ (s - t)) with h | ⟨⟨p⟩⟩
      · exact ⟨0, Subsingleton.elim _ _⟩
      · exact ⟨e η p, funext fun q => by simp [Subsingleton.elim q p]⟩
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by rw [← map_zsmul, ← hk, e.symm_apply_apply]⟩

/-- **One upright.** Between two 1-morphisms of `Foam 1` with only integers as endomorphisms, all
foams are multiples of one of them: two dots are the parameter. -/
theorem exists_foam_generator (a : Foam 1) (f g : a ⟶ a) (hf : ∀ η : f ⟶ f, ∃ k : ℤ, η = k • 𝟙 f)
    (hg : ∀ η : g ⟶ g, ∃ k : ℤ, η = k • 𝟙 g) : ∃ θ : f ⟶ g, ∀ η : f ⟶ g, ∃ k : ℤ, η = k • θ := by
  classical
  have gen (i j) : ∃ θ : f.X i ⟶ g.X j, ∀ η : f.X i ⟶ g.X j, ∃ k : ℤ, η = k • θ := by
    obtain ⟨θ, hθ⟩ := exists_generator (f.X i).1.2 (g.X j).1.2 (f.X i).2 (g.X j).2
    refine ⟨θ PUnit.unit PUnit.unit, fun η => ?_⟩
    obtain ⟨k, hk⟩ := hθ fun _ _ => η
    exact ⟨k, congrFun (congrFun hk PUnit.unit) PUnit.unit⟩
  choose θ k hk using gen
  have sub (f : a ⟶ a) (hf : ∀ η : f ⟶ f, ∃ k : ℤ, η = k • 𝟙 f) (i j : f.ι) : i = j ∨
      𝟙 (f.X i) = 0 := by
    refine or_iff_not_imp_left.2 fun hij => ?_
    obtain ⟨k, hk⟩ := hf fun i' j' => if h : i' = i ∧ j' = i then eqToHom (by rw [h.1, h.2]) else 0
    have h₁ : 𝟙 (f.X i) = k • 𝟙 (f.X i) := by
      have := congrFun (congrFun hk i) i
      rw [dif_pos ⟨rfl, rfl⟩] at this
      exact this.trans (congrArg (k • ·) (Mat_.id_apply_self f i))
    have h₂ : 0 = k • 𝟙 (f.X j) := by
      have := congrFun (congrFun hk j) j
      rw [dif_neg fun h => hij h.1.symm] at this
      exact this.trans (congrArg (k • ·) (Mat_.id_apply_self f j))
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [h₁, zero_smul]
    · exact Subtype.ext (id_eq_zero_of_smul _ _ hk0 (congrArg Subtype.val h₂.symm))
  refine ⟨fun i j => θ i j, fun η => ?_⟩
  by_cases h : ∃ i j, η i j ≠ 0
  · obtain ⟨i, j, -⟩ := h
    refine ⟨k i j (η i j), funext fun i' => funext fun j' => ?_⟩
    change η i' j' = k i j (η i j) • θ i' j'
    rcases sub f hf i' i with rfl | h₀
    · rcases sub g hg j' j with rfl | h₀
      · exact hk _ _ _
      · rw [← Category.comp_id (η i' j'), ← Category.comp_id (θ i' j'), h₀]
        simp
    · rw [← Category.id_comp (η i' j'), ← Category.id_comp (θ i' j'), h₀]
      simp
  · push Not at h
    exact ⟨0, funext fun i => funext fun j => (h i j).trans (zero_smul ℤ _).symm⟩

open FurtherTheory.FreeFoam in
/-- On one upright, with parameter zero, a foam that is not zero has the degree `0` or `2`. -/
theorem degree_zero_or_two {a : FoamZeroDiagrams 1} {f g : a ⟶ a} {n : ℤ} {η : f ⟶ g}
    (h : η ∈ Bicategory.Grading.deg f g n) (hη : η ≠ 0) : n = 0 ∨ n = 2 := by
  obtain ⟨x, rfl⟩ : ∃ x, a = PresentedBicategory.mk x := ⟨a.as, rfl⟩
  obtain ⟨u, hu⟩ := f
  obtain ⟨v, hv⟩ := g
  obtain rfl := word_eq_nil_one u
  obtain rfl := word_eq_nil_one v
  rcases x with _ | ℓ
  · exact (hη ((isZero_of_target_none rfl _).eq_of_tgt η 0)).elim
  · by_contra hn
    obtain ⟨e⟩ := (isFoamBasis_dotProd ℓ).nonempty_deg_equiv
      (f := 𝟙 (PresentedBicategory.mk (some ℓ) : FoamZeroDiagrams 1)) (g := 𝟙 _) n
    refine hη (congrArg Subtype.val (a₁ := ⟨η, h⟩) (a₂ := 0) (e.injective (funext fun S => ?_)))
    have h1 := S.2
    have h2 := Finset.card_le_univ S.1.1
    simp only [Fintype.card_fin] at h2
    omega

/-- **Two dots vanish with the parameter.** On one upright two foams of `FoamZero` in a row, as a
dot and another dot, are zero if nothing goes back from the end of either to its beginning. -/
theorem comp_eq_zero (a : FoamZero 1) (f g h : a ⟶ a) (α : f ⟶ g) (β : g ⟶ h)
    (hα : ∀ θ : g ⟶ f, θ = 0) (hβ : ∀ θ : h ⟶ g, θ = 0) : α ≫ β = 0 := by
  classical
  have two (f g : a ⟶ a) (α : f ⟶ g) (hα : ∀ θ : g ⟶ f, θ = 0) (i j) (hij : α i j ≠ 0) :
      (f.X i).2 - (g.X j).2 = 2 := by
    refine (degree_zero_or_two (α i j).2 fun e => hij (Subtype.ext e)).resolve_left fun hs => ?_
    have he : g.X j = f.X i := Bicategory.Shifted.Hom.ext
      (Subtype.ext ((word_eq_nil_one _).trans (word_eq_nil_one _).symm)) (sub_eq_zero.1 hs).symm
    have e := congrFun (congrFun (hα fun j' i' => if h : j' = j ∧ i' = i then
      eqToHom (by rw [h.1, h.2]; exact he) else 0) j) i
    rw [dif_pos ⟨rfl, rfl⟩] at e
    refine hij ?_
    rw [show α i j = α i j ≫ eqToHom he ≫ eqToHom he.symm by simp, show eqToHom he = 0 from e]
    simp
  refine funext fun i => funext fun k => ?_
  rw [show (α ≫ β) i k = ∑ j, α i j ≫ β j k from rfl]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_contra hne
  have h₁ := two f g α hα i j fun e => hne (by rw [e, Limits.zero_comp])
  have h₂ := two g h β hβ j k fun e => hne (by rw [e, Limits.comp_zero])
  have h₃ := degree_zero_or_two (α i j ≫ β j k).2 fun e => hne (Subtype.ext e)
  omega

/-! ### The Hopf link -/

/-- The resolutions of the Hopf link that closes two crossings of the middle ones of four uprights:
each crossing is replaced by two rungs or by nothing. -/
def hopfWeb (s : Fin 2 → Bool) : List (Rung 4) :=
  let I (b : Bool) : List (Rung 4) := if b then [.single (-1, 1), .single (1, 1)] else []
  [.single (1, 0), .single (1, 2)] ++ I (s 0) ++ I (s 1) ++ [.single (-1, 2), .single (-1, 0)]

/-- They go from `2, 0, 2, 0` to itself. -/
theorem hopfWeb_act (s : Fin 2 → Bool) :
    wordAct Rung.act (hopfWeb s) (some ![2, 0, 2, 0]) = some ![2, 0, 2, 0] := by
  revert s
  decide

/-- **The Hopf link.** Its resolutions with `p` pairs of rungs, shifted by `-p`, are the summands of
degree `p` of a complex, into which the foams of each degree from the empty web have the homology of
the bracket of the Hopf link: the integers, four times. -/
theorem exists_hopf_complex :
    let A : FoamZero 4 := FoamZero.obj 4 (some ![2, 0, 2, 0])
    ∃ C : CochainComplex (A ⟶ A) ℤ,
      (∀ p, Nonempty (C.X p ≅ ⨁ fun s : {s : Fin 2 → Bool // (∑ i, (s i).toNat : ℤ) = p} =>
        FoamZero.web (hopfWeb s) (-p) (hopfWeb_act s))) ∧
      ∀ h k : ℤ,
        let E : A ⟶ A := FoamZero.web [] (-k) rfl
        let T := preadditiveCoyoneda.obj (.op E)
        let H := ((T.mapHomologicalComplex (.up ℤ)).obj C).homology h
        ((h, k) ∈ [((0 : ℤ), (-2 : ℤ)), (0, 0), (2, 2), (2, 4)] → Nonempty (H ≃+ ℤ)) ∧
        ((h, k) ∉ [((0 : ℤ), (-2 : ℤ)), (0, 0), (2, 2), (2, 4)] → Subsingleton H) := by
  intro A
  have h02 : ∀ j, (![2, 0, 2, 0] : Labels 4) j = 0 ∨ (![2, 0, 2, 0] : Labels 4) j = 2 := by decide
  let w : List (Letter 4) := [.rung (.single (1, 0)), .rung (.single (1, 2)), .crossing (1, 1),
    .crossing (1, 1), .rung (.single (-1, 2)), .rung (.single (-1, 0))]
  let B : List (Block 4) := [.ladder [.single (1, 0)], .ladder [.single (1, 2)], .crossing (1, 1),
    .crossing (1, 1), .ladder [.single (-1, 2)], .ladder [.single (-1, 0)]]
  have rung : ∀ {l : Rung 4} {w B} (μ ν : Labels 4), Resolves ![2, 0, 2, 0] w B →
      wordAct Letter.act w (some ![2, 0, 2, 0]) = some μ → l.act (some μ) = some ν →
        Resolves ![2, 0, 2, 0] (.rung l :: w) (.ladder [l] :: B) := fun _ _ h hμ hν =>
    .ladder h hμ hν (by simp) le_rfl (by simp [Letter.step]) hν
  have hB : Resolves ![2, 0, 2, 0] w B :=
    rung ![1, 1, 2, 0] ![2, 0, 2, 0] (rung ![1, 1, 1, 1] ![1, 1, 2, 0]
      (.crossing (μ := ![1, 1, 1, 1]) (.crossing (μ := ![1, 1, 1, 1])
        (rung ![1, 1, 2, 0] ![1, 1, 1, 1]
        (rung ![2, 0, 2, 0] ![1, 1, 2, 0] .nil rfl (by decide)) (by decide) (by decide))
          (by decide) rfl rfl) (by decide) rfl rfl) (by decide) (by decide)) (by decide) (by decide)
  have hw : wordAct Letter.act w (some ![2, 0, 2, 0]) = some ![2, 0, 2, 0] := by decide
  obtain ⟨C, mat, hC, -, hH⟩ := FurtherTheory.FreeFoam.exists_resolutionComplex_bracket h02 hw hB
  have h0 : ∀ s : Fin 2 → Bool, bits s 0 = s 0 := fun s => bits_val s 0
  have h1 : ∀ s : Fin 2 → Bool, bits s 1 = s 1 := fun s => bits_val s 1
  have hres : ∀ s : Fin 2 → Bool, hopfWeb s = resolve B (bits s) := fun s => by
    simp [B, resolve, Block.web, crossingCount, Block.isCrossing, hopfWeb, h0, h1, iWord,
      Step.down, Step.reverse]
  have hdeg : ∀ s : Fin 2 → Bool, (∑ i, (s i).toNat : ℤ) = cubeDegree B (bits s) := fun s => by
    rw [Fin.sum_univ_two]
    cases e₀ : s 0 <;> cases e₁ : s 1 <;>
      simp [B, cubeDegree, Block.degree, crossingCount, Block.isCrossing, h0, h1, e₀, e₁]
  have hC' : IsWebComplex C hopfWeb (fun s => ∑ i, ((s i).toNat : ℤ)) mat :=
    hC.reindex (Equiv.refl (Fin 2 → Bool)) hres hdeg fun _ _ => rfl
  refine ⟨C, FurtherTheory.FreeFoam.nonempty_iso_biproduct hC' hopfWeb_act, fun h k => ?_⟩
  obtain ⟨e⟩ := hH h k
  have hδ : (cubeDegree B fun _ => false) = 0 := by
    simp [B, cubeDegree, Block.degree]
  rw [hδ, sub_zero, sub_zero] at e
  have hD : (linkDiagram ![2, 0, 2, 0] w).Iso Diagram.Example.hopf := by decide +kernel
  obtain ⟨f⟩ := KhovanovB.HomologySanity.bracketHomology_iso_diagram ℤ _ _ hD h k
  have e' := e.trans f.symm.toAddEquiv
  refine ⟨fun hk => ?_, fun hk => e'.toEquiv.subsingleton_congr.2 ?_⟩
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hk
    exacts [(KhovanovB.HomologySanity.bracketHomology_hopf_0_neg2 ℤ).map (e'.trans ·.toAddEquiv),
      (KhovanovB.HomologySanity.bracketHomology_hopf_0_0 ℤ).map (e'.trans ·.toAddEquiv),
      (KhovanovB.HomologySanity.bracketHomology_hopf_2_2 ℤ).map (e'.trans ·.toAddEquiv),
      (KhovanovB.HomologySanity.bracketHomology_hopf_2_4 ℤ).map (e'.trans ·.toAddEquiv)]
  · by_cases hx : ∃ x : KhovanovB.EnhancedState Diagram.Example.hopf, x.height = h ∧ x.qDegree = k
    · obtain ⟨x, rfl, rfl⟩ := hx
      have hx := KhovanovB.HomologySanity.degree_mem KhovanovB.HomologySanity.degrees_hopf x
      generalize x.height = h at hk hx ⊢
      generalize x.qDegree = k at hk hx ⊢
      have hx' : (h, k) ∈ [((0 : ℤ), (2 : ℤ)), (1, 0), (1, 2), (2, 0)] := by
        revert hk
        exact (by decide : ∀ p ∈ _, p ∉ [((0 : ℤ), (-2 : ℤ)), (0, 0), (2, 2), (2, 4)] →
          p ∈ [((0 : ℤ), (2 : ℤ)), (1, 0), (1, 2), (2, 0)]) _ hx
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx'
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hx'
      exacts [KhovanovB.HomologySanity.bracketHomology_hopf_0_2 ℤ,
        KhovanovB.HomologySanity.bracketHomology_hopf_1_0 ℤ,
        KhovanovB.HomologySanity.bracketHomology_hopf_1_2 ℤ,
        KhovanovB.HomologySanity.bracketHomology_hopf_2_0 ℤ]
    · exact KhovanovB.HomologySanity.subsingleton_bracketHomology ℤ Diagram.Example.hopf h k
        fun x hx' => hx ⟨x, hx'⟩

end

end FoamCat.Sl2.FoamTwoCategorySanity
