/-
Tests for the generators and relations of `sl_2` foams.
-/
import Canon.FoamCategories.Sl2.Foam
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.ClosedWebs
import Canon.Lemmas.FurtherTheory.Sl2Foam.Faithful
import Canon.Lemmas.FoamCategories.Sl2.DigonDots
import Canon.Lemmas.FoamCategories.Sl2.DoubleBlocks
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Evaluation
import Canon.Lemmas.FoamCategories.Sl2.Isotopies
import Canon.Lemmas.FoamCategories.Sl2.LocalRelations
import Canon.Lemmas.FoamCategories.Sl2.SaddleNonzero
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Fullness
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Universal
import Canon.LinkPoly.FoamEvaluation.PolynomialValue.Sanity
import Mathlib.Tactic

/-!
# Tests for the generators and relations of `sl_2` foams

* The degrees of dots, saddles, digons, openings of rungs labelled `2` and exchanges, and the
  elementary foams that exist over given labels.
* Every relation is typed: a combination of composable diagrams between its two words. Where its
  ladder passes through the zero object, isotopy imposes nothing.
* The relations are complete: between any two ladders they cut out exactly the combinations that
  evaluate to zero in all colourings. The local relations are their homogeneous consequences.
* The local relations that the source lists generate all of them.
* A digon in a sheet labelled `2` evaluates by the closed formula for theta foams.
* The local relations that the source draws hold between ladders: theta foams, neck-cutting, dots
  that slide across a seam, saddles and handles, digons, squares, bubbles and necks of facets
  labelled `2`. So do folds, saddles of neighbouring rungs and three rungs that pass each other.
* The relations do not collapse: the identity of a ladder is one only if the ladder goes through the
  zero object, the foams have no torsion, and the powers of the parameter are independent.
* The local relations are the combinations whose surfaces in space evaluate to zero however they are
  closed off.
* Where the sphere with three dots is zero too, a combination between closed ladders vanishes
  exactly if every closed foam that it completes has value zero.
* Closed spheres are scalars, except for the sphere with three dots, as which the parameter is
  evaluated.
* Isotopies that the list does not name follow: the parameter passes every ladder, a dot passes a
  distant rung labelled `2`, and a detour of a facet labelled `2` is removed.
* By isotopy alone bent rungs straighten, a dot travels round a tube, over a bulge and past a distant
  rung, an exchange can be undone after a quarter turn, a rung passes two others in either order, a
  rung labelled `2` that closes and opens slides round a double tube, and of two bulges in a row
  either can be straightened.
-/

namespace FoamCat.Sl2.FoamSanity

open PresentedBicategory

noncomputable section

variable {m : ℕ}

/-! ### Elementary foams -/

/-- A dot has degree `2`, the parameter that of two dots, a saddle of two uprights labelled `1`
degree `1`. -/
theorem degree_dot_saddle :
    (Piece.dot 0 : Piece 2 _ _).degree ![1, 1] = 2 ∧
      (Piece.rungDot ((1, 0) : Step 2)).degree ![1, 1] = 2 ∧
      (Piece.param : Piece 2 _ _).degree ![1, 1] = 4 ∧
      (Piece.create ((1, 0) : Step 2)).degree ![1, 1] = 1 ∧
      (Piece.annihilate ((-1, 0) : Step 2)).degree ![1, 1] = 1 := by
  decide

/-- A circle born or dying in a sheet labelled `2` has degree `-1`; in a sheet labelled `1`
beside an empty upright the digon has degree `0`. -/
theorem degree_digon :
    (Piece.create ((1, 0) : Step 2)).degree ![2, 0] = -1 ∧
      (Piece.annihilate ((1, 0) : Step 2)).degree ![2, 0] = -1 ∧
      (Piece.create ((-1, 0) : Step 2)).degree ![0, 2] = -1 ∧
      (Piece.create ((1, 0) : Step 2)).degree ![1, 0] = 0 ∧
      (Piece.create ((-1, 0) : Step 2)).degree ![1, 2] = 0 := by
  decide

/-- Opening a rung labelled `2` has degree `-1`; an exchange has degree `1` for neighbours in one
direction and `0` otherwise. -/
theorem degree_vertices :
    (Piece.split ((1, 0) : Step 2)).degree ![0, 2] = -1 ∧
      (Piece.merge ((1, 0) : Step 2)).degree ![0, 2] = -1 ∧
      (Piece.exchange ((1, 0) : Step 3) (1, 1)).degree ![0, 1, 1] = 1 ∧
      (Piece.exchange ((1, 1) : Step 3) (1, 0)).degree ![1, 0, 2] = 1 ∧
      (Piece.exchange ((1, 0) : Step 3) (-1, 1)).degree ![0, 1, 1] = 0 ∧
      (Piece.exchange ((1, 0) : Step 4) (1, 2)).degree ![0, 1, 0, 1] = 0 := by
  decide

/-- From no rung two opposite rungs are born, but not two equal ones; rungs at different nodes pass
each other, and no rung moves to another node. -/
theorem piece_between :
    Nonempty (Piece 2 [] [.single (1, 0), .single (-1, 0)]) ∧
      IsEmpty (Piece 2 [] [.single (1, 0), .single (1, 0)]) ∧
      Nonempty (Piece 3 [.single (1, 0), .single (1, 1)] [.single (1, 1), .single (1, 0)]) ∧
      IsEmpty (Piece 3 [.single (1, 0)] [.single (1, 1)]) :=
  ⟨⟨.create (1, 0)⟩, ⟨nofun⟩, ⟨.exchange (1, 0) (1, 1)⟩, ⟨nofun⟩⟩

/-- Whatever elementary foam bears the circle of these two rungs in the sheet `2, 0` has degree
`-1`. -/
theorem degree_circle (p : Piece 2 [] [.single (1, 0), .single (-1, 0)]) :
    p.degree ![2, 0] = -1 := by
  cases p
  decide

/-- A dot needs the label `1`; a circle is born from `2, 0` in one direction only; rungs at one
node are not exchanged, and rungs are exchanged only where both orders exist. -/
theorem isFoam_examples :
    (Piece.dot 0 : Piece 2 _ _).IsFoam ![1, 1] ∧ ¬(Piece.dot 0 : Piece 2 _ _).IsFoam ![2, 0] ∧
      (Piece.create ((1, 0) : Step 2)).IsFoam ![2, 0] ∧
      ¬(Piece.create ((-1, 0) : Step 2)).IsFoam ![2, 0] ∧
      (Piece.split ((1, 0) : Step 2)).IsFoam ![0, 2] ∧
      ¬(Piece.exchange ((1, 0) : Step 2) (1, 0)).IsFoam ![0, 2] ∧
      (Piece.exchange ((1, 0) : Step 3) (1, 1)).IsFoam ![0, 1, 1] ∧
      ¬(Piece.exchange ((1, 0) : Step 3) (1, 1)).IsFoam ![1, 0, 2] := by
  decide

/-- Over uprights labelled `0` there are no ladders to move: the parameter is the only elementary
foam there. -/
theorem isFoam_zero_iff (p : Σ s t, Piece m s t) : p.2.2.IsFoam 0 ↔ p = ⟨[], [], .param⟩ := by
  have h1 : ∀ a : Step m, (Rung.single a).act (some 0) = none := fun a => by
    simp [Rung.act, Rung.label]
  have h2 : ∀ a : Step m, (Rung.double a).act (some 0) = none := fun a => by
    simp [Rung.act, Rung.label]
  obtain ⟨s, t, p⟩ := p
  cases p <;> simp [Piece.IsFoam, wordAct, h1, h2]

/-- Dots lie on facets labelled `1` only: opening it is the one elementary foam from a rung
labelled `2`. -/
theorem piece_from_double (a : Step m) {t : List (Rung m)} (p : Piece m [.double a] t) :
    t = [.single a, .single a] := by
  cases p
  rfl

/-- An elementary foam that changes the ladder is determined by the two ladders. -/
theorem piece_eq_of_words {s t : List (Rung m)} (h : s ≠ t) (p q : Piece m s t) : p = q := by
  suffices ∀ p q : Σ s t, Piece m s t, (p.1, p.2.1) = (q.1, q.2.1) → p.1 ≠ p.2.1 → p = q by
    simpa using this ⟨s, t, p⟩ ⟨s, t, q⟩ rfl h
  rintro ⟨s, t, p⟩ ⟨s', t', q⟩ e h
  cases p <;> cases q <;> grind

/-- Over labels `0` and `2` the only elementary foam without rungs is the parameter, of degree
`4`: there is no facet to carry a dot. -/
theorem closed_pieces {ℓ : Labels m} (h02 : ∀ j, ℓ j ≠ 1) {p : Piece m [] []} (h : p.IsFoam ℓ) :
    p.degree ℓ = 4 := by
  cases p with
  | param => rfl
  | dot j => exact absurd h.2.2 (h02 j)

/-- Without rungs there are the parameter and one dot for each upright labelled `1`. -/
theorem ncard_closed_pieces (ℓ : Labels m) :
    {p : Piece m [] [] | p.IsFoam ℓ}.ncard = (Finset.univ.filter fun j => ℓ j = 1).card + 1 := by
  classical
  have h : {p : Piece m [] [] | p.IsFoam ℓ} =
      insert Piece.param ((Finset.univ.filter fun j => ℓ j = 1).image Piece.dot : Set _) := by
    ext p
    cases p <;> simp [Piece.IsFoam]
  rw [h, Set.ncard_insert_of_notMem (by simp), Set.ncard_coe_finset,
    Finset.card_image_of_injective _ fun _ _ => Piece.dot.inj]

/-- Where there is no foam the combination is zero; where there is one it is that diagram. -/
theorem foamCell_values (u v : List (Rung 2)) :
    foamCell none u (.dot 0) v = 0 ∧ foamCell (some ![2, 0]) u (.dot 0) [] = 0 ∧
      foamCell (some ![1, 0]) u (.dot 0) [] =
        FreeAlgebra.ι ℤ (u, (⟨(![1, 0], ⟨[], [], .dot 0⟩), by decide⟩ : Gen 2), []) := by
  refine ⟨?_, ?_, ?_⟩
  · have : wordAct Rung.act v (none : Option (Labels 2)) = none := by
      induction v with
      | nil => rfl
      | cons l v ih => simp [ih]
    simp [foamCell, this]
  · simp [foamCell, show ¬(Piece.dot 0 : Piece 2 _ _).IsFoam ![2, 0] by decide]
  · simp [foamCell, show (Piece.dot 0 : Piece 2 _ _).IsFoam ![1, 0] by decide]
    rfl

/-! ### The relations are combinations of composable foams -/

/-- A relation is a combination of diagrams between its two words. -/
theorem foamCell_cells {x : Option (Labels m)} {u v a b s t : List (Rung m)} (p : Piece m s t)
    (ha : u ++ s ++ v = a) (hb : u ++ t ++ v = b) :
    foamCell x u p v ∈ foamCells x a b :=
  ha ▸ hb ▸ foamCell_mem_cells u p v

/-- Closing and opening a rung labelled `2` goes from two equal rungs to themselves. -/
theorem mergeSplit_cells {x : Option (Labels m)} {u v s t : List (Rung m)} (a : Step m)
    (hs : u ++ [.single a, .single a] ++ v = s) (ht : u ++ [.single a, .single a] ++ v = t) :
    mergeSplit x u a v ∈ foamCells x s t :=
  hs ▸ ht ▸ mergeSplit_mem_cells u a v

/-- Passing two rungs goes between the two orders. -/
theorem pass_cells {x : Option (Labels m)} {u v s t : List (Rung m)} (a b : Step m)
    (hs : u ++ [.single a, .single b] ++ v = s) (ht : u ++ [.single b, .single a] ++ v = t) :
    pass x u a b v ∈ foamCells x s t := by
  subst hs ht
  unfold pass
  split_ifs with h
  · subst h
    exact mergeSplit_cells a rfl rfl
  · exact foamCell_cells _ rfl rfl

/-- The region of a generating foam is below its words: over `1, 1` the dot on a rung that goes
to `2, 0` is a foam from that rung to itself. -/
theorem rungDot_mem_cells :
    foamCell (some ![1, 1]) [] (.rungDot ((1, 0) : Step 2)) [] ∈
      cells ℤ Rung.act Gen.reg Gen.dom Gen.cod (some ![1, 1]) [.single ((1, 0) : Step 2)]
        [.single (1, 0)] :=
  foamCell_cells _ rfl rfl

/-- Every relation of isotopy is a combination of composable diagrams between its two words, with
`1` the empty diagram on a word. -/
theorem isotopyRelation_mem_cells {x : Option (Labels m)} {u v : List (Rung m)} {ρ : Cell m}
    (h : IsotopyRelation x u v ρ) : ρ ∈ foamCells x u v := by
  cases h with
  | interchange p q mid =>
    exact sub_mem
      (mul_mem_cells (foamCell_cells _ (by simp [List.append_assoc]) rfl)
        (foamCell_cells _ (by simp [List.append_assoc]) (by simp [List.append_assoc])))
      (mul_mem_cells (foamCell_cells _ (by simp [List.append_assoc]) rfl)
        (foamCell_cells _ (by simp [List.append_assoc]) (by simp [List.append_assoc])))
  | zigzag_left a =>
    exact sub_mem (mul_mem_cells (foamCell_cells _ rfl rfl) (foamCell_cells _
      (by simp [Step.reverse_reverse]) rfl)) (one_mem_cells _ _)
  | zigzag_right a =>
    exact sub_mem (mul_mem_cells (foamCell_cells _ rfl rfl) (foamCell_cells _
      (by simp [Step.reverse_reverse]) rfl)) (one_mem_cells _ _)
  | param_past r => exact sub_mem (foamCell_cells _ rfl rfl) (foamCell_cells _ rfl rfl)
  | rungDot_create a =>
    exact sub_mem (mul_mem_cells (foamCell_cells _ rfl rfl)
      (foamCell_cells _ rfl rfl)) (mul_mem_cells (foamCell_cells _ rfl rfl)
      (foamCell_cells _ rfl rfl))
  | dot_past r j _ _ => exact sub_mem (foamCell_cells _ rfl rfl) (foamCell_cells _ rfl rfl)
  | dot_source a _ _ _ => exact sub_mem (foamCell_cells _ rfl rfl) (foamCell_cells _ rfl rfl)
  | dot_target a _ _ _ => exact sub_mem (foamCell_cells _ rfl rfl) (foamCell_cells _ rfl rfl)
  | exchange_rotate a b _ =>
    exact sub_mem (mul_mem_cells (mul_mem_cells (foamCell_cells _ rfl rfl)
      (foamCell_cells _ (by simp [Step.reverse_reverse]) rfl))
      (foamCell_cells _ rfl rfl)) (foamCell_cells _ rfl rfl)
  | mergeSplit_rotate a =>
    exact sub_mem (mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells
      (foamCell_cells _ rfl rfl) (foamCell_cells _
      (by simp [Step.reverse_reverse]) rfl))
      (mergeSplit_cells _ (by simp [Step.reverse_reverse]) rfl))
      (foamCell_cells _ rfl rfl)) (foamCell_cells _ rfl rfl))
      (mergeSplit_cells _ rfl rfl)
  | exchange_inverse a b _ _ =>
    exact sub_mem (mul_mem_cells (foamCell_cells _ rfl rfl)
      (foamCell_cells _ rfl rfl)) (one_mem_cells _ _)
  | pass_triple a b c _ _ _ _ =>
    exact sub_mem
      (mul_mem_cells (mul_mem_cells (pass_cells _ _ rfl rfl) (pass_cells _ _ rfl rfl))
        (pass_cells _ _ rfl rfl))
      (mul_mem_cells (mul_mem_cells (pass_cells _ _ rfl rfl) (pass_cells _ _ rfl rfl))
        (pass_cells _ _ rfl rfl))
  | detour a _ _ _ _ =>
    exact sub_mem (mul_mem_cells (foamCell_cells _ rfl rfl) (foamCell_cells _ rfl rfl))
      (one_mem_cells _ _)
  | detour_inverse a _ _ _ _ =>
    exact sub_mem (mul_mem_cells (foamCell_cells _ rfl rfl) (foamCell_cells _ rfl rfl))
      (one_mem_cells _ _)
  | dot_exchange_left a b _ =>
    exact sub_mem (mul_mem_cells (foamCell_cells _ rfl rfl)
      (foamCell_cells _ rfl rfl)) (mul_mem_cells (foamCell_cells _ rfl rfl)
      (foamCell_cells _ rfl rfl))
  | dot_exchange_right a b _ =>
    exact sub_mem (mul_mem_cells (foamCell_cells _ rfl rfl)
      (foamCell_cells _ rfl rfl)) (mul_mem_cells (foamCell_cells _ rfl rfl)
      (foamCell_cells _ rfl rfl))

/-- Over labels from which the ladder `u` passes through the zero object, isotopy imposes
nothing. -/
theorem isotopyRelation_eq_zero {x : Option (Labels m)} {u v : List (Rung m)} {ρ : Cell m}
    (h : IsotopyRelation x u v ρ) (hu : wordAct Rung.act u x = none) : ρ = 0 := by
  have leaf {s t v : List (Rung m)} (p : Piece m s t) (h : wordAct Rung.act (s ++ v) x = none) :
      foamCell x [] p v = 0 := by
    rw [wordAct_append] at h
    unfold foamCell
    split
    · rfl
    · rename_i hv
      exact dif_neg fun hp => by simp [hv, Option.isSome_iff_ne_none.1 hp.1] at h
  have passLeaf {a b : Step m} {v : List (Rung m)}
      (h : wordAct Rung.act ([.single a, .single b] ++ v) x = none) : pass x [] a b v = 0 := by
    unfold pass mergeSplit
    split_ifs with e
    · subst e
      rw [leaf _ h, zero_mul]
    · exact leaf _ h
  have next {s t : List (Rung m)} {α β : Cell m} (hα : α ∈ foamCells x s t)
      (hs : wordAct Rung.act s x = none) (hβ : wordAct Rung.act t x = none → β = 0) :
      α * β = 0 := by
    by_cases e : wordAct Rung.act s x = wordAct Rung.act t x
    · rw [hβ (e ▸ hs), mul_zero]
    · rw [eq_zero_of_wordAct_ne hα e, zero_mul]
  cases h with
  | interchange p q mid =>
    rw [leaf p (by simpa using hu), next (foamCell_cells q (by simp) rfl) hu fun h =>
      leaf p (by simpa using h)]
    simp
  | zigzag_left a h => exact absurd hu h
  | zigzag_right a h => exact absurd hu h
  | param_past r h => exact absurd hu h
  | rungDot_create a => simp [leaf (.create a) (v := []) hu]
  | dot_past r j _ _ h => exact absurd hu h
  | dot_source a _ _ _ h => exact absurd hu h
  | dot_target a _ _ _ => simp [leaf (.rungDot a) (v := []) hu, leaf (.dot a.target) hu]
  | exchange_rotate a b _ =>
    simp [leaf (.create a.reverse) hu, leaf (.exchange b a.reverse) (v := []) hu]
  | mergeSplit_rotate a =>
    simp [leaf (.create a.reverse) hu, mergeSplit, leaf (.merge a.reverse) (v := []) hu]
  | exchange_inverse a b _ _ h => exact absurd hu h
  | pass_triple a b c _ _ _ _ =>
    rw [passLeaf hu, next (pass_cells b c rfl rfl) hu passLeaf]
    simp
  | detour a _ _ _ _ => simp_all
  | detour_inverse a ℓ hx hs ht =>
    subst hx
    rw [wordAct_digon (by simp [ht]) (by simp [hs])] at hu
    simp at hu
  | dot_exchange_left a b _ =>
    simp [leaf (.rungDot a) hu, leaf (.exchange a b) (v := []) hu]
  | dot_exchange_right a b _ =>
    rw [next (foamCell_cells _ rfl rfl) hu (leaf (.exchange a b) (v := [])),
      leaf (.exchange a b) (v := []) hu]
    simp

/-- Every local relation is a combination of composable diagrams between its two words. -/
theorem localRelation_mem_cells {x : Option (Labels m)} {u v : List (Rung m)} {ρ : Cell m}
    (h : LocalRelation x u v ρ) : ρ ∈ foamCells x u v := by
  obtain ⟨ρ, hρ, -, -, rfl⟩ := h
  rwa [FurtherTheory.PresentedBaseChange.toRing_int]

/-! ### The evaluation decides -/

section Evaluation

variable {x : Option (Labels m)} {u v : List (Rung m)} {ρ : Cell m}

/-- **Completeness.** Over any labels and between any two ladders a combination of foams vanishes
exactly if it evaluates to zero on every colouring of the ladder below it, the two pigments being
opposite values with a transcendental square. So whatever has the same evaluation, as isotopic
foams have, is identified by the relations. -/
theorem relations_iff_evaluation {K : Type*} [Field K] {σ : Bool → K} (hne : σ false ≠ σ true)
    (hadd : σ false + σ true = 0)
    (hval : ∀ f : Polynomial ℤ, f.eval₂ (Int.castRingHom K) (σ false ^ 2) = 0 → f = 0)
    (hρ : ρ ∈ foamCells x u v) :
    ρ ∈ foamIdeal x u v ↔
      ∀ s, IsPath Colouring.fits Colouring.rungMove x u s →
        Colouring.evaluation σ ρ (Finsupp.single s 1) = 0 :=
  (FurtherTheory.Sl2Foam.mem_foamIdeal_iff_invisible hne hadd hval hρ).trans
    (forall₂_congr fun _ hs => (Colouring.evaluation_eq_zero_iff hne hρ hs).symm)

/-- The local relations are complete: whatever is homogeneous and follows from the relations is one
of them. -/
theorem localRelation_iff_mem (hρ : ρ ∈ foamCells x u v)
    (hd : ∃ d, ρ ∈ PreCell.homogeneousPart ℤ Gen.degree d) :
    LocalRelation x u v ρ ↔ ρ ∈ foamIdeal x u v :=
  ⟨fun h => mem_foamIdeal (Or.inr (Or.inl h)) hρ, fun h => ⟨ρ, hρ, hd,
    (relations_iff_evaluation Colouring.genericVar_ne Colouring.genericVar_add
      (fun _ => Colouring.eq_zero_of_eval₂_genericVar) hρ).1 h,
    FurtherTheory.PresentedBaseChange.toRing_int ρ⟩⟩

/-- **The list of the source generates.** Isotopies, ten local relations that the source draws
(`ListedRelation`) and the vanishing of the zero object have all relations as their consequences. -/
theorem listedRelations_generate (x : Option (Labels m)) (u v : List (Rung m)) :
    ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod listedRelations x u v = foamIdeal x u v :=
  FurtherTheory.Sl2Foam.ideal_listedRelations x u v

/-- A homogeneous combination of foams is a local relation exactly if it follows from the list. -/
theorem localRelation_iff_listed (hρ : ρ ∈ foamCells x u v)
    (hd : ∃ d, ρ ∈ PreCell.homogeneousPart ℤ Gen.degree d) :
    LocalRelation x u v ρ ↔ ρ ∈ ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod listedRelations x u v :=
  (localRelation_iff_mem hρ hd).trans (SetLike.ext_iff.1 (listedRelations_generate x u v) ρ).symm

/-- Every relation of isotopy holds in the evaluation by two different values of the pigments. -/
theorem isotopyRelation_evaluation (h : IsotopyRelation x u v ρ) {K : Type} [Field K]
    {σ : Bool → K} (hne : σ false ≠ σ true) {s : List (Colouring m)}
    (hs : IsPath Colouring.fits Colouring.rungMove x u s) :
    Colouring.evaluation σ ρ (Finsupp.single s 1) = 0 :=
  (Colouring.evaluation_eq_zero_iff hne (isotopyRelation_mem_cells h) hs).2
    (Colouring.pathOp_isotopy hne h hs)

/-- Isotopic foams evaluate equally: over the integers the relations of isotopy are local relations
too. -/
theorem isotopyRelation_localRelation (h : IsotopyRelation x u v ρ) : LocalRelation x u v ρ :=
  ⟨ρ, isotopyRelation_mem_cells h, h.homogeneous,
    fun _ hs => isotopyRelation_evaluation h Colouring.genericVar_ne hs,
    FurtherTheory.PresentedBaseChange.toRing_int ρ⟩

/-- Every local relation holds in the evaluation by two opposite values of the pigments, the
parameter being their square. -/
theorem localRelation_evaluation (h : LocalRelation x u v ρ) {K : Type} [Field K] {σ : Bool → K}
    (hne : σ false ≠ σ true) (hadd : σ false + σ true = 0) {s : List (Colouring m)}
    (hs : IsPath Colouring.fits Colouring.rungMove x u s) :
    Colouring.evaluation σ ρ (Finsupp.single s 1) = 0 :=
  (Colouring.evaluation_eq_zero_iff hne (localRelation_mem_cells h) hs).2
    (Colouring.pathOp_local hne hadd h hs)

end Evaluation

/-- **The closed formula.** A digon in a sheet labelled `2`, with `i` dots on its left half and `j`
on its right half, evaluates to a sum over the two colourings of its halves: the product of the
variables of the dots, over the difference of the variables of the right and the left half. -/
theorem evaluation_theta {K : Type} [Field K] (σ : Bool → K) (i j : ℕ) {s : List (Colouring 2)}
    (hs : IsPath Colouring.fits Colouring.rungMove (some ![2, 0]) [] s) :
    let x : Option (Labels 2) := some ![2, 0]
    let a : Step 2 := (1, 0)
    let L := foamCell x [.single a] (.dot a.left) [.single a.reverse]
    let R := foamCell x [.single a] (.dot a.right) [.single a.reverse]
    Colouring.evaluation σ
        (foamCell x [] (.create a) [] * (L ^ i * R ^ j) * foamCell x [] (.annihilate a) [])
        (Finsupp.single s 1) =
      Finsupp.single s (∑ p, σ (!p) ^ i * σ p ^ j / (σ p - σ (!p))) := by
  intro x a L R
  -- the colourings of the labels `2, 0` and of the middle of the digon
  let base : Colouring 2 := fun _ j => decide (j = 0)
  let mid (p : Bool) : Colouring 2 := fun q j => decide (q = p ↔ j = 1)
  obtain rfl : s = [base] := by
    obtain ⟨⟨R, rfl⟩, _, h, hR⟩ := hs
    cases h
    exact congrArg (fun R => [R]) ((by decide : ∀ R : Colouring 2,
      some ![2, 0] = some (Colouring.labels R) → R = fun _ j => decide (j = 0)) R hR)
  -- an elementary foam acts on the levels between those of the rungs around it
  have key : ∀ {u v w w' : List (Rung 2)} {p : Piece 2 w w'} {ℓ : Labels 2}
      (pre t post : List (Colouring 2)) (r : K), wordAct Rung.act v x = some ℓ → p.IsFoam ℓ →
      pre.length = u.length → post.length = v.length →
      Colouring.evaluation σ (foamCell x u p v) (Finsupp.single (pre ++ t ++ post) r) =
        embed K pre post (r • Colouring.pieceValue σ p t) := by
    intro u v w w' p ℓ pre t post r h hp hpre hpost
    rw [foamCell, h]
    simp only [dif_pos hp]
    rw [Colouring.evaluation, pathOp_ι, map_smul, ← labelOp_single_of_eq
      (fun g : Gen 2 => Colouring.pieceValue σ g.1.2.2.2) ⟨(ℓ, ⟨w, w', p⟩), hp⟩ rfl hpre hpost rfl,
      ← map_smul,
      Finsupp.smul_single, smul_eq_mul, mul_one]
  have hmul : ∀ (b c : Cell 2) (v : List (Colouring 2) →₀ K), Colouring.evaluation σ (b * c) v =
      Colouring.evaluation σ c (Colouring.evaluation σ b v) := fun b c v => by
    rw [Colouring.evaluation, pathOp_mul]
    rfl
  have hdot : ∀ (t : Fin 2) (n : ℕ) (p : Bool) (r : K), Colouring.evaluation σ
      (foamCell x [.single a] (.dot t) [.single a.reverse] ^ n)
        (Finsupp.single [base, mid p, base] r) =
      Finsupp.single [base, mid p, base] (r * σ (mid p true t) ^ n) := by
    intro t n
    induction n with
    | zero => exact fun p r => by simp [Colouring.evaluation, pathOp_one]
    | succ n ih =>
      intro p r
      have h := key (u := [.single a]) (v := [.single a.reverse]) (p := .dot t) (ℓ := ![1, 1])
        [base] [mid p] [base] (r * σ (mid p true t) ^ n) (by decide)
        ((by decide : ∀ t : Fin 2, (Piece.dot t).IsFoam ![1, 1]) t) rfl rfl
      rw [pow_succ, hmul, ih]
      refine h.trans ?_
      simp [Colouring.pieceValue, pow_succ, mul_assoc]
  have hC := key (u := []) (v := []) (p := .create a) (ℓ := ![2, 0]) [] [base] [] 1 rfl
    (by decide) rfl rfl
  have hA : ∀ p r, _ := fun p r => key (u := []) (v := []) (p := .annihilate a) (ℓ := ![2, 0])
    [] [base, mid p, base] [] r rfl (by decide) rfl rfl
  have e₁ : ∀ p, Colouring.CanMove a.reverse p base ∧ Colouring.move a.reverse p base = mid p ∧
    base p a.source = false ∧ base p a.target = true := by decide
  have e₂ : ∀ p q, mid p = mid q ↔ p = q := by decide
  have e₃ : ∀ p, mid p true a.left = !p ∧ mid p true a.right = p := by decide
  have e₄ : ((a.1 : ℤ) : K) = 1 := by simp [a]
  simp only [List.append_nil, List.nil_append] at hC hA
  rw [hmul, hmul, hC]
  simp [Colouring.pieceValue, e₁, e₂, e₃, L, R, hdot, hmul, hA, Colouring.across, e₄,
    ← Finsupp.single_add, div_eq_mul_inv]

/-! ### The local relations of the source -/

section Source

/-- What is homogeneous and follows from the relations is a local relation. -/
theorem localRelation_of_mem {x : Option (Labels m)} {u v : List (Rung m)} {ρ : Cell m} {d : ℤ}
    (hd : ρ ∈ PreCell.homogeneousPart ℤ Gen.degree d) (hρ : ρ ∈ foamCells x u v)
    (h : ρ ∈ foamIdeal x u v) : LocalRelation x u v ρ :=
  (localRelation_iff_mem hρ ⟨d, hd⟩).2 h

/-- Dots on the two sides of a seam are opposite (p. 62): where two uprights labelled `1` are merged
into a `2`, the dot below on the first and the dot above on the second. -/
theorem localRelation_seam (a : Step m) (ℓ : Labels m) (hs : ℓ a.source = 1)
    (ht : ℓ a.target = 1) :
    LocalRelation (some ℓ) [.single a] [.single a]
      (foamCell (some ℓ) [.single a] (.dot a.source) [] +
        foamCell (some ℓ) [.single a] (.dot a.target) []) := by
  have h₁ : foamCell (some ℓ) [] (.rungDot a) [] - foamCell (some ℓ) [.single a] (.dot a.source) []
      ∈ foamIdeal (some ℓ) [.single a] [.single a] :=
    mem_of_isotopy (.dot_source a ℓ rfl hs ·)
      (sub_mem (foamCell_cells _ rfl rfl) (foamCell_cells _ rfl rfl))
  have h₂ := LocalRelation.dot_slide_target (x := some ℓ) a ℓ rfl ht
  have h₂' := mem_foamIdeal (Or.inr (Or.inl h₂)) (localRelation_mem_cells h₂)
  refine localRelation_of_mem (add_mem dot_mem dot_mem)
    (add_mem (foamCell_cells _ rfl rfl) (foamCell_cells _ rfl rfl)) ?_
  convert sub_mem h₂' h₁ using 1
  abel

/-- The theta foams (p. 51): a digon in a sheet labelled `2` is `0` without a dot and with a dot on
each half, `1` with a dot on the right half, and `-1` with a dot on the left half. -/
theorem localRelation_theta :
    let x : Option (Labels 2) := some ![2, 0]
    let a : Step 2 := (1, 0)
    let C := foamCell x [] (.create a) []
    let A := foamCell x [] (.annihilate a) []
    let L := foamCell x [.single a] (.dot a.left) [.single a.reverse]
    let R := foamCell x [.single a] (.dot a.right) [.single a.reverse]
    LocalRelation x [] [] (C * A) ∧ LocalRelation x [] [] (C * R * A - 1) ∧
      LocalRelation x [] [] (C * L * A + 1) ∧ LocalRelation x [] [] (C * (L * R) * A) := by
  intro x a C A L R
  have hC : C ∈ foamCells x [] [.single a, .single a.reverse] := foamCell_cells _ rfl rfl
  have hA : A ∈ foamCells x [.single a, .single a.reverse] [] := foamCell_cells _ rfl rfl
  have hD : ∀ t n, foamCell x [.single a] (.dot t) [.single a.reverse] ^ n ∈
      foamCells x [.single a, .single a.reverse] [.single a, .single a.reverse] := fun t n => by
    induction n with
    | zero => exact one_mem_cells _ _
    | succ n ih =>
      rw [pow_succ]
      exact mul_mem_cells ih (foamCell_cells _ rfl rfl)
  have dC : C ∈ degreePart (-1) := mem_homogeneousPart_of_eq create_mem (by decide)
  have dA : A ∈ degreePart (-1) := mem_homogeneousPart_of_eq annihilate_mem (by decide)
  have dD : ∀ t (n : ℕ), foamCell x [.single a] (.dot t) [.single a.reverse] ^ n ∈
      degreePart (2 * n) := fun t n => by
    induction n with
    | zero => exact one_mem_homogeneousPart
    | succ n ih =>
      rw [pow_succ]
      exact mem_homogeneousPart_of_eq (mul_mem_homogeneousPart ih dot_mem) (by push_cast; ring)
  have hsub : ∀ {K : Type} [Field K] (σ : Bool → K) (D : Cell 2) (n : ℤ) s,
      Colouring.evaluation σ (D - n • 1) (Finsupp.single s 1) =
        Colouring.evaluation σ D (Finsupp.single s 1) - Finsupp.single s (n : K) := by
    intro K _ σ D n s
    rw [Colouring.evaluation, map_sub, LinearMap.sub_apply, map_zsmul, pathOp_one]
    simp [Colouring.evaluation]
  -- a closed foam that is an integer in the closed formula is this integer
  have key : ∀ (i j : ℕ) (n : ℤ), (n = 0 ∨ i + j = 1) →
      (∑ p, Colouring.genericVar (!p) ^ i * Colouring.genericVar p ^ j /
        (Colouring.genericVar p - Colouring.genericVar (!p)) = n) →
      LocalRelation x [] [] (C * (L ^ i * R ^ j) * A - n • 1) := by
    intro i j n hn h
    refine ⟨_, sub_mem (mul_mem_cells (mul_mem_cells hC (mul_mem_cells (hD _ i) (hD _ j))) hA)
      (zsmul_mem (one_mem_cells _ _) n), ⟨-1 + (2 * i + 2 * j) + -1, sub_mem
        (mul_mem_homogeneousPart (mul_mem_homogeneousPart dC
          (mul_mem_homogeneousPart (dD _ i) (dD _ j))) dA) ?_⟩,
      fun s hs => ?_, FurtherTheory.PresentedBaseChange.toRing_int _⟩
    · rcases hn with rfl | hn
      · rw [zero_smul]
        exact zero_mem _
      · exact mem_homogeneousPart_of_eq (smul_one_mem n) (by omega)
    · have e : Colouring.evaluation Colouring.genericVar (C * (L ^ i * R ^ j) * A)
          (Finsupp.single s 1) = _ := evaluation_theta Colouring.genericVar i j hs
      rw [hsub, e, h, sub_self]
  have hX := RatFunc.X_ne_zero (K := ℚ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using key 0 0 0 (.inl rfl) (by simp [Colouring.genericVar]; ring)
  · simpa using key 0 1 1 (.inr rfl) (by simp [Colouring.genericVar]; field_simp; norm_num)
  · simpa using key 1 0 (-1) (.inr rfl) (by simp [Colouring.genericVar]; field_simp; norm_num)
  · simpa using key 1 1 0 (.inl rfl) (by simp [Colouring.genericVar]; ring)

/-- The two neck-cutting relations (pp. 48 and 53) of a digon in a sheet labelled `2`: with the dots
on one of the two facets the two terms are added, with the dots on the two facets subtracted. -/
theorem localRelation_neck :
    let x : Option (Labels 2) := some ![2, 0]
    let a : Step 2 := (1, 0)
    let C := foamCell x [] (.create a) []
    let A := foamCell x [] (.annihilate a) []
    let L := foamCell x [.single a] (.dot a.left) [.single a.reverse]
    let R := foamCell x [.single a] (.dot a.right) [.single a.reverse]
    let r : Cell 2 → Prop :=
      LocalRelation x [.single a, .single a.reverse] [.single a, .single a.reverse]
    r (A * C * R + R * A * C - 1) ∧ r (A * C * R - L * A * C - 1) := by
  intro x a C A L R r
  set w : List (Rung 2) := [.single a, .single a.reverse]
  set I := foamIdeal x w w
  set f := foamCell x [] (.rungDot a) [.single a.reverse]
  set g := foamCell x [.single a] (.rungDot a.reverse) []
  have hC : C ∈ foamCells x [] w := foamCell_cells _ rfl rfl
  have hA : A ∈ foamCells x w [] := foamCell_cells _ rfl rfl
  have hL : L ∈ foamCells x w w := foamCell_cells _ rfl rfl
  have hR : R ∈ foamCells x w w := foamCell_cells _ rfl rfl
  have dC : C ∈ degreePart (-1) := mem_homogeneousPart_of_eq create_mem (by decide)
  have dA : A ∈ degreePart (-1) := mem_homogeneousPart_of_eq annihilate_mem (by decide)
  have hplus : A * C * R + R * A * C - 1 ∈ I := neck_right (a := a) (ℓ := ![2, 0]) rfl rfl
  have hseam : L + R ∈ I := by
    have hμ : wordAct Rung.act [Rung.single a.reverse] (some ![2, 0]) = some ![1, 1] := by decide
    have h := localRelation_seam a ![1, 1] rfl rfl
    have h := mem_foamIdeal (Or.inr (Or.inl h)) (localRelation_mem_cells h)
    rw [← hμ] at h
    have h' := whisk_mem_ideal (R := relations) (a := some ![2, 0]) [] [Rung.single a.reverse] h
    rw [map_add, whisk_foamCell, whisk_foamCell] at h'
    rw [add_comm]
    exact h'
  have hminus : A * C * R - L * A * C - 1 ∈ I := by
    rw [show A * C * R - L * A * C - 1 = (A * C * R + R * A * C - 1) - (L + R) * (A * C) by
      noncomm_ring]
    exact sub_mem hplus (mul_mem_ideal_of_mem_cells hseam (mul_mem_cells hA hC))
  have d₁ : A * C * R ∈ degreePart 0 := mem_homogeneousPart_of_eq
    (mul_mem_homogeneousPart (mul_mem_homogeneousPart dA dC) dot_mem) rfl
  have d₂ : ∀ {D}, D ∈ degreePart 2 → D * A * C ∈ degreePart 0 := fun hD =>
    mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart hD dA) dC) rfl
  have hAC := mul_mem_cells (mul_mem_cells hA hC) hR
  exact ⟨localRelation_of_mem (sub_mem (add_mem d₁ (d₂ dot_mem)) one_mem_homogeneousPart)
      (sub_mem (add_mem hAC (mul_mem_cells (mul_mem_cells hR hA) hC)) (one_mem_cells _ _)) hplus,
    localRelation_of_mem (sub_mem (sub_mem d₁ (d₂ dot_mem)) one_mem_homogeneousPart)
      (sub_mem (sub_mem hAC (mul_mem_cells (mul_mem_cells hL hA) hC)) (one_mem_cells _ _)) hminus⟩

/-- Two dots on a facet labelled `1` are the sphere with three dots (p. 67). -/
theorem localRelation_two_dots (ℓ : Labels m) (j : Fin m) (h : ℓ j = 1) :
    LocalRelation (some ℓ) [] []
      (foamCell (some ℓ) [] (.dot j) [] * foamCell (some ℓ) [] (.dot j) [] -
        foamCell (some ℓ) [] .param []) :=
  .two_dots j ℓ rfl h

/-- A digon with three dots in a sheet labelled `2` is the sphere with three dots. -/
theorem localRelation_three_dots :
    let x : Option (Labels 2) := some ![2, 0]
    let a : Step 2 := (1, 0)
    let R := foamCell x [.single a] (.dot a.right) [.single a.reverse]
    LocalRelation x [] []
      (foamCell x [] (.create a) [] * (R * R * R) * foamCell x [] (.annihilate a) [] -
        foamCell x [] .param []) := by
  intro x a R
  set C := foamCell x [] (.create a) []
  set A := foamCell x [] (.annihilate a) []
  set w : List (Rung 2) := [.single a, .single a.reverse]
  set P₀ := foamCell x [] .param []
  set P₁ := foamCell x [.single a] .param [.single a.reverse]
  set P₂ := foamCell x [] .param w
  have hC : C ∈ foamCells x [] w := foamCell_cells _ rfl rfl
  have hA : A ∈ foamCells x w [] := foamCell_cells _ rfl rfl
  have hR : R ∈ foamCells x w w := foamCell_cells _ rfl rfl
  have hP₀ : P₀ ∈ foamCells x [] [] := foamCell_cells _ rfl rfl
  have hμ : wordAct Rung.act [Rung.single a.reverse] x = some ![1, 1] := by decide
  have h₁ : R * R - P₁ ∈ foamIdeal x w w := by
    have h := whisk_mem_ideal (R := relations) (a := x) [.single a] [.single a.reverse]
      (dot_sq (y := wordAct Rung.act [Rung.single a.reverse] x) a.right hμ rfl)
    rw [map_sub, map_mul, whisk_foamCell, whisk_foamCell] at h
    exact h
  have h₂ : P₁ - P₂ ∈ foamIdeal x w w := by
    have h := whisk_mem_ideal (R := relations) (a := x) [] [.single a.reverse]
      (mem_of_isotopy (x := wordAct Rung.act [Rung.single a.reverse] x)
        (.param_past (.single a) ·)
        (sub_mem (foamCell_cells _ (by simp) (by simp))
          (foamCell_cells _ rfl rfl)))
    rw [map_sub, whisk_foamCell, whisk_foamCell] at h
    exact h
  have h₃ : P₂ * R - R * P₂ ∈ foamIdeal x w w := param_interchange hR
  have h₄ : P₂ * A - A * P₀ ∈ foamIdeal x w [] := param_interchange hA
  have h₅ : C * R * A - 1 ∈ foamIdeal x [] [] := dottedDigon_right rfl rfl
  refine localRelation_of_mem (d := 4) (sub_mem (mem_homogeneousPart_of_eq
      (mul_mem_homogeneousPart (mul_mem_homogeneousPart create_mem (mul_mem_homogeneousPart
        (mul_mem_homogeneousPart dot_mem dot_mem) dot_mem)) annihilate_mem) (by decide)) param_mem)
    (sub_mem (mul_mem_cells (mul_mem_cells hC (mul_mem_cells (mul_mem_cells hR hR) hR)) hA) hP₀) ?_
  rw [show C * (R * R * R) * A - P₀ = C * ((R * R - P₁) * R) * A + C * ((P₁ - P₂) * R) * A +
    C * (P₂ * R - R * P₂) * A + C * R * (P₂ * A - A * P₀) + (C * R * A - 1) * P₀ by noncomm_ring]
  refine add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) (mul_mem_ideal_of_mem_cells h₅ hP₀)
  · exact mul_mem_ideal_of_mem_cells
      (mul_mem_ideal_of_mem_cells' hC (mul_mem_ideal_of_mem_cells h₁ hR)) hA
  · exact mul_mem_ideal_of_mem_cells
      (mul_mem_ideal_of_mem_cells' hC (mul_mem_ideal_of_mem_cells h₂ hR)) hA
  · exact mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hC h₃) hA
  · exact mul_mem_ideal_of_mem_cells' (mul_mem_cells hC hR) h₄

/-- The two saddles between two uprights labelled `1` make the difference of their dots. -/
theorem localRelation_saddle (a : Step m) (ℓ : Labels m) (hs : ℓ a.source = 1)
    (ht : ℓ a.target = 1) :
    LocalRelation (some ℓ) [] []
      (foamCell (some ℓ) [] (.create a) [] * foamCell (some ℓ) [] (.annihilate a) [] -
        (foamCell (some ℓ) [] (.dot a.right) [] - foamCell (some ℓ) [] (.dot a.left) [])) :=
  .saddle a ℓ rfl hs ht

/-- A handle is two dots (p. 48): saddles between the two halves of a tube bounded by digons in a
sheet labelled `2` give twice the dot on the tube. -/
theorem localRelation_handle :
    let x : Option (Labels 2) := some ![2, 0]
    let a : Step 2 := (1, 0)
    let H := foamCell x [.single a] (.create a) [.single a.reverse] *
      foamCell x [.single a] (.annihilate a) [.single a.reverse]
    let R := foamCell x [.single a] (.dot a.right) [.single a.reverse]
    LocalRelation x [.single a, .single a.reverse] [.single a, .single a.reverse]
      (H - (2 : ℤ) • R) := by
  intro x a H R
  set L := foamCell x [.single a] (.dot a.left) [.single a.reverse]
  have hμ : wordAct Rung.act [Rung.single a.reverse] (some ![2, 0]) = some ![1, 1] := by decide
  have h1 := localRelation_saddle a ![1, 1] rfl rfl
  have h1 := mem_foamIdeal (Or.inr (Or.inl h1)) (localRelation_mem_cells h1)
  rw [← hμ] at h1
  have h2 := whisk_mem_ideal (R := relations) (a := some ![2, 0]) [Rung.single a]
    [Rung.single a.reverse] h1
  simp only [map_sub, map_mul, whisk_foamCell] at h2
  have h3 := localRelation_seam a ![1, 1] rfl rfl
  have h3 := mem_foamIdeal (Or.inr (Or.inl h3)) (localRelation_mem_cells h3)
  rw [← hμ] at h3
  have h4 := whisk_mem_ideal (R := relations) (a := some ![2, 0]) [] [Rung.single a.reverse] h3
  rw [map_add, whisk_foamCell, whisk_foamCell] at h4
  refine localRelation_of_mem (d := 2) (sub_mem (mem_homogeneousPart_of_eq
      (mul_mem_homogeneousPart create_mem annihilate_mem) (by decide))
      (Submodule.smul_mem _ _ dot_mem))
    (sub_mem (mul_mem_cells (foamCell_cells _ rfl rfl) (foamCell_cells _ rfl rfl))
      (Submodule.smul_mem _ _ (foamCell_cells _ rfl rfl))) ?_
  rw [show H - (2 : ℤ) • R = (H - (R - L)) - (R + L) by rw [two_smul]; abel]
  exact sub_mem h2 h4

/-- A digon in a sheet where labels differing by `1` are joined is removed (pp. 54 to 57): its birth
and its death undo each other up to a sign. -/
theorem localRelation_digon (a : Step m) (ℓ : Labels m) (h : (ℓ a.target : ℕ) = ℓ a.source + 1) :
    let C := foamCell (some ℓ) [] (.create a) []
    let A := foamCell (some ℓ) [] (.annihilate a) []
    let s : ℤ := a.1 * (-1) ^ (ℓ a.right : ℕ)
    LocalRelation (some ℓ) [] [] (C * A - s • 1) ∧
      LocalRelation (some ℓ) [.single a, .single a.reverse] [.single a, .single a.reverse]
        (A * C - s • 1) :=
  ⟨.bubble a ℓ rfl h, .tube a ℓ rfl h⟩

/-- The two squares between uprights labelled `1` are isomorphic: the sideways moves between them
undo each other. -/
theorem localRelation_square (a : Step m) (ℓ : Labels m) (hs : ℓ a.source = 1)
    (ht : ℓ a.target = 1) :
    let S (b : Step m) := foamCell (some ℓ) [] (.create b.reverse) [.single b, .single b.reverse] *
      mergeSplit (some ℓ) [.single b.reverse] b [.single b.reverse] *
      foamCell (some ℓ) [.single b.reverse, .single b] (.annihilate b) []
    LocalRelation (some ℓ) [.single a, .single a.reverse] [.single a, .single a.reverse]
      (S a * S a.reverse - 1) :=
  .square a ℓ rfl hs ht

/-- A theta foam in a rung labelled `2`, its closing vertex being minus `merge`: `0` without a dot
and with a dot on each half, minus the direction with a dot on the lower half, and the direction
with a dot on the upper half. -/
theorem localRelation_double (x : Option (Labels m)) (a : Step m) :
    let S := foamCell x [] (.split a) []
    let V := -foamCell x [] (.merge a) []
    let L := foamCell x [.single a] (.rungDot a) []
    let U := foamCell x [] (.rungDot a) [.single a]
    let r : Cell m → Prop := LocalRelation x [.double a] [.double a]
    r (S * V) ∧ r (S * L * V + (a.1 : ℤ) • 1) ∧ r (S * U * V - (a.1 : ℤ) • 1) ∧
      r (S * (L * U) * V) := by
  intro S V L U r
  set M := foamCell x [] (.merge a) []
  set P := foamCell x [] .param [.single a, .single a]
  set P₀ := foamCell x [] .param [.double a]
  set I := foamIdeal x [.double a] [.double a]
  have hS : S ∈ foamCells x [.double a] [.single a, .single a] := foamCell_cells _ rfl rfl
  have hM : M ∈ foamCells x [.single a, .single a] [.double a] := foamCell_cells _ rfl rfl
  have hL : L ∈ foamCells x [.single a, .single a] [.single a, .single a] :=
    foamCell_cells _ rfl rfl
  have hU : U ∈ foamCells x [.single a, .single a] [.single a, .single a] :=
    foamCell_cells _ rfl rfl
  have h0 : S * M ∈ I := FoamRelations.split_merge a
  have h1 : S * L * M - (a.1 : ℤ) • 1 ∈ I := FoamRelations.split_dot_merge a
  have hn : L * (M * S) - M * S * U - (a.1 : ℤ) • 1 ∈
    foamIdeal x [.single a, .single a] [.single a, .single a] := FoamRelations.neck_rungs a
  have ha : (a.1 : ℤ) * a.1 = 1 := a.sign_sq
  have hP : U * U - P ∈ foamIdeal x [.single a, .single a] [.single a, .single a] := by
    have h := whisk_mem_ideal (R := relations) (a := x) [] [.single a]
      (rungDot_sq (x := wordAct Rung.act [.single a] x) a)
    rw [map_sub, map_mul, whisk_foamCell, whisk_foamCell] at h
    exact h
  have hSP : P₀ * S - S * P ∈ foamIdeal x [.double a] [.single a, .single a] :=
    param_interchange hS
  have hP₀ : P₀ ∈ foamCells x [.double a] [.double a] := foamCell_cells _ rfl rfl
  have hUU : S * (U * U) * M ∈ I := by
    rw [show S * (U * U) * M = S * (U * U - P) * M - (P₀ * S - S * P) * M + P₀ * (S * M) by
      noncomm_ring]
    exact add_mem (sub_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hS hP) hM)
      (mul_mem_ideal_of_mem_cells hSP hM)) (mul_mem_ideal_of_mem_cells' hP₀ h0)
  have hLU : U * L - L * U ∈ foamIdeal x [.single a, .single a] [.single a, .single a] :=
    mem_foamIdeal (Or.inl (.interchange (.rungDot a) (.rungDot a) []))
      (sub_mem (mul_mem_cells hU hL) (mul_mem_cells hL hU))
  have h2 : S * U * M + (a.1 : ℤ) • 1 ∈ I := by
    have h := mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' (mul_mem_cells hS hL) hn) hM
    have h' := add_mem (sub_mem (sub_mem (mul_mem_ideal_of_mem_cells' (mul_mem_cells
      (mul_mem_cells (mul_mem_cells hS hL) hL) hM) h0) h) (mul_mem_ideal_of_mem_cells h1
      (mul_mem_cells (mul_mem_cells hS hU) hM))) (zsmul_mem h1 (-a.1 : ℤ))
    have e : S * U * M + (a.1 : ℤ) • 1 = (a.1 : ℤ) • (S * L * L * M * (S * M) -
        S * L * (L * (M * S) - M * S * U - (a.1 : ℤ) • 1) * M -
        (S * L * M - (a.1 : ℤ) • 1) * (S * U * M) + (-a.1 : ℤ) • (S * L * M - (a.1 : ℤ) • 1)) := by
      rcases Int.units_eq_one_or a.1 with e | e <;> simp only [e] <;> norm_num <;> noncomm_ring
    rw [e]
    exact zsmul_mem h' _
  have h3 : (L + U) * M ∈ foamIdeal x [.single a, .single a] [.double a] := by
    have h := mul_mem_ideal_of_mem_cells hn (mul_mem_cells hU hM)
    have h' := sub_mem (sub_mem (mul_mem_ideal_of_mem_cells' (mul_mem_cells hL hM) h2) h)
      (mul_mem_ideal_of_mem_cells' hM hUU)
    have e : (L + U) * M = (a.1 : ℤ) • (L * M * (S * U * M + (a.1 : ℤ) • 1) -
        (L * (M * S) - M * S * U - (a.1 : ℤ) • 1) * (U * M) - M * (S * (U * U) * M)) := by
      rcases Int.units_eq_one_or a.1 with e | e <;> simp only [e] <;> norm_num <;> noncomm_ring
    rw [e]
    exact zsmul_mem h' _
  have h4 : S * (L * U) * M ∈ I := by
    rw [show S * (L * U) * M = S * U * ((L + U) * M) - S * (U * U) * M - S * (U * L - L * U) * M by
      noncomm_ring]
    exact sub_mem (sub_mem (mul_mem_ideal_of_mem_cells' (mul_mem_cells hS hU) h3) hUU)
      (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hS hLU) hM)
  have dS : S ∈ degreePart (-1) := foamCell_mem fun _ _ => rfl
  have dM : M ∈ degreePart (-1) := foamCell_mem fun _ _ => rfl
  have d₀ : ∀ {D}, D ∈ degreePart 2 → S * D * M ∈ degreePart 0 := fun hD =>
    mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart dS hD) dM) rfl
  simp only [V, mul_neg]
  refine ⟨localRelation_of_mem (neg_mem (mul_mem_homogeneousPart dS dM))
      (neg_mem (mul_mem_cells hS hM)) (neg_mem h0),
    localRelation_of_mem (add_mem (neg_mem (d₀ rungDot_mem)) (smul_one_mem _))
      (add_mem (neg_mem (mul_mem_cells (mul_mem_cells hS hL) hM))
        (zsmul_mem (one_mem_cells _ _) _)) ?_,
    localRelation_of_mem (sub_mem (neg_mem (d₀ rungDot_mem)) (smul_one_mem _))
      (sub_mem (neg_mem (mul_mem_cells (mul_mem_cells hS hU) hM))
        (zsmul_mem (one_mem_cells _ _) _)) ?_,
    localRelation_of_mem (neg_mem (mul_mem_homogeneousPart (mul_mem_homogeneousPart dS
      (mul_mem_homogeneousPart rungDot_mem rungDot_mem)) dM))
      (neg_mem (mul_mem_cells (mul_mem_cells hS (mul_mem_cells hL hU)) hM)) (neg_mem h4)⟩
  · convert neg_mem h1 using 1
    abel
  · convert neg_mem h2 using 1
    abel

/-- The neck between two rungs labelled `1` at one node is cut. -/
theorem localRelation_neck_rungs (x : Option (Labels m)) (a : Step m) :
    let N := mergeSplit x [] a []
    let L := foamCell x [.single a] (.rungDot a) []
    let U := foamCell x [] (.rungDot a) [.single a]
    LocalRelation x [.single a, .single a] [.single a, .single a] (L * N - N * U - (a.1 : ℤ) • 1) :=
  .neck_rungs a

/-- Both folds of a rung are isotopic to the identity, the closing vertex being minus `merge`: the
one on uprights labelled `1`, `1` on its right, and the one reached from `0`, `2` on its left. -/
theorem localRelation_folds (a : Step m) (ℓ : Labels m) :
    (ℓ a.source = 1 → ℓ a.target = 1 → LocalRelation (some ℓ) [.single a] [.single a]
      (foamCell (some ℓ) [.single a] (.create a) [] *
          mergeSplit (some ℓ) [] a [.single a.reverse] *
        foamCell (some ℓ) [.single a] (.annihilate a) [] + 1)) ∧
    (ℓ a.source = 2 → ℓ a.target = 0 → LocalRelation (some ℓ) [.single a] [.single a]
      (foamCell (some ℓ) [] (.create a.reverse) [.single a] *
          mergeSplit (some ℓ) [.single a.reverse] a [] *
        foamCell (some ℓ) [] (.annihilate a.reverse) [.single a] + 1)) :=
  ⟨.fold_right a ℓ rfl, .fold_left a ℓ rfl⟩

/-- The saddles between two neighbouring rungs are the dot of the rung on the right less that of
the rung on the left, in either order of the two. -/
theorem localRelation_saddle_rungs (x : Option (Labels m)) (a b : Step m) (h : a.1 = b.1)
    (hb : (b.2 : ℕ) = a.2 + 1) :
    LocalRelation x [.single a, .single b] [.single a, .single b]
        (foamCell x [] (.exchange a b) [] * foamCell x [] (.exchange b a) [] -
          (foamCell x [.single a] (.rungDot b) [] - foamCell x [] (.rungDot a) [.single b])) ∧
      LocalRelation x [.single b, .single a] [.single b, .single a]
        (foamCell x [] (.exchange b a) [] * foamCell x [] (.exchange a b) [] -
          (foamCell x [] (.rungDot b) [.single a] - foamCell x [.single b] (.rungDot a) [])) :=
  ⟨.saddle_rungs a b h hb, .saddle_rungs' b a h.symm hb⟩

/-- Passing three rungs `a b a` with `b` the neighbour on the right in the same direction costs the
direction, on the left its opposite. -/
theorem localRelation_triple (x : Option (Labels m)) (a b : Step m) (h : a.1 = b.1)
    (hb : (b.2 : ℕ) = a.2 + 1) :
    let r : Step m → Step m → ℤ → Prop := fun a b n =>
      LocalRelation x [.single a, .single b, .single a] [.single a, .single b, .single a]
        (pass x [] a b [.single a] * pass x [.single b] a a [] * pass x [] b a [.single a] -
          pass x [.single a] b a [] * pass x [] a a [.single b] * pass x [.single a] a b [] - n • 1)
    r a b a.1 ∧ r b a (-a.1) := by
  have hab : a.2 ≠ b.2 := fun e => by simp [e] at hb
  have h₁ : passingCorrection a b a = a.1 := by simp [passingCorrection, h, hb]
  have h₂ : passingCorrection b a b = -a.1 := by
    simp only [passingCorrection, h, hb, true_and, if_true]
    rw [if_neg (by omega)]
  intro r
  have h₁' : r a b _ := .triple a b a (Or.inr hab) (Or.inr hab.symm) (Or.inl rfl)
  have h₂' : r b a _ := .triple b a b (Or.inr hab.symm) (Or.inr hab) (Or.inl rfl)
  rw [h₁] at h₁'
  rw [h₂] at h₂'
  exact ⟨h₁', h₂'⟩

end Source

/-! ### What is no relation -/

section Nonzero

variable {x : Option (Labels m)} {u v : List (Rung m)} {ρ : Cell m}

/-- **No collapse.** The identity foam of a ladder is zero exactly if the ladder goes through
the zero object. -/
theorem localRelation_one_iff (ℓ : Labels m) (u : List (Rung m)) :
    LocalRelation (some ℓ) u u (1 : Cell m) ↔ wordAct Rung.act u (some ℓ) = none := by
  rw [localRelation_iff_mem (one_mem_cells _ _) ⟨0, one_mem_homogeneousPart⟩]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases hw : wordAct Rung.act u (some ℓ) with _ | ℓ'
    · rfl
    obtain ⟨s, P, hP⟩ := exists_sorting ℓ
    obtain ⟨t, Q, hQ⟩ := exists_sorting ℓ'
    refine absurd ?_ (exists_reduces hw hP hQ).live.2
    rw [← hP.inversePair.act'] at h
    have h' := whisk_mem_ideal (R := relations) (a := some s) Q (revWord P) h
    rw [map_one] at h'
    exact h'
  · have h' : (1 : Cell m) ∈ foamIdeal (wordAct Rung.act u (some ℓ)) [] [] :=
      mem_foamIdeal (Or.inr (Or.inr ⟨h, rfl, rfl, rfl⟩)) (one_mem_cells _ _)
    have h'' := whisk_mem_ideal [] u h'
    rwa [map_one] at h''

/-- Over two uprights labelled `1` neither the difference of the two dots nor the saddle to the
`I`-shaped web is zero. -/
theorem not_localRelation :
    let x : Option (Labels 2) := some ![1, 1]
    let a : Step 2 := (1, 0)
    ¬LocalRelation x [] [] (foamCell x [] (.dot a.right) [] - foamCell x [] (.dot a.left) []) ∧
      ¬LocalRelation x [] [.single a.reverse, .single a] (foamCell x [] (.create a.reverse) []) :=
  ⟨fun h => SaddleNonzero.dots_notMem (foamIdeal_le_zeroIdeal
      (mem_foamIdeal (Or.inr (Or.inl h)) (localRelation_mem_cells h))),
    fun h => SaddleNonzero.create_notMem (foamIdeal_le_zeroIdeal
      (mem_foamIdeal (Or.inr (Or.inl h)) (localRelation_mem_cells h)))⟩

/-- A local relation has one degree: that two dots are the parameter is a relation, and so is its
product with the parameter, but their sum is none. -/
theorem not_localRelation_add (ℓ : Labels m) (j : Fin m) (h : ℓ j = 1) :
    let P := foamCell (some ℓ) [] .param []
    let D := foamCell (some ℓ) [] (.dot j) [] * foamCell (some ℓ) [] (.dot j) [] - P
    LocalRelation (some ℓ) [] [] D ∧ LocalRelation (some ℓ) [] [] (D * P) ∧
      ¬LocalRelation (some ℓ) [] [] (D + D * P) := by
  intro P D
  have hD : LocalRelation (some ℓ) [] [] D := .two_dots j ℓ rfl h
  have cP : P ∈ foamCells (some ℓ) [] [] := foamCell_cells _ rfl rfl
  have dD : D ∈ degreePart 4 :=
    sub_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart dot_mem dot_mem) rfl) param_mem
  have dDP : D * P ∈ degreePart 8 :=
    mem_homogeneousPart_of_eq (mul_mem_homogeneousPart dD param_mem) rfl
  refine ⟨hD, localRelation_of_mem dDP (mul_mem_cells (localRelation_mem_cells hD) cP)
    (mul_mem_ideal_of_mem_cells (mem_foamIdeal (Or.inr (Or.inl hD)) (localRelation_mem_cells hD))
      cP), ?_⟩
  rintro ⟨ρ, -, ⟨d, hd⟩, -, e⟩
  rw [FurtherTheory.PresentedBaseChange.toRing_int] at e
  subst e
  have hproj (n : ℤ) : (if n = 4 then D else 0) + (if n = 8 then D * P else 0) =
      if n = d then D + D * P else 0 := by
    rw [← proj_of_mem dD, ← proj_of_mem dDP, ← map_add, proj_of_mem hd]
  have h0 : D * P = 0 := by
    have h4 := hproj 4
    have h8 := hproj 8
    simp at h4 h8
    by_cases e : (4 : ℤ) = d
    · rw [if_pos e] at h4
      simpa using h4
    · rw [if_neg e] at h4
      rw [h4, zero_mul]
  classical
  -- a value that sees the parameter alone
  let φ : Cell m →ₐ[ℤ] ℤ :=
    FreeAlgebra.lift ℤ fun l => if l.2.1.1.2 = ⟨[], [], .param⟩ then 1 else 0
  have hφ := congrArg φ h0
  have e (p : Piece m [] []) (hp : p.IsFoam ℓ) : φ (foamCell (some ℓ) [] p []) =
      if (⟨[], [], p⟩ : Σ s t, Piece m s t) = ⟨[], [], .param⟩ then 1 else 0 := by
    have hc : foamCell (some ℓ) [] p [] =
        FreeAlgebra.ι ℤ ([], ⟨(ℓ, ⟨[], [], p⟩), hp⟩, []) :=
      dif_pos hp
    exact (congrArg φ hc).trans (FreeAlgebra.lift_ι_apply _ _)
  have h1 : (Piece.dot j).IsFoam ℓ := ⟨rfl, rfl, h⟩
  have h2 : (Piece.param : Piece m _ _).IsFoam ℓ := ⟨rfl, rfl, trivial⟩
  simp [D, P, e _ h1, e _ h2] at hφ

/-- The foams have no torsion: a multiple of a combination is a relation only if the combination
is. -/
theorem localRelation_smul_iff (hρ : ρ ∈ foamCells x u v)
    (hd : ∃ d, ρ ∈ PreCell.homogeneousPart ℤ Gen.degree d) {n : ℤ} (hn : n ≠ 0) :
    LocalRelation x u v (n • ρ) ↔ LocalRelation x u v ρ := by
  have hd' : ∃ d, n • ρ ∈ PreCell.homogeneousPart ℤ Gen.degree d :=
    hd.imp fun _ h => Submodule.smul_mem _ n h
  have h : ∀ {c : Cell m}, c ∈ foamCells x u v → _ := fun hc =>
    relations_iff_evaluation Colouring.genericVar_ne Colouring.genericVar_add
      (fun _ => Colouring.eq_zero_of_eval₂_genericVar) hc
  rw [localRelation_iff_mem hρ hd, localRelation_iff_mem (Submodule.smul_mem _ n hρ) hd', h hρ,
    h (Submodule.smul_mem _ n hρ)]
  refine forall₂_congr fun s _ => ?_
  rw [Colouring.evaluation, map_zsmul, LinearMap.smul_apply, smul_eq_zero_iff_right hn,
    Colouring.evaluation]

/-- Over another ring the local relations are those over the integers. -/
theorem localRelation_iff_int {k : Type} [CommRing k] {ρ : Cell m k} :
    LocalRelation x u v ρ ↔
      ∃ σ : Cell m, LocalRelation x u v σ ∧ FurtherTheory.PresentedBaseChange.toRing k σ = ρ := by
  constructor
  · rintro ⟨σ, h₁, h₂, h₃, rfl⟩
    exact ⟨σ, ⟨σ, h₁, h₂, h₃, FurtherTheory.PresentedBaseChange.toRing_int σ⟩, rfl⟩
  · rintro ⟨_, ⟨σ, h₁, h₂, h₃, rfl⟩, rfl⟩
    rw [FurtherTheory.PresentedBaseChange.toRing_int]
    exact ⟨σ, h₁, h₂, h₃, rfl⟩

/-- The sphere with three dots is free: its powers are independent as foams; only
`relationsZero` kills it. -/
theorem param_free (ℓ : Labels m) (f : Polynomial ℤ) :
    (Polynomial.aeval (foamCell (some ℓ) [] .param []) f ∈ foamIdeal (some ℓ) [] [] ↔ f = 0) ∧
      foamCell (some ℓ) [] .param [] ∈ relationsZero (some ℓ) [] [] :=
  ⟨Colouring.aeval_param_mem_foamIdeal_iff, Or.inr ⟨rfl, rfl, rfl⟩⟩

/-- The consequences of isotopy alone do not kill the saddle. -/
theorem isotopy_create_notMem :
    foamCell (some ![1, 1]) [] (.create ((-1, 0) : Step 2)) [] ∉
      ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod (fun x u v => {ρ | IsotopyRelation x u v ρ})
        (some ![1, 1]) [] [.single ((-1, 0) : Step 2), .single (1, 0)] := fun h => by
  have hle : ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod (fun x u v => {ρ | IsotopyRelation x u v ρ})
      (some ![1, 1]) [] [.single ((-1, 0) : Step 2), .single (1, 0)] ≤
        foamIdeal (some ![1, 1]) [] [.single ((-1, 0) : Step 2), .single (1, 0)] := by
    refine Submodule.span_mono ?_
    rintro _ ⟨u', v', x', y', ρ, α, β, hρ, hρc, hα, hβ, e⟩
    exact ⟨u', v', x', y', ρ, α, β, hρ.imp_left fun h => Or.inl h, hρc, hα, hβ, e⟩
  exact SaddleNonzero.create_notMem (foamIdeal_le_zeroIdeal (hle h))

end Nonzero

/-! ### Closing off -/

section Closed

/-- **The criterion of closing off.** Between closed ladders a combination vanishes exactly if every
closed foam that it completes vanishes, and a closed foam is a polynomial in the sphere with three
dots. -/
theorem relations_iff_closed_off {ℓ : Labels m} (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hmono : Monotone ℓ) {u v : List (Rung m)} (hu : wordAct Rung.act u (some ℓ) = some ℓ)
    (hv : wordAct Rung.act v (some ℓ) = some ℓ) {c : Cell m} (hc : c ∈ foamCells (some ℓ) u v) :
    (c ∈ foamIdeal (some ℓ) u v ↔
      ∀ α β, α ∈ foamCells (some ℓ) [] u → β ∈ foamCells (some ℓ) v [] →
        α * c * β ∈ foamIdeal (some ℓ) [] []) ∧
      ∀ d ∈ foamCells (some ℓ) [] [], ∃ f : Polynomial ℤ,
        d - Polynomial.aeval (foamCell (some ℓ) [] .param []) f ∈ foamIdeal (some ℓ) [] [] :=
  ⟨⟨fun h _ _ hα hβ => mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hα h) hβ,
      mem_foamIdeal_of_closed h02 hmono hu hv hc⟩,
    fun _ hd => (bottom_of_mem_foamCells hd).exists_polynomial
      fun j hj => by rcases h02 j with e | e <;> simp [e] at hj⟩

/-- **Closing off when the sphere with three dots vanishes.** Between closed ladders a combination
vanishes together with this sphere exactly if every closed foam that it completes evaluates to zero.
The value is the constant term of the closed foam, which is a polynomial in the sphere. -/
theorem relationsZero_iff_closed_off {ℓ : Labels m} (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    {u v : List (Rung m)} (hu : wordAct Rung.act u (some ℓ) = some ℓ)
    (hv : wordAct Rung.act v (some ℓ) = some ℓ) {c : Cell m} (hc : c ∈ foamCells (some ℓ) u v) :
    c ∈ ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod relationsZero (some ℓ) u v ↔
      ∀ α β, α ∈ foamCells (some ℓ) [] u → β ∈ foamCells (some ℓ) v [] → ∀ f : Polynomial ℤ,
        α * c * β - Polynomial.aeval (foamCell (some ℓ) [] .param []) f ∈ foamIdeal (some ℓ) [] [] →
        f.coeff 0 = 0 := by
  have h1 : ∀ j, ℓ j ≠ 1 := fun j hj => by rcases h02 j with e | e <;> simp [e] at hj
  constructor
  · intro h α β hα hβ f hf
    by_contra hne
    refine Colouring.smul_one_notMem_relationsZero h1 (fun _ => bottom_of_mem_foamCells) hne ?_
    have h2 : α * c * β ∈ zeroIdeal (some ℓ) [] [] :=
      mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hα h) hβ
    have h3 := sub_mem (sub_mem h2 (foamIdeal_le_zeroIdeal hf)) (aeval_param_sub_mem_zeroIdeal f)
    rwa [sub_sub_cancel, sub_sub_cancel] at h3
  · intro h
    have h2 : ∀ α β, α ∈ foamCells (some ℓ) [] u → β ∈ foamCells (some ℓ) v [] →
        α * c * β ∈ zeroIdeal (some ℓ) [] [] := fun α β hα hβ => by
      obtain ⟨f, hf⟩ :=
        (bottom_of_mem_foamCells (mul_mem_cells (mul_mem_cells hα hc) hβ)).exists_polynomial h1
      have h3 := aeval_param_sub_mem_zeroIdeal (ℓ := ℓ) f
      rw [h α β hα hβ f hf, zero_smul, sub_zero] at h3
      simpa using add_mem (foamIdeal_le_zeroIdeal hf) h3
    obtain ⟨n, -, q, p, hq⟩ := FurtherTheory.FreeFoam.exists_dualCups h02 hu
    obtain ⟨n', -, q', p', hq'⟩ := FurtherTheory.FreeFoam.exists_dualCups h02 hv
    have h₁ := foamIdeal_le_zeroIdeal (mul_mem_ideal_of_mem_cells hq.resolve hc)
    have h₂ : ∀ T, q T * c ∈ zeroIdeal (some ℓ) [] v := fun T => by
      have h₃ := foamIdeal_le_zeroIdeal
        (mul_mem_ideal_of_mem_cells' (mul_mem_cells (hq.cup_mem T).1 hc) hq'.resolve)
      have h₄ : ∑ S, q T * c * p' S * q' S ∈ zeroIdeal (some ℓ) [] v :=
        Submodule.sum_mem _ fun S _ => mul_mem_ideal_of_mem_cells
          (h2 _ _ (hq.cup_mem T).1 (hq'.cap_mem S).1) (hq'.cup_mem S).1
      convert sub_mem h₄ h₃ using 1
      simp only [mul_sub, Finset.mul_sum, mul_one, mul_assoc]
      abel
    have h₅ : ∑ T, p T * (q T * c) ∈ zeroIdeal (some ℓ) u v :=
      Submodule.sum_mem _ fun T _ => mul_mem_ideal_of_mem_cells' (hq.cap_mem T).1 (h₂ T)
    change c ∈ zeroIdeal (some ℓ) u v
    convert sub_mem h₅ h₁ using 1
    simp only [sub_mul, Finset.sum_mul, one_mul, mul_assoc]
    abel

end Closed

section Surfaces

open GlFoam GlFoam.Brick

variable {ℓ : Labels m} {u v : List (Rung m)} {H₀ H : ℤ × ℤ →₀ ℤ}

/-- The value of a surface in space between the plane webs of `H₀` and `H`, closed off by a foam `A`
into the first and a foam `B` out of the second: the closed formula for general decorated foams
(`GlFoam.DecoratedFoam.polynomialValue`) at a variable and its negative, times the scalar `n`. The
surface is given as the way `T` to continue foams upwards. -/
def closedValue (n : SymPoly 2 ℤ) (T : Continuation H₀ H) (A : FoamBetween PlaneWeb.empty (web H₀))
    (B : FoamBetween (web H) PlaneWeb.empty) : Polynomial ℤ :=
  oppositeValue (n * ((T _ A).stack B).toDecoratedFoam.polynomialValue 2 ℤ)

/-- **Blanchet's universal construction.** A homogeneous combination of foams from `u` to `v` is a
local relation exactly if its surface in space evaluates to zero however it is closed off.

`Draws` cuts the surface of a composite `d` of elementary foams into the surfaces in which the
height of the plane web changes at one brick. Its webs show the ladders `u` and `v` in rows `p` and
`q`, some of them empty; they are arbitrary outside, so that all ways to close off the ladders
occur. -/
theorem localRelation_iff_closedValue {ρ : Cell m} (hρ : ρ ∈ foamCells (some ℓ) u v)
    (hd : ∃ d, ρ ∈ PreCell.homogeneousPart ℤ Gen.degree d) :
    LocalRelation (some ℓ) u v ρ ↔
      ∀ (p q : Rows m) (H₀ H : ℤ × ℤ →₀ ℤ), p.reduceOption = u → q.reduceOption = v →
        ∀ (k : ℕ) (r : Fin k → ℤ) (d : Fin k → List (Layer (Rung m) (Gen m)))
          (n : Fin k → SymPoly 2 ℤ) (T : Fin k → Continuation H₀ H),
          (∀ i, Draws ℓ p q (d i) (n i) (T i)) →
          ρ = ∑ i, r i • ((d i).map (FreeAlgebra.ι ℤ)).prod →
          ∀ A B, ∑ i, r i • closedValue (n i) (T i) A B = 0 := by
  rw [localRelation_iff_surfaceValues hρ hd]
  constructor
  · intro h p q H₀ H hp hq k r d n T hT e A B
    have := h p q H₀ H (∑ i, r i • closedValue (n i) (T i)) hp hq (by
      rw [e, prod_mk_sum]
      exact Submodule.sum_mem _ fun i _ => smul_mem_surfaceValues (r i) (hT i).mem_surfaceValues)
    simpa using congrFun (congrFun this A) B
  · intro h p q H₀ H ψ hp hq hψ
    obtain ⟨k, r, g, e⟩ := Submodule.mem_span_set'.1 hψ
    choose d n T hT hg using fun i => (g i).2
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    simp only [hg, Prod.fst_sum, Prod.smul_fst, Prod.snd_sum, Prod.smul_snd] at e₁ e₂
    funext A B
    rw [← e₂]
    simpa [closedValue] using h p q H₀ H hp hq k r d n T hT e₁.symm A B

/-- **The elementary foams suffice.** Between closed ladders over labels `0` and `2`, every foam `G`
in space evaluates like an integral combination of composites of elementary foams, however it is
closed off. The ladders are drawn with enough rows, in two plane webs that agree outside the ladders
and have only edges labelled `2` there. -/
theorem exists_sum_closedValue (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hu : wordAct Rung.act u (some ℓ) = some ℓ) (hv : wordAct Rung.act v (some ℓ) = some ℓ) :
    ∃ K : ℕ, ∀ (p q : Rows m) (H₀ H : ℤ × ℤ →₀ ℤ), p.reduceOption = u → q.reduceOption = v →
      p.length = q.length → K ≤ p.length → Shows ℓ p H₀ → Shows ℓ q H →
      AgreeOutside m p.length H₀ H →
      (∀ i j : ℤ, ¬ (0 < i ∧ i < m ∧ 0 < j ∧ j < p.length) → 2 ∣ H₀ (i, j)) →
      ∀ G : FoamBetween (web H₀) (web H),
        ∃ (k : ℕ) (r : Fin k → ℤ) (d : Fin k → List (Layer (Rung m) (Gen m)))
          (n : Fin k → SymPoly 2 ℤ) (T : Fin k → Continuation H₀ H),
          (∀ i, Draws ℓ p q (d i) (n i) (T i)) ∧
            ∀ A B, closedValue 1 (fun _ X => X.stack G) A B =
              ∑ i, r i • closedValue (n i) (T i) A B := by
  obtain ⟨K, hK⟩ := exists_mem_surfaceValues h02 hu hv
  refine ⟨K, fun p q H₀ H hp hq hpq hl hs hs' ha he G => ?_⟩
  obtain ⟨c, hc⟩ := hK p q H₀ H hp hq hpq hl hs hs' ha he G
  obtain ⟨k, r, g, e⟩ := Submodule.mem_span_set'.1 hc
  choose d n T hT hg using fun i => (g i).2
  refine ⟨k, r, d, n, T, hT, fun A B => ?_⟩
  have e₂ := congrFun (congrFun (congrArg Prod.snd e) A) B
  simp only [hg, Prod.snd_sum, Prod.smul_snd] at e₂
  simpa [closedValue] using e₂.symm

end Surfaces

/-! ### Closed spheres -/

section Spheres

open GlFoam GlFoam.Witness GlFoam.EvaluationTest GlFoam.PolynomialValueTest

set_option maxSynthPendingDepth 3

/-- The closed formula for the sphere labelled `1` with `i` dots, at a variable and its negative. A
dot is minus the variable of its facet. -/
def sphereValue₁ (i : ℕ) : Polynomial ℤ :=
  (-1) ^ i * oppositeValue ((dottedSphere i).polynomialValue 2 ℤ)

/-- The sphere labelled `2`. -/
def sphere₂ : DecoratedFoam (Fin 4) := { sphere 2 Nat.two_pos with decoration := fun _ => 1 }

/-- The closed formula for the sphere labelled `1`, decorated by a power of its variable. -/
theorem dottedSphere_evaluation (i : ℕ) :
    (dottedSphere i).evaluation 2 = (var 1 ^ i - var 0 ^ i) / (var 0 - var 1) := by
  rw [DecoratedFoam.evaluation]
  refine (sum_sphereColourings _).trans ?_
  have h : ∀ j : Fin 2, (dottedSphere i).colourValue (sphereColour j) =
      (-1) ^ (((j : ℕ) + 1 : ℕ) : ℤ) * (var j ^ i / (var 0 - var 1)) := fun j => by
    show (-1) ^ (sphereColour j).sign * (algebraMap _ _ ((dottedSphere i).numerator
      (sphereColour j)) / (sphereColour j).denominator) = _
    rw [sphere_sign, sphere_numerator, sphere_denominator, map_pow]
    norm_num [var]
  rw [Fin.sum_univ_two, h, h]
  norm_num
  ring

/-- The closed formula for the sphere labelled `2`. -/
theorem sphere₂_evaluation : sphere₂.evaluation 2 = -1 := by
  -- the sign of the one colouring is read off the sphere decorated by the sum of the variables
  have h (F : DecoratedFoam (Fin 4)) (hF : F.toFoam = doubleSphere.toFoam) :
      F.evaluation 2 = (-1) ^ doubleColour.sign *
        algebraMap _ _ (F.numerator (hF ▸ doubleColour)) := by
    obtain ⟨F, d⟩ := F
    obtain rfl : F = doubleSphere.toFoam := hF
    have uniq : ∀ c : GlFoam.Colouring 2 doubleSphere.toFoam, c = doubleColour := fun c =>
      Subtype.ext (funext fun f => Finset.card_eq_iff_eq_univ _ |>.1 ((c.2.1 f).trans rfl))
    rw [DecoratedFoam.evaluation, Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_univ doubleColour, fun c _ => uniq c⟩, Finset.sum_singleton,
      DecoratedFoam.colourValue, double_sphere_denominator, div_one]
  have hn : sphere₂.numerator doubleColour = 1 := by
    unfold DecoratedFoam.numerator
    exact Finset.prod_eq_one fun f _ => map_one _
  have hv : (var 0 : FractionRing (MvPolynomial (Fin 2) ℤ)) + var 1 ≠ 0 := by
    rw [var, var, ← map_add]
    refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h => ?_
    have := congrArg (MvPolynomial.eval fun _ => (1 : ℤ)) h
    norm_num at this
  have h₁ : -(var 0 + var 1) = _ * algebraMap _ _ (doubleSphere.numerator doubleColour) :=
    double_sphere_evaluation.symm.trans (h doubleSphere rfl)
  have h₂ : _ = _ * algebraMap _ _ (sphere₂.numerator doubleColour) := h sphere₂ rfl
  rw [double_sphere_numerator, map_add] at h₁
  rw [h₂, hn, map_one, mul_one]
  exact mul_right_cancel₀ hv (h₁.symm.trans (neg_one_mul _).symm)

/-- **Closed spheres.** A sphere labelled `1` is `0` without dots, `1` with one dot (p. 48) and `0`
with two dots, and a sphere labelled `2` is `-1` (p. 50): these spheres are scalars, so they are no
elementary foams. With three dots the value is the square of the variable. -/
theorem sphere_values :
    sphereValue₁ 0 = 0 ∧ sphereValue₁ 1 = 1 ∧ sphereValue₁ 2 = 0 ∧
      sphereValue₁ 3 = Polynomial.X ^ 2 ∧ oppositeValue (sphere₂.polynomialValue 2 ℤ) = -1 := by
  have key (F : DecoratedFoam (Fin 4)) (hF : F.toFoam.IsClosed) (p : SymPoly 2 ℤ)
      (h : algebraMap (MvPolynomial (Fin 2) ℤ) _ p.1 = F.evaluation 2) :
      oppositeValue (F.polynomialValue 2 ℤ) = oppositeValue p :=
    congrArg oppositeValue (Subtype.ext ((value_of_evaluation F hF 2 ℤ p h).trans
      (MvPolynomial.map_id _)))
  have hs (i : ℕ) (p : SymPoly 2 ℤ) (h : p.1 * (MvPolynomial.X 0 - MvPolynomial.X 1) =
      MvPolynomial.X 1 ^ i - MvPolynomial.X 0 ^ i) : sphereValue₁ i = (-1) ^ i * oppositeValue p :=
    congrArg (_ * ·) (key (dottedSphere i) (sphere_isClosed 1 Nat.one_pos) p (by
      rw [dottedSphere_evaluation, eq_div_iff var_ne]
      simpa only [var, map_mul, map_sub, map_pow] using congrArg
        (algebraMap _ (FractionRing (MvPolynomial (Fin 2) ℤ))) h))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [hs 0 0 (by simp)]
  · simp [hs 1 (-1) (by simp)]
  · rw [hs 2 (-⟨_, MvPolynomial.psum_isSymmetric (Fin 2) ℤ 1⟩)
      (by simp [MvPolynomial.psum]; ring)]
    simp [oppositeValue, MvPolynomial.psum]
  · rw [hs 3 (-sphereValue) (by simp [sphereValue]; ring), map_neg, oppositeValue_sphereValue]
    ring
  · simp [key sphere₂ (sphere_isClosed 2 Nat.two_pos) (-1) (by simp [sphere₂_evaluation])]

/-- The elementary foam `Piece.param` is evaluated as the sphere with three dots, on every colouring
`s` of the uprights. -/
theorem param_evaluation {K : Type} [Field K] (σ : Bool → K) (ℓ : Labels m)
    (s : List (Colouring m)) :
    Colouring.evaluation σ (foamCell (some ℓ) [] .param []) (Finsupp.single s 1) =
      Finsupp.single s ((sphereValue₁ 3).eval₂ (Int.castRingHom K) (σ false)) := by
  have hp : (Piece.param : Piece m _ _).IsFoam ℓ := ⟨rfl, rfl, trivial⟩
  have hc : foamCell (some ℓ) [] .param [] =
      FreeAlgebra.ι ℤ ([], ⟨(ℓ, ⟨[], [], .param⟩), hp⟩, []) :=
    dif_pos hp
  rw [sphere_values.2.2.2.1, hc, Colouring.evaluation, pathOp_ι]
  refine (labelOp_zero_zero _ _ s).trans ?_
  simp [Colouring.pieceValue]

end Spheres

/-! ### Isotopy -/

section Isotopy

variable {x : Option (Labels m)}

/-- Isotopy includes the zigzag of a rung, whichever its direction. -/
theorem isotopyRelation_zigzag (a : Step m) (hu : wordAct Rung.act [.single a.reverse] x ≠ none) :
    IsotopyRelation x [.single a.reverse] [.single a.reverse]
      (foamCell x [] (.create a.reverse) [.single a.reverse] *
        foamCell x [.single a.reverse] (.annihilate a) [] - 1) := by
  have h := IsotopyRelation.zigzag_left a.reverse hu
  rwa [foamCell_annihilate_congr (Step.reverse_reverse a)] at h

/-- Foams side by side can be made in either order. -/
theorem interchange_mem_foamIdeal (x : Option (Labels m)) {s t s' t' : List (Rung m)}
    (p : Piece m s t) (q : Piece m s' t') (w : List (Rung m)) :
    foamCell x [] p (w ++ s') * foamCell x (t ++ w) q [] -
        foamCell x (s ++ w) q [] * foamCell x [] p (w ++ t') ∈
      foamIdeal x (s ++ w ++ s') (t ++ w ++ t') :=
  mem_foamIdeal (Or.inl (.interchange p q w)) (isotopyRelation_mem_cells (.interchange p q w))

/-- The relations of isotopy alone. -/
abbrev isotopies (x : Option (Labels m)) (u v : List (Rung m)) : Set (Cell m) :=
  {ρ | IsotopyRelation x u v ρ}

/-- The combinations that vanish by isotopy alone. -/
abbrev isotopyIdeal (x : Option (Labels m)) (u v : List (Rung m)) : Submodule ℤ (Cell m) :=
  ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod isotopies x u v

/-- What isotopy relates vanishes by isotopy. -/
theorem mem_isotopyIdeal {u v : List (Rung m)} {ρ : Cell m} (h : IsotopyRelation x u v ρ) :
    ρ ∈ isotopyIdeal x u v :=
  mem_ideal_of_mem h (isotopyRelation_mem_cells h)

/-- By isotopy alone a closed sphere passes every ladder, rungs labelled `2` included. -/
theorem param_past_ladder {w : List (Rung m)} (hw : wordAct Rung.act w x ≠ none) :
    foamCell x w .param [] - foamCell x [] .param w ∈ isotopyIdeal x w w := by
  induction w with
  | nil => simp
  | cons r w ih =>
    have h₁ := whisk_mem_ideal (R := isotopies) [r] []
      (ih fun e => hw (by rw [wordAct_cons, e, Rung.act_none]))
    have h₂ := whisk_mem_ideal (R := isotopies) [] w (mem_isotopyIdeal
      (.param_past (x := wordAct Rung.act w x) r hw))
    have e (u v) : whisk ℤ [r] [] (foamCell x u .param v) = foamCell x (r :: u) .param (v ++ []) :=
      whisk_foamCell [r] [] u .param v
    rw [map_sub, e, e] at h₁
    rw [map_sub, whisk_foamCell, whisk_foamCell] at h₂
    simp only [List.append_nil, List.nil_append, List.singleton_append] at h₁ h₂
    rw [← sub_add_sub_cancel]
    exact add_mem h₁ h₂

/-- By isotopy alone a dot on an upright passes every ladder none of whose rungs meets it. -/
theorem dot_past_ladder (j : Fin m) {w : List (Rung m)} (hw : wordAct Rung.act w x ≠ none)
    (h : ∀ r ∈ w, j ≠ r.step.source ∧ j ≠ r.step.target) :
    foamCell x w (.dot j) [] - foamCell x [] (.dot j) w ∈ isotopyIdeal x w w := by
  induction w with
  | nil => simp
  | cons r w ih =>
    obtain ⟨⟨hs, ht⟩, h⟩ := List.forall_mem_cons.1 h
    have h₁ := whisk_mem_ideal (R := isotopies) [r] []
      (ih (fun e => hw (by rw [wordAct_cons, e, Rung.act_none])) h)
    have h₂ := whisk_mem_ideal (R := isotopies) [] w (mem_isotopyIdeal
      (.dot_past (x := wordAct Rung.act w x) r j hs ht hw))
    have e (u v) : whisk ℤ [r] [] (foamCell x u (.dot j) v) =
        foamCell x (r :: u) (.dot j) (v ++ []) := whisk_foamCell [r] [] u (.dot j) v
    rw [map_sub, e, e] at h₁
    rw [map_sub, whisk_foamCell, whisk_foamCell] at h₂
    simp only [List.append_nil, List.nil_append, List.singleton_append] at h₁ h₂
    rw [← sub_add_sub_cancel]
    exact add_mem h₁ h₂

/-- By isotopy alone a rung that is bent to the left or to the right straightens. -/
theorem bent_rung (a : Step m) (hu : wordAct Rung.act [.single a] x ≠ none) :
    foamCell x [] (.create a) [.single a] * foamCell x [.single a] (.annihilate a.reverse) [] - 1 ∈
        isotopyIdeal x [.single a] [.single a] ∧
      foamCell x [.single a] (.create a.reverse) [] * foamCell x [] (.annihilate a) [.single a] -
        1 ∈ isotopyIdeal x [.single a] [.single a] :=
  ⟨mem_isotopyIdeal (.zigzag_left a hu), mem_isotopyIdeal (.zigzag_right a hu)⟩

/-- By isotopy alone a dot travels round a tube. -/
theorem dot_round_tube (x : Option (Labels m)) (a : Step m) :
    let C := foamCell x [] (.create a) []
    let A := foamCell x [] (.annihilate a) []
    C * foamCell x [] (.rungDot a) [.single a.reverse] * A -
      C * foamCell x [.single a] (.rungDot a.reverse) [] * A ∈ isotopyIdeal x [] [] := by
  intro C A
  rw [← sub_mul]
  exact mul_mem_ideal_of_mem_cells (mem_isotopyIdeal (.rungDot_create a))
    (foamCell_cells _ rfl rfl)

/-- By isotopy alone an exchange of rungs with the same direction can be undone after a quarter
turn, also for neighbours. -/
theorem turned_exchange (a b : Step m) (h : a.2 ≠ b.2) (h' : a.1 = b.1)
    (hu : wordAct Rung.act [.single b, .single a.reverse] x ≠ none) :
    foamCell x [] (.create a.reverse) [.single b, .single a.reverse] *
            foamCell x [.single a.reverse] (.exchange a b) [.single a.reverse] *
          foamCell x [.single a.reverse, .single b] (.annihilate a) [] *
        foamCell x [] (.exchange a.reverse b) [] - 1 ∈
      isotopyIdeal x [.single b, .single a.reverse] [.single b, .single a.reverse] := by
  have h₁ := mul_mem_ideal_of_mem_cells (mem_isotopyIdeal (.exchange_rotate (x := x) a b h))
    (foamCell_cells (x := x) (u := []) (v := []) (.exchange a.reverse b) rfl rfl)
  have h₂ := mem_isotopyIdeal (.exchange_inverse b a.reverse h.symm (fun e => by
    have e₁ : b.1 = -a.1 := e.1
    rw [h'] at e₁
    exact absurd e₁ (by rcases Int.units_eq_one_or b.1 with e | e <;> simp [e])) hu)
  rw [sub_mul] at h₁
  have h₃ := add_mem h₁ h₂
  rwa [sub_add_sub_cancel] at h₃

/-- By isotopy alone a rung passes two others in the same way if these are exchanged before and
exchanged back afterwards. -/
theorem pass_exchanged (a b c : Step m) (hab : a.2 ≠ b.2) (hbc : b.2 ≠ c.2) (hac : a.2 ≠ c.2)
    (h : ¬Adjacent b a) (hu : wordAct Rung.act [.single b, .single a, .single c] x ≠ none) :
    foamCell x [] (.exchange b a) [.single c] * foamCell x [.single a] (.exchange b c) [] *
          foamCell x [] (.exchange a c) [.single b] * foamCell x [.single c] (.exchange a b) [] -
        foamCell x [.single b] (.exchange a c) [] * foamCell x [] (.exchange b c) [.single a] ∈
      isotopyIdeal x [.single b, .single a, .single c] [.single c, .single b, .single a] :=
  Sl2.pass_exchanged hab hbc hac h hu

/-- By isotopy alone a rung that is moved past a distant rung and back keeps its dot. -/
theorem dot_carried (a b : Step m) (h : a.2 ≠ b.2) (h' : ¬Adjacent a b)
    (hu : wordAct Rung.act [.single a, .single b] x ≠ none) :
    foamCell x [] (.exchange a b) [] * foamCell x [.single b] (.rungDot a) [] *
        foamCell x [] (.exchange b a) [] - foamCell x [] (.rungDot a) [.single b] ∈
      isotopyIdeal x [.single a, .single b] [.single a, .single b] :=
  Sl2.dot_carried h h' hu

/-- By isotopy alone a rung labelled `2` that closes and opens slides round a double tube. -/
theorem mergeSplit_round_tube (a : Step m) (ℓ : Labels m) (hs : ℓ a.source = 0)
    (ht : ℓ a.target = 2) :
    let x : Option (Labels m) := some ℓ
    let K := foamCell x [.single a] (.annihilate a) [.single a.reverse] *
      foamCell x [] (.annihilate a) []
    mergeSplit x [] a [.single a.reverse, .single a.reverse] * K -
        mergeSplit x [.single a, .single a] a.reverse [] * K ∈
      isotopyIdeal x [.single a, .single a, .single a.reverse, .single a.reverse] [] :=
  Sl2.mergeSplit_round_tube ℓ hs ht

/-- By isotopy alone, where a facet labelled `1` bulges twice in a row over to an empty upright,
joining the two bulges is straightening the upper one. -/
theorem two_bulges (a : Step m) (ℓ : Labels m) (hs : ℓ a.source = 0) (ht : ℓ a.target = 1) :
    foamCell (some ℓ) [.single a] (.annihilate a.reverse) [.single a.reverse] -
        foamCell (some ℓ) [] (.annihilate a) [.single a, .single a.reverse] ∈
      isotopyIdeal (some ℓ) [.single a, .single a.reverse, .single a, .single a.reverse]
        [.single a, .single a.reverse] :=
  Sl2.two_bulges ℓ hs ht

/-- By isotopy alone a dot on the bulge of a facet over to an empty upright is a dot on the
facet. -/
theorem dot_on_bulge (a : Step m) (ℓ : Labels m) (hs : ℓ a.source = 0) (ht : ℓ a.target = 1) :
    foamCell (some ℓ) [] (.create a) [] *
          foamCell (some ℓ) [.single a] (.dot a.source) [.single a.reverse] *
        foamCell (some ℓ) [] (.annihilate a) [] - foamCell (some ℓ) [] (.dot a.target) [] ∈
      isotopyIdeal (some ℓ) [] [] := by
  set x : Option (Labels m) := some ℓ
  set C := foamCell x [] (.create a) []
  set A := foamCell x [] (.annihilate a) []
  set D := foamCell x [] (.dot a.target) []
  set E := foamCell x [.single a, .single a.reverse] (.dot a.target) []
  set R := foamCell x [.single a] (.rungDot a.reverse) []
  set M := foamCell x [.single a] (.dot a.source) [.single a.reverse]
  have hC : C ∈ foamCells x [] [.single a, .single a.reverse] := foamCell_cells _ rfl rfl
  have hA : A ∈ foamCells x [.single a, .single a.reverse] [] := foamCell_cells _ rfl rfl
  have e (u : List (Rung m)) {lo hi : List (Rung m)} (p : Piece m lo hi) (v : List (Rung m)) :
      whisk ℤ [.single a] [] (foamCell x u p v) =
        foamCell x (.single a :: u) p (v ++ []) := whisk_foamCell [.single a] [] u p v
  have h₁ := whisk_mem_ideal (R := isotopies) (a := x) [.single a] []
    (mem_isotopyIdeal (.dot_target a.reverse ℓ rfl (by rwa [Step.target_reverse])))
  have h₂ := whisk_mem_ideal (R := isotopies) (a := x) [.single a] []
    (mem_isotopyIdeal (.dot_source a.reverse ℓ rfl (by rwa [Step.source_reverse]) fun e => by
      have h := wordAct_digon (a := a) (ℓ := ℓ) (by simp [ht]) (by simp [hs])
      rw [wordAct_cons, e] at h
      simp at h))
  rw [map_sub, e, e, Step.target_reverse] at h₁
  rw [map_sub, e, e, Step.source_reverse] at h₂
  have h₃ : C * E - D * C ∈ isotopyIdeal x [] [.single a, .single a.reverse] :=
    mem_isotopyIdeal (.interchange (.create a) (.dot a.target) [])
  have h₄ : C * A - 1 ∈ isotopyIdeal x [] [] := mem_isotopyIdeal (.detour a ℓ rfl hs ht)
  rw [show C * M * A - D = C * ((R - E) - (R - M)) * A + (C * E - D * C) * A + D * (C * A - 1) by
    noncomm_ring]
  exact add_mem (add_mem (mul_mem_ideal_of_mem_cells
      (mul_mem_ideal_of_mem_cells' hC (sub_mem h₂ h₁)) hA) (mul_mem_ideal_of_mem_cells h₃ hA))
    (mul_mem_ideal_of_mem_cells' (foamCell_cells _ rfl rfl) h₄)

/-- A detour of a facet labelled `2` is removed: the ladder of two opposite rungs labelled `2` is
isomorphic to the straight sheet. -/
theorem two_facet_detour :
    let x : Option (Labels 2) := some ![2, 0]
    let w : List (Rung 2) := [.double (1, 0), .double (-1, 0)]
    ∃ α ∈ foamCells x w [], ∃ β ∈ foamCells x [] w,
      LocalRelation x w w (α * β - 1) ∧ LocalRelation x [] [] (β * α - 1) := by
  intro x w
  have h := inversePair_swapRung (ℓ := (![0, 2] : Labels 2)) (a := ((1, 0) : Step 2)) (by decide)
  rw [show swapRung (![0, 2] : Labels 2) ((1, 0) : Step 2) = .double (1, 0) by decide,
    show swapLabels (![0, 2] : Labels 2) ((1, 0) : Step 2) = ![2, 0] by decide] at h
  obtain ⟨α, ⟨hα, dα⟩, β, ⟨hβ, dβ⟩, h₁, h₂⟩ := h.iso'
  have d₁ := mul_mem_homogeneousPart dα dβ
  have d₂ := mul_mem_homogeneousPart dβ dα
  exact ⟨α, hα, β, hβ,
    localRelation_of_mem (sub_mem d₁ one_mem_homogeneousPart)
      (sub_mem (mul_mem_cells hα hβ) (one_mem_cells _ _)) h₁,
    localRelation_of_mem (sub_mem d₂ one_mem_homogeneousPart)
      (sub_mem (mul_mem_cells hβ hα) (one_mem_cells _ _)) h₂⟩

end Isotopy

end

end FoamCat.Sl2.FoamSanity
