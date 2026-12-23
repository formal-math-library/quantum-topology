/-
The edges, arrows and edge maps of the odd Khovanov cube in the words of the source.
-/
import Canon.Khovanov.Odd.SignAssignment
import Canon.Lemmas.Khovanov.Odd.EdgeMapCompose

/-!
# The cube of odd Khovanov homology as its source has it

Ozsváth, Rasmussen and Szabó draw an edge of the cube of resolutions from one state to another,
draw an arrow between the two strands of a resolved crossing, and fix the map of a split only up to
sign until the arrow tells which of the two maps is meant.  The library records an edge by its first
state and a crossing, an arrow by a truth value, and the map of a split by a formula.  Here the two
are compared; for the edges see `Checks.OddCubeEdges.existsUnique_edge_iff`.

## Main results

* `eq_sides`: a square of the cube has two paths from its first to its last state.
* `bijOn_arrows`: the arrows are the ordered pairs of the two strands at each crossing.
* `eq_mergeQuotientEquiv_iff`, `eq_collapseHom_iff`: the identifications of a merge are the natural
  ones.
* `exists_unit_iff`, `eq_edgeMap_iff`: a split has two maps, and the arrow selects one of them.
-/

namespace Checks.OddKhovanovCube

open Diagram OddKhovanov

variable {D : PD}

/-- A square of the cube has exactly two paths from its first to its last state: the two sides along
which its composites are taken. -/
theorem eq_sides (f : Face D) {e e' : Edge D} (h : e.source = f.source)
    (h' : e'.source = e.target) (hf : e'.target = f.edge₂.target) :
    (e = f.edge₁ ∧ e' = f.edge₂) ∨ (e = f.edge₃ ∧ e' = f.edge₄) := by
  obtain ⟨⟨s, x⟩, hx⟩ := e
  obtain ⟨⟨s', y⟩, hy⟩ := e'
  obtain rfl : s = f.source := h
  obtain rfl : s' = Function.update f.source x true := h'
  have hy' : Function.update f.source x true y = false := hy
  have hx' : f.source x = false := hx
  have hyx : y ≠ x := by
    rintro rfl
    rw [Function.update_self] at hy'
    exact Bool.noConfusion hy'
  have key : ∀ z, Function.update (Function.update f.source x true) y true z =
      Function.update (Function.update f.source f.fst true) f.snd true z := congrFun hf
  have mem : ∀ z, f.source z = false → (z = x ∨ z = y) → z = f.fst ∨ z = f.snd := by
    intro z hz hzxy
    by_contra! hne
    have := key z
    rw [Function.update_of_ne hne.2, Function.update_of_ne hne.1, hz] at this
    rcases hzxy with rfl | rfl
    · rw [Function.update_of_ne hyx.symm, Function.update_self] at this
      exact Bool.noConfusion this
    · rw [Function.update_self] at this
      exact Bool.noConfusion this
  rw [Function.update_of_ne hyx] at hy'
  rcases mem x hx' (Or.inl rfl) with rfl | rfl <;> rcases mem y hy' (Or.inr rfl) with rfl | rfl
  · exact absurd rfl hyx
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hyx

/-- The two darts on the strand of the `0`-resolution through the dart `i` of a crossing, where `b`
tells whether the overcrossing runs through the odd darts. -/
def strandEnds (b : Bool) (i : ZMod 4) : Finset (ZMod 4) :=
  {i, if (decide (i = 1 ∨ i = 3) == b) = false then i + 1 else i - 1}

/-- The strand of the `0`-resolution through a dart: the two darts that it joins. -/
def strand (d : D.Dart) : Finset D.Dart := {d, D.smooth (fun _ => false) d}

/-- The strands at a crossing in terms of the four darts there. -/
theorem strand_eq_image (c : D.Crossing) (i : ZMod 4) :
    strand ((c, i) : D.Dart) = (strandEnds (D.oddOver c) i).image (Prod.mk c) := by
  rw [strand, strandEnds, Finset.image_insert, Finset.image_singleton, PD.smooth, D.isOver_eq]
  split_ifs <;> rfl

/-- There are two strands at a crossing, through the darts `0` and `2`. -/
theorem strand_cases (c : D.Crossing) :
    strand ((c, 0) : D.Dart) ≠ strand (c, 2) ∧
      ∀ i, strand ((c, i) : D.Dart) = strand (c, 0) ∨ strand ((c, i) : D.Dart) = strand (c, 2) := by
  have key : ∀ b : Bool, strandEnds b 0 ≠ strandEnds b 2 ∧
      ∀ i, strandEnds b i = strandEnds b 0 ∨ strandEnds b i = strandEnds b 2 := by decide
  have hinj := Finset.image_injective (Prod.mk_right_injective c (β := ZMod 4))
  simp only [strand_eq_image, ne_eq, hinj.eq_iff]
  exact key _

/-- The arrows are the choices, at every crossing, of an order of the two strands of the
`0`-resolution there: the arrow runs from the first strand to the second. -/
theorem bijOn_arrows : Set.BijOn (fun (a : Arrows D) c => (strand (a.tail c), strand (a.head c)))
    Set.univ {p | ∀ c, ∃ i j : ZMod 4, strand ((c, i) : D.Dart) ≠ strand (c, j) ∧
      p c = (strand (c, i), strand (c, j))} := by
  refine ⟨fun a _ c => ?_, fun a _ a' _ h => funext fun c => ?_, fun p hp => ?_⟩
  · rcases ha : a c with _ | _
    · exact ⟨0, 2, (strand_cases c).1, by simp [Arrows.tail, Arrows.head, ha]⟩
    · exact ⟨2, 0, (strand_cases c).1.symm, by simp [Arrows.tail, Arrows.head, ha]⟩
  · have h := congrArg Prod.fst (congrFun h c)
    rcases ha : a c with _ | _ <;> rcases ha' : a' c with _ | _ <;>
      simp only [Arrows.tail, ha, ha', Bool.false_eq_true, if_true, if_false] at h ⊢
    · exact absurd h (strand_cases c).1
    · exact absurd h.symm (strand_cases c).1
  · classical
    refine ⟨fun c => decide (p c = (strand (c, 2), strand (c, 0))), trivial, funext fun c => ?_⟩
    obtain ⟨i, j, hij, hp⟩ := hp c
    have h02 := (strand_cases c).1
    rcases (strand_cases c).2 i with hi | hi <;> rcases (strand_cases c).2 j with hj | hj
    · exact absurd (hi.trans hj.symm) hij
    · simp [Arrows.tail, Arrows.head, hp, hi, hj, h02]
    · simp [Arrows.tail, Arrows.head, hp, hi, hj]
    · exact absurd (hi.trans hj.symm) hij

/-- A half turn of a crossing carries the arrow there to the opposite one. -/
theorem opp_tail (a : Arrows D) (c : D.Crossing) : D.opp (a.tail c) = a.head c := by
  rcases ha : a c with _ | _ <;> simp only [Arrows.tail, Arrows.head, ha, PD.opp] <;> rfl

section Merge

variable (R : Type*) [CommRing R] {e : Edge D} (h : e.IsSplit)

/-- The identification of the circles before a merge, modulo the difference of the two that merge,
with the circles after it is the one that sends the class of each circle to the circle in which it
lies. -/
theorem eq_mergeQuotientEquiv_iff
    (φ : ((D.Circle e.target →₀ R) ⧸ Submodule.span R {newCircleDiff R e}) ≃ₗ[R]
      (D.Circle e.source →₀ R)) :
    φ = mergeQuotientEquiv R e h ↔
      (∀ d, φ (Submodule.Quotient.mk (Finsupp.single (D.dartCircle e.target d) 1)) =
        Finsupp.single (D.dartCircle e.source d) 1) ∧
      ∀ l, φ (Submodule.Quotient.mk (Finsupp.single (D.loopCircle e.target l) 1)) =
        Finsupp.single (D.loopCircle e.source l) 1 := by
  have hd (d : D.Dart) : mergeQuotientEquiv R e h
      (Submodule.Quotient.mk (Finsupp.single (D.dartCircle e.target d) 1)) =
        Finsupp.single (D.dartCircle e.source d) 1 := by
    rw [← circleTransfer_dartCircle_of_isSplit e h d]
    exact Finsupp.mapDomain_single
  have hl (l : Fin D.loops) : mergeQuotientEquiv R e h
      (Submodule.Quotient.mk (Finsupp.single (D.loopCircle e.target l) 1)) =
        Finsupp.single (D.loopCircle e.source l) 1 := Finsupp.mapDomain_single
  constructor
  · rintro rfl
    exact ⟨hd, hl⟩
  · rintro ⟨hd', hl'⟩
    refine LinearEquiv.toLinearMap_injective
      (Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun C => LinearMap.ext_ring ?_))
    rcases D.exists_eq_dartCircle_or_eq_loopCircle e.target C with ⟨d, rfl⟩ | ⟨l, rfl⟩
    · exact (hd' d).trans (hd d).symm
    · exact (hl' l).trans (hl l).symm

/-- The map of a merge is the algebra map that sends each circle to the circle in which it lies. -/
theorem eq_collapseHom_iff (f : CircleExterior R D e.target →ₐ[R] CircleExterior R D e.source) :
    f = collapseHom R e h ↔
      (∀ d, f (circleGen R D e.target d) = circleGen R D e.source d) ∧
      ∀ l, f (ExteriorAlgebra.ι R (Finsupp.single (D.loopCircle e.target l) 1)) =
        ExteriorAlgebra.ι R (Finsupp.single (D.loopCircle e.source l) 1) := by
  obtain ⟨hd, hl⟩ := (eq_mergeQuotientEquiv_iff R h _).1 rfl
  have key (x : D.Circle e.target →₀ R) : collapseHom R e h (ExteriorAlgebra.ι R x) =
      ExteriorAlgebra.ι R (mergeQuotientEquiv R e h (Submodule.Quotient.mk x)) :=
    ExteriorAlgebra.map_apply_ι _ x
  constructor
  · rintro rfl
    exact ⟨fun d => (key _).trans (congrArg _ (hd d)), fun l => (key _).trans (congrArg _ (hl l))⟩
  · rintro ⟨hd', hl'⟩
    refine ExteriorAlgebra.hom_ext (Finsupp.lhom_ext' fun C => LinearMap.ext_ring ?_)
    rcases D.exists_eq_dartCircle_or_eq_loopCircle e.target C with ⟨d, rfl⟩ | ⟨l, rfl⟩
    · exact (hd' d).trans ((key _).trans (congrArg _ (hd d))).symm
    · exact (hl' l).trans ((key _).trans (congrArg _ (hl l))).symm

/-- The map of a merge is onto. -/
theorem collapseHom_surjective : Function.Surjective (collapseHom R e h) :=
  ExteriorAlgebra.map_surjective_iff.2
    ((mergeQuotientEquiv R e h).surjective.comp (Submodule.mkQ_surjective _))

end Merge

section Split

variable {R : Type*} [CommRing R] (a : Arrows D) {e : Edge D} (h : e.IsSplit)

/-- The two circles of a split, ordered by the arrow, are those at the darts `1` and `3` in one of
the two orders. -/
theorem exists_splitDifference_eq (e : Edge D) :
    ∃ v : ℤˣ, splitDifference R a e = (v : ℤ) • ExteriorAlgebra.ι R (newCircleDiff R e) := by
  rcases ha : a e.crossing with _ | _
  · exact ⟨1, by simp [splitDifference, newCircleDiff, circleGen, Arrows.turnedTail,
      Arrows.turnedHead, Arrows.tail, Arrows.head, PD.rot, ha]; rfl⟩
  · exact ⟨-1, by simp [splitDifference, newCircleDiff, circleGen, Arrows.turnedTail,
      Arrows.turnedHead, Arrows.tail, Arrows.head, PD.rot, ha]; rfl⟩

/-- A split has two maps, which differ by a sign: the identification of the exterior algebra on the
circles before the split with a quotient of that on the circles after it, followed by the product
with one of the two differences of the new circles. -/
theorem exists_unit_iff (F : CircleExterior R D e.source →ₗ[R] CircleExterior R D e.target) :
    (∃ u : ℤˣ, ∀ ω, F (collapseHom R e h ω) =
        (u : ℤ) • (ExteriorAlgebra.ι R (newCircleDiff R e) * ω)) ↔
      F = edgeMap R a e ∨ F = -edgeMap R a e := by
  obtain ⟨v, hv⟩ := exists_splitDifference_eq (R := R) a e
  have key (ω) : edgeMap R a e (collapseHom R e h ω) =
      (v : ℤ) • (ExteriorAlgebra.ι R (newCircleDiff R e) * ω) := by
    rw [edgeMap_collapseHom_of_isSplit, hv, smul_mul_assoc]
  constructor
  · rintro ⟨u, hu⟩
    rcases Int.units_eq_one_or (u * v) with huv | huv
    · obtain rfl : u = v := by rw [← mul_one u, ← Int.units_mul_self v, ← mul_assoc, huv, one_mul]
      exact Or.inl (LinearMap.ext fun x => by
        obtain ⟨ω, rfl⟩ := collapseHom_surjective R h x
        rw [hu, key])
    · obtain rfl : u = -v := by
        rw [← mul_one u, ← Int.units_mul_self v, ← mul_assoc, huv, neg_one_mul]
      exact Or.inr (LinearMap.ext fun x => by
        obtain ⟨ω, rfl⟩ := collapseHom_surjective R h x
        rw [hu, LinearMap.neg_apply, key, Units.val_neg, neg_smul])
  · rintro (rfl | rfl)
    · exact ⟨v, key⟩
    · exact ⟨-v, fun ω => by rw [LinearMap.neg_apply, key, Units.val_neg, neg_smul]⟩

/-- Of the two maps of a split, the arrow selects the one that takes `1` to the circle at the tail
minus the circle at the head. -/
theorem eq_edgeMap_iff {F : CircleExterior R D e.source →ₗ[R] CircleExterior R D e.target}
    (hF : ∃ u : ℤˣ, ∀ ω, F (collapseHom R e h ω) =
      (u : ℤ) • (ExteriorAlgebra.ι R (newCircleDiff R e) * ω)) :
    F = edgeMap R a e ↔ F 1 = splitDifference R a e := by
  constructor
  · rintro rfl
    rw [← map_one (collapseHom R e h), edgeMap_collapseHom_of_isSplit, mul_one]
  · intro h1
    obtain ⟨u, hu⟩ := hF
    refine LinearMap.ext fun x => ?_
    obtain ⟨ω, rfl⟩ := collapseHom_surjective R h x
    rw [edgeMap_collapseHom_of_isSplit, ← h1, ← map_one (collapseHom R e h), hu, hu, mul_one,
      smul_mul_assoc]

end Split

end Checks.OddKhovanovCube
