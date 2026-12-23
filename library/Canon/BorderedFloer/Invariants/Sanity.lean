import Canon.BorderedFloer.AnalyticDiagram.Sanity
import Canon.BorderedFloer.BorderedAlgebra.Sanity
import Canon.BorderedFloer.Invariants
import Canon.BorderedFloer.Invariants.Witnesses.DiagonalModules
import Canon.BorderedFloer.Invariants.Witnesses.RepresentativeModels
import Canon.Lemmas.BorderedFloer.GenericStructure
import Canon.Lemmas.BorderedFloer.ModuleCategory.AInfinity
import Canon.Lemmas.BorderedFloer.ModuleCategory.TypeD
import Canon.Lemmas.BorderedFloer.SphereDiagram
import Canon.Lemmas.BorderedFloer.TriangleCount
import Canon.Lemmas.FloerTheory.BorderedExamples.LongChord
import Canon.Lemmas.FloerTheory.BorderedExamples.NoOperations
import Canon.Lemmas.FloerTheory.BorderedExamples.Representatives
import Canon.Lemmas.FloerTheory.BorderedExamples.SolidTorus
import Canon.Lemmas.FloerTheory.BorderedExamples.TypeDCoefficient
import Canon.Lemmas.FurtherNotions.SolidTorusStandard
import Canon.Manifold.Orientation.Euclidean

/-!
# Tests for the type A module and the type D structure of a diagram

* The complex structure of the surface is admissible; families that vanish somewhere are not.
* On chord elements the operation is the count of curves with these chords; on the torus a curve
  with the first chord gives the reversed chord in `δ¹`.  Reversed chords multiply in their order,
  and each input is read at the pairs occupied before it.
* On the solid torus with a finger the lens, a curve without chords, counts in `m₁` and in `δ¹`.
* Without inputs the operation is the count of curves without chords, and an idempotent as the
  one input gives the identity of the generators which it fixes; the coefficients of the type D
  structure lie between the idempotents of the complements.
* On the diagonal diagram of the solid torus the triangle gives `m₂(x, ρ₁) = y`; its whole `CFA`
  and `CFD` exist, and modules with one generator, or with both but no arrows, are not they.  The
  standard diagram of the solid torus represents it, is provincially admissible, and has a type A
  module for generic structures and a type D structure with one generator for every admissible
  one.  A rectangle tells the order of the chords in `δ¹`.
* The diagram of the ball, the sphere with a puncture: its type A module is the ground field and
  its type D structure has one generator and `δ = 0`.  Structures without generators are neither.
* The sphere's module and structure, and larger ones homotopy equivalent to them, represent the
  invariants of the ball; a representative needs a bordered manifold, which is compact, and the
  module of some diagram of it; a constant map is no boundary of the solid torus.
-/

namespace BorderedFloer.InvariantsTest

open scoped Manifold ContDiff Topology
open BorderedFloer MatchedAlgebra DiagramModels

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The complex structure of the surface, as a constant family. -/
noncomputable def standard : H.StructureFamily :=
  fun _ _ => ((Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ)

/-- **Example.**  The complex structure of the surface is admissible. -/
theorem isAdmissibleStructure_standard : standard H ∈ H.admissibleStructures :=
  ⟨Set.univ, Filter.univ_mem, HeegaardFloer.ComplexStructurePath.isAlmostComplexPath_smul_I,
    fun s _ => ⟨fun a v hv => by
      show 0 < ((starRingEnd ℂ) v * (Complex.I * v)).im
      rw [mul_left_comm, Complex.conj_mul']
      simpa [← Complex.ofReal_pow] using pow_pos (norm_pos_iff.2 hv) 2, fun _ _ _ => rfl⟩⟩

/-- **Non-example.**  A family that vanishes somewhere is not admissible. -/
theorem not_isAdmissibleStructure_of_zero (J : H.StructureFamily) (a : H.Surface)
    (h : J 0 a = 0) : J ∉ H.admissibleStructures := by
  rintro ⟨V, -, hJ⟩
  have := (hJ.2 0 (Set.left_mem_Icc.2 zero_le_one)).1 a (1 : ℂ) one_ne_zero
  rw [h] at this
  change 0 < ((starRingEnd ℂ) 1 * (0 : ℂ)).im at this
  simp at this

/-- An admissible structure is the complex one at every point close to the puncture. -/
theorem isAdmissibleStructure_split (J : H.StructureFamily) (h : J ∈ H.admissibleStructures) :
    ∀ᶠ a in 𝓝 H.puncture, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ v : ℂ, (J s a v : ℂ) = Complex.I * v := by
  obtain ⟨V, hV, hJ⟩ := h
  filter_upwards [hV] with a ha s hs v
  exact (hJ.2 s hs).2 a ha v

/-- A generic property holds for some admissible structure. -/
theorem exists_isAdmissibleStructure {P : H.StructureFamily → Prop}
    (hP : H.HoldsForGenericStructure P) : ∃ J, J ∈ H.admissibleStructures ∧ P J := by
  obtain ⟨V, h1, h2, -, J, hJ, hPJ⟩ := exists_of_holdsForGenericStructure H hP
  exact ⟨J, ⟨V, h1.mem_nhds h2, hJ⟩, hPJ⟩

/-- Without inputs the operation is the count of curves without chords. -/
theorem typeAOperation_nil (J : H.StructureFamily) (x y : H.Generator) :
    H.typeAOperation J x [] y = H.curveCount J x y [] := by
  simp [AnalyticBorderedDiagram.typeAOperation, AnalyticBorderedDiagram.inputCoefficient]

/-- Over every set of pairs there is a horizontal section. -/
theorem exists_section (Z : PointedMatchedCircle k) (s : Finset (Fin (2 * k))) :
    ∃ f : Strand (4 * k), Z.IsSection f ∧ f.moving = ∅ ∧ f.IsHorizontal ∧
      f.source.image Z.matching = s := by
  have h : ∀ i, ∃ p, Z.matching p = i := fun i => by
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (by rw [Z.card_fiber i]; exact two_pos)
    exact ⟨p, (Finset.mem_filter.1 hp).2⟩
  choose g hg using h
  obtain ⟨ht, hs, -⟩ := Strand.target_idStrand (s.image g)
  have hinj : Set.InjOn Z.matching ↑(s.image g) := by
    intro a ha b hb e
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    rw [hg, hg] at e
    rw [e]
  have hor : (Strand.idStrand (s.image g)).IsHorizontal := fun i j e => by
    rw [Strand.idStrand_apply] at e
    split_ifs at e
    exact Option.some.inj e
  refine ⟨Strand.idStrand (s.image g), ⟨?_, ?_⟩, (Strand.moving_eq_empty _).2 hor, hor, ?_⟩
  · rw [hs]; exact hinj
  · rw [ht]; exact hinj
  · rw [hs, Finset.image_image]
    exact (Finset.image_congr fun i _ => hg i).trans Finset.image_id

/-- The coefficients of an idempotent. -/
theorem coeffAt_idempotent (s t : Finset (Fin (2 * k)))
    (ρ : Finset (Fin (4 * k) × Fin (4 * k))) :
    (idempotent Z s).coeffAt t ρ = if t = s ∧ ρ = ∅ then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    obtain ⟨f, hf, hm, hor, hs⟩ := exists_section Z t
    have e := (idempotent Z t).coeffAt_eq hf
    rw [hm, hs, idempotent_apply, if_pos ⟨hf, hor, hs⟩] at e
    exact e
  · rw [coeffAt]
    split_ifs with h'
    · rw [idempotent_apply, if_neg]
      rintro ⟨-, hor, hs⟩
      refine h ⟨h'.choose_spec.2.2.symm.trans hs, ?_⟩
      rw [← h'.choose_spec.2.1]
      exact (Strand.moving_eq_empty _).2 hor
    · rfl

/-- **Value.**  An idempotent as the one input gives the identity at the generators whose
occupied arcs it names, whatever the curves are. -/
theorem typeAOperation_idempotent (J : H.StructureFamily) (x y : H.Generator)
    (s : Finset (Fin (2 * k))) [Decidable (x = y)] :
    H.typeAOperation J x [idempotent Z s] y = if x = y ∧ H.occupied x = s then 1 else 0 := by
  classical
  simp only [AnalyticBorderedDiagram.typeAOperation, AnalyticBorderedDiagram.inputCoefficient]
  rw [Finset.sum_eq_zero (fun ρ hρ => ?_), add_zero]
  · by_cases hxy : x = y <;> simp [hxy, coeffAt_idempotent]
  · rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, Nat.one_pos⟩), mul_zero]
    simp [coeffAt_idempotent, Finset.nonempty_iff_ne_empty.1 ((Finset.mem_filter.1 hρ).2 _)]

/-- The coefficients of the element of a set of chords, at pairs over which it has a section. -/
theorem coeffAt_chordElement (σ ρ : Finset (Fin (4 * k) × Fin (4 * k))) (t : Finset (Fin (2 * k)))
    (h : ∃ f, Z.IsSection f ∧ f.moving = σ ∧ f.source.image Z.matching = t) :
    (chordElement Z σ).coeffAt t ρ = if ρ = σ then 1 else 0 := by
  classical
  split_ifs with hρ
  · obtain ⟨f, hf, hm, rfl⟩ := h
    subst hρ hm
    rw [coeffAt_eq _ hf, MatchedAlgebraTest.chordElement_apply, if_pos ⟨hf, rfl⟩]
  · rw [coeffAt]
    split_ifs with h'
    · rw [MatchedAlgebraTest.chordElement_apply, if_neg]
      exact fun e => hρ (h'.choose_spec.2.1.symm.trans e.2)
    · rfl

/-- **Value.**  On the elements of non-empty sets of chords, met at pairs over which each has a
section, the operation is the count of the curves with these sets of chords. -/
theorem typeAOperation_chords (J : H.StructureFamily) (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (hne : ∀ ρ ∈ ρs, ρ.Nonempty)
    (hsec : ∀ (i : ℕ) (hi : i < ρs.length), ∃ f, Z.IsSection f ∧ f.moving = ρs[i] ∧
      f.source.image Z.matching =
        AnalyticBorderedDiagram.occupiedAfter Z (H.occupied x) (ρs.take i)) :
    H.typeAOperation J x (ρs.map (chordElement Z)) y = H.curveCount J x y ρs := by
  classical
  rw [AnalyticBorderedDiagram.typeAOperation]
  simp only [AnalyticBorderedDiagram.inputCoefficient]
  have hlen : (ρs.map (chordElement Z)).length = ρs.length := List.length_map ..
  let r : Fin (ρs.map (chordElement Z)).length → Finset (Fin (4 * k) × Fin (4 * k)) :=
    fun i => ρs[(i : ℕ)]'(hlen ▸ i.2)
  have hr : List.ofFn r = ρs := List.ext_getElem (by simp) fun i h₁ h₂ => by simp [r]
  rw [Finset.sum_eq_single r, hr, Finset.prod_eq_one fun i _ => ?_, mul_one,
    add_eq_right.2]
  · split_ifs with h <;> try rfl
    have h0 : 0 < ρs.length := by omega
    simp only [List.getElem_map]
    rw [coeffAt_chordElement _ _ _ (by simpa [AnalyticBorderedDiagram.occupiedAfter] using hsec 0 h0),
      if_neg (hne _ (List.getElem_mem h0)).ne_empty.symm]
  · simp only [List.getElem_map]
    rw [coeffAt_chordElement _ _ _ (hsec i (hlen ▸ i.2)), if_pos rfl]
  · intro ρ _ hρ
    have hex : ∃ m, ∃ h : m < (ρs.map (chordElement Z)).length, ρ ⟨m, h⟩ ≠ r ⟨m, h⟩ := by
      by_contra hall
      push Not at hall
      exact hρ (funext fun i => hall i i.2)
    obtain ⟨hm, hne'⟩ := Nat.find_spec hex
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ ⟨Nat.find hex, hm⟩) ?_)
    have htake : (List.ofFn ρ).take (Nat.find hex) = ρs.take (Nat.find hex) := by
      refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
      have hi : i < Nat.find hex := lt_of_lt_of_le h₁ (List.length_take_le _ _)
      simpa [r] using not_not.1 fun e => Nat.find_min hex hi ⟨hi.trans hm, e⟩
    simp only [List.getElem_map, htake]
    rw [coeffAt_chordElement _ _ _ (hsec _ (hlen ▸ hm))]
    exact if_neg hne'
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      fun i => hne _ (List.getElem_mem _)⟩) h

/-- The coefficient of `y` in `δ¹ x` lies between the idempotents of the two complements. -/
theorem typeDCoefficient_idempotent (J : H.StructureFamily) (x y : H.Generator) :
    idempotent Z.reverse (H.occupied x)ᶜ * H.typeDCoefficient J x y *
        idempotent Z.reverse (H.occupied y)ᶜ = H.typeDCoefficient J x y := by
  have h := fun s => (idempotent_mul_idempotent (Z := Z.reverse) s s).trans (if_pos rfl)
  simp only [AnalyticBorderedDiagram.typeDCoefficient, ← mul_assoc, h]
  simp only [mul_assoc, h]

/-- On the torus circle the first chord frees the first pair and occupies the second, and the
second chord goes back. -/
theorem occupiedAfter_torus :
    AnalyticBorderedDiagram.occupiedAfter MatchedAlgebraTest.torus ({0} : Finset (Fin 2))
        [{((0 : Fin 4), 1)}] = ({1} : Finset (Fin 2)) ∧
      AnalyticBorderedDiagram.occupiedAfter MatchedAlgebraTest.torus ({0} : Finset (Fin 2))
        [{((0 : Fin 4), 1)}, {((1 : Fin 4), 2)}] = ({0} : Finset (Fin 2)) := by
  decide

open AnalyticDiagramTest in
/-- **Value.**  On the solid torus, whose one generator occupies the second arc, type A is in the
idempotent of that arc and type D in that of the first. -/
theorem solidTorus_idempotents (J : solidTorus.StructureFamily) :
    (∀ M : AInfinityModule (borderedDGA torusCircle), solidTorus.IsTypeAModule J M →
        ∀ a, M.idem a = ({1} : Finset (Fin 2))) ∧
      ∀ N : TypeDStructure (borderedDGA torusCircle.reverse), solidTorus.IsTypeDStructure J N →
        ∀ a, N.idem a = ({0} : Finset (Fin 2)) := by
  constructor
  · rintro M ⟨-, e, hi, -⟩ a
    exact (hi a).trans (solidTorus_occupied _)
  · rintro N ⟨-, e, hi, -⟩ a
    rw [hi a, solidTorus_occupied]
    decide

open MatchedAlgebraTest in
/-- **Value.**  If the only curves from `x` to `y` on a diagram over the torus circle are those
with the first chord, `δ¹ x` has at `y` the strand of the last chord of the reversed circle. -/
theorem typeDCoefficient_torus (H : AnalyticBorderedDiagram torus) (J : H.StructureFamily)
    (x y : H.Generator) (hx : H.occupied x = ({0} : Finset (Fin 2)))
    (hy : H.occupied y = ({1} : Finset (Fin 2)))
    (hcount : ∀ l : List (Fin 4 × Fin 4),
      H.curveCount J x y (l.map fun c => {c}) = if l = [(0, 1)] then 1 else 0) :
    (H.typeDCoefficient J x y).toStrands (strand 2 3) = 1 := by
  let _ : ∀ f : Strand (4 * 1), Decidable (torus.reverse.IsSection f) := fun f =>
    decidable_of_iff _ (isSection_iff torus.reverse f).symm
  rw [AnalyticBorderedDiagram.typeDCoefficient, finsum_eq_single _ [((0 : Fin 4), (1 : Fin 4))]
    fun l hl => by rw [hcount, if_neg hl, zero_smul]]
  rw [hcount, if_pos rfl, one_smul]
  refine (BorderedAlgebraTest.mul_idempotent_apply _ _ _).trans ?_
  rw [idempotent_mul_apply, AnalyticBorderedDiagram.reversedChordProduct, List.map_singleton,
    List.prod_singleton, chordElement_apply, hx, hy]
  decide +kernel

local instance (Z : PointedMatchedCircle k) (f : Strand (4 * k)) : Decidable (Z.IsSection f) :=
  decidable_of_iff _ (MatchedAlgebraTest.isSection_iff Z f).symm

open FingerTorus in
/-- **Value.**  On the diagram of the solid torus with a finger, for every structure that is split
near the puncture, the curve over the lens, which has no chords, gives the coefficient one in
`m₁`. -/
theorem typeAOperation_lens {J : fingerTorus.StructureFamily}
    (hJ : J ∈ fingerTorus.admissibleStructures) :
    fingerTorus.typeAOperation J (generator 0) [] (generator 2) = 1 := by
  obtain ⟨V, hV, hJ⟩ := hJ
  exact (typeAOperation_nil fingerTorus J _ _).trans (curveCount_cell hV hJ 2)

open FingerTorus AnalyticDiagramTest in
/-- **Value.**  The same curve gives the coefficient one, the idempotent of the first generator, in
`δ¹`. -/
theorem typeDCoefficient_lens {J : fingerTorus.StructureFamily}
    (hJ : J ∈ fingerTorus.admissibleStructures) :
    fingerTorus.typeDCoefficient J (generator 0) (generator 2) =
      idempotent torusCircle.reverse ({1} : Finset (Fin 2)) := by
  obtain ⟨V, hV, hJ⟩ := hJ
  have h : ∀ c : Fin 3, c ≠ 1 → (fingerTorus.occupied (generator c))ᶜ = ({1} : Finset (Fin 2)) :=
    fun c => by
      rw [occupied_generator]
      revert c
      decide
  have h' := typeDCoefficient_cell hV hJ 2
  rw [h _ (by decide), h _ (by decide), show AnalyticBorderedDiagram.reversedChordProduct
    torusCircle (chords 2) = 1 from List.prod_nil, mul_one, idempotent_mul_idempotent,
    if_pos rfl] at h'
  exact h'

open MatchedAlgebraTest AnalyticDiagramTest in
/-- **Value.**  The order of the chords in `typeDCoefficient`: of the chords from the second to the
third point and then from the first to the second, reversed, the product has the strand between
the outer points; in the other order it does not, as the reversed chords do not compose. -/
theorem reversedChordProduct_torus :
    (AnalyticBorderedDiagram.reversedChordProduct torusCircle
        [((1 : Fin 4), 2), ((0 : Fin 4), 1)]).toStrands
          ⟨![none, some 3, none, none], by decide⟩ = 1 ∧
      (AnalyticBorderedDiagram.reversedChordProduct torusCircle
        [((0 : Fin 4), 1), ((1 : Fin 4), 2)]).toStrands
          ⟨![none, some 3, none, none], by decide⟩ = 0 := by
  have hc := fun ρ (f : Strand (4 * 1)) => chordElement_apply (Z := torusCircle.reverse) ρ f
  simp only [MatchedAlgebra.toStrands] at hc
  constructor <;>
    simp only [AnalyticBorderedDiagram.reversedChordProduct, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] <;>
    refine (StrandsAlgebra.mul_apply _ _ _).trans ?_ <;>
    simp only [hc] <;>
    decide +kernel

open MatchedAlgebraTest AnalyticDiagramTest in
/-- **Value.**  The second input is read at the pairs occupied after the first set of chords: from
the first pair, the first chord and then the second one have coefficient one. -/
theorem inputCoefficient_torus :
    AnalyticBorderedDiagram.inputCoefficient ({0} : Finset (Fin 2))
        [chordElement torusCircle {((0 : Fin 4), 1)}, chordElement torusCircle {((1 : Fin 4), 2)}]
        ![{((0 : Fin 4), 1)}, {((1 : Fin 4), 2)}] = 1 := by
  have h01 : ∃ f : Strand 4, torusCircle.IsSection f ∧
      f.moving = ({((0 : Fin 4), 1)} : Finset (Fin 4 × Fin 4)) ∧
      f.source.image torusCircle.matching = ({0} : Finset (Fin 2)) :=
    ⟨strand 0 1, by decide⟩
  have h12 : ∃ f : Strand 4, torusCircle.IsSection f ∧
      f.moving = ({((1 : Fin 4), 2)} : Finset (Fin 4 × Fin 4)) ∧
      f.source.image torusCircle.matching = ({1} : Finset (Fin 2)) :=
    ⟨strand 1 2, by decide⟩
  have e1 : AnalyticBorderedDiagram.occupiedAfter torusCircle ({0} : Finset (Fin 2))
      [({((0 : Fin 4), 1)} : Finset (Fin 4 × Fin 4))] = ({1} : Finset (Fin 2)) := by decide
  refine (Fin.prod_univ_two _).trans ?_
  show (chordElement torusCircle {((0 : Fin 4), 1)}).coeffAt ({0} : Finset (Fin 2))
      {((0 : Fin 4), 1)} *
    (chordElement torusCircle {((1 : Fin 4), 2)}).coeffAt
      (AnalyticBorderedDiagram.occupiedAfter torusCircle ({0} : Finset (Fin 2))
        [({((0 : Fin 4), 1)} : Finset (Fin 4 × Fin 4))]) {((1 : Fin 4), 2)} = 1
  rw [coeffAt_chordElement _ _ _ h01, if_pos rfl, e1, coeffAt_chordElement _ _ _ h12, if_pos rfl,
    one_mul]

open MatchedAlgebraTest AnalyticDiagramTest in
/-- **Value.**  On the diagonal diagram of the solid torus, for its complex structure, the curve
over the triangle gives the coefficient one in `m₂(x, a(ρ₁))`. -/
theorem typeAOperation_triangle :
    diagonalTorus.typeAOperation TriangleCurve.structureFamily TriangleCurve.start
      [chordElement torusCircle {((0 : Fin 4), 1)}] TriangleCurve.finish = 1 := by
  have ho : diagonalTorus.occupied TriangleCurve.start = ({0} : Finset (Fin 2)) := by
    ext i
    simp only [AnalyticBorderedDiagram.occupied, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl, ha⟩
      fin_cases i
      · rfl
      · exact absurd ((Set.ext_iff.1 (range_vertical 1) _).1 ha) exp_pi_ne_one
    · rintro rfl
      exact ⟨_, rfl, Circle.exp Real.pi, rfl⟩
  refine (typeAOperation_chords (Z := torusCircle) diagonalTorus TriangleCurve.structureFamily _ _
    [{((0 : Fin 4), 1)}] (by simp) fun i hi => ?_).trans TriangleCurve.curveCount_triangle
  obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
  rw [ho]
  show ∃ f : Strand 4, torusCircle.IsSection f ∧
    f.moving = ({((0 : Fin 4), 1)} : Finset (Fin 4 × Fin 4)) ∧
      f.source.image torusCircle.matching =
        AnalyticBorderedDiagram.occupiedAfter torusCircle ({0} : Finset (Fin 2)) []
  exact ⟨strand 0 1, by decide⟩

/-- On the sphere the operations are the algebra: `m₂` reads the coefficient, and there are no
others. -/
theorem sphere_typeAOperation (J : sphereDiagram.StructureFamily)
    (x y : sphereDiagram.Generator) (as : List (MatchedAlgebra noPoints)) :
    sphereDiagram.typeAOperation J x as y =
      if h : as.length = 1 then (as[0]'(by omega)).toStrands noStrand else 0 := by
  classical
  rw [AnalyticBorderedDiagram.typeAOperation, Finset.sum_eq_zero (fun ρ hρ => ?_), add_zero]
  · by_cases h : as.length = 1
    · rw [dif_pos ⟨h, Subsingleton.elim x y⟩, dif_pos h, ← noPoints_coeffAt,
        Subsingleton.elim (sphereDiagram.occupied x) ∅]
    · rw [dif_neg fun h' => h h'.1, dif_neg h]
  · rcases Nat.eq_zero_or_pos as.length with h | h
    · rw [sphere_curveCount, zero_mul]
    · obtain ⟨c, -⟩ := (Finset.mem_filter.1 hρ).2 ⟨0, h⟩
      exact c.1.elim0

/-- **Real example.**  The type A module of the sphere is the ground field. -/
theorem groundModule_isTypeAModule (J : sphereDiagram.StructureFamily)
    (hJ : J ∈ sphereDiagram.admissibleStructures) :
    sphereDiagram.IsTypeAModule J groundModule :=
  ⟨hJ, ⟨fun _ => sphereGenerator, fun _ => (), fun _ => rfl,
      fun x => (sphere_generator_unique x).symm⟩,
    fun _ => Subsingleton.elim _ _, fun as _ _ => (sphere_typeAOperation J _ _ as).symm⟩

/-- **Value.**  The sphere has `δ¹ = 0`. -/
theorem sphere_typeDCoefficient (J : sphereDiagram.StructureFamily)
    (x y : sphereDiagram.Generator) : sphereDiagram.typeDCoefficient J x y = 0 := by
  have h : ∀ ρ : List (Fin (4 * 0) × Fin (4 * 0)), ρ = [] := fun ρ => by
    cases ρ with
    | nil => rfl
    | cons c _ => exact c.1.elim0
  rw [AnalyticBorderedDiagram.typeDCoefficient, finsum_eq_zero_of_forall_eq_zero fun ρ => ?_,
    mul_zero, zero_mul]
  rw [h ρ, sphere_curveCount]
  simp

/-- **Real example.**  The type D structure of the sphere. -/
theorem groundStructure_isTypeDStructure (J : sphereDiagram.StructureFamily)
    (hJ : J ∈ sphereDiagram.admissibleStructures) :
    sphereDiagram.IsTypeDStructure J groundStructure :=
  ⟨hJ, ⟨fun _ => sphereGenerator, fun _ => (), fun _ => rfl,
      fun x => (sphere_generator_unique x).symm⟩,
    fun _ => Subsingleton.elim _ _, fun _ _ => (sphere_typeDCoefficient J _ _).symm⟩

/-- **Non-example.**  The type D structure without generators is not that of the sphere. -/
theorem not_isTypeDStructure_of_isEmpty (J : sphereDiagram.StructureFamily)
    (N : TypeDStructure (borderedDGA noPoints.reverse)) [IsEmpty N.Gen] :
    ¬ sphereDiagram.IsTypeDStructure J N := by
  rintro ⟨-, e, -, -⟩
  exact isEmptyElim (e.symm sphereGenerator)

/-- **Non-example.**  For the zero family, which is no almost complex structure, there is neither
a type A module nor a type D structure. -/
theorem not_isTypeAModule_zero :
    ¬ sphereDiagram.IsTypeAModule (fun _ _ => 0) groundModule ∧
      ¬ sphereDiagram.IsTypeDStructure (fun _ _ => 0) groundStructure :=
  ⟨fun h => not_isAdmissibleStructure_of_zero _ _ sphereDiagram.puncture rfl h.1,
    fun h => not_isAdmissibleStructure_of_zero _ _ sphereDiagram.puncture rfl h.1⟩

/-- **Non-example.**  A module without generators is not that of the sphere. -/
theorem not_isTypeAModule_of_isEmpty (J : sphereDiagram.StructureFamily)
    (M : AInfinityModule (borderedDGA noPoints)) [IsEmpty M.Gen] :
    ¬ sphereDiagram.IsTypeAModule J M := by
  rintro ⟨-, e, -, -⟩
  exact isEmptyElim (e.symm sphereGenerator)

open Manifold in
/-- **Real example.**  The module and the structure of the sphere represent the invariants of the
three-ball. -/
theorem ground_represents_ball :
    IsTypeARepresentative (ClosedBall.orientation 3) BorderedManifoldTest.ballBoundary
        groundModule ∧
      IsTypeDRepresentative (ClosedBall.orientation 3) BorderedManifoldTest.ballBoundary
        groundStructure :=
  ⟨⟨DiagramModels.sphereDiagram, AnalyticDiagramTest.sphereDiagram_represents_ball,
      sphere_isProvinciallyAdmissible,
      fun V h1 h2 _ => ⟨Set.univ, IsGδ.univ, dense_univ, fun J _ =>
        ⟨groundModule, groundModule_isTypeAModule _ ⟨V, h1.mem_nhds h2, J.2⟩,
          AInfinityModule.IsHomotopyEquivalent.refl _⟩⟩⟩,
    ⟨DiagramModels.sphereDiagram, AnalyticDiagramTest.sphereDiagram_represents_ball,
      sphere_isProvinciallyAdmissible,
      fun V h1 h2 _ => ⟨Set.univ, IsGδ.univ, dense_univ, fun J _ =>
        ⟨groundStructure, groundStructure_isTypeDStructure _ ⟨V, h1.mem_nhds h2, J.2⟩,
          TypeDStructure.IsHomotopyEquivalent.refl _⟩⟩⟩⟩

open Manifold in
/-- **Real example.**  Some bordered manifold with boundary the sphere has representatives of both
invariants: the ball. -/
theorem exists_representatives :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
      (_ : ChartedSpace (EuclideanHalfSpace 3) Y) (_ : IsManifold (𝓡∂ 3) ∞ Y)
      (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : noPoints.Surface → Y),
      IsTypeARepresentative o φ groundModule ∧ IsTypeDRepresentative o φ groundStructure :=
  ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, _, _, ground_represents_ball⟩

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y]

/-- **Non-example.**  A manifold which is not compact has no type A representative. -/
theorem not_isTypeARepresentative_of_not_compactSpace (o : Manifold.Orientation (𝓡∂ 3) Y)
    (φ : Z.Surface → Y) (hY : ¬ CompactSpace Y) (M : AInfinityModule (borderedDGA Z)) :
    ¬ IsTypeARepresentative o φ M := fun ⟨_, hH, _⟩ => hY hH.1.compactSpace

/-- **Non-example.**  A manifold which is not compact has no type D representative. -/
theorem not_isTypeDRepresentative_of_not_compactSpace (o : Manifold.Orientation (𝓡∂ 3) Y)
    (φ : Z.Surface → Y) (hY : ¬ CompactSpace Y)
    (N : TypeDStructure (borderedDGA Z.reverse)) :
    ¬ IsTypeDRepresentative o φ N := fun ⟨_, hH, _⟩ => hY hH.1.compactSpace

end BorderedFloer.InvariantsTest

namespace BorderedFloer.InvariantsTest

open scoped Manifold ContDiff
open MatchedAlgebra MatchedAlgebraTest AnalyticDiagramTest
open DiagramModels hiding sphereDiagram
open BorderedFloer.TriangleCurve (start finish structureFamily)
open BorderedFloer.RepresentativeModels
  (simpleModule simpleStructure paddedModule paddedStructure)

local instance {k : ℕ} (Z : PointedMatchedCircle k) (f : Strand (4 * k)) :
    Decidable (Z.IsSection f) :=
  decidable_of_iff _ (MatchedAlgebraTest.isSection_iff Z f).symm

/-- **Real example.**  `CFA` of the diagonal solid torus: two generators in the idempotents of the
two arcs, `m₁ = 0`, and both triangles give `m₂(x, a(ρ)) = y`, with no arrow back. -/
theorem diagonalTorus_isTypeAModule :
    ∃ M : AInfinityModule (borderedDGA torusCircle),
      diagonalTorus.IsTypeAModule structureFamily M ∧ ∃ a b : M.Gen,
        M.idem a = ({0} : Finset (Fin 2)) ∧ M.idem b = ({1} : Finset (Fin 2)) ∧ M.op [] = 0 ∧
          M.op [chordElement torusCircle {((0 : Fin 4), 1)}] a b = 1 ∧
          M.op [chordElement torusCircle {((2 : Fin 4), 3)}] a b = 1 ∧
          M.op [chordElement torusCircle {((0 : Fin 4), 1)}] b a = 0 := by
  classical
  obtain ⟨M, hM⟩ := DiagonalCounts.exists_typeAModule
  refine ⟨M, hM, ?_⟩
  obtain ⟨-, e, hi, hop⟩ := hM
  obtain ⟨h₀, h₁⟩ := DiagonalCounts.occupied_eq
  have hop1 : ∀ c : Fin 4 × Fin 4, (∃ f : Strand 4, torusCircle.IsSection f ∧
      f.moving = ({c} : Finset (Fin 4 × Fin 4)) ∧
      f.source.image torusCircle.matching = ({0} : Finset (Fin 2))) →
      M.op [chordElement torusCircle {c}] (e.symm start) (e.symm finish) =
        diagonalTorus.curveCount structureFamily start finish [{c}] := fun c hc => by
    rw [hop, e.apply_symm_apply, e.apply_symm_apply]
    refine typeAOperation_chords (Z := torusCircle) diagonalTorus _ _ _ [{c}] (by simp)
      fun i hi => ?_
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    simpa [AnalyticBorderedDiagram.occupiedAfter, h₀] using hc
  refine ⟨e.symm start, e.symm finish, by rw [hi, e.apply_symm_apply, h₀],
    by rw [hi, e.apply_symm_apply, h₁], ?_, ?_, ?_, ?_⟩
  · ext a b
    rw [hop, typeAOperation_nil, DiagonalCounts.curveCount_eq, if_neg (by simp)]
    rfl
  · rw [hop1 _ ⟨strand 0 1, by decide⟩, DiagonalCounts.curveCount_eq, if_pos ⟨rfl, rfl, Or.inl rfl⟩]
  · rw [hop1 _ ⟨strand 2 3, by decide⟩, DiagonalCounts.curveCount_eq, if_pos ⟨rfl, rfl, Or.inr rfl⟩]
  · rw [hop, e.apply_symm_apply, e.apply_symm_apply, AnalyticBorderedDiagram.typeAOperation,
      dif_neg fun h => DiagonalCounts.start_ne_finish h.2.symm, zero_add]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    rw [DiagonalCounts.curveCount_eq, if_neg fun h => DiagonalCounts.start_ne_finish h.1.symm,
      zero_mul]

/-- **Value.**  On the diagonal solid torus `δ¹` sends the generator of the horizontal arc to that
of the vertical one with both reversed chords. -/
theorem typeDCoefficient_diagonalTorus :
    (diagonalTorus.typeDCoefficient structureFamily start finish).toStrands
        (⟨![none, none, some 3, none], by decide⟩ : Strand 4) = 1 ∧
      (diagonalTorus.typeDCoefficient structureFamily start finish).toStrands
        (⟨![some 1, none, none, none], by decide⟩ : Strand 4) = 1 ∧
      ∀ x y, diagonalTorus.typeDCoefficient structureFamily x y ≠ 0 → x ≠ y := by
  classical
  have hadd : ∀ (a b : MatchedAlgebra torusCircle.reverse) (f : Strand 4),
      (a + b).toStrands f = a.toStrands f + b.toStrands f := fun _ _ _ => rfl
  refine ⟨?_, ?_, fun x y hne hxy => hne ?_⟩
  · refine (congrArg _ (show (⟨![none, none, some 3, none], by decide⟩ : Strand 4) = strand 2 3 from
      Strand.ext fun i => by fin_cases i <;> rfl)).trans ?_
    rw [DiagonalCounts.typeDCoefficient_eq, if_pos ⟨rfl, rfl⟩]
    refine (BorderedAlgebraTest.mul_idempotent_apply _ _ _).trans ?_
    rw [idempotent_mul_apply, hadd, chordElement_apply, chordElement_apply]
    decide +kernel
  · refine (congrArg _ (show (⟨![some 1, none, none, none], by decide⟩ : Strand 4) = strand 0 1 from
      Strand.ext fun i => by fin_cases i <;> rfl)).trans ?_
    rw [DiagonalCounts.typeDCoefficient_eq, if_pos ⟨rfl, rfl⟩]
    refine (BorderedAlgebraTest.mul_idempotent_apply _ _ _).trans ?_
    rw [idempotent_mul_apply, hadd, chordElement_apply, chordElement_apply]
    decide +kernel
  · rw [DiagonalCounts.typeDCoefficient_eq,
      if_neg fun h => DiagonalCounts.start_ne_finish (h.1.symm.trans (hxy.trans h.2))]

/-- **Real example.**  `CFD` of the diagonal solid torus: each generator in the idempotent of the
arc that it does not occupy, and one arrow, labelled by two chords. -/
theorem diagonalTorus_isTypeDStructure :
    ∃ N : TypeDStructure (borderedDGA torusCircle.reverse),
      diagonalTorus.IsTypeDStructure structureFamily N ∧ ∃ a b : N.Gen,
        N.idem a = ({1} : Finset (Fin 2)) ∧ N.idem b = ({0} : Finset (Fin 2)) ∧
          (N.δ a b).toStrands (⟨![none, none, some 3, none], by decide⟩ : Strand 4) = 1 ∧
          (N.δ a b).toStrands (⟨![some 1, none, none, none], by decide⟩ : Strand 4) = 1 ∧
          N.δ b a = 0 ∧ N.δ a a = 0 := by
  classical
  obtain ⟨N, hN⟩ := DiagonalCounts.exists_typeDStructure
  refine ⟨N, hN, ?_⟩
  obtain ⟨-, e, hi, hδ⟩ := hN
  obtain ⟨h₀, h₁⟩ := DiagonalCounts.occupied_eq
  refine ⟨e.symm start, e.symm finish, by rw [hi, e.apply_symm_apply, h₀]; decide,
    by rw [hi, e.apply_symm_apply, h₁]; decide, ?_, ?_, ?_, ?_⟩ <;>
    rw [hδ] <;> simp only [Equiv.apply_symm_apply]
  · exact typeDCoefficient_diagonalTorus.1
  · exact typeDCoefficient_diagonalTorus.2.1
  · rw [DiagonalCounts.typeDCoefficient_eq,
      if_neg fun h => DiagonalCounts.start_ne_finish h.1.symm]
  · rw [DiagonalCounts.typeDCoefficient_eq, if_neg fun h => DiagonalCounts.start_ne_finish h.2]

/-- **Non-example.**  A module or structure with one generator is not that of the diagonal solid
torus, which has two. -/
theorem diagonalTorus_not_simple (J : diagonalTorus.StructureFamily) (s : Finset (Fin 2)) :
    ¬ diagonalTorus.IsTypeAModule J (simpleModule torusCircle s) ∧
      ¬ diagonalTorus.IsTypeDStructure J (simpleStructure torusCircle s) := by
  constructor <;> rintro ⟨-, e, -, -⟩ <;>
    exact DiagonalCounts.start_ne_finish (e.symm.injective (Subsingleton.elim (α := Unit) _ _))

/-- **Value.**  The type D structures of the diagonal solid torus have two generators and those of
the sphere have one: each generator of the diagram counts once. -/
theorem card_gen_of_isTypeDStructure :
    (∀ J N, diagonalTorus.IsTypeDStructure J N → Nat.card N.Gen = 2) ∧
      ∀ J N, DiagramModels.sphereDiagram.IsTypeDStructure J N → Nat.card N.Gen = 1 := by
  constructor <;> rintro J N ⟨-, e, -, -⟩ <;> rw [Nat.card_congr e]
  · exact Nat.card_eq_two_iff.2 ⟨start, finish, DiagonalCounts.start_ne_finish,
      Set.eq_univ_of_forall DiagonalCounts.generator_eq⟩
  · exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y =>
      (sphere_generator_unique x).trans (sphere_generator_unique y).symm⟩, ⟨sphereGenerator⟩⟩

/-- **Non-example.**  On the two generators and idempotents of the diagonal solid torus there are
a module and a structure which, lacking its arrows, are not its `CFA` and `CFD`. -/
theorem diagonalTorus_not_without_operations :
    (∃ M : AInfinityModule (borderedDGA torusCircle),
        (∃ e : M.Gen ≃ diagonalTorus.Generator, ∀ a, M.idem a = diagonalTorus.occupied (e a)) ∧
          ¬ diagonalTorus.IsTypeAModule structureFamily M) ∧
      ∃ N : TypeDStructure (borderedDGA torusCircle.reverse),
        (∃ e : N.Gen ≃ diagonalTorus.Generator,
            ∀ a, N.idem a = (diagonalTorus.occupied (e a))ᶜ) ∧
          ¬ diagonalTorus.IsTypeDStructure structureFamily N :=
  ⟨FloerTheory.BorderedExamples.exists_not_isTypeAModule DiagonalCounts.start_ne_finish
      (typeAOperation_triangle.trans_ne one_ne_zero),
    FloerTheory.BorderedExamples.exists_not_isTypeDStructure (x := start) (y := finish) fun h =>
      one_ne_zero (typeDCoefficient_diagonalTorus.1.symm.trans (by rw [h]; rfl))⟩

/-- **Real example.**  The standard diagram of the solid torus has a type D structure for every
admissible structure, and for some a type A module with one generator on the second arc. -/
theorem solidTorus_exists_invariants :
    (∀ J, J ∈ solidTorus.admissibleStructures →
        ∃ N : TypeDStructure (borderedDGA torusCircle.reverse), solidTorus.IsTypeDStructure J N) ∧
      ∃ J M, solidTorus.IsTypeAModule J M ∧ Nat.card M.Gen = 1 ∧ ∀ a, M.idem a = {1} :=
  ⟨fun _ hJ => FloerTheory.BorderedExamples.exists_isTypeDStructure hJ,
    FloerTheory.BorderedExamples.exists_isTypeAModule_solidTorus⟩

/-- **Value.**  On the standard diagram of the solid torus the rectangle is one curve, with the
chord from the second point to the third and then that from the first to the second, and `δ¹` of
the generator has the long reversed chord: in the opposite order the product would be zero. -/
theorem typeDCoefficient_rectangle :
    solidTorus.typeDCoefficient RectangleCurve.structureFamily SolidTorusCrossing.gen
          SolidTorusCrossing.gen =
        idempotent torusCircle.reverse ({0} : Finset (Fin 2)) *
          chordElement torusCircle.reverse {((1 : Fin 4), (3 : Fin 4))} *
          idempotent torusCircle.reverse ({0} : Finset (Fin 2)) ∧
      solidTorus.typeDCoefficient RectangleCurve.structureFamily SolidTorusCrossing.gen
          SolidTorusCrossing.gen ≠ 0 :=
  ⟨FloerTheory.BorderedExamples.typeDCoefficient_solidTorus,
    FloerTheory.BorderedExamples.typeDCoefficient_solidTorus_ne_zero⟩

/-- **Value.**  In the opposite order the reversed chords of the rectangle multiply to zero. -/
theorem reversedChordProduct_rectangle_opposite :
    AnalyticBorderedDiagram.reversedChordProduct torusCircle
      [((0 : Fin 4), (1 : Fin 4)), ((1 : Fin 4), (2 : Fin 4))] = 0 :=
  FloerTheory.BorderedExamples.reversed_order_eq_zero

/-- **Real example at positive genus.**  The standard diagram represents the solid torus, with
torus boundary and `k = 1`, and is provincially admissible; for generic structures it has a type A
module, and for every admissible one a type D structure, all with one generator on its arc. -/
theorem solidTorus_represented :
    solidTorus.Represents SolidModel.orientation SolidModel.boundaryMap ∧
      solidTorus.IsProvinciallyAdmissible ∧
      (solidTorus.HoldsForGenericStructure fun J => ∃ M, solidTorus.IsTypeAModule J M) ∧
      ∀ J, J ∈ solidTorus.admissibleStructures → ∃ N, solidTorus.IsTypeDStructure J N ∧
        Nat.card N.Gen = 1 ∧ ∀ a, N.idem a = {0} := by
  refine ⟨SolidModel.solidTorus_represents,
    FloerTheory.BorderedExamples.isProvinciallyAdmissible_solidTorus,
    FloerTheory.BorderedExamples.holdsForGenericStructure_isTypeAModule
      FloerTheory.BorderedExamples.isProvinciallyAdmissible_solidTorus, fun J hJ => ?_⟩
  obtain ⟨N, hN⟩ := FloerTheory.BorderedExamples.exists_isTypeDStructure hJ
  obtain ⟨-, e, hi, -⟩ := id hN
  refine ⟨N, hN, (Nat.card_congr e).trans (Nat.card_eq_one_iff_unique.2
    ⟨inferInstance, ⟨SolidTorusCrossing.gen⟩⟩), fun a => ?_⟩
  rw [hi, FloerTheory.BorderedExamples.generator_eq_gen (e a),
    FloerTheory.BorderedExamples.occupied_gen]
  decide

/-- **Non-example.**  A constant map is no boundary of the compact solid torus, so with it there is
no representative, although `k = 1` and the manifold is compact. -/
theorem not_representative_of_constant (p : SolidModel) :
    (∀ M, ¬ IsTypeARepresentative SolidModel.orientation
        (fun _ : torusCircle.Surface => p) M) ∧
      ∀ N, ¬ IsTypeDRepresentative SolidModel.orientation
        (fun _ : torusCircle.Surface => p) N :=
  FloerTheory.BorderedExamples.not_representative_of_constant p

/-- **Lemma of the source.**  For an admissible structure only finitely many sequences of chords
contribute to a coefficient of `δ¹`. -/
theorem typeDCoefficient_finite {k : ℕ} {Z : PointedMatchedCircle k}
    (H : AnalyticBorderedDiagram Z) (J : H.StructureFamily) (hJ : J ∈ H.admissibleStructures)
    (x y : H.Generator) :
    (Function.support fun l : List (Fin (4 * k) × Fin (4 * k)) =>
      H.curveCount J x y (l.map fun c => {c}) •
        AnalyticBorderedDiagram.reversedChordProduct Z l).Finite :=
  FloerTheory.BorderedExamples.finite_support_typeDCoefficient hJ x y

/-- **Lemma of the source.**  Where the reversed chords of a strongly boundary monotone sequence
have a non-zero product after the idempotent, each chord joins two different pairs. -/
theorem chords_join_different_pairs {k : ℕ} {Z : PointedMatchedCircle k}
    {s : Finset (Fin (2 * k))} {l : List (Fin (4 * k) × Fin (4 * k))}
    (h : IsStronglyBoundaryMonotone Z s (l.map fun c => {c}))
    (hne : idempotent Z.reverse sᶜ * AnalyticBorderedDiagram.reversedChordProduct Z l ≠ 0) :
    ∀ c ∈ l, Z.matching c.1 ≠ Z.matching c.2 :=
  FloerTheory.BorderedExamples.matching_fst_ne_snd h hne

/-- **Lemma of the source.**  The product of two coefficients of `δ¹` is the sum over pairs of
sequences of the two counts, with the reversed chords of the first sequence first. -/
theorem typeDCoefficient_mul {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)
    (J : H.StructureFamily) (hJ : J ∈ H.admissibleStructures) (x w y : H.Generator) :
    H.typeDCoefficient J x w * H.typeDCoefficient J w y =
      idempotent Z.reverse (H.occupied x)ᶜ *
        (∑ᶠ p : List (Fin (4 * k) × Fin (4 * k)) × List (Fin (4 * k) × Fin (4 * k)),
          (H.curveCount J x w (p.1.map fun c => {c}) *
            H.curveCount J w y (p.2.map fun c => {c})) •
              AnalyticBorderedDiagram.reversedChordProduct Z (p.1 ++ p.2)) *
        idempotent Z.reverse (H.occupied y)ᶜ :=
  FloerTheory.BorderedExamples.typeDCoefficient_mul hJ x w y

/-- **Lemma of the source.**  The differential of a coefficient of `δ¹` is the sum over the
sequences with one chord split at a point inside it, the piece at the start of the chord first. -/
theorem differential_typeDCoefficient {k : ℕ} {Z : PointedMatchedCircle k}
    (H : AnalyticBorderedDiagram Z) (J : H.StructureFamily) (hJ : J ∈ H.admissibleStructures)
    (x y : H.Generator) :
    MatchedAlgebra.differential (H.typeDCoefficient J x y) =
      idempotent Z.reverse (H.occupied x)ᶜ *
        (∑ᶠ l : List (Fin (4 * k) × Fin (4 * k)),
          H.curveCount J x y (l.map fun c => {c}) • ∑ i : Fin l.length,
            ∑ m ∈ Finset.univ.filter (fun m => l[(i : ℕ)].1 < m ∧ m < l[(i : ℕ)].2),
              AnalyticBorderedDiagram.reversedChordProduct Z
                (l.take i ++ (l[(i : ℕ)].1, m) :: (m, l[(i : ℕ)].2) :: l.drop (i + 1))) *
        idempotent Z.reverse (H.occupied y)ᶜ :=
  FloerTheory.BorderedExamples.differential_typeDCoefficient hJ x y

/-- **Real example.**  Modules that are only homotopy equivalent to those of the sphere, with an
acyclic pair added, represent the invariants of the ball; they are not `CFA` and `CFD` of the
sphere itself. -/
theorem padded_represents_ball :
    IsTypeARepresentative (Manifold.ClosedBall.orientation 3) BorderedManifoldTest.ballBoundary
        paddedModule ∧
      IsTypeDRepresentative (Manifold.ClosedBall.orientation 3) BorderedManifoldTest.ballBoundary
        paddedStructure ∧
      (∀ J, ¬ DiagramModels.sphereDiagram.IsTypeAModule J paddedModule) ∧
      ∀ J, ¬ DiagramModels.sphereDiagram.IsTypeDStructure J paddedStructure := by
  obtain ⟨⟨H, h₁, h₂, h₃⟩, ⟨H', h₁', h₂', h₃'⟩⟩ := ground_represents_ball
  refine ⟨⟨DiagramModels.sphereDiagram, AnalyticDiagramTest.sphereDiagram_represents_ball,
    sphere_isProvinciallyAdmissible, fun V hV hp _ => ⟨Set.univ, IsGδ.univ, dense_univ,
      fun J _ => ⟨groundModule, groundModule_isTypeAModule _ ⟨V, hV.mem_nhds hp, J.2⟩,
        RepresentativeModels.paddedModule_equivalent⟩⟩⟩,
    ⟨DiagramModels.sphereDiagram, AnalyticDiagramTest.sphereDiagram_represents_ball,
    sphere_isProvinciallyAdmissible, fun V hV hp _ => ⟨Set.univ, IsGδ.univ, dense_univ,
      fun J _ => ⟨groundStructure, groundStructure_isTypeDStructure _ ⟨V, hV.mem_nhds hp, J.2⟩,
        RepresentativeModels.paddedStructure_equivalent⟩⟩⟩, ?_, ?_⟩ <;>
    rintro J ⟨-, e, -, -⟩ <;>
    exact absurd (e.injective ((sphere_generator_unique (e (0 : Fin 3))).trans
      (sphere_generator_unique (e (1 : Fin 3))).symm)) (show (0 : Fin 3) ≠ 1 by decide)

variable {k : ℕ} {Z : PointedMatchedCircle k} {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]

/-- **Non-example.**  The one-generator module at pairs that are not `k` in number represents no
bordered manifold, as up to homotopy equivalence it is the module of no diagram. -/
theorem not_isTypeARepresentative_simple (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y)
    (s : Finset (Fin (2 * k))) (hs : s.card ≠ k) :
    ¬ IsTypeARepresentative o φ (simpleModule Z s) := by
  rintro ⟨H, -, -, hP⟩
  obtain ⟨J, -, M', hM', he⟩ := exists_isAdmissibleStructure H hP
  exact RepresentativeModels.simpleModule_not_homotopyEquivalent hs H hM' he

/-- **Non-example.**  Likewise for type D. -/
theorem not_isTypeDRepresentative_simple (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y)
    (s : Finset (Fin (2 * k))) (hs : s.card ≠ k) :
    ¬ IsTypeDRepresentative o φ (simpleStructure Z s) := by
  rintro ⟨H, -, -, hP⟩
  obtain ⟨J, -, N', hN', he⟩ := exists_isAdmissibleStructure H hP
  exact RepresentativeModels.simpleStructure_not_homotopyEquivalent hs H hN' he

/-- **Value.**  Being a representative depends on the module only up to homotopy equivalence. -/
theorem isTypeARepresentative_of_equivalent (o : Manifold.Orientation (𝓡∂ 3) Y)
    (φ : Z.Surface → Y) {M N : AInfinityModule (borderedDGA Z)} (h : N.IsHomotopyEquivalent M)
    (hM : IsTypeARepresentative o φ M) : IsTypeARepresentative o φ N := by
  obtain ⟨H, h₁, h₂, hP⟩ := hM
  refine ⟨H, h₁, h₂, fun V hV hp hc => ?_⟩
  obtain ⟨G, hG, hd, hGP⟩ := hP V hV hp hc
  exact ⟨G, hG, hd, fun J hJ => (hGP J hJ).imp fun _ h' => ⟨h'.1, h.trans h'.2⟩⟩

/-- **Real example at `k = 1`.**  The standard diagram of the solid torus gives representatives
with one generator, in the idempotents of the two arcs; that one module serves every generic
structure is the invariance theorem, here a hypothesis. -/
theorem solidTorus_representatives :
    (TypeAInvariant SolidModel.orientation SolidModel.boundaryMap →
        ∃ M : AInfinityModule (borderedDGA torusCircle), Nat.card M.Gen = 1 ∧
          (∀ a, M.idem a = {1}) ∧
          IsTypeARepresentative SolidModel.orientation SolidModel.boundaryMap M) ∧
      (TypeDInvariant SolidModel.orientation SolidModel.boundaryMap →
        ∃ N : TypeDStructure (borderedDGA torusCircle.reverse), Nat.card N.Gen = 1 ∧
          (∀ a, N.idem a = {0}) ∧
          IsTypeDRepresentative SolidModel.orientation SolidModel.boundaryMap N) :=
  ⟨FloerTheory.BorderedExamples.exists_isTypeARepresentative_solidTorus,
    FloerTheory.BorderedExamples.exists_isTypeDRepresentative_solidTorus⟩

/-- **Property.**  Being generic is enough: if the invariants of any two diagrams agree for generic
structures, any two representatives are homotopy equivalent. -/
theorem representatives_equivalent (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y) :
    (TypeAInvariant o φ → ∀ M M', IsTypeARepresentative o φ M → IsTypeARepresentative o φ M' →
        M.IsHomotopyEquivalent M') ∧
      (TypeDInvariant o φ → ∀ N N', IsTypeDRepresentative o φ N → IsTypeDRepresentative o φ N' →
        N.IsHomotopyEquivalent N') :=
  ⟨fun h _ _ => isHomotopyEquivalent_of_isTypeARepresentative h,
    fun h _ _ => isHomotopyEquivalent_of_isTypeDRepresentative h⟩

/-- **Value.**  Likewise being a type D representative depends on the structure only up to homotopy
equivalence. -/
theorem isTypeDRepresentative_of_equivalent (o : Manifold.Orientation (𝓡∂ 3) Y)
    (φ : Z.Surface → Y) {N N' : TypeDStructure (borderedDGA Z.reverse)}
    (h : N'.IsHomotopyEquivalent N) (hN : IsTypeDRepresentative o φ N) :
    IsTypeDRepresentative o φ N' := by
  obtain ⟨H, h₁, h₂, hP⟩ := hN
  refine ⟨H, h₁, h₂, fun V hV hp hc => ?_⟩
  obtain ⟨G, hG, hd, hGP⟩ := hP V hV hp hc
  exact ⟨G, hG, hd, fun J hJ => (hGP J hJ).imp fun _ h' => ⟨h'.1, h.trans h'.2⟩⟩

end BorderedFloer.InvariantsTest
