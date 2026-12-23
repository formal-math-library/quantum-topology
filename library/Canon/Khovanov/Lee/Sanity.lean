/-
Tests for Lee's complex and Lee homology.
-/
import Canon.Khovanov.Lee
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Lee.PlanarCube
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.CubeGauge
import Canon.Lemmas.Lee.HomologicalGrading
import Canon.Lemmas.Homology.PiecesTotal
import Canon.Lemmas.Lee.Positive
import Canon.Lemmas.Lee.Conjugation
import Canon.Lemmas.Lee.TrackedInvariance
import Canon.Lemmas.Diagram.PlaneCodeChain

/-!
# Tests for Lee homology

* the structure constants of `m′` and `Δ′` (the table (3) of Rasmussen), their relation with the
  constants of Khovanov's `m` and `Δ`, the laws of a commutative Frobenius algebra, and the values
  on Lee's basis `a = v₋ + v₊`, `b = v₋ - v₊`;
* entries of the matrix of `d′` on the two diagrams of the unknot with one crossing (a merge and a
  split) and the signs on the Hopf link;
* the differential: its values on generators and on Lee's basis, `d′ ∘ d′ = 0` for planar codes,
  the homological degree and the filtration by the degree, and the Khovanov differential as the
  part of `d′` that preserves the degree;
* the homology: the classes that vanish are those of the boundaries, the grading by the
  homological degree (a class vanishes when its parts in all degrees do), the dimensions for
  unlinks, the Hopf link, the Whitehead link, the trefoils and the figure-eight knot, Lee's theorem
  for all planar codes, an explicit nonzero class and a chain that is not a cycle;
* the homological grading: a class has degree `i` when it is the class of a cycle that is a
  combination of generators with `|v| - n₋ = i`; the parts in the degrees form a direct sum
  decomposition of the homology, and each of them is the space of the cycles of its degree modulo
  the boundaries of the chains of the degree below; they vanish below `-n₋` and above `n₊`; for
  the diagrams without crossings and for the two diagrams `kink` and `kinkNeg` of the unknot the
  homology lies in the degree `0` (on `kinkNeg` its generators have `|v| = 1`, which is where the
  shift by `n₋` shows); for the Hopf link the homology does not vanish in the degrees `0` and `2`
  when the two crossings are positive, and in the degrees `-2` and `0` when they are negative;
* after Lee's canonical generators: for a planar diagram with an orientation, a cycle on the
  oriented resolution whose class is not zero and has the homological degree `0`; for a planar
  diagram with one component, a knot diagram, the homology lies in the degree `0`, where its
  dimension is `2`, and vanishes in the other degrees;
* the differential `d′` is not the Khovanov differential, and the choice of the signs of the edges
  of the cube is harmless: any other signs with anticommuting squares give an isomorphic complex.
* Lee's canonical generators in her basis `a`, `b`: the chains that carry `a` or `b` on every
  circle of a smoothing, with different vectors on the two circles at every crossing, are cycles;
  their classes form a basis of the homology of a planar diagram, `2 ^ n` in number; every
  orientation has one on its oriented resolution, in the homological degree `0`; for a knot the
  two of them, exchanged by the exchange of `a` and `b`, form a basis; and a Reidemeister move of
  plane diagrams gives an isomorphism that carries the classes of the canonical generators to
  nonzero multiples of the classes of canonical generators (after Proposition 2.3 of Rasmussen).

In the codes `kink` and `kinkNeg` of the unknot the two arcs of a smoothing of the crossing pass
through the darts `(0, 0)` and `(0, 2)`.  The state `0` of `kink` has two circles and its state
`1` has one, so that its differential is the multiplication `m′`; for `kinkNeg` it is the other
way round, and the differential is the comultiplication `Δ′`.
-/

namespace KhovanovB

namespace LeeSanity

open Diagram Diagram.Example

/-! ### The structure constants -/

/-- Value. `m′(v₊ ⊗ v₊) = v₊`. -/
theorem leeMulCoeff_plus_plus :
    leeMulCoeff false false false = 1 ∧ leeMulCoeff false false true = 0 := by
  decide

/-- Value. `m′(v₋ ⊗ v₋) = v₊`: the product that vanishes for Khovanov's algebra. -/
theorem leeMulCoeff_minus_minus :
    leeMulCoeff true true false = 1 ∧ leeMulCoeff true true true = 0 := by
  decide

/-- Value. `m′(v₊ ⊗ v₋) = v₋`. -/
theorem leeMulCoeff_plus_minus :
    leeMulCoeff false true true = 1 ∧ leeMulCoeff false true false = 0 := by
  decide

/-- Value. `m′(v₋ ⊗ v₊) = v₋`. -/
theorem leeMulCoeff_minus_plus :
    leeMulCoeff true false true = 1 ∧ leeMulCoeff true false false = 0 := by
  decide

/-- Value. `Δ′(v₊) = v₊ ⊗ v₋ + v₋ ⊗ v₊`. -/
theorem leeComulCoeff_plus :
    leeComulCoeff false false true = 1 ∧ leeComulCoeff false true false = 1 ∧
      leeComulCoeff false false false = 0 ∧ leeComulCoeff false true true = 0 := by
  decide

/-- Value. `Δ′(v₋) = v₋ ⊗ v₋ + v₊ ⊗ v₊`: the second term is absent for Khovanov's algebra. -/
theorem leeComulCoeff_minus :
    leeComulCoeff true true true = 1 ∧ leeComulCoeff true false false = 1 ∧
      leeComulCoeff true false true = 0 ∧ leeComulCoeff true true false = 0 := by
  decide

/-- Lee's multiplication is Khovanov's multiplication plus the term `v₋ ⊗ v₋ ↦ v₊`. -/
theorem leeMulCoeff_eq_mulCoeff_add :
    ∀ a b c, leeMulCoeff a b c =
      mulCoeff a b c + if a = true ∧ b = true ∧ c = false then 1 else 0 := by
  decide

/-- Lee's comultiplication is Khovanov's comultiplication plus the term `v₋ ↦ v₊ ⊗ v₊`. -/
theorem leeComulCoeff_eq_comulCoeff_add :
    ∀ a b c, leeComulCoeff a b c =
      comulCoeff a b c + if a = true ∧ b = false ∧ c = false then 1 else 0 := by
  decide

/-- The grading `p` of the basis of `V`: `p(v₊) = 1` and `p(v₋) = -1`. -/
def labelDegree (a : Bool) : ℤ :=
  if a then -1 else 1

/-- Every term of `m′` lowers the grading `p` by one, as Khovanov's `m` does, or raises it by
three. -/
theorem leeMulCoeff_degree :
    ∀ a b c, leeMulCoeff a b c ≠ 0 →
      labelDegree c = labelDegree a + labelDegree b - 1 ∨
        labelDegree c = labelDegree a + labelDegree b + 3 := by
  decide

/-- Every term of `Δ′` lowers the grading `p` by one, as Khovanov's `Δ` does, or raises it by
three. -/
theorem leeComulCoeff_degree :
    ∀ a b c, leeComulCoeff a b c ≠ 0 →
      labelDegree b + labelDegree c = labelDegree a - 1 ∨
        labelDegree b + labelDegree c = labelDegree a + 3 := by
  decide

/-- `v₊` is the unit of `m′`. -/
theorem leeMulCoeff_unit : ∀ b c, leeMulCoeff false b c = if c = b then 1 else 0 := by
  decide

/-- `m′` is commutative. -/
theorem leeMulCoeff_comm : ∀ a b c, leeMulCoeff a b c = leeMulCoeff b a c := by
  decide

/-- `m′` is associative. -/
theorem leeMulCoeff_assoc :
    ∀ a b c d, ∑ e, leeMulCoeff a b e * leeMulCoeff e c d =
      ∑ e, leeMulCoeff b c e * leeMulCoeff a e d := by
  decide

/-- `Δ′` is cocommutative. -/
theorem leeComulCoeff_cocomm : ∀ a b c, leeComulCoeff a b c = leeComulCoeff a c b := by
  decide

/-- `Δ′` is coassociative. -/
theorem leeComulCoeff_coassoc :
    ∀ a b c d, ∑ e, leeComulCoeff a e d * leeComulCoeff e b c =
      ∑ e, leeComulCoeff a b e * leeComulCoeff e c d := by
  decide

/-- The counit `ε(v₋) = 1`, `ε(v₊) = 0` of Khovanov's algebra is a counit of `Δ′`. -/
theorem leeComulCoeff_counit :
    ∀ a b, ∑ c, leeComulCoeff a b c * (if c = true then 1 else 0) = if a = b then 1 else 0 := by
  decide

/-- The Frobenius law `Δ′ ∘ m′ = (m′ ⊗ 1) ∘ (1 ⊗ Δ′)`. -/
theorem leeFrobenius :
    ∀ a b c d, ∑ e, leeMulCoeff a b e * leeComulCoeff e c d =
      ∑ e, leeComulCoeff b e d * leeMulCoeff a e c := by
  decide

/-- The product `m′(u ⊗ v)` of two vectors of `V` given by their coordinates on `v₊`, `v₋`. -/
def mulVec (u v : Bool → ℤ) : Bool → ℤ :=
  fun c => ∑ a, ∑ b, u a * v b * leeMulCoeff a b c

/-- The coordinates of `Δ′(u)` on the basis `v± ⊗ v±` of `V ⊗ V`. -/
def comulVec (u : Bool → ℤ) : Bool → Bool → ℤ :=
  fun b c => ∑ a, u a * leeComulCoeff a b c

/-- Lee's vector `a = v₋ + v₊`. -/
def vecA : Bool → ℤ :=
  fun _ => 1

/-- Lee's vector `b = v₋ - v₊`. -/
def vecB : Bool → ℤ :=
  fun t => if t then 1 else -1

/-- Value. `m′(a ⊗ a) = 2a`. -/
theorem mulVec_a_a : mulVec vecA vecA = fun c => 2 * vecA c := by
  decide

/-- Value. `m′(a ⊗ b) = m′(b ⊗ a) = 0`. -/
theorem mulVec_a_b : mulVec vecA vecB = (fun _ => 0) ∧ mulVec vecB vecA = fun _ => 0 := by
  decide

/-- Value. `m′(b ⊗ b) = -2b`. -/
theorem mulVec_b_b : mulVec vecB vecB = fun c => -2 * vecB c := by
  decide

/-- Value. `Δ′(a) = a ⊗ a`. -/
theorem comulVec_a : comulVec vecA = fun b c => vecA b * vecA c := by
  decide

/-- Value. `Δ′(b) = b ⊗ b`. -/
theorem comulVec_b : comulVec vecB = fun b c => vecB b * vecB c := by
  decide

/-- Value. `a - b = 2v₊` is twice the unit: `m′((a - b) ⊗ a) = 2a` and
`m′((a - b) ⊗ b) = 2b`. -/
theorem mulVec_unit :
    mulVec (fun c => vecA c - vecB c) vecA = (fun c => 2 * vecA c) ∧
      mulVec (fun c => vecA c - vecB c) vecB = fun c => 2 * vecB c := by
  decide

/-- Value. The counit `ε(v₋) = 1`, `ε(v₊) = 0` takes the value `1` on `a` and on `b`:
`(ε ⊗ 1)(Δ′(a)) = a` and `(ε ⊗ 1)(Δ′(b)) = b`, where `Δ′(a) = a ⊗ a` and `Δ′(b) = b ⊗ b`. -/
theorem comulVec_counit :
    (fun c => ∑ b, (if b = true then 1 else 0) * comulVec vecA b c) = vecA ∧
      (fun c => ∑ b, (if b = true then 1 else 0) * comulVec vecB b c) = vecB := by
  decide

/-- `Δ′(v₋)` is not homogeneous for the grading `p`: its two terms `v₋ ⊗ v₋` and `v₊ ⊗ v₊` have
the gradings `-2` and `2`. -/
theorem leeComulCoeff_minus_not_homogeneous :
    leeComulCoeff true true true ≠ 0 ∧ leeComulCoeff true false false ≠ 0 ∧
      labelDegree true + labelDegree true ≠ labelDegree false + labelDegree false := by
  decide

/-! ### Entries of the matrix of the differential -/

/-- Value on `kink`, whose edge is a merge: `v₊ ⊗ v₊ ↦ v₊`. -/
theorem leeIncidence_kink_plus_plus :
    leeIncidence kink ⟨fun _ => false, fun _ => false⟩ ⟨fun _ => true, fun _ => false⟩ = 1 ∧
      leeIncidence kink ⟨fun _ => false, fun _ => false⟩ ⟨fun _ => true, fun _ => true⟩ = 0 := by
  decide

/-- Value on `kink`: `v₋ ⊗ v₋ ↦ v₊`, the term of Lee's differential that Khovanov's does not
have. -/
theorem leeIncidence_kink_minus_minus :
    leeIncidence kink ⟨fun _ => false, fun _ => true⟩ ⟨fun _ => true, fun _ => false⟩ = 1 ∧
      leeIncidence kink ⟨fun _ => false, fun _ => true⟩ ⟨fun _ => true, fun _ => true⟩ = 0 := by
  decide

/-- Value on `kink`: `v₋ ⊗ v₊ ↦ v₋`, with `v₋` on the circle through the dart `(0, 0)`. -/
theorem leeIncidence_kink_minus_plus :
    leeIncidence kink
        ⟨fun _ => false, fun C => C == kink.dartCircle (fun _ => false) ((0 : Fin 1), (0 : ZMod 4))⟩
        ⟨fun _ => true, fun _ => true⟩ = 1 ∧
      leeIncidence kink
        ⟨fun _ => false, fun C => C == kink.dartCircle (fun _ => false) ((0 : Fin 1), (0 : ZMod 4))⟩
        ⟨fun _ => true, fun _ => false⟩ = 0 := by
  decide

/-- Value on `kink`: `v₊ ⊗ v₋ ↦ v₋`, with `v₋` on the circle through the dart `(0, 2)`. -/
theorem leeIncidence_kink_plus_minus :
    leeIncidence kink
        ⟨fun _ => false, fun C => C == kink.dartCircle (fun _ => false) ((0 : Fin 1), (2 : ZMod 4))⟩
        ⟨fun _ => true, fun _ => true⟩ = 1 ∧
      leeIncidence kink
        ⟨fun _ => false, fun C => C == kink.dartCircle (fun _ => false) ((0 : Fin 1), (2 : ZMod 4))⟩
        ⟨fun _ => true, fun _ => false⟩ = 0 := by
  decide

/-- Value on `kinkNeg`, whose edge is a split: `v₊ ↦ v₊ ⊗ v₋ + v₋ ⊗ v₊`. -/
theorem leeIncidence_kinkNeg_plus :
    leeIncidence kinkNeg ⟨fun _ => false, fun _ => false⟩
        ⟨fun _ => true,
          fun C => C == kinkNeg.dartCircle (fun _ => true) ((0 : Fin 1), (0 : ZMod 4))⟩ = 1 ∧
      leeIncidence kinkNeg ⟨fun _ => false, fun _ => false⟩
        ⟨fun _ => true,
          fun C => C == kinkNeg.dartCircle (fun _ => true) ((0 : Fin 1), (2 : ZMod 4))⟩ = 1 ∧
      leeIncidence kinkNeg ⟨fun _ => false, fun _ => false⟩ ⟨fun _ => true, fun _ => false⟩ = 0 ∧
      leeIncidence kinkNeg ⟨fun _ => false, fun _ => false⟩ ⟨fun _ => true, fun _ => true⟩ = 0 := by
  decide

/-- Value on `kinkNeg`: `v₋ ↦ v₋ ⊗ v₋ + v₊ ⊗ v₊`. -/
theorem leeIncidence_kinkNeg_minus :
    leeIncidence kinkNeg ⟨fun _ => false, fun _ => true⟩ ⟨fun _ => true, fun _ => true⟩ = 1 ∧
      leeIncidence kinkNeg ⟨fun _ => false, fun _ => true⟩ ⟨fun _ => true, fun _ => false⟩ = 1 ∧
      leeIncidence kinkNeg ⟨fun _ => false, fun _ => true⟩
        ⟨fun _ => true,
          fun C => C == kinkNeg.dartCircle (fun _ => true) ((0 : Fin 1), (0 : ZMod 4))⟩ = 0 := by
  decide

/-- The differential of `v₋` on `kinkNeg` is not homogeneous: `v₋` has the degree `-1`, and the
two generators `v₋ ⊗ v₋` and `v₊ ⊗ v₊` of its differential have the degrees `-1` and `3`. -/
theorem qDegree_kinkNeg_minus :
    (⟨fun _ => false, fun _ => true⟩ : EnhancedState kinkNeg).qDegree = -1 ∧
      (⟨fun _ => true, fun _ => true⟩ : EnhancedState kinkNeg).qDegree = -1 ∧
      (⟨fun _ => true, fun _ => false⟩ : EnhancedState kinkNeg).qDegree = 3 := by
  decide

/-- No entry against the direction of the cube, and none between generators of one state. -/
theorem leeIncidence_kink_backwards :
    leeIncidence kink ⟨fun _ => true, fun _ => false⟩ ⟨fun _ => false, fun _ => true⟩ = 0 ∧
      leeIncidence kink ⟨fun _ => false, fun _ => false⟩ ⟨fun _ => false, fun _ => false⟩ = 0 := by
  decide

/-- Lee's matrix is not Khovanov's: the entry of `v₋ ⊗ v₋ ↦ v₊` on `kink` vanishes in the
Khovanov differential. -/
theorem incidence_kink_minus_minus :
    incidence kink ⟨fun _ => false, fun _ => true⟩ ⟨fun _ => true, fun _ => false⟩ = 0 ∧
      leeIncidence kink ⟨fun _ => false, fun _ => true⟩ ⟨fun _ => true, fun _ => false⟩ = 1 := by
  decide

/-- The degree is not preserved: along `v₋ ⊗ v₋ ↦ v₊` on `kink` it goes from `-2` to `2`. -/
theorem qDegree_kink_minus_minus :
    (⟨fun _ => false, fun _ => true⟩ : EnhancedState kink).qDegree = -2 ∧
      (⟨fun _ => true, fun _ => false⟩ : EnhancedState kink).qDegree = 2 := by
  decide

/-- The signs on the Hopf link, first crossing: the edge from the state `00` to the state `10` is
a merge with the sign `+`. -/
theorem leeIncidence_hopf_first :
    leeIncidence hopf ⟨![false, false], fun _ => false⟩ ⟨![true, false], fun _ => false⟩ = 1 := by
  decide +kernel

/-- The signs on the Hopf link, second crossing from the state `00`: a merge with the sign `+`. -/
theorem leeIncidence_hopf_second :
    leeIncidence hopf ⟨![false, false], fun _ => false⟩ ⟨![false, true], fun _ => false⟩ = 1 := by
  decide +kernel

/-- The signs on the Hopf link: the edge from the state `01` to the state `11` changes the first
crossing and has the sign `+`.  It is a split, and `v₋ ↦ v₋ ⊗ v₋ + v₊ ⊗ v₊`. -/
theorem leeIncidence_hopf_third :
    leeIncidence hopf ⟨![false, true], fun _ => true⟩ ⟨![true, true], fun _ => true⟩ = 1 ∧
      leeIncidence hopf ⟨![false, true], fun _ => true⟩ ⟨![true, true], fun _ => false⟩ = 1 := by
  decide +kernel

/-- The signs on the Hopf link: the edge from the state `10` to the state `11` changes the second
crossing after a first crossing with the smoothing `1`, and has the sign `-`. -/
theorem leeIncidence_hopf_fourth :
    leeIncidence hopf ⟨![true, false], fun _ => true⟩ ⟨![true, true], fun _ => true⟩ = -1 ∧
      leeIncidence hopf ⟨![true, false], fun _ => true⟩ ⟨![true, true], fun _ => false⟩ = -1 := by
  decide +kernel

/-- The square of the matrix vanishes on the Hopf link, entry by entry. -/
theorem leeIncidence_hopf_sq :
    ∀ x z : EnhancedState hopf, ∑ y, leeIncidence hopf x y * leeIncidence hopf y z = 0 := by
  decide +kernel

/-! ### The differential -/

/-- The differential in coordinates: the coefficient of `y` in `d′ v` is the sum of the
coefficients of `v` times the entries of the matrix. -/
theorem leeDifferential_apply (D : PD) (v : EnhancedState D → ℚ) (y : EnhancedState D) :
    leeDifferential D v y = ∑ x, v x * (leeIncidence D x y : ℚ) :=
  rfl

/-- The coefficient of the generator `y` in the differential of the generator `x` is the entry of
the matrix at `x`, `y`. -/
theorem leeDifferential_single (D : PD) (x y : EnhancedState D) :
    leeDifferential D (Pi.single x 1) y = (leeIncidence D x y : ℚ) := by
  rw [leeDifferential_apply, Finset.sum_eq_single x]
  · simp
  · intro z _ hz
    simp [hz]
  · simp

/-- Value, with its sign. On the Hopf link, `d′` of the generator of the state `10` whose circle
is labelled `v₋` has the coefficient `-1` at the generator of the state `11` with both circles
labelled `v₋`: the edge from `10` to `11` changes the second crossing after a first crossing
with the smoothing `1`, and carries the sign `-`. -/
theorem leeDifferential_hopf_fourth :
    leeDifferential hopf (Pi.single ⟨![true, false], fun _ => true⟩ 1)
      ⟨![true, true], fun _ => true⟩ = -1 := by
  rw [leeDifferential_single, leeIncidence_hopf_fourth.1]
  norm_num

/-- An enhanced state is determined by its state and its labels. -/
theorem eq_mk {D : PD} {y : EnhancedState D} {s : D.State} (ℓ : ∀ t : D.State, D.Circle t → Bool)
    (hs : y.state = s) (hl : ∀ C, y.label C = ℓ y.state C) : y = ⟨s, ℓ s⟩ := by
  obtain ⟨t, l⟩ := y
  subst hs
  exact congrArg _ (funext hl)

/-- Value. On `kink`, `d′(v₊ ⊗ v₊) = v₊`. -/
theorem leeDifferential_kink_plus_plus :
    leeDifferential kink (Pi.single ⟨fun _ => false, fun _ => false⟩ 1) =
      Pi.single ⟨fun _ => true, fun _ => false⟩ 1 := by
  funext y
  rw [leeDifferential_single]
  by_cases hy : y = ⟨fun _ => true, fun _ => false⟩
  · subst hy
    rw [Pi.single_eq_same, leeIncidence_kink_plus_plus.1]
    norm_num
  · rw [Pi.single_eq_of_ne hy]
    have h0 : leeIncidence kink ⟨fun _ => false, fun _ => false⟩ y = 0 := by
      by_contra hne
      have := (by decide : ∀ y, leeIncidence kink ⟨fun _ => false, fun _ => false⟩ y ≠ 0 →
        y.state = (fun _ => true) ∧ ∀ C, y.label C = false) y hne
      exact hy (eq_mk (fun _ _ => false) this.1 this.2)
    rw [h0]
    norm_num

/-- Value. On `kink`, `d′(v₋ ⊗ v₋) = v₊`. -/
theorem leeDifferential_kink_minus_minus :
    leeDifferential kink (Pi.single ⟨fun _ => false, fun _ => true⟩ 1) =
      Pi.single ⟨fun _ => true, fun _ => false⟩ 1 := by
  funext y
  rw [leeDifferential_single]
  by_cases hy : y = ⟨fun _ => true, fun _ => false⟩
  · subst hy
    rw [Pi.single_eq_same, leeIncidence_kink_minus_minus.1]
    norm_num
  · rw [Pi.single_eq_of_ne hy]
    have h0 : leeIncidence kink ⟨fun _ => false, fun _ => true⟩ y = 0 := by
      by_contra hne
      have := (by decide : ∀ y, leeIncidence kink ⟨fun _ => false, fun _ => true⟩ y ≠ 0 →
        y.state = (fun _ => true) ∧ ∀ C, y.label C = false) y hne
      exact hy (eq_mk (fun _ _ => false) this.1 this.2)
    rw [h0]
    norm_num

/-- Value. On `kink`, `d′(v₋ ⊗ v₊) = v₋`, with `v₋` on the circle through the dart `(0, 0)`. -/
theorem leeDifferential_kink_minus_plus :
    leeDifferential kink (Pi.single ⟨fun _ => false,
        fun C => C == kink.dartCircle (fun _ => false) ((0 : Fin 1), (0 : ZMod 4))⟩ 1) =
      Pi.single ⟨fun _ => true, fun _ => true⟩ 1 := by
  funext y
  rw [leeDifferential_single]
  by_cases hy : y = ⟨fun _ => true, fun _ => true⟩
  · subst hy
    rw [Pi.single_eq_same, leeIncidence_kink_minus_plus.1]
    norm_num
  · rw [Pi.single_eq_of_ne hy]
    have h0 : leeIncidence kink ⟨fun _ => false,
        fun C => C == kink.dartCircle (fun _ => false) ((0 : Fin 1), (0 : ZMod 4))⟩ y = 0 := by
      by_contra hne
      have := (by decide : ∀ y, leeIncidence kink ⟨fun _ => false,
        fun C => C == kink.dartCircle (fun _ => false) ((0 : Fin 1), (0 : ZMod 4))⟩ y ≠ 0 →
        y.state = (fun _ => true) ∧ ∀ C, y.label C = true) y hne
      exact hy (eq_mk (fun _ _ => true) this.1 this.2)
    rw [h0]
    norm_num

/-- Value. On `kink`, `d′(v₊ ⊗ v₋) = v₋`, with `v₋` on the circle through the dart `(0, 2)`. -/
theorem leeDifferential_kink_plus_minus :
    leeDifferential kink (Pi.single ⟨fun _ => false,
        fun C => C == kink.dartCircle (fun _ => false) ((0 : Fin 1), (2 : ZMod 4))⟩ 1) =
      Pi.single ⟨fun _ => true, fun _ => true⟩ 1 := by
  funext y
  rw [leeDifferential_single]
  by_cases hy : y = ⟨fun _ => true, fun _ => true⟩
  · subst hy
    rw [Pi.single_eq_same, leeIncidence_kink_plus_minus.1]
    norm_num
  · rw [Pi.single_eq_of_ne hy]
    have h0 : leeIncidence kink ⟨fun _ => false,
        fun C => C == kink.dartCircle (fun _ => false) ((0 : Fin 1), (2 : ZMod 4))⟩ y = 0 := by
      by_contra hne
      have := (by decide : ∀ y, leeIncidence kink ⟨fun _ => false,
        fun C => C == kink.dartCircle (fun _ => false) ((0 : Fin 1), (2 : ZMod 4))⟩ y ≠ 0 →
        y.state = (fun _ => true) ∧ ∀ C, y.label C = true) y hne
      exact hy (eq_mk (fun _ _ => true) this.1 this.2)
    rw [h0]
    norm_num

/-- Value. On `kinkNeg`, `d′(v₊) = v₋ ⊗ v₊ + v₊ ⊗ v₋`: the sum of the two generators of the
state `1` with one label `v₋`. -/
theorem leeDifferential_kinkNeg_plus :
    leeDifferential kinkNeg (Pi.single ⟨fun _ => false, fun _ => false⟩ 1) =
      Pi.single ⟨fun _ => true,
          fun C => C == kinkNeg.dartCircle (fun _ => true) ((0 : Fin 1), (0 : ZMod 4))⟩ 1 +
        Pi.single ⟨fun _ => true,
          fun C => C == kinkNeg.dartCircle (fun _ => true) ((0 : Fin 1), (2 : ZMod 4))⟩ 1 := by
  have hne : (⟨fun _ => true,
      fun C => C == kinkNeg.dartCircle (fun _ => true) ((0 : Fin 1), (0 : ZMod 4))⟩ :
        EnhancedState kinkNeg) ≠ ⟨fun _ => true,
      fun C => C == kinkNeg.dartCircle (fun _ => true) ((0 : Fin 1), (2 : ZMod 4))⟩ := by
    intro h
    have := congrArg (fun z : EnhancedState kinkNeg =>
      z.label (kinkNeg.dartCircle z.state ((0 : Fin 1), (0 : ZMod 4)))) h
    revert this
    decide
  funext y
  rw [leeDifferential_single, Pi.add_apply]
  by_cases hy : y = ⟨fun _ => true,
      fun C => C == kinkNeg.dartCircle (fun _ => true) ((0 : Fin 1), (0 : ZMod 4))⟩
  · subst hy
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, leeIncidence_kinkNeg_plus.1]
    norm_num
  · by_cases hy' : y = ⟨fun _ => true,
        fun C => C == kinkNeg.dartCircle (fun _ => true) ((0 : Fin 1), (2 : ZMod 4))⟩
    · subst hy'
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne.symm, leeIncidence_kinkNeg_plus.2.1]
      norm_num
    · rw [Pi.single_eq_of_ne hy, Pi.single_eq_of_ne hy']
      have h0 : leeIncidence kinkNeg ⟨fun _ => false, fun _ => false⟩ y = 0 := by
        by_contra hne'
        rcases (by decide : ∀ y, leeIncidence kinkNeg ⟨fun _ => false, fun _ => false⟩ y ≠ 0 →
          (y.state = (fun _ => true) ∧ ∀ C, y.label C =
            (C == kinkNeg.dartCircle y.state ((0 : Fin 1), (0 : ZMod 4)))) ∨
          (y.state = (fun _ => true) ∧ ∀ C, y.label C =
            (C == kinkNeg.dartCircle y.state ((0 : Fin 1), (2 : ZMod 4))))) y hne' with h | h
        · exact hy (eq_mk (fun t C => C == kinkNeg.dartCircle t ((0 : Fin 1), (0 : ZMod 4)))
            h.1 h.2)
        · exact hy' (eq_mk (fun t C => C == kinkNeg.dartCircle t ((0 : Fin 1), (2 : ZMod 4)))
            h.1 h.2)
      rw [h0]
      norm_num

/-- Value. On `kinkNeg`, `d′(v₋) = v₋ ⊗ v₋ + v₊ ⊗ v₊`. -/
theorem leeDifferential_kinkNeg_minus :
    leeDifferential kinkNeg (Pi.single ⟨fun _ => false, fun _ => true⟩ 1) =
      Pi.single ⟨fun _ => true, fun _ => true⟩ 1 + Pi.single ⟨fun _ => true, fun _ => false⟩ 1 := by
  have hne : (⟨fun _ => true, fun _ => true⟩ : EnhancedState kinkNeg) ≠
      ⟨fun _ => true, fun _ => false⟩ := by
    intro h
    have := congrArg (fun z : EnhancedState kinkNeg =>
      z.label (kinkNeg.dartCircle z.state ((0 : Fin 1), (0 : ZMod 4)))) h
    revert this
    decide
  funext y
  rw [leeDifferential_single, Pi.add_apply]
  by_cases hy : y = ⟨fun _ => true, fun _ => true⟩
  · subst hy
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, leeIncidence_kinkNeg_minus.1]
    norm_num
  · by_cases hy' : y = ⟨fun _ => true, fun _ => false⟩
    · subst hy'
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne.symm, leeIncidence_kinkNeg_minus.2.1]
      norm_num
    · rw [Pi.single_eq_of_ne hy, Pi.single_eq_of_ne hy']
      have h0 : leeIncidence kinkNeg ⟨fun _ => false, fun _ => true⟩ y = 0 := by
        by_contra hne'
        rcases (by decide : ∀ y, leeIncidence kinkNeg ⟨fun _ => false, fun _ => true⟩ y ≠ 0 →
          (y.state = (fun _ => true) ∧ ∀ C, y.label C = true) ∨
          (y.state = (fun _ => true) ∧ ∀ C, y.label C = false)) y hne' with h | h
        · exact hy (eq_mk (fun _ _ => true) h.1 h.2)
        · exact hy' (eq_mk (fun _ _ => false) h.1 h.2)
      rw [h0]
      norm_num

/-- Value. Lee's basis on `kink`: with `a = v₋ + v₊` on both circles of the state `0`,
`d′(a ⊗ a) = 2a`. -/
theorem leeDifferential_kink_a_a :
    leeDifferential kink
        (Pi.single ⟨fun _ => false, fun _ => true⟩ 1 +
          Pi.single ⟨fun _ => false,
            fun C => C == kink.dartCircle (fun _ => false) ((0 : Fin 1), (0 : ZMod 4))⟩ 1 +
          Pi.single ⟨fun _ => false,
            fun C => C == kink.dartCircle (fun _ => false) ((0 : Fin 1), (2 : ZMod 4))⟩ 1 +
          Pi.single ⟨fun _ => false, fun _ => false⟩ 1) =
      (2 : ℚ) • (Pi.single ⟨fun _ => true, fun _ => true⟩ 1 +
        Pi.single ⟨fun _ => true, fun _ => false⟩ 1) := by
  rw [map_add, map_add, map_add, leeDifferential_kink_minus_minus,
    leeDifferential_kink_minus_plus, leeDifferential_kink_plus_minus,
    leeDifferential_kink_plus_plus]
  module

/-- Value. Lee's basis on `kink`: with `a = v₋ + v₊` on the circle through the dart `(0, 0)` and
`b = v₋ - v₊` on the circle through the dart `(0, 2)`, `d′(a ⊗ b) = 0`. -/
theorem leeDifferential_kink_a_b :
    leeDifferential kink
        (Pi.single ⟨fun _ => false, fun _ => true⟩ 1 -
          Pi.single ⟨fun _ => false,
            fun C => C == kink.dartCircle (fun _ => false) ((0 : Fin 1), (0 : ZMod 4))⟩ 1 +
          Pi.single ⟨fun _ => false,
            fun C => C == kink.dartCircle (fun _ => false) ((0 : Fin 1), (2 : ZMod 4))⟩ 1 -
          Pi.single ⟨fun _ => false, fun _ => false⟩ 1) = 0 := by
  rw [map_sub, map_add, map_sub, leeDifferential_kink_minus_minus,
    leeDifferential_kink_minus_plus, leeDifferential_kink_plus_minus,
    leeDifferential_kink_plus_plus]
  module

/-- Value. Lee's basis on `kink`: with `b = v₋ - v₊` on both circles of the state `0`,
`d′(b ⊗ b) = -2b`. -/
theorem leeDifferential_kink_b_b :
    leeDifferential kink
        (Pi.single ⟨fun _ => false, fun _ => true⟩ 1 -
          Pi.single ⟨fun _ => false,
            fun C => C == kink.dartCircle (fun _ => false) ((0 : Fin 1), (0 : ZMod 4))⟩ 1 -
          Pi.single ⟨fun _ => false,
            fun C => C == kink.dartCircle (fun _ => false) ((0 : Fin 1), (2 : ZMod 4))⟩ 1 +
          Pi.single ⟨fun _ => false, fun _ => false⟩ 1) =
      (-2 : ℚ) • (Pi.single ⟨fun _ => true, fun _ => true⟩ 1 -
        Pi.single ⟨fun _ => true, fun _ => false⟩ 1) := by
  rw [map_add, map_sub, map_sub, leeDifferential_kink_minus_minus,
    leeDifferential_kink_minus_plus, leeDifferential_kink_plus_minus,
    leeDifferential_kink_plus_plus]
  module

/-- Value. Lee's basis on `kinkNeg`: `d′(a) = a ⊗ a` for `a = v₋ + v₊`. -/
theorem leeDifferential_kinkNeg_a :
    leeDifferential kinkNeg
        (Pi.single ⟨fun _ => false, fun _ => true⟩ 1 +
          Pi.single ⟨fun _ => false, fun _ => false⟩ 1) =
      Pi.single ⟨fun _ => true, fun _ => true⟩ 1 +
        Pi.single ⟨fun _ => true,
          fun C => C == kinkNeg.dartCircle (fun _ => true) ((0 : Fin 1), (0 : ZMod 4))⟩ 1 +
        Pi.single ⟨fun _ => true,
          fun C => C == kinkNeg.dartCircle (fun _ => true) ((0 : Fin 1), (2 : ZMod 4))⟩ 1 +
        Pi.single ⟨fun _ => true, fun _ => false⟩ 1 := by
  rw [map_add, leeDifferential_kinkNeg_minus, leeDifferential_kinkNeg_plus]
  module

/-- Value. Lee's basis on `kinkNeg`: `d′(b) = b ⊗ b` for `b = v₋ - v₊`. -/
theorem leeDifferential_kinkNeg_b :
    leeDifferential kinkNeg
        (Pi.single ⟨fun _ => false, fun _ => true⟩ 1 -
          Pi.single ⟨fun _ => false, fun _ => false⟩ 1) =
      Pi.single ⟨fun _ => true, fun _ => true⟩ 1 -
        Pi.single ⟨fun _ => true,
          fun C => C == kinkNeg.dartCircle (fun _ => true) ((0 : Fin 1), (0 : ZMod 4))⟩ 1 -
        Pi.single ⟨fun _ => true,
          fun C => C == kinkNeg.dartCircle (fun _ => true) ((0 : Fin 1), (2 : ZMod 4))⟩ 1 +
        Pi.single ⟨fun _ => true, fun _ => false⟩ 1 := by
  rw [map_sub, leeDifferential_kinkNeg_minus, leeDifferential_kinkNeg_plus]
  module

/-- The differential of a diagram without crossings vanishes. -/
theorem leeDifferential_unlink (k : ℕ) : leeDifferential (unlink k) = 0 := by
  refine LinearMap.ext fun v => funext fun y => ?_
  rw [leeDifferential_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  have h0 : leeIncidence (unlink k) x y = 0 := by
    unfold leeIncidence cubeIncidence
    exact Finset.sum_eq_zero fun (c : Fin 0) _ => c.elim0
  rw [h0]
  norm_num

/-- `d′ ∘ d′ = 0` for a planar diagram. -/
theorem leeDifferential_comp_self {D : PD} (hD : D.IsPlanar) :
    leeDifferential D ∘ₗ leeDifferential D = 0 := by
  have h := lee_mul_self_of_isPlanar hD leeMulCoeff leeComulCoeff (by decide) (by decide)
    (Matrix.of fun x y => (leeIncidence D x y : ℚ)) (fun _ _ => rfl)
  refine LinearMap.ext fun v => ?_
  show Matrix.vecMul (Matrix.vecMul v _) _ = 0
  rw [Matrix.vecMul_vecMul, h, Matrix.vecMul_zero]

/-- `d′ ∘ d′ = 0` for every link diagram: planarity is part of the code of a diagram
(`Diagram.PD.isPlanar`), so the hypothesis of the test above, and of the tests below that carry
it, holds for every diagram. -/
theorem leeDifferential_comp_self_diagram (D : PD) :
    leeDifferential D ∘ₗ leeDifferential D = 0 :=
  leeDifferential_comp_self D.isPlanar

/-- Every edge of the cube of a link diagram merges two circles or splits one.  When the crossing
`c` has the 0-smoothing in the state `s`, the two arcs of the smoothing at `c`, which pass through
the darts `(c, 0)` and `(c, 2)`, lie on two circles of `s` and on one circle of the state with
the 1-smoothing at `c`, or on one circle of `s` and on two circles of that state.  So the edges
that neither merge nor split, to which the matrix of `d′` gives the entry zero, do not occur. -/
theorem merge_or_split_diagram (D : PD) (s : D.State) (c : D.Crossing) (hs : s c = false) :
    (D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2) ∧
        D.dartCircle (Function.update s c true) (c, 0) =
          D.dartCircle (Function.update s c true) (c, 2)) ∨
      (D.dartCircle s (c, 0) = D.dartCircle s (c, 2) ∧
        D.dartCircle (Function.update s c true) (c, 0) ≠
          D.dartCircle (Function.update s c true) (c, 2)) := by
  rcases D.isPlanar.circleOf_merge_or_split s c hs with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · exact Or.inl (by simpa only [PD.circleOf_edgeOf] using And.intro h1 h2)
  · exact Or.inr (by simpa only [PD.circleOf_edgeOf] using And.intro h1 h2)

/-- No edge of the cube of a link diagram carries the zero map.  For an enhanced state `x` and a
crossing `c` with the 0-smoothing in `x`, some enhanced state over the state with the 1-smoothing
at `c` occurs in `d′ x` with a nonzero coefficient: the edge at `c` merges two circles or splits
one, and `m′` and `Δ′` send no basis vector to zero. -/
theorem leeDifferential_single_ne_zero (D : PD) (x : EnhancedState D) (c : D.Crossing)
    (hc : x.state c = false) :
    ∃ y : EnhancedState D, y.state = Function.update x.state c true ∧
      leeDifferential D (Pi.single x 1) y ≠ 0 := by
  classical
  obtain ⟨s, lx⟩ := x
  change s c = false at hc
  have hsurj := D.circleOf_surjective (Function.update s c true)
  have hpt : ∀ C, D.circleOf (Function.update s c true) (Function.surjInv hsurj C) = C :=
    Function.surjInv_eq hsurj
  have hsign : edgeSign s c ≠ 0 := pow_ne_zero _ (by norm_num)
  -- only the edge at `c` contributes to the entry at a state over `s` with `c` switched
  have key : ∀ ly : D.Circle (Function.update s c true) → Bool,
      (∀ z : D.Edge, D.circleOf s z ≠ D.circleOf s (D.edgeOf (c, 0)) →
        D.circleOf s z ≠ D.circleOf s (D.edgeOf (c, 2)) →
        ly (D.circleOf (Function.update s c true) z) = lx (D.circleOf s z)) →
      leeIncidence D ⟨s, lx⟩ ⟨Function.update s c true, ly⟩ = edgeSign s c *
        (if D.circleOf s (D.edgeOf (c, 0)) = D.circleOf s (D.edgeOf (c, 2)) then
          leeComulCoeff (lx (D.circleOf s (D.edgeOf (c, 0))))
            (ly (D.circleOf (Function.update s c true) (D.edgeOf (c, 0))))
            (ly (D.circleOf (Function.update s c true) (D.edgeOf (c, 2))))
        else
          leeMulCoeff (lx (D.circleOf s (D.edgeOf (c, 0)))) (lx (D.circleOf s (D.edgeOf (c, 2))))
            (ly (D.circleOf (Function.update s c true) (D.edgeOf (c, 0))))) := by
    intro ly hly
    rw [leeIncidence, cubeIncidence_eq_of_isPlanar D.isPlanar]
    unfold CubeCommutes.cubeIncidence
    rw [Finset.sum_eq_single c]
    · rw [if_pos ⟨hc, rfl, hly⟩]
      rfl
    · intro c' _ hne
      rw [if_neg]
      rintro ⟨-, h, -⟩
      have h' := congrFun h c
      simp only [EnhancedState.equivSigma, Equiv.coe_fn_mk, Function.update_self,
        Function.update_of_ne (Ne.symm hne), hc] at h'
      exact Bool.noConfusion h'
    · intro h
      exact absurd (Finset.mem_univ c) h
  rcases D.isPlanar.circleOf_merge_or_split s c hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · -- a merge: the new circle gets the product of the two labels
    refine ⟨⟨Function.update s c true, fun C =>
      if C = D.circleOf (Function.update s c true) (D.edgeOf (c, 0)) then
        xor (lx (D.circleOf s (D.edgeOf (c, 0)))) (lx (D.circleOf s (D.edgeOf (c, 2))))
      else lx (D.circleOf s (Function.surjInv hsurj C))⟩, rfl, ?_⟩
    rw [leeDifferential_single, key]
    · rw [if_neg h1, if_pos rfl]
      have hm : ∀ a b : Bool, leeMulCoeff a b (xor a b) = 1 := by decide
      rw [hm, mul_one]
      exact_mod_cast hsign
    · intro z hz0 hz2
      have hne : D.circleOf (Function.update s c true) z ≠
          D.circleOf (Function.update s c true) (D.edgeOf (c, 0)) := by
        intro h
        rcases (h3 z (D.edgeOf (c, 0))).1 h with h | ⟨h | h, -⟩
        · exact hz0 h
        · exact hz0 h
        · exact hz2 h
      rw [if_neg hne]
      rcases (h3 _ z).1 (hpt (D.circleOf (Function.update s c true) z)) with h | ⟨-, h | h⟩
      · rw [h]
      · exact absurd h hz0
      · exact absurd h hz2
  · -- a split: `v₊` on the circle through `(c, 0)`, and the label that `Δ′` pairs with it
    refine ⟨⟨Function.update s c true, fun C =>
      if C = D.circleOf (Function.update s c true) (D.edgeOf (c, 0)) then false
      else if C = D.circleOf (Function.update s c true) (D.edgeOf (c, 2)) then
        !lx (D.circleOf s (D.edgeOf (c, 0)))
      else lx (D.circleOf s (Function.surjInv hsurj C))⟩, rfl, ?_⟩
    rw [leeDifferential_single, key]
    · rw [if_pos h1, if_pos rfl, if_neg (Ne.symm h2), if_pos rfl]
      have hΔ : ∀ a : Bool, leeComulCoeff a false (!a) = 1 := by decide
      rw [hΔ, mul_one]
      exact_mod_cast hsign
    · intro z hz0 _
      have hne0 : D.circleOf (Function.update s c true) z ≠
          D.circleOf (Function.update s c true) (D.edgeOf (c, 0)) :=
        fun h => hz0 ((h3 z (D.edgeOf (c, 0))).2 (Or.inl h))
      have hne2 : D.circleOf (Function.update s c true) z ≠
          D.circleOf (Function.update s c true) (D.edgeOf (c, 2)) :=
        fun h => hz0 ((h3 z (D.edgeOf (c, 0))).2 (Or.inr ⟨Or.inr h, Or.inl rfl⟩))
      rw [if_neg hne0, if_neg hne2]
      rw [(h3 _ z).2 (Or.inl (hpt (D.circleOf (Function.update s c true) z)))]

/-- For a planar diagram, a nonzero entry of the matrix of `d′` raises the number of crossings
with the 1-smoothing by one, and preserves the degree or raises it by four. -/
theorem height_qDegree_of_leeIncidence_ne_zero {D : PD} (hD : D.IsPlanar) {x y : EnhancedState D}
    (h : leeIncidence D x y ≠ 0) :
    y.height = x.height + 1 ∧ (y.qDegree = x.qDegree ∨ y.qDegree = x.qDegree + 4) := by
  rw [leeIncidence, cubeIncidence_eq_of_isPlanar hD] at h
  have := CubeDegree.qDegree_of_cubeIncidence_ne_zero D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) D.circleOf_surjective
    (CubeCommutes.mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) (fun s c hs => hD.circleOf_merge_or_split s c hs))
    leeMulCoeff leeComulCoeff (by decide) (by decide) h
  rwa [height_equivSigma, height_equivSigma, qDegree_equivSigma, qDegree_equivSigma] at this

/-- `d′` raises the homological degree by one: for a planar diagram, the differential of a chain
supported on the generators of height `i` is supported on the generators of height `i + 1`. -/
theorem leeDifferential_height {D : PD} (hD : D.IsPlanar) (i : ℤ) (v : EnhancedState D → ℚ)
    (hv : ∀ x, x.height ≠ i → v x = 0) (y : EnhancedState D) (hy : y.height ≠ i + 1) :
    leeDifferential D v y = 0 := by
  rw [leeDifferential_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x.height = i
  · have h0 : leeIncidence D x y = 0 := by
      by_contra hne
      exact hy (hx ▸ (height_qDegree_of_leeIncidence_ne_zero hD hne).1)
    rw [h0]
    norm_num
  · rw [hv x hx, zero_mul]

/-- The part of a chain in the homological degree `i`: its coefficients on the generators of
height `i`, and zero elsewhere. -/
def heightPart (D : PD) (i : ℤ) (v : EnhancedState D → ℚ) : EnhancedState D → ℚ :=
  fun x => if x.height = i then v x else 0

/-- `d′` is homogeneous of degree one for the homological grading: for a planar diagram, the
differential of the part of a chain in degree `i` is the part of its differential in degree
`i + 1`. -/
theorem leeDifferential_heightPart {D : PD} (hD : D.IsPlanar) (i : ℤ) (v : EnhancedState D → ℚ) :
    leeDifferential D (heightPart D i v) = heightPart D (i + 1) (leeDifferential D v) := by
  funext y
  rw [leeDifferential_apply]
  by_cases hy : y.height = i + 1
  · rw [heightPart, if_pos hy, leeDifferential_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x.height = i
    · rw [heightPart, if_pos hx]
    · have h0 : leeIncidence D x y = 0 := by
        by_contra hne
        have := (height_qDegree_of_leeIncidence_ne_zero hD hne).1
        omega
      rw [h0]
      norm_num
  · rw [heightPart, if_neg hy]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x.height = i
    · have h0 : leeIncidence D x y = 0 := by
        by_contra hne
        exact hy (hx ▸ (height_qDegree_of_leeIncidence_ne_zero hD hne).1)
      rw [h0]
      norm_num
    · rw [heightPart, if_neg hx, zero_mul]

/-- The parts of a cycle of a planar diagram in the homological degrees are cycles. -/
theorem heightPart_mem_ker {D : PD} (hD : D.IsPlanar) (i : ℤ) {v : EnhancedState D → ℚ}
    (hv : v ∈ LinearMap.ker (leeDifferential D)) :
    heightPart D i v ∈ LinearMap.ker (leeDifferential D) := by
  rw [LinearMap.mem_ker] at hv ⊢
  rw [leeDifferential_heightPart hD, hv]
  funext x
  simp [heightPart]

/-- The degree is a filtration of Lee's complex: for a planar diagram, the differential of a chain
supported on the generators of degree at least `j` is supported on the generators of degree at
least `j`. -/
theorem leeDifferential_filtration {D : PD} (hD : D.IsPlanar) (j : ℤ) (v : EnhancedState D → ℚ)
    (hv : ∀ x, x.qDegree < j → v x = 0) (y : EnhancedState D) (hy : y.qDegree < j) :
    leeDifferential D v y = 0 := by
  rw [leeDifferential_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x.qDegree < j
  · rw [hv x hx, zero_mul]
  · have h0 : leeIncidence D x y = 0 := by
      by_contra hne
      rcases (height_qDegree_of_leeIncidence_ne_zero hD hne).2 with h | h <;> omega
    rw [h0]
    norm_num

/-! ### Lee's differential and the Khovanov differential -/

/-- The matrix of the cube is additive in the structure constants. -/
theorem cubeIncidence_add (m m' Δ Δ' : Bool → Bool → Bool → ℤ) (D : PD) (x y : EnhancedState D) :
    cubeIncidence (fun a b c => m a b c + m' a b c) (fun a b c => Δ a b c + Δ' a b c) D x y =
      cubeIncidence m Δ D x y + cubeIncidence m' Δ' D x y := by
  unfold cubeIncidence
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold edgeIncidence
  split_ifs <;> ring

/-- The term `v₋ ⊗ v₋ ↦ v₊` by which `m′` differs from Khovanov's `m`. -/
def extraMulCoeff (a b c : Bool) : ℤ :=
  if a = true ∧ b = true ∧ c = false then 1 else 0

/-- The term `v₋ ↦ v₊ ⊗ v₊` by which `Δ′` differs from Khovanov's `Δ`. -/
def extraComulCoeff (a b c : Bool) : ℤ :=
  if a = true ∧ b = false ∧ c = false then 1 else 0

/-- Lee's matrix is the Khovanov matrix plus the matrix of the cube built from the two extra
terms `v₋ ⊗ v₋ ↦ v₊` and `v₋ ↦ v₊ ⊗ v₊` alone. -/
theorem leeIncidence_eq_incidence_add (D : PD) (x y : EnhancedState D) :
    leeIncidence D x y = incidence D x y + cubeIncidence extraMulCoeff extraComulCoeff D x y := by
  rw [incidence, ← cubeIncidence_add, leeIncidence]
  congr 1 <;> (funext a b c; revert a b c; decide)

/-- For a planar diagram the extra terms raise the degree by four. -/
theorem qDegree_of_extra_ne_zero {D : PD} (hD : D.IsPlanar) {x y : EnhancedState D}
    (h : cubeIncidence extraMulCoeff extraComulCoeff D x y ≠ 0) :
    y.qDegree = x.qDegree + 4 := by
  rw [cubeIncidence_eq_of_isPlanar hD] at h
  obtain ⟨c, hc, hy, hcase⟩ := CubeDegree.labelSum_of_cubeIncidence_ne_zero D.circleOf
    (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) D.circleOf_surjective
    (CubeCommutes.mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) (fun s c hs => hD.circleOf_merge_or_split s c hs))
    extraMulCoeff extraComulCoeff (fun b => if b then -1 else 1) h
  have hh := CubeDegree.height_of_update hc hy
  rw [← qDegree_equivSigma, ← qDegree_equivSigma]
  unfold CubeDegree.qDegree
  rcases hcase with ⟨hne, hsum⟩ | ⟨hne, hsum⟩
  · revert hsum hne
    generalize (EnhancedState.equivSigma D x).2 _ = a
    generalize (EnhancedState.equivSigma D x).2 _ = b
    generalize (EnhancedState.equivSigma D y).2 _ = c
    cases a <;> cases b <;> cases c <;> simp [extraMulCoeff]
    intro hsum
    omega
  · revert hsum hne
    generalize (EnhancedState.equivSigma D x).2 _ = a
    generalize (EnhancedState.equivSigma D y).2 _ = b
    generalize (EnhancedState.equivSigma D y).2 _ = c
    cases a <;> cases b <;> cases c <;> simp [extraComulCoeff]
    intro hsum
    omega

/-- For a planar diagram the matrix of the Khovanov differential is the part of Lee's matrix
that preserves the degree. -/
theorem incidence_eq_ite_leeIncidence {D : PD} (hD : D.IsPlanar) (x y : EnhancedState D) :
    incidence D x y = if y.qDegree = x.qDegree then leeIncidence D x y else 0 := by
  split_ifs with h
  · rw [leeIncidence_eq_incidence_add]
    by_cases h0 : cubeIncidence extraMulCoeff extraComulCoeff D x y = 0
    · rw [h0, add_zero]
    · have := qDegree_of_extra_ne_zero hD h0
      omega
  · by_contra h0
    rw [incidence_eq_planarCube hD] at h0
    have := (PlanarCube.incidence_ne_zero hD h0).2
    rw [qDegree_equivSigma, qDegree_equivSigma] at this
    exact h this

/-- The Khovanov differential is the part of `d′` that preserves the degree: for a planar diagram
and a chain supported on the generators of degree `j`, the coefficients of `d′ v` and of the
Khovanov differential of `v` agree at the generators of degree `j`. -/
theorem leeDifferential_eq_differential {D : PD} (hD : D.IsPlanar) (j : ℤ)
    (v : EnhancedState D → ℚ) (hv : ∀ x, x.qDegree ≠ j → v x = 0) (y : EnhancedState D)
    (hy : y.qDegree = j) : leeDifferential D v y = differential ℚ D v y := by
  show ∑ x, v x * (leeIncidence D x y : ℚ) = ∑ x, v x * (incidence D x y : ℚ)
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x.qDegree = j
  · rw [incidence_eq_ite_leeIncidence hD, if_pos (hy.trans hx.symm)]
  · rw [hv x hx, zero_mul, zero_mul]

/-! ### Lee homology -/

/-- For a planar diagram every boundary is a cycle, so that `LeeHomology` is the quotient of the
cycles by all the boundaries. -/
theorem range_leeDifferential_le_ker {D : PD} (hD : D.IsPlanar) :
    LinearMap.range (leeDifferential D) ≤ LinearMap.ker (leeDifferential D) :=
  DifferentialModule.range_le_ker _ (leeDifferential_comp_self hD)

/-- The class of a cycle vanishes in Lee homology exactly when the cycle is a boundary. -/
theorem leeHomology_mk_eq_zero_iff (D : PD) (z : LinearMap.ker (leeDifferential D)) :
    (Submodule.Quotient.mk z : LeeHomology D) = 0 ↔ ∃ w, leeDifferential D w = z := by
  show (Submodule.Quotient.mk z : _ ⧸ _) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

/-- Lee homology of a planar diagram is graded by the homological degree: the class of a cycle
vanishes exactly when the classes of its parts in all homological degrees vanish. -/
theorem leeHomology_mk_eq_zero_iff_forall_heightPart {D : PD} (hD : D.IsPlanar)
    (z : LinearMap.ker (leeDifferential D)) :
    (Submodule.Quotient.mk z : LeeHomology D) = 0 ↔
      ∀ i : ℤ, (Submodule.Quotient.mk
        ⟨heightPart D i z, heightPart_mem_ker hD i z.2⟩ : LeeHomology D) = 0 := by
  simp only [leeHomology_mk_eq_zero_iff]
  constructor
  · rintro ⟨w, hw⟩ i
    refine ⟨heightPart D (i - 1) w, ?_⟩
    rw [leeDifferential_heightPart hD, hw, sub_add_cancel]
  · intro h
    choose w hw using h
    refine ⟨∑ i ∈ Finset.univ.image (fun x : EnhancedState D => x.height), w i, ?_⟩
    rw [map_sum]
    funext x
    rw [Finset.sum_apply]
    simp only [hw, heightPart]
    rw [Finset.sum_ite_eq]
    exact if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ x))

/-- Every class of Lee homology is the class of a cycle. -/
theorem leeHomology_exists_mk (D : PD) (ξ : LeeHomology D) :
    ∃ z : LinearMap.ker (leeDifferential D), (Submodule.Quotient.mk z : LeeHomology D) = ξ :=
  Submodule.Quotient.mk_surjective _ ξ

/-- Example. On `kink` the chain `v₋ ⊗ v₋ - v₊ ⊗ v₊`, which is half of `a ⊗ b + b ⊗ a` in Lee's
basis, is a cycle. -/
theorem leeDifferential_kink_canonical :
    Pi.single ⟨fun _ => false, fun _ => true⟩ 1 - Pi.single ⟨fun _ => false, fun _ => false⟩ 1 ∈
      LinearMap.ker (leeDifferential kink) := by
  rw [LinearMap.mem_ker, map_sub, leeDifferential_kink_minus_minus,
    leeDifferential_kink_plus_plus, sub_self]

/-- Example. The class of the cycle `v₋ ⊗ v₋ - v₊ ⊗ v₊` in the Lee homology of `kink` is not
zero: no generator is sent to the state `0`. -/
theorem leeHomology_kink_canonical_ne_zero (z : LinearMap.ker (leeDifferential kink))
    (hz : (z : EnhancedState kink → ℚ) = Pi.single ⟨fun _ => false, fun _ => true⟩ 1 -
      Pi.single ⟨fun _ => false, fun _ => false⟩ 1) :
    (Submodule.Quotient.mk z : LeeHomology kink) ≠ 0 := by
  rw [Ne, leeHomology_mk_eq_zero_iff]
  rintro ⟨w, hw⟩
  have hne : (⟨fun _ => false, fun _ => false⟩ : EnhancedState kink) ≠
      ⟨fun _ => false, fun _ => true⟩ := by
    intro h
    have := congrArg (fun z : EnhancedState kink =>
      z.label (kink.dartCircle z.state ((0 : Fin 1), (0 : ZMod 4)))) h
    revert this
    decide
  have h1 := congrFun (hw.trans hz) ⟨fun _ => false, fun _ => true⟩
  rw [leeDifferential_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm,
    sub_zero, Finset.sum_eq_zero] at h1
  · exact zero_ne_one h1
  · intro x _
    rw [(by decide : ∀ x, leeIncidence kink x ⟨fun _ => false, fun _ => true⟩ = 0) x]
    norm_num

/-- Non-example. On `kink` the generator `v₊ ⊗ v₊` is not a cycle. -/
theorem leeDifferential_kink_plus_plus_ne_zero :
    Pi.single ⟨fun _ => false, fun _ => false⟩ 1 ∉ LinearMap.ker (leeDifferential kink) := by
  rw [LinearMap.mem_ker, leeDifferential_kink_plus_plus]
  intro h
  have := congrFun h ⟨fun _ => true, fun _ => false⟩
  rw [Pi.single_eq_same] at this
  exact one_ne_zero this

/-- Example. On `kink` the generator `v₊` of the state `1` is a cycle. -/
theorem leeDifferential_kink_top :
    Pi.single ⟨fun _ => true, fun _ => false⟩ 1 ∈ LinearMap.ker (leeDifferential kink) :=
  range_leeDifferential_le_ker (by decide)
    ⟨Pi.single ⟨fun _ => false, fun _ => true⟩ 1, leeDifferential_kink_minus_minus⟩

/-- Example. The cycle `v₊` of the state `1` of `kink` is the boundary of `v₋ ⊗ v₋`: its class
in Lee homology vanishes. -/
theorem leeHomology_kink_top (z : LinearMap.ker (leeDifferential kink))
    (hz : (z : EnhancedState kink → ℚ) = Pi.single ⟨fun _ => true, fun _ => false⟩ 1) :
    (Submodule.Quotient.mk z : LeeHomology kink) = 0 :=
  (leeHomology_mk_eq_zero_iff kink z).2
    ⟨Pi.single ⟨fun _ => false, fun _ => true⟩ 1, leeDifferential_kink_minus_minus.trans hz.symm⟩

/-- Value. The Lee homology of the empty diagram has dimension `1`. -/
theorem finrank_leeHomology_empty : Module.finrank ℚ (LeeHomology empty) = 1 := by
  have h := finrank_lee_homology_of_isPlanar (D := empty) (by decide) leeMulCoeff leeComulCoeff
    (by decide) (by decide) (Matrix.of fun x y => (leeIncidence empty x y : ℚ)) (fun _ _ => rfl)
  rwa [show empty.numComponentsB = 0 by decide, pow_zero] at h

/-- Value. The Lee homology of the unknot, from its diagram without crossings, has dimension
`2`. -/
theorem finrank_leeHomology_unknot : Module.finrank ℚ (LeeHomology unknot) = 2 := by
  have h := finrank_lee_homology_of_isPlanar (D := unknot) (by decide) leeMulCoeff leeComulCoeff
    (by decide) (by decide) (Matrix.of fun x y => (leeIncidence unknot x y : ℚ)) (fun _ _ => rfl)
  rwa [show unknot.numComponentsB = 1 by decide] at h

/-- Value. The Lee homology of the unlink of three components has dimension `8`. -/
theorem finrank_leeHomology_unlink_three : Module.finrank ℚ (LeeHomology (unlink 3)) = 8 := by
  have h := finrank_lee_homology_of_isPlanar (D := unlink 3) (by decide) leeMulCoeff
    leeComulCoeff (by decide) (by decide)
    (Matrix.of fun x y => (leeIncidence (unlink 3) x y : ℚ)) (fun _ _ => rfl)
  rwa [show (unlink 3).numComponentsB = 3 by decide] at h

/-- Value. The Lee homology of the unknot, from its diagram `kink` with one crossing, has
dimension `2`. -/
theorem finrank_leeHomology_kink : Module.finrank ℚ (LeeHomology kink) = 2 := by
  have h := finrank_lee_homology_of_isPlanar (D := kink) (by decide) leeMulCoeff leeComulCoeff
    (by decide) (by decide) (Matrix.of fun x y => (leeIncidence kink x y : ℚ)) (fun _ _ => rfl)
  rwa [show kink.numComponentsB = 1 by decide] at h

/-- Value. The Lee homology of the unknot, from its diagram `kinkNeg` with one crossing, has
dimension `2`. -/
theorem finrank_leeHomology_kinkNeg : Module.finrank ℚ (LeeHomology kinkNeg) = 2 := by
  have h := finrank_lee_homology_of_isPlanar (D := kinkNeg) (by decide) leeMulCoeff leeComulCoeff
    (by decide) (by decide) (Matrix.of fun x y => (leeIncidence kinkNeg x y : ℚ)) (fun _ _ => rfl)
  rwa [show kinkNeg.numComponentsB = 1 by decide] at h

/-- Value. The Lee homology of the Hopf link has dimension `4`. -/
theorem finrank_leeHomology_hopf : Module.finrank ℚ (LeeHomology hopf) = 4 := by
  have h := finrank_lee_homology_of_isPlanar (D := hopf) (by decide) leeMulCoeff leeComulCoeff
    (by decide) (by decide) (Matrix.of fun x y => (leeIncidence hopf x y : ℚ)) (fun _ _ => rfl)
  rwa [show hopf.numComponentsB = 2 by decide] at h

/-- Value. The Lee homology of the left-handed trefoil has dimension `2`. -/
theorem finrank_leeHomology_trefoilLeft : Module.finrank ℚ (LeeHomology trefoilLeft) = 2 := by
  have h := finrank_lee_homology_of_isPlanar (D := trefoilLeft) (by decide) leeMulCoeff
    leeComulCoeff (by decide) (by decide)
    (Matrix.of fun x y => (leeIncidence trefoilLeft x y : ℚ)) (fun _ _ => rfl)
  rwa [show trefoilLeft.numComponentsB = 1 by decide] at h

/-- Value. The Lee homology of the right-handed trefoil has dimension `2`. -/
theorem finrank_leeHomology_trefoilRight : Module.finrank ℚ (LeeHomology trefoilRight) = 2 := by
  have h := finrank_lee_homology_of_isPlanar (D := trefoilRight) (by decide) leeMulCoeff
    leeComulCoeff (by decide) (by decide)
    (Matrix.of fun x y => (leeIncidence trefoilRight x y : ℚ)) (fun _ _ => rfl)
  rwa [show trefoilRight.numComponentsB = 1 by decide] at h

/-- Value. The Lee homology of the figure-eight knot has dimension `2`. -/
theorem finrank_leeHomology_figureEight : Module.finrank ℚ (LeeHomology figureEight) = 2 := by
  have h := finrank_lee_homology_of_isPlanar (D := figureEight) (by decide) leeMulCoeff
    leeComulCoeff (by decide) (by decide)
    (Matrix.of fun x y => (leeIncidence figureEight x y : ℚ)) (fun _ _ => rfl)
  rwa [show figureEight.numComponentsB = 1 by decide] at h

/-- Value. The Lee homology of the Whitehead link has dimension `4`. -/
theorem finrank_leeHomology_whitehead : Module.finrank ℚ (LeeHomology whitehead) = 4 := by
  have h := finrank_lee_homology_of_isPlanar (D := whitehead) (by decide) leeMulCoeff
    leeComulCoeff (by decide) (by decide)
    (Matrix.of fun x y => (leeIncidence whitehead x y : ℚ)) (fun _ _ => rfl)
  rwa [show whitehead.numComponentsB = 2 by decide] at h

/-- Value. Lee's theorem: the Lee homology of a planar diagram with `n` components has
dimension `2 ^ n`. -/
theorem finrank_leeHomology_of_isPlanar {D : PD} (hD : D.IsPlanar) :
    Module.finrank ℚ (LeeHomology D) = 2 ^ D.numComponentsB :=
  finrank_lee_homology_of_isPlanar hD leeMulCoeff leeComulCoeff (by decide) (by decide) _
    (fun _ _ => rfl)

/-- Lee's differential is not Khovanov's: on `kink` they differ on the generator `v₋ ⊗ v₋`. -/
theorem leeDifferential_ne_differential : leeDifferential kink ≠ differential ℚ kink := by
  intro h
  have h2 : ∀ x y : EnhancedState kink,
      differential ℚ kink (Pi.single x 1) y = (incidence kink x y : ℚ) := by
    intro x y
    show ∑ z, (Pi.single x 1 : EnhancedState kink → ℚ) z * (incidence kink z y : ℚ) = _
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz
      simp [hz]
    · simp
  have h1 := leeDifferential_single kink ⟨fun _ => false, fun _ => true⟩
    ⟨fun _ => true, fun _ => false⟩
  rw [h, h2, leeIncidence_kink_minus_minus.1, incidence_kink_minus_minus.1] at h1
  norm_num at h1

/-! ### The homological grading -/

/-- Property. A class of Lee homology has homological degree `i` exactly when it is the class of
a cycle that is a combination of generators `v` with `|v| - n₋ = i`. -/
theorem mem_leeHomologyDegree_iff_exists_cycle (D : PD) (o : D.Orientation) (i : ℤ)
    (ξ : LeeHomology D) :
    ξ ∈ leeHomologyDegree D o i ↔ ∃ z : LinearMap.ker (leeDifferential D),
      (∀ y, (z : EnhancedState D → ℚ) y ≠ 0 →
        y.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) = i) ∧
      (Submodule.Quotient.mk z : LeeHomology D) = ξ :=
  mem_leeHomologyDegree_iff o i ξ

/-- Property. The homology of Lee's complex is the direct sum of its parts in the homological
degrees: `Kh′(D)` is a graded vector space. -/
theorem leeHomologyDegree_isInternal (D : PD) (o : D.Orientation) :
    DirectSum.IsInternal (leeHomologyDegree D o) :=
  isInternal_leeHomologyDegree D o

/-- Property. The homology of Lee's complex in one degree, as the source has it: the part of
homological degree `i` of Lee homology is the space of the cycles of degree `i` modulo the
boundaries of the chains of degree `i - 1`.  Here a chain has degree `i` when it vanishes at
the generators `v` with `|v| - n₋ ≠ i`. -/
theorem leeHomologyDegree_equiv_quotient (D : PD) (o : D.Orientation) (i : ℤ) :
    Nonempty ((↥(LinearMap.ker (leeDifferential D) ⊓ ModuleComplex.supportedOn ℚ
          (fun x : EnhancedState D =>
            x.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) i) ⧸
        ((ModuleComplex.supportedOn ℚ (fun x : EnhancedState D =>
            x.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) (i - 1)).map
          (leeDifferential D)).comap (LinearMap.ker (leeDifferential D) ⊓
            ModuleComplex.supportedOn ℚ (fun x : EnhancedState D =>
              x.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) i).subtype) ≃ₗ[ℚ]
      ↥(leeHomologyDegree D o i)) := by
  set n : ℤ := ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) with hn
  have hd : ∀ j, ∀ v ∈ ModuleComplex.supportedOn ℚ (fun x : EnhancedState D => x.height - n) j,
      leeDifferential D v ∈
        ModuleComplex.supportedOn ℚ (fun x : EnhancedState D => x.height - n) (j + 1) := by
    intro j v hv y hy
    have hv' : ∀ x : EnhancedState D, x.height - n ≠ j → v x = 0 := hv
    have hy' : y.height - n ≠ j + 1 := hy
    have h1 : KhovanovB.heightPart D (j + n) v = v :=
      heightPart_eq_self fun x hx => by
        by_contra h
        exact hx (hv' x fun h' => h (by omega))
    rw [← h1, KhovanovB.leeDifferential_heightPart, heightPart_apply, if_neg]
    intro h
    exact hy' (by omega)
  have hC : Submodule.span ℚ (Pi.basisFun ℚ (EnhancedState D) '' {x | x.height - n = i}) =
      ModuleComplex.supportedOn ℚ (fun x : EnhancedState D => x.height - n) i := by
    ext f
    rw [Module.Basis.mem_span_image, ModuleComplex.mem_supportedOn]
    constructor
    · intro hf y hy
      by_contra h
      exact hy (hf (by simpa [Finsupp.mem_support_iff] using h))
    · intro hf y hy
      by_contra h
      exact (by simpa [Finsupp.mem_support_iff] using hy : f y ≠ 0) (hf y h)
  have hL : leeHomologyDegree D o i = FilteredComplex.inducedFiltration (leeDifferential D)
      (ModuleComplex.supportedOn ℚ (fun x : EnhancedState D => x.height - n)) i := by
    unfold leeHomologyDegree
    rw [hC]
    rfl
  exact ⟨(ModuleComplex.pieceRangeEquiv hd i).trans (LinearEquiv.ofEq _ _ hL.symm)⟩

/-- Every crossing of an oriented diagram is positive or negative. -/
theorem sign_eq_one_or (D : PD) (o : D.Orientation) (c : D.Crossing) :
    D.sign o c = 1 ∨ D.sign o c = -1 := by
  unfold PD.sign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The height of a generator is at most the number of crossings. -/
theorem height_le_numCrossings {D : PD} (y : EnhancedState D) :
    0 ≤ y.height ∧ y.height ≤ D.numCrossings := by
  refine ⟨Int.natCast_nonneg _, ?_⟩
  have h := Finset.card_le_univ (Finset.univ.filter fun c => y.state c = true)
  rw [Fintype.card_fin] at h
  exact Int.ofNat_le.2 h

/-- The positive and the negative crossings are all the crossings. -/
theorem card_positive_add_card_negative (D : PD) (o : D.Orientation) :
    (Finset.univ.filter fun c => D.sign o c = 1).card +
      (Finset.univ.filter fun c => D.sign o c = -1).card = D.numCrossings := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D.Crossing))
    (fun c => D.sign o c = 1)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have h' : (Finset.univ.filter fun c => D.sign o c = -1) =
      Finset.univ.filter fun c => ¬ D.sign o c = 1 := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases sign_eq_one_or D o c with h1 | h1 <;> rw [h1] <;> decide
  rw [h']
  exact h

/-- Value. Lee homology vanishes in the homological degrees below `-n₋`. -/
theorem leeHomologyDegree_eq_bot_of_lt (D : PD) (o : D.Orientation) (i : ℤ)
    (hi : i < -((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) :
    leeHomologyDegree D o i = ⊥ := by
  rw [eq_bot_iff]
  intro ξ hξ
  obtain ⟨z, hz, rfl⟩ := (mem_leeHomologyDegree_iff o i ξ).1 hξ
  have h0 : z = 0 := by
    apply Subtype.ext
    funext y
    by_contra hy
    have h1 := hz y hy
    have h2 := (height_le_numCrossings y).1
    omega
  rw [h0]
  exact Submodule.zero_mem _

/-- Value. Lee homology vanishes in the homological degrees above `n₊`, the number of positive
crossings. -/
theorem leeHomologyDegree_eq_bot_of_gt (D : PD) (o : D.Orientation) (i : ℤ)
    (hi : ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) < i) :
    leeHomologyDegree D o i = ⊥ := by
  rw [eq_bot_iff]
  intro ξ hξ
  obtain ⟨z, hz, rfl⟩ := (mem_leeHomologyDegree_iff o i ξ).1 hξ
  have h0 : z = 0 := by
    apply Subtype.ext
    funext y
    by_contra hy
    have h1 := hz y hy
    have h2 := (height_le_numCrossings y).2
    have h3 := card_positive_add_card_negative D o
    omega
  rw [h0]
  exact Submodule.zero_mem _

/-- The crossing of `kinkNeg` is negative, whichever way the diagram is oriented. -/
theorem card_negative_kinkNeg (o : kinkNeg.Orientation) :
    (Finset.univ.filter fun c => kinkNeg.sign o c = -1).card = 1 := by
  have h : ∀ c : kinkNeg.Crossing, kinkNeg.sign o c = -1 := by
    intro c
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) c 0
    have h1 : o.out ((0 : Fin 1), (1 : ZMod 4)) = !o.out ((0 : Fin 1), (0 : ZMod 4)) :=
      o.out_edge ((0 : Fin 1), (0 : ZMod 4))
    unfold PD.sign
    rw [h1]
    cases o.out ((0 : Fin 1), (0 : ZMod 4)) <;> decide
  rw [Finset.filter_true_of_mem fun c _ => h c]
  rfl

/-- The crossing of `kink` is positive, whichever way the diagram is oriented. -/
theorem card_negative_kink (o : kink.Orientation) :
    (Finset.univ.filter fun c => kink.sign o c = -1).card = 0 := by
  have h : ∀ c : kink.Crossing, ¬ kink.sign o c = -1 := by
    intro c
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) c 0
    have h1 : o.out ((0 : Fin 1), (1 : ZMod 4)) = !o.out ((0 : Fin 1), (0 : ZMod 4)) :=
      o.out_edge ((0 : Fin 1), (0 : ZMod 4))
    unfold PD.sign
    rw [h1]
    cases o.out ((0 : Fin 1), (0 : ZMod 4)) <;> decide
  rw [Finset.filter_false_of_mem fun c _ => h c]
  rfl

/-- On `kinkNeg` the comultiplication `Δ′` is injective: a cycle that is a combination of the
generators of the state `0` vanishes. -/
theorem eq_zero_of_mem_ker_kinkNeg {v : EnhancedState kinkNeg → ℚ}
    (hv : v ∈ LinearMap.ker (leeDifferential kinkNeg)) (hsupp : ∀ y, v y ≠ 0 → y.height = 0) :
    v = 0 := by
  have hcol := (by decide +kernel : ∀ x : EnhancedState kinkNeg,
    leeIncidence kinkNeg x ⟨fun _ => true, fun _ => true⟩ =
        (if x = ⟨fun _ => false, fun _ => true⟩ then 1 else 0) ∧
      leeIncidence kinkNeg x ⟨fun _ => true, fun C =>
          C == kinkNeg.dartCircle (fun _ => true) ((0 : Fin 1), (0 : ZMod 4))⟩ =
        (if x = ⟨fun _ => false, fun _ => false⟩ then 1 else 0))
  have hht := (by decide +kernel : ∀ y : EnhancedState kinkNeg, y.height = 0 →
    y = ⟨fun _ => false, fun _ => true⟩ ∨ y = ⟨fun _ => false, fun _ => false⟩)
  rw [LinearMap.mem_ker] at hv
  have h1 := congrFun hv ⟨fun _ => true, fun _ => true⟩
  have h2 := congrFun hv ⟨fun _ => true, fun C =>
    C == kinkNeg.dartCircle (fun _ => true) ((0 : Fin 1), (0 : ZMod 4))⟩
  rw [leeDifferential_apply] at h1 h2
  simp only [fun x => (hcol x).1, fun x => (hcol x).2, Int.cast_ite, Int.cast_one, Int.cast_zero,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Pi.zero_apply] at h1 h2
  funext y
  by_contra hy
  rcases hht y (hsupp y hy) with rfl | rfl
  · exact hy h1
  · exact hy h2

/-- Example. The Lee homology of `kinkNeg`, the unknot with one negative crossing, lies in the
homological degree `0`: its generators have `|v| = 1` and `n₋ = 1`. -/
theorem leeHomologyDegree_kinkNeg_zero (o : kinkNeg.Orientation) :
    leeHomologyDegree kinkNeg o 0 = ⊤ := by
  rw [eq_top_iff]
  intro ξ _
  obtain ⟨z, rfl⟩ := leeHomology_exists_mk kinkNeg ξ
  have h1 := leeHomologyPart_mem o 1 (Submodule.Quotient.mk z : LeeHomology kinkNeg)
  rw [card_negative_kinkNeg o] at h1
  have hz : heightPartKer kinkNeg 1 z = z := by
    apply Subtype.ext
    funext y
    show KhovanovB.heightPart kinkNeg 1 (z : EnhancedState kinkNeg → ℚ) y = _
    rw [heightPart_apply]
    split_ifs with hy
    · rfl
    · have hy0 : y.height = 0 :=
        ((by decide +kernel : ∀ y : EnhancedState kinkNeg, y.height = 1 ∨ y.height = 0)
          y).resolve_left hy
      have h0 := eq_zero_of_mem_ker_kinkNeg (KhovanovB.heightPart_mem_ker 0 z.2) (fun y' hy' => by
        rw [heightPart_apply] at hy'
        by_contra h
        exact hy' (if_neg h))
      have h2 := congrFun h0 y
      rw [heightPart_apply, if_pos hy0] at h2
      exact h2.symm
  rw [leeHomologyPart_mk, hz] at h1
  exact h1

/-- Value. The part of homological degree `0` of the Lee homology of `kinkNeg` has dimension
`2`. -/
theorem finrank_leeHomologyDegree_kinkNeg (o : kinkNeg.Orientation) :
    Module.finrank ℚ (leeHomologyDegree kinkNeg o 0) = 2 := by
  rw [leeHomologyDegree_kinkNeg_zero, finrank_top]
  exact finrank_leeHomology_kinkNeg

/-- Value. The Lee homology of `kinkNeg` vanishes in the other homological degrees: in the
degree `-1` of the generators with `|v| = 0`, and wherever there are no generators. -/
theorem leeHomologyDegree_kinkNeg_of_ne (o : kinkNeg.Orientation) {i : ℤ} (hi : i ≠ 0) :
    leeHomologyDegree kinkNeg o i = ⊥ := by
  have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
    (isInternal_leeHomologyDegree kinkNeg o)
  have h1 := h.1 i
  have h2 : (⊤ : Submodule ℚ (LeeHomology kinkNeg)) ≤
      ⨆ j, ⨆ (_ : j ≠ i), leeHomologyDegree kinkNeg o j := by
    rw [← leeHomologyDegree_kinkNeg_zero o]
    exact le_iSup₂_of_le 0 (Ne.symm hi) le_rfl
  exact eq_bot_iff.2 (h1 le_rfl (le_top.trans h2))

/-- Example. The Lee homology of a diagram without crossings lies in the homological degree
`0`. -/
theorem leeHomologyDegree_unlink_zero (k : ℕ) (o : (unlink k).Orientation) :
    leeHomologyDegree (unlink k) o 0 = ⊤ := by
  rw [eq_top_iff]
  intro ξ _
  obtain ⟨z, rfl⟩ := leeHomology_exists_mk (unlink k) ξ
  refine (mem_leeHomologyDegree_iff o 0 _).2 ⟨z, fun y _ => ?_, rfl⟩
  have h1 := height_le_numCrossings y
  have h0 : ((unlink k).numCrossings : ℤ) = 0 := rfl
  have h2 : (Finset.univ.filter fun c => (unlink k).sign o c = -1).card = 0 := by
    have h3 := Finset.card_le_univ (Finset.univ.filter fun c => (unlink k).sign o c = -1)
    rw [Fintype.card_fin] at h3
    exact Nat.le_zero.1 h3
  rw [h2]
  have h4 : ((0 : ℕ) : ℤ) = 0 := rfl
  omega

/-- Example. The Lee homology of `kink`, the unknot with one positive crossing, lies in the
homological degree `0`: the chains of the state `1` are boundaries, and `n₋ = 0`. -/
theorem leeHomologyDegree_kink_zero (o : kink.Orientation) :
    leeHomologyDegree kink o 0 = ⊤ := by
  rw [eq_top_iff]
  intro ξ _
  obtain ⟨z, rfl⟩ := leeHomology_exists_mk kink ξ
  have h0 := leeHomologyPart_mem o 0 (Submodule.Quotient.mk z : LeeHomology kink)
  rw [card_negative_kink o] at h0
  have hne := (by decide +kernel :
    (⟨fun _ => true, fun _ => false⟩ : EnhancedState kink) ≠ ⟨fun _ => true, fun _ => true⟩ ∧
      (⟨fun _ => true, fun _ => false⟩ : EnhancedState kink).height ≠ 0 ∧
      (⟨fun _ => true, fun _ => true⟩ : EnhancedState kink).height ≠ 0)
  have hall := (by decide +kernel : ∀ y : EnhancedState kink,
    y = ⟨fun _ => true, fun _ => false⟩ ∨ y = ⟨fun _ => true, fun _ => true⟩ ∨ y.height = 0)
  have hb : ∃ w, leeDifferential kink w =
      ((z - heightPartKer kink 0 z : LinearMap.ker (leeDifferential kink)) :
        EnhancedState kink → ℚ) := by
    refine ⟨(z : EnhancedState kink → ℚ) ⟨fun _ => true, fun _ => false⟩ •
        Pi.single ⟨fun _ => false, fun _ => true⟩ 1 +
      (z : EnhancedState kink → ℚ) ⟨fun _ => true, fun _ => true⟩ •
        Pi.single ⟨fun _ => false,
          fun C => C == kink.dartCircle (fun _ => false) ((0 : Fin 1), (2 : ZMod 4))⟩ 1, ?_⟩
    rw [map_add, map_smul, map_smul, leeDifferential_kink_minus_minus,
      leeDifferential_kink_plus_minus]
    funext y
    show _ = (z : EnhancedState kink → ℚ) y -
      KhovanovB.heightPart kink 0 (z : EnhancedState kink → ℚ) y
    rw [heightPart_apply]
    rcases hall y with rfl | rfl | hy
    · simp [hne.1, hne.2.1]
    · simp [hne.1.symm, hne.2.2]
    · have h1 : y ≠ ⟨fun _ => true, fun _ => false⟩ := fun h => hne.2.1 (h ▸ hy)
      have h2 : y ≠ ⟨fun _ => true, fun _ => true⟩ := fun h => hne.2.2 (h ▸ hy)
      simp [hy, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
  have hz : (Submodule.Quotient.mk (heightPartKer kink 0 z) : LeeHomology kink) =
      Submodule.Quotient.mk z := by
    have h1 := (leeHomology_mk_eq_zero_iff kink (z - heightPartKer kink 0 z)).2 hb
    have h2 : (Submodule.Quotient.mk (z - heightPartKer kink 0 z) : LeeHomology kink) =
        Submodule.Quotient.mk z - Submodule.Quotient.mk (heightPartKer kink 0 z) := rfl
    rw [h2, sub_eq_zero] at h1
    exact h1.symm
  rw [leeHomologyPart_mk, hz] at h0
  exact h0

/-- A nonzero class of a cycle that is a combination of generators with `|v| - n₋ = i` shows that
Lee homology does not vanish in the homological degree `i`. -/
theorem leeHomologyDegree_ne_bot_of_mk_ne_zero {D : PD} (o : D.Orientation) {i : ℤ}
    (z : LinearMap.ker (leeDifferential D))
    (hz : ∀ y, (z : EnhancedState D → ℚ) y ≠ 0 →
      y.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) = i)
    (hne : (Submodule.Quotient.mk z : LeeHomology D) ≠ 0) : leeHomologyDegree D o i ≠ ⊥ := by
  intro h
  have h1 : (Submodule.Quotient.mk z : LeeHomology D) ∈ leeHomologyDegree D o i :=
    (mem_leeHomologyDegree_iff o i _).2 ⟨z, hz, rfl⟩
  rw [h] at h1
  exact hne ((Submodule.mem_bot ℚ).1 h1)

/-- Example. On the Hopf link diagram the chain `v₊ ⊗ v₊ - v₋ ⊗ v₋` of the state `00` is a
cycle. -/
theorem leeDifferential_hopf_bottom :
    Pi.single ⟨fun _ => false, fun _ => false⟩ 1 - Pi.single ⟨fun _ => false, fun _ => true⟩ 1 ∈
      LinearMap.ker (leeDifferential hopf) := by
  have hrow := (by decide +kernel : ∀ y : EnhancedState hopf,
    leeIncidence hopf ⟨fun _ => false, fun _ => false⟩ y =
      leeIncidence hopf ⟨fun _ => false, fun _ => true⟩ y)
  rw [LinearMap.mem_ker]
  funext y
  rw [map_sub, Pi.sub_apply, leeDifferential_single, leeDifferential_single, hrow y, sub_self]
  rfl

/-- Example. On the Hopf link diagram the generator `v₊ ⊗ v₊` of the state `11` is a cycle. -/
theorem leeDifferential_hopf_top :
    Pi.single ⟨fun _ => true, fun _ => false⟩ 1 ∈ LinearMap.ker (leeDifferential hopf) := by
  have hrow := (by decide +kernel : ∀ y : EnhancedState hopf,
    leeIncidence hopf ⟨fun _ => true, fun _ => false⟩ y = 0)
  rw [LinearMap.mem_ker]
  funext y
  rw [leeDifferential_single, hrow y]
  norm_num

/-- The class of the cycle `v₊ ⊗ v₊ - v₋ ⊗ v₋` of the state `00` of the Hopf link diagram is not
zero: no generator is sent to the state `00`. -/
theorem leeHomology_hopf_bottom_ne_zero :
    (Submodule.Quotient.mk ⟨_, leeDifferential_hopf_bottom⟩ : LeeHomology hopf) ≠ 0 := by
  have hcol := (by decide +kernel : ∀ x : EnhancedState hopf,
    leeIncidence hopf x ⟨fun _ => false, fun _ => false⟩ = 0)
  have hne := (by decide +kernel : (⟨fun _ => false, fun _ => false⟩ : EnhancedState hopf) ≠
    ⟨fun _ => false, fun _ => true⟩)
  rw [Ne, leeHomology_mk_eq_zero_iff]
  rintro ⟨w, hw⟩
  have h1 := congrFun hw ⟨fun _ => false, fun _ => false⟩
  rw [leeDifferential_apply] at h1
  simp only [fun x => hcol x, Int.cast_zero, mul_zero, Finset.sum_const_zero] at h1
  have h2 : ((Pi.single ⟨fun _ => false, fun _ => false⟩ 1 -
      Pi.single ⟨fun _ => false, fun _ => true⟩ 1 : EnhancedState hopf → ℚ))
        ⟨fun _ => false, fun _ => false⟩ = 1 := by
    rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, sub_zero]
  exact zero_ne_one (h1.trans h2)

/-- The class of the cycle `v₊ ⊗ v₊` of the state `11` of the Hopf link diagram is not zero:
every boundary has the same coefficients at `v₊ ⊗ v₊` and at `v₋ ⊗ v₋`. -/
theorem leeHomology_hopf_top_ne_zero :
    (Submodule.Quotient.mk ⟨_, leeDifferential_hopf_top⟩ : LeeHomology hopf) ≠ 0 := by
  have hcol := (by decide +kernel : ∀ x : EnhancedState hopf,
    leeIncidence hopf x ⟨fun _ => true, fun _ => false⟩ =
      leeIncidence hopf x ⟨fun _ => true, fun _ => true⟩)
  have hne := (by decide +kernel : (⟨fun _ => true, fun _ => true⟩ : EnhancedState hopf) ≠
    ⟨fun _ => true, fun _ => false⟩)
  rw [Ne, leeHomology_mk_eq_zero_iff]
  rintro ⟨w, hw⟩
  have h1 := congrFun hw ⟨fun _ => true, fun _ => false⟩
  have h2 := congrFun hw ⟨fun _ => true, fun _ => true⟩
  rw [leeDifferential_apply] at h1 h2
  simp only [fun x => hcol x] at h1
  rw [h2] at h1
  have h3 : (Pi.single ⟨fun _ => true, fun _ => false⟩ 1 : EnhancedState hopf → ℚ)
      ⟨fun _ => true, fun _ => true⟩ = 0 := Pi.single_eq_of_ne hne _
  have h4 : (Pi.single ⟨fun _ => true, fun _ => false⟩ 1 : EnhancedState hopf → ℚ)
      ⟨fun _ => true, fun _ => false⟩ = 1 := Pi.single_eq_same _ _
  exact zero_ne_one (h3.symm.trans (h1.trans h4))

/-- Example. For the orientation of the Hopf link diagram with two positive crossings Lee
homology does not vanish in the homological degrees `0` and `2`: there `n₋ = 0`, and the classes
are those of `v₊ ⊗ v₊ - v₋ ⊗ v₋` of the state `00` and of `v₊ ⊗ v₊` of the state `11`. -/
theorem leeHomologyDegree_hopf_ne_bot :
    leeHomologyDegree hopf hopfOrientation 0 ≠ ⊥ ∧ leeHomologyDegree hopf hopfOrientation 2 ≠ ⊥ := by
  have hn : (Finset.univ.filter fun c => hopf.sign hopfOrientation c = -1).card = 0 := by decide
  have hht := (by decide +kernel :
    (⟨fun _ => false, fun _ => false⟩ : EnhancedState hopf).height = 0 ∧
      (⟨fun _ => false, fun _ => true⟩ : EnhancedState hopf).height = 0 ∧
      (⟨fun _ => true, fun _ => false⟩ : EnhancedState hopf).height = 2)
  constructor
  · refine leeHomologyDegree_ne_bot_of_mk_ne_zero _ ⟨_, leeDifferential_hopf_bottom⟩
      (fun y hy => ?_) leeHomology_hopf_bottom_ne_zero
    rw [hn]
    have hy' : (Pi.single ⟨fun _ => false, fun _ => false⟩ 1 -
      Pi.single ⟨fun _ => false, fun _ => true⟩ 1 : EnhancedState hopf → ℚ) y ≠ 0 := hy
    by_cases h1 : y = ⟨fun _ => false, fun _ => false⟩
    · rw [h1, hht.1]
      rfl
    · by_cases h2 : y = ⟨fun _ => false, fun _ => true⟩
      · rw [h2, hht.2.1]
        rfl
      · rw [Pi.sub_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, sub_zero] at hy'
        exact absurd rfl hy'
  · refine leeHomologyDegree_ne_bot_of_mk_ne_zero _ ⟨_, leeDifferential_hopf_top⟩
      (fun y hy => ?_) leeHomology_hopf_top_ne_zero
    rw [hn]
    have hy' : (Pi.single ⟨fun _ => true, fun _ => false⟩ 1 : EnhancedState hopf → ℚ) y ≠ 0 := hy
    by_cases h1 : y = ⟨fun _ => true, fun _ => false⟩
    · rw [h1, hht.2.2]
      rfl
    · rw [Pi.single_eq_of_ne h1] at hy'
      exact absurd rfl hy'

/-- Example. For the orientation of the Hopf link diagram with two negative crossings Lee
homology does not vanish in the homological degrees `-2` and `0`: there `n₋ = 2`, and the same
two classes as for the other orientation have the degrees `0 - 2` and `2 - 2`. -/
theorem leeHomologyDegree_hopf_neg_ne_bot :
    leeHomologyDegree hopf hopfOrientationNeg (-2) ≠ ⊥ ∧
      leeHomologyDegree hopf hopfOrientationNeg 0 ≠ ⊥ := by
  have hn : (Finset.univ.filter fun c => hopf.sign hopfOrientationNeg c = -1).card = 2 := by
    decide
  have hht := (by decide +kernel :
    (⟨fun _ => false, fun _ => false⟩ : EnhancedState hopf).height = 0 ∧
      (⟨fun _ => false, fun _ => true⟩ : EnhancedState hopf).height = 0 ∧
      (⟨fun _ => true, fun _ => false⟩ : EnhancedState hopf).height = 2)
  constructor
  · refine leeHomologyDegree_ne_bot_of_mk_ne_zero _ ⟨_, leeDifferential_hopf_bottom⟩
      (fun y hy => ?_) leeHomology_hopf_bottom_ne_zero
    rw [hn]
    have hy' : (Pi.single ⟨fun _ => false, fun _ => false⟩ 1 -
      Pi.single ⟨fun _ => false, fun _ => true⟩ 1 : EnhancedState hopf → ℚ) y ≠ 0 := hy
    by_cases h1 : y = ⟨fun _ => false, fun _ => false⟩
    · rw [h1, hht.1]
      rfl
    · by_cases h2 : y = ⟨fun _ => false, fun _ => true⟩
      · rw [h2, hht.2.1]
        rfl
      · rw [Pi.sub_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, sub_zero] at hy'
        exact absurd rfl hy'
  · refine leeHomologyDegree_ne_bot_of_mk_ne_zero _ ⟨_, leeDifferential_hopf_top⟩
      (fun y hy => ?_) leeHomology_hopf_top_ne_zero
    rw [hn]
    have hy' : (Pi.single ⟨fun _ => true, fun _ => false⟩ 1 : EnhancedState hopf → ℚ) y ≠ 0 := hy
    by_cases h1 : y = ⟨fun _ => true, fun _ => false⟩
    · rw [h1, hht.2.2]
      rfl
    · rw [Pi.single_eq_of_ne h1] at hy'
      exact absurd rfl hy'

/-! ### Lee's canonical generators -/

/-- The idempotent of a colouring of the circles of a state has no coefficient at the generators
of the other states. -/
theorem leeCanonicalCycle_apply_of_state_ne {D : PD} (x y : EnhancedState D)
    (h : y.state ≠ x.state) : leeCanonicalCycle x y = 0 := by
  show LeeCube.charInv (fun s => D.Circle s) ⟨x.state, x.label⟩ ⟨y.state, y.label⟩ = 0
  unfold LeeCube.charInv
  exact Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm h)

/-- A generator `v` on the oriented resolution has `|v| = n₋`: the oriented resolution gives the
smoothing `1` exactly to the negative crossings. -/
theorem height_sub_of_state_eq_orientedState {D : PD} (o : D.Orientation) (y : EnhancedState D)
    (h : y.state = D.orientedState o) :
    y.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) = 0 := by
  have h2 : (Finset.univ.filter fun c => y.state c = true) =
      Finset.univ.filter fun c => D.sign o c = -1 := by
    ext c
    simp [h, PD.orientedState_eq_decide_sign]
  unfold EnhancedState.height
  rw [h2, sub_self]

/-- Example, after Lee's canonical generators.  For an orientation `o` of a planar diagram there
is a cycle of Lee's complex whose nonzero coefficients are exactly those at the generators of the
oriented resolution of `o`, and its class is not zero and has the homological degree `0`. -/
theorem exists_cycle_orientedState_mem_leeHomologyDegree {D : PD} (hD : D.IsPlanar)
    (o : D.Orientation) :
    ∃ z : LinearMap.ker (leeDifferential D),
      (∀ y, (z : EnhancedState D → ℚ) y ≠ 0 ↔ y.state = D.orientedState o) ∧
      (Submodule.Quotient.mk z : LeeHomology D) ≠ 0 ∧
      (Submodule.Quotient.mk z : LeeHomology D) ∈ leeHomologyDegree D o 0 := by
  obtain ⟨x, hx, hxs⟩ := hD.exists_isAlternating_state_eq o
  have hsupp : ∀ y, leeCanonicalCycle x y ≠ 0 ↔ y.state = D.orientedState o := by
    intro y
    constructor
    · intro hy
      by_contra hne
      exact hy (leeCanonicalCycle_apply_of_state_ne x y fun h => hne (h.trans hxs))
    · intro hy
      obtain ⟨s, ℓ⟩ := x
      obtain ⟨t, ε⟩ := y
      have hts : t = s := hy.trans hxs.symm
      subst hts
      exact leeCanonicalCycle_apply_ne_zero _ ℓ ε
  refine ⟨⟨leeCanonicalCycle x, LinearMap.mem_ker.2 (leeDifferential_leeCanonicalCycle hD hx)⟩,
    hsupp, ?_, ?_⟩
  · rw [← leeCanonical_eq_mk hD ⟨x, hx⟩]
    exact leeCanonical_ne_zero hD ⟨x, hx⟩
  · exact (mem_leeHomologyDegree_iff o 0 _).2 ⟨_, fun y hy =>
      height_sub_of_state_eq_orientedState o y ((hsupp y).1 hy), rfl⟩

/-- Value. For a planar diagram with any orientation, Lee homology does not vanish in the
homological degree `0`: it contains the class of a cycle on the oriented resolution. -/
theorem leeHomologyDegree_zero_ne_bot {D : PD} (hD : D.IsPlanar) (o : D.Orientation) :
    leeHomologyDegree D o 0 ≠ ⊥ := by
  obtain ⟨z, -, hne, hmem⟩ := exists_cycle_orientedState_mem_leeHomologyDegree hD o
  intro h
  rw [h] at hmem
  exact hne ((Submodule.mem_bot ℚ).1 hmem)

/-- Value. Lee homology of a knot: for a planar diagram with one component and any of its
orientations, Lee homology lies in the homological degree `0`, where it has dimension `2`, and
it vanishes in every other degree. -/
theorem leeHomologyDegree_of_numComponents_eq_one {D : PD} (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) (o : D.Orientation) :
    leeHomologyDegree D o 0 = ⊤ ∧ Module.finrank ℚ (leeHomologyDegree D o 0) = 2 ∧
      ∀ i : ℤ, i ≠ 0 → leeHomologyDegree D o i = ⊥ := by
  obtain ⟨x, hx, hxs⟩ := hD.exists_isAlternating_state_eq o
  -- the second alternating enhanced state: the two colours exchanged on all the circles
  have hu : ∀ d : D.Dart, (fun _ : D.Edge => true) (D.edgeOf (D.rot d)) =
      (fun _ : D.Edge => true) (D.edgeOf d) := fun _ => rfl
  have hx' : (x.conj fun _ => true).IsAlternating := hx.conj hu
  obtain ⟨e⟩ := CubeDegree.nonempty_edge_of_numComponents_eq_one h1
  have hne : (⟨x.conj fun _ => true, hx'⟩ : {x : EnhancedState D // x.IsAlternating}) ≠
      ⟨x, hx⟩ := by
    intro h
    have h2 := EnhancedState.colour_conj (u := fun _ => true) hu x e
    have h3 : (x.conj fun _ => true) = x := congrArg Subtype.val h
    rw [h3] at h2
    revert h2
    cases x.colour e <;> simp
  obtain ⟨x'', -, huniq⟩ :=
    (Nat.card_eq_two_iff' (⟨x, hx⟩ : {x : EnhancedState D // x.IsAlternating})).1
      (by rw [Nat.card_eq_fintype_card]; exact card_isAlternating_of_numComponents_eq_one hD h1)
  have hstate : ∀ y : {x : EnhancedState D // x.IsAlternating},
      y.1.state = D.orientedState o := by
    intro y
    by_cases hy : y = ⟨x, hx⟩
    · rw [hy]
      exact hxs
    · rw [(huniq y hy).trans (huniq _ hne).symm]
      exact hxs
  have hmem : ∀ y : {x : EnhancedState D // x.IsAlternating},
      leeCanonical hD y ∈ leeHomologyDegree D o 0 := by
    intro y
    rw [leeCanonical_eq_mk hD y]
    refine (mem_leeHomologyDegree_iff o 0 _).2 ⟨_, fun w hw => ?_, rfl⟩
    refine height_sub_of_state_eq_orientedState o w ?_
    by_contra hne'
    exact hw (leeCanonicalCycle_apply_of_state_ne y.1 w fun h => hne' (h.trans (hstate y)))
  have htop : leeHomologyDegree D o 0 = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    rw [eq_sum_leeCanonical hD v]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (hmem y)
  refine ⟨htop, ?_, fun i hi => ?_⟩
  · rw [htop, finrank_top, finrank_leeHomology_of_isPlanar hD, h1, pow_one]
  · have h2 := (leeHomologyDegree_isInternal D o).submodule_iSupIndep.pairwiseDisjoint hi
    have h3 : leeHomologyDegree D o i ⊓ leeHomologyDegree D o 0 = ⊥ := h2.eq_bot
    rwa [htop, inf_top_eq] at h3

/-! ### The signs of the edges -/

/-- **The choice of signs is harmless.**  Let `sgn` be any signs on the edges of the cube of
smoothings whose two products around every square are opposite.  Then the complex built from
Lee's maps with the signs `sgn` is isomorphic to Lee's complex: multiplying every generator by a
sign that depends on its state only carries one differential to the other. -/
theorem exists_linearEquiv_of_signs (D : PD) (sgn : D.State → D.Crossing → ℤ)
    (h1 : ∀ s c, sgn s c * sgn s c = 1)
    (hanti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      sgn s c * sgn (Function.update s c true) c' =
        -(sgn s c' * sgn (Function.update s c' true) c)) :
    ∃ e : (EnhancedState D → ℚ) ≃ₗ[ℚ] (EnhancedState D → ℚ), ∀ v,
      Matrix.vecMulLinear (Matrix.of fun x y : EnhancedState D =>
        ((∑ c, sgn x.state c * edgeIncidence leeMulCoeff leeComulCoeff D c x y : ℤ) : ℚ)) (e v) =
      e (leeDifferential D v) := by
  obtain ⟨η, hη, hgauge⟩ := CubeGauge.exists_gauge sgn h1 hanti
  have hηq : ∀ s, (η s : ℚ) * (η s : ℚ) = 1 := fun s => by exact_mod_cast hη s
  have key : ∀ x y : EnhancedState D,
      ∑ c, sgn x.state c * edgeIncidence leeMulCoeff leeComulCoeff D c x y =
        η x.state * leeIncidence D x y * η y.state := by
    intro x y
    unfold leeIncidence cubeIncidence
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h0 : edgeIncidence leeMulCoeff leeComulCoeff D c x y = 0
    · rw [h0, mul_zero, mul_zero, mul_zero, zero_mul]
    · have hc : x.state c = false ∧ y.state = Function.update x.state c true := by
        by_contra hno
        apply h0
        unfold edgeIncidence
        rw [if_neg fun h => hno ⟨h.1, h.2.1⟩]
      rw [hgauge x.state c hc.1, hc.2]
      show _ = η x.state * ((-1) ^ _ * _) * _
      unfold CubeCommutes.edgeSign
      ring
  let e : (EnhancedState D → ℚ) ≃ₗ[ℚ] (EnhancedState D → ℚ) :=
    { toFun := fun v x => (η x.state : ℚ) * v x
      invFun := fun v x => (η x.state : ℚ) * v x
      map_add' := fun v w => funext fun x => mul_add _ _ _
      map_smul' := fun r v => funext fun x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
      left_inv := fun v => funext fun x => by
        show (η x.state : ℚ) * ((η x.state : ℚ) * v x) = v x
        rw [← mul_assoc, hηq, one_mul]
      right_inv := fun v => funext fun x => by
        show (η x.state : ℚ) * ((η x.state : ℚ) * v x) = v x
        rw [← mul_assoc, hηq, one_mul] }
  refine ⟨e, fun v => funext fun y => ?_⟩
  show ∑ x, (η x.state : ℚ) * v x *
      ((∑ c, sgn x.state c * edgeIncidence leeMulCoeff leeComulCoeff D c x y : ℤ) : ℚ) =
    (η y.state : ℚ) * ∑ x, v x * (leeIncidence D x y : ℚ)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [key x y]
  push_cast
  linear_combination (v x * (leeIncidence D x y : ℚ) * (η y.state : ℚ)) * hηq x.state

/-! ### Lee's canonical generators in the basis `a`, `b` -/

/-- The chain of Lee's complex on the state `s` which is the tensor product, over the circles of
the smoothing, of Lee's vector `a = v₋ + v₊` on the circles that `κ` labels `false` and of
`b = v₋ - v₊` on the circles that `κ` labels `true`, written on the generators of `s`.  When the
two circles through the two arcs of the smoothing at every crossing carry different vectors, it
is one of Lee's canonical generators. -/
def canonicalChain {D : PD} (s : D.State) (κ : D.Circle s → Bool) : EnhancedState D → ℚ :=
  ∑ ε : D.Circle s → Bool,
    (∏ C, (((if κ C then vecB else vecA) (ε C) : ℤ) : ℚ)) • Pi.single (⟨s, ε⟩ : EnhancedState D) 1

/-- Property. The coefficients of the chain `canonicalChain s κ`: at the generator of the state
`s` with the labels `ε` it is the product over the circles of the coefficient of `ε C` in `a`
(which is `1` for `v₊` and for `v₋`) or in `b` (which is `-1` for `v₊` and `1` for `v₋`), and at
the generators of the other states it is zero. -/
theorem leeCanonical_chain_apply {D : PD} (s : D.State) (κ : D.Circle s → Bool) :
    (∀ ε : D.Circle s → Bool, canonicalChain s κ ⟨s, ε⟩ =
      ∏ C, if κ C = true ∧ ε C = false then (-1 : ℚ) else 1) ∧
      ∀ y : EnhancedState D, y.state ≠ s → canonicalChain s κ y = 0 := by
  constructor
  · intro η
    unfold canonicalChain
    rw [Finset.sum_apply, Finset.sum_eq_single η]
    · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      refine Finset.prod_congr rfl fun C _ => ?_
      cases κ C <;> cases η C <;> norm_num [vecA, vecB]
    · intro ε _ hε
      have hne : (⟨s, η⟩ : EnhancedState D) ≠ ⟨s, ε⟩ := fun h => hε (by
        injection h with _ h2
        exact h2.symm)
      rw [Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro y hy
    unfold canonicalChain
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun ε _ => ?_
    have hne : y ≠ ⟨s, ε⟩ := fun h => hy (congrArg EnhancedState.state h)
    rw [Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero]

/-- The scalar by which `canonicalChain s κ` differs from the idempotent of the colouring `κ`:
the idempotents of `ℚ[x] / (x² - 1)` are `a / 2` and `-b / 2`. -/
def canonicalScale {D : PD} (s : D.State) (κ : D.Circle s → Bool) : ℚ :=
  ∏ C, if κ C then (-2 : ℚ) else 2

/-- The scalar `canonicalScale s κ` is not zero. -/
theorem canonicalScale_ne_zero {D : PD} (s : D.State) (κ : D.Circle s → Bool) :
    canonicalScale s κ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun C _ => by split_ifs <;> norm_num

/-- The chain `canonicalChain s κ` is a nonzero multiple of the idempotent of the colouring `κ`
of the circles of `s`. -/
theorem canonicalChain_eq_smul {D : PD} (s : D.State) (κ : D.Circle s → Bool) :
    canonicalChain s κ = canonicalScale s κ • leeCanonicalCycle (⟨s, κ⟩ : EnhancedState D) := by
  funext y
  obtain ⟨t, η⟩ := y
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hts : t = s
  · subst hts
    rw [(leeCanonical_chain_apply t κ).1 η]
    have h1 : leeCanonicalCycle (⟨t, κ⟩ : EnhancedState D) ⟨t, η⟩ =
        ((2 : ℚ) ^ Fintype.card (D.Circle t))⁻¹ * LeeCube.chi η κ := by
      show LeeCube.charInv (fun s => D.Circle s) ⟨t, κ⟩ ⟨t, η⟩ = _
      unfold LeeCube.charInv
      rw [Matrix.blockDiagonal'_apply_eq]
      rfl
    rw [h1]
    unfold canonicalScale LeeCube.chi
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_inv_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun C _ => ?_
    cases κ C <;> cases η C <;> norm_num [LeeCube.sg]
  · rw [(leeCanonical_chain_apply s κ).2 ⟨t, η⟩ hts,
      leeCanonicalCycle_apply_of_state_ne (⟨s, κ⟩ : EnhancedState D) ⟨t, η⟩ hts, mul_zero]

/-- Example (Lee's canonical generators are cycles).  On a planar diagram, a chain which carries
one of Lee's vectors `a`, `b` on every circle of a smoothing, and different vectors on the two
circles through the two arcs of the smoothing at every crossing, is a cycle of `d′`. -/
theorem leeCanonical_isCycle {D : PD} (hD : D.IsPlanar) (s : D.State) (κ : D.Circle s → Bool)
    (hκ : ∀ c : D.Crossing, κ (D.dartCircle s (c, 0)) ≠ κ (D.dartCircle s (c, 2))) :
    leeDifferential D (canonicalChain s κ) = 0 := by
  rw [canonicalChain_eq_smul, map_smul,
    leeDifferential_leeCanonicalCycle hD (x := (⟨s, κ⟩ : EnhancedState D)) hκ, smul_zero]

/-- The class of the chain `canonicalChain` of an alternating labelling is a nonzero multiple of
the class of the idempotent of the labelling. -/
theorem mk_canonicalChain {D : PD} (hD : D.IsPlanar)
    (x : {x : EnhancedState D // x.IsAlternating}) (z : LinearMap.ker (leeDifferential D))
    (hz : (z : EnhancedState D → ℚ) = canonicalChain x.1.state x.1.label) :
    (Submodule.Quotient.mk z : LeeHomology D) =
      canonicalScale x.1.state x.1.label • leeCanonical hD x := by
  rw [leeCanonical_eq_mk hD x, ← Submodule.Quotient.mk_smul]
  congr 1
  apply Subtype.ext
  rw [hz, canonicalChain_eq_smul]
  rfl

/-- Value (Lee's theorem through her generators).  For a planar diagram, the classes of the
chains that carry `a` or `b` on every circle of a smoothing, with different vectors on the two
circles through the two arcs of the smoothing at every crossing, form a basis of
`LeeHomology D`: every class is the class of a combination of these chains, with unique
coefficients. -/
theorem leeCanonical_basis {D : PD} (hD : D.IsPlanar) (v : LeeHomology D) :
    ∃! c : {x : EnhancedState D // ∀ k : D.Crossing,
        x.label (D.dartCircle x.state (k, 0)) ≠ x.label (D.dartCircle x.state (k, 2))} → ℚ,
      ∃ z : LinearMap.ker (leeDifferential D),
        (z : EnhancedState D → ℚ) = ∑ x, c x • canonicalChain x.1.state x.1.label ∧
          (Submodule.Quotient.mk z : LeeHomology D) = v := by
  have hcyc : ∀ c : {x : EnhancedState D // x.IsAlternating} → ℚ,
      (∑ x, c x • canonicalChain x.1.state x.1.label) ∈ LinearMap.ker (leeDifferential D) :=
    fun c => Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _
      (LinearMap.mem_ker.2 (leeCanonical_isCycle hD x.1.state x.1.label x.2))
  have hcoord : ∀ (c : {x : EnhancedState D // x.IsAlternating} → ℚ)
      (z : LinearMap.ker (leeDifferential D)),
      (z : EnhancedState D → ℚ) = ∑ x, c x • canonicalChain x.1.state x.1.label →
      ∀ y, leeCoordEquiv hD (Submodule.Quotient.mk z : LeeHomology D) y =
        c y * canonicalScale y.1.state y.1.label := by
    intro c z hz y
    rw [leeCoordEquiv_mk, hz, map_sum, Finset.sum_eq_single y]
    · rw [map_smul, canonicalChain_eq_smul, map_smul, leeCoord_leeCanonicalCycle, if_pos rfl,
        smul_eq_mul, smul_eq_mul, mul_one]
    · intro x _ hx
      rw [map_smul, canonicalChain_eq_smul, map_smul, leeCoord_leeCanonicalCycle,
        if_neg fun h => hx (Subtype.ext h).symm, smul_zero, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  refine ⟨fun x => leeCoordEquiv hD v x / canonicalScale x.1.state x.1.label,
    ⟨⟨_, hcyc _⟩, rfl, ?_⟩, ?_⟩
  · apply (leeCoordEquiv hD).injective
    funext y
    rw [hcoord _ ⟨_, hcyc _⟩ rfl y, div_mul_cancel₀ _ (canonicalScale_ne_zero _ _)]
  · rintro c ⟨z, hz, rfl⟩
    funext y
    rw [hcoord c z hz y, mul_div_cancel_right₀ _ (canonicalScale_ne_zero _ _)]

/-- Value. The canonical generators of a planar diagram with `n` components are `2 ^ n` in
number, as many as the orientations of the link, and this is the dimension of `LeeHomology D`. -/
theorem leeCanonical_card {D : PD} (hD : D.IsPlanar) :
    Module.finrank ℚ (LeeHomology D) = Fintype.card {x : EnhancedState D // ∀ k : D.Crossing,
        x.label (D.dartCircle x.state (k, 0)) ≠ x.label (D.dartCircle x.state (k, 2))} ∧
      Fintype.card {x : EnhancedState D // ∀ k : D.Crossing,
        x.label (D.dartCircle x.state (k, 0)) ≠ x.label (D.dartCircle x.state (k, 2))} =
          2 ^ D.numComponentsB := by
  have h1 : Module.finrank ℚ (LeeHomology D) =
      Fintype.card {x : EnhancedState D // x.IsAlternating} := by
    rw [(leeCoordEquiv hD).finrank_eq, Module.finrank_fintype_fun_eq_card]
  exact ⟨h1, h1.symm.trans (finrank_leeHomology_of_isPlanar hD)⟩

/-- Example (the canonical generator of an orientation).  For every orientation `o` of a planar
diagram the circles of the oriented resolution can be labelled by `a` and `b` so that the two
circles through the two arcs of the smoothing at every crossing get different vectors, as in
Corollary 2.5 of the source; the chain with these labels is a cycle of `d′`, and its class is not
zero and has the homological degree `0`. -/
theorem leeCanonical_orientedState {D : PD} (hD : D.IsPlanar) (o : D.Orientation) :
    ∃ κ : D.Circle (D.orientedState o) → Bool,
      (∀ c : D.Crossing, κ (D.dartCircle (D.orientedState o) (c, 0)) ≠
        κ (D.dartCircle (D.orientedState o) (c, 2))) ∧
      ∃ z : LinearMap.ker (leeDifferential D),
        (z : EnhancedState D → ℚ) = canonicalChain (D.orientedState o) κ ∧
          (Submodule.Quotient.mk z : LeeHomology D) ≠ 0 ∧
          (Submodule.Quotient.mk z : LeeHomology D) ∈ leeHomologyDegree D o 0 := by
  obtain ⟨x, hx, hxs⟩ := hD.exists_isAlternating_state_eq o
  obtain ⟨s, κ⟩ := x
  have hs : s = D.orientedState o := hxs
  subst hs
  refine ⟨κ, hx, ⟨canonicalChain _ κ, LinearMap.mem_ker.2 (leeCanonical_isCycle hD _ κ hx)⟩,
    rfl, ?_, ?_⟩
  · rw [mk_canonicalChain hD ⟨⟨_, κ⟩, hx⟩ _ rfl]
    exact smul_ne_zero (canonicalScale_ne_zero _ _) (leeCanonical_ne_zero hD _)
  · refine (mem_leeHomologyDegree_iff o 0 _).2 ⟨_, fun y hy => ?_, rfl⟩
    refine height_sub_of_state_eq_orientedState o y ?_
    by_contra hne
    exact hy ((leeCanonical_chain_apply (D.orientedState o) κ).2 y hne)

/-- Value (a knot has the two canonical generators `s_o` and `s_ō`).  For a planar diagram with
one component, let the circles of the oriented resolution be labelled by `a` and `b`, the two
circles through the two arcs of the smoothing at every crossing getting different vectors.  Then
the class of the chain with these labels and the class of the chain with `a` and `b` exchanged
form a basis of `LeeHomology D`: every class is the class of a combination of the two chains,
with unique coefficients. -/
theorem leeCanonical_knot_basis {D : PD} (hD : D.IsPlanar) (h1 : D.numComponentsB = 1)
    (o : D.Orientation) (κ : D.Circle (D.orientedState o) → Bool)
    (hκ : ∀ c : D.Crossing, κ (D.dartCircle (D.orientedState o) (c, 0)) ≠
      κ (D.dartCircle (D.orientedState o) (c, 2)))
    (v : LeeHomology D) :
    ∃! pq : ℚ × ℚ, ∃ z : LinearMap.ker (leeDifferential D),
      (z : EnhancedState D → ℚ) = pq.1 • canonicalChain (D.orientedState o) κ +
        pq.2 • canonicalChain (D.orientedState o) (fun C => !κ C) ∧
      (Submodule.Quotient.mk z : LeeHomology D) = v := by
  have hκ' : ∀ c : D.Crossing, (fun C => !κ C) (D.dartCircle (D.orientedState o) (c, 0)) ≠
      (fun C => !κ C) (D.dartCircle (D.orientedState o) (c, 2)) := fun c h =>
    hκ c (Bool.not_inj h)
  let x₁ : {x : EnhancedState D // x.IsAlternating} := ⟨⟨D.orientedState o, κ⟩, hκ⟩
  let x₂ : {x : EnhancedState D // x.IsAlternating} := ⟨⟨D.orientedState o, fun C => !κ C⟩, hκ'⟩
  obtain ⟨e⟩ := CubeDegree.nonempty_edge_of_numComponents_eq_one h1
  have hne : x₁ ≠ x₂ := by
    intro h
    have h2 : κ = fun C => !κ C := by
      have h3 := congrArg Subtype.val h
      injection h3
    have h4 := congrFun h2 (D.circleOf (D.orientedState o) e)
    revert h4
    cases κ (D.circleOf (D.orientedState o) e) <;> simp
  have hall : ∀ y : {x : EnhancedState D // x.IsAlternating}, y ≠ x₁ ∧ y ≠ x₂ → False := by
    rintro y ⟨hy1, hy2⟩
    have h3 : 2 < (Finset.univ : Finset {x : EnhancedState D // x.IsAlternating}).card :=
      Finset.two_lt_card.2 ⟨x₁, Finset.mem_univ _, x₂, Finset.mem_univ _, y, Finset.mem_univ _,
        hne, hy1.symm, hy2.symm⟩
    rw [Finset.card_univ, card_isAlternating_of_numComponents_eq_one hD h1] at h3
    exact lt_irrefl _ h3
  have hsum : ∀ c : {x : EnhancedState D // x.IsAlternating} → ℚ,
      ∑ x, c x • canonicalChain x.1.state x.1.label =
        c x₁ • canonicalChain (D.orientedState o) κ +
          c x₂ • canonicalChain (D.orientedState o) (fun C => !κ C) := fun c =>
    Fintype.sum_eq_add x₁ x₂ hne fun y hy => (hall y hy).elim
  obtain ⟨c, ⟨z, hz, hv⟩, huniq⟩ := leeCanonical_basis hD v
  refine ⟨(c x₁, c x₂), ⟨z, hz.trans (hsum c), hv⟩, ?_⟩
  rintro ⟨p, q⟩ ⟨z', hz', hv'⟩
  have hs' : ∑ x : {x : EnhancedState D // x.IsAlternating},
      (if x = x₁ then p else q) • canonicalChain x.1.state x.1.label =
        p • canonicalChain (D.orientedState o) κ +
          q • canonicalChain (D.orientedState o) (fun C => !κ C) := by
    rw [hsum fun x => if x = x₁ then p else q, if_pos rfl, if_neg hne.symm]
  have hc : (fun x : {x : EnhancedState D // x.IsAlternating} => if x = x₁ then p else q) = c :=
    huniq _ ⟨z', hz'.trans hs'.symm, hv'⟩
  rw [← hc]
  exact Prod.ext (if_pos rfl).symm (if_neg hne.symm).symm

/-! ### Reidemeister moves and the canonical generators -/

/-- Property (after Proposition 2.3 of the source).  Let the plane diagrams `D` and `D'` differ
by one Reidemeister move, of any oriented form and in either direction, and let the oriented
codes `(P, o)` and `(P', o')` be codes of `D` and of `D'`.  Then some isomorphism of the Lee
homologies of the two codes sends the class of every canonical generator of `P`, that is of every
chain that carries `a` or `b` on the circles of a smoothing with different vectors on the two
circles at every crossing, to a nonzero multiple of the class of a canonical generator of `P'`,
and it sends the class of some canonical generator on the oriented resolution of `o` to a nonzero
multiple of the class of one on the oriented resolution of `o'`.  The isomorphism is the one
built in the lemma library from the cancellations of the move; it is not shown here to be the
map that Lee writes down for the move. -/
theorem reidemeister_leeCanonical {n : ℕ} {D D' : PlaneDiagram n}
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} (h : D.IsOrientedMove τ D')
    {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} (hP : P.Presents o D)
    (hP' : P'.Presents o' D') :
    ∃ Φ : LeeHomology P ≃ₗ[ℚ] LeeHomology P',
      (∀ (s : P.State) (κ : P.Circle s → Bool),
        (∀ c : P.Crossing, κ (P.dartCircle s (c, 0)) ≠ κ (P.dartCircle s (c, 2))) →
        ∃ (s' : P'.State) (κ' : P'.Circle s' → Bool) (r : ℚ)
          (z : LinearMap.ker (leeDifferential P)) (z' : LinearMap.ker (leeDifferential P')),
          (∀ c : P'.Crossing, κ' (P'.dartCircle s' (c, 0)) ≠ κ' (P'.dartCircle s' (c, 2))) ∧
            r ≠ 0 ∧ (z : EnhancedState P → ℚ) = canonicalChain s κ ∧
            (z' : EnhancedState P' → ℚ) = canonicalChain s' κ' ∧
            Φ (Submodule.Quotient.mk z) = r • (Submodule.Quotient.mk z' : LeeHomology P')) ∧
      ∃ (κ : P.Circle (P.orientedState o) → Bool) (κ' : P'.Circle (P'.orientedState o') → Bool)
        (r : ℚ) (z : LinearMap.ker (leeDifferential P))
        (z' : LinearMap.ker (leeDifferential P')),
        (∀ c : P.Crossing, κ (P.dartCircle (P.orientedState o) (c, 0)) ≠
          κ (P.dartCircle (P.orientedState o) (c, 2))) ∧
        (∀ c : P'.Crossing, κ' (P'.dartCircle (P'.orientedState o') (c, 0)) ≠
          κ' (P'.dartCircle (P'.orientedState o') (c, 2))) ∧
        r ≠ 0 ∧ (z : EnhancedState P → ℚ) = canonicalChain (P.orientedState o) κ ∧
          (z' : EnhancedState P' → ℚ) = canonicalChain (P'.orientedState o') κ' ∧
          Φ (Submodule.Quotient.mk z) = r • (Submodule.Quotient.mk z' : LeeHomology P') := by
  -- labelled codes of the two diagrams, the components labelled by the curves
  obtain ⟨comp, par, hm⟩ := hP
  obtain ⟨comp', par', hm'⟩ := hP'
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  obtain ⟨e', he'⟩ := hm'.exists_componentEquiv
  let X : PD.LabelledCode (Fin n) := ⟨P, o, e, e.injective⟩
  let Y : PD.LabelledCode (Fin n) := ⟨P', o', e', e'.injective⟩
  have hX : D.IsCodeOf (id : Fin n → Fin n) X :=
    ⟨comp, par, hm, fun d => he d, e.surjective.range_eq.trans Set.range_id.symm⟩
  have hY : D'.IsCodeOf (id : Fin n → Fin n) Y :=
    ⟨comp', par', hm', fun d => he' d, e'.surjective.range_eq.trans Set.range_id.symm⟩
  have hstep : PD.IsTrackedStep X Y := hX.isTrackedStep hY (Or.inr ⟨τ, h⟩)
  obtain ⟨Φ, γ, -, -, ⟨β, hβ, -⟩, x₀, y₀, c₀, hx₀, hy₀, hc₀, hΦ₀⟩ :=
    exists_isMonomialAlong_of_isTrackedStep hstep
  have hPl : P.IsPlanar := hstep.1
  have hPl' : P'.IsPlanar := hstep.2.1
  -- the image of the class of the chain of an alternating labelling
  have key : ∀ (x : {x : EnhancedState P // x.IsAlternating})
      (y : {y : EnhancedState P' // y.IsAlternating}) (c : ℚ), c ≠ 0 →
      Φ (leeCanonical hPl x) = c • leeCanonical hPl' y →
      ∃ (r : ℚ) (z : LinearMap.ker (leeDifferential P))
        (z' : LinearMap.ker (leeDifferential P')),
        r ≠ 0 ∧ (z : EnhancedState P → ℚ) = canonicalChain x.1.state x.1.label ∧
          (z' : EnhancedState P' → ℚ) = canonicalChain y.1.state y.1.label ∧
          Φ (Submodule.Quotient.mk z) = r • (Submodule.Quotient.mk z' : LeeHomology P') := by
    intro x y c hc hΦ
    refine ⟨canonicalScale x.1.state x.1.label * c / canonicalScale y.1.state y.1.label,
      ⟨_, LinearMap.mem_ker.2 (leeCanonical_isCycle hPl x.1.state x.1.label x.2)⟩,
      ⟨_, LinearMap.mem_ker.2 (leeCanonical_isCycle hPl' y.1.state y.1.label y.2)⟩,
      div_ne_zero (mul_ne_zero (canonicalScale_ne_zero _ _) hc) (canonicalScale_ne_zero _ _),
      rfl, rfl, ?_⟩
    rw [mk_canonicalChain hPl x _ rfl, mk_canonicalChain hPl' y _ rfl, map_smul, hΦ, smul_smul,
      smul_smul, div_mul_cancel₀ _ (canonicalScale_ne_zero _ _)]
  refine ⟨Φ, fun s κ hκ => ?_, ?_⟩
  · obtain ⟨c, hc, hΦ⟩ := hβ ⟨⟨s, κ⟩, hκ⟩
    obtain ⟨r, z, z', hr, hz, hz', hzz⟩ := key ⟨⟨s, κ⟩, hκ⟩ (β ⟨⟨s, κ⟩, hκ⟩) c hc hΦ
    exact ⟨_, _, r, z, z', (β ⟨⟨s, κ⟩, hκ⟩).2, hr, hz, hz', hzz⟩
  · obtain ⟨r, z, z', hr, hz, hz', hzz⟩ := key x₀ y₀ c₀ hc₀ hΦ₀
    obtain ⟨⟨s, κ⟩, hx⟩ := x₀
    obtain ⟨⟨s', κ'⟩, hy⟩ := y₀
    have hs : s = P.orientedState o := hx₀
    have hs' : s' = P'.orientedState o' := hy₀
    subst hs
    subst hs'
    exact ⟨κ, κ', r, z, z', hx, hy, hr, hz, hz', hzz⟩

end LeeSanity

end KhovanovB
