/-
Tests for Lee's map `Φ` on the Khovanov chains of a link diagram.
-/
import Canon.Khovanov.LeePhi
import Canon.Khovanov.Lee
import Canon.Khovanov.Homology
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.Lee.PlanarCube
import Canon.Topology.Knot.Khovanov.Lee

/-!
# Tests for Lee's map `Φ`

* the values of the source on the two diagrams of the unknot with one crossing: on `kink`, whose
  edge is a merge, `Φ` is `m^Φ` (`x ⊗ x ↦ 1`, zero on the other generators), and on `kinkNeg`,
  whose edge is a split, `Φ` is `Δ^Φ` (`x ↦ 1 ⊗ 1`, `1 ↦ 0`); `Φ` vanishes on the diagrams
  without crossings;
* `Φ` and the differentials: Lee's differential is the Khovanov differential plus `Φ`; `Φ` is
  neither zero nor one of the two differentials; `Φ` has the bidegree `(1, 4)`, also for the
  bigrading of an oriented diagram, which is the source's setting and differs by the shifts by
  the numbers of positive and negative crossings; `Φ ∘ Φ = 0` and `Φ` anticommutes with the
  Khovanov differential;
* the signs of the edge maps, on the Hopf link;
* the separating value of the source: on the left-handed trefoil `Φ` of the cycle `x ⊗ x ⊗ x`
  of bidegree `(-3, -9)` is the sum of three generators, a Khovanov cycle of bidegree `(-2, -5)`
  that is not a Khovanov boundary;
* the maps `m^Φ` and `Δ^Φ`, `Khovanov.Lee.mulPhi` and `Khovanov.Lee.comulPhi`,
  on dual numbers, are the edge maps of `Φ` on `kink` and on `kinkNeg`.

In the codes `kink` and `kinkNeg` of the unknot the two arcs of a smoothing of the crossing pass
through the darts `(0, 0)` and `(0, 2)`.  The state `0` of `kink` has two circles and its state
`1` has one; for `kinkNeg` it is the other way round.
-/

namespace KhovanovB

namespace LeePhiSanity

open Diagram Diagram.Example
open scoped TensorProduct

/-! ### Coordinates -/

/-- `Φ` in coordinates: the coefficient of `y` in `Φ v` is the sum of the coefficients of `v`
times the entries of the matrix of `Φ`. -/
theorem leePhi_apply (D : PD) (v : EnhancedState D → ℚ) (y : EnhancedState D) :
    leePhi D v y = ∑ x, v x * (cubeIncidence phiMulCoeff phiComulCoeff D x y : ℚ) :=
  rfl

/-- The coefficient of the generator `y` in `Φ` of the generator `x` is the entry at `x`, `y` of
the matrix of the cube of smoothings for the structure constants of `m^Φ` and `Δ^Φ`. -/
theorem leePhi_single (D : PD) (x y : EnhancedState D) :
    leePhi D (Pi.single x 1) y = (cubeIncidence phiMulCoeff phiComulCoeff D x y : ℚ) := by
  rw [leePhi_apply, Finset.sum_eq_single x]
  · simp
  · intro z _ hz
    simp [hz]
  · simp

/-- A chain is determined by its values: `Φ` of a generator, given entry by entry. -/
theorem leePhi_single_eq (D : PD) (x : EnhancedState D) (v : EnhancedState D → ℤ)
    (h : ∀ y, cubeIncidence phiMulCoeff phiComulCoeff D x y = v y) :
    leePhi D (Pi.single x 1) = fun y => (v y : ℚ) := by
  funext y
  rw [leePhi_single, h]

/-! ### The maps `m^Φ` and `Δ^Φ` on the two diagrams of the unknot with one crossing -/

/-- Value of the source. On `kink`, whose edge is a merge, `Φ(x ⊗ x) = 1`: this is
`m^Φ(x ⊗ x) = 1`. -/
theorem leePhi_kink_x_x :
    leePhi kink (Pi.single ⟨fun _ => false, fun _ => true⟩ 1) =
      Pi.single ⟨fun _ => true, fun _ => false⟩ 1 := by
  rw [leePhi_single_eq kink _ (fun y => if y = ⟨fun _ => true, fun _ => false⟩ then 1 else 0)
    (by decide)]
  funext y
  by_cases hy : y = ⟨fun _ => true, fun _ => false⟩ <;> simp [hy]

/-- On `kink`, `Φ(1 ⊗ 1) = 0`: `m^Φ` vanishes on `1 ⊗ 1`. -/
theorem leePhi_kink_one_one :
    leePhi kink (Pi.single ⟨fun _ => false, fun _ => false⟩ 1) = 0 := by
  rw [leePhi_single_eq kink _ (fun _ => 0) (by decide)]
  funext y
  simp

/-- On `kink`, `Φ(x ⊗ 1) = 0` and `Φ(1 ⊗ x) = 0`, with `x` on the circle through the dart `(0, 0)`
and on the circle through the dart `(0, 2)`: `m^Φ` vanishes on `x ⊗ 1` and on `1 ⊗ x`. -/
theorem leePhi_kink_x_one :
    leePhi kink (Pi.single ⟨fun _ => false,
        fun C => C == kink.dartCircle (fun _ => false) ((0 : Fin 1), (0 : ZMod 4))⟩ 1) = 0 ∧
      leePhi kink (Pi.single ⟨fun _ => false,
        fun C => C == kink.dartCircle (fun _ => false) ((0 : Fin 1), (2 : ZMod 4))⟩ 1) = 0 := by
  constructor
  · rw [leePhi_single_eq kink _ (fun _ => 0) (by decide)]
    funext y
    simp
  · rw [leePhi_single_eq kink _ (fun _ => 0) (by decide)]
    funext y
    simp

/-- Value of the source. On `kinkNeg`, whose edge is a split, `Φ(x) = 1 ⊗ 1`: this is
`Δ^Φ(x) = 1 ⊗ 1`. -/
theorem leePhi_kinkNeg_x :
    leePhi kinkNeg (Pi.single ⟨fun _ => false, fun _ => true⟩ 1) =
      Pi.single ⟨fun _ => true, fun _ => false⟩ 1 := by
  rw [leePhi_single_eq kinkNeg _ (fun y => if y = ⟨fun _ => true, fun _ => false⟩ then 1 else 0)
    (by decide)]
  funext y
  by_cases hy : y = ⟨fun _ => true, fun _ => false⟩ <;> simp [hy]

/-- On `kinkNeg`, `Φ(1) = 0`: this is `Δ^Φ(1) = 0`. -/
theorem leePhi_kinkNeg_one :
    leePhi kinkNeg (Pi.single ⟨fun _ => false, fun _ => false⟩ 1) = 0 := by
  rw [leePhi_single_eq kinkNeg _ (fun _ => 0) (by decide)]
  funext y
  simp

/-- `Φ` of a diagram without crossings vanishes: its cube has no edge. -/
theorem leePhi_unlink (k : ℕ) : leePhi (unlink k) = 0 := by
  refine LinearMap.ext fun v => funext fun y => ?_
  rw [leePhi_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  have h0 : cubeIncidence phiMulCoeff phiComulCoeff (unlink k) x y = 0 := by
    unfold cubeIncidence
    exact Finset.sum_eq_zero fun (c : Fin 0) _ => c.elim0
  rw [h0]
  norm_num

/-! ### `Φ` and the differentials -/

/-- The coefficient of the generator `y` in the Khovanov differential of the generator `x`. -/
theorem differential_single (D : PD) (x y : EnhancedState D) :
    differential ℚ D (Pi.single x 1) y = (incidence D x y : ℚ) := by
  rw [differential_apply, Finset.sum_eq_single x]
  · simp
  · intro z _ hz
    simp [hz]
  · simp

/-- The matrix of the cube of smoothings is additive in the structure constants. -/
theorem cubeIncidence_add (m₁ Δ₁ m₂ Δ₂ : Bool → Bool → Bool → ℤ) (D : PD)
    (x y : EnhancedState D) :
    cubeIncidence (fun a b c => m₁ a b c + m₂ a b c) (fun a b c => Δ₁ a b c + Δ₂ a b c) D x y =
      cubeIncidence m₁ Δ₁ D x y + cubeIncidence m₂ Δ₂ D x y := by
  unfold cubeIncidence
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_add]
  congr 1
  unfold edgeIncidence
  split_ifs <;> simp

/-- Lee's differential is the Khovanov differential plus `Φ`: `d′ = d + Φ`.  So `Φ` is the part
of Lee's differential that the Khovanov differential does not have. -/
theorem leeDifferential_eq_differential_add_leePhi (D : PD) :
    leeDifferential D = differential ℚ D + leePhi D := by
  have hm : leeMulCoeff = fun a b c => mulCoeff a b c + phiMulCoeff a b c := by
    funext a b c
    revert a b c
    decide
  have hΔ : leeComulCoeff = fun a b c => comulCoeff a b c + phiComulCoeff a b c := by
    funext a b c
    revert a b c
    decide
  refine LinearMap.ext fun v => funext fun y => ?_
  rw [LinearMap.add_apply, Pi.add_apply, leePhi_apply, differential_apply,
    ← Finset.sum_add_distrib]
  show ∑ x, v x * (leeIncidence D x y : ℚ) = _
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [leeIncidence, hm, hΔ, cubeIncidence_add, Int.cast_add, mul_add]
  rfl

/-- A nonzero entry of the matrix of `Φ` raises the number of crossings with the 1-smoothing by
one and the degree by four. -/
theorem height_qDegree_of_phi_ne_zero (D : PD) {x y : EnhancedState D}
    (h : cubeIncidence phiMulCoeff phiComulCoeff D x y ≠ 0) :
    y.height = x.height + 1 ∧ y.qDegree = x.qDegree + 4 := by
  rw [cubeIncidence_eq_of_isPlanar D.isPlanar] at h
  obtain ⟨c, hc, hy, hcase⟩ := CubeDegree.labelSum_of_cubeIncidence_ne_zero D.circleOf
    (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) D.circleOf_surjective
    (CubeCommutes.mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) (fun s c hs => D.isPlanar.circleOf_merge_or_split s c hs))
    phiMulCoeff phiComulCoeff (fun b => if b then -1 else 1) h
  have hh := CubeDegree.height_of_update hc hy
  rw [← height_equivSigma, ← height_equivSigma, ← qDegree_equivSigma, ← qDegree_equivSigma]
  refine ⟨hh, ?_⟩
  unfold CubeDegree.qDegree
  rcases hcase with ⟨hne, hsum⟩ | ⟨hne, hsum⟩
  · revert hsum hne
    cases (EnhancedState.equivSigma D x).2 (D.circleOf _ (D.edgeOf (c, 0))) <;>
      cases (EnhancedState.equivSigma D x).2 (D.circleOf _ (D.edgeOf (c, 2))) <;>
      cases (EnhancedState.equivSigma D y).2 (D.circleOf _ (D.edgeOf (c, 0))) <;>
      simp [phiMulCoeff]
    intro hsum
    omega
  · revert hsum hne
    cases (EnhancedState.equivSigma D x).2 (D.circleOf _ (D.edgeOf (c, 0))) <;>
      cases (EnhancedState.equivSigma D y).2 (D.circleOf _ (D.edgeOf (c, 0))) <;>
      cases (EnhancedState.equivSigma D y).2 (D.circleOf _ (D.edgeOf (c, 2))) <;>
      simp [phiComulCoeff]
    intro hsum
    omega

/-- `Φ` has the bidegree `(1, 4)`: it sends the chains of height `i` and degree `j` to chains of
height `i + 1` and degree `j + 4`. -/
theorem leePhi_mem_bracketPiece (D : PD) {f : EnhancedState D → ℚ} {i j : ℤ}
    (hf : f ∈ bracketPiece ℚ D i j) : leePhi D f ∈ bracketPiece ℚ D (i + 1) (j + 4) := by
  intro y hy
  rw [leePhi_apply] at hy
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have hfx : f x ≠ 0 := fun h0 => hx (by rw [h0, zero_mul])
  have hinc : cubeIncidence phiMulCoeff phiComulCoeff D x y ≠ 0 :=
    fun h0 => hx (by rw [h0, Int.cast_zero, mul_zero])
  obtain ⟨h1, h2⟩ := height_qDegree_of_phi_ne_zero D hinc
  obtain ⟨h3, h4⟩ := hf x hfx
  exact ⟨by rw [h1, h3], by rw [h2, h4]⟩

/-- The source's notion for an oriented diagram.  The chains of bidegree `(i, j)` of the Khovanov
complex of the diagram `D` with the orientation `o` are the chains of height `i + n₋` and degree
`j - n₊ + 2 n₋`, where `n₊` and `n₋` are the numbers of positive and negative crossings; the
orientation enters only through these shifts.  `Φ` sends the chains of bidegree `(i, j)` to chains
of bidegree `(i + 1, j + 4)`, for every orientation. -/
theorem leePhi_mem_bracketPiece_oriented (D : PD) (o : D.Orientation)
    {f : EnhancedState D → ℚ} {i j : ℤ}
    (hf : f ∈ bracketPiece ℚ D
      (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
      (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
        2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)) :
    leePhi D f ∈ bracketPiece ℚ D
      (i + 1 + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
      (j + 4 - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
        2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card) := by
  have h := leePhi_mem_bracketPiece D hf
  have e1 : i + 1 + ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ) =
      i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card + 1 := by ring
  have e2 : j + 4 - ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℤ) +
      2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card =
      j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
        2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card + 4 := by ring
  rw [e1, e2]
  exact h

/-- `Φ` is not zero, it is not the Khovanov differential and it is not Lee's differential: on
`kink` the generator `x ⊗ x` is sent to the generator `1` by `Φ` and by Lee's differential, and
to zero by the Khovanov differential, while `1 ⊗ 1` is sent to zero by `Φ` and to the generator
`1` by the two differentials. -/
theorem leePhi_kink_ne :
    leePhi kink ≠ 0 ∧ leePhi kink ≠ differential ℚ kink ∧ leePhi kink ≠ leeDifferential kink := by
  have h1 : leePhi kink (Pi.single ⟨fun _ => false, fun _ => true⟩ 1)
      ⟨fun _ => true, fun _ => false⟩ = 1 := by
    rw [leePhi_kink_x_x, Pi.single_eq_same]
  have h2 : differential ℚ kink (Pi.single ⟨fun _ => false, fun _ => true⟩ 1)
      ⟨fun _ => true, fun _ => false⟩ = 0 := by
    rw [differential_single]
    have h : incidence kink ⟨fun _ => false, fun _ => true⟩ ⟨fun _ => true, fun _ => false⟩ =
        0 := by
      decide
    rw [h]
    norm_num
  have h3 : leeDifferential kink (Pi.single ⟨fun _ => false, fun _ => false⟩ 1)
      ⟨fun _ => true, fun _ => false⟩ = 1 := by
    rw [leeDifferential_eq_differential_add_leePhi, LinearMap.add_apply, Pi.add_apply,
      leePhi_kink_one_one, Pi.zero_apply, add_zero, differential_single]
    have h : incidence kink ⟨fun _ => false, fun _ => false⟩ ⟨fun _ => true, fun _ => false⟩ =
        1 := by
      decide
    rw [h]
    norm_num
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h] at h1
    norm_num at h1
  · rw [h, h2] at h1
    norm_num at h1
  · rw [← h, leePhi_kink_one_one] at h3
    norm_num at h3

/-- A generator lies in the chains of its height and degree. -/
theorem single_mem_bracketPiece (D : PD) (x : EnhancedState D) :
    (Pi.single x 1 : EnhancedState D → ℚ) ∈ bracketPiece ℚ D x.height x.qDegree := by
  intro y hy
  by_cases h : y = x
  · subst h
    exact ⟨rfl, rfl⟩
  · exact absurd (Pi.single_eq_of_ne h _) hy

/-- `Φ ∘ Φ = 0` and `d ∘ Φ + Φ ∘ d = 0`: `Φ` anticommutes with the Khovanov differential `d`, so
that it induces a map of bidegree `(1, 4)` on Khovanov homology, and `d + Φ` is a differential.
Both follow from `(d + Φ)² = 0` and `d² = 0`, since `d ∘ Φ + Φ ∘ d` raises the degree by four
and `Φ ∘ Φ` by eight. -/
theorem leePhi_comp_self_and_anticomm (D : PD) :
    leePhi D ∘ₗ leePhi D = 0 ∧
      differential ℚ D ∘ₗ leePhi D + leePhi D ∘ₗ differential ℚ D = 0 := by
  have hL : leeDifferential D ∘ₗ leeDifferential D = 0 := by
    have h := lee_mul_self_of_isPlanar D.isPlanar leeMulCoeff leeComulCoeff (by decide) (by decide)
      (Matrix.of fun x y => (leeIncidence D x y : ℚ)) (fun _ _ => rfl)
    refine LinearMap.ext fun v => ?_
    show Matrix.vecMul (Matrix.vecMul v _) _ = 0
    rw [Matrix.vecMul_vecMul, h, Matrix.vecMul_zero]
  have hd : differential ℚ D ∘ₗ differential ℚ D = 0 :=
    differential_comp_differential ℚ D.isPlanar
  have hsum : (differential ℚ D ∘ₗ leePhi D + leePhi D ∘ₗ differential ℚ D) +
      leePhi D ∘ₗ leePhi D = 0 := by
    rw [leeDifferential_eq_differential_add_leePhi, LinearMap.add_comp, LinearMap.comp_add,
      LinearMap.comp_add, hd, zero_add] at hL
    rw [← hL]
    abel
  have key : ∀ x : EnhancedState D, leePhi D (leePhi D (Pi.single x 1)) = 0 := by
    intro x
    funext y
    by_contra hy
    have hB := leePhi_mem_bracketPiece D (leePhi_mem_bracketPiece D (single_mem_bracketPiece D x))
      y hy
    have hA : (differential ℚ D ∘ₗ leePhi D + leePhi D ∘ₗ differential ℚ D) (Pi.single x 1) y
        ≠ 0 := by
      have h0 := congrFun (LinearMap.congr_fun hsum (Pi.single x 1)) y
      rw [LinearMap.add_apply, Pi.add_apply, LinearMap.comp_apply] at h0
      intro h1
      rw [h1, zero_add] at h0
      exact hy h0
    have hA' : (differential ℚ D ∘ₗ leePhi D + leePhi D ∘ₗ differential ℚ D) (Pi.single x 1) ∈
        bracketPiece ℚ D (x.height + 1 + 1) (x.qDegree + 4) := by
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply]
      exact Submodule.add_mem _
        (differential_mem_bracketPiece ℚ D.isPlanar
          (leePhi_mem_bracketPiece D (single_mem_bracketPiece D x)))
        (leePhi_mem_bracketPiece D
          (differential_mem_bracketPiece ℚ D.isPlanar (single_mem_bracketPiece D x)))
    have h2 := (hA' y hA).2
    have h3 := hB.2
    omega
  have hΦ : leePhi D ∘ₗ leePhi D = 0 := by
    refine LinearMap.pi_ext fun x r => ?_
    have hr : (Pi.single x r : EnhancedState D → ℚ) = r • Pi.single x 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hr, map_smul, LinearMap.comp_apply, key, smul_zero, LinearMap.zero_apply]
  refine ⟨hΦ, ?_⟩
  rw [hΦ, add_zero] at hsum
  exact hsum

/-! ### The signs of the edges: the Hopf link -/

/-- The edge maps of `Φ` carry the signs of the edges of the cube.  On the Hopf link the two edges
into the state `11` are splits, and `Φ` sends `x` to `1 ⊗ 1` with the sign `+` along the edge
from the state `01`, which changes the first crossing, and with the sign `-` along the edge from
the state `10`, which changes the second crossing after a first crossing with the smoothing
`1`. -/
theorem leePhi_hopf_signs :
    leePhi hopf (Pi.single ⟨![false, true], fun _ => true⟩ 1) ⟨![true, true], fun _ => false⟩ =
        1 ∧
      leePhi hopf (Pi.single ⟨![true, false], fun _ => true⟩ 1) ⟨![true, true], fun _ => false⟩ =
        -1 := by
  rw [leePhi_single, leePhi_single]
  have h : cubeIncidence phiMulCoeff phiComulCoeff hopf ⟨![false, true], fun _ => true⟩
        ⟨![true, true], fun _ => false⟩ = 1 ∧
      cubeIncidence phiMulCoeff phiComulCoeff hopf ⟨![true, false], fun _ => true⟩
        ⟨![true, true], fun _ => false⟩ = -1 := by
    decide +kernel
  rw [h.1, h.2]
  norm_num

/-! ### The left-handed trefoil -/

/-- Value of the source, on chains.  In the diagram `trefoilLeft` of the left-handed trefoil the
state `000` has three circles, and every crossing joins two of them.  `Φ` of the generator
`x ⊗ x ⊗ x` of this state is the sum of the three generators of height one that carry `1` on the
circle made by the merge, which is the circle through the dart `(c, 0)` of the crossing `c` with
the 1-smoothing, and `x` on the other circle: these are the generators of height `1` and degree
`1` with that label `1`. -/
theorem leePhi_trefoilLeft_x_x_x (y : EnhancedState trefoilLeft) :
    leePhi trefoilLeft (Pi.single ⟨fun _ => false, fun _ => true⟩ 1) y =
      if y.height = 1 ∧ y.qDegree = 1 ∧ ∀ c, y.state c = true →
        y.label (trefoilLeft.dartCircle y.state (c, 0)) = false then 1 else 0 := by
  rw [leePhi_single]
  have h : ∀ y, cubeIncidence phiMulCoeff phiComulCoeff trefoilLeft
      ⟨fun _ => false, fun _ => true⟩ y =
      if y.height = 1 ∧ y.qDegree = 1 ∧ ∀ c, y.state c = true →
        y.label (trefoilLeft.dartCircle y.state (c, 0)) = false then 1 else 0 := by
    decide +kernel
  rw [h y]
  split_ifs <;> norm_num

/-- The generator `x ⊗ x ⊗ x` of the state `000` of the left-handed trefoil is a Khovanov cycle of
height `0` and degree `-3`.  The three crossings of the diagram are negative, so that this is the
bidegree `(-3, -9)` of Khovanov homology: the homological degree is the height minus `3`, and the
second degree is the degree minus `6`. -/
theorem x_x_x_mem :
    (∀ c, trefoilLeft.sign trefoilLeftOrientation c = -1) ∧
      (Pi.single ⟨fun _ => false, fun _ => true⟩ 1 : EnhancedState trefoilLeft → ℚ) ∈
        LinearMap.ker (differential ℚ trefoilLeft) ⊓ bracketPiece ℚ trefoilLeft 0 (-3) := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    funext y
    rw [differential_single]
    have h : ∀ y, incidence trefoilLeft ⟨fun _ => false, fun _ => true⟩ y = 0 := by
      decide +kernel
    rw [h y]
    norm_num
  · have h := single_mem_bracketPiece trefoilLeft ⟨fun _ => false, fun _ => true⟩
    rwa [show (⟨fun _ => false, fun _ => true⟩ : EnhancedState trefoilLeft).height = 0 by
        decide +kernel,
      show (⟨fun _ => false, fun _ => true⟩ : EnhancedState trefoilLeft).qDegree = -3 by
        decide +kernel] at h

/-- The separating value of the source.  On the left-handed trefoil, `Φ` of the cycle
`x ⊗ x ⊗ x` of bidegree `(-3, -9)` is a Khovanov cycle of height `1` and degree `1`, that is, of
bidegree `(-2, -5)`, and it is not the Khovanov differential of a chain of height `0` and degree
`1`.  So its class in the Khovanov homology of bidegree `(-2, -5)` is not zero, and the map that
`Φ` induces on Khovanov homology from the bidegree `(-3, -9)` to the bidegree `(-2, -5)` is not
zero. -/
theorem leePhi_trefoilLeft_x_x_x_mem_not_mem :
    leePhi trefoilLeft (Pi.single ⟨fun _ => false, fun _ => true⟩ 1) ∈
        LinearMap.ker (differential ℚ trefoilLeft) ⊓ bracketPiece ℚ trefoilLeft 1 1 ∧
      leePhi trefoilLeft (Pi.single ⟨fun _ => false, fun _ => true⟩ 1) ∉
        (bracketPiece ℚ trefoilLeft 0 1).map (differential ℚ trefoilLeft) := by
  obtain ⟨-, hker, hpiece⟩ := x_x_x_mem
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    have h := LinearMap.congr_fun (leePhi_comp_self_and_anticomm trefoilLeft).2
      (Pi.single ⟨fun _ => false, fun _ => true⟩ 1)
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.mem_ker.1 hker, map_zero, add_zero] at h
    exact h
  · have h := leePhi_mem_bracketPiece trefoilLeft hpiece
    norm_num at h
    exact h
  · rintro ⟨f, hf, hfΦ⟩
    -- a functional that vanishes on the boundaries and not on `Φ(x ⊗ x ⊗ x)`
    let w : EnhancedState trefoilLeft → ℤ := fun y =>
      if y.height = 1 ∧ y.qDegree = 1 then
        ∑ c : trefoilLeft.Crossing, if y.state c = true then
          (if y.label (trefoilLeft.dartCircle y.state (c, 0)) = false then 2 else -1) else 0
      else 0
    have h1 : ∀ x : EnhancedState trefoilLeft, x.height = 0 → x.qDegree = 1 →
        ∑ y, incidence trefoilLeft x y * w y = 0 := by
      decide +kernel
    have h2 : ∑ y, cubeIncidence phiMulCoeff phiComulCoeff trefoilLeft
        ⟨fun _ => false, fun _ => true⟩ y * w y = 6 := by
      decide +kernel
    have h3 : ∑ y, differential ℚ trefoilLeft f y * (w y : ℚ) = 0 := by
      simp only [differential_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : f x = 0
      · simp [hx]
      · obtain ⟨hx1, hx2⟩ := hf x hx
        have h0 := congrArg (Int.cast : ℤ → ℚ) (h1 x hx1 hx2)
        rw [Int.cast_sum, Int.cast_zero] at h0
        simp only [Int.cast_mul] at h0
        simp only [mul_assoc, ← Finset.mul_sum, h0, mul_zero]
    have h4 : ∑ y, leePhi trefoilLeft (Pi.single ⟨fun _ => false, fun _ => true⟩ 1) y *
        (w y : ℚ) = 6 := by
      simp only [leePhi_single]
      have h0 := congrArg (Int.cast : ℤ → ℚ) h2
      rw [Int.cast_sum] at h0
      simp only [Int.cast_mul] at h0
      rw [h0]
      norm_num
    rw [hfΦ, h4] at h3
    norm_num at h3

/-! ### The maps `m^Φ` and `Δ^Φ` on dual numbers -/

/-- Link with `Khovanov.Lee.mulPhi`, the map `m^Φ` on the dual numbers `A = ℚ[ε]`, with the basis
`1`, `ε` for the labels `false`, `true`: `m^Φ` of two basis vectors is the combination of the
basis vectors whose coefficients are the entries of `Φ` on `kink`, from the generator with these
two labels, on the circle through the dart `(0, 0)` and on the other circle, to the generators
of the state `1`. -/
theorem mulPhi_eq_leePhi_kink (a b : Bool) :
    Khovanov.Lee.mulPhi ℚ ((if a then DualNumber.eps else 1) ⊗ₜ (if b then DualNumber.eps else 1)) =
      leePhi kink (Pi.single ⟨fun _ => false, fun C =>
          if C = kink.dartCircle (fun _ => false) ((0 : Fin 1), (0 : ZMod 4)) then a else b⟩ 1)
        ⟨fun _ => true, fun _ => false⟩ • (1 : DualNumber ℚ) +
      leePhi kink (Pi.single ⟨fun _ => false, fun C =>
          if C = kink.dartCircle (fun _ => false) ((0 : Fin 1), (0 : ZMod 4)) then a else b⟩ 1)
        ⟨fun _ => true, fun _ => true⟩ • (DualNumber.eps : DualNumber ℚ) := by
  have h : ∀ a b c, cubeIncidence phiMulCoeff phiComulCoeff kink ⟨fun _ => false, fun C =>
      if C = kink.dartCircle (fun _ => false) ((0 : Fin 1), (0 : ZMod 4)) then a else b⟩
      ⟨fun _ => true, fun _ => c⟩ = phiMulCoeff a b c := by
    decide
  have hm : ∀ u w : DualNumber ℚ,
      Khovanov.Lee.mulPhi ℚ (u ⊗ₜ w) = (u.snd * w.snd) • (1 : DualNumber ℚ) := by
    intro u w
    ext <;> simp [Khovanov.Lee.mulPhi, TrivSqZeroExt.algebraMap_eq_inl]
  rw [leePhi_single, leePhi_single, h, h, hm]
  cases a <;> cases b <;> simp [phiMulCoeff]

/-- Link with `Khovanov.Lee.comulPhi`, the map `Δ^Φ` on the dual numbers: `Δ^Φ` of a basis vector
is the combination of the tensors of two basis vectors whose coefficients are the entries of `Φ`
on `kinkNeg`, from the generator with this label to the generators of the state `1` with the two
labels on the circle through the dart `(0, 0)` and on the other circle. -/
theorem comulPhi_eq_leePhi_kinkNeg (a : Bool) :
    Khovanov.Lee.comulPhi ℚ (if a then DualNumber.eps else 1) =
      ∑ b : Bool, ∑ c : Bool,
        leePhi kinkNeg (Pi.single ⟨fun _ => false, fun _ => a⟩ 1) ⟨fun _ => true, fun C =>
          if C = kinkNeg.dartCircle (fun _ => true) ((0 : Fin 1), (0 : ZMod 4)) then b else c⟩ •
        (((if b then DualNumber.eps else 1 : DualNumber ℚ)) ⊗ₜ[ℚ]
          ((if c then DualNumber.eps else 1 : DualNumber ℚ))) := by
  have h : ∀ a b c, cubeIncidence phiMulCoeff phiComulCoeff kinkNeg ⟨fun _ => false, fun _ => a⟩
      ⟨fun _ => true, fun C =>
        if C = kinkNeg.dartCircle (fun _ => true) ((0 : Fin 1), (0 : ZMod 4)) then b else c⟩ =
      phiComulCoeff a b c := by
    decide
  simp only [leePhi_single, h]
  cases a <;> simp [Khovanov.Lee.comulPhi, phiComulCoeff]

end LeePhiSanity

end KhovanovB
