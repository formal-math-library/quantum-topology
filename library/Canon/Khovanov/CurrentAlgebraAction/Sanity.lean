/-
Tests for the action of the exterior current algebra of sl₂ on the sutured annular chains.
-/
import Canon.Khovanov.CurrentAlgebraAction
import Canon.Khovanov.AnnularHomology.Sanity
import Canon.Lemmas.Diagram.ExamplePlanar
import Canon.Lemmas.FurtherTheory.AnnularCurrent.Chains
import Canon.Lemmas.FurtherTheory.AnnularCurrent.Universal
import Canon.Lemmas.Khovanov.AnnularResults

/-!
# Tests for the action of `sl₂(∧)`

On an essential circle the even part is the defining representation, on the next one outwards its
dual; a trivial circle carries the trivial representation.  On the closure of the braid with two
strands and one crossing the operators commute with the sutured differential, the odd ones take
the values of the saddle maps, and they satisfy the relations of `sl₂(∧)`.  On the circle around
the puncture an action on homology exists, and the zero map is none; on the closed braid one
exists whose odd operators do not vanish, and its negative on the odd part is none.

`sl₂(∧)_dg` is presented by its seven generators and their relations, has the nine elements of the
source as a basis and `sl₂(∧) ⊕ ℂ` as homology.  `Φ` is a representation of it on the chains of
every diagram, and on the cycles of `[d, -]` it differs from its restriction to `sl₂(∧)` by maps
that carry cycles to boundaries.  On the closure of the braid `σ₁σ₁⁻¹` the operators of `v₂` and
`v₋₂` do not anticommute and `D` does not act by zero.
-/

noncomputable section

namespace KhovanovB

namespace CurrentAlgebraActionSanity

open Diagram Diagram.Example AnnularComplexSanity

/-- The Lie algebra `sl₂(ℂ)`. -/
abbrev Sl : Type := ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)

/-- The element `e` of `sl₂(ℂ)`. -/
def slE : Sl := ⟨!![0, 1; 0, 0], by simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]⟩

/-- The element `f` of `sl₂(ℂ)`. -/
def slF : Sl := ⟨!![0, 0; 1, 0], by simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]⟩

/-- The element `h` of `sl₂(ℂ)`. -/
def slH : Sl := ⟨!![1, 0; 0, -1], by simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]⟩

/-- The image of a generator under the operator of a matrix is given by the matrix of the
operator. -/
theorem evenOperator_single (R : Type) [CommRing R] (A : AnnularPD)
    (M : Matrix (Fin 2) (Fin 2) R) (x y : EnhancedState A.toPD) :
    evenOperator R A M (Pi.single x 1) y = evenMatrix R A M x y := by
  show Matrix.vecMul (Pi.single x 1) (evenMatrix R A M) y = _
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_single x]
  · rw [Pi.single_eq_same, one_mul]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- The generator of two concentric circles in which the circles of the listed loops are
labelled `v₋`. -/
def coresGen (ls : List (Fin 2)) : EnhancedState annularTwoCores.toPD :=
  BasicSanity.mk _ (fun c => c.elim0) [] ls

/-! ### The even part -/

/-- On the circle around the puncture the operators of `e`, `f`, `h` are those of the defining
representation: `e v₋ = v₊`, `f v₊ = v₋`, `h v± = ± v±`. -/
theorem evenOperator_core_values :
    let op := fun M x y => evenOperator ℤ (annularCore true) M (Pi.single (coreGen true x) 1)
      (coreGen true y)
    op !![0, 1; 0, 0] true false = 1 ∧ op !![0, 1; 0, 0] false true = 0 ∧
      op !![0, 0; 1, 0] false true = 1 ∧ op !![0, 0; 1, 0] true false = 0 ∧
      op !![1, 0; 0, -1] false false = 1 ∧ op !![1, 0; 0, -1] true true = -1 := by
  simp only [evenOperator_single]
  decide +kernel

/-- On two concentric circles the outer one carries the dual: `e v̄₋ = -v̄₊` and `f v̄₊ = -v̄₋`
there, while on the inner one `e v₋ = v₊` and `f v₊ = v₋`. -/
theorem evenOperator_twoCores :
    let op := fun M x y => evenOperator ℤ annularTwoCores M (Pi.single (coresGen x) 1) (coresGen y)
    op !![0, 1; 0, 0] [1] [] = -1 ∧ op !![0, 1; 0, 0] [0] [] = 1 ∧
      op !![0, 1; 0, 0] [0, 1] [1] = 1 ∧ op !![0, 1; 0, 0] [0, 1] [0] = -1 ∧
      op !![0, 0; 1, 0] [] [1] = -1 ∧ op !![0, 0; 1, 0] [] [0] = 1 := by
  simp only [evenOperator_single]
  decide +kernel

/-- The identity matrix acts on two concentric circles by zero, as it does on `V ⊗ V*`. -/
theorem evenOperator_one_twoCores : ∀ x y : EnhancedState annularTwoCores.toPD,
    evenOperator ℤ annularTwoCores !![1, 0; 0, 1] (Pi.single x 1) y = 0 := by
  decide +kernel

/-- Circles that do not go around the puncture carry the trivial representation. -/
theorem evenOperator_small : ∀ x y : EnhancedState annularSmallCrossed.toPD,
    evenOperator ℤ annularSmallCrossed !![0, 1; 0, 0] (Pi.single x 1) y = 0 ∧
      evenOperator ℤ annularSmallCrossed !![1, 0; 0, -1] (Pi.single x 1) y = 0 := by
  decide +kernel

/-- The diagonal matrix `h` acts on every generator by its annular grading: two concentric
circles, three circles of which one is trivial, and the closed braid. -/
theorem evenOperator_h :
    (∀ x y, evenOperator ℤ annularTwoCores !![1, 0; 0, -1] (Pi.single x 1) y =
        if y = x then kDegree annularTwoCores x else 0) ∧
      (∀ x y, evenOperator ℤ annularThree !![1, 0; 0, -1] (Pi.single x 1) y =
        if y = x then kDegree annularThree x else 0) ∧
      (∀ x y, evenOperator ℤ annularBraid !![1, 0; 0, -1] (Pi.single x 1) y =
        if y = x then kDegree annularBraid x else 0) := by
  decide +kernel

/-- Property. On every diagram and over every ring the diagonal matrix `h` multiplies a generator
by its annular grading: this is what fixes the dual on the circles of sign `-1` and the trivial
representation on trivial circles. -/
theorem evenOperator_h_eq_kDegree :
    ∀ (R : Type) [CommRing R] (A : AnnularPD) (x y : EnhancedState A.toPD),
      evenOperator R A !![1, 0; 0, -1] (Pi.single x 1) y =
        if y = x then (kDegree A x : R) else 0 := by
  intro R _ A x y
  classical
  have hs : evenOperator R A !![1, 0; 0, -1] (Pi.single x 1) y =
      evenMatrix R A !![1, 0; 0, -1] x y := by
    show Matrix.vecMul (Pi.single x 1) (evenMatrix R A !![1, 0; 0, -1]) y = _
    rw [Matrix.single_vecMul]
    simp
  have hb : ∀ (ε : ℤ) (b a : Bool), circleEntry R ε b a !![1, 0; 0, -1] =
      if b = a then (if a then -1 else 1) else 0 := by
    intro ε b a
    rcases eq_or_ne ε 1 with h | h <;> cases a <;> cases b <;>
      simp [circleEntry, h, labelIndex, Matrix.entryLinearMap_apply]
  rw [hs]
  simp only [evenMatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, hb]
  have hC : ∀ C : A.toPD.Circle x.state, (∑ b : Bool,
      if A.IsEssential x.state C ∧ y = ⟨x.state, Function.update x.label C b⟩ then
        (if b = x.label C then (if x.label C then (-1 : R) else 1) else 0) else 0) =
      if y = x then (if A.IsEssential x.state C ∧ x.label C = false then (1 : R) else 0) -
        (if A.IsEssential x.state C ∧ x.label C = true then 1 else 0) else 0 := by
    intro C
    have hself : (⟨x.state, Function.update x.label C (x.label C)⟩ : EnhancedState A.toPD) = x := by
      rw [Function.update_eq_self]
    rw [Finset.sum_eq_single (x.label C)]
    · rw [hself]
      rcases eq_or_ne y x with h | h <;> by_cases he : A.IsEssential x.state C <;>
        cases x.label C <;> simp [h, he]
    · intro b _ hbne
      simp [hbne]
    · simp
  simp only [hC]
  rcases eq_or_ne y x with h | h
  · simp [h, kDegree, Finset.sum_sub_distrib, Finset.sum_boole]
  · simp [h]

/-- Property. `e`, `f` and `h` act on the chains of the closed braid with the brackets of
`sl₂`: `[e, f] = h`. -/
theorem evenOperator_bracket_braid : ∀ x y,
    evenOperator ℤ annularBraid !![0, 1; 0, 0]
        (evenOperator ℤ annularBraid !![0, 0; 1, 0] (Pi.single x 1)) y -
      evenOperator ℤ annularBraid !![0, 0; 1, 0]
        (evenOperator ℤ annularBraid !![0, 1; 0, 0] (Pi.single x 1)) y =
      evenOperator ℤ annularBraid !![1, 0; 0, -1] (Pi.single x 1) y := by
  decide +kernel

/-- Property. On the closed braid the operators of `e` and `f` commute with the sutured
differential. -/
theorem evenOperator_comm_braid : ∀ x y,
    evenOperator ℤ annularBraid !![0, 1; 0, 0]
        (annularDifferential ℤ annularBraid (Pi.single x 1)) y =
      annularDifferential ℤ annularBraid
        (evenOperator ℤ annularBraid !![0, 1; 0, 0] (Pi.single x 1)) y ∧
    evenOperator ℤ annularBraid !![0, 0; 1, 0]
        (annularDifferential ℤ annularBraid (Pi.single x 1)) y =
      annularDifferential ℤ annularBraid
        (evenOperator ℤ annularBraid !![0, 0; 1, 0] (Pi.single x 1)) y := by
  decide +kernel

/-- Property. On the closed braid the raising part of Lee's deformation and the lowering part of
the Khovanov differential fit together: `[f, v₂] = -[e, v₋₂]`. -/
theorem evenOperator_odd_braid : ∀ x y,
    evenOperator ℤ annularBraid !![0, 0; 1, 0]
        (kComponent ℤ phiMulCoeff phiComulCoeff annularBraid 2 (Pi.single x 1)) y -
      kComponent ℤ phiMulCoeff phiComulCoeff annularBraid 2
        (evenOperator ℤ annularBraid !![0, 0; 1, 0] (Pi.single x 1)) y =
      -(evenOperator ℤ annularBraid !![0, 1; 0, 0]
          (kComponent ℤ mulCoeff comulCoeff annularBraid (-2) (Pi.single x 1)) y -
        kComponent ℤ mulCoeff comulCoeff annularBraid (-2)
          (evenOperator ℤ annularBraid !![0, 1; 0, 0] (Pi.single x 1)) y) := by
  decide +kernel

/-! ### Complex coefficients -/

/-- The matrix over `ℂ` of an integral matrix is the image of the one over `ℤ`. -/
theorem evenMatrix_cast (A : AnnularPD) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (N : Matrix (Fin 2) (Fin 2) ℤ) (h : ∀ p q, M p q = (N p q : ℂ))
    (x y : EnhancedState A.toPD) :
    evenMatrix ℂ A M x y = (evenMatrix ℤ A N x y : ℂ) := by
  simp only [evenMatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Int.cast_sum,
    apply_ite (Int.cast (R := ℂ)), Int.cast_zero]
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [circleEntry, circleEntry]
    split_ifs <;>
      simp only [Matrix.entryLinearMap_apply, LinearMap.neg_apply, h, Int.cast_neg]
  · rfl

/-- The operator of an even element is the operator of its matrix. -/
theorem currentOperator_even (A : AnnularPD) (a : Sl) :
    currentOperator A (a, 0) = evenOperator ℂ A a.1 := by
  simp [currentOperator, slMatrix]

/-- The operators of `e ⊗ ω`, `f ⊗ ω` and `h ⊗ ω` are the raising part of Lee's deformation, the
lowering part of the Khovanov differential and the bracket of `e` with the latter. -/
theorem currentOperator_odd (A : AnnularPD) :
    currentOperator A (0, slE) = raiseOperator A ∧ currentOperator A (0, slF) = lowerOperator A ∧
      currentOperator A (0, slH) = middleOperator A := by
  simp [currentOperator, slEntry, slMatrix, slE, slF, slH]

/-- Property. An element `b ⊗ ω` with `b` the lowering matrix acts by the lowering part of the
Khovanov differential. -/
theorem currentOperator_lowering (A : AnnularPD) (b : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ))
    (hb : b.1 = !![0, 0; 1, 0]) :
    currentOperator A (0, b) = kComponent ℂ mulCoeff comulCoeff A (-2) := by
  simp [currentOperator, slEntry, slMatrix, hb, lowerOperator]

/-- Property. The operator `v₂` is Lee's map `Φ` between generators whose annular degree rises by
`2`, and zero elsewhere. -/
theorem raiseOperator_leePhi (A : AnnularPD) (x y : EnhancedState A.toPD) :
    raiseOperator A (Pi.single x 1) y =
      if kDegree A y = kDegree A x + 2 then ((leePhi A.toPD (Pi.single x 1) y : ℚ) : ℂ)
      else 0 := by
  rw [raiseOperator, kComponent_single]
  refine if_congr Iff.rfl ?_ rfl
  rw [leePhi, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
  simp

/-- Property. On the closed braid Lee's map `Φ` raises the annular degree by `0` or by `2`. -/
theorem leePhi_degree_braid : ∀ x y,
    cubeIncidence phiMulCoeff phiComulCoeff annularBraid.toPD x y ≠ 0 →
      kDegree annularBraid y = kDegree annularBraid x ∨
        kDegree annularBraid y = kDegree annularBraid x + 2 := by
  decide +kernel

/-- Property. The operator `v₋₂` is the Khovanov differential between generators whose annular
degree falls by `2`, and zero elsewhere. -/
theorem lowerOperator_differential (A : AnnularPD) (x y : EnhancedState A.toPD) :
    lowerOperator A (Pi.single x 1) y =
      if kDegree A y = kDegree A x - 2 then differential ℂ A.toPD (Pi.single x 1) y else 0 := by
  rw [lowerOperator, kComponent_single, differential_single]
  rfl

/-- Property. An action sends the class of a cycle to the class of its image. -/
theorem isAnnularAction_class (A : AnnularPD) (o : A.toPD.Orientation)
    (ρ : (↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) × ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ))
      →ₗ[ℂ] Module.End ℂ (SKh ℂ A))
    (h : IsAnnularAction A o ρ)
    (x : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) × ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ))
    (z : LinearMap.ker (annularDifferential ℂ A)) :
    ∃ hm : currentOperator A x z.1 ∈ LinearMap.ker (annularDifferential ℂ A),
      ρ x (SKh.class ℂ A z) = SKh.class ℂ A ⟨currentOperator A x z.1, hm⟩ :=
  h.2 x z

/-- On the circle around the puncture `e` sends `v₋` to `v₊`. -/
theorem currentOperator_core :
    currentOperator (annularCore true) (slE, 0) (Pi.single (coreGen true true) 1)
      (coreGen true false) = 1 := by
  rw [currentOperator_even, evenOperator_single,
    evenMatrix_cast _ _ !![0, 1; 0, 0] (fun p q => by fin_cases p <;> fin_cases q <;> simp [slE]),
    ← evenOperator_single]
  exact_mod_cast evenOperator_core_values.1

/-- On the closed braid `v₋₂` sends `v₊ ⊗ v̄₊` to the circle labelled `v₊`, and `v₂` sends
`v₋ ⊗ v̄₋` to it; each kills the other generator. -/
theorem currentOperator_braid :
    currentOperator annularBraid (0, slF) (Pi.single (braidGen false []) 1) (braidGen true []) = 1 ∧
      currentOperator annularBraid (0, slE) (Pi.single (braidGen false [1, 2]) 1) (braidGen true [])
        = 1 ∧
      currentOperator annularBraid (0, slE) (Pi.single (braidGen false []) 1) = 0 ∧
      currentOperator annularBraid (0, slF) (Pi.single (braidGen false [1, 2]) 1) = 0 := by
  obtain ⟨he, hf, -⟩ := currentOperator_odd annularBraid
  rw [he, hf]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lowerOperator, kComponent_single, if_pos (by decide +kernel)]
    exact_mod_cast (by decide +kernel : cubeIncidence mulCoeff comulCoeff annularBraid.toPD
      (braidGen false []) (braidGen true []) = 1)
  · rw [raiseOperator, kComponent_single, if_pos (by decide +kernel)]
    exact_mod_cast (by decide +kernel : cubeIncidence phiMulCoeff phiComulCoeff annularBraid.toPD
      (braidGen false [1, 2]) (braidGen true []) = 1)
  · funext y
    rw [raiseOperator, kComponent_single, Pi.zero_apply]
    have : ∀ y, kDegree annularBraid y = kDegree annularBraid (braidGen false []) + 2 →
        cubeIncidence phiMulCoeff phiComulCoeff annularBraid.toPD (braidGen false []) y = 0 := by
      decide +kernel
    split_ifs with h
    · rw [this y h, Int.cast_zero]
    · rfl
  · funext y
    rw [lowerOperator, kComponent_single, Pi.zero_apply]
    have : ∀ y, kDegree annularBraid y = kDegree annularBraid (braidGen false [1, 2]) + -2 →
        cubeIncidence mulCoeff comulCoeff annularBraid.toPD (braidGen false [1, 2]) y = 0 := by
      decide +kernel
    split_ifs with h
    · rw [this y h, Int.cast_zero]
    · rfl

/-- On the closed braid `∂₊^Lee` sends `v₋ ⊗ v̄₋` to the circle labelled `v₊` and `∂₋` sends
`v₊ ⊗ v̄₊` to it; each kills the other generator. -/
theorem raise_lower_braid :
    raiseOperator annularBraid (Pi.single (braidGen false [1, 2]) 1) (braidGen true []) = 1 ∧
      lowerOperator annularBraid (Pi.single (braidGen false []) 1) (braidGen true []) = 1 ∧
      raiseOperator annularBraid (Pi.single (braidGen false []) 1) = 0 ∧
      lowerOperator annularBraid (Pi.single (braidGen false [1, 2]) 1) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := currentOperator_braid
  obtain ⟨he, hf, -⟩ := currentOperator_odd annularBraid
  rw [hf] at h1 h4
  rw [he] at h2 h3
  exact ⟨h2, h1, h3, h4⟩

/-- On the closed braid `v₋₂` kills `v₊ ⊗ v̄₋` and `v₋ ⊗ v̄₊`, and `e` turns them into
`∓ v₊ ⊗ v̄₊`. -/
theorem lowerOperator_raising_braid :
    lowerOperator annularBraid (Pi.single (braidGen false [2]) 1) = 0 ∧
      lowerOperator annularBraid (Pi.single (braidGen false [1]) 1) = 0 ∧
      evenOperator ℂ annularBraid !![0, 1; 0, 0] (Pi.single (braidGen false [2]) 1) =
        -Pi.single (braidGen false []) 1 ∧
      evenOperator ℂ annularBraid !![0, 1; 0, 0] (Pi.single (braidGen false [1]) 1) =
        Pi.single (braidGen false []) 1 := by
  have hl : ∀ g, g = braidGen false [1] ∨ g = braidGen false [2] →
      lowerOperator annularBraid (Pi.single g 1) = 0 := by
    have : ∀ g, g = braidGen false [1] ∨ g = braidGen false [2] → ∀ y,
        kDegree annularBraid y = kDegree annularBraid g + -2 →
          cubeIncidence mulCoeff comulCoeff annularBraid.toPD g y = 0 := by
      decide +kernel
    intro g hg
    funext y
    rw [lowerOperator, kComponent_single, Pi.zero_apply]
    split_ifs with h
    · rw [this g hg y h, Int.cast_zero]
    · rfl
  have he : ∀ y,
      evenMatrix ℤ annularBraid !![0, 1; 0, 0] (braidGen false [2]) y =
        (if y = braidGen false [] then -1 else 0) ∧
      evenMatrix ℤ annularBraid !![0, 1; 0, 0] (braidGen false [1]) y =
        (if y = braidGen false [] then 1 else 0) := by
    decide +kernel
  have hM : ∀ p q, (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) p q =
      (((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) p q : ℤ) : ℂ) := fun p q => by
    fin_cases p <;> fin_cases q <;> simp
  refine ⟨hl _ (Or.inr rfl), hl _ (Or.inl rfl), funext fun y => ?_, funext fun y => ?_⟩
  · rw [evenOperator_single, evenMatrix_cast _ _ _ hM, (he y).1, Pi.neg_apply, Pi.single_apply]
    split_ifs <;> simp
  · rw [evenOperator_single, evenMatrix_cast _ _ _ hM, (he y).2, Pi.single_apply]
    split_ifs <;> simp

/-- On the closed braid `v₀` sends `v₊ ⊗ v̄₋` to the circle labelled `v₊` and `v₋ ⊗ v̄₊` to minus
it, as `[e, v₋₂]` does: `e` turns the two into `∓ v₊ ⊗ v̄₊`. -/
theorem currentOperator_braid_middle :
    currentOperator annularBraid (0, slH) (Pi.single (braidGen false [2]) 1) (braidGen true []) = 1 ∧
      currentOperator annularBraid (0, slH) (Pi.single (braidGen false [1]) 1) (braidGen true [])
        = -1 := by
  obtain ⟨l2, l1, h2, h1⟩ := lowerOperator_raising_braid
  have hv := currentOperator_braid.1
  rw [(currentOperator_odd annularBraid).2.1] at hv
  rw [(currentOperator_odd annularBraid).2.2]
  simp only [middleOperator, LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply,
    l1, l2, h1, h2, map_zero, Pi.zero_apply, map_neg, Pi.neg_apply, hv]
  norm_num

/-- The bracket `[e, f ⊗ ω] = h ⊗ ω` of `sl₂(∧)`, and its parts. -/
theorem slTwoWedge_values :
    slTwoWedge.bracket (slE, 0) (0, slF) = (0, slH) ∧
      slTwoWedge.bracket (0, slE) (0, slF) = 0 ∧
      ((slE, 0) : Sl × Sl) ∈ slTwoWedge.part 0 ∧ ((0, slE) : Sl × Sl) ∈ slTwoWedge.part 1 ∧
      slTwoWedge.bracket (slE, 0) (slF, 0) = (slH, 0) := by
  have h : ⁅slE, slF⁆ = slH := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [slE, slF, slH, LieSubalgebra.coe_bracket, Ring.lie_def]
  simp [slTwoWedge, LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentBracket,
    LieSuperalgebraB.currentPart, h]

/-- Property. `v₋₂` lowers the annular degree by exactly `2`. -/
theorem lowerOperator_degree : ∀ (A : AnnularPD) (x y : EnhancedState A.toPD),
    kDegree A y ≠ kDegree A x - 2 → lowerOperator A (Pi.single x 1) y = 0 := fun A x y h => by
  rw [lowerOperator_differential, if_neg h]

/-- Property. `v₂` raises the annular degree by exactly `2`. -/
theorem raiseOperator_degree : ∀ (A : AnnularPD) (x y : EnhancedState A.toPD),
    kDegree A y ≠ kDegree A x + 2 → raiseOperator A (Pi.single x 1) y = 0 := fun A x y h => by
  rw [raiseOperator_leePhi, if_neg h]

/-- Property. `sl₂(∧)` contains `sl₂` as its even part, which acts on the odd part by the adjoint
representation, and two odd elements commute. -/
theorem slTwoWedge_bracket :
    ∀ a b : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ),
      slTwoWedge.bracket (a, 0) (b, 0) = (⁅a, b⁆, 0) ∧
        slTwoWedge.bracket (a, 0) (0, b) = (0, ⁅a, b⁆) ∧ slTwoWedge.bracket (0, a) (0, b) = 0 := by
  intro a b
  simp [slTwoWedge, LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentBracket]

/-- Property. The operator of `h ⊗ ω` is the bracket of the operators of `e` and `f ⊗ ω`. -/
theorem currentOperator_vzero :
    ∀ (A : AnnularPD) (a b c : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)),
      a.1 = !![0, 1; 0, 0] → b.1 = !![0, 0; 1, 0] → c.1 = !![1, 0; 0, -1] →
        currentOperator A (0, c) = currentOperator A (a, 0) * currentOperator A (0, b) -
          currentOperator A (0, b) * currentOperator A (a, 0) := by
  intro A a b c ha hb hc
  simp [currentOperator, slMatrix, slEntry, ha, hb, hc, middleOperator]

/-- Property. On every diagram `h` has weight `2` on the operator of `e ⊗ ω` and `-2` on that of
`f ⊗ ω`, as the brackets `[h, v₂] = 2 v₂` and `[h, v₋₂] = -2 v₋₂` require. -/
theorem currentOperator_weights :
    ∀ (A : AnnularPD) (e f h : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)),
      e.1 = !![0, 1; 0, 0] → f.1 = !![0, 0; 1, 0] → h.1 = !![1, 0; 0, -1] →
        currentOperator A (h, 0) * currentOperator A (0, e) -
            currentOperator A (0, e) * currentOperator A (h, 0) =
          (2 : ℂ) • currentOperator A (0, e) ∧
        currentOperator A (h, 0) * currentOperator A (0, f) -
            currentOperator A (0, f) * currentOperator A (h, 0) =
          (-2 : ℂ) • currentOperator A (0, f) := by
  intro A e f h he hf hh
  have hh' : evenOperator ℂ A !![1, 0; 0, -1] =
      Matrix.vecMulLinear (Matrix.diagonal fun x => (kDegree A x : ℂ)) := by
    refine (Pi.basisFun ℂ _).ext fun x => funext fun y => ?_
    rw [Pi.basisFun_apply, evenOperator_h_eq_kDegree, Matrix.vecMulLinear_apply,
      Matrix.single_one_vecMul]
    show _ = Matrix.diagonal _ x y
    rcases eq_or_ne y x with rfl | hne
    · simp
    · simp [hne, Matrix.diagonal_apply_ne _ hne.symm]
  have key : ∀ (m Δ : Bool → Bool → Bool → ℤ) (r : ℤ),
      evenOperator ℂ A !![1, 0; 0, -1] * kComponent ℂ m Δ A r -
        kComponent ℂ m Δ A r * evenOperator ℂ A !![1, 0; 0, -1] =
      (r : ℂ) • kComponent ℂ m Δ A r := by
    intro m Δ r
    refine (Pi.basisFun ℂ _).ext fun x => funext fun y => ?_
    rw [hh']
    simp only [Pi.basisFun_apply, LinearMap.sub_apply, Module.End.mul_apply,
      LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply, Matrix.vecMulLinear_apply,
      Matrix.single_one_vecMul, Matrix.vecMul_diagonal, kComponent, Matrix.of_apply, smul_eq_mul]
    have hrow : (Matrix.diagonal fun x => (kDegree A x : ℂ)).row x =
        Pi.single x (kDegree A x : ℂ) := funext fun z => by
      rcases eq_or_ne z x with rfl | hne
      · simp [Matrix.row]
      · simp [Matrix.row, hne, Matrix.diagonal_apply_ne _ hne.symm]
    rw [hrow, Matrix.single_vecMul]
    simp only [Matrix.row, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with hk
    · rw [hk]
      push_cast
      ring
    · simp
  simp [currentOperator, slMatrix, slEntry, he, hf, hh, raiseOperator, lowerOperator, key]

/-- Property. On the closed braid the bracket `[f, v₂] = -v₀` holds on the chains. -/
theorem currentOperator_bracket_braid :
    ∀ (e f h : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)),
      e.1 = !![0, 1; 0, 0] → f.1 = !![0, 0; 1, 0] → h.1 = !![1, 0; 0, -1] →
        currentOperator annularBraid (f, 0) * currentOperator annularBraid (0, e) -
            currentOperator annularBraid (0, e) * currentOperator annularBraid (f, 0) =
          -currentOperator annularBraid (0, h) := by
  intro e f h he hf hh
  let K := fun (m Δ : Bool → Bool → Bool → ℤ) (r : ℤ) (x y : EnhancedState annularBraid.toPD) =>
    if kDegree annularBraid y = kDegree annularBraid x + r then
      cubeIncidence m Δ annularBraid.toPD x y else 0
  have hZ : ∀ x y,
      (∑ z, K phiMulCoeff phiComulCoeff 2 x z * evenMatrix ℤ annularBraid !![0, 0; 1, 0] z y) -
          (∑ z, evenMatrix ℤ annularBraid !![0, 0; 1, 0] x z * K phiMulCoeff phiComulCoeff 2 z y) =
        -((∑ z, K mulCoeff comulCoeff (-2) x z * evenMatrix ℤ annularBraid !![0, 1; 0, 0] z y) -
          (∑ z, evenMatrix ℤ annularBraid !![0, 1; 0, 0] x z * K mulCoeff comulCoeff (-2) z y)) := by
    decide +kernel
  have hf' := evenMatrix_cast annularBraid !![0, 0; 1, 0] !![0, 0; 1, 0]
    (fun p q => by fin_cases p <;> fin_cases q <;> simp)
  have he' := evenMatrix_cast annularBraid !![0, 1; 0, 0] !![0, 1; 0, 0]
    (fun p q => by fin_cases p <;> fin_cases q <;> simp)
  refine (Pi.basisFun ℂ _).ext fun x => funext fun y => ?_
  have hxy := congrArg (Int.cast (R := ℂ)) (hZ x y)
  simp only [K, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_neg,
    apply_ite (Int.cast (R := ℂ)), Int.cast_zero, ← hf', ← he'] at hxy
  simp [currentOperator, slMatrix, slEntry, middleOperator, raiseOperator, lowerOperator,
    evenOperator, kComponent, Matrix.vecMul, dotProduct, he, hf, hh]
  simp only [mul_ite, ite_mul, zero_mul, mul_zero, ← sub_eq_add_neg] at hxy ⊢
  linear_combination hxy

/-! ### Actions on homology -/

/-- The circle around the puncture, met from inside. -/
abbrev core : AnnularPD := annularCore true

/-- The sutured differential of the circle is zero. -/
theorem annularDifferential_core : annularDifferential ℂ core = 0 := by
  refine LinearMap.ext fun v => funext fun y => ?_
  have h : ∀ x y, cubeIncidence mulCoeff comulCoeff core.toPD x y = 0 := by decide +kernel
  simp [annularDifferential, kComponent, Matrix.vecMul, dotProduct, h]

/-- The homology of the circle is the space of its chains. -/
def coreEquiv : SKh ℂ core ≃ₗ[ℂ] (EnhancedState core.toPD → ℂ) :=
  (LinearEquiv.ofBijective
    ((SKh.class ℂ core).comp
      (LinearMap.id.codRestrict (LinearMap.ker (annularDifferential ℂ core))
        fun v => by simp [annularDifferential_core]))
    ⟨fun u v h => by
      have h' := (AnnularHomologySanity.class_eq_iff ℂ core _ _).1 h
      simpa [annularDifferential_core, sub_eq_zero] using h',
     fun c => by
      obtain ⟨z, rfl⟩ := AnnularHomologySanity.class_surjective ℂ core c
      exact ⟨z.1, rfl⟩⟩).symm

/-- The operators of the circle carried to its homology. -/
def coreAction : (Sl × Sl) →ₗ[ℂ] Module.End ℂ (SKh ℂ core) :=
  coreEquiv.symm.conj.toLinearMap.comp (currentOperator core)

/-- Each operator acts on a class through its action on the cycle. -/
theorem coreAction_class (x : Sl × Sl) (z : LinearMap.ker (annularDifferential ℂ core)) :
    ∃ h : currentOperator core x z.1 ∈ LinearMap.ker (annularDifferential ℂ core),
      coreAction x (SKh.class ℂ core z) = SKh.class ℂ core ⟨currentOperator core x z.1, h⟩ := by
  refine ⟨by simp [annularDifferential_core], ?_⟩
  have hz : coreEquiv (SKh.class ℂ core z) = z.1 := by
    rw [← coreEquiv.eq_symm_apply]
    rfl
  show coreEquiv.symm (currentOperator core x (coreEquiv (SKh.class ℂ core z))) = _
  rw [hz]
  rfl

/-- The matrix of `M` on the circle is `M`. -/
theorem evenMatrix_core_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ v w, evenMatrix ℂ core M (coreGen true v) (coreGen true w) =
      M (labelIndex w) (labelIndex v) := by
  intro v w
  have h : ∀ v w : Bool, ∀ C : core.toPD.Circle (coreGen true v).state, ∀ b : Bool,
      (core.IsEssential (coreGen true v).state C ∧ coreGen true w =
        ⟨(coreGen true v).state, Function.update (coreGen true v).label C b⟩ ↔ b = w) ∧
      core.circleSign (coreGen true v).state C = 1 ∧ (coreGen true v).label C = v ∧
      Fintype.card (core.toPD.Circle (coreGen true v).state) = 1 := by
    decide +kernel
  simp only [evenMatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  obtain ⟨C, hC⟩ := Fintype.card_eq_one_iff.1
    (h v w (core.toPD.loopCircle _ (0 : Fin 1)) v).2.2.2
  rw [Fintype.sum_eq_single C fun D hD => absurd (hC D) hD, Fintype.sum_eq_single w]
  · obtain ⟨h1, h2, h3, -⟩ := h v w C w
    rw [if_pos (h1.2 rfl), circleEntry, if_pos h2, h3, Matrix.entryLinearMap_apply]
  · intro b hb
    rw [if_neg fun hh => hb ((h v w C b).1.1 hh)]

/-- A chain of the circle is given by its two values. -/
theorem sum_core (F : EnhancedState core.toPD → ℂ) :
    ∑ x, F x = F (coreGen true false) + F (coreGen true true) := by
  have h : (Finset.univ : Finset (EnhancedState core.toPD)) =
      {coreGen true false, coreGen true true} := by decide +kernel
  rw [h, Finset.sum_pair (by decide +kernel)]

/-- The operator of an even element on the circle, on a chain. -/
theorem evenOperator_core (M : Matrix (Fin 2) (Fin 2) ℂ) (v : EnhancedState core.toPD → ℂ)
    (w : Bool) :
    evenOperator ℂ core M v (coreGen true w) =
      M (labelIndex w) 0 * v (coreGen true false) +
        M (labelIndex w) 1 * v (coreGen true true) := by
  show Matrix.vecMul v (evenMatrix ℂ core M) _ = _
  simp only [Matrix.vecMul, dotProduct, sum_core, evenMatrix_core_apply, labelIndex, cond]
  ring

/-- On the circle the odd operators vanish. -/
theorem currentOperator_core_odd (b : Sl) : currentOperator core (0, b) = 0 := by
  have h : ∀ x y, cubeIncidence mulCoeff comulCoeff core.toPD x y = 0 ∧
      cubeIncidence phiMulCoeff phiComulCoeff core.toPD x y = 0 := by decide +kernel
  have hl : lowerOperator core = 0 := by
    refine LinearMap.ext fun v => funext fun y => ?_
    simp [lowerOperator, kComponent, Matrix.vecMul, dotProduct, h]
  have hr : raiseOperator core = 0 := by
    refine LinearMap.ext fun v => funext fun y => ?_
    simp [raiseOperator, kComponent, Matrix.vecMul, dotProduct, h]
  simp [currentOperator, hl, hr, middleOperator]

/-- The operators of the circle respect the brackets of `sl₂`. -/
theorem currentOperator_core_bracket (a c : Sl) :
    currentOperator core (⁅a, c⁆, 0) =
      currentOperator core (a, 0) * currentOperator core (c, 0) -
        currentOperator core (c, 0) * currentOperator core (a, 0) := by
  have hg : ∀ y : EnhancedState core.toPD, ∃ w, y = coreGen true w := by decide +kernel
  refine LinearMap.ext fun v => funext fun y => ?_
  obtain ⟨w, rfl⟩ := hg y
  simp only [currentOperator_even, LinearMap.sub_apply, Pi.sub_apply, Module.End.mul_apply,
    evenOperator_core, LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_two]
  simp only [labelIndex, cond]
  cases w <;> ring

/-- The direction of the circle around the puncture. -/
def coreOrientation : core.toPD.Orientation := AnnularHomologySanity.loopOrientation

/-- All homology of the circle is in even degree. -/
theorem skhParity_core :
    skhParity core coreOrientation 0 = ⊤ ∧
      skhParity core coreOrientation 1 = ⊥ := by
  have hdeg : ∀ x : EnhancedState core.toPD,
      x.homologicalDegree coreOrientation = 0 := by decide +kernel
  constructor
  · rw [Submodule.eq_top_iff']
    intro c
    obtain ⟨u, rfl⟩ := coreEquiv.symm.surjective c
    rw [pi_eq_sum_univ' u, map_sum]
    refine Submodule.sum_mem _ fun x _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem Int.cast_zero
      (Submodule.mem_iSup_of_mem (x.quantumDegree coreOrientation)
        (Submodule.mem_iSup_of_mem (kDegree core x) ?_)))
    refine ⟨⟨Pi.single x 1, by simp [annularDifferential_core]⟩,
      (AnnularHomologySanity.mem_annularPiece_iff _ _ _ _ _ _ _).2 fun y hy => ?_, rfl⟩
    have hyx : y = x := by
      by_contra hne
      exact hy (Pi.single_eq_of_ne hne 1)
    subst hyx
    exact ⟨hdeg y, rfl, rfl⟩
  · simp only [skhParity, iSup_eq_bot]
    intro i hi j k
    refine AnnularHomologySanity.skhPiece_eq_bot _ _ _ _ _ _ fun x hx => ?_
    rw [← hx.1, hdeg x] at hi
    exact absurd hi (by decide)

/-- A real example: on the circle around the puncture the operators induce an action of
`sl₂(∧)` on homology. -/
theorem isAnnularAction_core :
    IsAnnularAction core coreOrientation coreAction := by
  obtain ⟨h0, h1⟩ := skhParity_core
  have hodd : ∀ b : Sl, coreAction (0, b) = 0 := fun b => by
    simp [coreAction, currentOperator_core_odd b]
  refine ⟨⟨by rw [h0, h1]; exact isCompl_top_bot, ?_, ?_⟩, coreAction_class⟩
  · intro i a x hx v hv
    rcases LieSuperalgebraB.exists_of_mem_currentPart ℂ Sl hx with ⟨rfl, b, rfl⟩ | ⟨rfl, b, rfl⟩
    · rw [add_zero]
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
      · rw [h0]
        exact Submodule.mem_top
      · rw [h1, Submodule.mem_bot] at hv ⊢
        rw [hv, map_zero]
    · rw [hodd b, LinearMap.zero_apply]
      exact Submodule.zero_mem _
  · intro i j x y hx hy
    rcases LieSuperalgebraB.exists_of_mem_currentPart ℂ Sl hx with ⟨rfl, a, rfl⟩ | ⟨rfl, a, rfl⟩ <;>
      rcases LieSuperalgebraB.exists_of_mem_currentPart ℂ Sl hy with
        ⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩
    · simp only [slTwoWedge, LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentBracket,
        LinearMap.mk₂_apply, lie_zero, zero_lie, add_zero, ZMod.val_zero, mul_zero, pow_zero,
        one_smul]
      refine LinearMap.ext fun v => ?_
      simp [coreAction, currentOperator_core_bracket, LinearEquiv.conj_apply_apply]
    all_goals
      simp [slTwoWedge, LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentBracket, hodd]

/-- Property. In an action the weight is the annular grading: `h` multiplies the class of a
generator that is a cycle by its annular degree. -/
theorem isAnnularAction_weight :
    ∀ (A : AnnularPD) (o : A.toPD.Orientation)
      (ρ : (↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) × ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ))
        →ₗ[ℂ] Module.End ℂ (SKh ℂ A)), IsAnnularAction A o ρ →
      ∀ h : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ), h.1 = !![1, 0; 0, -1] →
        ∀ (x : EnhancedState A.toPD) (hx : Pi.single x 1 ∈ LinearMap.ker (annularDifferential ℂ A)),
          ρ (h, 0) (SKh.class ℂ A ⟨Pi.single x 1, hx⟩) =
            (kDegree A x : ℂ) • SKh.class ℂ A ⟨Pi.single x 1, hx⟩ := by
  intro A o ρ hρ h hh x hx
  obtain ⟨hm, e⟩ := hρ.2 (h, 0) ⟨Pi.single x 1, hx⟩
  rw [e, ← map_smul]
  refine congrArg _ (Subtype.ext ?_)
  funext y
  show currentOperator A (h, 0) (Pi.single x 1) y = ((kDegree A x : ℂ) • Pi.single x (1 : ℂ)) y
  rw [currentOperator_even, hh, evenOperator_h_eq_kDegree, Pi.smul_apply, Pi.single_apply]
  split_ifs <;> simp

/-- Property. There is at most one action: it is determined on the classes of cycles, which are
all classes. -/
theorem isAnnularAction_unique (A : AnnularPD) (o : A.toPD.Orientation)
    (ρ ρ' : (↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) × ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ))
      →ₗ[ℂ] Module.End ℂ (SKh ℂ A))
    (h : IsAnnularAction A o ρ) (h' : IsAnnularAction A o ρ') : ρ = ρ' := by
  refine LinearMap.ext fun x => LinearMap.ext fun c => ?_
  obtain ⟨z, rfl⟩ := AnnularHomologySanity.class_surjective ℂ A c
  obtain ⟨_, e⟩ := h.2 x z
  obtain ⟨_, e'⟩ := h'.2 x z
  rw [e, e']

/-- Property. In an action the parity is that of the homological degree: an odd element carries
the classes of homological degree `i` to sums of classes of homological degrees of the other
parity. -/
theorem isAnnularAction_odd_degree (A : AnnularPD) (o : A.toPD.Orientation)
    (ρ : (↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) × ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ))
      →ₗ[ℂ] Module.End ℂ (SKh ℂ A))
    (h : IsAnnularAction A o ρ) (b : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) (i j k : ℤ)
    (v : SKh ℂ A) (hv : v ∈ skhPiece ℂ A o i j k) :
    ρ (0, b) v ∈ ⨆ (i' : ℤ) (_ : Odd (i' - i)) (j' : ℤ) (k' : ℤ), skhPiece ℂ A o i' j' k' := by
  have h1 : ((0, b) : Sl × Sl) ∈ slTwoWedge.part 1 := by
    simp [slTwoWedge, LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentPart]
  have hi : v ∈ skhParity A o (i : ZMod 2) :=
    Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem rfl
      (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem k hv)))
  refine (iSup₂_le fun i' (hi' : (i' : ZMod 2) = (i : ZMod 2) + 1) => ?_ :
    skhParity A o ((i : ZMod 2) + 1) ≤ _) (h.1.2.1 1 _ _ h1 v hi)
  refine le_iSup₂_of_le i' ?_ le_rfl
  rw [← ZMod.intCast_eq_one_iff_odd]
  simp [hi']

/-- The zero map is not the action on the circle around the puncture. -/
theorem not_isAnnularAction_zero :
    ¬ IsAnnularAction core coreOrientation 0 := by
  intro h
  obtain ⟨hm, he⟩ := h.2 (slE, 0) ⟨Pi.single (coreGen true true) 1, by
    simp [annularDifferential_core]⟩
  rw [LinearMap.zero_apply, LinearMap.zero_apply, eq_comm, ← (SKh.class ℂ core).map_zero,
    AnnularHomologySanity.class_eq_iff] at he
  simp only [annularDifferential_core, LinearMap.range_zero, Submodule.mem_bot,
    ZeroMemClass.coe_zero, sub_zero] at he
  have h1 := congrFun he (coreGen true false)
  rw [currentOperator_core, Pi.zero_apply] at h1
  exact one_ne_zero h1

/-! ### Brackets of the chain operators -/

/-- Property. On every diagram an even element brackets with an odd one on the chains as in
`sl₂(∧)`. -/
theorem currentOperator_even_odd :
    ∀ (A : AnnularPD) (a b : Sl),
      currentOperator A (a, 0) * currentOperator A (0, b) -
          currentOperator A (0, b) * currentOperator A (a, 0) =
        currentOperator A (0, ⁅a, b⁆) := by
  intro A a b
  simp only [currentOperator_eq_pairOperator, CurrentRelations.pairOperator_apply,
    ZeroMemClass.coe_zero, map_zero, add_zero, zero_add, LieAlgebra.SpecialLinear.sl_bracket]
  exact ((annular_currentRelations ℂ (isAnnularWeight_arcSign A)).even_odd
    (CurrentRelations.sl_diag a) (CurrentRelations.sl_diag b)).symm

/-- Property. On every diagram `v₋₂` and `v₂` square to zero and `v₀` anticommutes with both, as
two odd elements of `sl₂(∧)` do. -/
theorem currentOperator_odd_odd :
    ∀ (A : AnnularPD),
      lowerOperator A * lowerOperator A = 0 ∧ raiseOperator A * raiseOperator A = 0 ∧
        lowerOperator A * middleOperator A + middleOperator A * lowerOperator A = 0 ∧
        raiseOperator A * middleOperator A + middleOperator A * raiseOperator A = 0 := fun A =>
  have r := annular_currentRelations ℂ (isAnnularWeight_arcSign A)
  ⟨r.dMinus_dMinus, r.leePlus_leePlus, r.dMinus_vZero, r.leePlus_vZero⟩

/-- Property. On every diagram the operators of `sl₂` commute with the sutured differential and
`v₂`, `v₋₂`, `v₀` anticommute with it, so all of them pass to homology. -/
theorem operators_comm_differential : ∀ (A : AnnularPD) (o : A.toPD.Orientation),
    (∀ a : Sl, evenOperator ℂ A a.1 * annularDifferential ℂ A =
        annularDifferential ℂ A * evenOperator ℂ A a.1) ∧
      raiseOperator A * annularDifferential ℂ A = -(annularDifferential ℂ A * raiseOperator A) ∧
      lowerOperator A * annularDifferential ℂ A = -(annularDifferential ℂ A * lowerOperator A) ∧
      middleOperator A * annularDifferential ℂ A = -(annularDifferential ℂ A * middleOperator A) :=
  fun A o =>
    ⟨(annularAction_properties A o).1, (annularAction_properties A o).2.1 _ (Or.inl rfl),
      (annularAction_properties A o).2.1 _ (Or.inr (Or.inl rfl)),
      (annularAction_properties A o).2.1 _ (Or.inr (Or.inr rfl))⟩

/-! ### The action on the closed braid -/

/-- No boundary of the closed braid meets the trivial circle labelled `v₊`. -/
theorem annularDifferential_braid_top (v : EnhancedState annularBraid.toPD → ℂ) :
    annularDifferential ℂ annularBraid v (braidGen true []) = 0 := by
  have h : ∀ x, (if kDegree annularBraid (braidGen true []) = kDegree annularBraid x + 0 then
      cubeIncidence mulCoeff comulCoeff annularBraid.toPD x (braidGen true []) else 0) = 0 := by
    decide +kernel
  rw [pi_eq_sum_univ' v, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [map_smul, Pi.smul_apply, annularDifferential, kComponent_single]
  have hx := h x
  split_ifs at hx ⊢ with hk
  · rw [hx, Int.cast_zero, smul_zero]
  · rw [smul_zero]

/-- The generators `v₊ ⊗ v̄₊` and `v₋ ⊗ v̄₋` and the difference of the two others are cycles of
the closed braid. -/
theorem braid_cycles :
    Pi.single (braidGen false []) 1 ∈ LinearMap.ker (annularDifferential ℂ annularBraid) ∧
      Pi.single (braidGen false [1, 2]) 1 ∈ LinearMap.ker (annularDifferential ℂ annularBraid) ∧
      Pi.single (braidGen false [2]) 1 - Pi.single (braidGen false [1]) 1 ∈
        LinearMap.ker (annularDifferential ℂ annularBraid) := by
  let K := fun x y => if kDegree annularBraid y = kDegree annularBraid x + 0 then
    cubeIncidence mulCoeff comulCoeff annularBraid.toPD x y else 0
  have h : ∀ y, K (braidGen false []) y = 0 ∧ K (braidGen false [1, 2]) y = 0 ∧
      K (braidGen false [2]) y - K (braidGen false [1]) y = 0 := by
    decide +kernel
  have hK : ∀ x y, annularDifferential ℂ annularBraid (Pi.single x 1) y = (K x y : ℂ) :=
    fun x y => by
      rw [annularDifferential, kComponent_single]
      simp [K, apply_ite (Int.cast (R := ℂ))]
  refine ⟨?_, ?_, ?_⟩ <;> rw [LinearMap.mem_ker] <;> funext y
  · rw [hK, (h y).1, Int.cast_zero, Pi.zero_apply]
  · rw [hK, (h y).2.1, Int.cast_zero, Pi.zero_apply]
  · rw [map_sub, Pi.sub_apply, hK, hK, ← Int.cast_sub, (h y).2.2, Int.cast_zero, Pi.zero_apply]

/-- A class of the closed braid that meets the trivial circle labelled `v₊` is not zero. -/
theorem class_braid_ne_zero (z : LinearMap.ker (annularDifferential ℂ annularBraid))
    (h : z.1 (braidGen true []) ≠ 0) : SKh.class ℂ annularBraid z ≠ 0 := fun h0 => by
  rw [← (SKh.class ℂ annularBraid).map_zero, AnnularHomologySanity.class_eq_iff] at h0
  obtain ⟨v, hv⟩ := h0
  have := congrFun hv (braidGen true [])
  rw [annularDifferential_braid_top] at this
  simp only [ZeroMemClass.coe_zero, sub_zero] at this
  exact h this.symm

/-- A real example: on the closed braid with two strands and one crossing an action exists in
which `v₂` and `v₋₂` do not vanish on homology, and `v₀` sends the class of
`v₊ ⊗ v̄₋ - v₋ ⊗ v̄₊` to twice the image of that of `v₊ ⊗ v̄₊` under `v₋₂`. -/
theorem isAnnularAction_braid :
    ∃ ρ, IsAnnularAction annularBraid kinkOrientation ρ ∧
      ρ (0, slF) (SKh.class ℂ annularBraid ⟨_, braid_cycles.1⟩) ≠ 0 ∧
      ρ (0, slE) (SKh.class ℂ annularBraid ⟨_, braid_cycles.2.1⟩) ≠ 0 ∧
      ρ (0, slH) (SKh.class ℂ annularBraid ⟨_, braid_cycles.2.2⟩) =
        (2 : ℂ) • ρ (0, slF) (SKh.class ℂ annularBraid ⟨_, braid_cycles.1⟩) := by
  obtain ⟨ρ, hρ⟩ := (annularAction_properties annularBraid kinkOrientation).2.2
  refine ⟨ρ, hρ, ?_, ?_, ?_⟩
  · obtain ⟨hm, e⟩ := hρ.2 (0, slF) ⟨_, braid_cycles.1⟩
    rw [e]
    exact class_braid_ne_zero _ (by simp [currentOperator_braid.1])
  · obtain ⟨hm, e⟩ := hρ.2 (0, slE) ⟨_, braid_cycles.2.1⟩
    rw [e]
    exact class_braid_ne_zero _ (by simp [currentOperator_braid.2.1])
  · obtain ⟨hm, e⟩ := hρ.2 (0, slH) ⟨_, braid_cycles.2.2⟩
    obtain ⟨hm', e'⟩ := hρ.2 (0, slF) ⟨_, braid_cycles.1⟩
    rw [e, e', ← map_smul]
    refine congrArg _ (Subtype.ext ?_)
    obtain ⟨l2, l1, h2, h1⟩ := lowerOperator_raising_braid
    obtain ⟨-, hf, hh⟩ := currentOperator_odd annularBraid
    simp only [SetLike.val_smul, hh, hf, middleOperator, LinearMap.sub_apply,
      Module.End.mul_apply, map_sub, l1, l2, h1, h2, map_zero, map_neg]
    module

/-- The action with its odd part negated is still a representation of `sl₂(∧)` on the homology
of the closed braid, and is not the action. -/
theorem not_isAnnularAction_braid_neg :
    ∀ ρ, IsAnnularAction annularBraid kinkOrientation ρ →
      slTwoWedge.IsModuleRepresentation (skhParity annularBraid kinkOrientation)
          (ρ.comp (LinearMap.id.prodMap (-LinearMap.id))) ∧
        ¬ IsAnnularAction annularBraid kinkOrientation
          (ρ.comp (LinearMap.id.prodMap (-LinearMap.id))) := by
  intro ρ hρ
  set φ : (Sl × Sl) →ₗ[ℂ] Sl × Sl := LinearMap.id.prodMap (-LinearMap.id)
  have hpart : ∀ i x, x ∈ slTwoWedge.part i → φ x ∈ slTwoWedge.part i := by
    intro i x hx
    rcases LieSuperalgebraB.exists_of_mem_currentPart ℂ Sl hx with ⟨rfl, b, rfl⟩ | ⟨rfl, b, rfl⟩
    · simpa [φ] using hx
    · have : φ (0, b) = -(0, b) := by simp [φ]
      rw [this]
      exact Submodule.neg_mem _ hx
  have hbr : ∀ x y, φ (slTwoWedge.bracket x y) = slTwoWedge.bracket (φ x) (φ y) := by
    intro x y
    simp [φ, slTwoWedge, LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentBracket]
    abel
  refine ⟨⟨hρ.1.1, fun i a x hx => hρ.1.2.1 i a (φ x) (hpart i x hx), fun i j x y hx hy => ?_⟩,
    fun h' => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, hbr]
    exact hρ.1.2.2 i j _ _ (hpart i x hx) (hpart j y hy)
  · have e : ρ.comp φ = ρ := isAnnularAction_unique _ _ _ _ h' hρ
    obtain ⟨ρ₀, hρ₀, hne, -⟩ := isAnnularAction_braid
    rw [isAnnularAction_unique _ _ ρ₀ ρ hρ₀ hρ] at hne
    have hv := LinearMap.congr_fun (LinearMap.congr_fun e (0, slF))
      (SKh.class ℂ annularBraid ⟨_, braid_cycles.1⟩)
    have hφ : φ (0, slF) = -(0, slF) := by simp [φ]
    rw [LinearMap.comp_apply, hφ, map_neg, LinearMap.neg_apply] at hv
    refine hne ((smul_eq_zero.1 ?_).resolve_left (two_ne_zero (α := ℂ)))
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.2 hv.symm

/-- Property. The chain operators of `sl₂(∧)` are the values of `Φ` on its lift, with zero
coefficients at `d`, `D` and `x`, and `Φ` sends `d` to the sutured differential. -/
theorem chainAction_values (A : AnnularPD) (x : Sl × Sl) :
    chainAction A (x, 0) = currentOperator A x ∧
      chainAction A (0, 1, 0) = annularDifferential ℂ A := by
  constructor
  · simp [chainAction, currentOperator]
  · simp [chainAction]

/-- `D` acts by the part of Lee's map between generators of one annular degree. -/
theorem chainAction_leeZero (A : AnnularPD) (x y : EnhancedState A.toPD) :
    chainAction A (0, 0, 1, 0) (Pi.single x 1) y =
      if kDegree A y = kDegree A x then ((leePhi A.toPD (Pi.single x 1) y : ℚ) : ℂ) else 0 := by
  have h : chainAction A (0, 0, 1, 0) = kComponent ℂ phiMulCoeff phiComulCoeff A 0 := by
    simp [chainAction]
  rw [h, kComponent_single, add_zero]
  refine if_congr Iff.rfl ?_ rfl
  rw [leePhi, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
  simp

/-- On the closed braid Lee's map keeps no annular degree, so `D` acts by zero there, while `d`
does not. -/
theorem chainAction_braid :
    chainAction annularBraid (0, 0, 1, 0) = 0 ∧ chainAction annularBraid (0, 1, 0) ≠ 0 := by
  constructor
  · have h : chainAction annularBraid (0, 0, 1, 0) =
        kComponent ℂ phiMulCoeff phiComulCoeff annularBraid 0 := by simp [chainAction]
    have h0 : ∀ x y, kDegree annularBraid y = kDegree annularBraid x + 0 →
        cubeIncidence phiMulCoeff phiComulCoeff annularBraid.toPD x y = 0 := by
      decide +kernel
    rw [h]
    refine LinearMap.pi_ext' fun x => LinearMap.ext_ring (funext fun y => ?_)
    simp only [LinearMap.comp_apply, LinearMap.coe_single, kComponent_single, LinearMap.zero_apply,
      Pi.zero_apply]
    split_ifs with hxy
    · rw [h0 x y hxy, Int.cast_zero]
    · rfl
  · obtain ⟨y, hy, hk⟩ : ∃ y, cubeIncidence mulCoeff comulCoeff annularBraid.toPD
        (braidGen false [1]) y ≠ 0 ∧
          kDegree annularBraid y = kDegree annularBraid (braidGen false [1]) + 0 := by
      decide +kernel
    intro h
    have h' := congrFun (LinearMap.congr_fun h (Pi.single (braidGen false [1]) 1)) y
    rw [(chainAction_values annularBraid 0).2, annularDifferential, kComponent_single, if_pos hk,
      LinearMap.zero_apply, Pi.zero_apply] at h'
    exact hy (by exact_mod_cast h')

/-- `x = [v₂, v₋₂]` acts by the anticommutator of the operators of `v₂` and `v₋₂`. -/
theorem chainAction_bracket (A : AnnularPD) :
    chainAction A (0, 0, 0, 1) =
      currentOperator A (0, slE) * currentOperator A (0, slF) +
        currentOperator A (0, slF) * currentOperator A (0, slE) := by
  rw [(currentOperator_odd A).1, (currentOperator_odd A).2.1]
  simp [chainAction]

/-- Property. `x = -[d, D]` acts by minus the anticommutator of the operators of `d` and `D`. -/
theorem chainAction_dg_relation : ∀ A : AnnularPD,
    chainAction A (0, 0, 0, 1) =
      -(chainAction A (0, 1, 0) * chainAction A (0, 0, 1, 0) +
        chainAction A (0, 0, 1, 0) * chainAction A (0, 1, 0)) := fun A => by
  rw [show ((0 : ℂ × ℂ)) = (0, 0) from rfl]
  simp only [FurtherTheory.AnnularCurrent.chainAction_apply, map_zero, zero_smul, zero_add,
    add_zero, one_smul]

/-! ### The Lie superalgebra `sl₂(∧)_dg` -/

/-- The space of `sl₂(∧)_dg`. -/
abbrev Dg : Type := (Sl × Sl) × ℂ × ℂ × ℂ

/-- The nine elements `e`, `f`, `h`, `v₂`, `v₋₂`, `ṽ₀`, `d`, `D`, `x` of `sl₂(∧)_dg`. -/
def dgBasis : Fin 9 → Dg :=
  ![((slE, 0), 0), ((slF, 0), 0), ((slH, 0), 0), ((0, slE), 0), ((0, slF), 0), ((0, slH), 0),
    (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]

/-- The defining relations of `sl₂(∧)_dg` on `e`, `f`, `h`, `v₂`, `v₋₂`, `d`, `D`, with
`ṽ₀ = [e, v₋₂] = -[f, v₂]` and `x = [v₂, v₋₂] = -[d, D]`, `[ṽ₀, ṽ₀] = 2 x`, and `x ≠ 0`. -/
theorem slTwoWedgeDg_relations :
    let B := FurtherTheory.AnnularCurrent.slTwoWedgeDg.bracket
    let g := dgBasis
    B (g 0) (g 1) = g 2 ∧ B (g 2) (g 0) = (2 : ℂ) • g 0 ∧ B (g 2) (g 1) = (-2 : ℂ) • g 1 ∧
      B (g 0) (g 3) = 0 ∧ B (g 1) (g 4) = 0 ∧ B (g 2) (g 3) = (2 : ℂ) • g 3 ∧
      B (g 2) (g 4) = (-2 : ℂ) • g 4 ∧ B (g 0) (g 4) = g 5 ∧ B (g 1) (g 3) = -g 5 ∧
      (∀ k ∈ ([0, 1, 2, 3, 4] : List (Fin 9)), B (g 6) (g k) = 0 ∧ B (g 7) (g k) = 0) ∧
      B (g 6) (g 6) = 0 ∧ B (g 7) (g 7) = 0 ∧ B (g 3) (g 3) = 0 ∧ B (g 4) (g 4) = 0 ∧
      B (g 3) (g 4) = g 8 ∧ B (g 6) (g 7) = -g 8 ∧ B (g 5) (g 5) = (2 : ℂ) • g 8 ∧ g 8 ≠ 0 ∧
      (∀ k ∈ ([0, 1, 2, 8] : List (Fin 9)),
        g k ∈ FurtherTheory.AnnularCurrent.slTwoWedgeDg.part 0) ∧
      (∀ k ∈ ([3, 4, 5, 6, 7] : List (Fin 9)),
        g k ∈ FurtherTheory.AnnularCurrent.slTwoWedgeDg.part 1) := by
  have hef : ⁅slE, slF⁆ = slH ∧ ⁅slH, slE⁆ = (2 : ℂ) • slE ∧ ⁅slH, slF⁆ = (-2 : ℂ) • slF ∧
      ⁅slF, slE⁆ = -slH := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Subtype.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [slE, slF, slH, LieSubalgebra.coe_bracket, Ring.lie_def] <;> norm_num
  obtain ⟨h1, h2, h3, h4⟩ := hef
  simp [dgBasis, FurtherTheory.AnnularCurrent.slTwoWedgeDg, FurtherTheory.AnnularCurrent.dgBracket,
    FurtherTheory.AnnularCurrent.dgPart,
    slTwoWedge, LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentBracket,
    LieSuperalgebraB.currentPart, h1, h2, h3, h4, Matrix.trace_fin_two]
  simp [slE, slF, slH]
  norm_num

/-- Property. `[v₂, v₋₂]` is the ninth basis element `x` and is opposite to `[d, D]`. -/
theorem slTwoWedgeDg_dg_relation :
    ∀ (e f : Sl), e.1 = !![0, 1; 0, 0] → f.1 = !![0, 0; 1, 0] →
      FurtherTheory.AnnularCurrent.slTwoWedgeDg.bracket ((0, e), 0, 0, 0) ((0, f), 0, 0, 0) =
          (0, 0, 0, 1) ∧
        FurtherTheory.AnnularCurrent.slTwoWedgeDg.bracket (0, 1, 0, 0) (0, 0, 1, 0) =
          (0, 0, 0, -1) := by
  intro e f he hf
  simp [FurtherTheory.AnnularCurrent.slTwoWedgeDg, FurtherTheory.AnnularCurrent.dgBracket,
    slTwoWedge, LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentBracket, he, hf,
    Matrix.trace_fin_two]

/-- Property. The nine elements are a basis of `sl₂(∧)_dg`. -/
theorem slTwoWedgeDg_basis :
    Function.Bijective fun c : Fin 9 → ℂ => ∑ k, c k • dgBasis k := by
  let coord : Dg → (Fin 9 → ℂ) := fun u => ![u.1.1.1 0 1, u.1.1.1 1 0, u.1.1.1 0 0, u.1.2.1 0 1,
    u.1.2.1 1 0, u.1.2.1 0 0, u.2.1, u.2.2.1, u.2.2.2]
  refine Function.bijective_iff_has_inverse.2 ⟨coord, fun c => funext fun k => ?_, fun u => ?_⟩
  · simp only [coord, Fin.sum_univ_succ, Fin.sum_univ_zero]
    fin_cases k <;> simp [dgBasis, slE, slF, slH]
  · obtain ⟨⟨a, b⟩, δ, Δ, ξ⟩ := u
    simp only [coord, Fin.sum_univ_succ, Fin.sum_univ_zero]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
    iterate 2
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      fin_cases i <;> fin_cases j <;>
        simp [dgBasis, slE, slF, slH, CurrentRelations.sl_diag]
    all_goals simp [dgBasis]

/-- Property. `sl₂(∧)_dg` is the Lie superalgebra presented by `e`, `f`, `h`, `v₂`, `v₋₂`, `d`,
`D` and their relations: seven elements of any complex Lie superalgebra with these parities and
relations are their images under exactly one homomorphism. -/
theorem slTwoWedgeDg_presentation :
    ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (L : LieSuperalgebraB ℂ M) (e f h v w d D : M),
      (e ∈ L.part 0 ∧ f ∈ L.part 0 ∧ h ∈ L.part 0 ∧
        v ∈ L.part 1 ∧ w ∈ L.part 1 ∧ d ∈ L.part 1 ∧ D ∈ L.part 1) →
      L.bracket e f = h → L.bracket h e = (2 : ℂ) • e → L.bracket h f = (-2 : ℂ) • f →
      L.bracket e v = 0 → L.bracket e w = -L.bracket f v → L.bracket f w = 0 →
      L.bracket h v = (2 : ℂ) • v → L.bracket h w = (-2 : ℂ) • w →
      (∀ y ∈ [e, f, h, v, w], L.bracket d y = 0 ∧ L.bracket D y = 0) →
      L.bracket d d = 0 → L.bracket D D = 0 → L.bracket v v = 0 → L.bracket w w = 0 →
      L.bracket v w + L.bracket d D = 0 →
      ∃! φ : Dg →ₗ[ℂ] M,
        (∀ i u, u ∈ FurtherTheory.AnnularCurrent.slTwoWedgeDg.part i → φ u ∈ L.part i) ∧
        (∀ p q, φ (FurtherTheory.AnnularCurrent.slTwoWedgeDg.bracket p q) = L.bracket (φ p) (φ q)) ∧
        φ (dgBasis 0) = e ∧ φ (dgBasis 1) = f ∧ φ (dgBasis 2) = h ∧ φ (dgBasis 3) = v ∧
        φ (dgBasis 4) = w ∧ φ (dgBasis 6) = d ∧ φ (dgBasis 7) = D := by
  intro M _ _ L e f h v w d D ⟨m1, m2, m3, m4, m5, m6, m7⟩ r1 r2 r3 r4 r5 r6 r7 r8 hy r9 r10 r11
    r12 r13
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hy
  obtain ⟨⟨de, De⟩, ⟨df, Df⟩, ⟨dh, Dh⟩, ⟨dv, Dv⟩, ⟨dw, Dw⟩⟩ := hy
  have r : FurtherTheory.AnnularCurrent.IsDgGenerators L e f h v w d D :=
    ⟨m1, m2, m3, m4, m5, m6, m7, r1, r2, r3, r4, r5, r6, r7, r8, de, df, dh, dv, dw, De, Df, Dh,
      Dv, Dw, r9, r10, r11, r12, r13⟩
  have hsl : FurtherTheory.AnnularCurrent.slOf 1 0 0 = slE ∧
    FurtherTheory.AnnularCurrent.slOf 0 1 0 = slF ∧
      FurtherTheory.AnnularCurrent.slOf 0 0 1 = slH := by
    simp [FurtherTheory.AnnularCurrent.slOf, slE, slF, slH]
  have hg : ∀ φ : Dg →ₗ[ℂ] M, (fun k => φ (FurtherTheory.AnnularCurrent.dgGen k)) =
    ![e, f, h, v, w, d, D] ↔
      (φ (dgBasis 0) = e ∧ φ (dgBasis 1) = f ∧ φ (dgBasis 2) = h ∧ φ (dgBasis 3) = v ∧
        φ (dgBasis 4) = w ∧ φ (dgBasis 6) = d ∧ φ (dgBasis 7) = D) := fun φ => by
    simp [funext_iff, Fin.forall_fin_succ, FurtherTheory.AnnularCurrent.dgGen, dgBasis, hsl]
  simpa only [hg] using FurtherTheory.AnnularCurrent.existsUnique_dgHom r

/-- Property. The homology of `sl₂(∧)_dg` for the differential `[d, -]` is `sl₂(∧) ⊕ ℂ`: the
cycles are the elements without `D`, the boundaries the multiples of `x`, and forgetting `d`, `D`
and `x` carries the bracket to that of `sl₂(∧)`. -/
theorem slTwoWedgeDg_homology :
    (∀ u : Dg, FurtherTheory.AnnularCurrent.slTwoWedgeDg.bracket (dgBasis 6) u = 0 ↔ u.2.2.1 = 0) ∧
      (∀ u : Dg, (∃ p, FurtherTheory.AnnularCurrent.slTwoWedgeDg.bracket (dgBasis 6) p = u) ↔
        ∃ c : ℂ, u = c • dgBasis 8) ∧
      ∀ p q : Dg,
        (FurtherTheory.AnnularCurrent.slTwoWedgeDg.bracket p q).1 = slTwoWedge.bracket p.1 q.1 ∧
          (FurtherTheory.AnnularCurrent.slTwoWedgeDg.bracket p q).2.2.1 = 0 := by
  have h : ∀ u : Dg, FurtherTheory.AnnularCurrent.slTwoWedgeDg.bracket (dgBasis 6) u =
    (-u.2.2.1) • dgBasis 8 := by
    intro u
    simp [dgBasis, FurtherTheory.AnnularCurrent.slTwoWedgeDg,
      FurtherTheory.AnnularCurrent.dgBracket,
      slTwoWedge,
      LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentBracket]
  refine ⟨fun u => ?_, fun u => ⟨fun ⟨p, hp⟩ => ⟨_, hp.symm.trans (h p)⟩, ?_⟩, fun p q => ?_⟩
  · rw [h]
    simp [dgBasis]
  · rintro ⟨c, rfl⟩
    exact ⟨(0, 0, -c, 0), by rw [h]; simp⟩
  · simp [FurtherTheory.AnnularCurrent.slTwoWedgeDg, FurtherTheory.AnnularCurrent.dgBracket]

/-- Property. The bracket adds the integer degrees, `0` on `e`, `f`, `h`, `1` on `v₂`, `v₋₂`,
`ṽ₀`, `d`, `D`, and `2` on `x`: a bracket with an element of degree `1` has no even component of
degree `0`, and one with `x` vanishes. -/
theorem slTwoWedgeDg_degree :
    (∀ p q : Dg, p.1.1 = 0 → (FurtherTheory.AnnularCurrent.slTwoWedgeDg.bracket p q).1.1 = 0) ∧
      ∀ q : Dg, FurtherTheory.AnnularCurrent.slTwoWedgeDg.bracket (dgBasis 8) q = 0 := by
  constructor
  · intro p q hp
    simp [FurtherTheory.AnnularCurrent.slTwoWedgeDg, FurtherTheory.AnnularCurrent.dgBracket,
      slTwoWedge,
      LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentBracket, hp]
  · intro q
    simp [dgBasis, FurtherTheory.AnnularCurrent.slTwoWedgeDg,
      FurtherTheory.AnnularCurrent.dgBracket,
      slTwoWedge,
      LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentBracket]

/-! ### The integer grading -/

/-- Property. In a Lie superalgebra graded by the integers the parity is fixed by the degrees:
the part of parity `i` is the sum of the degrees congruent to `i` modulo two. -/
theorem gradedLieSuperalgebra_part :
    ∀ (R L : Type) [CommRing R] [AddCommGroup L] [Module R L]
      (G : FurtherTheory.AnnularCurrent.GradedLieSuperalgebra R L) (i : ZMod 2),
      G.part i = ⨆ (n : ℤ) (_ : (n : ZMod 2) = i), G.degree n := by
  intro R L _ _ _ G i
  have hle : ∀ j : ZMod 2, (⨆ (n : ℤ) (_ : (n : ZMod 2) = j), G.degree n) ≤ G.part j :=
    fun j => iSup₂_le fun n hn => (G.degree_le_part n).trans_eq (by rw [hn])
  refine le_antisymm (fun u hu => ?_) (hle i)
  have htop : u ∈ (⨆ (n : ℤ) (_ : (n : ZMod 2) = i), G.degree n) ⊔
      (⨆ (n : ℤ) (_ : (n : ZMod 2) = i + 1), G.degree n) := by
    refine (G.isInternal.submodule_iSup_eq_top ▸ iSup_le fun n => ?_ :
      (⊤ : Submodule R L) ≤ _) Submodule.mem_top
    rcases (by decide : ∀ a b : ZMod 2, a = b ∨ a = b + 1) (n : ZMod 2) i with h | h
    · exact le_sup_of_le_left (le_iSup₂_of_le n h le_rfl)
    · exact le_sup_of_le_right (le_iSup₂_of_le n h le_rfl)
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 htop
  have hd : Disjoint (G.part i) (G.part (i + 1)) := by
    rcases (by decide : ∀ j : ZMod 2, j = 0 ∨ j = 1) i with rfl | rfl
    · simpa using G.isCompl.disjoint
    · simpa [(by decide : (1 : ZMod 2) + 1 = 0)] using G.isCompl.disjoint.symm
  have hb0 : b = 0 := Submodule.disjoint_def.1 hd b
    (by simpa using sub_mem hu (hle i ha)) (hle _ hb)
  rwa [hb0, add_zero]

/-- `e`, `f`, `h` have degree `0`, the odd elements of the basis degree `1` and `x` degree `2`;
the degree `2` is the line of `x`, and there is nothing in other degrees. -/
theorem slTwoWedgeDg_degree_values :
    let G := FurtherTheory.AnnularCurrent.slTwoWedgeDg
    (∀ k ∈ ([0, 1, 2] : List (Fin 9)), dgBasis k ∈ G.degree 0) ∧
      (∀ k ∈ ([3, 4, 5, 6, 7] : List (Fin 9)), dgBasis k ∈ G.degree 1) ∧
      dgBasis 8 ∈ G.degree 2 ∧ (∀ u ∈ G.degree 2, ∃ c : ℂ, u = c • dgBasis 8) ∧
      ∀ n : ℤ, n ≠ 0 → n ≠ 1 → n ≠ 2 → G.degree n = ⊥ := by
  intro G
  refine ⟨?_, ?_, ?_, fun u hu => ?_, fun n h0 h1 h2 => ?_⟩
  · simp [G, dgBasis, FurtherTheory.AnnularCurrent.slTwoWedgeDg,
      FurtherTheory.AnnularCurrent.dgDegree, slTwoWedge, LieSuperalgebraB.exteriorCurrent,
      LieSuperalgebraB.currentPart]
  · simp [G, dgBasis, FurtherTheory.AnnularCurrent.slTwoWedgeDg,
      FurtherTheory.AnnularCurrent.dgDegree, slTwoWedge, LieSuperalgebraB.exteriorCurrent,
      LieSuperalgebraB.currentPart]
  · simp [G, dgBasis, FurtherTheory.AnnularCurrent.slTwoWedgeDg,
      FurtherTheory.AnnularCurrent.dgDegree]
  · rcases FurtherTheory.AnnularCurrent.exists_of_mem_dgDegree hu with ⟨h, -⟩ | ⟨h, -⟩ |
      ⟨-, ξ, rfl⟩ | rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact ⟨ξ, by simp [dgBasis]⟩
    · exact ⟨0, by simp⟩
  · simp [G, FurtherTheory.AnnularCurrent.slTwoWedgeDg, FurtherTheory.AnnularCurrent.dgDegree,
      h0, h1, h2]

/-- Nonexample. The degrees cannot be replaced by their parities: no integer grading of the
superalgebra `sl₂(∧)_dg` has `v₂` and `v₋₂` in degree `1` and `x = [v₂, v₋₂]` in degree `0`, and
none has an odd element in degree `0`. -/
theorem gradedLieSuperalgebra_not_parity :
    ∀ G : FurtherTheory.AnnularCurrent.GradedLieSuperalgebra ℂ Dg,
      G.toLieSuperalgebraB = FurtherTheory.AnnularCurrent.slTwoWedgeDg.toLieSuperalgebraB →
        dgBasis 3 ∉ G.degree 0 ∧
          (dgBasis 3 ∈ G.degree 1 → dgBasis 4 ∈ G.degree 1 → dgBasis 8 ∉ G.degree 0) := by
  intro G hG
  refine ⟨fun h => ?_, fun h3 h4 h8 => ?_⟩
  · have h' : dgBasis 3 ∈ G.toLieSuperalgebraB.part 0 := by simpa using G.degree_le_part 0 h
    rw [hG] at h'
    have e := congrArg (fun a : Sl => a.1 0 1)
      (show (dgBasis 3).1.2 = 0 by
        simpa [FurtherTheory.AnnularCurrent.slTwoWedgeDg, FurtherTheory.AnnularCurrent.dgPart,
          slTwoWedge, LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentPart]
          using (Submodule.mem_prod.1 h').1)
    simp [dgBasis, slE] at e
  · have h := G.bracket_mem_degree 1 1 _ _ h3 h4
    rw [hG] at h
    rw [show FurtherTheory.AnnularCurrent.slTwoWedgeDg.bracket (dgBasis 3) (dgBasis 4) = dgBasis 8
      from (slTwoWedgeDg_dg_relation slE slF rfl rfl).1] at h
    have h0 := Submodule.disjoint_def.1
      (G.isInternal.submodule_iSupIndep.pairwiseDisjoint (by decide : (1 + 1 : ℤ) ≠ 0)) _ h h8
    exact absurd h0 (by simp [dgBasis])

/-- Property. `Φ` respects the degrees: an element of degree `n` carries the chains of homological
degree `i` to those of degree `i + n`. -/
theorem chainAction_degree :
    ∀ (A : AnnularPD) (o : A.toPD.Orientation) (n i : ℤ) (u : Dg)
      (z : EnhancedState A.toPD → ℂ),
      u ∈ FurtherTheory.AnnularCurrent.slTwoWedgeDg.degree n →
      (∀ x, z x ≠ 0 → x.homologicalDegree o = i) →
      ∀ y, chainAction A u z y ≠ 0 → y.homologicalDegree o = i + n :=
  fun _ o _ _ _ _ hu hz =>
    (mem_span_generators _ _).1 (FurtherTheory.AnnularCurrent.chainAction_mem_degreeChains o hu
      ((mem_span_generators _ _).2 hz))

/-! ### The homomorphism `Φ` -/

/-- Property. On every diagram `Φ` is a homomorphism of Lie superalgebras into the endomorphisms
of the chains graded by the parity of the homological degree. -/
theorem chainAction_isModuleRepresentation :
    ∀ (A : AnnularPD) (o : A.toPD.Orientation),
      FurtherTheory.AnnularCurrent.slTwoWedgeDg.IsModuleRepresentation
        (fun a => Submodule.span ℂ (Pi.basisFun ℂ (EnhancedState A.toPD) ''
          {x | (x.homologicalDegree o : ZMod 2) = a}))
        (chainAction A) :=
  FurtherTheory.AnnularCurrent.chainAction_isModuleRepresentation

/-- Property. The operators of `sl₂(∧)` induce the action of the homology of `sl₂(∧)_dg`: on a
cycle of `[d, -]`, `Φ` differs from the operator of its part in `sl₂(∧)` by a map that carries
cycles to boundaries. -/
theorem currentOperator_homotopic :
    ∀ (A : AnnularPD) (u : Dg), FurtherTheory.AnnularCurrent.slTwoWedgeDg.bracket (dgBasis 6) u
        = 0 →
      ∀ z, annularDifferential ℂ A z = 0 →
        chainAction A u z - currentOperator A u.1 z ∈
          LinearMap.range (annularDifferential ℂ A) :=
  fun A u hu z hz => FurtherTheory.AnnularCurrent.sub_currentOperator_mem_range A u hu z hz

/-- Property. Two odd elements anticommute on the chains up to the homotopy `∂₀^Lee`. -/
theorem currentOperator_odd_homotopy : ∀ (A : AnnularPD) (b c : Sl),
    currentOperator A (0, b) * currentOperator A (0, c) +
        currentOperator A (0, c) * currentOperator A (0, b) =
      -Matrix.trace (b.1 * c.1) •
        (annularDifferential ℂ A * kComponent ℂ phiMulCoeff phiComulCoeff A 0 +
          kComponent ℂ phiMulCoeff phiComulCoeff A 0 * annularDifferential ℂ A) := by
  intro A b c
  have hp : ∀ b : Sl, (((0, b), 0, 0, 0) : Dg) ∈ FurtherTheory.AnnularCurrent.slTwoWedgeDg.part 1 :=
      fun b => by
    simp [FurtherTheory.AnnularCurrent.slTwoWedgeDg, FurtherTheory.AnnularCurrent.dgPart,
      slTwoWedge,
      LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentPart]
  have h := FurtherTheory.AnnularCurrent.chainAction_bracket A (hp b) (hp c)
  simp only [FurtherTheory.AnnularCurrent.slTwoWedgeDg, FurtherTheory.AnnularCurrent.dgBracket,
    LinearMap.mk₂_apply,
    FurtherTheory.AnnularCurrent.chainAction_apply, slTwoWedge_bracket b c,
    map_zero, zero_add, zero_smul,
    mul_zero, sub_zero, smul_neg, neg_zero, show ((1 : ZMod 2).val : ℕ) = 1 from rfl, pow_one,
    mul_one, add_zero] at h
  linear_combination (norm := module) -h

/-- Property. Two elements of `sl₂ ⊗ 1` bracket on the chains as in `sl₂`. -/
theorem currentOperator_even_even : ∀ (A : AnnularPD) (a c : Sl),
    currentOperator A (a, 0) * currentOperator A (c, 0) -
        currentOperator A (c, 0) * currentOperator A (a, 0) = currentOperator A (⁅a, c⁆, 0) := by
  intro A a c
  simp only [currentOperator_eq_pairOperator, CurrentRelations.pairOperator_apply,
    ZeroMemClass.coe_zero, map_zero, add_zero, LieAlgebra.SpecialLinear.sl_bracket]
  exact ((annular_currentRelations ℂ (isAnnularWeight_arcSign A)).even_even
    (CurrentRelations.sl_diag a) (CurrentRelations.sl_diag c)).symm

/-- The closure of the braid `σ₁σ₁⁻¹` with two strands: the Hopf diagram with one crossing
changed, the puncture between the strands. -/
def cancellingBraid : AnnularPD :=
  ⟨⟨2, hopfEdge, hopfEdge_edge, hopfEdge_ne, PD.overOfOdd (fun c => decide (c = 0)),
      PD.overOfOdd_rot _, 0⟩,
    [Sum.inl ((0 : Fin 2), (0 : ZMod 4)), Sum.inl ((0 : Fin 2), (1 : ZMod 4))], by decide⟩

/-- On the closure of `σ₁σ₁⁻¹` the operators of `v₂` and `v₋₂` do not anticommute, though their
bracket in `sl₂(∧)` is zero, and so `D` does not act by zero there. -/
theorem currentOperator_not_strict :
    slTwoWedge.bracket (0, slE) (0, slF) = 0 ∧
      currentOperator cancellingBraid (0, slE) * currentOperator cancellingBraid (0, slF) +
        currentOperator cancellingBraid (0, slF) * currentOperator cancellingBraid (0, slE) ≠ 0 ∧
      chainAction cancellingBraid (0, 0, 1, 0) ≠ 0 := by
  have hne : currentOperator cancellingBraid (0, slE) * currentOperator cancellingBraid (0, slF) +
      currentOperator cancellingBraid (0, slF) * currentOperator cancellingBraid (0, slE) ≠ 0 := by
    let K := fun (m Δ : Bool → Bool → Bool → ℤ) (r : ℤ)
        (x y : EnhancedState cancellingBraid.toPD) =>
      if kDegree cancellingBraid y = kDegree cancellingBraid x + r then
        cubeIncidence m Δ cancellingBraid.toPD x y else 0
    have h : ∃ x y, (∑ z, (K mulCoeff comulCoeff (-2) x z * K phiMulCoeff phiComulCoeff 2 z y +
        K phiMulCoeff phiComulCoeff 2 x z * K mulCoeff comulCoeff (-2) z y)) ≠ 0 := by
      decide +kernel
    obtain ⟨x, y, hxy⟩ := h
    intro h0
    have e := congrFun (LinearMap.congr_fun h0 (Pi.single x 1)) y
    rw [(currentOperator_odd _).1, (currentOperator_odd _).2.1] at e
    simp [raiseOperator, lowerOperator, kComponent, Matrix.vecMul, dotProduct] at e
    refine hxy (Int.cast_injective (α := ℂ) ?_)
    simp only [K, Int.cast_sum, Int.cast_add, Int.cast_mul, apply_ite (Int.cast (R := ℂ)),
      Int.cast_zero, Finset.sum_add_distrib]
    simp only [mul_ite, ite_mul, zero_mul, mul_zero, ← sub_eq_add_neg] at e ⊢
    exact e
  refine ⟨slTwoWedge_values.2.1, hne, fun hD => hne ?_⟩
  have hD' : kComponent ℂ phiMulCoeff phiComulCoeff cancellingBraid 0 = 0 := by
    simpa [chainAction] using hD
  rw [currentOperator_odd_homotopy, hD']
  simp

end CurrentAlgebraActionSanity

end KhovanovB

end
