import Canon.DefectTQFT.TrivialRT.Spheres
import Canon.Lemmas.DefectTQFT.Bord.Cofaces
import Canon.Lemmas.DefectTQFT.Bord.ModelFacets
import Canon.Lemmas.DefectTQFT.MatrixFrobenius
import Canon.Lemmas.PiTensorProduct.LiftCommute
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Trace

/-!
# Tests for the labels of the trivial Reshetikhin–Turaev theory

Matrix algebras with the counit `n • tr` are surface labels, non-commutative ones; with another
counit they are not, since the counit has to be the trace of the left regular representation.
Vector spaces are lines without sheets, an algebra is a line of its own surface, and two equal
sheets carry a non-trivial rotation, which matches their actions.

The insertions of the matrices are exactly the non-zero scalars: every such scalar occurs, and
nothing else does, in particular no matrix unit and not zero.  Those of two copies of the field
need not be scalars.  The uncompleted labels are the labels whose insertions are all one: for
lines these are the cyclic multimodules over lists of algebras and signs, nothing asked of the
regions.

Two surfaces between the same regions meet, with opposite signs, in the bimodules over their
algebras, and three surfaces with the functions on a finite group meet in the functions on pairs
of group elements.  A surface between different regions does not end at a line, does not meet
itself with one sign, and three surfaces surround a line in one cyclic order only.  The sheets of
a line act together as the tensor product of their algebras or opposite algebras, and this action
determines the label if no rotation keeps the algebras and signs; if one does, a multimodule may
have no cyclic structure.  With three equal sheets it matters which way the rotation carries the actions.
-/

noncomputable section

namespace DefectTQFT.LabelsSanity

open scoped TensorProduct Matrix
open Matrix

/-- The matrices with the counit `n • tr`. -/
def matrixAlgebra (k : Type) [Field k] (n : ℕ) (hn : (n : k) ≠ 0) : SurfaceAlgebra k where
  carrier := Matrix (Fin n) (Fin n) k
  frobenius := MatrixModel.matrixFrobenius k n hn
  mul_copairing := MatrixModel.mul_matrixFrobenius_copairing k n hn

variable {k : Type} [Field k]

theorem single_mul_ne :
    (single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) * single 1 0 1 ≠ single 1 0 1 * single 0 1 1 := by
  intro h
  have h' := congrFun (congrFun h 0) 0
  rw [single_mul_single_same, single_mul_single_same] at h'
  simp at h'

/-- The matrix surface labels are not commutative: the source's algebras need not be. -/
theorem matrixAlgebra_not_comm :
    ∃ (A : SurfaceAlgebra ℚ) (a b : A.carrier), a * b ≠ b * a :=
  ⟨matrixAlgebra ℚ 2 (by norm_num), (single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ),
    (single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ), fun h => single_mul_ne h⟩

/-- Δ-separability fixes the normalisation: on a copy of the ground field the counit is the
identity, so for instance the counit `2 • id` is excluded. -/
theorem counit_eq_one (A : SurfaceAlgebra k) (e : A.carrier ≃ₐ[k] k) :
    A.frobenius.counit 1 = 1 := by
  have hc : ∀ z : A.carrier, A.frobenius.counit z = e z * A.frobenius.counit 1 := fun z => by
    have hz : z = e z • (1 : A.carrier) := e.injective (by simp)
    conv_lhs => rw [hz, map_smul, smul_eq_mul]
  have key : ∀ w : A.carrier ⊗[k] A.carrier,
      TensorProduct.lid k A.carrier (A.frobenius.counit.rTensor A.carrier w) =
        A.frobenius.counit 1 • LinearMap.mul' k A.carrier w := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, LinearMap.mul'_apply]
      rw [hc p]
      exact e.injective (by simp; ring)
    | add p q hp hq => simp [hp, hq, smul_add]
  have h := A.frobenius.lid_rTensor_copairing
  rw [key, A.mul_copairing] at h
  simpa using congrArg e h

/-- The copairing and the counit give every element back: `y = ∑ ε(yᵢ y) xᵢ`. -/
theorem rid_copairing_mul (A : SurfaceAlgebra k) (y : A.carrier) :
    TensorProduct.rid k A.carrier (A.frobenius.counit.lTensor A.carrier
      (A.frobenius.copairing * 1 ⊗ₜ y)) = y := by
  have h : ∀ w, TensorProduct.rid k A.carrier
      (A.frobenius.counit.lTensor A.carrier (y ⊗ₜ 1 * w)) =
        y * TensorProduct.rid k A.carrier (A.frobenius.counit.lTensor A.carrier w) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add p q hp hq => simp [hp, hq, mul_add]
  rw [← A.frobenius.isBimoduleCentral y, h, A.frobenius.rid_lTensor_copairing, mul_one]

/-- **One structure at most.**  The counit of a surface algebra is the trace of the left regular
representation, so the algebra determines it. -/
theorem counit_eq_trace (A : SurfaceAlgebra k) (a : A.carrier) :
    A.frobenius.counit a = LinearMap.trace k A.carrier (LinearMap.mulLeft k a) := by
  let f : A.carrier →ₗ[k] Module.Dual k A.carrier :=
    (LinearMap.mul k A.carrier).compr₂ A.frobenius.counit
  let Φ : A.carrier ⊗[k] A.carrier →ₗ[k] Module.Dual k A.carrier ⊗[k] A.carrier :=
    TensorProduct.map f (LinearMap.mulLeft k a) ∘ₗ (TensorProduct.comm k _ _).toLinearMap
  have h1 : ∀ w y, dualTensorHom k A.carrier A.carrier (Φ w) y =
      a * TensorProduct.rid k A.carrier (A.frobenius.counit.lTensor A.carrier (w * 1 ⊗ₜ y)) :=
    fun w y => by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp [Φ, f]
      | add p q hp hq => simp [hp, hq, add_mul, mul_add]
  have h2 : ∀ w, contractLeft k A.carrier (Φ w) =
      A.frobenius.counit (a * LinearMap.mul' k A.carrier w) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [Φ, f, A.frobenius.counit_mul_comm q, mul_assoc]
    | add p q hp hq => simp [hp, hq, mul_add]
  have h3 : dualTensorHom k A.carrier A.carrier (Φ A.frobenius.copairing) =
      LinearMap.mulLeft k a := LinearMap.ext fun y => by
    rw [h1, rid_copairing_mul]
    rfl
  rw [← h3, LinearMap.trace_eq_contract_apply, h2, A.mul_copairing, mul_one]

/-- **Which algebras.**  The trace form of a surface algebra is non-degenerate: an element is zero
if the left multiplications by all its left multiples have trace zero. -/
theorem eq_zero_of_trace_eq_zero (A : SurfaceAlgebra k) (a : A.carrier)
    (h : ∀ b, LinearMap.trace k A.carrier (LinearMap.mulLeft k (b * a)) = 0) : a = 0 := by
  have h' : ∀ b, A.frobenius.counit (b * a) = 0 := fun b => (counit_eq_trace A _).trans (h b)
  rw [← rid_copairing_mul A a]
  generalize A.frobenius.copairing = w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [h']
  | add p q hp hq => simp [hp, hq, add_mul]

/-- A surface algebra is a separable symmetric Frobenius algebra, its copairing being the
separability idempotent. -/
theorem exists_separableSymmetricFrobeniusStructure (A : SurfaceAlgebra k) :
    ∃ S : Algebra.SeparableSymmetricFrobeniusStructure k A.carrier,
      S.toSymmetricFrobeniusStructure = A.frobenius ∧
        LinearMap.mul' k A.carrier S.copairing = 1 :=
  ⟨⟨A.frobenius, A.frobenius.copairing, A.frobenius.isBimoduleCentral, A.mul_copairing⟩, rfl,
    A.mul_copairing⟩

/-- A surface label on a given algebra without insertion on it. -/
def plainSurface (A : SurfaceAlgebra k) (s t : kˣ) : SurfaceLabel k :=
  ⟨A, 1, s, t⟩

/-- The counit of the `2 × 2` matrices takes the value `4` at the unit. -/
theorem matrixAlgebra_counit_one :
    (matrixAlgebra ℚ 2 (by norm_num)).frobenius.counit (1 : Matrix (Fin 2) (Fin 2) ℚ) = 4 := by
  change (2 : ℕ) • Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℚ) = (4 : ℚ)
  norm_num

/-- The matrices with the insertion `c`, between regions with the insertions `2` and `5`. -/
def weightedMatrices (c : ℚˣ) : SurfaceLabel ℚ where
  toSurfaceAlgebra := matrixAlgebra ℚ 2 (by norm_num)
  euler := Units.map (algebraMap ℚ _).toMonoidHom c
  source := Units.mk0 2 two_ne_zero
  target := Units.mk0 5 (by norm_num)

/-- Every non-zero scalar is an insertion of the matrices, `3` for instance, and the two regions
may differ. -/
theorem exists_weight_three :
    ∃ σ : SurfaceLabel ℚ, (σ.euler : σ.carrier) =
        algebraMap ℚ σ.carrier 3 ∧ (σ.source : ℚ) = 2 ∧ (σ.target : ℚ) = 5 :=
  ⟨weightedMatrices (Units.mk0 3 three_ne_zero), rfl, rfl, rfl⟩

/-- An insertion of a non-trivial algebra is not zero. -/
theorem euler_ne_zero (σ : SurfaceLabel ℚ) (h : (1 : σ.carrier) ≠ 0) :
    (σ.euler : σ.carrier) ≠ 0 := fun h0 => by
  refine h ?_
  have h1 := congrArg Subtype.val σ.euler.mul_inv
  rw [Subalgebra.coe_mul, h0, zero_mul] at h1
  exact h1.symm

/-- An insertion of the `2 × 2` matrices is a non-zero scalar: neither a matrix unit nor zero. -/
theorem euler_matrix (σ : SurfaceLabel ℚ)
    (e : σ.carrier ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) :
    ∃ c : ℚ, c ≠ 0 ∧ e (σ.euler : σ.carrier) = Matrix.scalar (Fin 2) c := by
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single
    (M := e σ.euler.val.val) fun i j _ => by
      obtain ⟨a, ha⟩ := e.surjective (Matrix.single i j 1)
      rw [← ha, commute_iff_eq, ← map_mul, ← map_mul]
      exact congrArg e (Subalgebra.mem_center_iff.1 σ.euler.val.2 a)
  refine ⟨c, fun h0 => euler_ne_zero σ (fun h1 => ?_) ?_, hc.symm⟩
  · have h2 := congrFun (congrFun (congrArg e h1) 0) 0
    rw [map_one, map_zero] at h2
    exact one_ne_zero h2
  · exact e.injective (by rw [← hc, h0, map_zero, map_zero])

/-- Two copies of the ground field. -/
def pairAlgebra (k : Type) [Field k] : SurfaceAlgebra k where
  carrier := k × k
  frobenius :=
    { counit := LinearMap.fst k k k + LinearMap.snd k k k
      copairing := (1, 0) ⊗ₜ (1, 0) + (0, 1) ⊗ₜ (0, 1)
      isBimoduleCentral := fun w => by
        have e : ∀ (r : k) (z : k × k), (r • z) ⊗ₜ[k] z = z ⊗ₜ[k] (r • z) := fun r z =>
          TensorProduct.smul_tmul r z z
        have h₁ : w * (1, 0) = w.1 • ((1, 0) : k × k) := by ext <;> simp
        have h₂ : w * (0, 1) = w.2 • ((0, 1) : k × k) := by ext <;> simp
        simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        rw [h₁, h₂, e, e, ← h₁, ← h₂, mul_comm w, mul_comm w]
      lid_rTensor_copairing := by simp
      rid_lTensor_copairing := by simp
      counit_mul_comm := fun x y => by simp [mul_comm] }
  mul_copairing := by simp

/-- The two copies of the rationals with the insertions `1` and `2`. -/
def weightedPair : SurfaceLabel ℚ where
  toSurfaceAlgebra := pairAlgebra ℚ
  euler :=
    { val := ⟨((1 : ℚ), (2 : ℚ)), Subalgebra.mem_center_iff.2 fun _ => mul_comm (G := ℚ × ℚ) _ _⟩
      inv := ⟨((1 : ℚ), (1 / 2 : ℚ)),
        Subalgebra.mem_center_iff.2 fun _ => mul_comm (G := ℚ × ℚ) _ _⟩
      val_inv := Subtype.ext
        (Prod.ext (one_mul (1 : ℚ)) (mul_one_div_cancel (two_ne_zero (α := ℚ))))
      inv_val := Subtype.ext
        (Prod.ext (one_mul (1 : ℚ)) (one_div_mul_cancel (two_ne_zero (α := ℚ)))) }
  source := 1
  target := 1

/-- **An example.**  An insertion need not be a scalar. -/
theorem exists_euler_not_scalar :
    ∃ σ : SurfaceLabel ℚ, ∀ c : ℚ, (σ.euler : σ.carrier) ≠ algebraMap ℚ σ.carrier c :=
  ⟨weightedPair, fun c h => by
    change ((1 : ℚ), (2 : ℚ)) = (c, c) at h
    rw [Prod.mk.injEq] at h
    linarith [h.1, h.2]⟩

theorem three_ne_zero_zmod_two : ((3 : ℕ) : ZMod 2) ≠ 0 := by decide

/-- **A count.**  Over two elements the matrices of size three carry one label between given
regions: their only insertion is one, although they have more units and more central elements. -/
theorem eq_of_matrices_zmod_two (σ τ : SurfaceLabel (ZMod 2))
    (hσ : σ.toSurfaceAlgebra = matrixAlgebra (ZMod 2) 3 three_ne_zero_zmod_two)
    (hτ : τ.toSurfaceAlgebra = matrixAlgebra (ZMod 2) 3 three_ne_zero_zmod_two) : σ = τ := by
  obtain ⟨A, e, s, t⟩ := σ
  obtain ⟨B, e', s', t'⟩ := τ
  subst hσ hτ
  have hu : ∀ u v : (ZMod 2)ˣ, u = v := by decide
  have he : ∀ u : (Subalgebra.center (ZMod 2) (matrixAlgebra (ZMod 2) 3 three_ne_zero_zmod_two).carrier)ˣ,
      u = 1 := fun u => by
    obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single
      (M := (u.val.val : Matrix (Fin 3) (Fin 3) (ZMod 2))) fun i j _ =>
        Subalgebra.mem_center_iff.1 u.val.2 (Matrix.single i j 1)
    obtain rfl | rfl := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c
    · have h1 := congrArg Subtype.val u.mul_inv
      rw [Subalgebra.coe_mul, ← hc, map_zero] at h1
      have h2 : (0 : Matrix (Fin 3) (Fin 3) (ZMod 2)) = 1 := (zero_mul _).symm.trans h1
      exact absurd (congrFun (congrFun h2 0) 0) (by simp)
    · exact Units.ext (Subtype.ext (hc.symm.trans (map_one _)))
  rw [he e, he e', hu s s', hu t t']

/-- **A count.**  Over three elements two copies of the field carry at least three labels between
the regions `1` and `1`, more than there are scalars. -/
theorem exists_three_labels :
    ∃ σ : Fin 3 → SurfaceLabel (ZMod 3), Function.Injective σ ∧
      ∀ i, (σ i).toSurfaceAlgebra = pairAlgebra (ZMod 3) ∧ (σ i).source = 1 ∧
        (σ i).target = 1 := by
  let e : Fin 3 → (Subalgebra.center (ZMod 3) (pairAlgebra (ZMod 3)).carrier)ˣ := fun i =>
    { val := ⟨(![1, 2, 1] i, ![1, 1, 2] i),
        Subalgebra.mem_center_iff.2 fun _ => mul_comm (G := ZMod 3 × ZMod 3) _ _⟩
      inv := ⟨(![1, 2, 1] i, ![1, 1, 2] i),
        Subalgebra.mem_center_iff.2 fun _ => mul_comm (G := ZMod 3 × ZMod 3) _ _⟩
      val_inv := Subtype.ext (show (![1, 2, 1] i, ![1, 1, 2] i) * (![1, 2, 1] i, ![1, 1, 2] i) = (1 : ZMod 3 × ZMod 3) by revert i; decide)
      inv_val := Subtype.ext (show (![1, 2, 1] i, ![1, 1, 2] i) * (![1, 2, 1] i, ![1, 1, 2] i) = (1 : ZMod 3 × ZMod 3) by revert i; decide) }
  refine ⟨fun i => ⟨pairAlgebra (ZMod 3), e i, 1, 1⟩, fun i j h => ?_, fun i => ⟨rfl, rfl, rfl⟩⟩
  have h' : e i = e j := by injection h
  have h1 : (![1, 2, 1] i, ![1, 1, 2] i) = ((![1, 2, 1] j, ![1, 1, 2] j) : ZMod 3 × ZMod 3) :=
    congrArg (fun u : (Subalgebra.center (ZMod 3) (pairAlgebra (ZMod 3)).carrier)ˣ => u.val.val) h'
  clear h h'
  revert i j; decide

/-- **The labels of the theory itself.**  They are the labels whose insertions are all one. -/
def uncompletedEquiv :
    SurfaceAlgebra k ≃ {σ : SurfaceLabel k // σ.euler = 1 ∧ σ.source = 1 ∧ σ.target = 1} where
  toFun A := ⟨plainSurface A 1 1, rfl, rfl, rfl⟩
  invFun σ := σ.1.toSurfaceAlgebra
  left_inv _ := rfl
  right_inv := fun ⟨⟨A, e, s, t⟩, he, hs, ht⟩ => Subtype.ext <|
    show plainSurface A 1 1 = ⟨A, e, s, t⟩ by
      rw [show e = 1 from he, show s = 1 from hs, show t = 1 from ht]
      rfl

/-- A positive sheet is crossed from the source to the target, a negative one the other way. -/
theorem before_after (σ : SurfaceLabel k) :
    (Sheet.mk σ 1).before = σ.source ∧ (Sheet.mk σ 1).after = σ.target ∧
      (Sheet.mk σ (-1)).before = σ.target ∧ (Sheet.mk σ (-1)).after = σ.source := by
  have h : (-1 : ℤˣ) ≠ 1 := by decide
  exact ⟨if_pos rfl, if_pos rfl, if_neg h, if_neg h⟩

section Turn

variable {k : Type} [Field k] {P : Type 1} {K : StratifiedComplex (trivialRTLabels k P) 0}

/-- The sign of the frame made of the step from the vertex `p` to the surface simplex `t` and a
positive frame of `t`: the normal of `t` leaves the side of `p` if it is `1`, and otherwise it
points to `p`. -/
def stepSign (t : SurfaceCell K) (p : ℕ) : ℤˣ :=
  K.orient (insert p t.cell) * shuffleSign {p} t.cell * K.orient t.cell

theorem stepSign_eq {e : LineCell K} {t : SurfaceCell K} {p q : ℕ} (ht : insert q e.cell = t.cell)
    (hpe : p ∉ e.cell) (hqe : q ∉ e.cell) (hpq : p ≠ q) :
    stepSign t p = K.orient e.cell * K.orient (insert p t.cell) * shuffleSign e.cell {p, q} *
      (if p < q then 1 else -1) * sheetSign e t := by
  have h1 : shuffleSign {p} e.cell = shuffleSign e.cell {p} := by
    have h := shuffleSign_swap e.cell hpe
    rw [show e.cell.card = 2 from e.card_eq, neg_one_sq] at h
    rw [← one_mul (shuffleSign {p} _), ← Int.units_mul_self (shuffleSign e.cell {p}), mul_assoc, h,
      mul_one]
  have h2 : (if p < q then 1 else -1) = shuffleSign {p} {q} := by
    rcases hpq.lt_or_gt with h | h <;>
      simp [shuffleSign, Finset.filter_singleton, h, h.not_gt]
  rw [h2, stepSign, sheetSign, ← ht, Finset.insert_sdiff_cancel hqe, shuffleSign_insert_right hqe,
    h1, shuffleSign_insert_right (Finset.notMem_singleton.2 hpq)]
  rcases Int.units_eq_one_or (shuffleSign e.cell {q}) with h | h <;>
    rcases Int.units_eq_one_or (K.orient e.cell) with h' | h' <;>
    simp [h, h', mul_comm, mul_left_comm, mul_assoc]

/-- **The direction of the circle.**  Let the regions beside every surface have the labels of its
two sides, the source being the side that the normal leaves.  Then the step that reaches a sheet,
when its line is circled in the direction of `DefectTQFT.IsTurn`, comes from the region `before` the
sheet, and the next one enters the region `after` it. -/
theorem label_before_after
    (hK : ∀ (t : SurfaceCell K) (p : ℕ), (K.label (insert p t.cell)).isSome → p ∉ t.cell →
      K.label (insert p t.cell) =
        some (regionLabel (if stepSign t p = 1 then t.label.source else t.label.target)))
    {e : LineCell K} {t : SurfaceCell K} {p q r : ℕ} (ht : insert q e.cell = t.cell)
    (hpq : IsTurn e p q) (hqr : IsTurn e q r) :
    K.label (insert p t.cell) = some (regionLabel (Sheet.mk t.label (sheetSign e t)).before) ∧
      K.label (insert r t.cell) = some (regionLabel (Sheet.mk t.label (sheetSign e t)).after) := by
  obtain ⟨hne, hp, hq, hs, ho⟩ := hpq
  obtain ⟨hne', -, hr, hs', ho'⟩ := hqr
  rw [ht] at hs ho
  rw [Finset.insert_comm, ht] at hs' ho'
  have h : stepSign t p = sheetSign e t := by
    rw [stepSign_eq ht hp hq hne, ho, one_mul]
  have h' : stepSign t r = -sheetSign e t := by
    have hlt : (if r < q then 1 else -1 : ℤˣ) = -(if q < r then 1 else -1) := by
      rcases hne'.lt_or_gt with h | h <;> simp [h, h.not_gt]
    rw [stepSign_eq ht hr hq hne'.symm, Finset.pair_comm, hlt, mul_neg, ho', neg_one_mul]
  rw [hK t p hs (by simp [← ht, hp, hne]), hK t r hs' (by simp [← ht, hr, hne'.symm]), h, h']
  obtain ⟨h1, h2, h3, h4⟩ := before_after t.label
  rcases Int.units_eq_one_or (sheetSign e t) with hs | hs <;>
    simp [hs, h1, h2, h3, h4]

end Turn

/-- The region before the first sheet is the one after the last. -/
theorem bulk_eq_after (x : LineMultimodule k) (i : Fin x.size) (h : (finRotate x.size i : ℕ) = 0) :
    x.bulk = (x.sheet i).after :=
  (x.bulk_eq _ h).trans (x.after_eq i).symm

/-- Vector spaces are the labels of lines without sheets. -/
def spaceLine (φ : kˣ) (d : ℕ) : LineMultimodule k where
  size := 0
  sheet i := i.elim0
  bulk := φ
  bulk_eq i := i.elim0
  after_eq i := i.elim0
  carrier := Fin d → k
  act i := i.elim0
  act_one i := i.elim0
  act_mul i := i.elim0
  act_comm i := i.elim0
  rotate _ _ := LinearEquiv.refl k _
  rotate_eq_refl _ _ _ := rfl
  rotate_add _ _ _ _ _ := rfl
  rotate_act _ _ i := i.elim0

/-- The regular action, from the left for the sign `1` and from the right otherwise. -/
def regularAct (A : SurfaceAlgebra k) (ε : ℤˣ) : A.carrier →ₗ[k] Module.End k A.carrier :=
  if ε = 1 then LinearMap.mul k A.carrier else (LinearMap.mul k A.carrier).flip

theorem regularAct_one (A : SurfaceAlgebra k) (ε : ℤˣ) : regularAct A ε 1 = 1 := by
  refine LinearMap.ext fun x => ?_
  unfold regularAct
  split_ifs
  · exact one_mul x
  · exact mul_one x

theorem regularAct_mul (A : SurfaceAlgebra k) (ε : ℤˣ) (a b : A.carrier) :
    regularAct A ε (a * b) =
      if ε = 1 then regularAct A ε a * regularAct A ε b
      else regularAct A ε b * regularAct A ε a := by
  refine LinearMap.ext fun x => ?_
  unfold regularAct
  split_ifs
  · exact mul_assoc a b x
  · exact (mul_assoc x a b).symm

/-- An algebra as a line in a surface of its own with the sign `ε`: the regular module of the
algebra or of its opposite. -/
def regularLine (A : SurfaceAlgebra k) (ε : ℤˣ) : LineMultimodule k where
  size := 1
  sheet _ := ⟨plainSurface A 1 1, ε⟩
  bulk := 1
  bulk_eq i _ := by simp [Sheet.before, plainSurface]
  after_eq i := by simp [Sheet.before, Sheet.after, plainSurface]
  carrier := A.carrier
  act _ := regularAct A ε
  act_one _ := regularAct_one A ε
  act_mul _ a b := regularAct_mul A ε a b
  act_comm i j h := absurd (Subsingleton.elim i j) h
  rotate _ _ := LinearEquiv.refl k _
  rotate_eq_refl _ _ _ := rfl
  rotate_add _ _ _ _ _ := rfl
  rotate_act r hr i a b h x := by
    obtain rfl := eq_of_heq h
    rfl

/-- A negative sheet acts as the opposite algebra. -/
theorem act_mul_neg (x : LineMultimodule k) (i : Fin x.size) (h : (x.sheet i).sign = -1)
    (a b : (x.sheet i).surface.carrier) : x.act i (a * b) = x.act i b * x.act i a := by
  rw [x.act_mul, h, if_neg (by decide)]

/-- Both signs occur with a non-commutative algebra. -/
theorem regularLine_sign (A : SurfaceAlgebra k) (ε : ℤˣ) (i : Fin (regularLine A ε).size) :
    ((regularLine A ε).sheet i).sign = ε :=
  rfl

/-- The ground field as a surface algebra. -/
def unitAlgebra (k : Type) [Field k] : SurfaceAlgebra k where
  carrier := k
  frobenius :=
    { counit := LinearMap.id
      copairing := 1 ⊗ₜ 1
      isBimoduleCentral := fun w => by
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        conv_lhs => rw [show w = w • (1 : k) by simp, TensorProduct.smul_tmul]
        simp
      lid_rTensor_copairing := by simp
      rid_lTensor_copairing := by simp
      counit_mul_comm := fun x y => by simp [mul_comm] }
  mul_copairing := by simp

/-- A rotation that keeps the list carries a sheet that acts by a scalar to one that acts by the
same scalar, so equal sheets that act by different characters have no such rotation between
them. -/
theorem act_rotate_of_scalar (x : LineMultimodule k) (r : ℕ)
    (hr : ∀ i, x.sheet ((finRotate x.size ^ r) i) = x.sheet i) (i : Fin x.size)
    (a : (x.sheet i).surface.carrier)
    (b : (x.sheet ((finRotate x.size ^ r) i)).surface.carrier) (hab : HEq a b) (c : k)
    (h : ∀ v, x.act i a v = c • v) (v : x.carrier) :
    x.act ((finRotate x.size ^ r) i) b v = c • v := by
  obtain ⟨w, rfl⟩ := (x.rotation r hr).surjective v
  rw [← x.rotation_act r hr i a b hab w, h, map_smul]

/-- The swap of the two coordinates, as often as `r` says. -/
def swapPow (r : ℕ) : (Fin 2 → k) ≃ₗ[k] (Fin 2 → k) :=
  LinearEquiv.funCongrLeft k k (finRotate 2 ^ r)

/-- Two equal sheets on the plane: the rotation that exchanges them acts by the swap. -/
def swapLine (k : Type) [Field k] : LineMultimodule k where
  size := 2
  sheet _ := ⟨plainSurface (unitAlgebra k) 1 1, 1⟩
  bulk := 1
  bulk_eq i _ := by simp [Sheet.before, plainSurface]
  after_eq i := by simp [Sheet.before, Sheet.after, plainSurface]
  carrier := Fin 2 → k
  act _ := LinearMap.lsmul k (Fin 2 → k)
  act_one _ := by ext x : 1; exact one_smul k _
  act_mul _ a b := by
    rw [if_pos rfl]
    exact LinearMap.ext fun x => mul_smul (α := k) a b x
  act_comm _ _ _ a b := LinearMap.ext fun x => smul_comm (M := k) (N := k) a b x
  rotate r _ := swapPow r
  rotate_eq_refl r _ h := by
    ext x i
    simp [swapPow, h]
  rotate_add r s _ _ _ := by
    have hc : ∀ i, (finRotate 2 ^ (r + s)) i = (finRotate 2 ^ s) ((finRotate 2 ^ r) i) :=
      fun i => by rw [add_comm, pow_add, Equiv.Perm.mul_apply]
    ext x i
    simp [swapPow, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, hc]
  rotate_act r _ i a b h x := by
    obtain rfl := eq_of_heq h
    exact map_smul (swapPow r) (show k from a) x

/-- The rotation of two equal sheets is a symmetry that moves vectors. -/
theorem swapLine_rotation :
    ∃ (x : LineMultimodule ℚ) (hr : ∀ i, x.sheet ((finRotate x.size ^ 1) i) = x.sheet i)
      (v : x.carrier),
      x.rotation 1 hr v ≠ v :=
  ⟨swapLine ℚ, fun _ => rfl, show Fin 2 → ℚ from ![1, 0], fun h => by
    change swapPow 1 (![1, 0] : Fin 2 → ℚ) = ![1, 0] at h
    have := congrFun h 0
    simp [swapPow, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply] at this⟩

/-- **The lines of the theory itself.**  A cyclic multimodule over a list of algebras and signs
is a line label without insertions: nothing is asked of the regions. -/
def plainLine {n : ℕ} (A : Fin n → SurfaceAlgebra k) (ε : Fin n → ℤˣ) (V : Type)
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    (act : ∀ i, (A i).carrier →ₗ[k] Module.End k V) (hone : ∀ i, act i 1 = 1)
    (hmul : ∀ i a b, act i (a * b) = if ε i = 1 then act i a * act i b else act i b * act i a)
    (hcomm : ∀ i j, i ≠ j → ∀ a b, Commute (act i a) (act j b))
    (rot : ∀ r : ℕ,
      (∀ i, A ((finRotate n ^ r) i) = A i ∧ ε ((finRotate n ^ r) i) = ε i) → V ≃ₗ[k] V)
    (hrefl : ∀ r hr, finRotate n ^ r = 1 → rot r hr = LinearEquiv.refl k V)
    (hadd : ∀ r s hr hs hrs, rot (r + s) hrs = (rot s hs).trans (rot r hr))
    (hact : ∀ r hr i a b, HEq a b → ∀ v,
      rot r hr (act i a v) = act ((finRotate n ^ r) i) b (rot r hr v)) :
    LineMultimodule k where
  size := n
  sheet i := ⟨plainSurface (A i) 1 1, ε i⟩
  bulk := 1
  bulk_eq i _ := by simp [Sheet.before, plainSurface]
  after_eq i := by simp [Sheet.before, Sheet.after, plainSurface]
  carrier := V
  act := act
  act_one := hone
  act_mul := hmul
  act_comm := hcomm
  rotate r h :=
    rot r fun i => ⟨congrArg Prod.fst (h i), congrArg Prod.snd (h i)⟩
  rotate_eq_refl r _ hr := hrefl r _ hr
  rotate_add r s _ _ _ := hadd r s _ _ _
  rotate_act r _ i a b h v := hact r _ i a b h v

/-- **Nothing more.**  Every line label without insertions, on its region and on its sheets, is
the label of a cyclic multimodule over its algebras and signs. -/
theorem eq_plainLine (x : LineMultimodule k) (hb : x.bulk = 1)
    (h : ∀ i, (x.sheet i).surface.euler = 1 ∧ (x.sheet i).surface.source = 1 ∧
      (x.sheet i).surface.target = 1) :
    ∃ (A : Fin x.size → SurfaceAlgebra k) (ε : Fin x.size → ℤˣ) (V : Type)
      (_ : AddCommGroup V) (_ : Module k V) (_ : Module.Finite k V)
      (act : ∀ i, (A i).carrier →ₗ[k] Module.End k V),
      ∃ hone hmul hcomm rot hrefl hadd hact,
      x = plainLine A ε V act hone hmul hcomm rot hrefl hadd hact := by
  obtain ⟨n, sheet, bulk, h0, hm, V, act, h1, hmul, hcomm, rot, hr, hrs, hra⟩ := x
  obtain rfl : bulk = 1 := hb
  obtain ⟨A, hA⟩ : ∃ A : Fin n → SurfaceAlgebra k, A = fun i => (sheet i).surface.toSurfaceAlgebra :=
    ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin n → ℤˣ, e = fun i => (sheet i).sign := ⟨_, rfl⟩
  obtain rfl : sheet = fun i => ((plainSurface (A i) 1 1, e i) : Sheet k) := by
    subst hA he
    funext i
    dsimp only [Sheet.surface, Sheet.sign]
    obtain ⟨h₁, h₂, h₃⟩ := h i
    change (sheet i).1.euler = 1 at h₁
    change (sheet i).1.source = 1 at h₂
    change (sheet i).1.target = 1 at h₃
    revert h₁ h₂ h₃
    generalize sheet i = p
    obtain ⟨⟨B, u, s, t⟩, η⟩ := p
    intro h₁ h₂ h₃
    obtain rfl : u = 1 := h₁
    obtain rfl : s = 1 := h₂
    obtain rfl : t = 1 := h₃
    rfl
  exact ⟨A, e, V, inferInstance, inferInstance, inferInstance, act, h1, hmul, hcomm,
    fun r h' => rot r fun i => Prod.ext (h' i).1 (h' i).2,
    fun r _ hh => hr r _ hh, fun r s _ _ _ => hrs r s _ _ _,
    fun r _ i a b hab v => hra r _ i a b hab v, rfl⟩

/-- **No sheets.**  Every space, in every region, is the label of a line in no surface. -/
theorem exists_space_line (φ : kˣ) (d : ℕ) :
    ∃ x : LineMultimodule k, x.size = 0 ∧ x.bulk = φ ∧ Module.finrank k x.carrier = d :=
  ⟨spaceLine φ d, rfl, rfl, Module.finrank_fin_fun k⟩

/-- A power of the rotation that fixes one place is trivial. -/
theorem finRotate_pow_eq_one {n : ℕ} (r : ℕ) (i : Fin n) (h : (finRotate n ^ r) i = i) :
    finRotate n ^ r = 1 := by
  obtain _ | _ | m := n
  · exact i.elim0
  · exact Equiv.ext fun _ => Fin.ext (by omega)
  · refine (isCycle_finRotate (n := m)).pow_eq_one_iff.2 ⟨i, ?_, h⟩
    rw [← Equiv.Perm.mem_support, support_finRotate]
    exact Finset.mem_univ i

/-- The full rotation is trivial. -/
theorem finRotate_pow_self (n : ℕ) : finRotate n ^ n = 1 := by
  obtain _ | _ | m := n
  · rfl
  · exact Equiv.ext fun _ => Fin.ext (by omega)
  · have := (isCycle_finRotate (n := m)).orderOf
    rw [support_finRotate, Finset.card_univ, Fintype.card_fin] at this
    exact orderOf_dvd_iff_pow_eq_one.1 this.dvd

/-- A multimodule over a list in which the algebra and the sign at `p` occur once, so that no
rotation keeps the algebras and signs. -/
def rigidLine {n : ℕ} (L : Fin n → Sheet k) (φ : kˣ)
    (hφ : ∀ i : Fin n, (i : ℕ) = 0 → φ = (L i).before)
    (hL : ∀ i, (L i).after = (L (finRotate n i)).before) {V : Type} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (ρ : ∀ i, (L i).surface.carrier →ₗ[k] Module.End k V)
    (hone : ∀ i, ρ i 1 = 1)
    (hmul : ∀ i a b, ρ i (a * b) = if (L i).sign = 1 then ρ i a * ρ i b else ρ i b * ρ i a)
    (hcomm : ∀ i j, i ≠ j → ∀ a b, Commute (ρ i a) (ρ j b)) (p : Fin n)
    (hp : ∀ i, (L i).uncompleted = (L p).uncompleted → i = p) : LineMultimodule k where
  size := n
  sheet := L
  bulk := φ
  bulk_eq := hφ
  after_eq := hL
  carrier := V
  act := ρ
  act_one := hone
  act_mul := hmul
  act_comm := hcomm
  rotate _ _ := LinearEquiv.refl k V
  rotate_eq_refl _ _ _ := rfl
  rotate_add _ _ _ _ _ := rfl
  rotate_act r hr i a b h x := by
    have key : ∀ (j : Fin n) (b : (L j).surface.carrier), j = i → HEq a b →
        ρ i a x = ρ j b x := by
      rintro _ b rfl hb
      rw [eq_of_heq hb]
    refine key _ b ?_ h
    rw [finRotate_pow_eq_one r p (hp _ (hr p))]
    rfl

/-- **Bimodules.**  Two surfaces between the same two regions meet, with opposite signs, in the
lines given by the bimodules over their algebras: the first algebra acts from the left and the
second from the right. -/
theorem exists_bimodule_line (σ τ : SurfaceLabel k) (hs : σ.source = τ.source)
    (ht : σ.target = τ.target) {M : Type} [AddCommGroup M] [Module k M] [Module.Finite k M]
    (l : σ.carrier →ₐ[k] Module.End k M) (r : τ.carrierᵐᵒᵖ →ₐ[k] Module.End k M)
    (h : ∀ a b, Commute (l a) (r b)) :
    ∃ (x : LineMultimodule k) (p q : Fin x.size) (e : x.carrier ≃ₗ[k] M),
      x.size = 2 ∧ x.sheet p = (σ, 1) ∧ x.sheet q = (τ, -1) ∧
        (∀ (a : (x.sheet p).surface.carrier) (b : σ.carrier), HEq a b →
          ∀ v, e (x.act p a v) = l b (e v)) ∧
        ∀ (a : (x.sheet q).surface.carrier) (b : τ.carrier), HEq a b →
          ∀ v, e (x.act q a v) = r (MulOpposite.op b) (e v) := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  let L : Fin 2 → Sheet k := ![(σ, 1), (τ, -1)]
  let ρ : ∀ i, (L i).surface.carrier →ₗ[k] Module.End k M := fun i =>
    match i with
    | 0 => l.toLinearMap
    | 1 => r.toLinearMap ∘ₗ (MulOpposite.opLinearEquiv k).toLinearMap
  have h1 : ∀ i : Fin 2, (i : ℕ) = 0 → σ.source = (L i).before := fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    exact (if_pos rfl).symm
  have h2 : ∀ i, (L i).after = (L (finRotate 2 i)).before := fun i => by
    fin_cases i
    · exact (if_pos rfl).trans (ht.trans (if_neg hne).symm)
    · exact (if_neg hne).trans (hs.symm.trans (if_pos rfl).symm)
  have h3 : ∀ i, ρ i 1 = 1 := fun i => by
    fin_cases i
    · exact map_one l
    · exact map_one r
  have h4 : ∀ i a b, ρ i (a * b) =
      if (L i).sign = 1 then ρ i a * ρ i b else ρ i b * ρ i a := fun i a b => by
    fin_cases i
    · exact (map_mul l a b).trans (if_pos rfl).symm
    · exact (map_mul r (MulOpposite.op b) (MulOpposite.op a)).trans (if_neg hne).symm
  have h5 : ∀ i j, i ≠ j → ∀ a b, Commute (ρ i a) (ρ j b) := fun i j hij a b => by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h a _
    · exact (h b _).symm
    · exact absurd rfl hij
  have h6 : ∀ i, (L i).uncompleted = (L 0).uncompleted → i = 0 := fun i hi => by
    fin_cases i
    · rfl
    · exact absurd (congrArg Prod.snd hi) hne
  refine ⟨rigidLine L σ.source h1 h2 ρ h3 h4 h5 0 h6, (0 : Fin 2), (1 : Fin 2),
    LinearEquiv.refl k M, rfl, rfl, rfl, fun a b hab v => ?_, fun a b hab v => ?_⟩
  · obtain rfl := eq_of_heq hab
    rfl
  · obtain rfl := eq_of_heq hab
    rfl

/-- The functions on a finite set. -/
def functionsOn (k : Type) [Field k] (ι : Type) [Fintype ι] [DecidableEq ι] :
    SurfaceAlgebra k where
  carrier := ι → k
  frobenius :=
    { counit := ∑ i, LinearMap.proj i
      copairing := ∑ i, Pi.single i (1 : k) ⊗ₜ[k] Pi.single i (1 : k)
      isBimoduleCentral := fun w => by
        have h : ∀ i : ι, w * Pi.single i (1 : k) = w i • Pi.single i (1 : k) := fun i => by
          ext j; by_cases hj : j = i <;> simp [hj]
        have h' : ∀ i : ι, Pi.single i (1 : k) * w = w i • Pi.single i (1 : k) := fun i => by
          rw [mul_comm, h]
        simp only [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          mul_one, h, h', TensorProduct.smul_tmul]
      lid_rTensor_copairing := by
        simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, LinearMap.sum_apply,
          LinearMap.proj_apply, Finset.sum_pi_single', Finset.mem_univ, if_true, one_smul]
        exact Finset.univ_sum_single (1 : ι → k)
      rid_lTensor_copairing := by
        simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, LinearMap.sum_apply,
          LinearMap.proj_apply, Finset.sum_pi_single', Finset.mem_univ, if_true, one_smul]
        exact Finset.univ_sum_single (1 : ι → k)
      counit_mul_comm := fun x y => by rw [mul_comm] }
  mul_copairing := by
    simp only [map_sum, LinearMap.mul'_apply, ← Pi.single_mul, mul_one]
    exact Finset.univ_sum_single (1 : ι → k)

/-- **The line of a graded category.**  Three surfaces between three regions `0`, `1`, `2`, all
with the functions on a finite group `G`, meet in the line of the functions on `G × G`: the
surface between `0` and `2` acts through the product of the two group elements, the surfaces
between `1` and `2` and between `0` and `1`, which are crossed backwards, through one of them. -/
theorem exists_group_line (G : Type) [Group G] [Fintype G] [DecidableEq G] (φ : Fin 3 → kˣ) :
    ∃ (x : LineMultimodule k) (h : x.size = 3) (e : x.carrier ≃ₗ[k] (G × G → k)),
      (∀ i, x.sheet (Fin.cast h.symm i) = ![(plainSurface (functionsOn k G) (φ 0) (φ 2), 1),
        (plainSurface (functionsOn k G) (φ 1) (φ 2), -1),
        (plainSurface (functionsOn k G) (φ 0) (φ 1), -1)] i) ∧
      ∀ (i : Fin 3) (a : (x.sheet (Fin.cast h.symm i)).surface.carrier) (f : G → k), HEq a f →
        ∀ v p, e (x.act (Fin.cast h.symm i) a v) p = f (![p.1 * p.2, p.2, p.1] i) * e v p := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  let s : Fin 3 → kˣ := ![φ 0, φ 1, φ 0]
  let t : Fin 3 → kˣ := ![φ 2, φ 2, φ 1]
  let ε : Fin 3 → ℤˣ := ![1, -1, -1]
  let g : G × G → Fin 3 → G := fun p => ![p.1 * p.2, p.2, p.1]
  let L : Fin 3 → Sheet k := fun i => (plainSurface (functionsOn k G) (s i) (t i), ε i)
  let ρ : ∀ i, (L i).surface.carrier →ₗ[k] Module.End k (G × G → k) := fun i =>
    LinearMap.mul k (G × G → k) ∘ₗ LinearMap.funLeft k k fun p => g p i
  have h1 : ∀ i : Fin 3, (i : ℕ) = 0 → φ 0 = (L i).before := fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    exact (if_pos rfl).symm
  have h2 : ∀ i, (L i).after = (L (finRotate 3 i)).before := fun i => by
    fin_cases i
    · exact (if_pos rfl).trans (if_neg hne).symm
    · exact (if_neg hne).trans (if_neg hne).symm
    · exact (if_neg hne).trans (if_pos rfl).symm
  have h3 : ∀ i, ρ i 1 = 1 := fun i => LinearMap.ext fun v => one_mul v
  have h4 : ∀ i a b, ρ i (a * b) = ρ i a * ρ i b := fun i a b =>
    LinearMap.ext fun v => mul_assoc (G := G × G → k) _ _ v
  have h5 : ∀ i j a b, Commute (ρ i a) (ρ j b) := fun i j a b =>
    LinearMap.ext fun v => mul_left_comm (G := G × G → k) _ _ v
  have h6 : ∀ i, (L i).uncompleted = (L 0).uncompleted → i = 0 := fun i hi => by
    have := congrArg Prod.snd hi
    fin_cases i
    · rfl
    · exact absurd this hne
    · exact absurd this hne
  refine ⟨rigidLine L (φ 0) h1 h2 ρ h3 (fun i a b => ?_) (fun i j _ => h5 i j) 0 h6, rfl,
    LinearEquiv.refl k _, fun i => ?_, fun i a f haf v p => ?_⟩
  · rw [h4]
    split_ifs
    · rfl
    · exact h5 i i a b
  · fin_cases i <;> rfl
  · obtain rfl := eq_of_heq haf
    rfl

/-- **One sheet.**  A surface between different regions does not end at a line. -/
theorem not_exists_end (σ : SurfaceLabel k) (h : σ.source ≠ σ.target) :
    ¬ ∃ x : LineMultimodule k, x.size = 1 ∧ ∀ i, (x.sheet i).surface = σ := by
  rintro ⟨⟨n, L, φ, h0, hm, V, ρ, h1, hmul, hcomm, rot, hrefl, hadd, hact⟩, rfl, hL⟩
  have h2 := hm 0
  rw [finRotate_one, Equiv.refl_apply] at h2
  have h3 : (L 0).surface = σ := hL 0
  unfold Sheet.after Sheet.before at h2
  rw [h3] at h2
  split_ifs at h2
  · exact h h2.symm
  · exact h h2

/-- **Two sheets of one sign.**  A surface between different regions does not meet itself in such
a line. -/
theorem not_exists_equal_signs (σ : SurfaceLabel k) (h : σ.source ≠ σ.target) (ε : ℤˣ) :
    ¬ ∃ x : LineMultimodule k, x.size = 2 ∧ ∀ i, x.sheet i = (σ, ε) := by
  rintro ⟨⟨n, L, φ, h0, hm, V, ρ, h1, hmul, hcomm, rot, hrefl, hadd, hact⟩, rfl, hL⟩
  have h2 := hm (0 : Fin 2)
  have hL' : ∀ i, L i = (σ, ε) := hL
  rw [hL', hL'] at h2
  unfold Sheet.after Sheet.before at h2
  split_ifs at h2
  · exact h h2.symm
  · exact h h2

/-- **The cyclic order.**  Three surfaces between three regions `0`, `1`, `2`, a positive one from
`0` to `2` and negative ones from `0` to `1` and from `1` to `2`, do not surround a line in this
order, although each region has two of them: the line would be circled the other way. -/
theorem not_exists_other_order (A : SurfaceAlgebra k) (φ : Fin 3 → kˣ) (h : φ 1 ≠ φ 2) :
    ¬ ∃ (x : LineMultimodule k) (h3 : x.size = 3), ∀ i, x.sheet (Fin.cast h3.symm i) =
      ![(plainSurface A (φ 0) (φ 2), 1), (plainSurface A (φ 0) (φ 1), -1),
        (plainSurface A (φ 1) (φ 2), -1)] i := by
  rintro ⟨x, h3, hL⟩
  have key : ∀ (m : ℕ) (hm : x.size = m) (i : Fin m), (x.sheet (Fin.cast hm.symm i)).after =
      (x.sheet (Fin.cast hm.symm (finRotate m i))).before := by
    rintro _ rfl i
    exact x.after_eq i
  have h2 := key 3 h3 0
  rw [hL, hL] at h2
  exact h h2.symm

/-- The regions around a line close up: the quotients of the insertions on the two sides of its
sheets, each in the direction in which the sheet is crossed, have the product one. -/
theorem prod_target_div_source (x : LineMultimodule k) :
    ∏ i, ((x.sheet i).surface.target / (x.sheet i).surface.source) ^ ((x.sheet i).sign : ℤ) =
      1 := by
  have h : ∀ s : Sheet k, (s.surface.target / s.surface.source) ^ (s.sign : ℤ) =
      s.after / s.before := fun s => by
    unfold Sheet.after Sheet.before
    obtain h | h := Int.units_eq_one_or s.sign
    · simp [h]
    · have : (-1 : ℤˣ) ≠ 1 := by decide
      simp [h, this]
  simp only [h, Finset.prod_div_distrib]
  rw [div_eq_one, ← Equiv.prod_comp (finRotate x.size) fun i => (x.sheet i).before]
  exact Finset.prod_congr rfl fun i _ => x.after_eq i

/-- **A module over the tensor product.**  All sheets act together through the tensor product of
the algebras of the positive sheets and the opposite algebras of the negative ones. -/
theorem existsUnique_tensorAction (x : LineMultimodule k) (B : Fin x.size → Type)
    [∀ i, Ring (B i)] [∀ i, Algebra k (B i)] (e : ∀ i, (x.sheet i).surface.carrier ≃ₗ[k] B i)
    (hone : ∀ i, e i 1 = 1)
    (hmul : ∀ i a b,
      e i (a * b) = if (x.sheet i).sign = 1 then e i a * e i b else e i b * e i a) :
    ∃! f : (⨂[k] i, B i) →ₐ[k] Module.End k x.carrier,
      ∀ i a, f (PiTensorProduct.singleAlgHom i (e i a)) = x.act i a := by
  have hm : ∀ i a b, x.act i ((e i).symm (a * b)) =
      x.act i ((e i).symm a) * x.act i ((e i).symm b) := fun i a b => by
    obtain ⟨a, rfl⟩ := (e i).surjective a
    obtain ⟨b, rfl⟩ := (e i).surjective b
    by_cases hs : (x.sheet i).sign = 1
    · have h1 := hmul i a b
      have h2 := x.act_mul i a b
      rw [if_pos hs] at h1 h2
      rw [← h1]
      simp only [LinearEquiv.symm_apply_apply, h2]
    · have h1 := hmul i b a
      have h2 := x.act_mul i b a
      rw [if_neg hs] at h1 h2
      rw [← h1]
      simp only [LinearEquiv.symm_apply_apply, h2]
  let φ : ∀ i, B i →ₐ[k] Module.End k x.carrier := fun i =>
    AlgHom.ofLinearMap (x.act i ∘ₗ (e i).symm.toLinearMap)
      (by
        change x.act i ((e i).symm 1) = 1
        rw [← hone i, LinearEquiv.symm_apply_apply, x.act_one])
      (hm i)
  have hφ : ∀ i a, φ i (e i a) = x.act i a := fun i a =>
    congrArg (x.act i) ((e i).symm_apply_apply a)
  have hc : Pairwise fun i j => ∀ a b, Commute (φ i a) (φ j b) := fun i j hij a b =>
    x.act_comm i j hij _ _
  refine ⟨PiTensorProduct.liftCommute φ hc, fun i a => ?_, fun f hf => ?_⟩
  · exact (PiTensorProduct.liftCommute_single φ hc i (e i a)).trans (hφ i a)
  · refine PiTensorProduct.liftCommute_unique φ hc f fun i => AlgHom.ext fun b => ?_
    obtain ⟨a, rfl⟩ := (e i).surjective b
    exact (hf i a).trans (hφ i a).symm

/-- A full turn acts by the identity, so the rotation by one sheet has finite order. -/
theorem rotation_one_iterate (x : LineMultimodule k)
    (h : ∀ i, x.sheet ((finRotate x.size ^ 1) i) = x.sheet i) (v : x.carrier) :
    (x.rotation 1 h)^[x.size] v = v := by
  have hs : ∀ (r : ℕ) (i : Fin x.size), x.sheet ((finRotate x.size ^ r) i) = x.sheet i :=
    fun r => by
      induction r with
      | zero => exact fun i => rfl
      | succ r ih =>
        intro i
        rw [pow_succ, Equiv.Perm.mul_apply, ih]
        simpa using h i
  have key : ∀ r : ℕ, ∀ v, (x.rotation 1 h)^[r] v = x.rotation r (hs r) v := fun r => by
    induction r with
    | zero => exact fun v => by rw [x.rotation_eq_refl 0 _ (pow_zero _)]; rfl
    | succ r ih =>
      intro v
      rw [Function.iterate_succ_apply, ih, x.rotation_add r 1 (hs r) h]
      rfl
  rw [key, x.rotation_eq_refl _ _ (finRotate_pow_self _)]
  rfl

/-- The automorphism of a rotation preserves traces: a sheet acts with the same trace as the sheet
to which it is rotated. -/
theorem trace_act_rotate (x : LineMultimodule k) (r : ℕ)
    (hr : ∀ i, x.sheet ((finRotate x.size ^ r) i) = x.sheet i) (i : Fin x.size)
    (a : (x.sheet i).surface.carrier)
    (b : (x.sheet ((finRotate x.size ^ r) i)).surface.carrier) (hab : HEq a b) :
    LinearMap.trace k x.carrier (x.act ((finRotate x.size ^ r) i) b) =
      LinearMap.trace k x.carrier (x.act i a) := by
  have h : x.act ((finRotate x.size ^ r) i) b = (x.rotation r hr).conj (x.act i a) :=
    LinearMap.ext fun v => by
      obtain ⟨w, rfl⟩ := (x.rotation r hr).surjective v
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, x.rotation_act r hr i a b hab]
  rw [h, LinearMap.trace_conj']

/-- A line label without its automorphisms: a list of sheets and a space on which they act. -/
def underlying (x : LineMultimodule k) :
    Σ (n : ℕ) (L : Fin n → Sheet k) (V : ModuleCat.{0} k),
      ∀ i, (L i).surface.carrier →ₗ[k] Module.End k V :=
  ⟨x.size, x.sheet, ModuleCat.of k x.carrier, x.act⟩

/-- If no rotation but the trivial one keeps the algebras and signs of a label, then no other label
has its list, its space and its actions. -/
theorem eq_of_underlying_eq (x y : LineMultimodule k) (h : underlying x = underlying y)
    (hn : x.size ≠ 0)
    (hr : ∀ r : ℕ, (∀ i, (x.sheet ((finRotate x.size ^ r) i)).uncompleted =
      (x.sheet i).uncompleted) → finRotate x.size ^ r = 1) : x = y := by
  obtain ⟨n, L, φ, h0, hm, V, ρ, h1, hmul, hcomm, rot, hrefl, hadd, hact⟩ := x
  obtain ⟨n', L', φ', h0', hm', V', ρ', h1', hmul', hcomm', rot', hrefl', hadd', hact'⟩ := y
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain ⟨hL, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
  dsimp only at hL
  subst hL
  obtain ⟨hV, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
  cases hV
  dsimp only at h
  obtain rfl := eq_of_heq h
  obtain rfl : φ = φ' := (h0 ⟨0, Nat.pos_of_ne_zero hn⟩ rfl).trans (h0' _ rfl).symm
  obtain rfl : rot = rot' := by
    funext r hr'
    rw [hrefl r hr' (hr r hr'), hrefl' r hr' (hr r hr')]
  rfl

/-- **Trivial cyclic symmetry.**  Over a list in which one pair of an algebra and a sign occurs
once, and whose regions match, every multimodule is the label of a line in exactly one way. -/
theorem existsUnique_underlying_eq {n : ℕ} (L : Fin n → Sheet k)
    (hL : ∀ i, (L i).after = (L (finRotate n i)).before) (p : Fin n)
    (hp : ∀ i, (L i).uncompleted = (L p).uncompleted → i = p) (V : ModuleCat.{0} k)
    [Module.Finite k V]
    (ρ : ∀ i, (L i).surface.carrier →ₗ[k] Module.End k V) (hone : ∀ i, ρ i 1 = 1)
    (hmul : ∀ i a b, ρ i (a * b) = if (L i).sign = 1 then ρ i a * ρ i b else ρ i b * ρ i a)
    (hcomm : ∀ i j, i ≠ j → ∀ a b, Commute (ρ i a) (ρ j b)) :
    ∃! x : LineMultimodule k, underlying x = ⟨n, L, V, ρ⟩ := by
  have h0 : 0 < n := p.pos
  have h1 : ∀ i : Fin n, (i : ℕ) = 0 → (L ⟨0, h0⟩).before = (L i).before := fun i hi => by
    obtain rfl : i = ⟨0, h0⟩ := Fin.ext hi
    rfl
  exact ⟨rigidLine L _ h1 hL ρ hone hmul hcomm p hp, rfl, fun y hy =>
    (eq_of_underlying_eq (rigidLine L _ h1 hL ρ hone hmul hcomm p hp) y hy.symm h0.ne' fun r hr =>
      finRotate_pow_eq_one r p (hp _ (hr p))).symm⟩

/-- **Not cyclic.**  On a line, two surfaces with the algebra `k × k` may act by its two characters,
but this multimodule has no automorphism that exchanges the two sheets.  So it does not
belong to a label, whatever the insertions `ψ 0` and `ψ 1` of the two surfaces. -/
theorem not_exists_two_characters (ψ : Fin 2 → (Subalgebra.center k (pairAlgebra k).carrier)ˣ) :
    ¬ ∃ x : LineMultimodule k, underlying x =
      ⟨2, fun i => (⟨pairAlgebra k, ψ i, 1, 1⟩, 1), ModuleCat.of k k, fun i =>
        LinearMap.mul k k ∘ₗ (![LinearMap.fst k k k, LinearMap.snd k k k] i : k × k →ₗ[k] k)⟩ := by
  rintro ⟨x, hx⟩
  have key : ∀ m, underlying x = m →
      ∀ (r : ℕ) (_ : ∀ i, (m.2.1 ((finRotate m.1 ^ r) i)).uncompleted = (m.2.1 i).uncompleted),
        ∃ R : m.2.2.1 ≃ₗ[k] m.2.2.1, ∀ i a b, HEq a b → ∀ v,
          R (m.2.2.2 i a v) = m.2.2.2 ((finRotate m.1 ^ r) i) b (R v) := by
    rintro _ rfl r hr
    exact ⟨x.rotate r hr, x.rotate_act r hr⟩
  obtain ⟨R, hR⟩ := key _ hx 1 fun _ => rfl
  have h : ∀ v : k, R ((1 : k) * v : k) = ((0 : k) * (R v : k) : k) := fun v =>
    hR (0 : Fin 2) ((1, 0) : k × k) ((1, 0) : k × k) HEq.rfl v
  obtain ⟨w, hw⟩ := R.surjective (1 : k)
  exact one_ne_zero (α := k)
    (hw.symm.trans ((congrArg R (one_mul (w : k)).symm).trans ((h w).trans (zero_mul (M₀ := k) _))))

/-- Three equal sheets with two copies of the field: on the space of three coordinates the sheet
`i` acts by the first entry on the coordinate `i` and by the second on the other two, and the
rotation by one sheet moves the coordinates on. -/
def turnLine (k : Type) [Field k] : LineMultimodule k where
  size := 3
  sheet _ := ⟨plainSurface (pairAlgebra k) 1 1, 1⟩
  bulk := 1
  bulk_eq i _ := by simp [Sheet.before, plainSurface]
  after_eq i := by simp [Sheet.before, Sheet.after, plainSurface]
  carrier := Fin 3 → k
  act i := LinearMap.mul k (Fin 3 → k) ∘ₗ
    LinearMap.pi fun j => if j = i then LinearMap.fst k k k else LinearMap.snd k k k
  act_one i := by
    refine LinearMap.ext fun v => funext fun j => ?_
    change (if j = i then LinearMap.fst k k k else LinearMap.snd k k k) (1, 1) * v j = v j
    split_ifs <;> exact one_mul _
  act_mul i a b := by
    rw [if_pos rfl]
    refine LinearMap.ext fun v => funext fun j => ?_
    change (if j = i then LinearMap.fst k k k else LinearMap.snd k k k) ((a : k × k) * b) * v j =
      (if j = i then LinearMap.fst k k k else LinearMap.snd k k k) a *
        ((if j = i then LinearMap.fst k k k else LinearMap.snd k k k) b * v j)
    split_ifs <;> exact mul_assoc (G := k) _ _ _
  act_comm _ _ _ a b := LinearMap.ext fun v => mul_left_comm (G := Fin 3 → k) _ _ v
  rotate r _ := LinearEquiv.funCongrLeft k k (finRotate 3 ^ r)⁻¹
  rotate_eq_refl r _ h := by
    ext x i
    simp [h]
  rotate_add r s _ _ _ := by
    ext x i
    simp [pow_add, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  rotate_act r _ i a b h v := by
    obtain rfl := eq_of_heq h
    refine funext fun j => ?_
    change (if (finRotate 3 ^ r)⁻¹ j = i then LinearMap.fst k k k else LinearMap.snd k k k) a *
        v ((finRotate 3 ^ r)⁻¹ j) =
      (if j = (finRotate 3 ^ r) i then LinearMap.fst k k k else LinearMap.snd k k k) a *
        v ((finRotate 3 ^ r)⁻¹ j)
    simp only [Equiv.Perm.inv_eq_iff_eq]

/-- **Which way the sheets turn.**  With three equal sheets, the automorphism of the rotation by
one sheet can carry a vector killed by an element of the third sheet to one that the same element
of the second sheet does not kill. -/
theorem exists_rotation_act_ne_zero :
    ∃ (x : LineMultimodule ℚ) (hr : ∀ i, x.sheet ((finRotate x.size ^ 1) i) = x.sheet i)
      (i : Fin x.size) (b : (x.sheet ((finRotate x.size ^ 1) i)).surface.carrier)
      (c : (x.sheet ((finRotate x.size ^ 1) ((finRotate x.size ^ 1) i))).surface.carrier)
      (v : x.carrier), HEq b c ∧ x.act _ c v = 0 ∧ x.act _ b (x.rotation 1 hr v) ≠ 0 := by
  refine ⟨turnLine ℚ, fun _ => rfl, (0 : Fin 3), ((1 : ℚ), (0 : ℚ)), ((1 : ℚ), (0 : ℚ)),
    (![1, 0, 0] : Fin 3 → ℚ), HEq.rfl, ?_, fun h => ?_⟩
  · have h2 : (finRotate 3 ^ 1) ((finRotate 3 ^ 1) 0) = 2 := by decide
    refine funext fun j => ?_
    have h3 : (if j = (2 : Fin 3) then LinearMap.fst ℚ ℚ ℚ else LinearMap.snd ℚ ℚ ℚ) (1, 0) *
        (![1, 0, 0] : Fin 3 → ℚ) j = 0 := by
      fin_cases j <;> simp
    rw [← h2] at h3
    exact h3
  · have h1 := congrFun h (1 : Fin 3)
    change (if (1 : Fin 3) = (finRotate 3 ^ 1) 0 then LinearMap.fst ℚ ℚ ℚ
      else LinearMap.snd ℚ ℚ ℚ) (1, 0) * (![1, 0, 0] : Fin 3 → ℚ) ((finRotate 3 ^ 1)⁻¹ 1) = 0 at h1
    simp at h1

end DefectTQFT.LabelsSanity

end
