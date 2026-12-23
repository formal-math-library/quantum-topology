/-
The evaluation of the events of a sweep on the vectors of the labellings.
-/
import Canon.Lemmas.CGP.Sweep.Framing
import Canon.Lemmas.CGP.Sweep.Moves
import Canon.Lemmas.CGP.Sweep.Psi
import Canon.QuantumGroup.UnrolledTwist

/-!
# The evaluation of an event on the vectors of the labellings

For a row of typical colours at `r = 2`, the Reshetikhin–Turaev evaluation of an event of a
sweep sends the vectors of a labelling to the vectors of the labellings that follow it in the
label model, with the corner weights of the Conway potential function at the variables
`t = i ^ (1 - α)` as coefficients, up to a scalar `SweepStep.vertexScalar` of the event.  The
scalars of the events of a sweep multiply to its framing scalar, up to the scalars `rowScalar`
of its first and last rows.

## Main definitions

* `RibbonDiagramB.SweepStep.vertexScalar`, `RibbonDiagramB.Sweep.vertexScalar`: the scalar of an
  event and of a sweep.
* `RibbonDiagramB.rowScalar`: the scalar of a row.

## Main statements

* `RibbonDiagramB.SweepStep.eval_psi`, `RibbonDiagramB.Sweep.eval_psi`: the evaluation on the
  vectors of the labellings.
* `RibbonDiagramB.SweepStep.vertexScalar_mul_rowScalar`: the scalar of an event as the framing
  scalar times the quotient of the scalars of the rows.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace RibbonDiagramB

open QuantumGroup UnrolledSl2 WeightModuleB

variable (A : WeightModuleB 2 → ℂ)

/-- The scalar of an event: `c_α = (q ^ α + q ^ (-α)) / 2` for a cup coloured `V_α` and its
inverse for a cap; for a crossing of the strands `a`, `b` with modes of weights `μ`, `ν`, the
scalar `q ^ (± μ ν / 2)` divided by the weight of the top corner of the crossing; for a curl the
scalar `q ^ (± (α² - 1) / 2)` of the twist. -/
noncomputable def SweepStep.vertexScalar :
    {r r' : List (WeightModuleB 2 × Bool)} → SweepStep (WeightModuleB 2) r r' → ℂ
  | _, _, SweepStep.cup V _ => modeCoeff (A V)
  | _, _, SweepStep.cap V _ => (modeCoeff (A V))⁻¹
  | _, _, SweepStep.cross o a b _ =>
    CGP.qPow 2 ((if o then -1 else 1) * (modeWeight A a * modeWeight A b / 2)) /
      cornerWeight o a.2 b.2 (potentialVariable A a.1) (potentialVariable A b.1) 3
  | _, _, SweepStep.curl o a _ =>
    CGP.qPow 2 ((if o then -1 else 1) * ((A a.1 * A a.1 - 1) / 2))
  | _, _, SweepStep.shift _ s => s.vertexScalar

/-- The scalar of a sweep: the product of the scalars of its events. -/
noncomputable def Sweep.vertexScalar :
    {r r' : List (WeightModuleB 2 × Bool)} → Sweep (WeightModuleB 2) r r' → ℂ
  | _, _, Sweep.nil _ => 1
  | _, _, Sweep.cons s S => s.vertexScalar A * S.vertexScalar

/-- The scalar of a row with the charge `D` on its left: the product over its strands
`(V_α, ε)` of `q ^ (ε α D' / 2)`, where `D'` is `D` plus the sum of the signs of the strands on
the left, and of `c_α q ^ (α / 2)` for the strands with `ε = +`. -/
noncomputable def rowScalar : ℂ → List (WeightModuleB 2 × Bool) → ℂ
  | _, [] => 1
  | D, x :: r =>
    CGP.qPow 2 ((if x.2 then A x.1 else -A x.1) * D / 2) *
        (if x.2 then modeCoeff (A x.1) * CGP.qPow 2 (A x.1 / 2) else 1) *
      rowScalar (D + if x.2 then 1 else -1) r

/-- The scalar of the empty row. -/
theorem rowScalar_nil (D : ℂ) : rowScalar A D [] = 1 := rfl

/-- The scalar of a row in terms of the scalar of the row without its first strand. -/
theorem rowScalar_cons (D : ℂ) (x : WeightModuleB 2 × Bool) (r : List (WeightModuleB 2 × Bool)) :
    rowScalar A D (x :: r) =
      CGP.qPow 2 ((if x.2 then A x.1 else -A x.1) * D / 2) *
          (if x.2 then modeCoeff (A x.1) * CGP.qPow 2 (A x.1 / 2) else 1) *
        rowScalar A (D + if x.2 then 1 else -1) r := rfl

/-- The scalar of a row after the exchange of its first two strands `a = (V_α, ε)` and
`b = (V_β, ε')`: the scalar of the row times `q ^ ((ε α ε' - ε' β ε) / 2)`. -/
theorem rowScalar_swap (D : ℂ) (a b : WeightModuleB 2 × Bool)
    (r : List (WeightModuleB 2 × Bool)) :
    rowScalar A D (b :: a :: r) =
      CGP.qPow 2 (((if a.2 then A a.1 else -A a.1) * (if b.2 then 1 else -1) -
          (if b.2 then A b.1 else -A b.1) * (if a.2 then 1 else -1)) / 2) *
        rowScalar A D (a :: b :: r) := by
  rw [rowScalar_cons, rowScalar_cons, rowScalar_cons, rowScalar_cons]
  have e : D + (if b.2 then 1 else -1) + (if a.2 then 1 else -1) =
      D + (if a.2 then 1 else -1) + (if b.2 then 1 else -1) := by ring
  have h : CGP.qPow 2 ((if b.2 then A b.1 else -A b.1) * D / 2) *
      CGP.qPow 2 ((if a.2 then A a.1 else -A a.1) * (D + if b.2 then 1 else -1) / 2) =
      CGP.qPow 2 (((if a.2 then A a.1 else -A a.1) * (if b.2 then 1 else -1) -
          (if b.2 then A b.1 else -A b.1) * (if a.2 then 1 else -1)) / 2) *
        (CGP.qPow 2 ((if a.2 then A a.1 else -A a.1) * D / 2) *
          CGP.qPow 2 ((if b.2 then A b.1 else -A b.1) * (D + if a.2 then 1 else -1) / 2)) := by
    rw [← CGP.QPow.add, ← CGP.QPow.add, ← CGP.QPow.add]
    exact CGP.QPow.congr 2 (by ring)
  rw [e]
  linear_combination ((if b.2 then modeCoeff (A b.1) * CGP.qPow 2 (A b.1 / 2) else 1) *
    (if a.2 then modeCoeff (A a.1) * CGP.qPow 2 (A a.1 / 2) else 1) *
    rowScalar A (D + (if a.2 then 1 else -1) + (if b.2 then 1 else -1)) r) * h

/-- `q ^ (x + 2) = -q ^ x` at `r = 2`. -/
theorem qPow_two_add_two (x : ℂ) : CGP.qPow 2 (x + 2) = -CGP.qPow 2 x := by
  rw [CGP.QPow.add, CGP.qPow_two_two_eq_neg_one, mul_neg_one]

/-- `q ^ (x - 2) = -q ^ x` at `r = 2`. -/
theorem qPow_two_sub_two (x : ℂ) : CGP.qPow 2 (x - 2) = -CGP.qPow 2 x := by
  rw [← neg_eq_iff_eq_neg, ← qPow_two_add_two, sub_add_cancel]

/-- The entry of a quadruple at the place `3`. -/
theorem quad_three {α : Type*} (t : α × α × α × α) : quad t 3 = t.2.2.2 := rfl

/-- The entry of a quadruple at the place `3 - 1`. -/
theorem quad_three_sub_one {α : Type*} (t : α × α × α × α) : quad t (3 - 1) = t.2.2.1 := rfl

/-- The variable of a colour as a power of `q`. -/
theorem coe_potentialVariable (V : WeightModuleB 2) :
    (potentialVariable A V : ℂ) = CGP.qPow 2 (1 - A V) := rfl

/-- The inverse of the variable of a colour as a power of `q`. -/
theorem coe_inv_potentialVariable (V : WeightModuleB 2) :
    (((potentialVariable A V)⁻¹ : ℂˣ) : ℂ) = CGP.qPow 2 (A V - 1) := by
  rw [Units.val_inv_eq_inv_val, coe_potentialVariable, ← CGP.QPow.neg]
  exact CGP.QPow.congr 2 (by ring)

/-- The scalar of a crossing: the power `q ^ (± μ ν / 2)` of the weights of the modes of its two
strands, divided by the weight of its top corner, is the framing scalar of the crossing times the
quotient of the scalars of its two rows. -/
theorem qPow_div_cornerWeight_three (o : Bool) (a b : WeightModuleB 2 × Bool) :
    CGP.qPow 2 ((if o then -1 else 1) * (modeWeight A a * modeWeight A b / 2)) /
        cornerWeight o a.2 b.2 (potentialVariable A a.1) (potentialVariable A b.1) 3 =
      CGP.qPow 2 ((if (a.2 == b.2) != o then 1 else -1) * ((A a.1 * A b.1 - 1) / 2)) *
        CGP.qPow 2 (((if a.2 then A a.1 else -A a.1) * (if b.2 then 1 else -1) -
          (if b.2 then A b.1 else -A b.1) * (if a.2 then 1 else -1)) / 2) := by
  obtain ⟨V, sa⟩ := a
  obtain ⟨W, sb⟩ := b
  cases o <;> cases sa <;> cases sb
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, modeWeight, one_mul, cornerWeight, Bool.not_false,
      Bool.not_true, BEq.rfl, Bool.bne_false, Bool.bne_true, beq_false, beq_true,
      bne_self_eq_false, quad_three_sub_one, quad_three, coe_potentialVariable,
      coe_inv_potentialVariable, neg_mul, mul_neg, mul_one, neg_neg, sub_neg_eq_add]
    rw [div_eq_iff (by simp [CGP.QPow.ne_zero])]
    simp only [mul_neg, mul_one, ← CGP.QPow.add]
    first
    | exact CGP.QPow.congr 2 (by ring1)
    | (rw [← qPow_two_add_two]; exact CGP.QPow.congr 2 (by ring1))
    | (rw [← qPow_two_sub_two]; exact CGP.QPow.congr 2 (by ring1))

/-- The scalar of an event is its framing scalar times the quotient of the scalars of its two
rows. -/
theorem SweepStep.vertexScalar_mul_rowScalar {r r' : List (WeightModuleB 2 × Bool)}
    (s : SweepStep (WeightModuleB 2) r r') (hr : ∀ x ∈ r, modeCoeff (A x.1) ≠ 0)
    (hs : ∀ V ∈ s.cups, modeCoeff (A V) ≠ 0) (D : ℂ) :
    s.vertexScalar A * rowScalar A D r = s.framing A * rowScalar A D r' := by
  induction s generalizing D with
  | cup V r =>
    have h : CGP.qPow 2 (A V * D / 2) * CGP.qPow 2 (A V / 2) *
        CGP.qPow 2 (-A V * (D + 1) / 2) = 1 := by
      rw [← CGP.QPow.add, ← CGP.QPow.add]
      exact (CGP.QPow.congr 2 (by ring)).trans (CGP.QPow.zero 2)
    change modeCoeff (A V) * rowScalar A D r =
      1 * (CGP.qPow 2 (A V * D / 2) * (modeCoeff (A V) * CGP.qPow 2 (A V / 2)) *
        (CGP.qPow 2 (-A V * (D + 1) / 2) * 1 * rowScalar A (D + 1 + -1) r))
    rw [add_neg_cancel_right]
    linear_combination (-(modeCoeff (A V) * rowScalar A D r)) * h
  | cap V r =>
    have hc : modeCoeff (A V) ≠ 0 := hr (V, false) List.mem_cons_self
    have h : CGP.qPow 2 (-A V * D / 2) * CGP.qPow 2 (A V * (D + -1) / 2) *
        CGP.qPow 2 (A V / 2) = 1 := by
      rw [← CGP.QPow.add, ← CGP.QPow.add]
      exact (CGP.QPow.congr 2 (by ring)).trans (CGP.QPow.zero 2)
    change (modeCoeff (A V))⁻¹ * (CGP.qPow 2 (-A V * D / 2) * 1 *
        (CGP.qPow 2 (A V * (D + -1) / 2) * (modeCoeff (A V) * CGP.qPow 2 (A V / 2)) *
          rowScalar A (D + -1 + 1) r)) = 1 * rowScalar A D r
    rw [neg_add_cancel_right, inv_mul_eq_iff_eq_mul₀ hc]
    linear_combination (modeCoeff (A V) * rowScalar A D r) * h
  | cross o a b r =>
    change CGP.qPow 2 ((if o then -1 else 1) * (modeWeight A a * modeWeight A b / 2)) /
        cornerWeight o a.2 b.2 (potentialVariable A a.1) (potentialVariable A b.1) 3 *
          rowScalar A D (a :: b :: r) =
      CGP.qPow 2 ((if (a.2 == b.2) != o then 1 else -1) * ((A a.1 * A b.1 - 1) / 2)) *
        rowScalar A D (b :: a :: r)
    rw [qPow_div_cornerWeight_three, rowScalar_swap A D a b r, mul_assoc]
  | curl o a r => rfl
  | shift x s ih =>
    have h := ih (fun y hy => hr y (List.mem_cons_of_mem _ hy)) hs (D + if x.2 then 1 else -1)
    change s.vertexScalar A * rowScalar A D (x :: _) = s.framing A * rowScalar A D (x :: _)
    rw [rowScalar_cons, rowScalar_cons]
    linear_combination (CGP.qPow 2 ((if x.2 then A x.1 else -A x.1) * D / 2) *
      (if x.2 then modeCoeff (A x.1) * CGP.qPow 2 (A x.1 / 2) else 1)) * h

/-- The scalar of a sweep is its framing scalar times the quotient of the scalars of its two
rows. -/
theorem Sweep.vertexScalar_mul_rowScalar {r r' : List (WeightModuleB 2 × Bool)}
    (S : Sweep (WeightModuleB 2) r r') (hr : ∀ x ∈ r, modeCoeff (A x.1) ≠ 0)
    (hS : ∀ V ∈ S.cups, modeCoeff (A V) ≠ 0) (D : ℂ) :
    S.vertexScalar A * rowScalar A D r = S.framing A * rowScalar A D r' := by
  induction S with
  | nil r => rfl
  | cons s S ih =>
    have hs : ∀ V ∈ s.cups, modeCoeff (A V) ≠ 0 := fun V hV =>
      hS V (List.mem_append_left _ hV)
    have h₁ := s.vertexScalar_mul_rowScalar A hr hs D
    have h₂ := ih (fun x hx => by
      rcases s.mem_cups_of_mem hx with h | ⟨y, hy, hyx⟩
      · exact hs _ h
      · exact hyx ▸ hr y hy) fun V hV => hS V (List.mem_append_right _ hV)
    change s.vertexScalar A * S.vertexScalar A * rowScalar A D _ =
      s.framing A * S.framing A * rowScalar A D _
    linear_combination S.vertexScalar A * h₁ + s.framing A * h₂

section Abstract

variable {Xa Xb R : Type*} [AddCommGroup Xa] [Module ℂ Xa] [AddCommGroup Xb] [Module ℂ Xb]
  [AddCommGroup R] [Module ℂ R]

/-- The two vectors of the rest of a row as functions of its first mark `y`, in terms of the
two vectors `P`, `Q` for the mark `true`. -/
def psiTail (P Q : R) (y i : Bool) : R :=
  match y, i with
  | true, false => P
  | true, true => Q
  | false, false => 0
  | false, true => P

set_option linter.unusedSimpArgs false in
/-- A positive crossing on the vectors of two strands: if a linear map `B` acts on the tensor
products of the vectors of two modes as the braiding does, with `a' = q ^ (μ ν / 2 - μ - ν)`,
`ka = q ^ μ`, `kb = q ^ ν`, then it sends the vectors of a labelling `x`, `m`, `y` of two
strands to the combination of the label model with the weights `-a'` (bottom), `a' ka kb`
(top), `a' ka` (left), `a' kb` (right). -/
theorem psiStep_cross_pos (va ea : Xa) (vb eb : Xb) (ka kb a' : ℂ)
    (B : Xa ⊗[ℂ] Xb →ₗ[ℂ] Xb ⊗[ℂ] Xa)
    (h00 : B (va ⊗ₜ[ℂ] vb) = (a' * ka * kb) • (vb ⊗ₜ[ℂ] va))
    (h01 : B (va ⊗ₜ[ℂ] eb) = (a' * kb) • (eb ⊗ₜ[ℂ] va))
    (h10 : B (ea ⊗ₜ[ℂ] vb) = (a' * ka) • (vb ⊗ₜ[ℂ] ea) + (a' * (kb ^ 2 - 1)) • (eb ⊗ₜ[ℂ] va))
    (h11 : B (ea ⊗ₜ[ℂ] eb) = -a' • (eb ⊗ₜ[ℂ] ea))
    (P Q : R) (x m y i : Bool) :
    TensorProduct.assoc ℂ Xb Xa R (TensorProduct.map B LinearMap.id
        ((TensorProduct.assoc ℂ Xa Xb R).symm
          (psiStep va ea ka x i fun j => psiStep vb eb kb m j (psiTail P Q y)))) =
      if m then
        (-a') • psiStep vb eb kb x i fun j => psiStep va ea ka true j (psiTail P Q y)
      else
        ((a' * ka * kb) • psiStep vb eb kb x i fun j => psiStep va ea ka false j (psiTail P Q y)) +
          (if x then
            (a' * ka) • psiStep vb eb kb false i fun j => psiStep va ea ka true j (psiTail P Q y)
          else 0) +
          (if y then
            (a' * kb) • psiStep vb eb kb x i fun j => psiStep va ea ka true j (psiTail P Q false)
          else 0) := by
  cases x <;> cases m <;> cases y <;> cases i <;>
    simp only [psiStep, psiTail, TensorProduct.tmul_add, TensorProduct.add_tmul,
      TensorProduct.tmul_zero, TensorProduct.zero_tmul, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
      map_add, map_smul, map_neg, map_zero, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, h00, h01, h10, h11, TensorProduct.assoc_tmul, neg_smul, smul_neg,
      add_zero, zero_add, smul_zero, if_true, if_false, Bool.false_eq_true, smul_add,
      smul_smul, neg_neg, neg_zero] <;>
    first | rfl | module

set_option linter.unusedSimpArgs false in
/-- A negative crossing on the vectors of two strands: if a linear map `B` acts on the tensor
products of the vectors of two modes as the inverse braiding does, with `a'' = q ^ (-μ ν / 2)`,
`ka = q ^ μ`, `kb = q ^ ν`, then it sends the vectors of a labelling `x`, `m`, `y` of two
strands to the combination of the label model with the weights `-a'' ka kb` (bottom), `a''`
(top), `a'' kb` (left), `a'' ka` (right). -/
theorem psiStep_cross_neg (va ea : Xa) (vb eb : Xb) (ka kb a'' : ℂ)
    (B : Xa ⊗[ℂ] Xb →ₗ[ℂ] Xb ⊗[ℂ] Xa)
    (h00 : B (va ⊗ₜ[ℂ] vb) = a'' • (vb ⊗ₜ[ℂ] va))
    (h10 : B (ea ⊗ₜ[ℂ] vb) = (a'' * kb) • (vb ⊗ₜ[ℂ] ea))
    (h01 : B (va ⊗ₜ[ℂ] eb) = (a'' * ka) • (eb ⊗ₜ[ℂ] va) + (a'' * (1 - ka ^ 2)) • (vb ⊗ₜ[ℂ] ea))
    (h11 : B (ea ⊗ₜ[ℂ] eb) = -(a'' * ka * kb) • (eb ⊗ₜ[ℂ] ea))
    (P Q : R) (x m y i : Bool) :
    TensorProduct.assoc ℂ Xb Xa R (TensorProduct.map B LinearMap.id
        ((TensorProduct.assoc ℂ Xa Xb R).symm
          (psiStep va ea ka x i fun j => psiStep vb eb kb m j (psiTail P Q y)))) =
      if m then
        (-(a'' * ka * kb)) • psiStep vb eb kb x i fun j => psiStep va ea ka true j (psiTail P Q y)
      else
        (a'' • psiStep vb eb kb x i fun j => psiStep va ea ka false j (psiTail P Q y)) +
          (if x then
            (a'' * kb) • psiStep vb eb kb false i fun j => psiStep va ea ka true j (psiTail P Q y)
          else 0) +
          (if y then
            (a'' * ka) • psiStep vb eb kb x i fun j => psiStep va ea ka true j (psiTail P Q false)
          else 0) := by
  cases x <;> cases m <;> cases y <;> cases i <;>
    simp only [psiStep, psiTail, TensorProduct.tmul_add, TensorProduct.add_tmul,
      TensorProduct.tmul_zero, TensorProduct.zero_tmul, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
      map_add, map_smul, map_neg, map_zero, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, h00, h01, h10, h11, TensorProduct.assoc_tmul, neg_smul, smul_neg,
      add_zero, zero_add, smul_zero, if_true, if_false, Bool.false_eq_true, smul_add,
      smul_smul, neg_neg, neg_zero] <;>
    first | rfl | module

set_option linter.unusedSimpArgs false in
/-- A cup on the vectors of a row: the tensor product of `c (eps₊ ⊗ vac₋ - k₋ vac₊ ⊗ eps₋)`, for
two modes with `k₊ k₋ = -1`, with the vector number `i` of a row with the first mark `x` is `c`
times the sum of the vectors of the labellings that the cup produces: `true, true, false` and
`false, true, true` for `x = true`, and `false, true, false` for `x = false`. -/
theorem psiStep_cup (vp ep : Xa) (vm em : Xb) (kp km c : ℂ) (hk : kp * km = -1)
    (P Q : R) (x i : Bool) :
    TensorProduct.assoc ℂ Xa Xb R
        ((c • (ep ⊗ₜ[ℂ] vm - km • (vp ⊗ₜ[ℂ] em))) ⊗ₜ[ℂ] psiTail P Q x i) =
      c • (if x then
          (psiStep vp ep kp true i fun j => psiStep vm em km true j (psiTail P Q false)) +
            psiStep vp ep kp false i fun j => psiStep vm em km true j (psiTail P Q true)
        else psiStep vp ep kp false i fun j => psiStep vm em km true j (psiTail P Q false)) := by
  have hk' : c * (km * kp) = -c := by linear_combination c * hk
  cases x <;> cases i <;>
    simp only [psiStep, psiTail, TensorProduct.tmul_add, TensorProduct.add_tmul,
      TensorProduct.tmul_sub, TensorProduct.sub_tmul,
      TensorProduct.tmul_zero, TensorProduct.zero_tmul, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
      map_add, map_sub, map_smul, map_neg, map_zero,
      TensorProduct.assoc_tmul, neg_smul, smul_neg,
      add_zero, zero_add, smul_zero, if_true, if_false, Bool.false_eq_true, smul_add,
      smul_sub, smul_smul, neg_neg, neg_zero, sub_zero, zero_sub] <;>
    first | rfl | module | (rw [hk']; module)

set_option linter.unusedSimpArgs false in
/-- A cap on the vectors of two strands: if a linear form `e` takes on the tensor products of
the vectors of two modes with `k₊ k₋ = -1` the values `0`, `c⁻¹`, `-(c k₋)⁻¹`, `0` of the
evaluation, then it sends the vector number `i` of a labelling `x`, `m`, `y` of two strands to
`c⁻¹` times the vector of the labelling that the cap produces: none for `m = true`, the first
mark `true` when `x` and `y` are both `true`, `false` when exactly one of them is, and none
when both are `false`. -/
theorem psiStep_cap (vm em : Xa) (vp ep : Xb) (km kp c : ℂ) (hk : kp * km = -1) (hkm : km ≠ 0)
    (e : Xa ⊗[ℂ] Xb →ₗ[ℂ] ℂ)
    (h00 : e (vm ⊗ₜ[ℂ] vp) = 0) (h01 : e (vm ⊗ₜ[ℂ] ep) = c⁻¹)
    (h10 : e (em ⊗ₜ[ℂ] vp) = -(c * km)⁻¹) (h11 : e (em ⊗ₜ[ℂ] ep) = 0)
    (P Q : R) (x m y i : Bool) :
    TensorProduct.lid ℂ R (TensorProduct.map e LinearMap.id
        ((TensorProduct.assoc ℂ Xa Xb R).symm
          (psiStep vm em km x i fun j => psiStep vp ep kp m j (psiTail P Q y)))) =
      c⁻¹ • (if m then 0 else if x && y then psiTail P Q true i
        else if x || y then psiTail P Q false i else 0) := by
  have h1 : km * (c * km)⁻¹ = c⁻¹ := by
    rw [mul_inv, mul_comm c⁻¹, ← mul_assoc, mul_inv_cancel₀ hkm, one_mul]
  have h2 : kp * c⁻¹ = -(c * km)⁻¹ := by
    have : kp = -km⁻¹ := by
      field_simp
      linear_combination hk
    rw [this, mul_inv]
    ring
  cases x <;> cases m <;> cases y <;> cases i <;>
    simp only [psiStep, psiTail, TensorProduct.tmul_add, TensorProduct.add_tmul,
      TensorProduct.tmul_zero, TensorProduct.zero_tmul, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
      map_add, map_smul, map_neg, map_zero, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, h00, h01, h10, h11, h1, h2, TensorProduct.lid_tmul, neg_smul, smul_neg,
      add_zero, zero_add, smul_zero, zero_smul, if_true, if_false, Bool.false_eq_true, smul_add,
      smul_smul, neg_neg, neg_zero, Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false,
      Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, Bool.and_self, Bool.or_self] <;>
    first | rfl | module

/-- The step of the recursion on the zero vectors is zero. -/
theorem psiStep_zero (va ea : Xa) (ka : ℂ) (x i : Bool) :
    psiStep va ea ka x i (fun _ => (0 : R)) = 0 := by
  cases x <;> cases i <;> simp [psiStep]

/-- The step of the recursion is additive in the vectors of the rest of the row. -/
theorem psiStep_add (vac eps : Xa) (k : ℂ) (x i : Bool) (p p' : Bool → R) :
    psiStep vac eps k x i (fun j => p j + p' j) =
      psiStep vac eps k x i p + psiStep vac eps k x i p' := by
  cases x <;> cases i <;> simp only [psiStep, TensorProduct.tmul_add, add_zero] <;> abel

/-- The step of the recursion commutes with scalars on the vectors of the rest of the row. -/
theorem psiStep_smul (vac eps : Xa) (k : ℂ) (x i : Bool) (c : ℂ) (p : Bool → R) :
    psiStep vac eps k x i (fun j => c • p j) = c • psiStep vac eps k x i p := by
  cases x <;> cases i <;>
    simp only [psiStep, TensorProduct.tmul_smul, smul_add, smul_zero]

/-- A linear map on the rest of the row commutes with the step of the recursion. -/
theorem psiStep_map {R' : Type*} [AddCommGroup R'] [Module ℂ R'] (vac eps : Xa) (k : ℂ)
    (x i : Bool) (p : Bool → R) (E : R →ₗ[ℂ] R') :
    TensorProduct.map LinearMap.id E (psiStep vac eps k x i p) =
      psiStep vac eps k x i fun j => E (p j) := by
  cases x <;> cases i <;>
    simp only [psiStep, map_add, map_zero, TensorProduct.map_tmul, LinearMap.id_apply]

/-- A scalar on the first factor of a tensor product. -/
theorem map_smul_id_apply (c : ℂ) (w : Xa ⊗[ℂ] R) :
    TensorProduct.map (c • (LinearMap.id : Xa →ₗ[ℂ] Xa)) (LinearMap.id : R →ₗ[ℂ] R) w =
      c • w := by
  rw [TensorProduct.map_smul_left, TensorProduct.map_id, LinearMap.smul_apply, LinearMap.id_apply]

end Abstract

section Eval

variable (a b : WeightModuleB 2 × Bool) (V : WeightModuleB 2) (r : List (WeightModuleB 2 × Bool))

/-- The evaluation of the crossing of the first strand over the second: the braiding on the
first two factors. -/
theorem eval_cross_false_apply
    (w : (signedObj a).obj.V ⊗[ℂ] ((signedObj b).obj.V ⊗[ℂ] (obj (flatRow r)).obj.V)) :
    (eval (WeightModuleB.twist 2) (SweepStep.cross false a b r).diagram).hom.1 w =
      TensorProduct.assoc ℂ _ _ _ (TensorProduct.map (β_ (signedObj a) (signedObj b)).hom.hom.1
        LinearMap.id ((TensorProduct.assoc ℂ _ _ _).symm w)) := rfl

/-- The evaluation of the crossing of the first strand under the second: the inverse braiding
on the first two factors. -/
theorem eval_cross_true_apply
    (w : (signedObj a).obj.V ⊗[ℂ] ((signedObj b).obj.V ⊗[ℂ] (obj (flatRow r)).obj.V)) :
    (eval (WeightModuleB.twist 2) (SweepStep.cross true a b r).diagram).hom.1 w =
      TensorProduct.assoc ℂ _ _ _ (TensorProduct.map (β_ (signedObj b) (signedObj a)).inv.hom.1
        LinearMap.id ((TensorProduct.assoc ℂ _ _ _).symm w)) := rfl

/-- The evaluation of a cup: the coevaluation in front of the row. -/
theorem eval_cup_apply (w : (obj (flatRow r)).obj.V) :
    (eval (WeightModuleB.twist 2) (SweepStep.cup V r).diagram).hom.1 w =
      TensorProduct.assoc ℂ _ _ _ (TensorProduct.map (η_ V (Vᘁ : WeightModuleB 2)).hom.1
        LinearMap.id ((TensorProduct.lid ℂ _).symm w)) := rfl

/-- The evaluation of a cap: the evaluation on the first two factors. -/
theorem eval_cap_apply
    (w : (Vᘁ : WeightModuleB 2).obj.V ⊗[ℂ] (V.obj.V ⊗[ℂ] (obj (flatRow r)).obj.V)) :
    (eval (WeightModuleB.twist 2) (SweepStep.cap V r).diagram).hom.1 w =
      TensorProduct.lid ℂ _ (TensorProduct.map (ε_ V (Vᘁ : WeightModuleB 2)).hom.1 LinearMap.id
        ((TensorProduct.assoc ℂ _ _ _).symm w)) := rfl

/-- The evaluation of a positive curl: the twist on the first factor. -/
theorem eval_curl_false_apply (w : (signedObj a).obj.V ⊗[ℂ] (obj (flatRow r)).obj.V) :
    (eval (WeightModuleB.twist 2) (SweepStep.curl false a r).diagram).hom.1 w =
      TensorProduct.map ((WeightModuleB.twist 2).hom.app (signedObj a)).hom.1 LinearMap.id w :=
  rfl

/-- The evaluation of a negative curl: the inverse of the twist on the first factor. -/
theorem eval_curl_true_apply (w : (signedObj a).obj.V ⊗[ℂ] (obj (flatRow r)).obj.V) :
    (eval (WeightModuleB.twist 2) (SweepStep.curl true a r).diagram).hom.1 w =
      TensorProduct.map ((WeightModuleB.twist 2).inv.app (signedObj a)).hom.1 LinearMap.id w :=
  rfl

/-- The evaluation of an event on the right of a strand acts on the second factor. -/
theorem eval_shift_apply {r r' : List (WeightModuleB 2 × Bool)}
    (s : SweepStep (WeightModuleB 2) r r')
    (w : (signedObj a).obj.V ⊗[ℂ] (obj (flatRow r)).obj.V) :
    (eval (WeightModuleB.twist 2) (SweepStep.shift a s).diagram).hom.1 w =
      TensorProduct.map LinearMap.id (eval (WeightModuleB.twist 2) s.diagram).hom.1 w := rfl

end Eval

/-- The transfer of an event on one labelling. -/
theorem SweepStep.op_single {R : Type*} [CommRing R] {C : Type*} (t : C → Rˣ)
    {r r' : List (C × Bool)} (s : SweepStep C r r') (u : List Bool) :
    s.op t (Finsupp.single u 1) = ((s.moves t u).map fun q => Finsupp.single q.1 q.2).sum := by
  rw [SweepStep.op, Finsupp.linearCombination_single, one_smul]

/-- The vectors of a labelling in terms of the vectors of the labelling with the first mark
`true`. -/
theorem psiVec_eq_psiTail (r : List (WeightModuleB 2 × Bool)) (y : Bool) (l : List Bool)
    (i : Bool) :
    psiVec A r (y :: l) i =
      psiTail (psiVec A r (true :: l) false) (psiVec A r (true :: l) true) y i := by
  cases y <;> cases i <;>
    simp [psiTail, psiVec_false_cons_false, psiVec_false_cons_true]

/-- The vector number `i` of one labelling. -/
theorem psi_single_one (r : List (WeightModuleB 2 × Bool)) (i : Bool) (u : List Bool) :
    psi A r i (Finsupp.single u 1) = psiVec A r u i := by
  rw [psi_single, one_smul]

/-- The vectors of the empty list of marks vanish. -/
theorem psiVec_nil (r : List (WeightModuleB 2 × Bool)) (i : Bool) : psiVec A r [] i = 0 := by
  cases r <;> rfl

/-- The vectors of a labelling of a row with two more strands on the left, in terms of the
vectors of the labelling of the rest of the row with the first mark `true`. -/
theorem psiVec_cons_cons_cons (a b : WeightModuleB 2 × Bool) (r : List (WeightModuleB 2 × Bool))
    (x m y : Bool) (l : List Bool) (i : Bool) :
    psiVec A (a :: b :: r) (x :: m :: y :: l) i =
      (psiStep (vacVec A a) (epsVec A a) (modeFactor A a) x i fun j =>
        (psiStep (vacVec A b) (epsVec A b) (modeFactor A b) m j
          (psiTail (psiVec A r (true :: l) false) (psiVec A r (true :: l) true) y) :
          (signedObj b).obj.V ⊗[ℂ] (obj (flatRow r)).obj.V) :
        (signedObj a).obj.V ⊗[ℂ] ((signedObj b).obj.V ⊗[ℂ] (obj (flatRow r)).obj.V)) := by
  rw [psiVec_cons]
  congr 1
  funext j
  rw [psiVec_cons]
  congr 1
  funext j'
  exact psiVec_eq_psiTail A r y l j'

/-- The evaluation of a cup on the vectors of a labelling. -/
theorem eval_cup_psiVec (V : WeightModuleB 2) (r : List (WeightModuleB 2 × Bool))
    (hV : IsTypicalColour A V) (u : List Bool) (i : Bool) :
    (eval (WeightModuleB.twist 2) (SweepStep.cup V r).diagram).hom.1 (psiVec A r u i) =
      modeCoeff (A V) • psi A ((V, true) :: (V, false) :: r) i
        ((SweepStep.cup V r).op (potentialVariable A) (Finsupp.single u 1)) := by
  rw [SweepStep.op_single]
  cases u with
  | nil =>
    have h : (SweepStep.cup V r).moves (potentialVariable A) ([] : List Bool) = [] := rfl
    rw [psiVec_nil, map_zero, h, List.map_nil, List.sum_nil, map_zero, smul_zero]
  | cons x l =>
    rw [SweepStep.moves_cup, eval_cup_apply, psiVec_eq_psiTail, TensorProduct.lid_symm_apply,
      TensorProduct.map_tmul, coevaluation_apply_one A V hV, LinearMap.id_apply]
    refine (psiStep_cup _ _ _ _ _ _ _ (modeFactor_true_mul_false A V) _ _ x i).trans ?_
    congr 1
    cases x
    · simp only [Bool.false_eq_true, if_false, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, psi_single_one, psiVec_cons_cons_cons]
      rfl
    · simp only [if_true, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, map_add, psi_single_one, psiVec_cons_cons_cons]
      rfl

/-- The evaluation of a cap on the vectors of a labelling. -/
theorem eval_cap_psiVec (V : WeightModuleB 2) (r : List (WeightModuleB 2 × Bool))
    (hV : IsTypicalColour A V) (u : List Bool) (i : Bool) :
    (eval (WeightModuleB.twist 2) (SweepStep.cap V r).diagram).hom.1
        (psiVec A ((V, false) :: (V, true) :: r) u i) =
      (modeCoeff (A V))⁻¹ • psi A r i
        ((SweepStep.cap V r).op (potentialVariable A) (Finsupp.single u 1)) := by
  rw [SweepStep.op_single]
  have hkm : modeFactor A (V, false) ≠ 0 := by
    intro h
    have h' := modeFactor_true_mul_false A V
    rw [h, mul_zero] at h'
    exact absurd h' (by norm_num)
  match u with
  | [] =>
    have h : (SweepStep.cap V r).moves (potentialVariable A) ([] : List Bool) = [] := rfl
    rw [psiVec_nil, map_zero, h, List.map_nil, List.sum_nil, map_zero, smul_zero]
  | [x] =>
    have h : (SweepStep.cap V r).moves (potentialVariable A) [x] = [] := rfl
    have h0 : psiVec A ((V, false) :: (V, true) :: r) [x] i = 0 := by
      rw [psiVec_cons]
      exact psiStep_zero _ _ _ _ _
    rw [h0, map_zero, h, List.map_nil, List.sum_nil, map_zero, smul_zero]
  | [x, m] =>
    have h : (SweepStep.cap V r).moves (potentialVariable A) [x, m] = [] := rfl
    have h0 : psiVec A ((V, false) :: (V, true) :: r) [x, m] i = 0 := by
      rw [psiVec_cons]
      have h1 : (fun j => psiVec A ((V, true) :: r) [m] j) = fun _ => 0 := by
        funext j
        have h2 : (fun j => psiVec A r [] j) = fun _ => 0 := funext fun j => psiVec_nil A r j
        rw [psiVec_cons, h2]
        exact psiStep_zero _ _ _ _ _
      rw [h1]
      exact psiStep_zero _ _ _ _ _
    rw [h0, map_zero, h, List.map_nil, List.sum_nil, map_zero, smul_zero]
  | x :: m :: y :: l =>
    rw [SweepStep.moves_cap, psiVec_cons_cons_cons]
    refine (eval_cap_apply V r _).trans ?_
    refine (psiStep_cap _ _ _ _ _ _ (modeCoeff (A V)) (modeFactor_true_mul_false A V) hkm
      (ε_ V (Vᘁ : WeightModuleB 2)).hom.1 (evaluation_vacVec_vacVec A V hV)
      (evaluation_vacVec_epsVec A V hV) ?_ (evaluation_epsVec_epsVec A V hV) _ _ x m y i).trans ?_
    · rw [evaluation_epsVec_vacVec A V hV]
    · congr 1
      cases m <;> cases x <;> cases y <;>
        simp only [Bool.false_eq_true, if_true, if_false, Bool.and_true, Bool.and_false,
          Bool.or_true, Bool.or_false, Bool.and_self, Bool.or_self, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, map_zero, psi_single_one,
          ← psiVec_eq_psiTail]

/-- The corner weights of a crossing of the first strand over the second, at the variables
`i ^ (1 - α)`, in terms of the factors of the two strands. -/
theorem cornerWeight_false_modeFactor (a b : WeightModuleB 2 × Bool) :
    cornerWeight false a.2 b.2 (potentialVariable A a.1) (potentialVariable A b.1) 3 ≠ (0 : ℂ) ∧
      cornerWeight false a.2 b.2 (potentialVariable A a.1) (potentialVariable A b.1) 0 *
          modeFactor A b =
        cornerWeight false a.2 b.2 (potentialVariable A a.1) (potentialVariable A b.1) 3 ∧
      cornerWeight false a.2 b.2 (potentialVariable A a.1) (potentialVariable A b.1) 2 *
          modeFactor A a =
        cornerWeight false a.2 b.2 (potentialVariable A a.1) (potentialVariable A b.1) 3 ∧
      cornerWeight false a.2 b.2 (potentialVariable A a.1) (potentialVariable A b.1) 1 *
          (modeFactor A a * modeFactor A b) =
        -cornerWeight false a.2 b.2 (potentialVariable A a.1) (potentialVariable A b.1) 3 := by
  obtain ⟨V, sa⟩ := a
  obtain ⟨W, sb⟩ := b
  have hV : (potentialVariable A V : ℂ) ≠ 0 := Units.ne_zero _
  have hW : (potentialVariable A W : ℂ) ≠ 0 := Units.ne_zero _
  cases sa <;> cases sb <;>
    simp (config := { decide := true }) [cornerWeight, quad, modeFactor_true, modeFactor_false] <;>
    field_simp

/-- The corner weights of a crossing of the first strand under the second, at the variables
`i ^ (1 - α)`, in terms of the factors of the two strands. -/
theorem cornerWeight_true_modeFactor (a b : WeightModuleB 2 × Bool) :
    cornerWeight true a.2 b.2 (potentialVariable A a.1) (potentialVariable A b.1) 3 ≠ (0 : ℂ) ∧
      cornerWeight true a.2 b.2 (potentialVariable A a.1) (potentialVariable A b.1) 0 =
        modeFactor A b *
          cornerWeight true a.2 b.2 (potentialVariable A a.1) (potentialVariable A b.1) 3 ∧
      cornerWeight true a.2 b.2 (potentialVariable A a.1) (potentialVariable A b.1) 2 =
        modeFactor A a *
          cornerWeight true a.2 b.2 (potentialVariable A a.1) (potentialVariable A b.1) 3 ∧
      cornerWeight true a.2 b.2 (potentialVariable A a.1) (potentialVariable A b.1) 1 =
        -(modeFactor A a * modeFactor A b *
          cornerWeight true a.2 b.2 (potentialVariable A a.1) (potentialVariable A b.1) 3) := by
  obtain ⟨V, sa⟩ := a
  obtain ⟨W, sb⟩ := b
  have hV : (potentialVariable A V : ℂ) ≠ 0 := Units.ne_zero _
  have hW : (potentialVariable A W : ℂ) ≠ 0 := Units.ne_zero _
  cases sa <;> cases sb <;>
    simp (config := { decide := true }) [cornerWeight, quad, modeFactor_true, modeFactor_false] <;>
    (try refine ⟨?_, ?_⟩) <;> field_simp

/-- The vectors of a list of one mark on a row with a strand vanish. -/
theorem psiVec_singleton (a : WeightModuleB 2 × Bool) (r : List (WeightModuleB 2 × Bool))
    (x i : Bool) : psiVec A (a :: r) [x] i = 0 := by
  rw [psiVec_cons, funext (psiVec_nil A r)]
  exact psiStep_zero _ _ _ _ _

/-- The vectors of a list of two marks on a row with two strands vanish. -/
theorem psiVec_pair (a b : WeightModuleB 2 × Bool) (r : List (WeightModuleB 2 × Bool))
    (x m i : Bool) : psiVec A (a :: b :: r) [x, m] i = 0 := by
  rw [psiVec_cons, funext (psiVec_singleton A b r m)]
  exact psiStep_zero _ _ _ _ _

/-- The evaluation of a crossing of the first strand over the second on the vectors of a
labelling with three marks or more. -/
theorem eval_cross_false_psiVec_cons (a b : WeightModuleB 2 × Bool)
    (r : List (WeightModuleB 2 × Bool)) (ha : IsTypicalColour A a.1)
    (hb : IsTypicalColour A b.1) (x m y : Bool) (l : List Bool) (i : Bool) :
    (eval (WeightModuleB.twist 2) (SweepStep.cross false a b r).diagram).hom.1
        (psiVec A (a :: b :: r) (x :: m :: y :: l) i) =
      (SweepStep.cross false a b r).vertexScalar A • psi A (b :: a :: r) i
        ((SweepStep.cross false a b r).op (potentialVariable A)
          (Finsupp.single (x :: m :: y :: l) 1)) := by
  have hma := isMode_vacVec_epsVec A a ha
  have hmb := isMode_vacVec_epsVec A b hb
  rw [SweepStep.op_single, psiVec_cons_cons_cons, SweepStep.moves_cross]
  obtain ⟨hw3, hw0, hw2, hw1⟩ := cornerWeight_false_modeFactor A a b
  have hs : (SweepStep.cross false a b r).vertexScalar A *
      cornerWeight false a.2 b.2 (potentialVariable A a.1) (potentialVariable A b.1) 3 =
        CGP.qPow 2 (modeWeight A a * modeWeight A b / 2) := by
    have hc : (SweepStep.cross false a b r).vertexScalar A =
        CGP.qPow 2 (modeWeight A a * modeWeight A b / 2) /
          cornerWeight false a.2 b.2 (potentialVariable A a.1) (potentialVariable A b.1) 3 := by
      simp [SweepStep.vertexScalar]
    rw [hc, div_mul_cancel₀ _ hw3]
  have E : CGP.qPow 2 (modeWeight A a * modeWeight A b / 2 - modeWeight A a - modeWeight A b) *
      modeFactor A a * modeFactor A b = CGP.qPow 2 (modeWeight A a * modeWeight A b / 2) := by
    simp only [modeFactor, ← CGP.QPow.add]
    congr 1
    ring
  have E1 : CGP.qPow 2 (modeWeight A a * modeWeight A b / 2 - modeWeight A a -
      modeWeight A b) * modeFactor A b =
        CGP.qPow 2 (modeWeight A a * modeWeight A b / 2 - modeWeight A a) := by
    simp only [modeFactor, ← CGP.QPow.add]
    congr 1
    ring
  have E2 : CGP.qPow 2 (modeWeight A a * modeWeight A b / 2 - modeWeight A a -
      modeWeight A b) * modeFactor A a =
        CGP.qPow 2 (modeWeight A a * modeWeight A b / 2 - modeWeight A b) := by
    simp only [modeFactor, ← CGP.QPow.add]
    congr 1
    ring
  have hkb : modeFactor A b * CGP.qPow 2 (-modeWeight A b) = 1 := CGP.QPow.mul_neg 2 _
  have hka0 : modeFactor A a ≠ 0 := CGP.QPow.ne_zero 2 _
  have hkb0 : modeFactor A b ≠ 0 := CGP.QPow.ne_zero 2 _
  generalize (SweepStep.cross false a b r).vertexScalar A = c at hs ⊢
  generalize cornerWeight false a.2 b.2 (potentialVariable A a.1) (potentialVariable A b.1) = w
    at hw3 hw0 hw2 hw1 hs ⊢
  have e3 : c * w 3 = CGP.qPow 2 (modeWeight A a * modeWeight A b / 2 - modeWeight A a -
      modeWeight A b) * modeFactor A a * modeFactor A b := by
    rw [hs, E]
  have e0 : c * w 0 = CGP.qPow 2 (modeWeight A a * modeWeight A b / 2 - modeWeight A a -
      modeWeight A b) * modeFactor A a :=
    mul_right_cancel₀ hkb0 (by linear_combination c * hw0 + hs - E)
  have e2 : c * w 2 = CGP.qPow 2 (modeWeight A a * modeWeight A b / 2 - modeWeight A a -
      modeWeight A b) * modeFactor A b :=
    mul_right_cancel₀ hka0 (by linear_combination c * hw2 + hs - E)
  have e1 : c * w 1 = -CGP.qPow 2 (modeWeight A a * modeWeight A b / 2 - modeWeight A a -
      modeWeight A b) :=
    mul_right_cancel₀ (mul_ne_zero hka0 hkb0) (by linear_combination c * hw1 - hs + E)
  rw [eval_cross_false_apply, psiStep_cross_pos (vacVec A a) (epsVec A a) (vacVec A b)
    (epsVec A b) (modeFactor A a) (modeFactor A b)
    (CGP.qPow 2 (modeWeight A a * modeWeight A b / 2 - modeWeight A a - modeWeight A b)) _
    (by rw [E]; exact hma.braiding_hom_vac_vac hmb)
    (by rw [E1]; exact hma.braiding_hom_vac_eps hmb)
    (by
      rw [E2, hma.braiding_hom_eps_vac hmb, ← E1]
      congr 2
      rw [show CGP.qPow 2 (modeWeight A b) = modeFactor A b from rfl]
      linear_combination (-CGP.qPow 2 (modeWeight A a * modeWeight A b / 2 - modeWeight A a -
        modeWeight A b)) * hkb)
    (hma.braiding_hom_eps_eps hmb)]
  cases m <;> cases x <;> cases y <;>
    simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.cons_append, List.nil_append, List.append_nil, map_add, psi_single,
      add_zero, smul_add, smul_smul, e0, e1, e2, e3, add_assoc] <;>
    simp only [psiVec_cons_cons_cons] <;> rfl

/-- The evaluation of a crossing of the first strand under the second on the vectors of a
labelling with three marks or more. -/
theorem eval_cross_true_psiVec_cons (a b : WeightModuleB 2 × Bool)
    (r : List (WeightModuleB 2 × Bool)) (ha : IsTypicalColour A a.1)
    (hb : IsTypicalColour A b.1) (x m y : Bool) (l : List Bool) (i : Bool) :
    (eval (WeightModuleB.twist 2) (SweepStep.cross true a b r).diagram).hom.1
        (psiVec A (a :: b :: r) (x :: m :: y :: l) i) =
      (SweepStep.cross true a b r).vertexScalar A • psi A (b :: a :: r) i
        ((SweepStep.cross true a b r).op (potentialVariable A)
          (Finsupp.single (x :: m :: y :: l) 1)) := by
  have hma := isMode_vacVec_epsVec A a ha
  have hmb := isMode_vacVec_epsVec A b hb
  rw [SweepStep.op_single, psiVec_cons_cons_cons, SweepStep.moves_cross]
  obtain ⟨hw3, hw0, hw2, hw1⟩ := cornerWeight_true_modeFactor A a b
  have hs : (SweepStep.cross true a b r).vertexScalar A *
      cornerWeight true a.2 b.2 (potentialVariable A a.1) (potentialVariable A b.1) 3 =
        CGP.qPow 2 (-(modeWeight A a * modeWeight A b / 2)) := by
    have hc : (SweepStep.cross true a b r).vertexScalar A =
        CGP.qPow 2 (-(modeWeight A a * modeWeight A b / 2)) /
          cornerWeight true a.2 b.2 (potentialVariable A a.1) (potentialVariable A b.1) 3 := by
      simp [SweepStep.vertexScalar]
    rw [hc, div_mul_cancel₀ _ hw3]
  have E : CGP.qPow 2 (-(modeWeight A a * modeWeight A b / 2)) * modeFactor A a *
      modeFactor A b =
        CGP.qPow 2 (modeWeight A a + modeWeight A b - modeWeight A a * modeWeight A b / 2) := by
    simp only [modeFactor, ← CGP.QPow.add]
    congr 1
    ring
  have E1 : CGP.qPow 2 (-(modeWeight A a * modeWeight A b / 2)) * modeFactor A b =
      CGP.qPow 2 (modeWeight A b - modeWeight A a * modeWeight A b / 2) := by
    simp only [modeFactor, ← CGP.QPow.add]
    congr 1
    ring
  have E2 : CGP.qPow 2 (-(modeWeight A a * modeWeight A b / 2)) * modeFactor A a =
      CGP.qPow 2 (modeWeight A a - modeWeight A a * modeWeight A b / 2) := by
    simp only [modeFactor, ← CGP.QPow.add]
    congr 1
    ring
  generalize (SweepStep.cross true a b r).vertexScalar A = c at hs ⊢
  generalize cornerWeight true a.2 b.2 (potentialVariable A a.1) (potentialVariable A b.1) = w
    at hw3 hw0 hw2 hw1 hs ⊢
  have e0 : c * w 0 = CGP.qPow 2 (-(modeWeight A a * modeWeight A b / 2)) * modeFactor A b := by
    linear_combination c * hw0 + modeFactor A b * hs
  have e2 : c * w 2 = CGP.qPow 2 (-(modeWeight A a * modeWeight A b / 2)) * modeFactor A a := by
    linear_combination c * hw2 + modeFactor A a * hs
  have e1 : c * w 1 = -(CGP.qPow 2 (-(modeWeight A a * modeWeight A b / 2)) * modeFactor A a *
      modeFactor A b) := by
    linear_combination c * hw1 - modeFactor A a * modeFactor A b * hs
  rw [eval_cross_true_apply, psiStep_cross_neg (vacVec A a) (epsVec A a) (vacVec A b)
    (epsVec A b) (modeFactor A a) (modeFactor A b)
    (CGP.qPow 2 (-(modeWeight A a * modeWeight A b / 2))) _
    (hma.braiding_inv_vac_vac hmb)
    (by rw [E1]; exact hma.braiding_inv_eps_vac hmb)
    (by rw [E2]; exact hma.braiding_inv_vac_eps hmb)
    (by rw [E]; exact hma.braiding_inv_eps_eps hmb)]
  cases m <;> cases x <;> cases y <;>
    simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.cons_append, List.nil_append, List.append_nil, map_add, psi_single,
      add_zero, smul_add, smul_smul, e0, e1, e2, hs, add_assoc] <;>
    simp only [psiVec_cons_cons_cons] <;> rfl

/-- The evaluation of a crossing on the vectors of a labelling. -/
theorem eval_cross_psiVec (o : Bool) (a b : WeightModuleB 2 × Bool)
    (r : List (WeightModuleB 2 × Bool)) (ha : IsTypicalColour A a.1)
    (hb : IsTypicalColour A b.1) (u : List Bool) (i : Bool) :
    (eval (WeightModuleB.twist 2) (SweepStep.cross o a b r).diagram).hom.1
        (psiVec A (a :: b :: r) u i) =
      (SweepStep.cross o a b r).vertexScalar A • psi A (b :: a :: r) i
        ((SweepStep.cross o a b r).op (potentialVariable A) (Finsupp.single u 1)) := by
  match u with
  | [] =>
    have h0 : psiVec A (a :: b :: r) [] i = 0 := rfl
    have h1 : (SweepStep.cross o a b r).moves (potentialVariable A) ([] : List Bool) = [] := rfl
    rw [SweepStep.op_single, h0, h1, map_zero, List.map_nil, List.sum_nil, map_zero, smul_zero]
  | [x] =>
    have h1 : (SweepStep.cross o a b r).moves (potentialVariable A) [x] = [] := rfl
    rw [SweepStep.op_single, psiVec_singleton, h1, map_zero, List.map_nil, List.sum_nil, map_zero,
      smul_zero]
  | [x, m] =>
    have h1 : (SweepStep.cross o a b r).moves (potentialVariable A) [x, m] = [] := rfl
    rw [SweepStep.op_single, psiVec_pair, h1, map_zero, List.map_nil, List.sum_nil, map_zero,
      smul_zero]
  | x :: m :: y :: l =>
    cases o
    · exact eval_cross_false_psiVec_cons A a b r ha hb x m y l i
    · exact eval_cross_true_psiVec_cons A a b r ha hb x m y l i

/-- The corner weight of a curl is `1`. -/
theorem cornerWeight_curl {R : Type*} [CommRing R] (o s : Bool) (t : Rˣ) :
    cornerWeight o s s t t 2 = (1 : R) := by
  cases o <;> cases s <;> simp (config := { decide := true }) [cornerWeight, quad]

/-- The evaluation of a curl on the vectors of a labelling. -/
theorem eval_curl_psiVec (o : Bool) (a : WeightModuleB 2 × Bool)
    (r : List (WeightModuleB 2 × Bool)) (ha : IsTypicalColour A a.1) (u : List Bool) (i : Bool) :
    (eval (WeightModuleB.twist 2) (SweepStep.curl o a r).diagram).hom.1 (psiVec A (a :: r) u i) =
      (SweepStep.curl o a r).vertexScalar A • psi A (a :: r) i
        ((SweepStep.curl o a r).op (potentialVariable A) (Finsupp.single u 1)) := by
  rw [SweepStep.op_single, SweepStep.moves_curl, cornerWeight_curl, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, psi_single_one]
  cases o
  · have hc : (SweepStep.curl false a r).vertexScalar A =
        CGP.qPow 2 ((A a.1 * A a.1 - 1) / 2) := by
      simp [SweepStep.vertexScalar]
    rw [hc]
    refine (eval_curl_false_apply a r _).trans ?_
    rw [twist_hom_app_signedObj A a ha]
    exact map_smul_id_apply _ _
  · have hc : (SweepStep.curl true a r).vertexScalar A =
        CGP.qPow 2 (-((A a.1 * A a.1 - 1) / 2)) := by
      simp [SweepStep.vertexScalar]
    rw [hc]
    refine (eval_curl_true_apply a r _).trans ?_
    rw [twist_inv_app_signedObj A a ha]
    exact map_smul_id_apply _ _

/-- The vectors of a combination of labellings with the same first mark, on a row with one more
strand on the left. -/
theorem psi_cons_sum_map (a : WeightModuleB 2 × Bool) (r : List (WeightModuleB 2 × Bool))
    (x i : Bool) (L : List (List Bool × ℂ)) :
    psi A (a :: r) i ((L.map fun q => Finsupp.single (x :: q.1) q.2).sum) =
      (psiStep (vacVec A a) (epsVec A a) (modeFactor A a) x i fun j =>
        psi A r j ((L.map fun q => Finsupp.single q.1 q.2).sum) :
        (signedObj a).obj.V ⊗[ℂ] (obj (flatRow r)).obj.V) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil, map_zero]
    exact (psiStep_zero _ _ _ _ _).symm
  | cons q L ih =>
    have h : psi A (a :: r) i ((List.map (fun q => Finsupp.single (x :: q.1) q.2) (q :: L)).sum) =
        (q.2 • psiStep (vacVec A a) (epsVec A a) (modeFactor A a) x i (fun j => psiVec A r q.1 j) +
          psiStep (vacVec A a) (epsVec A a) (modeFactor A a) x i (fun j =>
            psi A r j ((L.map fun q => Finsupp.single q.1 q.2).sum)) :
          (signedObj a).obj.V ⊗[ℂ] (obj (flatRow r)).obj.V) := by
      rw [List.map_cons, List.sum_cons, map_add, psi_single, ih]
      rfl
    rw [h, ← psiStep_smul, ← psiStep_add]
    simp only [List.map_cons, List.sum_cons, map_add, psi_single]
    rfl

/-- The evaluation of an event of a sweep on the vectors of a labelling. -/
theorem SweepStep.eval_psiVec {r r' : List (WeightModuleB 2 × Bool)}
    (s : SweepStep (WeightModuleB 2) r r') (hr : ∀ x ∈ r, IsTypicalColour A x.1)
    (hs : ∀ V ∈ s.cups, IsTypicalColour A V) (u : List Bool) (i : Bool) :
    (eval (WeightModuleB.twist 2) s.diagram).hom.1 (psiVec A r u i) =
      s.vertexScalar A • psi A r' i (s.op (potentialVariable A) (Finsupp.single u 1)) := by
  induction s generalizing u i with
  | cup V r => exact eval_cup_psiVec A V r (hs V (List.mem_singleton.2 rfl)) u i
  | cap V r => exact eval_cap_psiVec A V r (hr (V, false) List.mem_cons_self) u i
  | cross o a b r =>
    exact eval_cross_psiVec A o a b r (hr a List.mem_cons_self)
      (hr b (List.mem_cons_of_mem _ List.mem_cons_self)) u i
  | curl o a r => exact eval_curl_psiVec A o a r (hr a List.mem_cons_self) u i
  | @shift x r₁ r₁' s ih =>
    have ih' := ih (fun y hy => hr y (List.mem_cons_of_mem _ hy)) hs
    match u with
    | [] =>
      have h0 : psiVec A (x :: r₁) [] i = 0 := rfl
      have h1 : (SweepStep.shift x s).moves (potentialVariable A) ([] : List Bool) = [] := rfl
      rw [SweepStep.op_single, h0, h1, map_zero, List.map_nil, List.sum_nil, map_zero, smul_zero]
    | x₀ :: l =>
      rw [SweepStep.op_single, SweepStep.moves_shift, List.map_map]
      refine (eval_shift_apply x s _).trans ?_
      rw [psiVec_cons]
      refine (psiStep_map _ _ _ _ _ _ _).trans ?_
      simp only [ih']
      rw [psiStep_smul, SweepStep.op_single]
      exact congrArg (fun w : (signedObj x).obj.V ⊗[ℂ] (obj (flatRow r₁')).obj.V =>
        s.vertexScalar A • w) (psi_cons_sum_map A x r₁' x₀ i _).symm

/-- The evaluation of an event of a sweep on the vectors of the labellings of a row of typical
colours: the transfer of the label model at the variables `i ^ (1 - α)`, times the scalar of the
event. -/
theorem SweepStep.eval_psi {r r' : List (WeightModuleB 2 × Bool)}
    (s : SweepStep (WeightModuleB 2) r r') (hr : ∀ x ∈ r, IsTypicalColour A x.1)
    (hs : ∀ V ∈ s.cups, IsTypicalColour A V) (i : Bool) (z : List Bool →₀ ℂ) :
    (eval (WeightModuleB.twist 2) s.diagram).hom.1 (psi A r i z) =
      s.vertexScalar A • psi A r' i (s.op (potentialVariable A) z) := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, map_zero, smul_zero]
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg, smul_add]
  | single u c =>
    have h : Finsupp.single u c = c • Finsupp.single u (1 : ℂ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h, map_smul, map_smul, map_smul, map_smul, psi_single_one, s.eval_psiVec A hr hs,
      smul_comm]

/-- The evaluation of a sweep on the vectors of the labellings of a row of typical colours. -/
theorem Sweep.eval_psi {r r' : List (WeightModuleB 2 × Bool)}
    (S : Sweep (WeightModuleB 2) r r') (hr : ∀ x ∈ r, IsTypicalColour A x.1)
    (hS : ∀ V ∈ S.cups, IsTypicalColour A V) (i : Bool) (z : List Bool →₀ ℂ) :
    (eval (WeightModuleB.twist 2) S.diagram).hom.1 (psi A r i z) =
      S.vertexScalar A • psi A r' i (S.op (potentialVariable A) z) := by
  induction S generalizing z with
  | nil r => exact (one_smul ℂ _).symm
  | @cons r₁ r₂ r₃ s S ih =>
    have hr₂ : ∀ x ∈ r₂, IsTypicalColour A x.1 := by
      intro x hx
      rcases SweepStep.mem_cups_of_mem s hx with h | ⟨y, hy, hyx⟩
      · exact hS _ (List.mem_append_left _ h)
      · exact hyx ▸ hr y hy
    have h1 : (eval (WeightModuleB.twist 2) (Sweep.cons s S).diagram).hom.1 (psi A r₁ i z) =
        (eval (WeightModuleB.twist 2) S.diagram).hom.1
          ((eval (WeightModuleB.twist 2) s.diagram).hom.1 (psi A r₁ i z)) := rfl
    rw [h1, s.eval_psi A hr (fun V hV => hS V (List.mem_append_left _ hV)), map_smul,
      ih hr₂ (fun V hV => hS V (List.mem_append_right _ hV)), smul_smul]
    rfl

end RibbonDiagramB
