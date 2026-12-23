import Canon.FoamCategories.Webster.Proofs.CupFirst.Action

/-!
# Diagrams beside the box in front, as Stendhal diagrams

Nothing violated is used, so these statements hold behind further strands on the left too.

## Main definitions

* `FloerLinks.Webster.CupFirst.restValue`: the value of a diagram beside the box.

## Main results

* `FloerLinks.Webster.CupFirst.restValue_mul`: diagrams beside the box multiply.
* `FloerLinks.Webster.CupFirst.restValue_congr`: only the value beside the box matters.
* `FloerLinks.Webster.CupFirst.frame_hom_mul_restValue`: they commute with the box.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open Canon Canon.Stendhal FloerLinks.Webster.Stendhal
open FloerLinks.Webster.RedKLR
open FoamCat.Webster (gapSkip)
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  {P : Canon.KLRParameters D k} {l : ℕ} {Lam : Fin (l + 2) → I → ℕ} {μ g : I →₀ ℕ}

/-- A diagram beside the box, among triples. -/
def restValue : RedAlgebra P (Lam ∘ gapSkip (0 : Fin (l + 1))) μ →ₗ[k]
    Canon.StendhalAlgebra P Lam (μ + g) where
  toFun b := cornerValue P Lam (μ + g) (boxJoin 0 Lam P μ g
    (redUnit P _ g ⊗ₜ (redUnit P _ μ * b * redUnit P _ μ)))
  map_add' a b := by simp only [mul_add, add_mul, TensorProduct.tmul_add, map_add]
  map_smul' c a := by
    simp only [mul_smul_comm, smul_mul_assoc, TensorProduct.tmul_smul, map_smul, RingHom.id_apply]

/-- The arrangements of the box in front of all arrangements beside it. -/
def frontSum : Canon.StendhalAlgebra P Lam (μ + g) :=
  ∑ w : Triple μ l, (frame Lam g (isGap_zero (j := (0 : Fin (l + 1))) rfl w)).unit P

/-- The value beside the box decides. -/
theorem restValue_congr {b b' : RedAlgebra P (Lam ∘ gapSkip (0 : Fin (l + 1))) μ}
    (h : cornerValue P _ μ b = cornerValue P _ μ b') :
    restValue (g := g) b = restValue b' := by
  rw [← sub_eq_zero, ← map_sub]
  exact cornerValue_eq_zero_of_mem_redIdeal
    (boxJoin_mem_redIdeal (Or.inr (redUnit_mul_mul_mem_redIdeal (by rw [map_sub, h, sub_self]))))

/-- Nothing beside the box is the box in front of every arrangement. -/
theorem restValue_redUnit :
    restValue (g := g) (redUnit P (Lam ∘ gapSkip (0 : Fin (l + 1))) μ) = frontSum := by
  show cornerValue P Lam (μ + g) _ = _
  rw [(isIdempotentElem_redUnit _ _ μ).eq, (isIdempotentElem_redUnit _ _ μ).eq, redUnit, redUnit,
    TensorProduct.tmul_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun w _ => cornerValue_boxJoin_redUnit rfl w

/-- An arrangement beside the box. -/
theorem restValue_e (w : Triple μ l) :
    restValue (g := g) (Canon.KLR.e (extParams P (Lam ∘ gapSkip (0 : Fin (l + 1)))) w.toSeq) =
      (frame Lam g (isGap_zero (j := (0 : Fin (l + 1))) rfl w)).unit P := by
  show cornerValue P Lam (μ + g) _ = _
  rw [redUnit_mul_toSeq, toSeq_mul_redUnit, cornerValue_boxJoin_redUnit rfl w]

/-- **Diagrams beside the box multiply.** -/
theorem restValue_mul (a b : RedAlgebra P (Lam ∘ gapSkip (0 : Fin (l + 1))) μ) :
    restValue (g := g) (a * redUnit P _ μ * b) = restValue a * restValue b := by
  set u := redUnit P (boxLabels Lam (0 : Fin (l + 1))) g with hu
  set u' := redUnit P (Lam ∘ gapSkip (0 : Fin (l + 1))) μ with hu'
  have huu : u * u = u := (isIdempotentElem_redUnit _ _ _).eq
  have huu' : u' * u' = u' := (isIdempotentElem_redUnit _ _ _).eq
  show cornerValue P Lam (μ + g) _ =
    cornerValue P Lam (μ + g) _ * cornerValue P Lam (μ + g) _
  rw [cornerValue_redUnit_boxJoin_mul, ← boxJoin_mul_tmul, huu]
  refine congrArg (fun y => cornerValue P Lam (μ + g) (boxJoin 0 Lam P μ g (u ⊗ₜ y))) ?_
  simp only [mul_assoc]
  rw [← mul_assoc u' u', huu']

/-- The box beside nothing absorbs its own units. -/
theorem frontSum_mul_frontSum :
    frontSum * frontSum = (frontSum : Canon.StendhalAlgebra P Lam (μ + g)) := by
  rw [← restValue_redUnit, ← restValue_mul, (isIdempotentElem_redUnit _ _ μ).eq,
    (isIdempotentElem_redUnit _ _ μ).eq]

/-- A dot beside the box. -/
theorem restValue_x (p : ℕ) :
    restValue (g := g) (Canon.KLR.x (extParams P (Lam ∘ gapSkip (0 : Fin (l + 1)))) _ p) =
      StendhalAlgebra.x P Lam (μ + g) (Canon.KLR.size g + 2 + p) * frontSum := by
  set u' := redUnit P (Lam ∘ gapSkip (0 : Fin (l + 1))) μ with hu'
  have hux : u' * Canon.KLR.x _ _ p * u' = Canon.KLR.x _ _ p * u' := by
    have hcx : u' * Canon.KLR.x _ _ p = Canon.KLR.x _ _ p * u' := by
      rw [hu', redUnit, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => (Canon.KLR.x_mul_e _ p z.toSeq).symm
    rw [hcx, mul_assoc, (isIdempotentElem_redUnit _ _ _).eq]
  rw [← restValue_redUnit]
  show cornerValue P Lam (μ + g) _ = _ * cornerValue P Lam (μ + g) _
  rw [hux, (isIdempotentElem_redUnit _ _ μ).eq, (isIdempotentElem_redUnit _ _ μ).eq,
    boxJoin_mul_x, cornerValue_mul_of_rest, cornerValue_x,
    ← Canon.KLR.size_eq_of_mapDomain_eq (strandColour I (boxColour (0 : Fin (l + 1)))) rfl,
    size_redContent]

/-- A crossing beside the box. -/
theorem restValue_tau (p : ℕ) :
    restValue (g := g) (Canon.KLR.tau (extParams P (Lam ∘ gapSkip (0 : Fin (l + 1)))) _ p) =
      frontSum * (StendhalAlgebra.tau P Lam (μ + g) (Canon.KLR.size g + 2 + p) * frontSum) := by
  set u := redUnit P (boxLabels Lam (0 : Fin (l + 1))) g with hu
  set u' := redUnit P (Lam ∘ gapSkip (0 : Fin (l + 1))) μ with hu'
  have huu : u * u = u := (isIdempotentElem_redUnit _ _ _).eq
  have hU : cornerValue P Lam (μ + g) (boxJoin 0 Lam P μ g (u ⊗ₜ u')) = frontSum := by
    rw [← restValue_redUnit]
    show _ = cornerValue P Lam (μ + g) _
    rw [(isIdempotentElem_redUnit _ _ μ).eq, (isIdempotentElem_redUnit _ _ μ).eq]
  show cornerValue P Lam (μ + g) _ = _
  rw [show u ⊗ₜ[k] (u' * Canon.KLR.tau _ _ p * u') =
      (u * u) ⊗ₜ[k] (u' * (Canon.KLR.tau _ _ p * u')) by rw [huu, mul_assoc],
    boxJoin_mul_tmul, boxJoin_mul_tau, cornerValue_rest_mul, cornerValue_mul_of_rest,
    cornerValue_tau, hU,
    ← Canon.KLR.size_eq_of_mapDomain_eq (strandColour I (boxColour (0 : Fin (l + 1)))) rfl,
    size_redContent]

/-- **A diagram of the box commutes with one beside it.** -/
theorem frame_hom_mul_restValue (w w' : Triple μ l)
    (a : Canon.StendhalAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g)
    (b : RedAlgebra P (Lam ∘ gapSkip (0 : Fin (l + 1))) μ) :
    (frame Lam g (isGap_zero (j := (0 : Fin (l + 1))) rfl w)).hom P a *
        restValue (Canon.KLR.e _ w.toSeq * b * Canon.KLR.e _ w'.toSeq) =
      restValue (Canon.KLR.e _ w.toSeq * b * Canon.KLR.e _ w'.toSeq) *
        (frame Lam g (isGap_zero (j := (0 : Fin (l + 1))) rfl w')).hom P a := by
  set u := redUnit P (boxLabels Lam (0 : Fin (l + 1))) g with hu
  set E := Canon.KLR.e (extParams P (Lam ∘ gapSkip (0 : Fin (l + 1)))) w.toSeq with hE
  set E' := Canon.KLR.e (extParams P (Lam ∘ gapSkip (0 : Fin (l + 1)))) w'.toSeq with hE'
  have huu : u * u = u := (isIdempotentElem_redUnit _ _ _).eq
  have hu'E : redUnit P _ μ * (E * b * E') * redUnit P _ μ = E * b * E' := by
    rw [mul_assoc E, ← mul_assoc _ E, hE, redUnit_mul_toSeq, mul_assoc, mul_assoc b, hE',
      toSeq_mul_redUnit]
  obtain ⟨x, rfl⟩ := cornerValue_surjective a
  show _ * cornerValue P Lam (μ + g) _ = cornerValue P Lam (μ + g) _ * _
  rw [hu'E, ← cornerValue_boxJoin (j := (0 : Fin (l + 1))) rfl w x,
    ← cornerValue_boxJoin (j := (0 : Fin (l + 1))) rfl w' x]
  have h1 : cornerValue P Lam (μ + g) (boxJoin 0 Lam P μ g ((u * x * u) ⊗ₜ E)) *
        cornerValue P Lam (μ + g) (boxJoin 0 Lam P μ g (u ⊗ₜ (E * b * E'))) =
      cornerValue P Lam (μ + g) (boxJoin 0 Lam P μ g ((u * x * u) ⊗ₜ (E * b * E'))) := by
    rw [← cornerValue_mul]
    refine congrArg _ ?_
    rw [show (u * x * u) ⊗ₜ[k] E = ((u * x * u) ⊗ₜ[k] E) * (u ⊗ₜ[k] E) by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc (u * x), huu, Canon.KLR.e_mul_self],
      map_mul, mul_assoc _ _ (redUnit P Lam (μ + g)),
      boxJoin_redUnit_mul_redUnit (j := (0 : Fin (l + 1))) rfl w,
      ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc (u * x), huu,
      Canon.KLR.e_mul_self, ← boxJoin_mul_tmul, mul_assoc (u * x), huu, ← mul_assoc,
      ← mul_assoc, Canon.KLR.e_mul_self]
  have h2 : cornerValue P Lam (μ + g) (boxJoin 0 Lam P μ g (u ⊗ₜ (E * b * E'))) *
        cornerValue P Lam (μ + g) (boxJoin 0 Lam P μ g ((u * x * u) ⊗ₜ E')) =
      cornerValue P Lam (μ + g) (boxJoin 0 Lam P μ g ((u * x * u) ⊗ₜ (E * b * E'))) := by
    rw [← cornerValue_mul]
    refine congrArg _ ?_
    rw [show u ⊗ₜ[k] (E * b * E') = (u ⊗ₜ[k] (E * b * E')) * (u ⊗ₜ[k] E') by
        rw [Algebra.TensorProduct.tmul_mul_tmul, huu, mul_assoc _ E', hE', Canon.KLR.e_mul_self],
      map_mul, mul_assoc _ _ (redUnit P Lam (μ + g)),
      boxJoin_redUnit_mul_redUnit (j := (0 : Fin (l + 1))) rfl w',
      ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, huu, mul_assoc _ E', hE',
      Canon.KLR.e_mul_self, ← boxJoin_mul_tmul, ← mul_assoc u, ← mul_assoc u, huu, mul_assoc _ E',
      Canon.KLR.e_mul_self]
  rw [h1, h2]

end FloerLinks.Webster.CupFirst

end
