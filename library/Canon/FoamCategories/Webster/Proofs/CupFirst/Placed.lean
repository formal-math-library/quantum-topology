import Canon.FoamCategories.Webster.Proofs.CupFirst.RedDots
import Canon.FoamCategories.Webster.Proofs.RedKLR.CornerValue

/-!
# The box placed in front is the box juxtaposed

For a cup at the first place the placement of the box in front of a triple of the other strands is,
on coloured strands, juxtaposition with the idempotent of that triple.

## Main statements

* `FloerLinks.Webster.CupFirst.cornerValue_boxJoin`: the two agree.
-/

noncomputable section

namespace FloerLinks.Webster.CupFirst

universe u v

open Canon Canon.Stendhal FloerLinks.Webster.Stendhal
open FloerLinks.Webster.RedKLR
open FoamCat.Webster (gapSkip)
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  {P : Canon.KLRParameters D k} {l : ℕ} {Lam : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)}
  {μ g : I →₀ ℕ}

/-- The front is a gap of a cup at the first place. -/
theorem isGap_zero (hj : (j : ℕ) = 0) (w : Triple μ l) : w.IsGap j 0 :=
  ⟨Nat.zero_le _, by simp [hj]⟩

/-- Cutting the corner of triples out of the box and then out of the whole is cutting it once. -/
theorem boxJoin_redUnit_eq (hj : (j : ℕ) = 0) (w : Triple μ l) :
    boxJoin j Lam P μ g (redUnit P (boxLabels Lam j) g ⊗ₜ Canon.KLR.e _ w.toSeq) =
      ∑ z : Triple g 2, Canon.KLR.e (extParams P Lam) (insertBox w 0 z).toSeq := by
  rw [redUnit, TensorProduct.sum_tmul, map_sum]
  exact Finset.sum_congr rfl fun z _ => boxJoin_e Lam hj w z

/-- The unit of the box in front stays among triples. -/
theorem boxJoin_redUnit_mul_redUnit (hj : (j : ℕ) = 0) (w : Triple μ l) :
    boxJoin j Lam P μ g (redUnit P (boxLabels Lam j) g ⊗ₜ Canon.KLR.e _ w.toSeq) *
        redUnit P Lam (μ + g) =
      boxJoin j Lam P μ g (redUnit P (boxLabels Lam j) g ⊗ₜ Canon.KLR.e _ w.toSeq) := by
  rw [boxJoin_redUnit_eq hj, Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => toSeq_mul_redUnit _

/-- The value of the box in front. -/
theorem cornerValue_boxJoin_redUnit (hj : (j : ℕ) = 0) (w : Triple μ l) :
    cornerValue P Lam (μ + g)
        (boxJoin j Lam P μ g (redUnit P (boxLabels Lam j) g ⊗ₜ Canon.KLR.e _ w.toSeq)) =
      (frame Lam g (isGap_zero hj w)).unit P := by
  rw [boxJoin_redUnit_eq hj, map_sum, ← Placement.sum_idem]
  exact Finset.sum_congr rfl fun z _ => by rw [cornerValue_e, idem_frame]

/-- The unit of the box in front absorbs the unit of triples on its left. -/
theorem redUnit_mul_boxJoin_redUnit (hj : (j : ℕ) = 0) (w : Triple μ l) :
    redUnit P Lam (μ + g) *
        boxJoin j Lam P μ g (redUnit P (boxLabels Lam j) g ⊗ₜ Canon.KLR.e _ w.toSeq) =
      boxJoin j Lam P μ g (redUnit P (boxLabels Lam j) g ⊗ₜ Canon.KLR.e _ w.toSeq) := by
  rw [boxJoin_redUnit_eq hj, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => redUnit_mul_toSeq _

/-- Values split above the unit of the box in front. -/
theorem cornerValue_mul_of_left (hj : (j : ℕ) = 0) (w : Triple μ l) (r : RedAlgebra P Lam (μ + g)) :
    cornerValue P Lam (μ + g)
        (r * boxJoin j Lam P μ g (redUnit P (boxLabels Lam j) g ⊗ₜ Canon.KLR.e _ w.toSeq)) =
      cornerValue P Lam (μ + g) r * cornerValue P Lam (μ + g)
        (boxJoin j Lam P μ g (redUnit P (boxLabels Lam j) g ⊗ₜ Canon.KLR.e _ w.toSeq)) := by
  rw [← cornerValue_mul, mul_assoc, redUnit_mul_boxJoin_redUnit hj]

/-- Values split below the unit of the box in front. -/
theorem cornerValue_redUnit_box_mul (hj : (j : ℕ) = 0) (w : Triple μ l)
    (r : RedAlgebra P Lam (μ + g)) :
    cornerValue P Lam (μ + g)
        (boxJoin j Lam P μ g (redUnit P (boxLabels Lam j) g ⊗ₜ Canon.KLR.e _ w.toSeq) * r) =
      cornerValue P Lam (μ + g)
          (boxJoin j Lam P μ g (redUnit P (boxLabels Lam j) g ⊗ₜ Canon.KLR.e _ w.toSeq)) *
        cornerValue P Lam (μ + g) r := by
  rw [← cornerValue_mul, boxJoin_redUnit_mul_redUnit hj]

/-- A dot in the box. -/
theorem boxJoin_x_mul {a : ℕ} (ha : a < Canon.KLR.size (embedContent (boxColour j) g 2))
    (x : RedAlgebra P (boxLabels Lam j) g) (y : RedAlgebra P (Lam ∘ gapSkip j) μ) :
    boxJoin j Lam P μ g ((Canon.KLR.x _ _ a * x) ⊗ₜ y) =
      Canon.KLR.x (extParams P Lam) _ a * boxJoin j Lam P μ g (x ⊗ₜ y) := by
  rw [boxJoin_tmul, boxJoin_tmul, map_mul, embedIso_x, Canon.KLR.juxtapose_x_mul _ ha, map_mul,
    Canon.KLR.weightCast_x]

/-- A crossing in the box. -/
theorem boxJoin_tau_mul {a : ℕ} (ha : a + 1 < Canon.KLR.size (embedContent (boxColour j) g 2))
    (x : RedAlgebra P (boxLabels Lam j) g) (y : RedAlgebra P (Lam ∘ gapSkip j) μ) :
    boxJoin j Lam P μ g ((Canon.KLR.tau _ _ a * x) ⊗ₜ y) =
      Canon.KLR.tau (extParams P Lam) _ a * boxJoin j Lam P μ g (x ⊗ₜ y) := by
  rw [boxJoin_tmul, boxJoin_tmul, map_mul, embedIso_tau, Canon.KLR.juxtapose_tau_mul _ ha, map_mul,
    Canon.KLR.weightCast_tau]

/-- **The box placed in front is the box juxtaposed.** -/
theorem cornerValue_boxJoin (hj : (j : ℕ) = 0) (w : Triple μ l)
    (x : RedAlgebra P (boxLabels Lam j) g) :
    cornerValue P Lam (μ + g) (boxJoin j Lam P μ g
        ((redUnit P (boxLabels Lam j) g * x * redUnit P (boxLabels Lam j) g) ⊗ₜ
          Canon.KLR.e _ w.toSeq)) =
      (frame Lam g (isGap_zero hj w)).hom P (cornerValue P (boxLabels Lam j) g x) := by
  set u := redUnit P (boxLabels Lam j) g with hu
  set E := Canon.KLR.e (extParams P (Lam ∘ gapSkip j)) w.toSeq with hE
  have huu : u * u = u := (isIdempotentElem_redUnit P (boxLabels Lam j) g).eq
  -- enough: one diagram for each value
  suffices h : ∀ v, ∃ y, cornerValue P (boxLabels Lam j) g y = v ∧
      cornerValue P Lam (μ + g) (boxJoin j Lam P μ g ((u * y * u) ⊗ₜ E)) =
        (frame Lam g (isGap_zero hj w)).hom P v by
    obtain ⟨y, hy, he⟩ := h (cornerValue P (boxLabels Lam j) g x)
    rw [← he, ← sub_eq_zero, ← map_sub, ← map_sub, ← TensorProduct.sub_tmul]
    refine cornerValue_eq_zero_of_mem_redIdeal (boxJoin_mem_redIdeal (Or.inl ?_))
    have := redUnit_mul_mul_mem_redIdeal (r := x - y) (by rw [map_sub, hy, sub_self])
    rwa [mul_sub, sub_mul] at this
  intro v
  -- the values on generators
  have gen : ∀ {r t}, cornerValue P (boxLabels Lam j) g r = t →
      cornerValue P Lam (μ + g) (boxJoin j Lam P μ g ((u * r * u) ⊗ₜ E)) =
        (frame Lam g (isGap_zero hj w)).hom P t →
      ∃ y, cornerValue P (boxLabels Lam j) g y = t ∧
        cornerValue P Lam (μ + g) (boxJoin j Lam P μ g ((u * y * u) ⊗ₜ E)) =
          (frame Lam g (isGap_zero hj w)).hom P t := fun h h' => ⟨_, h, h'⟩
  have hone : cornerValue P Lam (μ + g) (boxJoin j Lam P μ g (u ⊗ₜ E)) =
      (frame Lam g (isGap_zero hj w)).unit P := cornerValue_boxJoin_redUnit hj w
  induction v using StendhalAlgebra.induction with
  | algebraMap c =>
    refine gen (r := c • u) ?_ ?_
    · rw [map_smul, hu, cornerValue_redUnit, Algebra.algebraMap_eq_smul_one]
    · rw [Algebra.algebraMap_eq_smul_one, map_smul, Placement.hom_one, mul_smul_comm,
        smul_mul_assoc, huu, huu, ← TensorProduct.smul_tmul', map_smul, map_smul, hone]
  | add a b ha hb =>
    obtain ⟨⟨y, hy, he⟩, ⟨y', hy', he'⟩⟩ := And.intro ha hb
    refine gen (r := y + y') (by rw [map_add, hy, hy']) ?_
    rw [mul_add, add_mul, TensorProduct.add_tmul, map_add, map_add, he, he', map_add]
  | mul a b ha hb =>
    obtain ⟨⟨y, hy, he⟩, ⟨y', hy', he'⟩⟩ := And.intro ha hb
    refine gen (r := y * u * y') (by rw [hu, cornerValue_mul, hy, hy']) ?_
    rw [map_mul, ← he, ← he', ← cornerValue_mul,
      show u * (y * u * y') * u = u * y * u * (u * (u * y' * u)) by
        simp only [← mul_assoc]; rw [mul_assoc (u * y) u u, huu, mul_assoc (u * y) u u, huu],
      show E = E * (E * E) by rw [hE, Canon.KLR.e_mul_self, Canon.KLR.e_mul_self],
      boxJoin_mul_tmul, boxJoin_mul_tmul]
    rw [hu, hE, Canon.KLR.e_mul_self, Canon.KLR.e_mul_self, ← mul_assoc,
      ← boxJoin_redUnit_mul_redUnit hj w, ← mul_assoc, ← boxJoin_mul_tmul, Canon.KLR.e_mul_self,
      mul_assoc _ (redUnit P (boxLabels Lam j) g) (redUnit P (boxLabels Lam j) g),
      (isIdempotentElem_redUnit P (boxLabels Lam j) g).eq]
  | e z =>
    refine gen (r := Canon.KLR.e _ z.toSeq) (cornerValue_e z) ?_
    rw [hu, redUnit_mul_toSeq, toSeq_mul_redUnit, hE, boxJoin_e Lam hj, cornerValue_e,
      Placement.hom_e, idem_frame]
  | x a =>
    refine gen (r := Canon.KLR.x _ _ a) (cornerValue_x a) ?_
    rcases le_or_gt (Canon.KLR.size g + 2) a with ha | ha
    · rw [Canon.KLR.x_out _ (by rw [size_redContent]; omega), StendhalAlgebra.x_out P _ ha,
        map_zero, mul_zero, zero_mul, TensorProduct.zero_tmul, map_zero, map_zero]
    have hux : u * Canon.KLR.x _ _ a * u = Canon.KLR.x _ _ a * u := by
      have hcx : u * Canon.KLR.x _ _ a = Canon.KLR.x _ _ a * u := by
        rw [hu, redUnit, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => (Canon.KLR.x_mul_e _ a z.toSeq).symm
      rw [hcx, mul_assoc, huu]
    have hsz : a < Canon.KLR.size (embedContent (boxColour j) g 2) := by
      rw [← Canon.KLR.size_eq_of_mapDomain_eq (strandColour I (boxColour j)) rfl, size_redContent]
      exact ha
    rw [hux, boxJoin_x_mul hsz, Placement.hom_x _ _ ha, cornerValue_mul_of_left hj,
      cornerValue_x, hone]
    exact congrArg (fun q => StendhalAlgebra.x P Lam (μ + g) q * _) (Nat.zero_add a).symm
  | tau a =>
    refine gen (r := Canon.KLR.tau _ _ a) (cornerValue_tau a) ?_
    rcases le_or_gt (Canon.KLR.size g + 2) (a + 1) with ha | ha
    · rw [Canon.KLR.tau_out _ (by rw [size_redContent]; omega), StendhalAlgebra.tau_out P _ ha,
        map_zero, mul_zero, zero_mul, TensorProduct.zero_tmul, map_zero, map_zero]
    have hsz : a + 1 < Canon.KLR.size (embedContent (boxColour j) g 2) := by
      rw [← Canon.KLR.size_eq_of_mapDomain_eq (strandColour I (boxColour j)) rfl, size_redContent]
      exact ha
    rw [show E = E * E by rw [hE, Canon.KLR.e_mul_self],
      show u * Canon.KLR.tau _ _ a * u = u * (Canon.KLR.tau _ _ a * u) from mul_assoc _ _ _,
      boxJoin_mul_tmul, boxJoin_tau_mul hsz, cornerValue_redUnit_box_mul hj, hone,
      cornerValue_mul_of_left hj, cornerValue_tau, hone, ← Placement.hom_one,
      ← one_mul (StendhalAlgebra.tau P (boxLabels Lam j) g a), map_mul, Placement.hom_tau _ _ ha,
      Placement.hom_one]
    exact congrArg (fun q => _ * (StendhalAlgebra.tau P Lam (μ + g) q * _)) (Nat.zero_add a).symm

end FloerLinks.Webster.CupFirst

end
