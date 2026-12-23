import Canon.FoamCategories.Webster.Proofs.CupFirst.Projective
import Canon.FoamCategories.Webster.Proofs.CupSlide.BlockValues

/-!
# The cup at the first place towards other orders

Below the cup at the first place put diagrams to any order of the red strands that keeps the order
of the two ends and that of the others. In the block the combinations of what goes to zero in the
cup, followed by diagrams, are on the sequences of that order exactly what is killed in the box or
beside it. So the tensor product of the cup with the strip to such an order is again induced.

## Main definitions

* `FloerLinks.Webster.CupFirst.cupKilled`: what goes to zero in the cup, followed by diagrams.

## Main statements

* `FloerLinks.Webster.CupFirst.colourValue_mem_cupKilled_iff`: it is what is killed in the parts.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open Canon.Stendhal (RedAlgebra redUnit redIdeal blackFirst redQuotientMap Triple toSeq_mul_redUnit
  redUnit_mul_toSeq extParams)
open FloerLinks.Webster.Stendhal (boxLabels)
open FloerLinks.Webster.RedKLR
open FloerLinks.Webster.RedStrip (colourValue CutBlock blockMap blockMap_eq_zero
  blockMap_surjective)
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}
  [Fact (IsParameterPolynomials C Q)]
  (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lamPlus (0 : Fin (l + 1)))
  (hQ : IsParameterPolynomials C Q)

variable (C Q D w lamPlus) in
/-- What goes to zero in the cup at the first place, followed by any diagrams, in the block. -/
def cupKilled : Submodule k (CutBlock hQ.toOther lamPlus (μ + g)) :=
  Submodule.span k {y | ∃ r c, frontClass C Q D w lamPlus ν
      (belowValue C Q w lamPlus hν hg hQ r) = 0 ∧
    y = colourValue hQ.toOther lamPlus (μ + g)
      (redUnit hQ.toOther lamPlus (μ + g) * r * redUnit hQ.toOther lamPlus (μ + g)) * c}

omit [Fintype I] in
/-- It is stable on the right. -/
theorem mul_mem_cupKilled {y : CutBlock hQ.toOther lamPlus (μ + g)}
    (hy : y ∈ cupKilled C Q D w lamPlus hν hg hQ) (c : CutBlock hQ.toOther lamPlus (μ + g)) :
    y * c ∈ cupKilled C Q D w lamPlus hν hg hQ := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨r, c', hr, rfl⟩ := hy
    exact Submodule.subset_span ⟨r, c' * c, hr, mul_assoc _ _ _⟩
  | zero => simp
  | add y y' _ _ h h' => rw [add_mul]; exact add_mem h h'
  | smul a y _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a h

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- What is zero in the block is a red dot or begins with a black colour. -/
theorem mem_sup_of_colourValue_eq_zero {r : RedAlgebra hQ.toOther lamPlus (μ + g)}
    (h : colourValue hQ.toOther lamPlus (μ + g) r = 0) :
    r ∈ blackFirst hQ.toOther lamPlus (μ + g) ⊔
      (redIdeal hQ.toOther lamPlus (μ + g)).restrictScalars k := by
  obtain ⟨b, hb, he⟩ := blockMap_eq_zero.1 h
  exact Submodule.mem_sup.2
    ⟨b, hb, r - b, Ideal.Quotient.eq.1 he.symm, add_sub_cancel b r⟩

variable {s : Canon.KLR.Seq (embedContent (boxColour (0 : Fin (l + 1))) g 2 +
    embedContent (restColour (0 : Fin (l + 1))) μ l)}

omit [Fintype I] in
/-- Below the box and the other strands what goes to zero in the cup is killed. -/
theorem boxJoin_mul_mem_killed_of_frontClass (hmod : HasCapModules C Q D w lamPlus 0 ν)
    {r : RedAlgebra hQ.toOther lamPlus (μ + g)}
    (hr : frontClass C Q D w lamPlus ν (belowValue C Q w lamPlus hν hg hQ r) = 0) :
    (Canon.KLR.weightCast (extParams hQ.toOther lamPlus)
        (embedContent_add (0 : Fin (l + 1)) μ g)).symm
      (boxJoin 0 lamPlus hQ.toOther μ g (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μ) * r *
        redUnit hQ.toOther lamPlus (μ + g)) ∈
      juxtaposedKilled hQ.toOther lamPlus 0 μ g (boxSubmodule C Q D w lamPlus hg hQ) := by
  set φ := Canon.KLR.weightCast (extParams hQ.toOther lamPlus)
    (embedContent_add (0 : Fin (l + 1)) μ g)
  set B := boxJoin 0 lamPlus hQ.toOther μ g (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μ)
    with hB
  rw [show redUnit hQ.toOther lamPlus (μ + g) =
      ∑ S : Triple (μ + g) (l + 2), Canon.KLR.e _ S.toSeq from rfl, Finset.mul_sum, map_sum]
  refine sum_mem fun S _ => ?_
  let s : Canon.KLR.Seq (embedContent (boxColour (0 : Fin (l + 1))) g 2 +
      embedContent (restColour (0 : Fin (l + 1))) μ l) :=
    ⟨S.toSeq.1, S.toSeq.2.trans (congrArg _ (embedContent_add (0 : Fin (l + 1)) μ g).symm)⟩
  have hs : φ (Canon.KLR.e _ s) = Canon.KLR.e _ S.toSeq := Canon.KLR.weightCast_e _ _ _
  have hJ : restTop lamPlus μ g hQ * φ.symm (B * r) = φ.symm (B * r) := by
    rw [map_mul, ← mul_assoc, hB, boxJoin_tmul, AlgEquiv.symm_apply_apply, restTop, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← map_mul,
      (Canon.Stendhal.isIdempotentElem_redUnit _ _ μ).eq]
  have he : φ.symm (B * r * Canon.KLR.e _ S.toSeq) =
      restTop lamPlus μ g hQ * φ.symm (B * r) * Canon.KLR.e _ s := by
    rw [hJ, map_mul φ.symm (B * r), ← hs, AlgEquiv.symm_apply_apply]
  rw [he]
  refine (frontClass_eq_zero_iff hν hg hQ hmod (s := s) (S := S) rfl (φ.symm (B * r))).1 ?_
  rw [hJ, map_mul φ, AlgEquiv.apply_symm_apply, hs, mul_assoc, hB,
    frontClass_boxJoin_redUnit_mul, belowValue_mul_e, ← belowAction_frontClass, hr, map_zero]

omit [Fintype I] in
/-- A diagram killed in one part, below the unit of triples, goes to zero in the cup. -/
theorem colourValue_boxJoin_mul_mem_cupKilled
    (z : Triple μ l) {x : RedAlgebra hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g}
    {y : RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ}
    (hxu : x * redUnit hQ.toOther _ g = x) (hye : y * Canon.KLR.e _ z.toSeq = y)
    (hxy : x ∈ boxKilledColours hQ.toOther lamPlus 0 g (boxSubmodule C Q D w lamPlus hg hQ) ∨
      y ∈ restKilled hQ.toOther lamPlus 0 μ) (W : RedAlgebra hQ.toOther lamPlus (μ + g)) :
    colourValue hQ.toOther lamPlus (μ + g) (redUnit hQ.toOther lamPlus (μ + g) *
        (boxJoin 0 lamPlus hQ.toOther μ g (x ⊗ₜ (redUnit hQ.toOther _ μ * y)) * W)) ∈
      cupKilled C Q D w lamPlus hν hg hQ := by
  set u := redUnit hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g
  set u' := redUnit hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ
  set j := boxJoin 0 lamPlus hQ.toOther μ g (x ⊗ₜ (u' * y)) with hj
  have hyu : y * u' = y := by rw [← hye, mul_assoc, toSeq_mul_redUnit]
  have hjU : j * redUnit hQ.toOther lamPlus (μ + g) = j := by
    rw [hj, show x ⊗ₜ[k] (u' * y) = (x * u) ⊗ₜ[k] (u' * y * u') by rw [hxu, mul_assoc, hyu],
      boxJoin_mul_tmul, mul_assoc, (redUnit_boxJoin_redUnit (j := (0 : Fin (l + 1))) rfl).2]
  obtain ⟨t, rfl⟩ := (tripleEquiv (lam := lamPlus ∘ gapSkip (0 : Fin (l + 1))) hν).surjective z
  refine Submodule.subset_span ⟨j * 1, colourValue hQ.toOther lamPlus (μ + g) W,
    frontClass_boxJoin_mul_eq_zero hν hg hQ t hxu hye hxy 1, ?_⟩
  rw [mul_one, mul_assoc (redUnit hQ.toOther lamPlus (μ + g)) j, hjU, ← map_mul, mul_assoc]

omit [Fintype I] in
/-- **The cup at the first place towards another order is induced from the box.** -/
theorem colourValue_mem_cupKilled_iff (hmod : HasCapModules C Q D w lamPlus 0 ν)
    (hs : KeepsOrders s) (r : Canon.KLR.KLRAlgebra (extParams hQ.toOther lamPlus) _) :
    colourValue hQ.toOther lamPlus (μ + g) (redUnit hQ.toOther lamPlus (μ + g) *
        Canon.KLR.weightCast _ (embedContent_add (0 : Fin (l + 1)) μ g)
          (restTop lamPlus μ g hQ * r * Canon.KLR.e _ s)) ∈ cupKilled C Q D w lamPlus hν hg hQ ↔
      restTop lamPlus μ g hQ * r * Canon.KLR.e _ s ∈
        juxtaposedKilled hQ.toOther lamPlus 0 μ g (boxSubmodule C Q D w lamPlus hg hQ) := by
  set φ := Canon.KLR.weightCast (extParams hQ.toOther lamPlus)
    (embedContent_add (0 : Fin (l + 1)) μ g)
  set σ := embedIso hQ.toOther g (redValue_boxColour (0 : Fin (l + 1)) lamPlus)
  set ρ := embedIso hQ.toOther μ (redValue_restColour (0 : Fin (l + 1)) lamPlus)
  set U := redUnit hQ.toOther lamPlus (μ + g)
  set u := redUnit hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g with hu
  set u' := redUnit hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ with hu'
  set B := boxJoin 0 lamPlus hQ.toOther μ g (u ⊗ₜ u') with hB
  set K := juxtaposedKilled hQ.toOther lamPlus 0 μ g (boxSubmodule C Q D w lamPlus hg hQ)
  set q := restTop lamPlus μ g hQ * r * Canon.KLR.e _ s with hq
  constructor
  · intro h
    have hmul : ∀ (x : RedAlgebra hQ.toOther lamPlus (μ + g)) (c),
        φ.symm (B * x) ∈ K → φ.symm (B * (x * c)) ∈ K := fun x c hx => by
      rw [← mul_assoc, map_mul]
      exact mul_mem_juxtaposeKilled _ _ hx _
    have hcut : ∀ x, colourValue hQ.toOther lamPlus (μ + g) x = 0 → φ.symm (B * x) ∈ K :=
        fun x hx => by
      rw [← mul_one (φ.symm _), hB, map_mul, boxJoin_tmul, AlgEquiv.symm_apply_apply,
        ← Canon.KLR.concatUnit_mul_juxtapose, mul_assoc (Canon.KLR.concatUnit _ _ _),
        ← AlgEquiv.symm_apply_apply φ (Canon.KLR.juxtapose _ _ _ _), ← map_mul]
      refine concatUnit_mul_mem_killed
        (fun v hv => mem_boxSubmodule_of_ofStendhal_eq_zero hg hQ hv) ?_ 1
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (mem_sup_of_colourValue_eq_zero hQ hx)
      rw [mul_add]
      exact Submodule.add_mem_sup
        (by simpa using Canon.Stendhal.mul_mul_mem_blackFirst ha _ 1) (Ideal.mul_mem_left _ _ hb)
    have key : ∀ y ∈ cupKilled C Q D w lamPlus hν hg hQ,
        ∀ x, colourValue hQ.toOther lamPlus (μ + g) x = y → φ.symm (B * x) ∈ K := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨r', c, hr', rfl⟩ := hy
        intro x hx
        obtain ⟨c, rfl⟩ := blockMap_surjective c
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ c
        have h1 := hcut (x - U * r' * U * c) (by
          rw [map_sub, hx, map_mul _ (U * r' * U) c]
          exact sub_self _)
        have h2 : φ.symm (B * (U * r' * U)) ∈ K := by
          rw [← mul_assoc, ← mul_assoc,
            show B * U = B from (redUnit_boxJoin_redUnit (j := (0 : Fin (l + 1))) rfl).2]
          exact boxJoin_mul_mem_killed_of_frontClass hν hg hQ hmod hr'
        rw [mul_sub, map_sub] at h1
        simpa using add_mem h1 (hmul _ c h2)
      | zero => exact hcut
      | add y y' _ _ hy hy' =>
        intro x hx
        obtain ⟨b, hb⟩ := blockMap_surjective y
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ b
        have h1 := hy' (x - b) (by rw [map_sub, hx, ← hb]; exact add_sub_cancel_left _ _)
        rw [mul_sub, map_sub] at h1
        simpa using add_mem (hy b hb) h1
      | smul a y _ hy =>
        intro x hx
        obtain ⟨b, hb⟩ := blockMap_surjective y
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ b
        have h1 := hcut (x - a • b) (by rw [map_sub, map_smul, hx, ← hb]; exact sub_self _)
        have h2 : φ.symm (B * (a • b)) ∈ K := by
          rw [mul_smul_comm, map_smul]
          exact Submodule.smul_mem _ a (hy b hb)
        rw [mul_sub, map_sub] at h1
        simpa using add_mem h1 h2
    have hin := key _ h _ rfl
    rw [← mul_assoc, show B * U = B from (redUnit_boxJoin_redUnit (j := (0 : Fin (l + 1))) rfl).2]
      at hin
    have hout : Canon.KLR.juxtapose _ _ _ (σ (1 - u) ⊗ₜ ρ u') * (r * Canon.KLR.e _ s) ∈ K :=
      mul_mem_juxtaposeKilled _ _ (juxtapose_mem_killed (Or.inl (mem_boxKilledColours.2 fun b => by
        rw [← cornerValue_redUnit_mul, ← mul_assoc, mul_sub, mul_one, hu,
          (Canon.Stendhal.isIdempotentElem_redUnit _ _ g).eq, sub_self, zero_mul, map_zero]
        exact zero_mem _))) _
    have : q = Canon.KLR.juxtapose _ _ _ (σ (1 - u) ⊗ₜ ρ u') * (r * Canon.KLR.e _ s) +
        φ.symm (B * φ q) := by
      rw [hB, boxJoin_tmul, map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, hq,
        restTop, ← mul_assoc (Canon.KLR.juxtapose _ _ _ (σ u ⊗ₜ _)),
        ← mul_assoc (Canon.KLR.juxtapose _ _ _ (σ u ⊗ₜ _)), ← map_mul (Canon.KLR.juxtapose _ _ _),
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← map_mul ρ, hu',
        (Canon.Stendhal.isIdempotentElem_redUnit _ _ μ).eq, ← mul_assoc, ← add_mul, ← add_mul,
        ← map_add (Canon.KLR.juxtapose _ _ _), ← TensorProduct.add_tmul, map_sub, sub_add_cancel,
        map_one]
    rw [this]
    exact add_mem hout hin
  · intro h
    refine (Submodule.Quotient.mk_eq_zero _).1 (map_juxtaposedKilled_eq_zero hQ
      ((cupKilled C Q D w lamPlus hν hg hQ).mkQ ∘ₗ
        (colourValue hQ.toOther lamPlus (μ + g)).toLinearMap ∘ₗ LinearMap.mulLeft k U)
      (fun z x y hx hy hxy W => (Submodule.Quotient.mk_eq_zero _).2
        (colourValue_boxJoin_mul_mem_cupKilled hν hg hQ z hx hy hxy W)) hs h)

end FloerLinks.Webster.CupFirst

end
