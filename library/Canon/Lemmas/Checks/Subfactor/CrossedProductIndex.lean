import Canon.Lemmas.Checks.Subfactor.CrossedProductInclusion
import Canon.Lemmas.SmallIndexSubfactors.FixedPoints.Index
import Canon.Lemmas.Subfactor.BridgeTransfer
import Canon.Lemmas.Subfactor.FixedPoint.Galois
import Mathlib.GroupTheory.Complement

/-!
# The index of a crossed product by a subgroup

Let an outer action of a finite group `G` on a factor `R` of type II₁ be implemented by unitaries,
and let the commutant `R'` be a factor of type II₁ as well. The commutants of the fixed points of a
subgroup `S` and of `G` are the crossed products `R' ⋊ S ⊆ R' ⋊ G`; they are factors of type II₁,
and the index of the inclusion is `[G : S]`, as the source says (p. 3).

## Main results

* `Checks.GroupSubgroup.exists_isTrace_commutant`
* `Checks.GroupSubgroup.jonesIndex_commutant`
* `Checks.GroupSubgroup.isIIOneFactor_commutant`
-/

universe u v

namespace Checks.GroupSubgroup

open Subfactor SmallIndexSubfactors VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R P Q : VonNeumannAlgebra H} {G : Type v} [Group G]
  {α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)} {W : G →* (H →L[ℂ] H)}

/-- An outer action has coordinates that are the adjoints of one another. -/
theorem exists_coordinates_star [Finite G] [DecidableEq G] (hα : IsOuterAction R α)
    (hR : R.IsIIOneFactor) (hP : IsFixedPointAlgebra R α Set.univ P) :
    ∃ (n : ℕ) (b : Fin n → R.toStarSubalgebra),
      ∀ g, ∑ i, α g (b i) * star (b i) = if g = 1 then 1 else 0 := by
  have := Fintype.ofFinite G
  obtain ⟨τ, hτ⟩ := hR.2.2
  have hfin : jonesIndex P R ≠ ⊤ := by
    rw [jonesIndex_eq_subgroup_index hα hR (S := ⊥) hP ⟨le_rfl, fun x => ⟨fun _ g hg => by
      rw [Subgroup.mem_bot.1 hg, map_one]
      rfl, fun _ => x.2⟩⟩]
    exact ENNReal.natCast_ne_top _
  obtain ⟨n, b, hbR, hb⟩ := exists_isQuasiBasis_of_jonesIndex_ne_top hR.1 hP.1 hτ hfin
  let r : ℝ := (Nat.card G : ℝ)⁻¹
  have hr : ((r : ℝ) : ℂ) * Nat.card G = 1 := by
    simp only [r]
    push_cast
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  have hE (x : R.toStarSubalgebra) :
      traceExpectation P τ x = ((r : ℂ) • ∑ g, α g x : R.toStarSubalgebra) := by
    refine hτ.traceExpectation_eq hP.1 x.2 ((hP.2 _).2 fun g _ => ?_) fun a ha => ?_
    · rw [map_smul, action_sum_univ]
    · let a' : R.toStarSubalgebra := ⟨a, hP.1 ha⟩
      have h₁ (g : G) : τ (α g x * a' : R.toStarSubalgebra) = τ (x * a' : R.toStarSubalgebra) := by
        rw [← hτ.apply_starAlgEquiv hR.1 hτ (α g) (x * a'), map_mul, (hP.2 a').1 ha g trivial]
      calc _ = τ ((r : ℂ) • ∑ g, ((α g x * a' : R.toStarSubalgebra) : H →L[ℂ] H)) := by
            rw [← AddSubmonoidClass.coe_finsetSum, ← Finset.sum_mul, ← SetLike.val_smul,
              ← smul_mul_assoc]
            rfl
        _ = (r : ℂ) * ∑ g, τ (α g x * a' : R.toStarSubalgebra) := by
            rw [hτ.map_smul _ (sum_mem fun g _ => (α g x * a').2),
              hτ.map_sum _ _ fun g _ => (α g x * a').2]
        _ = _ := by
            rw [Finset.sum_congr rfl fun g _ => h₁ g, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← mul_assoc, hr, one_mul]
            rfl
  let b' : Fin n → R.toStarSubalgebra := fun i => ⟨b i, hbR i⟩
  have hsum (x : R.toStarSubalgebra) :
      ∑ g, α g x * ((r : ℂ) • ∑ i, α g (b' i) * star (b' i)) = x := by
    have h₁ : ∑ i, b' i * ((r : ℂ) • ∑ g, α g (star (b' i) * star x)) = star x := by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hb _ (star x).2)
      exact congrArg (b i * ·) (hE (star (b' i) * star x)).symm
    have h₂ := congrArg star h₁
    simp only [star_sum, star_mul, star_smul, ← map_star, star_star, Complex.star_def,
      Complex.conj_ofReal] at h₂
    refine Eq.trans ?_ h₂
    simp only [Finset.mul_sum, Finset.smul_sum, Finset.sum_mul, map_mul, mul_assoc,
      smul_mul_assoc, mul_smul_comm]
    exact Finset.sum_comm
  have hcoord (g : G) : (r : ℂ) • ∑ i, α g (b' i) * star (b' i) = if g = 1 then 1 else 0 := by
    refine sub_eq_zero.1 (hα.eq_zero_of_forall_sum_apply_mul hR (fun g =>
      (r : ℂ) • ∑ i, α g (b' i) * star (b' i) - if g = 1 then 1 else 0) (fun x => ?_) g)
    simp only [mul_sub, Finset.sum_sub_distrib, hsum]
    simp
  refine ⟨n, fun i => ((Real.sqrt r : ℝ) : ℂ) • b' i, fun g => ?_⟩
  rw [← hcoord g, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, star_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.2 (Nat.cast_nonneg _))]

variable (hW : ∀ g (x : R.toStarSubalgebra), W g * x = α g x * W g)

/-- The automorphism of the commutant by a unitary that implements the action. -/
noncomputable def conjStarAlgEquiv (hWs : ∀ g, star (W g) = W g⁻¹) (g : G) :
    R.commutant.toStarSubalgebra ≃⋆ₐ[ℂ] R.commutant.toStarSubalgebra :=
  letI := conjAction hW
  { MulSemiringAction.toRingEquiv G R.commutant.toStarSubalgebra g with
    map_star' := fun a => Subtype.ext (by
      show W g * star (a : H →L[ℂ] H) * W g⁻¹ = star (W g * a * W g⁻¹)
      rw [star_mul, star_mul, hWs, hWs, inv_inv, mul_assoc])
    map_smul' := fun c a => Subtype.ext (by
      show W g * (c • (a : H →L[ℂ] H)) * W g⁻¹ = c • (W g * a * W g⁻¹)
      rw [mul_smul_comm, smul_mul_assoc]) }

include hW in
/-- The implementing unitaries preserve the trace of the commutant. -/
theorem apply_conj (hWs : ∀ g, star (W g) = W g⁻¹) (hR : R.IsFactorB) {τ : (H →L[ℂ] H) → ℂ}
    (hτ : R.commutant.IsTrace τ) (g : G) {a : H →L[ℂ] H} (ha : a ∈ R.commutant) :
    τ (W g * a * W g⁻¹) = τ a :=
  hτ.apply_starAlgEquiv (TracialVector.isFactor_commutant hR) hτ (conjStarAlgEquiv hW hWs g) ⟨a, ha⟩

include hW in
/-- The operators that commute with the fixed points of the group are the sums over the group. -/
theorem exists_sum_eq [Fintype G] (hα : IsOuterAction R α) (hR : R.IsIIOneFactor)
    (hP : IsFixedPointAlgebra R α Set.univ P) {T : H →L[ℂ] H} (hT : T ∈ P.commutant) :
    ∃ a : G → H →L[ℂ] H, (∀ g, a g ∈ R.commutant) ∧ ∑ g, a g * W g = T := by
  obtain ⟨z, -, hz⟩ := (mem_commutant_iff_exists hW hα hR (S := ⊤) (by rwa [Subgroup.coe_top])
    T).1 hT
  exact ⟨fun g => z.coeff g, fun g => (z.coeff g).2, by rw [← hz, sumHom_apply]⟩

/-- The commutant of the fixed points of a subgroup lies in that for the group. -/
theorem commutant_le [Finite G] (hα : IsOuterAction R α) (hR : R.IsIIOneFactor) {S : Subgroup G}
    (hP : IsFixedPointAlgebra R α Set.univ P) (hQ : IsFixedPointAlgebra R α (S : Set G) Q) :
    Q.commutant ≤ P.commutant := fun _ hx => mem_commutant_iff.2 fun y hy =>
  mem_commutant_iff.1 hx y ((isIrreducible_of_isFixedPointAlgebra hα hR hP hQ).1 hy)

include hW in
/-- **The crossed product of the commutant has a trace** as soon as the commutant has one: it takes
the coefficient of the unit of the group. -/
theorem exists_isTrace_commutant [Finite G] (hα : IsOuterAction R α) (hR : R.IsIIOneFactor)
    (hWs : ∀ g, star (W g) = W g⁻¹) (hP : IsFixedPointAlgebra R α Set.univ P)
    (h : ∃ τ, R.commutant.IsTrace τ) : ∃ σ, P.commutant.IsTrace σ := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨τ, hτ⟩ := h
  obtain ⟨n, b, hb⟩ := exists_coordinates_star hα hR hP
  let c (T : H →L[ℂ] H) : H →L[ℂ] H := ∑ i, (b i : H →L[ℂ] H) * T * star (b i)
  have hterm {a : H →L[ℂ] H} (ha : a ∈ R.commutant) (k : G) :
      c (a * W k) = if k = 1 then a else 0 := by
    have h := sum_mul_term_mul hW hb ha 1 k
    simp only [map_one, eq_comm (a := (1 : G))] at h
    refine Eq.trans h ?_
    split_ifs with hk
    · rw [hk, map_one, mul_one]
    · rfl
  have hexp {T : H →L[ℂ] H} (hT : T ∈ P.commutant) := exists_sum_eq hW hα hR hP hT
  have hc_sum {ι : Type v} (s : Finset ι) (f : ι → H →L[ℂ] H) :
      c (∑ j ∈ s, f j) = ∑ j ∈ s, c (f j) := by
    simp only [c, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  have hcR {T : H →L[ℂ] H} (hT : T ∈ P.commutant) : c T ∈ R.commutant := by
    obtain ⟨a, ha, rfl⟩ := hexp hT
    rw [hc_sum]
    refine sum_mem fun g _ => ?_
    rw [hterm (ha g)]
    split_ifs
    · exact ha g
    · exact zero_mem _
  have : NeZero n := ⟨by
    rintro rfl
    have h : (0 : H →L[ℂ] H) = 1 := by simpa using congrArg Subtype.val (hb 1)
    exact zero_ne_one (hτ.map_zero.symm.trans ((congrArg τ h).trans hτ.map_one))⟩
  refine ⟨fun T => τ (c T), ?_, ?_, fun T hT U hU => ?_, fun T hT h => ?_⟩
  · obtain ⟨⟨ξ, hξ, hval⟩, -⟩ := hτ
    let ζ (p : ℕ × Fin n) : H := (star (b p.2) : R.toStarSubalgebra).1 (ξ p.1)
    have hζ : Summable fun p => ‖ζ p‖ ^ 2 := by
      refine (summable_prod_of_nonneg fun p => sq_nonneg _).2 ⟨fun k => Summable.of_finite, ?_⟩
      simp only [tsum_fintype]
      refine summable_sum fun i _ => ?_
      refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_)
        (hξ.mul_left (‖(star (b i) : R.toStarSubalgebra).1‖ ^ 2))
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
    refine ⟨fun m => ζ (Nat.divModEquiv n m), (Nat.divModEquiv n).summable_iff.2 hζ, fun T hT => ?_⟩
    have hs : Summable fun p => inner ℂ (ζ p) (T (ζ p)) := by
      refine Summable.of_norm_bounded (hζ.mul_left ‖T‖) fun p => ?_
      calc _ ≤ ‖ζ p‖ * ‖T (ζ p)‖ := norm_inner_le_norm _ _
        _ ≤ ‖ζ p‖ * (‖T‖ * ‖ζ p‖) := by gcongr; exact T.le_opNorm _
        _ = _ := by ring
    show τ (c T) = _
    rw [hval _ (hcR hT), (Nat.divModEquiv n).tsum_eq fun p => inner ℂ (ζ p) (T (ζ p)),
      hs.tsum_prod]
    refine tsum_congr fun k => ?_
    rw [tsum_fintype, sum_apply, inner_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (ContinuousLinearMap.adjoint_inner_left (b i : H →L[ℂ] H) (T (ζ (k, i))) (ξ k)).symm
  · show τ (c 1) = 1
    have h := hterm (one_mem R.commutant) 1
    rw [map_one, mul_one, if_pos rfl] at h
    rw [h, hτ.map_one]
  · show τ (c (T * U)) = τ (c (U * T))
    obtain ⟨a, ha, rfl⟩ := hexp hT
    obtain ⟨a', ha', rfl⟩ := hexp hU
    have hprod {x y : H →L[ℂ] H} (hx : x ∈ R.commutant) (hy : y ∈ R.commutant) (g h : G) :
        c (x * W g * (y * W h)) = if h = g⁻¹ then x * (W g * y * W g⁻¹) else 0 := by
      have e : x * W g * (y * W h) = x * (W g * y * W g⁻¹) * W (g * h) := by
        have h₁ : W g⁻¹ * W (g * h) = W h := by rw [← map_mul, inv_mul_cancel_left]
        simp only [mul_assoc, h₁]
      rw [e, hterm (mul_mem hx (conj_mem_commutant hW g hy))]
      simp only [mul_eq_one_iff_eq_inv']
    have hsum {x y : G → H →L[ℂ] H} (hx : ∀ g, x g ∈ R.commutant) (hy : ∀ g, y g ∈ R.commutant) :
        τ (c ((∑ g, x g * W g) * ∑ h, y h * W h)) =
          ∑ g, τ (x g * (W g * y g⁻¹ * W g⁻¹)) := by
      rw [Finset.sum_mul_sum, hc_sum]
      simp only [hc_sum, hprod (hx _) (hy _), Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact hτ.map_sum _ _ fun g _ => mul_mem (hx g) (conj_mem_commutant hW g (hy _))
    rw [hsum ha ha', hsum ha' ha, ← Equiv.sum_comp (Equiv.inv G)]
    refine Finset.sum_congr rfl fun g _ => ?_
    have h₁ : W g⁻¹ * W g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [Equiv.inv_apply, inv_inv, hτ.mul_comm (ha' g) (conj_mem_commutant hW g (ha g⁻¹)),
      ← apply_conj hW hWs hR.1 hτ g⁻¹
        (mul_mem (conj_mem_commutant hW g (ha g⁻¹)) (ha' g)), inv_inv]
    congr 1
    simp only [mul_assoc]
    rw [← mul_assoc (W g⁻¹) (W g), h₁, one_mul]
  · have e : c (star T * T) = ∑ i, star (T * (star (b i) : R.toStarSubalgebra)) *
        (T * (star (b i) : R.toStarSubalgebra)) :=
      Finset.sum_congr rfl fun i _ => by
        rw [star_mul]
        simp only [mul_assoc]
        congr 1
        exact (congrArg Subtype.val (star_star (b i))).symm
    have h₀ : 0 ≤ c (star T * T) := by
      rw [e]
      exact Finset.sum_nonneg fun i _ => star_mul_self_nonneg _
    have hsq : star (CFC.sqrt (c (star T * T))) * CFC.sqrt (c (star T * T)) = c (star T * T) := by
      rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ h₀]
    have h₁ : c (star T * T) = 0 := by
      rw [← hsq, hτ.eq_zero_of_star_mul_self (R.commutant.sqrt_mem
        (hcR (mul_mem (star_mem hT) hT))) (by rw [hsq]; exact h), mul_zero]
    have h₂ (i) : T * (star (b i) : R.toStarSubalgebra) = 0 := by
      rw [e, Finset.sum_eq_zero_iff_of_nonneg fun i _ => star_mul_self_nonneg _] at h₁
      exact CStarRing.star_mul_self_eq_zero_iff _ |>.1 (h₁ i (Finset.mem_univ i))
    obtain ⟨a, ha, rfl⟩ := hexp hT
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [← sum_mul_sum_mul hW hb ha g]
    exact Finset.sum_eq_zero fun i _ => by rw [mul_assoc, h₂, mul_zero]

include hW in
/-- **The index of the crossed products is the index of the subgroup.** Let an outer action of a
finite group `G` on a factor `R` of type II₁ be implemented by unitaries, and let the commutant of
`R` have a trace. The commutants of the fixed points of a subgroup `S` and of those of `G` are the
crossed products of the commutant of `R` by `S` and by `G`, and the index is `[G : S]`. -/
theorem jonesIndex_commutant [Finite G] (hα : IsOuterAction R α) (hR : R.IsIIOneFactor)
    (hWs : ∀ g, star (W g) = W g⁻¹) (h : ∃ τ, R.commutant.IsTrace τ) {S : Subgroup G}
    (hP : IsFixedPointAlgebra R α Set.univ P) (hQ : IsFixedPointAlgebra R α (S : Set G) Q) :
    jonesIndex Q.commutant P.commutant = S.index := by
  classical
  have := Fintype.ofFinite G
  have hle := commutant_le hα hR hP hQ
  obtain ⟨σ, hσ⟩ := exists_isTrace_commutant hW hα hR hWs hP h
  obtain ⟨n, b, hb⟩ := exists_coordinates_star hα hR hP
  obtain ⟨T, hT, -⟩ := S.exists_isComplement_right 1
  let t : Fin S.index ≃ T := (Finite.equivFinOfCardEq hT.card_right).symm
  let E (X : H →L[ℂ] H) : H →L[ℂ] H :=
    ∑ i, ((∑ s : S, α s (b i) : R.toStarSubalgebra) : H →L[ℂ] H) * X *
      (star (b i) : R.toStarSubalgebra)
  have hE_sum {ι : Type v} (s : Finset ι) (f : ι → H →L[ℂ] H) :
      E (∑ j ∈ s, f j) = ∑ j ∈ s, E (f j) := by
    simp only [E, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  have hterm {a : H →L[ℂ] H} (ha : a ∈ R.commutant) (k : G) :
      E (a * W k) = if k ∈ S then a * W k else 0 := by
    calc _ = ∑ s : S, ∑ i, (α s (b i) : H →L[ℂ] H) * (a * W k) *
          (star (b i) : R.toStarSubalgebra) := by
          simp only [E, AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
          exact Finset.sum_comm
      _ = ∑ s : S, if (s : G) = k then a * W k else 0 :=
          Finset.sum_congr rfl fun s _ => sum_mul_term_mul hW hb ha s k
      _ = _ := by
          split_ifs with hk
          · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun s _ hs => if_neg fun h => hs (Subtype.ext h))
              (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
          · exact Finset.sum_eq_zero fun s _ => if_neg fun h : (s : G) = k => hk (h ▸ s.2)
  have hexp {X : H →L[ℂ] H} (hX : X ∈ P.commutant) := exists_sum_eq hW hα hR hP hX
  have hWP (g : G) : W g ∈ P.commutant := mem_commutant_iff.2 fun x hx => by
    have h := hW g ⟨x, hP.1 hx⟩
    rw [(hP.2 _).1 hx g trivial] at h
    exact h.symm
  have hbf : IsDualBasis Q.commutant P.commutant (fun j => W (t j))
      fun j X => E (X * W (t j : G)⁻¹) := by
    refine ⟨fun j => hWP _, fun j X hX => ?_, fun j X _ Y _ => ?_, fun j q hq X _ => ?_,
      fun X hX => ?_⟩
    · obtain ⟨a, ha, hX'⟩ := hexp (mul_mem hX (hWP (t j : G)⁻¹))
      show E (X * W (t j : G)⁻¹) ∈ _
      rw [← hX', hE_sum]
      refine sum_mem fun k _ => ?_
      rw [hterm (ha k)]
      split_ifs with hk
      · refine mem_commutant_iff.2 fun x hx => ?_
        have h := hW k ⟨x, hQ.1 hx⟩
        rw [(hQ.2 _).1 hx k hk] at h
        rw [mul_assoc, h, ← mul_assoc, ← mul_assoc, mem_commutant_iff.1 (ha k) x (hQ.1 hx)]
      · exact zero_mem _
    · simp only [E, add_mul, mul_add, Finset.sum_add_distrib]
    · simp only [E, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := mem_commutant_iff.1 hq _ ((hQ.2 _).2 (action_sum_subgroup S (b i)))
      simp only [← mul_assoc]
      rw [h]
    · obtain ⟨a, ha, rfl⟩ := hexp hX
      have h₁ (j) (k : G) : E (a k * W k * W (t j : G)⁻¹) * W (t j) =
          if k * (t j : G)⁻¹ ∈ S then a k * W k else 0 := by
        rw [mul_assoc, ← map_mul, hterm (ha k)]
        split_ifs
        · rw [mul_assoc, ← map_mul, inv_mul_cancel_right]
        · exact zero_mul _
      simp only [Finset.sum_mul, hE_sum, h₁]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      obtain ⟨x, hx, hx'⟩ := Subgroup.isComplement_iff_existsUnique_mul_inv_mem.1 hT k
      refine (Finset.sum_eq_single (t.symm x) (fun j _ hj => if_neg fun h =>
        hj (t.eq_symm_apply.2 (hx' _ h))) fun h => absurd (Finset.mem_univ _) h).trans ?_
      rw [t.apply_symm_apply]
      exact if_pos hx
  rw [jonesIndex_eq_of_isDualBasis hle ⟨σ, hσ.of_le hle⟩ hbf S.index, ENNReal.ofReal_natCast]
  intro τ hτ
  have h₁ (j) : E (W (t j) * W (t j : G)⁻¹) = 1 := by
    have h := hterm (one_mem R.commutant) 1
    rw [if_pos S.one_mem, map_one, mul_one] at h
    rw [← map_mul, mul_inv_cancel, map_one, h]
  simp [h₁, hτ.map_one]

include hW in
/-- **The crossed products are factors of type II₁** when the commutant of `R` is one. -/
theorem isIIOneFactor_commutant [Finite G] (hα : IsOuterAction R α) (hR : R.IsIIOneFactor)
    (hWs : ∀ g, star (W g) = W g⁻¹) (hR' : R.commutant.IsIIOneFactor) {S : Subgroup G}
    (hP : IsFixedPointAlgebra R α Set.univ P) (hQ : IsFixedPointAlgebra R α (S : Set G) Q) :
    Q.commutant.IsIIOneFactor := by
  have hle := commutant_le hα hR hP hQ
  have hle' : R.commutant.toStarSubalgebra ≤ Q.commutant.toStarSubalgebra := fun x hx =>
    mem_commutant_iff.2 fun y hy => mem_commutant_iff.1 (show x ∈ R.commutant from hx) y (hQ.1 hy)
  obtain ⟨σ, hσ⟩ := exists_isTrace_commutant hW hα hR hWs hP hR'.2.2
  refine ⟨TracialVector.isFactor_commutant (isIIOneFactor_of_isFixedPointAlgebra hα hR hQ).1,
    fun _ => hR'.2.1 ?_, σ, hσ.of_le hle⟩
  exact FiniteDimensional.of_injective
    (StarSubalgebra.inclusion hle').toAlgHom.toLinearMap (StarSubalgebra.inclusion_injective hle')

end Checks.GroupSubgroup
