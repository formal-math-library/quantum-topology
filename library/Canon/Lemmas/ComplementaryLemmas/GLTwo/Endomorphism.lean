import Canon.Lemmas.ComplementaryLemmas.GLTwo.TrivialQuotient

/-!
# Whittaker functionals of the principal series of `GL(2)` with trivial quotient

Let `I` be the space of smooth `f` on `GL(2, F)` with `f((a₁ x; 0 a₂) g) = |a₁ / a₂| f(g)`. The
`ψ`-Whittaker functionals on `I` are the multiples of one of them.
-/

open MeasureTheory ValuativeRel Matrix IsNonarchimedeanLocalField IsNonarchimedeanLocalField.GLTwo
open scoped NNReal

noncomputable section

namespace ComplementaryLemmas.GLTwo

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {μ₁ μ₂ : Fˣ →* ℂˣ}

/-- An `f` with `f(1) = 0` is a finite combination of translates of an element supported on a small
ball of the big cell. -/
theorem eq_sum_translates {h e : principalSeries F μ₁ μ₂} (hh : h ∈ vanishing μ₁ μ₂)
    (hev : e ∈ vanishing μ₁ μ₂) {a b : Fˣ}
    (ha : ∀ x, ∀ v ∈ ball a, cell (h : GL (Fin 2) F → ℂ) (x + v) = cell (h : GL (Fin 2) F → ℂ) x)
    (hb : ∀ x ∉ ball b, cell (h : GL (Fin 2) F → ℂ) x = 0)
    (he : ∀ x, cell (e : GL (Fin 2) F → ℂ) x = (ball a : Set F).indicator 1 x)
    [Fintype (ball b ⧸ (ball a).addSubgroupOf (ball b))] :
    h = ∑ q : ball b ⧸ (ball a).addSubgroupOf (ball b),
        cell (h : GL (Fin 2) F → ℂ) (q.out : ball b) •
          principalSeriesRep F μ₁ μ₂ (mirabolicMk F 1 (-((q.out : ball b) : F))) e := by
  refine Subtype.ext (eq_of_cell_eq h.2 (Subtype.prop _) ?_ fun x => ?_)
  · refine (mem_vanishing.1 hh).trans (mem_vanishing.1 (sum_mem fun q _ => ?_)).symm
    exact Submodule.smul_mem _ _ (rep_unipotent_mem_vanishing hev _)
  · rw [cell_sum, eq_sum_cosets ha hb]
    refine Finset.sum_congr rfl fun q _ => ?_
    change _ = cell (h : GL (Fin 2) F → ℂ) (q.out : ball b) * cell (principalSeriesRep F μ₁ μ₂
      (mirabolicMk F 1 (-((q.out : ball b) : F))) e : GL (Fin 2) F → ℂ) x
    rw [cell_rep_unipotent, he, sub_eq_add_neg]

section Functional

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- A linear form `L` with `L(ρ(n(x)) f) = ψ(x) L(f)` is a multiple of `∫ f(w n(x)) ψ(-x) dx` on the
`f` with `f(1) = 0`. -/
theorem functional_mul_cellIntegral (hμ : IsModulusPair μ₁ μ₂) {ψ : AddChar F ℂ} {c : Fˣ}
    (hψ : ∀ v ∈ ball c, ψ v = 1) {L : principalSeries F μ₁ μ₂ →ₗ[ℂ] ℂ}
    (hL : ∀ x, ∀ f ∈ vanishing μ₁ μ₂,
      L (principalSeriesRep F μ₁ μ₂ (mirabolicMk F 1 x) f) = ψ x * L f)
    (f h : vanishing (F := F) μ₁ μ₂) :
    L f.1 * cellIntegral μ hψ h = L h.1 * cellIntegral μ hψ f := by
  obtain ⟨a, ha⟩ := exists_ball_invariant f.1.2
  obtain ⟨a', ha'⟩ := exists_ball_invariant h.1.2
  obtain ⟨b, hb⟩ := exists_ball_support f.1.2 f.2
  obtain ⟨b', hb'⟩ := exists_ball_support h.1.2 h.2
  obtain ⟨d₁, h1, h2⟩ := exists_ball_le a a'
  obtain ⟨d, hd, hdc⟩ := exists_ball_le d₁ c
  obtain ⟨e, hev, he⟩ := exists_ballElement hμ d
  have key : ∀ (k : vanishing (F := F) μ₁ μ₂) (b : Fˣ),
      (∀ x, ∀ v ∈ ball d, cell (k.1 : GL (Fin 2) F → ℂ) (x + v) = cell (k.1 : GL (Fin 2) F → ℂ) x) →
      (∀ x ∉ ball b, cell (k.1 : GL (Fin 2) F → ℂ) x = 0) →
      cellIntegral μ hψ k * L e = L k.1 * μ.real (ball d : Set F) := by
    intro k b hk hkb
    have := finite_quotient (ball b) (isCompact_ball b) (ball d) (isOpen_ball d)
    have := Fintype.ofFinite (ball b ⧸ (ball d).addSubgroupOf (ball b))
    rw [cellIntegral_apply, integral_eq_sum (M := ball b) μ (measurableSet_ball d)
      (measure_ball_ne_top μ d) (fun x v hv => ?_) fun x hx => ?_]
    · conv_rhs => rw [eq_sum_translates k.2 hev hk hkb he, map_sum]
      rw [mul_right_comm, Finset.sum_mul]
      refine congrArg (· * _) (Finset.sum_congr rfl fun q _ => ?_)
      rw [map_smul, hL _ _ hev, smul_eq_mul, mul_assoc]
    · rw [hk x v hv, neg_add, AddChar.map_add_eq_mul, hψ _ ((ball c).neg_mem (hdc hv)), mul_one]
    · rw [hkb x hx, zero_mul]
  have hM : (μ.real (ball d : Set F) : ℂ) ≠ 0 := by
    exact_mod_cast (measureReal_ball_pos μ d).ne'
  have kf := key f b (fun x v hv => ha x v (h1 (hd hv))) hb
  have kh := key h b' (fun x v hv => ha' x v (h2 (hd hv))) hb'
  refine mul_right_cancel₀ hM ?_
  linear_combination (-cellIntegral μ hψ h) * kf + cellIntegral μ hψ f * kh

end Functional

/-- The `ψ`-Whittaker functionals on this principal series are the multiples of one of them. -/
theorem exists_whittakerFunctional_iff (hμ : IsModulusPair μ₁ μ₂) {ψ : AddChar F ℂ} {c : Fˣ}
    (hψ : ∀ v ∈ ball c, ψ v = 1) (hψ1 : ψ ≠ 1) :
    ∃ l : principalSeries F μ₁ μ₂ →ₗ[ℂ] ℂ, l ≠ 0 ∧
      ∀ l' : principalSeries F μ₁ μ₂ →ₗ[ℂ] ℂ,
        (∀ x f, l' (principalSeriesRep F μ₁ μ₂ (mirabolicMk F 1 x) f) = ψ x * l' f) ↔
          ∃ z : ℂ, l' = z • l := by
  borelize F
  set μ : Measure F := Measure.addHaar
  obtain ⟨l, h0, hl⟩ := exists_whittakerFunctional_ne_zero hμ hψ hψ1
  refine ⟨l, h0, fun l' => ⟨fun hl' => ?_, ?_⟩⟩
  · obtain ⟨y, hy⟩ : ∃ y, ψ y ≠ 1 := by
      by_contra h
      exact hψ1 (DFunLike.ext _ _ fun y => by
        rw [AddChar.one_apply]
        exact not_not.mp fun hy => h ⟨y, hy⟩)
    have hd : ∀ L : principalSeries F μ₁ μ₂ →ₗ[ℂ] ℂ,
        (∀ x f, L (principalSeriesRep F μ₁ μ₂ (mirabolicMk F 1 x) f) = ψ x * L f) →
          ∀ f, L (unipotentDiff μ₁ μ₂ y f).1 = (ψ y - 1) * L f := by
      intro L hL f
      change L (principalSeriesRep F μ₁ μ₂ (mirabolicMk F 1 y) f - f) = _
      rw [map_sub, hL, sub_one_mul]
    obtain ⟨e, hev, he⟩ := exists_ballElement hμ c
    have h2 : ∀ x, cell (e : GL (Fin 2) F → ℂ) x * ψ (-x) = (ball c : Set F).indicator 1 x := by
      intro x
      rw [he]
      by_cases hx : x ∈ ball c
      · rw [Set.indicator_of_mem hx, Pi.one_apply, one_mul, hψ _ ((ball c).neg_mem hx)]
      · rw [Set.indicator_of_notMem hx, zero_mul]
    have he0 : cellIntegral μ hψ ⟨e, hev⟩ ≠ 0 := by
      rw [cellIntegral_apply, integral_congr_ae (Filter.Eventually.of_forall h2),
        integral_indicator (measurableSet_ball c), Pi.one_def, setIntegral_const, Complex.real_smul,
        mul_one]
      exact_mod_cast (measureReal_ball_pos μ c).ne'
    have key : ∀ L : principalSeries F μ₁ μ₂ →ₗ[ℂ] ℂ,
        (∀ x f, L (principalSeriesRep F μ₁ μ₂ (mirabolicMk F 1 x) f) = ψ x * L f) →
          ∀ f, (ψ y - 1) * cellIntegral μ hψ ⟨e, hev⟩ * L f =
            L e * cellIntegral μ hψ (unipotentDiff μ₁ μ₂ y f) := by
      intro L hL f
      have h := functional_mul_cellIntegral μ hμ hψ (fun x f _ => hL x f) (unipotentDiff μ₁ μ₂ y f)
        ⟨e, hev⟩
      rw [hd L hL] at h
      rw [← h, mul_right_comm]
    have hy0 := mul_ne_zero (sub_ne_zero.2 hy) he0
    have hle : l e ≠ 0 := fun h => h0 (LinearMap.ext fun f => by
      have h1 := key l hl f
      rw [h, zero_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left hy0)
    refine ⟨l' e / l e, LinearMap.ext fun f => mul_left_cancel₀ hy0 ?_⟩
    rw [key l' hl' f, LinearMap.smul_apply, smul_eq_mul, mul_left_comm, key l hl f, ← mul_assoc,
      div_mul_cancel₀ _ hle]
  · rintro ⟨z, rfl⟩ x f
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hl, smul_eq_mul, smul_eq_mul, mul_left_comm]

end ComplementaryLemmas.GLTwo
